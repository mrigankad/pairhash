// Package pairhash is a keyed hash for hash tables, with a proven limit on collisions: two different keys chosen in
// advance get the same 64 bit hash with probability of about 2^-62. It gives the same hashes as the Rust crate and the C
// header. It is not a cryptographic hash.
//
// The algorithm, the proof, and what it does not cover are in DESIGN.md at https://github.com/mrigankad/pairhash.
package pairhash

import (
	"crypto/rand"
	"encoding/binary"
	"fmt"
	"io"
	"math/bits"
	"sync"
	"unsafe"
)

const (
	words      = 128 // key words per block
	writeWords = 9   // key words for each AddBytes
	blockSize  = words * 8
)

type u128 struct{ lo, hi uint64 }

func (a u128) add(b u128) u128 {
	lo, carry := bits.Add64(a.lo, b.lo, 0)
	hi, _ := bits.Add64(a.hi, b.hi, carry)
	return u128{lo, hi}
}

func (a u128) add64(b uint64) u128 { return a.add(u128{lo: b}) }

func mul(a, b uint64) u128 {
	hi, lo := bits.Mul64(a, b)
	return u128{lo, hi}
}

// reduce returns x modulo 2^127-1, at most 2^127-1.
func (x u128) reduce() u128 {
	return u128{x.lo, x.hi &^ (1 << 63)}.add64(x.hi >> 63)
}

// mulMod returns x*point modulo 2^127-1, fully reduced, for x <= 2^127-1 and point < 2^126.
func (x u128) mulMod(point u128) u128 {
	ll := mul(x.lo, point.lo)
	mid := mul(x.lo, point.hi).add(mul(x.hi, point.lo)).add64(ll.hi)
	high := mul(x.hi, point.hi).add64(mid.hi)
	high = u128{high.lo<<1 | mid.lo>>63, high.hi<<1 | high.lo>>63}
	r := u128{ll.lo, mid.lo &^ (1 << 63)}.add(high).reduce()
	if r.lo == 1<<64-1 && r.hi == 1<<63-1 {
		return u128{}
	}
	return r
}

// extend adds two more coefficients to a polynomial.
func (chain u128) extend(sum, point u128) u128 {
	return chain.add64(sum.lo).reduce().mulMod(point).add64(sum.hi).reduce().mulMod(point)
}

// A Table holds the secret key words for absorbing input. One is enough for a whole program.
type Table struct {
	words [words]uint64
	// The same two for data of more than 64 bytes only: the proof needs them to be independent.
	long             [words]uint64
	point, longPoint u128
}

// Format keeps the keys out of logs.
func (*Table) Format(f fmt.State, _ rune) { io.WriteString(f, "pairhash.Table{...}") }

// NewTable makes a table from random words. They must come from a good source and stay secret: otherwise the limit on
// collisions does not hold.
func NewTable(random *[260]uint64) *Table {
	t := new(Table)
	copy(t.words[:], random[:])
	copy(t.long[:], random[words:])
	t.point = wide(random[256:], 2)
	t.longPoint = wide(random[258:], 2)
	return t
}

func wide(random []uint64, shift uint) u128 {
	hi, lo := random[0], random[1]
	return u128{lo>>shift | hi<<(64-shift), hi >> shift}
}

type keys struct{ a0, a1, b u128 }

// A State has the keys of one hash table. It can be copied, and used by several goroutines at once.
type State struct {
	table *Table
	keys  *keys // A pointer, so that printing a struct which contains a State does not print the keys.
}

var process = sync.OnceValue(func() *Table {
	var random [260]uint64
	fill(random[:])
	return NewTable(&random)
})

func fill(random []uint64) {
	b := make([]byte, 8*len(random))
	rand.Read(b) // never fails
	for i := range random {
		random[i] = binary.LittleEndian.Uint64(b[8*i:])
	}
}

// New returns a State with keys of its own from the operating system.
func New() State {
	var random [6]uint64
	fill(random[:])
	return WithKeys(process(), &random)
}

// WithKeys makes a State from your own random words. Use six new ones for every hash table.
func WithKeys(table *Table, random *[6]uint64) State {
	return State{table, &keys{wide(random[0:], 0), wide(random[2:], 0), wide(random[4:], 0)}}
}

var fixed = sync.OnceValue(func() *Table {
	var random [260]uint64
	splitmix(0x243f6a8885a308d3, random[:])
	return NewTable(&random)
})

// WithSeed returns a State with the same hashes in every run, on every platform and in every language. Do not use it
// where an attacker chooses the input.
func WithSeed(seed uint64) State {
	var random [6]uint64
	splitmix(seed, random[:])
	return WithKeys(fixed(), &random)
}

func splitmix(state uint64, out []uint64) {
	for i := range out {
		state += 0x9e3779b97f4a7c15
		z := state
		z = (z ^ z>>30) * 0xbf58476d1ce4e5b9
		z = (z ^ z>>27) * 0x94d049bb133111eb
		out[i] = z ^ z>>31
	}
}

// Bytes returns the hash of data.
func (s State) Bytes(data []byte) uint64 {
	k := s.table.words[:writeWords]
	acc := u128{lo: 1, hi: writeWords}.add(mul(uint64(len(data)), k[0])).add(s.table.sum(k[1:], data))
	return s.keys.finish(acc)
}

// String returns the hash of data. It is the same as for Bytes.
func (s State) String(data string) uint64 { return s.Bytes(view(data)) }

// view is data without a copy. Nothing here writes to it or keeps it.
func view(data string) []byte { return unsafe.Slice(unsafe.StringData(data), len(data)) }

// Uint64 returns the hash of one integer.
func (s State) Uint64(x uint64) uint64 {
	return s.keys.finish(u128{lo: 1, hi: 1}.add(mul(x, s.table.words[0])))
}

// Hasher returns a Hasher, for keys of several fields.
func (s State) Hasher() Hasher {
	return Hasher{acc: u128{lo: 1}, chain: u128{lo: 1}, state: s}
}

// A Hasher hashes a sequence of fields. Every call adds a separate field: "ab" and then "c" is not the same as "a" and
// then "bc". For this reason it is not an io.Writer. Get one from State.Hasher.
type Hasher struct {
	acc, chain u128 // acc is chain plus the terms of this block
	used       int
	state      State
}

func (h *Hasher) take(n int) []uint64 {
	if h.used > words-n {
		lo, borrow := bits.Sub64(h.acc.lo, h.chain.lo, 0)
		hi, _ := bits.Sub64(h.acc.hi, h.chain.hi, borrow)
		h.chain = h.chain.extend(u128{lo, hi + uint64(h.used)}, h.state.table.point)
		h.acc = h.chain
		h.used = 0
	}
	k := h.state.table.words[h.used : h.used+n]
	h.used += n
	return k
}

// AddUint64 adds an integer of any size up to 64 bits.
func (h *Hasher) AddUint64(x uint64) {
	k := h.take(1)
	h.acc = h.acc.add(mul(x, k[0]))
}

// AddUint128 adds an integer of 128 bits.
func (h *Hasher) AddUint128(low, high uint64) {
	k := h.take(2)
	h.acc = h.acc.add(mul(low+k[0], high+k[1]))
}

// AddBytes adds a field of any length.
func (h *Hasher) AddBytes(data []byte) {
	k := h.take(writeWords)
	h.acc = h.acc.add(mul(uint64(len(data)), k[0])).add(h.state.table.sum(k[1:], data))
}

// AddString is the same as AddBytes.
func (h *Hasher) AddString(data string) { h.AddBytes(view(data)) }

// Sum64 returns the hash of the fields so far. More can be added after it.
func (h *Hasher) Sum64() uint64 {
	return h.state.keys.finish(u128{h.acc.lo, h.acc.hi + uint64(h.used)})
}

func (k *keys) finish(acc u128) uint64 {
	x := k.a0.add64(acc.lo)
	y := k.a1.add64(acc.hi ^ bits.RotateLeft64(acc.lo, 32))
	p := mul(x.lo, y.lo)
	p.hi += x.lo*y.hi + x.hi*y.lo
	return p.add(k.b).hi
}

// pair is one NH term. The additions must be modular, not xors: the proof needs it.
func pair(p []byte, k []uint64) u128 {
	_, _ = p[15], k[1]
	return mul(binary.LittleEndian.Uint64(p)+k[0], binary.LittleEndian.Uint64(p[8:])+k[1])
}

// sum adds up the pairs for the data of one AddBytes. k has eight words.
func (t *Table) sum(k []uint64, p []byte) u128 {
	n := len(p)
	_ = k[7]
	if n <= 16 {
		var a, b uint64
		switch {
		case n >= 8:
			a, b = binary.LittleEndian.Uint64(p), binary.LittleEndian.Uint64(p[n-8:])
		case n >= 4:
			a, b = uint64(binary.LittleEndian.Uint32(p)), uint64(binary.LittleEndian.Uint32(p[n-4:]))
		case n > 0:
			a = uint64(p[0]) | uint64(p[n/2])<<8 | uint64(p[n-1])<<16
		}
		return mul(a+k[0], b+k[1])
	}
	if n > 64 {
		d := t.digest(p)
		return mul(d.lo+k[0], d.hi+k[1])
	}
	s := pair(p, k).add(pair(p[n-16:], k[2:]))
	if n > 32 {
		s = s.add(pair(p[16:], k[4:])).add(pair(p[n-32:], k[6:]))
	}
	return s
}

// digest turns more than 64 bytes into 16, with keys of its own.
func (t *Table) digest(data []byte) u128 {
	chain, rest := u128{lo: 1}, data
	for len(rest) > blockSize {
		chain = chain.extend(sumBlocks(t.long[:], rest[:blockSize]), t.longPoint)
		rest = rest[blockSize:]
	}
	// Whole pairs, then the last 16 bytes, which may overlap them, even those of the block before.
	body := (len(rest) - 1) / 16 * 16
	last := pair(data[len(data)-16:], t.long[body/8:])
	return chain.add(sumBlocks(t.long[:], rest[:body])).add(last)
}

// sumBlocks adds up pairs of whole 16 byte pieces.
func sumBlocks(k []uint64, p []byte) u128 {
	var lo, hi, carry uint64
	for len(p) >= 16 && len(k) >= 2 {
		h, l := bits.Mul64(binary.LittleEndian.Uint64(p)+k[0], binary.LittleEndian.Uint64(p[8:])+k[1])
		lo, carry = bits.Add64(lo, l, 0)
		hi, _ = bits.Add64(hi, h, carry)
		p, k = p[16:], k[2:]
	}
	return u128{lo, hi}
}
