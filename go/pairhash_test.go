package pairhash

import (
	"bufio"
	"encoding/binary"
	"fmt"
	"hash/maphash"
	"math/big"
	"math/rand/v2"
	"os"
	"strconv"
	"strings"
	"testing"
)

// The hashes in tests/vectors.txt are made by reference/pairhash.py, and are the same for Rust and C.
func TestVectors(t *testing.T) {
	f, err := os.Open("../tests/vectors.txt")
	if err != nil {
		t.Skip("only in the repository: ", err)
	}
	defer f.Close()
	var stream [1000]uint64
	splitmix(99, stream[:])
	var data []byte
	for _, x := range stream {
		data = binary.LittleEndian.AppendUint64(data, x)
	}
	count := 0
	for lines := bufio.NewScanner(f); lines.Scan(); {
		parts := strings.Fields(lines.Text())
		if parts[0][0] == '#' {
			continue
		}
		seed, err := strconv.ParseUint(parts[0], 10, 64)
		if err != nil {
			t.Fatal(err)
		}
		h := WithSeed(seed).Hasher()
		calls := parts[1 : len(parts)-1]
		for _, call := range calls {
			value, times, repeated := strings.Cut(call[1:], "*")
			n := 1
			if repeated {
				n, _ = strconv.Atoi(times)
			}
			x, ok := new(big.Int).SetString(value, 10)
			if !ok {
				t.Fatal(call)
			}
			for range n {
				switch call[0] {
				case 'u':
					h.AddUint64(x.Uint64())
				case 'w':
					h.AddUint128(new(big.Int).And(x, new(big.Int).SetUint64(1<<64-1)).Uint64(), new(big.Int).Rsh(x, 64).Uint64())
				case 'b':
					h.AddBytes(data[:x.Int64()])
				case 'z':
					h.AddBytes(make([]byte, x.Int64()))
				default:
					t.Fatal(call)
				}
			}
		}
		if got := fmt.Sprintf("%016x", h.Sum64()); got != parts[len(parts)-1] {
			t.Errorf("%s: got %s", lines.Text(), got)
		}
		count++
	}
	if count < 161 {
		t.Errorf("%d vectors, want at least 161", count)
	}
}

func TestShortcutsMatchTheHasher(t *testing.T) {
	s := New()
	for n := range 3000 {
		data := make([]byte, n)
		for i := range data {
			data[i] = byte(rand.Uint32())
		}
		h := s.Hasher()
		h.AddBytes(data)
		if h.Sum64() != s.Bytes(data) || h.Sum64() != s.String(string(data)) {
			t.Fatal(n)
		}
		h = s.Hasher()
		h.AddUint64(uint64(n))
		if h.Sum64() != s.Uint64(uint64(n)) {
			t.Fatal(n)
		}
	}
	if s.Uint64(1) == New().Uint64(1) {
		t.Error("two states have the same keys")
	}
}

func TestMulMod(t *testing.T) {
	p := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 127), big.NewInt(1))
	toBig := func(x u128) *big.Int {
		r := new(big.Int).Lsh(new(big.Int).SetUint64(x.hi), 64)
		return r.Or(r, new(big.Int).SetUint64(x.lo))
	}
	for i := range uint64(20000) {
		x, k := u128{rand.Uint64(), rand.Uint64() >> 1}, u128{rand.Uint64(), rand.Uint64() >> 2}
		if i%50 == 0 {
			x = u128{1<<64 - 1 - i/50%3, 1<<63 - 1}
		}
		if i%70 == 0 {
			k = u128{1<<64 - 1, 1<<62 - 1}
		}
		want := new(big.Int).Mul(toBig(x), toBig(k))
		if got := x.mulMod(k); toBig(got).Cmp(want.Mod(want, p)) != 0 {
			t.Fatal(x, k, got)
		}
	}
}

func TestKeysAreNotPrinted(t *testing.T) {
	s := WithSeed(1)
	type server struct{ state State }
	secrets := []uint64{s.keys.a0.lo, s.keys.a0.hi, s.keys.b.lo, s.table.words[0]}
	for _, f := range []string{"%v", "%+v", "%#v"} {
		out := fmt.Sprintf(f+f+f+f, s, &s, server{s}, s.table)
		for _, x := range secrets {
			if strings.Contains(out, strconv.FormatUint(x, 10)) || strings.Contains(out, strconv.FormatUint(x, 16)) {
				t.Errorf("%s prints a key: %s", f, out)
			}
		}
	}
}

func TestNoAllocation(t *testing.T) {
	s, text := New(), strings.Repeat("x", 100)
	if n := testing.AllocsPerRun(100, func() {
		h := s.Hasher()
		h.AddString(text)
		h.AddUint64(s.String(text))
		sink += h.Sum64()
	}); n != 0 {
		t.Error(n)
	}
}

func ExampleState_Hasher() {
	h := WithSeed(1).Hasher()
	h.AddString("user")
	h.AddUint64(42)
	a := h.Sum64()

	h = WithSeed(1).Hasher()
	h.AddString("user")
	h.AddUint64(42)
	fmt.Println(a == h.Sum64())
	// Output: true
}

var sink uint64

// Each hash changes the next input, so this is latency.
func BenchmarkBytes(b *testing.B) {
	for _, n := range []int{8, 16, 32, 64, 128, 1024, 4096} {
		data := make([]byte, n)
		run := func(name string, hash func([]byte) uint64) {
			b.Run(fmt.Sprintf("%s/%d", name, n), func(b *testing.B) {
				b.SetBytes(int64(n))
				for b.Loop() {
					data[0] = byte(hash(data))
				}
			})
		}
		run("pairhash", New().Bytes)
		seed := maphash.MakeSeed()
		run("maphash", func(d []byte) uint64 { return maphash.Bytes(seed, d) })
	}
}
