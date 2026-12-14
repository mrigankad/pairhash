"""A slow, obvious pairhash, written from DESIGN.md and sharing no code with the Rust one.

`python reference/pairhash.py > tests/vectors.txt` writes the vectors which every implementation must reproduce.
With a seed and a count it writes random ones instead.
"""
import sys

M64, M128, P127 = 2**64 - 1, 2**128 - 1, 2**127 - 1


def splitmix(seed):
    while True:
        seed = (seed + 0x9E3779B97F4A7C15) & M64
        z = seed
        z = (z ^ z >> 30) * 0xBF58476D1CE4E5B9 & M64
        z = (z ^ z >> 27) * 0x94D049BB133111EB & M64
        yield z ^ z >> 31


def wide(r):
    high = next(r)
    return high << 64 | next(r)


_r = splitmix(0x243F6A8885A308D3)
K = [next(_r) for _ in range(128)]
LONG = [next(_r) for _ in range(128)]
POINT = wide(_r) >> 2
LONG_POINT = wide(_r) >> 2


def nh(words, keys):
    """Pairs of words under pairs of keys."""
    assert len(words) % 2 == 0 and len(words) <= len(keys)
    return sum((words[i] + keys[i] & M64) * (words[i + 1] + keys[i + 1] & M64) for i in range(0, len(words), 2)) & M128


def extend(chain, total, point):
    for coefficient in (total & M64, total >> 64):
        chain = (chain + coefficient) * point % P127
    return chain


def words(data):
    assert len(data) % 8 == 0
    return [int.from_bytes(data[i:i + 8], "little") for i in range(0, len(data), 8)]


def data_words(d):
    n = len(d)
    if n == 0:
        return [0, 0]
    if n < 4:
        return [d[0] | d[n // 2] << 8 | d[-1] << 16, 0]
    if n < 8:
        return [int.from_bytes(d[:4], "little"), int.from_bytes(d[-4:], "little")]
    if n <= 16:
        return words(d[:8] + d[-8:])
    if n <= 32:
        return words(d[:16] + d[-16:])
    if n <= 64:
        return words(d[:16] + d[-16:] + d[16:32] + d[-32:-16])
    chain, start = 1, 0
    while n - start > 1024:
        chain = extend(chain, nh(words(d[start:start + 1024]), LONG), LONG_POINT)
        start += 1024
    whole = (n - start - 1) // 16 * 16
    digest = chain + nh(words(d[start:start + whole] + d[-16:]), LONG) & M128
    return [digest & M64, digest >> 64]


def pairhash(seed, calls):
    """`calls`: ints below 2^64, ("u128", int), or bytes."""
    r = splitmix(seed)
    a0, a1, b = wide(r), wide(r), wide(r)
    chain, total, used = 1, 0, 0
    for c in calls:
        need = 9 if isinstance(c, bytes) else 2 if isinstance(c, tuple) else 1
        if used + need > 128:
            chain = extend(chain, total + (used << 64) & M128, POINT)
            total, used = 0, 0
        k = K[used:used + need]
        if isinstance(c, bytes):
            total += len(c) * k[0] + nh(data_words(c), k[1:])
        elif isinstance(c, tuple):
            total += nh([c[1] & M64, c[1] >> 64], k)
        else:
            total += c * k[0]
        total &= M128
        used += need
    acc = chain + total + (used << 64) & M128
    lo, hi = acc & M64, acc >> 64
    hi ^= (lo << 32 | lo >> 32) & M64
    return ((a0 + lo) * (a1 + hi) + b & M128) >> 64


def fixed_cases():
    cases = [[]]
    cases += [[f"u{x}"] for x in (0, 1, 255, 2**32, 2**64 - 1)]
    cases += [[f"w{x}"] for x in (0, 1, 2**64, 2**128 - 1)]
    cases += [[f"b{n}"] for n in [*range(0, 100), 1007, 1008, 1009, *range(1023, 1042), 2047, 2048, 2049, 3000, 8000]]
    cases += [[f"z{n}"] for n in (0, 1, 8, 16, 17, 64, 65, 1024, 1025, 4096)]
    cases += [[f"u7*{n}"] for n in (127, 128, 129, 256, 257, 1000)]
    cases += [[f"b5*{n}"] for n in (14, 15, 28, 29)]
    cases += [["u1*120", "b40", "u255"], ["u1*119", "b40", "u255"], ["u1*127", "w5"], ["b3000", "z100", "b70", "u255"]]
    return [(i % 3, case) for i, case in enumerate(cases)]


def random_cases(seed, count):
    """Lengths are near the edges more often than by chance."""
    import random
    r = random.Random(seed)

    def call():
        kind = r.choice("uuuwbbbbz")
        if kind == "u":
            return f"u{r.getrandbits(r.choice([1, 8, 32, 64]))}"
        if kind == "w":
            return f"w{r.getrandbits(r.choice([64, 128]))}"
        n = r.choice([r.randint(0, 40), r.randint(0, 140), r.randint(0, 5000), 1024 * r.randint(1, 4) + r.randint(-17, 17)])
        return f"{kind}{n}" + r.choice(["", "", "", f"*{r.randint(1, 20)}"])

    return [(r.getrandbits(64), [call() for _ in range(r.randint(0, r.choice([3, 30])))]) for _ in range(count)]


def main(args):
    stream = splitmix(99)
    data = b"".join(next(stream).to_bytes(8, "little") for _ in range(1000))
    if args:
        cases = random_cases(int(args[0]), int(args[1]))
        print("# random cases from seed", args[0])
    else:
        cases = fixed_cases()
        print("# seed, then calls, then the hash. b<n>: the first n bytes of splitmix64(99), little endian.")
        print("# z<n>: n zero bytes. u<x>: an integer of up to 64 bits. w<x>: one of 128 bits. <call>*<n>: n times.")
    for seed, case in cases:
        calls = []
        for c in case:
            c, _, times = c.partition("*")
            x = int(c[1:])
            call = {"u": x, "w": ("u128", x), "b": data[:x] if c[0] == "b" else b"", "z": bytes(x) if c[0] == "z" else b""}[c[0]]
            calls += [call] * int(times or 1)
        print(seed, " ".join(case), f"{pairhash(seed, calls):016x}")


if __name__ == "__main__":
    main(sys.argv[1:])
