"""Integer arithmetic for ordered three-way Collatz sums. No logarithm rounding."""

from decimal import Decimal, localcontext
from itertools import product


def center(bits):
    """Largest k satisfying (4/3)^k <= 2^(3*bits)."""
    low, high = 0, 8 * bits + 1
    while high - low > 1:
        k = (low + high) // 2
        if 4**k <= 3**k << (3 * bits):
            low = k
        else:
            high = k
    return low


def first(n, limit):
    """First ordinary hit, including time zero. Stop at the finite limit."""
    for t in range(limit + 1):
        if n == 1:
            return t
        n = 3 * n + 1 if n % 2 else n // 2
    return limit + 1


def shortcut_hit(n, limit):
    """Independently count an odd shortcut as two ordinary steps."""
    cost = 0
    while n > 1 and cost < limit:
        if n % 2 == 0:
            n //= 2
            cost += 1
        else:
            n = (3 * n + 1) // 2
            cost += 2
    return n == 1 and cost <= limit


def packed(values, width):
    return int.from_bytes(
        b"".join(x.to_bytes(width, "little") for x in values), "little"
    )


def extract(value, width, length):
    mask = (1 << (8 * width * length)) - 1
    digits = (value & mask).to_bytes(width * length, "little")
    return [
        int.from_bytes(digits[i : i + width], "little")
        for i in range(0, len(digits), width)
    ]


def counts(maximum):
    # Products of three polynomials with 0,1 coefficients have coefficient
    # at most (maximum+1)^2, including degrees above the one under test.
    width = (((maximum + 1) ** 2).bit_length() + 7) // 8
    last = (maximum + 1).bit_length()
    times = [first(n, 8 * last) for n in range(maximum + 1)]
    results = {}
    for bits in range(1, last + 1):
        lo = (1 << (bits - 1)) - 1
        hi = min(maximum, (1 << bits) - 2)
        u, v = center(bits), 723 * bits // 100
        assert u <= v
        good = [int(n > 0 and times[n] <= u) for n in range(hi + 1)]
        missed = [int(n > 0 and times[n] > v) for n in range(hi + 1)]
        a, b = packed(good, width), packed(missed, width)
        aa = a * a
        early = extract(aa * a, width, hi + 1)
        mixed = extract(aa * b, width, hi + 1)
        for n in range(lo, hi + 1):
            assert 0 <= early[n] + mixed[n] <= max(n - 1, 0) * max(n - 2, 0) // 2
            results[n] = u, v, early[n], mixed[n]
    return results


def direct(stop):
    # Use explicit enumeration without extracting any coefficients.
    for n in range(stop + 1):
        bits = (n + 1).bit_length()
        u, v = center(bits), 723 * bits // 100
        a = [shortcut_hit(i, u) for i in range(n + 1)]
        b = [shortcut_hit(i, v) for i in range(n + 1)]
        pairs = [
            n - i - j for i in range(1, n) for j in range(1, n - i) if a[i] and a[j]
        ]
        yield u, v, sum(a[k] for k in pairs), sum(not b[k] for k in pairs)


def equations():
    # Test finite Fourier inversion by evaluating the corresponding
    # polynomial in Z[x]/(x^m-1) using a primitive root mod 257.
    prime = 257
    m = 256
    root = 3
    assert pow(root, m, prime) == 1 and pow(root, m // 2, prime) != 1
    phase = [pow(root, n, prime) for n in range(m)]
    n = 20
    weights = [[(x**2 + b * x + 3) % 11 - 5 for x in range(n)] for b in (2, 5, 7)]
    transforms = [
        [sum(w[i] * phase[i * l % m] for i in range(n)) % prime for l in range(m)]
        for w in weights
    ]
    for w, transform in zip(weights, transforms):
        assert (
            sum(transform[l] * transform[-l] for l in range(m)) % prime
            == (m * sum(x * x for x in w)) % prime
        )
    runs = 0
    f, g, h = weights
    F, G, H = transforms
    for a, b, c, r, t in product((1, 2, 3), (1, 4), (-1, 1, 2), (0, 5), (0, 12, 25)):
        assert (a + b + abs(c)) * n + r + t < m
        exact = sum(
            f[i] * g[j] * h[k]
            for i, j, k in product(range(n), repeat=3)
            if a * i + b * j + r == c * k + t
        )
        residue = sum(
            phase[(r - t) * l % m] * F[a * l % m] * G[b * l % m] * H[-c * l % m]
            for l in range(m)
        )
        assert (m * exact - residue) % prime == 0
        runs += 1
    print("Weighted equations checked modulo 257", runs)


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 60
        rate = 3 / (2 - Decimal(3).ln() / Decimal(2).ln())
        for x in range(1, 2049):
            k = center(x)
            assert k == int(x * rate)
            assert 4**k <= 3**k << (3 * x)
            assert 4 ** (k + 1) > 3 ** (k + 1) << (3 * x)
    print("Central thresholds checked through 2048 bits")
    assert all(center(x) == 723 * x // 100 for x in range(1, 35))
    for t, k in enumerate((121602048, 243204096, 486408192), 252):
        # Use two quick summands, 1 and 2^34, at the first bit size
        # where the deadlines differ. The third hits just before, at,
        # or just after the later deadline.
        total = 1 + (1 << 34) + k
        x = (total + 1).bit_length()
        u, v = center(x), 723 * x // 100
        assert (u, v) == (252, 253)
        assert first(k, v + 1) == t
        assert shortcut_hit(k, u) == (t <= u)
        assert shortcut_hit(k, v) == (t <= v)
        assert first(1 << 34, u) == 34
        print("Boundary triple", total, "third start", k, "first hit", t)
    equations()
    values = counts(65536)
    for n, entry in enumerate(direct(256)):
        assert entry == values[n]
    assert values[29][-1] == 1 and values[64][-1] == 116
    print("All sums through 65536 by exact convolution, direct comparison through 256")
    print("N  center  late  all three early  two early and a miss  nonnegative triples")
    for n in (8, 28, 29, 30, 31, 32, *(1 << k for k in range(6, 17))):
        print(n, *values[n], (n + 1) * (n + 2) // 2)
