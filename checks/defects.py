"""Finite tests of the identities in notes/Defects.md, using exact integers."""

from fractions import Fraction
from itertools import product
from math import prod


def affine(bits):
    a, b, d = 1, 0, 1
    for bit in bits:
        a, b, d = 3**bit * a, 3**bit * b + d * bit, 2 * d
    return a, b, d


def reference(bits):
    a, b, d = affine(bits)
    assert 0 <= b <= 3**len(bits) - d
    return Fraction(b, d - a)


def trajectory(x, n):
    xs = [x]
    for _ in range(n):
        bit = xs[-1] % 2
        xs.append((3**bit * xs[-1] + bit) // 2)
    return xs


def cuts(bits, y):
    s = sum(bits)
    value = 3**s * y[0]
    for j, b in enumerate(bits):
        assert value == 2**j * 3**s * y[j]
        delta = 2*y[j+1] - 3**b * y[j]
        s -= b
        value += 2**j * 3**s * delta
    assert value == 2**len(bits) * y[-1]


def test_references():
    for d in range(1, 11):
        for bits in product(range(2), repeat=d):
            c = reference(bits)
            assert (3**bits[0]*c + bits[0])/2 == reference(bits[1:]+bits[:1])
            if c.denominator == 1 and c > 0:
                xs = trajectory(c.numerator, d)
                assert xs[-1] == xs[0]
                assert tuple(x % 2 for x in xs[:-1]) == bits

    widths = (3, 5, 4)
    for x in range(1, 2**sum(widths)+1):
        xs = trajectory(x, sum(widths))
        bits = [v % 2 for v in xs]
        u = [(v+1)//2 for v in xs]
        for j, b in enumerate(bits[:-1]):
            assert 2*u[j+1] - 3**b * u[j] == bits[j+1]-b
        cuts(bits[:-1], u)

        refs, starts = [], []
        for d in widths:
            k = len(refs)
            w = bits[k:k+d]
            starts.append(k)
            for _ in range(d):
                refs.append(reference(w))
                w = w[1:]+w[:1]
        refs.append(reference(w))
        D = prod(refs[j].denominator for j in starts)
        z = [int(D*c) for c in refs]
        assert all(D*c == a for c, a in zip(refs, z))
        y = [D*v-a for v, a in zip(xs, z)]
        cuts(bits[:-1], y)
        for j, b in enumerate(bits[:-1]):
            e = 2*y[j+1] - 3**b * y[j]
            if j+1 not in starts:
                assert e == 0
            if y[j] == 0:
                d = widths[max(i for i, start in enumerate(starts) if start <= j)]
                assert trajectory(xs[j], d)[-1] == xs[j]


def greedy(rows):
    pivots = {}
    for i, row in rows:
        v = list(map(Fraction, row))
        for p, a in pivots.items():
            v = [x-v[p]*y for x, y in zip(v, a)]
        if any(v):
            p = next(j for j, x in enumerate(v) if x)
            pivots[p] = [x/v[p] for x in v]
            yield i


def test_bases():
    # Arbitrary rational dependencies, including coincident rows and dates.
    tested = 0
    for seq in product(((1, 0), (-1, 0), (0, 1), (1, 1), (1, -1)), repeat=5):
        prefixes = [tuple(map(sum, zip(*seq[:j]))) for j in range(1, 6)]
        if not all(any(v) for v in prefixes):
            continue
        rows = list(enumerate((*seq, prefixes[-1])))
        f = list(greedy(rows))
        g = list(greedy(reversed(rows)))
        assert len(f) == len(g)
        for j in range(1, 6):
            assert sum(i < j for i in f) > sum(i < j for i in g)
        t = (0, 0, 3, 5, 9, 13)
        assert sum(t[i] for i in g) >= 13+sum(t[i] for i in f)
        tested += 1
    return tested


if __name__ == "__main__":
    test_references()
    print("Passed all patterns through length 10 and all 4096 starts.")
    print(f"Passed {test_bases()} dependent systems of cut forms.")
