"""Verify finite translations of Collatz endpoint labels and rational coefficients."""

from fractions import Fraction as Q
from math import comb

from verify_bias import step


def label(k, n):
    q = 0
    for _ in range(k):
        q += n % 2
        n = step(n)
    return n, q


def cost(labels, k, r):
    """Difference for the whole sample and for the high-odd-count filter."""
    shifted = {label(k, x) for x in range(r, r + 2**k)}

    def high(z):
        return 20 * z[1] >= 11 * k

    base = set(labels)
    common = set(labels[:r]) & set(labels[r:])
    change = len(shifted) - len(base)
    extra = sum(map(high, shifted)) - sum(map(high, base))
    assert change == len(common) and extra == sum(map(high, common))
    return change, extra


def all_cuts(k):
    N = 2**k
    labels = [label(k, n) for n in range(N)]
    ranges = {}
    for n, z in enumerate(labels):
        if z not in ranges:
            ranges[z] = [n, n]
        ranges[z][1] = n
    # A label shared at cut r contributes exactly for min < r <= max.
    change = [0] * (N + 2)
    for lo, hi in ranges.values():
        change[lo + 1] += 1
        change[hi + 1] -= 1
    current = peak = area = 0
    for r in range(N + 1):
        current += change[r]
        peak = max(peak, current)
        area += current
        if k <= 7:
            assert current == cost(labels, k, r)[0]
            shifted = {label(k, n) for n in range(r + 3 * N, r + 4 * N)}
            assert len(shifted) == len(ranges) + current
    assert current == 0 and 6 * peak <= k * (k + 1)
    test = []
    for a in (1, 2, 3, 4, 6, 8):
        M = 3**a
        r = (N + M - 1) // M
        full, high = cost(labels, k, r)
        assert high <= full <= min(k * a // 3, (a - 1) * (k // 2))
        test.extend((full, high))
    print(k, len(ranges), peak, area, *test)


def coefficients():
    # Exact maximum offset at length a, last state allowed to be a nonunit.
    values = [Q(0)]
    for a in range(1, 11):
        old = values
        M = 3**a
        values = [Q(0)] * M
        upper = 1 + 3 * (Q(3, 2) ** (a - 1) - 1)
        for z in range(1, M):
            if z % 3 == 0:
                continue
            e = 1 if z % 3 == 2 else 2
            while upper > values[z] * (1 << e):
                w = (((1 << e) * z - 1) // 3) % (M // 3)
                if a == 1 or w % 3:
                    values[z] = max(values[z], (1 + 3 * old[w]) / (1 << e))
                e += 2
                assert e <= 4 * a + 12
        assert max(values) == Q(3, 2) ** a - 1
        # U_a and the version with first visits restricted to at most a steps.
        restricted = set()
        union = set()
        roots = [z for z, value in enumerate(values) if value > 1]
        for x in range(1, int(max(values)) + 1, 2):
            y = x
            v = t = 0
            while y != 1:
                v += 1 - 2 * (y % 2)
                y = step(y)
                t += 1
                assert t <= 5000
            roots = [z for z in roots if values[z] > x]
            for z in roots:
                u = (z - x) * pow(2, -v, M) % M
                if u % 3:
                    union.add(u)
                    if t <= a:
                        restricted.add(u)
        print(a, 2 * M // 3, len(union), len(restricted))


def rational_bound():
    H = {pow(3, j, 23) for j in range(22)}
    assert len(H) == 11 and pow(3, 7, 23) == 2
    Z = set()
    v = 4
    while v not in Z:
        Z.add(v)
        v = v // 2 if v % 2 == 0 else (3 * v + 23) // 2
    assert len(Z) == 50 and {z % 23 for z in Z} <= {-5 * h % 23 for h in H}

    assert 5**5 > 2**2 * 9**3
    assert 100**100 < 39**39 * 183**61
    r = Q(29, 30)
    assert (9 - 3 / r**3) ** 2 > 32 and 9 > 3 / r**3
    B = r**251 / (3 * (1 - r))
    for j in range(1, 251):
        h = j
        while comb(h, j) < 3**j:
            B += Q(2 * comb(h, j), 9 * 2 ** (h + 1))
            h += 1
        B += Q(2 * 3**j, 9 * 2**h)
    assert B < Q(81, 25)
    assert 1 in Z
    assert {z for z in (10, 7, 4, 1) if z in {-5 * h % 23 for h in H}} == {4, 1}


if __name__ == "__main__":
    rational_bound()
    print(
        "k labels maximum area full1 high1 full2 high2 full3 high3 full4 high4 full6 high6 full8 high8"
    )
    for k in (*range(8), 10, 12, 14, 16):
        all_cuts(k)
    print("a units mu_count b_count")
    coefficients()
