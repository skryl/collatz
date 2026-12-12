#!/usr/bin/env python3
"""Exact harmonic weights on a nonrepeating shortcut segment."""

from fractions import Fraction as F
from math import comb


def barrier_rows(stop=600):
    # (1+sqrt(3))/(2sqrt(2)) < 966/1000 by squaring twice.
    q = F(966, 1000)
    assert 4 * q * q - 2 > 0 and (4 * q * q - 2) ** 2 > 3
    s = 2 * q ** (stop - 1) / (1 - q)
    for r in range(stop - 1, 1, -1):
        row = sum(
            comb(r - 1, p - 1) * 3 ** (r - p) * max(0, 3**p - 2 ** (r - 2))
            for p in range(1, r + 1)
        )
        s += F(row, 6**r)
        yield r, s


def upper(k, s):
    m = 2**k
    a = F(1, 4) / (1 - F(k + 1, 3 * m))
    b = F(4, 3) + F(2, 9 * m)
    c = sum(F(2, 3 * j) for j in range(5, 10))
    return (F(k + 2, m) + 2 * a / m + c * s) / (3 * (1 - a * b))


def check_small(k, rows):
    # Stop at the first smaller start, then use its already checked suffix.
    M = 1 << k
    times = [0] * M
    odds = [0] * M
    for n in range(2, M):
        t = a = 0
        y = n
        while y >= n:
            assert t < 10000
            if y & 1:
                y = (3 * y + 1) // 2
                a += 1
            else:
                y //= 2
            t += 1
        t += times[y]
        a += odds[y]
        times[n] = t
        odds[n] = a
        # Exact exp(R) = 2^t / (3^a * n) < 1.2532.
        assert (12532 * n) * 3**a > (10000 << t)
    c = F(226, 1000)
    assert F(12532, 10000) < 1 + c + c**2 / 2 + c**3 / 6
    bound = upper(k, rows[k - 4]) + c
    assert bound < F(996, 1000)
    print(
        f"first visits through {M - 1} checked, R < .996 on all simple prefixes before 1"
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Verification requires Python assertions")
    rows = dict(barrier_rows())
    for k in [
        16,
        20,
        24,
        26,
        28,
        30,
        32,
        35,
        36,
        40,
        44,
        48,
        52,
        56,
        60,
        62,
        64,
        66,
        68,
        69,
        70,
        71,
        72,
        80,
        96,
        120,
    ]:
        b = upper(k, rows[k - 4])
        print(f"2^{k:<3}   R < {1 + (10**7 * b).__floor__():8}/10^7")
    check_small(20, rows)
    assert upper(35, rows[31]) < F(391837, 10**6)
    assert F(391837, 10**6) + F(1024 * 16**2, 45 * 2**20) + F(226, 1000) < F(624, 1000)
