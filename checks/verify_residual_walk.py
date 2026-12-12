"""Exact comparisons for the reflected walk, run rate and meeting precision."""

from collections import Counter
from fractions import Fraction as F
from math import comb

R = F(169, 176)
M = 2**24 + 2


def walk():
    assert 2 * R**17 >= 1
    assert 2 >= (3 + F(1, 8192)) * R**10
    rows = Counter({0: 1})
    for i in range(1, 22):
        nxt = Counter()
        for height, count in rows.items():
            nxt[height + 17] += count
            nxt[max(0, height - 10)] += count
        rows = nxt
        assert sum(rows.values()) == 2**i and max(rows) == 17 * i
    a, b = (
        sum(count * R ** (p * h) for h, count in rows.items()) / 2**21 for p in (1, 2)
    )
    A, B = F(11661043, 10**8), F(5701119, 10**8)
    assert 0 <= A - a < F(1, 10**8) and 0 <= B - b < F(1, 10**8)
    print("moments rounded up", A, B)

    # After clearing denominators in the three-term telescoping bound,
    # put x=8d+t. The displayed polynomial has nonnegative coefficients.
    def term(k, j):
        return comb(k, j) * 8 ** (k - j) if j <= k else 0

    assert [
        2 * (term(3, j) - 7 * term(2, j) - 3 * term(1, j) - 9 * term(0, j))
        for j in range(4)
    ] == [62, 154, 34, 2]
    result = F(233, 147) * F(9, 2) * (F(2, 3 * M) * A + F(5 * 2**21, 7 * M**2) * B)
    assert result == F(56663653361764879, 1609099000501612200000000)
    width = (result.denominator - 1) // result.numerator
    assert width == 28397374 and 1 - result * width > F(1, 37000000)
    print("verified upper rate", result)
    print("run length", width)


def log_interval(x):
    """Enclose log(x) by the atanh expansion, allowing 0 < x < 1."""
    t = (x - 1) / (x + 1)
    assert abs(t) < 1
    s = 2 * sum(t ** (2 * i + 1) / (2 * i + 1) for i in range(80))
    error = 2 * abs(t) ** 161 / (161 * (1 - t**2))
    return s - error, s + error


def meeting():
    a, b = F(12386, 10000), F(16417942, 10**7)
    l, h = log_interval(F(2))
    u, v = log_interval(F(3))
    alpha0, alpha1 = F(1584962500, 10**9), F(1584962501, 10**9)
    assert alpha0 < u / h and v / l < alpha1

    def H(t):
        return (t * log_interval(t)[0] - (t - 1) * log_interval(t - 1)[1]) / h

    low = F(875634545, 10**9)
    assert H(a) > low and H(b) > F(1584962608, 10**9) > alpha1
    cap = 2 + (2 * b - alpha0 - low) / (alpha0 - a)
    assert cap < F(4376099, 10**6)
    print("meeting exponent before logarithmic factor below", cap)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Verification requires Python assertions")
    walk()
    meeting()
