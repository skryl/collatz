"""Exact samples for the mean recurrence, maximum principle and octave grid.

The label at n is the first shortcut value strictly below a chosen B.
A histogram comparison checks all labels of that form simultaneously.
No infinite-time inference is made from the computations.
"""

from collections import Counter
from fractions import Fraction


def rank(n):
    return n.bit_length() - 1


def step(n):
    return (3*n + 1)//2 if n % 2 else n//2


def landing(n, memo):
    if n not in memo:
        path = []
        while n not in memo:
            path.append(n)
            assert len(path) < 10000
            n = step(n)
        for v in path:
            memo[v] = memo[n]
    return memo[n]


def digit_zero(t):
    """Digit.total t 0 using centered tests, optimized on each triple."""
    triples = {}
    for n in range(1 << t):
        y, p = n, 0
        for _ in range(t):
            p += y % 2
            y = step(y)
        u = (y << t) - 3**p * n
        d, low = divmod(u, 3**p)
        triples.setdefault((p, low), [0, 0, 0])[d % 3] += 1
    return Fraction(sum(max(c) - min(c) for c in triples.values()), 1 << t)


def recurrence():
    levels = range(2, 12)
    digits = {t: digit_zero(t) for t in levels}
    cases = useful = 0
    for b in (3, 7, 16, 33, 97):
        memo = {n: n for n in range(b)}
        sizes = [(t, m, m << t) for t in levels for m in (3, 17, 64)]
        endpoints = sorted({s*n for _, _, n in sizes for s in (1, 2, 3)})
        data, hist, old = {}, Counter(), 0
        for new in endpoints:
            hist.update(landing(i, memo) for i in range(old, new))
            data[new] = hist.copy()
            old = new
        for t, m, n in sizes:
            # |F(2n) − (F(n)+F(3n))/2| for the worst subset of [0,b).
            gaps = [3*data[2*n][j] - 3*data[n][j] - data[3*n][j] for j in range(b)]
            assert sum(gaps) == 0
            error = Fraction(sum(abs(z) for z in gaps), 12*n)
            upper = digits[t]/2 + Fraction(b, 3*m) + Fraction(b, 2*n)
            assert error <= upper
            useful += upper < 1
            cases += 1
        print(f"Threshold {b}, t={t}, M={m}, worst error {error}, upper {upper}.")
    assert useful > 0
    print(f"{cases} first-landing distributions, {useful} bounds below one.")


def maximum_principle():
    for n in range(4, 2**16):
        k = rank(n)
        assert rank(n//2) == k-1 and rank(3*(n//2)) <= k+1
    for k in range(2, 10_001):
        # Worst offspring ranks. Uniform gain even at the largest
        # allowed error, with the linear tilt cancelling on these ranks.
        gain = (Fraction(1, k-1) + Fraction(1, k+1))/2 - Fraction(1, k)
        assert gain == Fraction(1, k*(k*k-1)) > Fraction(1, k**4)
        assert Fraction(1, k) - k*Fraction(1, k*k) == 0
    print("Integer branch ranks through 65535, strict reciprocal gain through rank 10000.")


def power_grid():
    for bins in (2, 4, 8, 16, 64, 4096):
        seen = {}
        for j in range(2*bins+1):
            y = 3**j
            bucket = (bins*y) >> rank(y)
            assert bins <= bucket < 2*bins
            if bucket in seen:
                i = seen[bucket]
                u, v = sorted((3**(j-i), 1 << (rank(y) - rank(3**i))))
                break
            seen[bucket] = j
        else:
            raise AssertionError("No repeated bucket")
        assert u < v and v*bins <= (bins+1)*u
        # Bernoulli's estimate guarantees a crossing by i=u even
        # when the powers are far too large to evaluate explicitly.
        assert 1+u*Fraction(v-u, u) >= 2
        if bins <= 16:
            for n in (1, 7, 64, 257):
                left = right = 1
                for m in range(n, 2*n+1):
                    while right*n < left*m:
                        left *= u
                        right *= v
                    assert left*m <= right*n and u*right*n <= v*left*m
        print(f"{bins} bins, repeated at exponents {i} and {j}, "
              f"ratio at most 1+1/{bins}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    maximum_principle()
    power_grid()
    recurrence()
