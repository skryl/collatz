"""Finite agreement checks for windows with a common deadline.

The asymptotic lower bound at critical widths is a Lean theorem.
These checks only exercise its combinatorial inputs and conventions.
"""

from functools import lru_cache
from math import isqrt
from verify_fair import shortcut, trajectory


@lru_cache(maxsize=None)
def arrivals(n):
    """Three first-visit clocks on the finite test sample."""
    assert n > 0
    if n == 1:
        return 0, 0, 0
    c, t, p = arrivals(shortcut(n))
    return c + 1 + n % 2, t + 1, p + n % 2


def merged(n, k, width):
    key = trajectory(n, k)
    return all(trajectory(n+i, k) == key for i in range(1, width))


def check_periods():
    selected = lifted = unanimous = tested = failures = 0
    for k in range(1, 14):
        size = 2**k
        for width in (1, 2, 3, 4, 8):
            good = [w for w in range(size) if merged(w, k, width)]
            # Both conventions on the endpoints of a full period.
            assert len(good) == sum(merged(n, k, width) for n in range(1, size+1))
            for p in (1, 2, 4, 8, 16, 32, 64):
                if p * len(good) >= size:
                    kept = sum((2 * trajectory(w, k)[0] - k)**2 <= 4*p*p*k for w in good)
                    assert 2*p*kept >= size
                    selected += 1
            for w in good:
                for multiple in (1, 2, 5):
                    n = w + multiple * size
                    assert merged(n, k, width)
                    lifted += 1
                    assert all(arrivals(n+i) == arrivals(n) for i in range(width))
                    unanimous += width
                if w > 0 and len({arrivals(w+i) for i in range(width)}) > 1:
                    failures += 1
            tested += size
    print(f"{tested} residues, {selected} selected-mass bounds, {lifted} complete lifted blocks")
    print(f"{unanimous} first-visit triples agree with the anchor on the lifted blocks")
    print(f"{failures} merged blocks had unequal arrival times in the omitted initial segment")


def rows():
    print("L X D center_C center_T center_odd blocked_C blocked_T blocked_odd")
    for L in (6, 8, 10, 12, 14, 16):
        X, D = 2**L, 2**isqrt(L)
        # Exact comparison against q*(L+1)/(2-log_2(3)).
        def before(n, q):
            return 2**(2*n) <= 3**n * 2**(q*(L+1))
        limits = tuple(max(j for j in range(8*(L+1)+1) if before(j, q)) for q in (3, 2, 1))
        bad = [0, 0, 0]
        for n in range(1, X+1):
            hits = [arrivals(n+i) for i in range(D)]
            for j, times in enumerate(zip(*hits)):
                bad[j] += min(times) > limits[j]
        print(L, X, D, *limits, *bad)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    check_periods()
    rows()
