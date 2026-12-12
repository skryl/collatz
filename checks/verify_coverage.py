"""Exact cross-checks of the odd-budget gap and branching identities.

The Lean theorems refer to arbitrary finite parameters. These independent
calculations exercise their boundary conventions and print a small sample
of the dyadic rows proposed in research plan 001. No asymptotic inference
is made from these rows.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import isqrt


def direct_hit(n, budget):
    """Ordinary clock, with a charge only on an odd input above 1."""
    if n <= 0:
        return False
    while n > 1:
        if n % 2:
            if not budget:
                return False
            budget -= 1
            n = 3 * n + 1
        else:
            n //= 2
    return True


@lru_cache(maxsize=None)
def odd_cost(n):
    """Minimum odd cost, calculated by the shortcut recurrence on test inputs."""
    if n == 1:
        return 0
    if n % 2:
        return 1 + odd_cost(3 * (n // 2) + 2)
    return odd_cost(n // 2)


def gap_count(x, width, hits):
    assert width > 0
    edges = [0, *sorted(hits), x + width]
    assert all(0 < m < x + width for m in edges[1:-1])
    return sum(max(0, b - a - width) for a, b in zip(edges, edges[1:]))


def exhaustive_gaps():
    cases = 0
    for x in range(9):
        for width in range(1, 6):
            for mask in range(1 << (x + width - 1)):
                hits = {i + 1 for i in range(x + width - 1) if mask >> i & 1}
                direct = sum(hits.isdisjoint(range(n, n + width)) for n in range(1, x + 1))
                assert gap_count(x, width, hits) == direct
                cases += 1
    return cases


def count(x, width, k):
    return gap_count(x, width,
                     (i for i in range(1, x + width) if odd_cost(i) <= k))


def split(x, width, k):
    """Keep both children of each survivor and count rescues by an odd input."""
    assert k >= 1
    second_moment = first_moment = saved = total = 0
    for m in range(1, x + 1):
        if any(odd_cost(i) <= k for i in range(m, m + width)):
            continue
        for first, n in ((3 * m - 1, 2 * m - 1), (3 * m + 2, 2 * m)):
            hits = sum(odd_cost(first + 3 * i) < k for i in range(width))
            assert bool(hits) == any(odd_cost(i) <= k for i in range(n, n + 2 * width))
            first_moment += hits
            second_moment += hits * hits
            total += 1
            saved += hits > 0
    assert total == 2 * count(x, width, k)
    child = count(2 * x, 2 * width, k)
    assert total - saved == child
    gain = Fraction(saved, total) if total else Fraction(0)
    moment = (Fraction(first_moment**2, second_moment * total)
              if second_moment else Fraction(0))
    assert 0 <= moment <= gain <= 1
    return gain, moment


def rows():
    print("L   X      D   budget   initial misses   final misses   sum of moment bounds")
    for exponent in (4, 8, 12, 16, 18):
        t, k = isqrt(exponent), 3 * exponent
        x, width = 2**(exponent - t), 1
        initial = count(x, width, k)
        rate = Fraction(initial, x)
        moment_sum = Fraction(0)
        for _ in range(t):
            gain, moment = split(x, width, k)
            rate *= 1 - gain
            moment_sum += moment
            x *= 2
            width *= 2
        final = count(x, width, k)
        assert rate == Fraction(final, x)
        print(f"{exponent:<3} {x:<6} {width:>3} {k:>8} {initial:>16} {final:>14} {float(moment_sum):>22.6f}")


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    print(f"Exact sentinel checks for {exhaustive_gaps()} arbitrary hit sets")
    for n, k in product(range(1, 2049), range(65)):
        assert direct_hit(n, k) == (odd_cost(n) <= k)
    assert count(64, 4, 3) == 12 and count(100, 5, 7) == 0
    print("Ordinary and shortcut budgets agree on 133120 inputs, including the Lean examples")
    for x, width, k in product(range(12), range(1, 8), range(1, 11)):
        split(x, width, k)
    print("Exact parity splits and moment inequalities passed on 840 small cases")
    rows()


if __name__ == "__main__":
    main()
