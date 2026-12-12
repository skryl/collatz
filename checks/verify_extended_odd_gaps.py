#!/usr/bin/env python3
"""Verify sharp gaps for a bounded number of odd Collatz steps, using exact integers.

Run "python verify_extended_odd_gaps.py" to check budgets 10, 20, 30, 40 and 50.
To check just the largest case, use "python verify_extended_odd_gaps.py 50".
The optional --seed-cap affects speed only. Python 3.8+; no external packages.

A mantissa is the unique number in [1,2) obtained by multiplying a positive
number by an integral power of two. Consider all positive starts reaching 1
with at most k odd inputs before their first visit. A gap (a,b) is an open
interval of mantissas missing from the closure of this set. Use 2 as a second
copy of 1 for the last gap of a dyadic interval. The quantity verified is the
largest ratio b/a for such gaps.

Every nontrivial odd predecessor of an odd vertex y has the form
z=(2**e*y-1)/3, e>=1, with z integral and greater than 1. Doublings
preserve the mantissa. For exactly r further inverse odd steps the endpoint
has mantissa equal to that of (y-D)/3**r, where
  D = sum(3**(j-1) / 2**(e_1+...+e_j) for j=1..r).
For a proposed first exponent e_1 >= e, this gives
  0 < D <= (3**r-2**r) / (2**(r-1) * 2**e).
The upper limiting mantissa mant(y/3**r) belongs to the closure whenever
3 does not divide y: choose arbitrarily large e_1 with 2**e_1*y == 4 mod 9,
then complete r-1 steps retaining residue 1 mod 3. This is possible since
2 generates the units mod 9. For r=0 the point is the actual mantissa of y.
"""

import argparse
from fractions import Fraction
from time import perf_counter


# Each pair gives an empty open interval with the largest multiplicative ratio.
GAPS = {
    3: ((4, 3), (3, 2)),
    4: ((16, 9), (2, 1)),
    5: ((32, 27), (5, 4)),
    6: ((5, 3), (7, 4)),
    7: ((1, 1), (267, 256)),
    8: ((4, 3), (11, 8)),
    9: ((16, 9), (29, 16)),
    10: ((19, 16), (77, 64)),
    15: ((140, 81), (14225, 8192)),
    16: ((140, 81), (14225, 8192)),
    20: ((1040, 729), (1465, 1024)),
    25: ((184549376, 129140163), (1465, 1024)),
    30: ((587202560, 387420489), (12427, 8192)),
    35: ((24313856, 14348907), (217, 128)),
    40: ((1157, 648), (117041, 65536)),
    45: ((37024, 19683), (3853, 2048)),
    50: ((755236864, 387420489), (7985, 4096)),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def mantissa_pair(numerator, denominator):
    """Return a numerator/denominator pair in [1,2), without reducing it."""
    shift = numerator.bit_length() - denominator.bit_length()
    if shift >= 0:
        denominator <<= shift
    else:
        numerator <<= -shift
    if numerator < denominator:
        numerator *= 2
    return numerator, denominator


def odd_cost(seed, budget):
    """Direct forward count, stripping all powers of two after each odd input."""
    value = seed // (seed & -seed)
    for cost in range(budget + 1):
        if value == 1:
            return cost
        if cost < budget:
            numerator = 3 * value + 1
            value = numerator // (numerator & -numerator)
    return None


def starting_mesh(budget, seed_cap, powers3):
    points = {Fraction(1), Fraction(2)}
    for y in range(1, seed_cap + 1, 2):
        cost = odd_cost(y, budget)
        if cost is None:
            continue
        points.add(Fraction(*mantissa_pair(y, 1)))
        if y % 3:
            for r in range(1, budget - cost + 1):
                points.add(Fraction(*mantissa_pair(y, powers3[r])))

    # Distinct fractions with denominators <=D differ by at least 1/D**2.
    # This integer key sorts them exactly without repeated Fraction comparisons.
    max_den = max(point.denominator for point in points)
    scale = max_den * max_den
    return sorted(points, key=lambda f: (scale * f.numerator) // f.denominator)


def search_interval(left, right, budget, powers3):
    """Return an interior closure point, or certify the entire interval empty."""
    an, ad = left.as_integer_ratio()
    bn, bd = right.as_integer_ratio()
    calls = 0

    def visit(y, r):
        nonlocal calls
        calls += 1
        if r and y % 3 == 0:
            return None
        u, v = mantissa_pair(y, powers3[r])
        if an * v < u * ad and u * bd < bn * v:
            return Fraction(u, v)
        if not r:
            return None

        # high=u/v is outside the open interval. Its nearest forbidden band
        # immediately below ends at right if high >= right, at right/2 otherwise.
        # This treats the wrap at 1 by using the preceding dyadic copy.
        bottom_den = bd if u * bd >= bn * v else 2 * bd
        distance_numerator = u * bottom_den - bn * v
        max_width_numerator = u * bottom_den * (powers3[r] - (1 << r))
        # Clear denominators in:
        # high * D/y <= high - bn/bottom_den, initially with e=1.
        scaled_distance = (distance_numerator * y) << r
        e = 1
        while max_width_numerator > scaled_distance:
            source_numerator = (y << e) - 1
            if source_numerator > 3 and source_numerator % 3 == 0:
                point = visit(source_numerator // 3, r - 1)
                if point is not None:
                    return point
            e += 1
            scaled_distance *= 2
        return None

    for r in range(1, budget + 1):
        point = visit(1, r)
        if point is not None:
            return point, calls
    return None, calls


def verify(budget, seed_cap):
    left, right = (Fraction(*pair) for pair in GAPS[budget])
    ratio = right / left
    powers3 = [3**r for r in range(budget + 1)]

    # Lower bound: no tree of depth <=budget contributes inside the alleged gap.
    point, calls = search_interval(left, right, budget, powers3)
    require(point is None, f"gap ({left}, {right}) contains {point}")

    # Independent finite cross-check: direct forward iteration for every
    # integer strictly between these endpoints at dyadic height 2**20.
    scale = 1 << 20
    first = (left.numerator * scale) // left.denominator + 1
    last = (right.numerator * scale - 1) // right.denominator
    for seed in range(first, last + 1):
        require(odd_cost(seed, budget) is None, f"forward counterexample {seed}")

    # Upper bound: start with known closure points, then refine only intervals
    # whose ratios exceed the claimed optimum. Each split inserts a certified
    # interior closure point. An empty work list proves the upper bound.
    mesh = starting_mesh(budget, seed_cap, powers3)
    pending = []
    def add_if_oversized(a, b):
        if b.numerator * a.denominator * ratio.denominator > (
            a.numerator * b.denominator * ratio.numerator
        ):
            pending.append((a, b))
    for a, b in zip(mesh, mesh[1:]):
        add_if_oversized(a, b)
    refinements = 0
    while pending:
        a, b = pending.pop()
        point, visited = search_interval(a, b, budget, powers3)
        calls += visited
        require(point is not None, f"larger empty gap ({a}, {b})")
        require(a < point < b, f"invalid refinement {point} in ({a}, {b})")
        add_if_oversized(a, point)
        add_if_oversized(point, b)
        refinements += 1
    print(f"k={budget}  ratio={ratio}  gap=({left}, {right})  "
          f"mesh={len(mesh)}  refinements={refinements}  "
          f"tree_calls={calls}  forward_checks={max(0,last-first+1)}", flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description="Certify sharp multiplicative gaps at fixed odd budgets.")
    parser.add_argument("budgets", nargs="*", type=int, default=[10, 20, 30, 40, 50])
    parser.add_argument("--seed-cap", type=int, default=65536)
    args = parser.parse_args()
    if args.seed_cap < 1:
        parser.error("--seed-cap must be positive")
    if any(k not in GAPS for k in args.budgets):
        parser.error(f"available budgets: {sorted(GAPS)}")
    started = perf_counter()
    for budget in args.budgets:
        verify(budget, args.seed_cap)
    print(f"Elapsed: {perf_counter()-started:.2f} s", flush=True)
