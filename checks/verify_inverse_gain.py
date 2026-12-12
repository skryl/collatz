"""Integer check of the extra-lookahead bound in the inverse-slope note.

The finite W=22 bias certificate itself is an external input. This check
uses only its reported gain and span, and does not reconstruct that table.
"""
from fractions import Fraction
import numpy as np


# The final gap to -1 is 2 or 3, matching either terminal unit class.
def terminal_routes():
    cost = np.array([100, 2, 3], dtype=np.int64)
    for depth in range(2, 11):
        modulus = len(cost)
        units = np.arange(3 * modulus, dtype=np.int64)
        units = units[units % 3 != 0]
        next_cost = np.full(3 * modulus, 100, dtype=np.int64)
        for gap in range(1, 26):
            numerators = (1 << gap) * units - 1
            mask = numerators % 3 == 0
            roots = units[mask]
            successors = (numerators[mask] // 3) % modulus
            next_cost[roots] = np.minimum(next_cost[roots], gap + cost[successors])
        cost = next_cost
    maximum = int(cost[units].max())
    assert maximum == 25
    print("Ternary precision 10, maximum terminal cost", maximum)


# The first 12 odd inverses use 30 shortcuts, allowing final doublings.
# At total s store the minimum of 2^s times the affine pullback of 39.
def initial_routes():
    assert Fraction(3, 2) ** 9 < 39
    inf = 1 << 54
    bound = np.full((31, 3), inf, dtype=np.int64)
    bound[:, 1:] = 39
    for depth in range(1, 13):
        modulus = bound.shape[1]
        units = np.arange(3 * modulus, dtype=np.int64)
        units = units[units % 3 != 0]
        if depth == 12:
            units = units[(units % 9 == 2) | (units % 9 == 8)]
        next_bound = np.full((31, 3 * modulus), inf, dtype=np.int64)
        for gap in range(1, 32 - depth):
            numerators = (1 << gap) * units - 1
            mask = numerators % 3 == 0
            roots = units[mask]
            successors = (numerators[mask] // 3) % modulus
            for total in range(depth - 1 + gap, 31):
                remain = total - gap
                values = (1 << remain) + 3 * bound[remain, successors]
                next_bound[total, roots] = np.minimum(next_bound[total, roots], values)
        bound = next_bound
    maximum = int(bound[30, units].max())
    assert maximum == 369270821 and maximum * 8 < 3 * (1 << 30)
    print("Ternary precision 13, eligible roots", len(units), "maximum numerator", maximum)


def gain():
    # a=3-2sqrt(2) solves a^2-6a+1=0.
    # Thus 2(5-a)^2=(7-a)^2, exactly the two extremal cases.
    assert (2*5**2 - 7**2, -4*5 + 2*7, 2-1) == (1, -6, 1)
    assert 8 < 9 and 8 > (3 - Fraction(1, 3))**2
    theta = Fraction(569908, 10**6) + Fraction(90000000, 3 * 10**12)
    span = Fraction(13537636, 10**6)
    assert theta == Fraction(569938, 10**6)
    j = 163
    assert (j - 55) // 2 + 3 - (55 - 22) == 24
    extra = theta * (24 * theta - span) / (j * 3**(j + 1 - 22))
    assert extra > Fraction(8, 10**72)
    print("Strict lower increment over 0.569938 exceeds 8 times 10^-72")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    terminal_routes()
    initial_routes()
    gain()
