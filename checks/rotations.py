"""Check the high-moment recurrence without computing any complex roots.

Inputs are exact rational laws. A dictionary stores integer numerators on a
pair of cyclic groups. Their sum is the common denominator.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache

from check import check


def square_law(v, size, other):
    out = Counter()
    for (x, a), p in v.items():
        for (y, b), q in v.items():
            out[(x+y) % size, (a+b) % other] += p*q
    return out


def convolve_copies(v, count, size, other):
    while count > 1:
        v = square_law(v, size, other)
        count //= 2
    return v


def step_law(base, size):
    a = 5-base
    if base == 2:
        return ((0, 1 % size, 37), (1, pow(a, -1, size), 63))
    # Fold an unbounded geometric gap into one full period of the multiplier.
    period = 2*size//3
    return [(1, pow(a, -j, size), 63*37**(j-1)*100**(period-j))
            for j in range(1, period+1)]


@lru_cache(maxsize=None)
def joint(base, length, precision):
    """Law of (X_length, a^(-S_length) mod base^precision)."""
    if length == 0:
        return Counter({(0, 1 % base**precision): 1})
    size, other = base**length, base**precision
    out = Counter()
    steps = step_law(base, max(size, other))
    for (x, r), value in joint(base, length-1, precision).items():
        for bit, u, weight in steps:
            out[(u*(bit+base*x)) % size, (u*r) % other] += weight*value
    return out


def distribution(base, length):
    return Counter({x: w for (x, _), w in joint(base, length, 0).items()})


@lru_cache(maxsize=None)
def total_moment(base, depth, order):
    size = base**depth
    v = convolve_copies(joint(base, depth, 0), order//2, size, 1)
    return Fraction(size*sum(w*w for w in v.values()), v.total()**2)


def primitive(base, depth, order):
    return total_moment(base, depth, order)-total_moment(base, depth-1, order)


def difference(base, depth):
    v = distribution(base, depth)
    out = Counter()
    for x, p in v.items():
        for y, q in v.items():
            out[(x-y) % base**depth] += p*q
    return out


def rotated(base, length, m, d, keep):
    # Use the same dilation for the two independent members of a difference.
    size, other = (base**length if keep else 1), base**m
    delta = difference(base, m)
    v = Counter()
    for (x, u), p in joint(base, length, m).items():
        for y, q in delta.items():
            v[x % size, (u*y) % other] += p*q
    return convolve_copies(v, d, size, other)


def primitive_at(v, x, base, m):
    size = base**m
    coarse = sum(v[x, y] for y in range(0, size, size//base))
    return Fraction(size*v[x, 0] - (size//base)*coarse, v.total())


def check_projection(base, length, m, order):
    size = base**length
    v = rotated(base, length, m, order//2, True)
    f = [size*primitive_at(v, t, base, m) for t in range(size)]
    w = convolve_copies(joint(base, length, 0), order//2, size, 1)
    g = [Fraction(size*w[t, 0], w.total()) for t in range(size)]
    A = total_moment(base, length, order)
    D = primitive(base, m, order)
    inner = sum(a*b for a, b in zip(f, g))/size
    check(sum(b*b for b in g) == size*A, "Parseval")
    check(all(0 <= a <= D*b for a, b in zip(f, g)), "fine projection")
    check(primitive(base, length+m, order) <= inner, "lift sum")
    for J in range(1, length+1):
        Q = primitive_at(rotated(base, J, m, order//2, False), 0, base, m)
        check(0 <= Q <= D, "dilated moment")
        width = base**(length-J)
        for t in range(width):
            check(sum(f[t::width]) <= Q*sum(g[t::width]), "coarse projection")
        small = total_moment(base, length-J, order)
        check(inner <= 2*Q*small+D*(A-small), "recurrence")
    return length


if __name__ == "__main__":
    tests = 0
    for b in (2, 3):
        for l in range(1, 4):
            for m in (1, 2):
                for q in (2, 4, 8):
                    tests += check_projection(b, l, m, q)
    print("Verified", tests, "exact projections and recurrences")
