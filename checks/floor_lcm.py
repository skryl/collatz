"""Exact arithmetic for the log lcm bound in notes/Eight.md."""
from fractions import Fraction
from itertools import accumulate
from pathlib import Path

from check import check


SCALE = 1 << 60
TERMS = 20
CUTOFF = 1 << 18
B = 75_000


def log_ratio(a, b):
    """Enclose SCALE times log((b+a)/(b-a)) for 0<=a<=b/3."""
    check(0 <= 3*a <= b and b > 0, "log argument")
    # The omitted tail is at most 2*(1/3)^(2*TERMS+1)/(1-1/9).
    x, y = a, b
    s = 0
    for j in range(TERMS):
        s += (2*SCALE*x)//((2*j+1)*y)
        x *= a*a
        y *= b*b
    return s, s+TERMS+1


LOG2 = log_ratio(1, 3)


def logs(n):
    r = n.bit_length()-1
    lo, hi = log_ratio(n-2**r, n+2**r)
    return r*LOG2[0]+lo, r*LOG2[1]+hi


def small():
    check(18*SCALE < 8*3**(2*TERMS+1), "log tail")
    # At a prime power p^j the logarithm of the lcm jumps by log p.
    jump = [0]*(CUTOFF+1)
    composite = bytearray(CUTOFF+1)
    for p in range(2, CUTOFF+1):
        if composite[p]:
            continue
        for j in range(p*p, CUTOFF+1, p):
            composite[j] = 1
        power = p
        upper = logs(p)[1]
        while power <= CUTOFF:
            jump[power] = upper
            power *= p
    for n, upper in enumerate(accumulate(jump)):
        check(25*upper <= 26*SCALE*n, ("small lcm", n))
    print(f"Log lcm <= 26n/25 checked through {CUTOFF}")


def large():
    path = Path(__file__).parent/"data"/"floor_weights.txt"
    u = list(map(int, path.read_text().split()))
    check(len(u) == 300 and sum(u) == 0, "floor weights")
    a = [j*v for j, v in enumerate(u, 1)]
    # F(n)-F(n-1) = sum of a_j for j dividing n.
    inc = [0]*(B+1)
    for j, v in enumerate(a, 1):
        for i in range(j, B+1, j):
            inc[i] += v
    minimum = min(accumulate(inc[1:]))
    check(minimum == 99_998_794, ("minimum", minimum))
    check(sum(map(abs, a)) <= 77*minimum, "factorial error weight")
    # -sum u_j log j / minimum, with rounding in the upper direction.
    cost = sum(-v*logs(j)[v < 0] for j, v in enumerate(u, 1))
    mass = sum(max(0, v) for v in a)
    full = Fraction(cost, SCALE*minimum)+Fraction(1111*(minimum+mass), 1000*minimum*(B+1))
    check(full < Fraction(1035, 1000), "upper estimate")
    check(1000*logs(85)[1] < 4444*SCALE, "previous lcm bound")
    check(200*77*(SCALE+logs(CUTOFF)[1]) < SCALE*CUTOFF, "factorial error")
    check(25*logs(48_000_000)[0] > 26*17*SCALE, "integral growth")
    print(f"Floor sum >= {minimum} through {B}, asymptotic coefficient below 1.035")


if __name__ == "__main__":
    small()
    large()
