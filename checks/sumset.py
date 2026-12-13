"""Integer certificates for notes/Sumset.md, with no floating-point tests."""
from fractions import Fraction
from math import factorial, gcd
from itertools import product

from check import check
from cycle_gap import log_bounds, multiply


FACTORS = ((-2, 1, 8), (-3, 1, 13), (-4, 1, 9), (-12, 5, 3), (-24, 11, 1))
C = 54_000_000_000
D = 160_000_000
H = 1_788_600_993_782_400_000_000


def subst(factors, den, r):
    """Clear (den*(1+y))^degree after using x=(r+(r+1)y)/(den*(1+y))."""
    p = [1]
    for a, b, n in factors:
        for _ in range(n):
            p = multiply(p, [a*den + b*r, a*den + b*(r+1)])
    return p


def majorant(den=100):
    p = [1]
    for a, b, n in FACTORS:
        for _ in range(n):
            p = multiply(p, [a, b])
    check(len(p) == 35, "degree")
    check(all(a % (12**(17-i)) == 0 for i, a in enumerate(p[:17])), "denominators")
    check(sum(abs(a)*3**i for i, a in enumerate(p)) == H*3**17, "coefficient")
    for r in range(2*den, 4*den):
        x = subst(((0, 1, 17), (1, 0, 17)), den, r)
        y = subst(FACTORS, den, r)
        check(all(a > C*abs(b) for a, b in zip(x, y)), ("majorant", r, den))
    check(85**17 < D**4, "lcm growth")
    check((D*H)**3 * D**35 < C**35, "exponent")
    check(48*(D*H)**2*8**12 < 2**240, "absolute constant")
    print(f"Degree 34 majorant checked on {2*den} subintervals")


def blocks():
    for n in (1, 2, 3):
        modulus = 2**(5 + 3*(n-1))
        weights = [9**(n-1-j)*8**j for j in range(n)]
        zeros = 0
        for digits in product(range(-13, 14), repeat=n):
            value = sum(a*b for a, b in zip(weights, digits))
            if value % modulus == 0:
                check(value == 0, ("bad block", digits))
                zeros += 1
        print(f"{n} dates, {27**n} choices, {zeros} exact cancellations")
    check(81*8+72*7+64*14 == 2048, "fourteen digits")


def close_gap():
    precision = 6656
    lo2, hi2 = log_bounds(3, precision)
    lo3, hi3 = log_bounds(2, precision)
    check(2**precision < lo3 and 10*hi3 < 11*2**precision, "ln 3")
    check(630925*hi3 < 1000000*lo2 and 100000*hi2 < 63093*lo3, "slope")
    check(1054*hi2 < 665*lo3 and 25000*(665*hi3-1054*lo2) < lo3, "rotation")
    check(72*1262 < 91000 and 4*11*16 < 10*72, "labels")
    eta = Fraction(1, 10**7)
    check(3*(2**35)*eta > 1054, "initial error")
    arc = Fraction(262, 1000) + Fraction(2, 72) + 3*eta + Fraction(1, 25000)
    check(1054*arc < 306 and 306*24 < 7*1054, "visits")
    # k>=36. The factor 2^(k/1024) is less than 3/2 at the first k.
    check(2**36 * 2**1024 < 3**1024 and
          (91*3*10**6)**24 * 2**(7*32) < (2*3*2**35)**24, "period error")
    check(Fraction(7, 24)+Fraction(1, 1024) < 1, "period growth")
    check(4400*104 < 10**6, "band margin")
    check(3*(2**35) > 10**6, "slope error")
    check(52*factorial(13)*10000**13 < 2**211, "moment cost")
    slope = 13-Fraction(38, 3)*(1+Fraction(13, 1024))
    check(slope*3072 == 530 and 211+240+Fraction(13*241, 1024) < 530, "initial bound")
    p = Fraction(lo2, hi3)
    exponent = 3072
    while True:
        for shift in range(1, 16):
            a = p.limit_denominator(1 << (exponent+shift))
            r, q = a.numerator, a.denominator
            delta = max(r*hi3-q*lo2, q*hi2-r*lo3)
            if q > 2**exponent and delta*(2 << exponent) < lo3:
                break
        else:
            raise ArithmeticError(f"no separating fraction at {exponent}")
        check(gcd(r, q) == 1, "reduced")
        k = (q*(2 << exponent)//3).bit_length()
        print(f"reduced period <= 2^{exponent}, denominator has {q.bit_length()}"
              f" bits, minimum has <= {k} bits")
        if k <= 35:
            break
        bound = (91**24 << (7*(k-4))).bit_length()
        nxt = (bound+23)//24
        check(nxt < exponent, "strict contraction")
        exponent = nxt


if __name__ == "__main__":
    majorant()
    blocks()
    close_gap()
