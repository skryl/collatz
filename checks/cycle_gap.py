"""Integer certificates for the analytic proof in notes/CycleRange.md.

All bounds, including the four rational approximations, are checked by
integer inequalities. This script does not look for cycles.
"""
from fractions import Fraction
from math import gcd, lcm

from check import check


def multiply(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out


def polynomial():
    p = [1]
    for a, b, n in ((-2, 1, 2), (-3, 1, 3), (-4, 1, 2), (-12, 5, 1)):
        for _ in range(n):
            p = multiply(p, [a, b])
    check(sum(abs(a)*3**j for j, a in enumerate(p)) == 88200*3**4, "coefficient")
    check(all(a % (12**(4-i)) == 0 for i, a in enumerate(p[:4])), "denominators")
    # For r/100 <= x <= (r+1)/100 put x=(r+(r+1)y)/(100*(1+y)).
    # Clear by (100*(1+y))^8. All coefficients are nonnegative.
    for r in range(200, 400):
        terms = []
        for j in range(9):
            term = [1]
            for _ in range(j):
                term = multiply(term, [r, r+1])
            for _ in range(8-j):
                term = multiply(term, [100, 100])
            terms.append(term)
        for sign in (-1, 1):
            for j in range(9):
                coefficient = terms[4][j]+sign*308*sum(p[i]*terms[i][j] for i in range(9))
                check(coefficient > 0, ("integral majorant", r, sign, j))
    print("Polynomial majorant checked on 200 subintervals")


def lcm_bound():
    g = [i-i//2-i//3-i//5+i//30 for i in range(30)]
    check(min(g) == 0 and max(g) == 1 and g[1:6] == [1]*5, "floor function")
    # Instead of recomputing the same lcm power between prime powers,
    # update both sides only at a jump.
    x = 1
    for k in range(1, 20001):
        old = x
        x = lcm(x, k)
        if x != old:
            check(x**4 <= 85**k, ("lcm", k))
    alpha = 2**15 * 3**10 * 5**6 // 30
    check(3*85**25 > 5*alpha**4, "factorial ratio")
    n = 20000
    check((9*n*n)**120*85**900*3**n < 5**n, "lcm base")
    check(3*(n+1)**240 < 5*n**240, "lcm growth")
    print("LCM bound checked through 20000 and at the induction threshold")


def log_bounds(b, precision):
    """Return integer bounds on 2^precision * log((b+1)/(b-1)), b>=2."""
    scale = 1 << precision
    total = 0
    terms = precision//2 + 2
    power = b
    for j in range(terms):
        total += (2*scale)//((2*j+1)*power)
        power *= b*b
    check(2*scale*b*b < power*(b*b-1), "log tail")
    return total, total+terms+1


def certificates():
    lo2, hi2 = log_bounds(3, 2048)
    lo3, hi3 = log_bounds(2, 2048)
    check(lo3 > 2**2048, "log 3")
    check(1054*hi2 < 665*lo3 and
          25000*(665*hi3-1054*lo2) < lo3 and gcd(665, 1054) == 1, "rotation")
    check(13**50000 < 3**3643 * 12**50000, "arc")
    check(1054*(Fraction(3643, 50000)+2*Fraction(1, 2**14)
                +Fraction(3, 10**7)+Fraction(1, 25000)) < 77, "visits")
    check(7500000**3 * 85**37 < 308**37, "power exponent")
    check(48 * 7500000**2 * 8**12 * 2 < 2**90, "absolute constant")
    check(77*40 < 1054*3 and
          3*1054*(12000-1-90) > 40*(15*1054+77*12002), "width")
    p = Fraction(lo2, hi3)
    k = 12000
    while k > 64:
        exponent = 15 + (77*(k+2)+1053)//1054
        a = p.limit_denominator(2**(exponent+15))
        r, q = a.numerator, a.denominator
        check(gcd(r, q) == 1 and q > 2**exponent, ("fraction", exponent))
        delta = max(r*hi3-q*lo2, q*hi2-r*lo3)
        check(delta * (1 << (exponent+1)) < lo3, ("spacing", exponent))
        # m < (2/3) T q < 2^(exponent+bitlength(q)).
        bound = exponent+q.bit_length()
        check(bound < k, "contraction")
        print(f"bit length <= {k}, period < 2^{exponent},"
              f" denominator has {q.bit_length()} bits, new bit length <= {bound}")
        k = bound
    check(k <= 64, "final width")


if __name__ == "__main__":
    polynomial()
    lcm_bound()
    certificates()
