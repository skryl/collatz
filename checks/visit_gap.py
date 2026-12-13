"""Rational checks for the cycle occupation bound of notes/HighVisits.md."""
from fractions import Fraction as F
from math import gcd

from check import check
from cycle_gap import log_bounds


def thresholds():
    # Bound -log_2(1-beta), with beta=2^-13, and -log_2(1-g).
    check(8192**5000 < 2 * 8191**5000, "coding loss")
    check(10000**5000 < 2 * 9999**5000, "population loss")
    check((F(77, 1054)+F(16, 10000))*F(10000, 9999) < F(747, 10000), "long blocks")
    check((F(2, 19)+F(16, 10000))*F(10000, 9999) < F(107, 1000), "short blocks")
    check(19*(F(3643, 50000)+2*F(1, 128)+2*F(1, 800)+F(1, 640)+F(1, 80))
          < 2, "short grid")
    check(F(15, 3*4096) < F(1, 800) and F(19, 3*4096) < F(1, 640), "drift")
    check(8+F(1, 5000)+48*F(107, 1000) < F(66, 5) and 2**66 < 10000**5, "period")
    check((F(9, 4)*4096+1)*10000 < 10000*9999, "small heights")
    check(F(40, 3)*F(747, 10000) < 1 and
          79999 > 90 + F(40, 3)*(16+80002*F(747, 10000)), "first contraction")
    print("Both grid and coding budgets checked")


def contraction():
    lo2, hi2 = log_bounds(3, 16384)
    lo3, hi3 = log_bounds(2, 16384)
    check(19*hi2 < 12*lo3 and 80*(12*hi3-19*lo2) < lo3 and gcd(12, 19) == 1,
          "short rotation")
    p = F(lo2, hi3)
    k = 80000
    while k > 46:
        e = 16 + (747*(k+2)+9999)//10000
        if e <= 22:
            q = 16483927
            r = round(q*p)
        else:
            a = p.limit_denominator(1 << (e+15))
            r, q = a.numerator, a.denominator
        delta = max(r*hi3-q*lo2, q*hi2-r*lo3)
        check(gcd(r, q) == 1 and q > 2**e and delta * (1 << (e+1)) < lo3,
              ("approximation", e))
        bound = e+q.bit_length()
        check(bound < k, ("decrease", e))
        print(k, e, q.bit_length(), bound)
        k = bound


if __name__ == "__main__":
    thresholds()
    contraction()
