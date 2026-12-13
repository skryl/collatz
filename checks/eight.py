"""Certificates for the eight-term proof. Run floor_lcm.py separately."""
from fractions import Fraction as F
from math import comb, factorial, gcd
from itertools import product

from check import check
from cycle_gap import log_bounds
from sumset import C, H


def local_tests():
    """The three carry transitions, independently of the Lean proofs."""
    for gap, scale in ((2, 3), (3, 9), (5, 27)):
        for b, tail in product(range(-8, 9), range(-16, 17)):
            if tail % scale or (gap == 2 and abs(tail) > 8):
                continue
            carry = b + (2**gap)*(tail//scale)
            check(abs(carry) <= 16, ("carry bound", gap, b, tail))
            if gap == 5 or (gap == 3 and abs(tail) <= 8):
                check(carry == b, ("forced equality", gap, b, tail))
    # The symmetrized energy on one bit, including all ordered pairs of tuples.
    check(sum(comb(8, j)**2 for j in range(9)) == comb(16, 8), "energy")
    check(2**(16*20) < 2**47*comb(16, 8)**20, "energy exponent")
    print("Three backward transitions and single-bit energy checked")


def constants(lo2, hi2, lo3, hi3):
    check(630925*hi3 < 10**6*lo2 and 10**5*hi2 < 63093*lo3, "slope")
    check(1054*hi2 < 665*lo3 and 25000*(665*hi3-1054*lo2) < lo3, "rotation")
    check(gcd(665, 1054) == 1 and 1054*10**7 < 3*2**35, "local error")
    check(10*hi3 < 11*(1 << 4096), "ln 3")
    check(10*243*4700 > 11*1024000, "wall margin")
    check(4700*124 < 10**6, "arc margin")
    check(1024*1000-243 > 4210*243 and 421**10 > 3**3 * 300**10, "lower wall")
    check(38*13093 < 50*10000 and 1024*11*8 < 243*10*38, "labels")
    arc = F(3093, 10000)+F(1, 38)+F(1, 25000)+F(3, 10**7)
    check(1054*arc < 354 and 354*80 < 1054*27, "arc visits")
    # At k=36, T<=51*2^(27*33/80). Both comparisons improve thereafter.
    check(51**160*2**(54*33) < (3*2**35)**80, "square of period")
    check(2**(1024+36) < 3**1024 and
          (51*3*10**6)**80*2**(27*33) < (2*2*3*2**35)**80, "absolute drift")
    check(F(27, 80)+F(1, 1024) < 1, "drift growth")
    d = 48_000_000
    check((d*H)**2*d**19 < C**19, "power separation")
    check(48*(d*H)**2*8**10 < 2**240, "power constant")
    check(factorial(8)*10000**8 < 2**122, "eight-term cost")
    rate = F(47, 20)*F(3093, 10000)+F(8, 1024)
    check(rate < F(735, 1000) and 122+F(47, 20)*(10+6*F(3093, 10000)) < 151,
          "width")
    check((8-F(735, 1000)*F(21, 2))*1536 > 151+241*F(735, 1000), "initial bound")
    print("Rotation, bit cost and initial denominator cap verified")


def finish():
    lo2, hi2 = log_bounds(3, 4096)
    lo3, hi3 = log_bounds(2, 4096)
    constants(lo2, hi2, lo3, hi3)
    p = F(lo2, hi3)
    exponent = 1536
    while exponent > 21:
        for shift in range(1, 16):
            c = p.limit_denominator(1 << (exponent+shift))
            a, b = c.numerator, c.denominator
            delta = max(a*hi3-b*lo2, b*hi2-a*lo3)
            if b > 2**exponent and (2 << exponent)*delta < lo3:
                break
        else:
            raise ArithmeticError(f"no rational certificate at {exponent}")
        check(gcd(a, b) == 1, "reduced")
        k = ((b*(2 << exponent))//3).bit_length()
        print(f"exponent {exponent}, denominator has {b.bit_length()} bits, k <= {k}")
        nxt = ((51**80 << (27*(k-3))).bit_length()+79)//80
        check(nxt < exponent, "strict contraction")
        exponent = nxt
    # Two pairs of Farey neighbors. No fraction between them has a
    # denominator smaller than the sum of their denominators.
    for a, b, c, d, bound, k in (
        (190537, 301994, 7*190537+111202, 7*301994+176251, 2**21, 40),
        (79335, 125743, 111202, 176251, 301993, 35),
    ):
        check(c*b-a*d == 1 and b+d > bound, "neighbors")
        check(c*lo3 > d*hi2 and b*lo2 > a*hi3, "bracket")
        # If r/q<=a/b, then q ln 2-r ln 3 >= (q/b)(b ln 2-a ln 3).
        check(1000*3*2**k*(b*lo2-a*hi3) > 631*b*2**4096, "minimum")
        print(f"q <= {bound} forces m < 2^{k}")
    check(51**80*2**(27*37) < 301994**80, "transition to second pair")


if __name__ == "__main__":
    local_tests()
    finish()
