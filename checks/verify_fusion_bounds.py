"""Exact checks and small examples for the block merger notes.

This checks numerical margins and finite identities only. The analytic
arguments in the accompanying notes establish the asymptotic bounds.
"""

from fractions import Fraction as Q
from collections import Counter


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def margins():
    # 44 ln 2 - 26.7 ln 3 > 1 using e < 3, and the union tail exponent.
    require(2**440 > 3**277, "slope margin")
    require(2*Q("4.7")**2 > 44, "union tail")
    # Each root here has an exact rational upper bound.
    lo, hi = Q(".965937"), Q("1.020481")
    require(lo**20 > Q(1, 2) and hi**20 > Q(3, 2), "twentieth roots")
    require(Q(".38")*lo + Q(".62")*hi < Q(".9998"), "offset moment")
    lo, hi = Q(".707107"), Q("1.224745")
    require(lo**2 > Q(1, 2) and hi**2 > Q(3, 2), "square roots")
    require((lo+hi)/2 < Q(".966"), "fair hold drift")
    r = Q(".9")
    require((r*lo+hi/r)/2 < 1, "fair move drift")
    cost = Q("4.5")/60*(Q("9.5")+Q(1, 60))
    require(cost < Q(".72"), "active time")
    require(1-Q(".72")/(1-Q(44, 250)) > Q(".1"), "probability margin")
    require(2*30 <= 250 and 4*30**2 == 3600, "tilt")
    require((Q(1, 2)+Q("4.7")/250)*250 < 130, "fixed count")
    print("Numerical merger margins passed using rational bounds.")


# The cross-products use natural logs. Each enclosure uses positive
# atanh series terms with a rational geometric upper bound on the tail.
def log_bounds(x):
    require(x >= 1, "log argument")
    t = (x-1)/(x+1)
    n = 100
    lo = sum(2*t**(2*i+1)/(2*i+1) for i in range(n))
    return lo, lo + 2*t**(2*n+1)/((2*n+1)*(1-t*t))


def entropy_root():
    l2, h2 = log_bounds(Q(2))
    l3, h3 = log_bounds(Q(3))
    ql, qu = Q("0.18928962491523"), Q("0.18928962491524")
    def f(q, i):
        return q*(log_bounds(1/q)[i] + (l3, h3)[i]) + (1-q)*log_bounds(1/(1-q))[i]
    require(f(ql, 1) < l2 and f(qu, 0) > h2, "entropy root")
    xi_lo, xi_hi = 1-qu*h3/l2, 1-ql*l3/h2
    require(Q(".6999830427337") < xi_lo < xi_hi < Q(".6999830427339"), "xi")
    require(xi_hi < Q(".70"), "strict exponent")
    require(1+l3/h2/xi_hi > Q("3.26428699548"), "shortcut time")
    require(1+(1+l3/h2)/xi_hi > Q("4.69289"), "ordinary time")
    require(xi_hi/(1+l3/h2)/10 < Q(".02707904051"), "fast run exponent")
    print("Entropy root and strict exponent below 0.70 certified.")



def directed_and_stride():
    l2, h2 = log_bounds(Q(2))
    l3, h3 = log_bounds(Q(3))
    a0, a1 = l3/h2, h3/l2
    d0, d1 = 1-a1/2, 1-a0/2
    require(Q(".2075187496394") < d0 < d1 < Q(".2075187496395"), "subspace ceiling")
    require(1/d1 > Q("4.8188416793"), "odd count")
    require(2/d1-1 > Q("8.6376833586"), "shortcut clock")
    require(3/d1-1 > Q("13.4565250379"), "ordinary clock")
    require(d1/(1+a0)/10 < Q(".008027922"), "deadline ceiling")
    # Elementary value r_c = (1+c)/(2d), c = d/(d+alpha).
    c0, c1 = d0/(d0+a1), d1/(d1+a0)
    r0 = (1+c0)/(2*d1)
    require(r0 > Q("2.6883637853") and 2*r0-c1 > Q("5.260955788"), "elementary time")
    require(1/r0 < Q(".371974") and 1/r0/(1+a0)/10 < Q(".014389899"), "elementary ceiling")
    require((Q(4,5)*log_bounds(Q(5,4))[0]+Q(1,5)*log_bounds(Q(5))[0])/h2 > Q(".72"), "deletion entropy")
    require(d1/(1+a0)/8 < Q(".0101"), "deletion exponent")
    print("Both stride estimates, deadlines, and sparse deletion margins passed.")
    s, x = Q("41.7"), Q(".6091")
    # I(x) = log(2) - H(x), with entropy in nats.
    require(s*(l2-x*log_bounds(1/x)[1]-(1-x)*log_bounds(1/(1-x))[1]) > 1, "Chernoff")
    require(s*(l2-x*h3) > 1, "crossing")
    gap, mid = Q("5.271"), Q("1.915")
    require(s*(x-Q(1,2))+1/(2*l2) < gap, "range")
    require((s*(x-Q(1,2))-1/(2*h2))/2 < mid, "midpoint")
    for b, n, r in [(Q("3.84"), Q(62), Q(33)), (Q(4), Q(63), Q("33.5"))]:
        require((Q(1,2)+1/(2*b)+Q(".0005"))*a1 < 1, "interval slope")
        require(s+b*gap < n and n/2+mid < r, "group time and odd count")
    require(gap < Q("5.28") and Q("5.28")*h2 < Q("3.66") < Q(3600,250), "fair mass")
    bias = Q("17.9")
    require(bias/150 < Q(".12"), "fair hold moment")
    require(Q("4.5")/(2*bias)*(Q("5.28")+1/(2*bias)) < Q(".67"), "biased time")
    require(1-Q(".67")/(1-s/150) > Q(".06"), "nonvanishing success probability")
    require(Q("5.29")*2*bias < 190 and Q("3.66")*150 < 550, "probability constants")
    print("Directed merger constants passed, including the time 62 and count 33 coefficients.")


def word(n, t):
    x, k, intercept = n, 0, 0
    for j in range(t):
        if x % 2:
            k += 1
            intercept = 3*intercept + (1 << j)
            x = (3*x+1)//2
        else:
            x //= 2
    require(x*(1 << t) == n*3**k + intercept, "affine word")
    return x, k


def finite_counts(t):
    size = 1 << t
    # Include a second period for runs crossing the residue boundary.
    table = [word(n, t) for n in range(2*size)]
    for n, (x, k) in enumerate(table[:size]):
        require(table[n+size] == (x + 3**k, k), "binary lift")
    require(Counter(k for x, k in table[:size])[0] == 1, "even word")
    lengths = [1]*size
    length = 1
    for n in range(2*size-2, -1, -1):
        length = 1 + length if table[n] == table[n+1] else 1
        if n < size:
            lengths[n] = length
    stats = {}
    for d in (2, 3, 4, 8, 16, 32):
        count = sum(v >= d for v in lengths)
        require(count <= size, "cylinder bound")
        if d >= size:
            require(count == 0, "opposite-parity representatives")
        stats[d] = count
    return max(lengths), stats


if __name__ == "__main__":
    margins()
    entropy_root()
    directed_and_stride()
    previous = {d: 0 for d in (2, 3, 4, 8, 16, 32)}
    print("shortcut time | maximum block length | successful anchors for D = 2,3,4,8,16,32")
    for t in range(1, 17):
        longest, stats = finite_counts(t)
        require(all(stats[d] >= 2*previous[d] for d in stats), "persistence")
        print(t, longest, *stats.values(), sep="  ")
        previous = stats
