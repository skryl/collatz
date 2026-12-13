"""Integer certificates for the small ternary inputs to the high-moment proof.

Every probability is enclosed between two integer multiples of 1/SCALE.
No FFT, floating-point arithmetic, or external packages are needed.
"""
from itertools import product

from check import check


SCALE = 2**80


def gap_laws(a, b, depth):
    """Enclose the gap law at p=a/b by peeling one Bernoulli bit."""
    lo, hi = [SCALE], [SCALE]
    for j in range(1, depth + 1):
        size = 3**j
        active = range(2, size, 3)
        x, y = [0]*size, [0]*size
        for t in active:
            k = ((2*t-1)//3) % len(lo)
            x[t] = a*lo[k]
            y[t] = a*hi[k]
        # Lower and upper starting functions enclose every probability.
        # Apply the monotone fixed point equation with outward rounding.
        lo, hi = [0]*size, [SCALE]*size
        double = [(2*t) % size for t in range(size)]
        for _ in range(90):
            lo = [(c + (b-a)*lo[u])//b for c, u in zip(x, double)]
            hi = [(c + (b-a)*hi[u] + b-1)//b for c, u in zip(y, double)]
        check(sum(lo) <= SCALE <= sum(hi), ("mass", j))
        check(all(0 <= l <= h <= l+128 for l, h in zip(lo, hi)), ("width", j))
        yield lo, hi


def cyclic_square(values):
    """Kronecker substitution. Each exact coefficient is <= sum(values)^2."""
    n = len(values)
    bound = sum(values)**2
    width = max(1, (bound.bit_length()+7)//8)
    number = int.from_bytes(b"".join(x.to_bytes(width, "little") for x in values), "little")
    expansion = (number*number).to_bytes(2*n*width, "little")
    c = [int.from_bytes(expansion[i:i+width], "little")
         for i in range(0, len(expansion), width)]
    out = [c[i]+c[i+n] for i in range(n)]
    check(sum(out) == bound, ("convolution", n))
    return out


def total_eighth(values):
    """Numerator over SCALE^8. Parseval after two cyclic squarings."""
    four = cyclic_square(cyclic_square(values))
    return len(values)*sum(x*x for x in four)


def verify():
    for n in range(1, 6):
        for v in product((0, 2, 257), repeat=n):
            direct = [sum(v[j]*v[(i-j) % n] for j in range(n)) for i in range(n)]
            check(cyclic_square(v) == direct, ("packing", v))

    check(262**16*2**30 < 1000**16, "binary bias")
    check(3**6309 < 2**10000 < 3**6310, "tilt")
    # A word of j gaps at any p in [6309,6310]/10000 has at most
    # (6310/6309)^j times its probability at the left endpoint.
    for j, (_, hi) in enumerate(gap_laws(6309, 10000, 6), 1):
        numerator = sum(t*t for t in hi)*6310**(2*j)
        denominator = SCALE**2*6309**(2*j)
        # Collision <= c * 3^(-3j/5). Iterate complete groups of six.
        a, b = (1, 1) if j == 6 else (5, 4)
        check((b*numerator)**5*3**(3*j) <= (a*denominator)**5, ("collision", j))
    print("Verified collision bounds at ternary depths 1 through 6")

    # Centre of the tilt interval. Primitive frequencies are the complement
    # of lifts from depth seven, so the subtracted term uses the lower law.
    layers = list(gap_laws(12619, 20000, 8))
    upper = total_eighth(layers[7][1]) - total_eighth(layers[6][0])
    check(0 <= upper and upper*128**8 < (31*SCALE)**8, "primitive norm")
    # The primitive eighth norm increases by at most
    # 4374^(1/8) * 2*8/(20000*0.6309) < 1/128 on the whole interval.
    check(4374 < 3**8 and 3*2*8*128 < 2*6309, "change of tilt")
    print("Verified the primitive eighth norm is below 1/4 at depth 8")


if __name__ == "__main__":
    verify()
