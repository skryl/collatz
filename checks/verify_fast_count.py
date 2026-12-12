"""Exact finite inequalities for CollatzFastCount.md and CollatzFastCountRefinement.md."""

from fractions import Fraction as Q


# depth, z, r, comparison, number of integer power iterations
LEFT = (8, Q("0.96349"), Q("0.11798820"), "upper", 450)
CENTER = (8, Q("0.96352"), Q("0.117883948"), "lower", 450)
RIGHT = (8, Q("0.96355"), Q("0.11777964"), "upper", 470)
LONG = (11, Q("0.695"), Q("1.85"), "upper", 50)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def certify_weights(depth, z, r, direction, iterations):
    """Find positive integer weights, then check the exact residue inequalities."""
    modulus = 3**depth
    stride = modulus // 3
    denominator = z.denominator**2 * r.denominator
    single = z.numerator * z.denominator * r.denominator
    branch = z.numerator**2 * r.numerator
    units = [(v, 2*v % modulus) for v in range(modulus) if v % 3]
    children = [(v, (2*v - 1)//3 % stride) for v in range(modulus)
                if v % 9 in (2, 8)]
    require(direction in ("upper", "lower"), "unknown direction")
    extreme = max if direction == "upper" else min

    def numerator(weights):
        result = [0] * modulus
        for v, doubled in units:
            result[v] = single * weights[doubled]
        for v, w in children:
            result[v] += branch * extreme(
                weights[w], weights[w + stride], weights[w + 2*stride])
        return result

    weights = [10**17 if v % 3 else 0 for v in range(modulus)]
    for _ in range(iterations):
        weights = [x // denominator for x in numerator(weights)]

    # Independent final pass, using all three lifts of the parent and
    # comparing rational expressions after clearing their denominators.
    for v, doubled in units:
        require(weights[v] > 0, f"nonpositive weight at {v}")
        for lift in (v, v + modulus, v + 2*modulus):
            total = single * weights[doubled]
            if (2*lift - 1) % 3 == 0:
                child = (2*lift - 1)//3
                if child % 3:
                    total += branch * weights[child % modulus]
            difference = denominator * weights[v] - total
            if direction == "lower":
                difference = -difference
            require(difference > 0, f"failed comparison at {lift}")
    print(f"{direction} z={z}, r={r}: verified {3*len(units)} lifted unit residues")


def log_interval(x):
    """Exact rational lower and upper bounds for ln(x), x >= 1."""
    require(x >= 1, "invalid logarithm input")
    # ln x = 2 atanh((x-1)/(x+1)); the tail is bounded by a geometric series.
    y = (x - 1) / (x + 1)
    terms = 100
    partial = sum(2*y**(2*i+1)/(2*i+1) for i in range(terms))
    error = 2*y**(2*terms+1)/((2*terms+1)*(1-y*y))
    return partial, partial + error



HIGH = (8, Q("0.96358"), Q("0.117675405"), "lower", 475)
HIGH_RIGHT = (8, Q("0.96361"), Q("0.11757112"), "upper", 500)
MASS = Q("0.99999865")
RESERVE = Q("0.00000001")
ROTATION_CAP = Q("0.0000000001")
SMALL_RESERVE = Q("0.0000000001")
SMALL_CAP = Q("0.000000000001")


def check_reserve(reserve, cap, alpha_hi):
    require(0 < cap < reserve < 1, "reserve parameters")
    require(3*cap * 10 * alpha_hi < reserve, "routing time reserve")
    require(7*cap < reserve, "rotation height reserve")


def certify_exponents():
    _, right_z, right_r, _, _ = RIGHT
    _, long_z, long_r, _, _ = LONG
    bounds = ((LEFT,CENTER,RIGHT,Q("28.389"),Q("28.433")),
              (RIGHT,HIGH,HIGH_RIGHT,Q("28.436"),Q("28.481")))
    for left, middle, right, low, high in bounds:
        _, zl, rl, _, _ = left
        _, z, r, _, _ = middle
        _, zr, rr, _, _ = right
        require(zl < z < zr, "bias ordering")
        require((z/zl)**low.numerator * (r/rl)**low.denominator < 1,
                "short-word tail")
        require((z/zr)**high.numerator * (r/rr)**high.denominator < 1,
                "long-word tail")
        for b in (low,high):
            require((right_z/z)**b.numerator * (right_r/r/MASS)**b.denominator > 1,
                    "mass comparison")

    ln2_lo, ln2_hi = log_interval(Q(2))
    ln6_lo, ln6_hi = log_interval(Q(6))
    alpha_lo, alpha_hi = ln6_lo / ln2_hi, ln6_hi / ln2_lo
    require(Q("28.433") < 11*alpha_lo < 11*alpha_hi < Q("28.436"), "clock target")
    check_reserve(RESERVE, ROTATION_CAP, alpha_hi)
    check_reserve(SMALL_RESERVE, SMALL_CAP, alpha_hi)

    upper = (Q("1.1") * log_interval(1 / right_z)[1] / ln2_lo
             + Q("0.1") * log_interval(1 / right_r)[1] / ln6_lo)
    lower = (1-RESERVE)*(Q("1.1") * log_interval(1 / right_z)[0] / ln2_hi
             + Q("0.1") * log_interval(MASS / right_r)[0] / ln6_hi)
    require(upper < Q("0.17830193"), "upper exponent")
    require(lower > Q("0.17830184"), "lower exponent")
    smaller = lower * (1-SMALL_RESERVE) / (1-RESERVE)
    require(smaller > Q("0.17830185"), "lower exponent with smaller reserve")

    long_a = log_interval(1 / long_z)[1] / ln2_lo
    long_b = log_interval(long_r)[0] / ln6_hi
    require(log_interval(1 / long_z)[0] / ln2_hi >
            log_interval(long_r)[1] / ln6_lo, "wrong sign for endpoint")
    require(Q("3.6")*long_a - Q("2.6")*long_b < Q("0.9971"),
            "long-deadline exponent")
    print("Verified tails and exponents using only rational comparisons")
    print(f"Lower exponent, rounded: {float(lower):.11f}")
    print(f"Lower exponent with smaller reserve, rounded: {float(smaller):.11f}")
    print(f"Upper exponent, rounded: {float(upper):.11f}")


def refined_row(i):
    """Return the depth-10 row indexed by i in {-2,-1,0,1,2}."""
    z = Q("0.96354966") + i*Q("0.0000068")
    shift = Q("0.000000008") * (1 if i % 2 else -1)
    r = 3*(1-z)*(1+shift)/z**2
    return 10, z, r, "lower" if i % 2 else "upper", 750


def log_bounds(x):
    if x >= 1:
        return log_interval(x)
    lo, hi = log_interval(1/x)
    return -hi, -lo


def certify_refinement():
    mass = Q("0.99999993")
    _, z0, r0, _, _ = refined_row(0)
    windows = [(-1, Q("28.4245"), Q("28.4344")),
               (1, Q("28.4348"), Q("28.4447"))]
    ln2_lo, ln2_hi = log_interval(Q(2))
    ln6_lo, ln6_hi = log_interval(Q(6))
    target_lo, target_hi = 11*ln6_lo/ln2_hi, 11*ln6_hi/ln2_lo
    require(windows[0][2] < target_lo < target_hi < windows[1][1],
            "refined clock target")
    require(target_hi - windows[0][1] < Q(".05") and
            windows[1][2] - target_lo < Q(".05"), "block discrepancy")
    for i, low, high in windows:
        _, zl, rl, _, _ = refined_row(i-1)
        _, z, r, _, _ = refined_row(i)
        _, zr, rr, _, _ = refined_row(i+1)
        require(0 < zl < z < zr < 1 and 0 < low < high, "refined ordering")
        # Rational intervals for the logs avoid very large integer powers.
        require(log_bounds(r/rl)[1] + low*log_bounds(z/zl)[1] < 0,
                "refined short-word tail")
        require(log_bounds(r/rr)[1] + high*log_bounds(z/zr)[1] < 0,
                "refined long-word tail")
        for b in (low, high):
            require(log_bounds(r0/r/mass)[0] + b*log_bounds(z0/z)[0] > 0,
                    "refined mass comparison")
    upper = (Q("1.1") * log_interval(1/z0)[1]/ln2_lo
             + Q("0.1") * log_interval(1/r0)[1]/ln6_lo)
    base = (Q("1.1") * log_interval(1/z0)[0]/ln2_hi
            + Q("0.1") * log_interval(mass/r0)[0]/ln6_hi)
    lower = (1-RESERVE)*base
    smaller = (1-SMALL_RESERVE)*base
    require(upper < Q("0.1783019193"), "refined upper exponent")
    require(lower > Q("0.178301913"), "refined lower exponent")
    require(smaller > Q("0.178301915"), "refined lower with smaller reserve")
    print("Verified refined tails and exponents using only rational comparisons")
    print(f"Refined lower exponent, rounded: {float(lower):.12f}")
    print(f"Refined lower with smaller reserve, rounded: {float(smaller):.12f}")
    print(f"Refined upper exponent, rounded: {float(upper):.12f}")


if __name__ == "__main__":
    for certificate in (LEFT, CENTER, RIGHT, HIGH, HIGH_RIGHT, LONG):
        certify_weights(*certificate)
    certify_exponents()
    for index in range(-2, 3):
        certify_weights(*refined_row(index))
    certify_refinement()
