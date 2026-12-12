"""Verify the two-step inverse-tree bound in CollatzFastWindowBarrier.md.

Run with Python 3. All comparisons used in the proof use integer or rational
arithmetic. The printed decimal weight is for readability.
"""

from fractions import Fraction


def two_step_weight(residue, z):
    """Sum z**(e+f+2) over successive inverse moves with unit outputs."""
    numerator = Fraction(0)
    # 2 has orders 18 modulo 27 and 6 modulo 9. The first inverse needs
    # its input modulo 27 so that its output is determined modulo 9.
    for e in range(1, 19):
        product = (2**e * residue) % 27
        if product % 9 not in (4, 7):
            continue
        intermediate = (product - 1) // 3
        for f in range(1, 7):
            if (2**f * intermediate) % 9 in (4, 7):
                numerator += z ** (e + f + 2)
    return numerator / ((1 - z**18) * (1 - z**6))


def main():
    z = Fraction(193, 200)
    weights = {
        residue: two_step_weight(residue, z)
        for residue in range(1, 27)
        if residue % 3
    }
    maximum = max(weights.values())
    maximizers = [r for r, weight in weights.items() if weight == maximum]
    if maximizers != [2] or maximum >= 83:
        raise ArithmeticError("The claimed maximum fails verification")

    # E = (11/10) log_2(200/193) + (1/20) log_6(maximum).
    # The integer comparisons bound the two logarithms separately.
    if 200**5000 >= 193**5000 * 2**257 or 83**1000 >= 6**2467:
        raise ArithmeticError("The logarithm bounds fail verification")
    bound = Fraction(11, 10) * Fraction(257, 5000)
    bound += Fraction(1, 20) * Fraction(2467, 1000)
    if bound >= Fraction(1799, 10000):
        raise ArithmeticError("The exponent bound fails verification")

    z_longer = Fraction(23, 30)
    cycle = max(z_longer + z_longer**2, 1 + z_longer**5,
                z_longer**3 + z_longer**4)
    if z_longer**2 * cycle >= 1 - z_longer**6:
        raise ArithmeticError("The auxiliary weighted branching is not contracting")
    if 30**2600 >= 2**997 * 23**2600:
        raise ArithmeticError("The longer-deadline exponent check failed")

    print(f"Maximum two-step weight: {float(maximum):.9f} at residue 2 mod 27")
    print(f"Certified exponent < {bound} < 1799/10000")


if __name__ == "__main__":
    main()
