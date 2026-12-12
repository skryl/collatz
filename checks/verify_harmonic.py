"""Check the exact rational boundary relation and enclose larger harmonic sums."""

import os
import subprocess
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory

from verify_bias import run, step


def check_flow(m):
    B = 1 << (m - 1)
    f = [F(2 * run(n, m)[1] - m, m) for n in range(3 * B)]
    sign = [2 * (run(n, m)[0] % 2) - 1 for n in range(2 * B + 1)]

    def J(a, b):
        return sum((f[n] / n for n in range(a, b)), F())

    def L(a):
        return J(a, 2 * a) - J(a, 3 * a) / 2

    def err(a, b):
        return sum(
            (((3 if n % 3 == 2 else 0) - 1) * f[n] / n for n in range(a, b)), F()
        )

    for n in range(1, 2 * B):
        assert m * (f[step(n)] - f[n]) == sign[n] - (2 * (n % 2) - 1)
    for A in sorted({1, 2, 3, B // 3, B // 2, B - 1, B}):
        if not 1 <= A <= B:
            continue
        left = sum((F(sign[n], m * n) for n in range(2 * A, 2 * B)), F())
        right = L(A) - L(B) + err(3 * A, 3 * B) / 2
        remainder = sum(
            (
                f[3 * i + 2] / ((2 * i + 1) * (6 * i + 4))
                - F(1, m * 2 * i * (2 * i + 1))
                for i in range(A, B)
            ),
            F(),
        )
        assert left - right == remainder
        assert abs(left - right) <= F(2, A) - F(2, B)
    assert L(B) ** 2 * m <= 4
    return sum(F(sign[n], m * n) for n in range(1, 2 * B + 1))


def main():
    with TemporaryDirectory() as d:
        binary = Path(d) / "harmonic"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                str(Path(__file__).with_suffix(".cpp")),
                "-o",
                str(binary),
            ],
            check=True,
        )
        result = subprocess.check_output([binary], text=True)
    rows = result.splitlines()[1:]
    assert len(rows) == 26
    for i, row in enumerate(rows, 1):
        m, lo, hi, den = map(int, row.split()[:4])
        assert m == i and den == m * 10**17
        if m <= 12:
            exact = check_flow(m)
            assert F(lo, den) <= exact <= F(hi, den)
    print(result, end="")


if __name__ == "__main__":
    main()
