"""Multiplicity shifts in the ternary primitive shell bound.
Run beside verify_ternary_fourth.py with Python 3.9+ and C++17.
"""

import subprocess
import tempfile
from fractions import Fraction as F
from math import gcd
from pathlib import Path

from verify_ternary_fourth import CPP, PRIMES, check

CPP = (
    CPP[: CPP.index("        u64 diag=0;")]
    + r"""
        std::vector<u64> v2(m/3+DELTAMAX);
        int j=1;
        for(int i=0;i<m/3+DELTAMAX;++i) {
            v2[i]=mul(t[j],t[m-j]);
            j*=2;
            if(j>=m) j-=m;
        }
        std::cout<<P;
        for(int d=0;d<=DELTAMAX;++d) {
            u64 diag=0;
            for(int i=0;i<m/3;++i) diag=add(diag,mul(v2[i],v2[i+d]));
            const u64 total=mul(encode((B+C)*(B+C)*(B+C)*(B+C)),add(diag,diag));
            const u64 value=mul(total,power(encode(m/3),P-2));
            std::cout<<" "<<mul(value,1);
        }
        std::cout<<std::endl;
"""
    + CPP[CPP.index("    }\n};\n\nint main()") :]
)


def evaluate(a, b, depth, prec, dmax):
    c = b - a
    check(0 < a < b and 0 < prec < 64)
    m = 3 ** (depth - 1)
    check(pow(2, m // 3, m) == m - 1 and (m == 3 or pow(2, m // 9, m) != m - 1))
    S = 1 << prec
    check(depth >= 2 and 3 * m + 40 < 2**31 and (c * c + a * b) * S + b * b < 2**64)
    params = (
        f"constexpr int DEPTH={depth}, PREC={prec}, DELTAMAX={dmax};\n"
        f"constexpr u64 A={a}, B={b}, C={c};"
    )
    fields = ""
    for p, g in PRIMES:
        q = 3**20
        check(p < 2**62 and p > max(S, (b + c) ** 4) and p % q == 1 and q * q > p)
        w = pow(g, (p - 1) // q, p)
        check(pow(w, q, p) == 1 and gcd(pow(w, q // 3, p) - 1, p) == 1)
        root = pow(g, (p - 1) // m, p)
        check(pow(root, m, p) == 1 and pow(root, m // 3, p) != 1)
        inv = pow(-p, -1, 2**64)
        check((p * inv + 1) % (2**64) == 0)
        fields += f"Field<{p}ULL,{inv}ULL>::moment(v,{root}ULL);\n"
    src = CPP.replace("//PARAMS", params).replace("//FIELDS", fields)
    with tempfile.TemporaryDirectory() as directory:
        exe = Path(directory) / "atom"
        subprocess.run(
            ["c++", "-std=c++17", "-O3", "-x", "c++", "-", "-o", exe],
            check=True,
            text=True,
            input=src,
        )
        out = subprocess.check_output([exe], text=True).splitlines()
    total = (b + c) * int(out[0])
    scale = b * S
    check(scale <= total <= 2 * scale and len(out) == 1 + len(PRIMES))
    values = [0] * (dmax + 1)
    modulus = 1
    for (p, g), line in zip(PRIMES, out[1:]):
        prime, *res = map(int, line.split())
        check(prime == p and len(res) == len(values))
        for i, x in enumerate(res):
            check(0 <= x < p)
            values[i] += modulus * ((x - values[i]) * pow(modulus, -1, p) % p)
        modulus *= p
    check(all(0 <= v <= 3 * total**4 < modulus for v in values))
    print("Inputs", a, b, depth, prec, dmax, total, scale)
    print("Cross moments", *values, flush=True)
    return values, total, scale


def recurrence(values, total, scale):
    from math import comb

    m = 17
    h = [F(3**m * x, 3 * scale**4) for x in values]
    U = F("0.268572031")
    E = F("0.000000222")
    check(h[0] <= U**4 and max(h) == h[0])
    check(3**m * (total - scale) ** 4 <= scale**4 * E**4)
    D = F(".005203")
    check((U + E) ** 4 <= D)
    L = 45
    p = F(9, 14)
    e = [comb(L + t - 1, t) * p**L * (1 - p) ** t for t in range(151)]
    V = h[0] + sum(
        (1 if d == 0 else 2) * (v - h[0]) * sum(x * y for x, y in zip(e, e[d:]))
        for d, v in enumerate(h)
    )
    q = F(".2711")
    a = q * D - V - (2 * U * E + E**2) ** 2
    check(a > 0 and a * a > 4 * (2 * U * E + E**2) ** 2 * V)
    lam = F("1.002177")
    y = lam ** (-L - 1)
    b = (lam - 1) * lam ** (m - 1) / D
    check(q < b and b * b - (2 * q * y + 1 - y) * b + q * q * y > 0)
    log3 = sum(F(1, 4**j * (2 * j + 1)) for j in range(20))
    u = lam - 1
    check(u - u * u / 2 + u**3 / 3 <= F(".00198") * log3)
    print("Modulation recurrence passed at gamma=.00198")


if __name__ == "__main__":
    recurrence(*evaluate(9, 14, 18, 56, 40))
