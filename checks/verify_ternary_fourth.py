#!/usr/bin/env python3
"""Integer check for primitive fourth Fourier moments of a conditional ternary gap law.

Run python3 verify_ternary_fourth.py. Uses Python 3.9+ and a C++17 compiler
with unsigned __int128 support. No third-party libraries are required.
"""

from fractions import Fraction as F
from math import gcd
from pathlib import Path
import subprocess
import tempfile


PRIMES = [(4611685937820302611,3), (4611685861111045789,2),
          (4611685819269632977,2), (4611685798348926571,2)]

CPP = r"""
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <utility>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;

//PARAMS

// At level l we only store v[r] >= S f_l(3r+2).
// Then S f_l(3r+1) <= (C/B) v[2r mod 3^(l-1)].
std::vector<u64> law() {
    constexpr u64 S = u64(1) << PREC;
    std::vector<u64> prev;
    int m = 1;
    for (int l=1; l<=DEPTH; ++l, m*=3) {
        std::vector<u64> v(m);
        int s=0;
        u64 h=S;
        for (int j=0; j<m+40; ++j) {
            // 4r+2 = s and 2r+1 = z, modulo m.
            const int z=(s + (s%2)*m)/2;
            const int r=(z - 1 + (1-z%2)*m)/2;
            u64 f=0;
            if (l==1) f=B*S;
            else if (z%3==1) f=C*prev[(2*(z/3))%(m/3)];
            else if (z%3==2) f=B*prev[z/3];
            const u64 a=(C*C*h + A*f + B*B-1)/(B*B);
            h=a<S ? a : S;
            s=r;
            if (j>=40) {
                if (v[r] || !h) std::abort();
                v[r]=h;
            }
        }
        prev.swap(v);
    }
    return prev;
}

// In-place base-three digit reversal, shared across the four fields.
void reverse_digits(std::vector<u64>& v) {
    const int m=v.size();
    for (int i=0,r=0; i<m; ++i) {
        if (i<r) std::swap(v[i],v[r]);
        if (i+1<m) {
            int b=m/3;
            while (r/b%3==2) { r-=2*b; b/=3; }
            r+=b;
        }
    }
}

// Residues x are stored as x*2^64 mod P. I = -1/P mod 2^64.
template<u64 P,u64 I> struct Field {
    static u64 add(u64 x,u64 y) { u64 z=x+y; return z>=P ? z-P : z; }
    static u64 sub(u64 x,u64 y) { return x>=y ? x-y : P+x-y; }
    static u64 mul(u64 x,u64 y) {
        const u128 a=u128(x)*y;
        const u64 q=u64(a)*I;
        const u64 r=(a+u128(q)*P)>>64;
        return r>=P ? r-P : r;
    }
    static u64 encode(u64 x) {
        constexpr u64 R=(u128(1)<<64)%P;
        constexpr u64 R2=u128(R)*R%P;
        return mul(x,R2);
    }
    static u64 power(u64 x,u64 j) {
        u64 a=encode(1);
        for (;j;j>>=1,x=mul(x,x)) if (j&1) a=mul(a,x);
        return a;
    }
    static void moment(const std::vector<u64>& v,u64 primitive) {
        const int m=v.size();
        const u64 root=encode(primitive), cube=power(root,m/3);
        std::vector<u64> t(m), w(m/3), ww(m/3);
        for (int i=0;i<m;++i) t[i]=encode(v[i]);
        for (int b=1; b<m; b*=3) {
            const u64 omega=power(root,m/(3*b));
            u64 z=encode(1);
            for (int i=0; i<b; ++i,z=mul(z,omega)) {
                w[i]=z;
                ww[i]=mul(z,z);
            }
            for (int j=0; j<m; j+=3*b) for (int i=0; i<b; ++i) {
                const u64 a=t[j+i], x=mul(w[i],t[j+i+b]), y=mul(ww[i],t[j+i+2*b]);
                const u64 s=add(x,y), h=sub(mul(cube,sub(x,y)),y);
                t[j+i]=add(a,s);
                t[j+i+b]=add(a,h);
                t[j+i+2*b]=sub(a,add(s,h));
            }
        }
        u64 diag=0;
        for (int i=1; i<m; ++i) if (i%3) {
            const u64 a=mul(t[i],t[m-i]);
            diag=add(diag,mul(a,a));
        }
        const u64 total=mul(encode((B+C)*(B+C)*(B+C)*(B+C)),diag);
        const u64 value=mul(total,power(encode(m/3),P-2));
        std::cout << P << " " << mul(value,1) << std::endl;
    }
};

int main() {
    auto v=law();
    u64 sum=0;
    for (u64 z:v) {
        if (z>UINT64_MAX-sum) std::abort();
        sum+=z;
    }
    std::cout << sum << std::endl;
    reverse_digits(v);
    //FIELDS
}
"""


def check(condition):
    if not condition:
        raise ArithmeticError('certificate check failed')


def evaluate(a,b,depth,prec,upper,error,s,gamma):
    c=b-a
    check(0<a<b and 0<prec<64)
    m=3**(depth-1)
    S=1<<prec
    check(depth>=2 and 3*m+40 < 2**31 and (c*c+a*b)*S+b*b < 2**64)
    params=(f'constexpr int DEPTH={depth}, PREC={prec};\n'
            f'constexpr u64 A={a}, B={b}, C={c};')
    fields=''
    for p,g in PRIMES:
        q=3**20
        check(p<2**62 and p>max(S,(b+c)**4) and p%q==1 and q*q>p)
        w=pow(g,(p-1)//q,p)
        check(pow(w,q,p)==1 and gcd(pow(w,q//3,p)-1,p)==1)
        root=pow(g,(p-1)//m,p)
        check(pow(root,m,p)==1 and pow(root,m//3,p)!=1)
        inv=pow(-p,-1,2**64)
        check((p*inv+1)%(2**64)==0)
        fields+=f'Field<{p}ULL,{inv}ULL>::moment(v,{root}ULL);\n'
    src=CPP.replace('//PARAMS',params).replace('//FIELDS',fields)
    with tempfile.TemporaryDirectory() as directory:
        exe=Path(directory)/'atom'
        subprocess.run(['c++','-std=c++17','-O3','-x','c++','-','-o',exe],
                       check=True,text=True,input=src)
        out=subprocess.check_output([exe],text=True).splitlines()
    total=(b+c)*int(out[0])
    scale=b*S
    check(scale<=total<=2*scale and len(out)==1+len(PRIMES))
    value,modulus=0,1
    for (p,g),line in zip(PRIMES,out[1:]):
        prime,x=map(int,line.split())
        check(prime==p and 0<=x<p)
        value+=modulus*((x-value)*pow(modulus,-1,p)%p)
        modulus*=p
    check(0<value<=3*total**4<modulus)
    print('Gap parameter',F(a,b))
    print('Gap count',depth,'conditional digits',depth-1,'scale',scale)
    print('Scaled total',total)
    print('Scaled primitive fourth moment times 3/M',value)
    check(F(m*value,3*scale**4)<=upper**4)
    check(F(m*(total-scale)**4,scale**4)<=error**4)
    check(s*(1+s)**(depth-2)>=(upper+error)**4)
    log3=sum(F(1,4**j*(2*j+1)) for j in range(20))
    check(s-s*s/2+s**3/3 <= gamma*log3)
    print('Bounds on fourth roots',upper,error)
    print('Growth increment',s)
    print('Certified loss at most',gamma)


if __name__=='__main__':
    evaluate(20,33,16,51,F(99,500),F(1,100000),
             F(769,500000),F(7,5000))
    evaluate(14,23,17,55,F(3267994561,20000000000),F(11901,100000000000),
             F(7053639,10000000000),F(1604559,2500000000))
    evaluate(11,18,17,56,F(84978398941,500000000000),F(11841,200000000000),
             F(206029,250000000),F(3749169,5000000000))
    evaluate(5,8,18,58,F(1992669611,10000000000),F(113,2000000000),
             F(24037,15625000),F(1399207,1000000000))
    evaluate(9,14,18,56,F(13428601533,50000000000),F(55441,250000000000),
             F(9635573,2000000000),F(10937021,2500000000))
