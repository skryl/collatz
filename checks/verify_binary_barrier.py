"""Exact binary sixth-difference certificates for CollatzStrongBarrier.md.

Run with Python 3.9+ using only the standard library.
"""
from fractions import Fraction as F


def check(ok):
    if not ok:
        raise ArithmeticError("certificate inequality failed")


def law(m,a,b):
    """Integer law of V_m at Bernoulli probability a/b, scaled by b^m."""
    w=[1]
    for _ in range(m):
        N=2*len(w)
        x=[0]*N
        inv=pow(3,-1,N)
        for i,c in enumerate(w):
            x[2*i]=(b-a)*c
            x[((2*i+1)*inv)%N]=a*c
        w=x
    check(sum(w)==b**m)
    return w


def differences(w):
    """Convolution with the reflected law by integer polynomial packing."""
    n=len(w)
    norm=sum(w)**2
    k=(norm.bit_length()+7)//8
    def pack(l):
        return int.from_bytes(b''.join(x.to_bytes(k,'little') for x in l),'little')
    data=(pack(w)*pack([w[0]]+w[:0:-1])).to_bytes(2*n*k,'little')
    def coeff(i):
        return int.from_bytes(data[i*k:(i+1)*k],'little')
    d=[coeff(i)+coeff(i+n) for i in range(n)]
    check(sum(d)==norm and d[0]==sum(x*x for x in w))
    return d


def certificate(a,b,eta,gamma=None,m=16):
    f=law(m,a,b)
    d=differences(f)
    n=2**m
    m2=sum((x-y)**2 for x,y in zip(d[:n//2],d[n//2:]))
    # Sort squared transforms on valuation classes in the first half.
    odd=[(x-y)**2 for x,y in zip(d[:n//2],d[n//2:])]
    even=[(x+y)**2 for x,y in zip(d[:n//2],d[n//2:])]
    def ordered(q):
        return [q[0]]+[t for i in range(m-1)
                       for t in sorted(q[2**i::2**(i+1)])]
    w=sum(x**3+15*x**2*y+15*x*y**2 for x,y in zip(ordered(odd),ordered(even)))
    den=b**(2*m)
    D=F(n*m2,2*den**2)
    delta=F(n**5*w,32*den**6)
    q=6*eta*F(693147,10**6)
    lam=1+q+q**2/2+q**3/6
    cap=(lam-1)*lam**(m-1)
    print('p=',a,b,'m=',m,flush=True)
    # The a posteriori comparisons below use fractions. All numeric
    # approximations in printed output are for readability only.
    print('upper increment',float(delta),'allowed',float(cap),flush=True)
    check(delta<=cap)
    if gamma is not None:
        print('binary primitive',float(D),'allowed',float(gamma*F(693147,10**6)),flush=True)
        check(D<=gamma*F(693147,10**6))


def logs(x):
    check(x>=1)
    u=F(x-1,x+1)
    q=sum((2*u**j/j for j in range(1,100,2)),F(0))
    return q, q+2*u**101/(101*(1-u*u))


def rates():
    l,L=logs(2)
    r,R=logs(3)
    check(l>F(693147,10**6))
    A,B=F(63092975357,10**11),F(63092975358,10**11)
    check(A<l/R and L/r<B)
    hmin=(A*logs(1/B)[0]+(1-B)*logs(1/(1-A))[0])/L
    hmax=(B*logs(1/A)[1]+(1-A)*logs(1/(1-B))[1])/l
    kappa=F(50044,10**6)
    check(1-hmax>kappa)
    p=[F(14,23),F(9,14),F(81,125)]
    c=[F(t,10**6) for t in [1508,445,915]]
    for x,v in zip(p,c):
        check((B*logs(1/x)[1]+(1-A)*logs(1/(1-x))[1])/l-hmin<=v)
    q=[logs(x/(1-x)) for x in p]
    lam=F(402174,10**6)
    check(q[0][1]/r<lam)
    eta0,eta2=F(48,10**6),F(1810,10**6)
    gb,g0,g1=F(10,10**6),F(68,10**5),F(4375,10**6)
    check((2*q[1][0]+q[2][0])/(3*R)>=lam+F(5,36)+g1/6)
    cstar=F(1633,10**6)
    check(c[0]+(eta0+g0)/6<=cstar)
    check((2*c[1]+c[2])/3+(eta2+g1)/6<=cstar)
    eps=F(1,10**7)
    z=kappa+2*c[0]-3*cstar-gb/12-10*eps
    check(F(3,7)*z-c[0]>=F(1913,100000))
    check(lam+F(3,7)*z<=F(423,1000))
    print('Certified gain before rounding',F(3,7)*z-c[0])
    print('Barrier penalty before rounding',lam+F(3,7)*z)


if __name__=='__main__':
    rates()
    certificate(9,14,F(1,100),F(4375,10**6),12)
    certificate(14,23,F(48,10**6),F(10,10**6))
    certificate(81,125,F(1810,10**6))
