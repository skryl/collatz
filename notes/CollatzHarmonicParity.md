# A single parity with harmonic weights

**Result.** Let $T$ be the shortcut Collatz map. Continue after hitting 1. Write
$$
 b_j(n)=2(T^j n\bmod 2)-1,\qquad
 H_m=\frac1m\sum_{n=1}^{2^m}\frac{b_m(n)}n,\qquad
 c=\ln 2-\tfrac12\ln 3>0 .
$$
The sign is positive at an odd input. The factor $1/m$ normalizes by the bit length. For the [natural density](CollatzNaturalDensity.md) $h$ of positive integers reaching 1, [Lean proves](../formal/Collatz/HarmonicBound.lean)
$$
       \frac{c}{4}(1-h)\le\liminf_m H_m\le
       \limsup_m H_m\le c(1-h).                               \tag{1}
$$

In particular each of the following is equivalent to the ordinary Collatz conjecture.

* $H_m\to0$.
* $\liminf_m H_m\le0$.
* For all natural $d,K$ there is an integer $m\ge K$, $m>0$, with
$$
                   d\sum_{n=1}^{2^m}\frac{b_m(n)}n<m.           \tag{2}
$$

The [statement audit](../formal/Audit.lean) expands the last comparison and both maps. The finite test observes just one bit per start. It still takes work to compute that bit. **The upper comparison (2) remains open.**

## 1. A stronger identity

Two starts are in the same component if their forward orbits meet, possibly at different times. Let $a_z$ be the natural density of the component with least member $z$, or zero if $z$ is not such a member. Then $\sum a_z=1$, $a_1=h$, and each nonempty positive component has positive density. These facts follow from [the component law](../formal/Collatz/BranchComponents.lean). Put
$$
     f_m(n)=\frac1m\sum_{0\le j<m} b_j(n)
           =\frac{2Q_m(n)-m}{m}.
$$
Here $Q_m$ counts odd inputs. The [exact formula](../formal/Collatz/HarmonicExact.lean) is
$$
              H_m=c\sum_z a_z f_m(z)+o(1).                    \tag{3}
$$
No convergence of the individual averages on the right is assumed. In the component of 1 they tend to zero. On any failing component the [affine bound](CollatzParityTest.md) gives
$$
    4m f_m(z)> m-5(1+\lfloor\log_2 z\rfloor).
$$
Using $|f_m|\le1$, truncate to finitely many components before taking limits to get (1). Lean also proves (1) directly via the finite lower boundary in §4. Finally $h=1$ is equivalent to universal convergence. The positive density of every nonempty component is important at this step.

## 2. Sum the difference along one step

For a function $g$ and positive integers $A\le B$, write
$$
 J(g;A,B)=\sum_{A\le n<B}\frac{g(n)}n,\qquad
 L(g;A)=J(g;A,2A)-\tfrac12 J(g;A,3A).
$$
To keep track of the ternary restriction define
$$
 E_m(y)=(3\mathbf{1}_{y\equiv2\bmod3}-1)f_m(y).
$$
The [finite estimate](../formal/Collatz/HarmonicFlow.lean) is
$$
 \left|\frac{J(b_m;2A,2B)}m-
   \left(L(f_m;A)-L(f_m;B)+\frac{J(E_m;3A,3B)}2\right)\right|
   \le \frac2A.                                               \tag{4}
$$

Indeed $b_m(n)/m=f_m(Tn)-f_m(n)+b_0(n)/m$. Sum against $1/n$ on $[2A,2B)$. For the pair $2x,2x+1$ with $A\le x<B$, the two images are $x$ and $3x+2$. Replace the weight $1/(2x+1)$ at the second image $y=3x+2$ by $3/(2y)$. Including the two initial parities, the exact remainder for that pair is
$$
          \frac{f_m(3x+2)}{(2x+1)(6x+4)}
                -\frac1{2mx(2x+1)}.
$$
Its absolute value is at most $2/x-2/(x+1)$. The two image sums after the replacement are
$$
 \tfrac12 J(f_m;A,B)+
 \tfrac12 J(f_m;3A,3B)+\tfrac12 J(E_m;3A,3B).
$$
Subtracting $J(f_m;2A,2B)$ and collecting terms gives (4).

## 3. Control the progression error uniformly in time

For all sufficiently large $N$ the [prefix estimate](../formal/Collatz/HarmonicPrefix.lean) gives
$$
     \left|\sum_{0\le n<N}E_m(n)\right|
                 \le\frac{32N}{\lfloor\log_2 N\rfloor^4}
                 \qquad\text{for every }m\ge1.                 \tag{5}
$$
Use the schedule from [the proof of natural density](CollatzNaturalDensity.md) at $R=2\lfloor N/3\rfloor$. It supplies integers $t,M$ with $M\ge1$ and
$$
 P=2^t M\le N/3<P+2^t,\qquad
     \mathrm{Digit.total}(t,0)+1/M\le\lfloor\log_2 R\rfloor^{-4}.
$$
Here the first term in the error bounds the difference between the mean of any $[0,1]$-valued test of $T^t n$ on $0\le n<3P$ and the mean on the residue $2\bmod3$ in that range.

Split $Q_m(n)$ as $Q_{\min(m,t)}(n)+Q_{(m-t)_+}(T^t n)$. The first summand, and the constant in $f_m$, are periodic modulo $2^t$. Their contribution to the weighted sum on $[0,3P)$ vanishes because each residue modulo $2^t$ meets all three classes modulo 3 equally often. The second summand divided by $m$ is a bounded test as above. The factor 2 in $f_m$ gives the bound $2N\,\mathrm{Digit.total}(t,0)$. The final incomplete period has length at most $N/M$ and $|E_m|\le2$. Use $\lfloor\log_2 N\rfloor\le2\lfloor\log_2 R\rfloor$ to obtain (5).

On any subinterval of $[2^k,2^{k+1})$, partial summation gives a bound $O(k^{-4})$ for the corresponding harmonic sum. Starting at an arbitrary $A$ and summing these bounds proves
$$
                 \sup_{B\ge A,\,m\ge1}|J(E_m;A,B)|\to0.        \tag{6}
$$
The [formal summation lemma](../formal/Collatz/HarmonicSum.lean) allows any family satisfying (5) with a common constant.

## 4. Evaluate the two boundaries

Choose $B=2^{m-1}$. The mean of $|f_m|$ over its period $2^m$ is at most $1/\sqrt m$ by the variance of the binomial law. The interval $[B,3B)$ has exactly this length. The weights in $L$ have absolute value $1/(2n)$ on that interval. In particular the [upper boundary](../formal/Collatz/HarmonicHigh.lean) is at most $2/\sqrt m$ in absolute value. Removing the missing terms below $2A$ and at $2^m$ costs at most $(2A+1)/m$ in $H_m$.

At the lower boundary let $z(n)$ be the least member of the component of $n$ and put $g_m(n)=f_m(z(n))$, with $z(0)=0$. The two orbits meet after fixed time shifts, so $g_m(n)-f_m(n)\to0$ for every fixed $n$. Thus replacing $f_m$ by $g_m$ in $L(f_m;A)$ costs $o(1)$ for fixed $A$ as $m\to\infty$. The advantage is that $g_m(Tn)=g_m(n)$ exactly.

Write $\bar g_A=A^{-1}\sum_{0\le n<A}g(n)$. The [uniform estimate for invariant means](../formal/Collatz/HarmonicFlat.lean), applied to $(1+g)/2$, followed by partial summation gives, for $d=2,3$,
$$
              J(g;A,dA)=(\ln d)\bar g_A+o(1)
$$
as $A\to\infty$, uniformly over invariant $|g|\le1$. In particular $L(g_m;A)=c\bar g_{m,A}+o(1)$ uniformly in $m$, with $\bar g_{m,A}$ the mean of $g_m$. Combining with (4) and (6) gives the [order of limits](../formal/Collatz/HarmonicIdentity.lean)
$$
  \forall\varepsilon>0\ \ \forall A\text{ sufficiently large}\
  \ \forall m\text{ sufficiently large depending on }A,\quad
                 |H_m-c\bar g_{m,A}|\le\varepsilon.
$$
One can also replace $g_m$ by $f_m$ here.

The empirical frequencies of the least members on $[0,A)$ converge coordinatewise to $a_z$, including $a_0=0$. Both distributions have total mass 1. Restricting to a finite set carrying all but $\varepsilon$ of the limiting mass proves convergence in $\ell^1$. This [last step](../formal/Collatz/HarmonicMixture.lean) lets the bounded test $z\mapsto f_m(z)$ vary with $m$. It proves (3).

## 5. Finite checks and another formulation

The [checker](../checks/verify_harmonic.py) verifies the pair remainder, (4) and the upper boundary with rational arithmetic. It independently compares the sums through $m=12$ with [fixed-point enclosures](../checks/verify_harmonic.cpp) obtained by rounding each weight down at scale $10^{17}$. The absolute error in $H_m$ is at most $2^m/(10^{17}m)$. In the [recorded range](../checks/results/harmonic.txt) $1\le m\le26$ all odd $m$ give negative values. Infinitely many such signs would suffice for (2). The finite data give no proof of that assertion.

Here is a paper reformulation of the remaining cancellation problem. Set $M=2^{m+1}$ and let
$$
       c_m(k)=M^{-1}\sum_{x=0}^{M-1}(-1)^{T^m x}e^{-2\pi i kx/M}.
$$
Lifting by $2^m$ changes the endpoint by $3^{Q_m(x)}$, flipping its parity. Hence only odd $k$ occur. For odd $k$,
$$
 c_0(1)=1,\qquad
 c_{m+1}(k)=\tfrac12\left(c_m(k)+e^{2\pi i r/(2M)}c_m(r)\right),
 \qquad 3r\equiv k\bmod 2M .
$$
Even starts give the first term. For odd starts $2x+1$ the change of variable $y=3x+2\bmod M$ gives the phase $e^{2\pi i(4r-k)/(2M)}=e^{2\pi i r/(2M)}$.

The sum of $b_m$ on any interval is bounded in absolute value by $M$ by periodicity and zero mean. Partial summation therefore permits extending the sum in $mH_m$ to infinity at cost $O(1)$. Fourier inversion, $b_m(x)=-(-1)^{T^m x}$ and the series for the principal logarithm give
$$
   mH_m=\Re\sum_{\substack{1\le k<M\\ k\ \mathrm{odd}}}
              c_m(k)\log(1-e^{2\pi i k/M})+O(1).
$$
The recurrence gives an independent way to express the required upper bound. Establishing it still requires cancellation across frequencies.
