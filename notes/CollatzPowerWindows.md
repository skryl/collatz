# A power improvement for the location of fast Collatz runs

Let $C$ be the ordinary Collatz map, sending even $n$ to $n/2$ and odd $n$ to $3n+1$. Let $\tau(n)$ denote its first hitting time of 1, equal to infinity on failure. Write $T$ for the shortcut map, which divides $3n+1$ by 2 immediately on an odd input. Put $\alpha=\log_2 3$. Unmarked logarithms are natural.

**Theorem.** There are absolute constants $\delta,\kappa,b,c,A>0$ such that for each sufficiently large integer $K$ and every real $X\ge 2^{3K}$ the following holds. Let $q$ be the largest continued-fraction denominator of $\alpha$ at most $\kappa K$. Inside
$$
                        (X,\ X+AX/q^{1+\delta}]
$$
there are at least $2^{cK}$ pairwise disjoint runs of $\lfloor\exp(b\sqrt K)\rfloor$ consecutive positive integers. All their members, across the entire selection, first reach 1 at **one ordinary time** $h\le\log_2 X+K$.

The previous construction in this project used the denominator $q\exp(b_1\sqrt{\log q})$. Here we choose a larger seed scale of order $q^{1+\delta}$. Each ideal rotated point is rounded up to an integer in a chosen residue class. The gaps between rounded points are small powers of $q$. Their low binary digits are well distributed, which lets us find a rounded point with the same early orbit as a nearby fast seed. This replaces the need for a whole interval of consecutive fast seeds at the larger scale. The gain $\delta$ depends on constants in the source results and is not evaluated numerically. [Previous construction](CollatzRoutedFastRuns.md)

At budgets $K=\lceil q_0/\kappa\rceil$ for convergent denominators $q_0$, this gives interval length $O(X/K^{1+\delta})$, uniformly in every $X\ge2^{3K}$. At all sufficiently large budgets it gives $O(X/K^{(1+\delta)/4.116201})$ using the 2018 linear-form estimate. Using instead the irrationality-measure bound in Chudnovsky's October 2026 preprint gives $O_a(X/K^a)$ for each $0<a<(1+\delta)/2$, including **some exponents strictly greater than $1/2$**. Indeed, $\|m\alpha\|\gg m^{-\nu}$ implies that the denominator following $q$ is $O(q^\nu)$, while it exceeds $\kappa K$. The 2018 estimate gives $\nu=4.116201$ and Chudnovsky permits each fixed $\nu>2$. [Bondareva, Luchin and Salikhov, Theorem 1](https://www.chebsbornik.ru/jour/article/download/422/362) · [Chudnovsky, Theorem 11.1](https://arxiv.org/abs/2610.28079)

## 1. Two inputs about fast seeds

Mazur's fast-start estimate gives absolute constants $p,A_0,\lambda_0>0$ with the following property. For every sufficiently large real $U$ there is an octave $[Y,2Y)$ with $\lambda_0 U\le Y\le U$ containing at least $pY$ integers that reach 1 by ordinary time $A_0\log U$. Indeed, in Mazur's count below $\lfloor U\rfloor$ discard starts below a sufficiently small fixed fraction of $U$ and choose one of the finitely many dyadic octaves covering the remainder. Call an integer meeting this fixed deadline fast. [Mazur, Theorem 1.1](https://proofatlas.ai/formalizations/positive-density-log-time-collatz/)

Two shortcut trajectories have **balanced fusion** by time $a$ if their values and their numbers of odd inputs agree at time $a$. For each integer shift $d$ and positive integer $a$, the fraction of starting residues modulo $2^a$ for which the pair $n,n+d$ fails this test is at most
$$
                 C_{\rm pair}\sqrt{\frac{1+\log(1+|d|)}{a}} .
$$
This is the uniform pair tail with the exact binary cylinder interpretation. A negative shift can also be handled by translation of the residues for its absolute value. If both starts are at least $Y$ and $2^a<Y$, each remains above 1 through its first $a$ shortcut steps. On success the ordinary elapsed times to their common endpoint agree, since each shortcut odd input adds exactly one to that time. The two first-hit times therefore agree, including the possibility of infinity. [Leen, Theorem 2.11 and the binary cylinder dictionary](https://doi.org/10.5281/zenodo.23268751)

## 2. The rotated points and their low binary digits

Fix a convergent $p'/q$ of $\alpha$, any real $\theta$ and an exponent $0<\delta\le1/1000$ to be chosen. Set $U=q^{1+\delta}$, take $Y$ as in Section 1, and write $W=Y/q\asymp q^\delta$. Consider the list of real numbers
$$
             Y2^{\{\theta+j\alpha\}},\qquad 0\le j<q.
$$
Here $\{x\}$ denotes fractional part. Write $q\theta=b_0+a_0$, with $b_0$ integral and $0\le a_0<1$, and put $\lambda=q^2(\alpha-p'/q)$, so $|\lambda|<1$. The index $j_i$ is the unique integer in $[0,q)$ with $b_0+p'j_i\equiv i\bmod q$. Hence $j_i/q=\{\phi+i\sigma\}$ for suitable $\phi,\sigma$ independent of $i$. One can take $\sigma$ to be an inverse of $p'$ modulo $q$ divided by $q$, and $\phi=-b_0\sigma$. Omit $i=0,q-1$ to avoid wrapping at the ends of the octave. The remaining points are exactly
$$
 y_i=Y\,2^{(i+a_0+\lambda\{\phi+i\sigma\})/q},\qquad 1\le i\le q-2 .
$$
Each logarithmic coordinate differs from $i/q$ by at most $2/q$. Thus every real $y\in[Y,2Y)$ is within $10W$ of one of the $y_i$, for large $q$, by the mean value theorem.

Put $\rho=1/50$, $a=\lfloor\rho\log_2 q\rfloor$, $P=2^a$ and $L=6P$. We claim that for every interval $I$ on the unit circle,
$$
 \frac{1}{q-2}\#\{1\le i\le q-2:\{y_i/L\}\in I\}
               = |I|+o(1/P)
 \tag{1}
$$
uniformly in $I,\theta$ and the allowed $Y$. Use half-open intervals throughout. In particular this estimate controls arcs of length $1/P$ at *all* locations, which is needed after selecting a rounded seed's residue.

**Proof.** Write $e(x)=\exp(2\pi i x)$, $D=\lfloor q^{1/4}\rfloor$ and $H=\lfloor q^{1/25}\rfloor$. Divide the indices into complete blocks of length $D$ with first index $i_m=1+mD$. The last incomplete block costs $O(D/q)$ in any normalized count. Write $\phi_m=\{\phi+i_m\sigma\}$, $r_k=\{k\sigma\}$ and $\omega_m=(\log 2)W2^{i_m/q}$. For $0\le k<D$, Taylor expansion gives a real $A_m$ independent of $k$ with
$$
 y_{i_m+k}
 = A_m+\omega_m\big(k+\lambda r_k-\lambda\mathbf1_{r_k\ge1-\phi_m}\big)
        +O(WD^2/q).
$$

For $1\le h\le H$ and a fixed subset $E$ of the $D$ positions let
$$
 S_m(E)=\sum_{k\in E}e\big((h/L)\omega_m(k+\lambda r_k)\big).
$$
Then
$$
 \mathop{\rm avg}_m |S_m(E)|^2
 \ll |E|\left(1+\frac L{hW}\log(2D)+\frac {hW}L\frac{D^3}{q}\right).
 \tag{2}
$$
In the square expansion the terms with $|k-l|\le1$ cost $O(|E|)$. For $|k-l|\ge2$ put $\Delta=k-l+\lambda(r_k-r_l)$, so $|\Delta|\asymp|k-l|$. The average over the grid $i_m/q$ differs from the integral of
$$
            e\big((hW/L)(\log 2)2^x\Delta\big),\qquad 0\le x\le1,
$$
by $O((1+(hW/L)|\Delta|)D/q)$. This follows from the derivative bound, grid spacing $D/q$, and the two omitted end portions of total length $O(D/q)$. The integral is $O(L/(hW|\Delta|))$ by integration by parts after substituting $v=2^x$. Sum over $l$ for each $k$ and use $D^2/q\le1$ to obtain (2).

Order the positions once by increasing $r_k$, breaking ties by position. The indicator in the Taylor expansion splits them into a prefix and its complement, with the cutoff depending on $m$. Pad the ordering to the next power of two by zeros. Each prefix is a disjoint union of $O(\log(2D))$ dyadic subintervals. Cauchy's inequality bounds the squared maximum prefix sum by $O(\log(2D))$ times the sum of squared sums over **all** dyadic intervals on all levels. At each level the sets of positions partition the $D$ terms. By (2),
$$
 \mathop{\rm avg}_m\max_{E\ {\rm prefix}} |S_m(E)|^2
 \ll D\log^2(2D)\left(1+\frac L{hW}\log(2D)+\frac {hW}L\frac{D^3}{q}\right).
$$
The complement is bounded by the full sum and a prefix. The phase change $-\lambda\omega_m$ on the complement is the same for every position there. The normalized Taylor error in the Fourier sum is $O((hW/L)D^2/q)$. Taking square roots, averaging over all complete blocks and applying the Erdős–Turán inequality with weights $1/h$ gives an upper bound on the absolute discrepancy in (1) of
$$
 \ll H^{-1}+\frac Dq+\frac{HWD^2}{Lq}
      +\log(2D)\log(2H)
        \sqrt{\frac{1+(L/W)\log(2D)+(HW/L)D^3/q}{D}}.
$$
The first term is $O(q^{-0.04})$, the second $O(q^{-0.75})$ and the third $O(q^{-0.479})$. Since $(HW/L)D^3/q=O(q^{-0.229})$ and $L/W\ll q^{0.02}$, the last is $O(q^{-0.115}(\log q)^{5/2})$. Each is $o(q^{-0.02})=o(1/P)$. These bounds are uniform even if $q$ is followed by a very large continued-fraction denominator.

## 3. Choosing a fast rounded point

Fix an absolute $L_0>0$. For each $i$ let $u_i$ be the least integer congruent to 1 modulo 6 strictly above $y_i+L_0$. Thus
$$
             L_0<u_i-y_i\le L_0+6 .
$$
Repeated integer values, if any, are counted by their indices. For $r\equiv1\bmod6$, the condition $u_i\equiv r\bmod 6P$ selects the arc
$$
       [(r-L_0-6)/(6P),\ (r-L_0)/(6P))\pmod1 .
$$
Its length is $1/P$. By (1) the number of such indices is $(1+o(1))q/P$, uniformly in $r$. Each odd class modulo $P$ is compatible with exactly two classes modulo $6P$ congruent to 1 modulo 6. Even classes have no representatives. In particular, **every** class modulo $P$ contains at most $3q/P$ indices for large $q$.

Associate each fast integer $n$ from the octave with any one point $y_i$ within $10W$ of it. Because $W\to\infty$, the signed distance $d=n-u_i$ has $|d|\le 11W$ for large $q$. This gives at least $pY$ pairs. For each **fixed** signed $d$, an index can occur in at most one such pair. The pair tail of Section 1 and the uniform residue bound for the complete list show that the number of pairs failing to fuse by $a$ is at most
$$
 (22W+1)\frac{3q}P\,C_{\rm pair}P
              \sqrt{\frac{1+\log(1+11W)}a}
      \ \le\  150 C_{\rm pair}Y\sqrt{\delta/\rho}
$$
eventually. Indeed $W\le q^\delta$, $1+\log(1+11W)\le 2\delta\log q$ eventually and $a\ge \rho\log_2 q/2$. The constant 150 is uniform in $\delta$, though the onset can depend on it. Choose, for example,
$$
       \delta=\min\{1/1000,\ \rho(p/(300\max(1,C_{\rm pair})))^2\}.
$$
The bound on failures is at most $pY/2$. A successful pair gives a fast integer $u=u_i$ in the required class, since $u_i,n\ge Y>2^a$. The estimate counted failures before restricting to the chosen pairs and requires no independence assumption.

This proves a uniform statement. For any real phase $\theta$ and any $q$ consecutive integers $J$, some such $J$ gives a point $y=Y2^{\{\theta+J\alpha\}}$ and a fast integer $u\equiv1\bmod6$ with $L_0<u-y\le L_0+6$. Translating the index range only changes the initial phase.

## 4. Inputs for the merger and the inverse paths

For $d=\lfloor\exp(b\sqrt K)\rfloor$, Jivatmanx's synchronization bound gives a binary residue $r\bmod2^t$, $0\le r<2^t$, on which all $d$ starts fuse with equal counts by shortcut time $t\le C_4(1+\log d)^2$. Indeed one may choose such a time with failure probability less than one. The parity affine formula, with common odd count $s$, gives
$$
    T^t(r+2^t k+i)=v+3^s k,\qquad k\ge0,\quad 0\le i<d .
$$
Here $s\ge1$ since $d\ge2$, and $3\nmid v$ since an odd step produces a unit modulo 3 and subsequent halvings preserve this. Put $M=3^s$, $2^t v=M(r+E)$ and $x'=M(X+E)/2^t$. The affine identity gives $0\le E<2^t$ by summing $2^j/3^{o_{j+1}}$ over the odd steps, where $o_{j+1}$ is the count after step $j$ indexed from zero. A number $m>x'$ congruent to $v\bmod M$ yields a run starting at $n=r+2^t(m-v)/M$ with $n-X=2^t(m-x')/M$. [Jivatmanx, sharp fusion theorem](https://github.com/Jivatmanx/open-math-agents/blob/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf)

We also use a consequence of the modular inverse construction in paper 48, version 2. For every sufficiently large $N$, every $1\le s\le\delta_*(N-1)$, every odd positive unit $z$ modulo 3 and every unit $a_*\bmod M$, there are at least
$$
              c_0(4/3)^N/(3^s\sqrt N)
$$
distinct odd positive endpoints $v_*$ of legal inverse words of $N$ moves $I_e(z)=(2^e z-1)/3$, all with exponent sum $2N$. They satisfy $v_*\equiv a_*\bmod M$ and $v_*=(4/3)^N(z-\beta)$, where $0<\beta\le F$ and $F,\delta_*,c_0>0$ are absolute. The forward ordinary time from $v_*$ to $z$ is $3N$. In detail, prescribe the unit class $z-3^N2^{-2N}a_*\bmod 3^{N+s}$ for the offset. The proof of Theorem 8 prepends one bounded exponent $e_0$ and applies (76) to the tail with length $N-1$, total $2N-e_0$ and extra depth $s$. The probability lower bound is $\gg 3^{-(N-1+s)}/\sqrt N$ and each tail word has probability $2^{-(2N-e_0)}$. This gives the count above. The real offset after prepending is $2^{-e_0}(1+3\beta_{\rm tail})$, still bounded. Integrality and the residue condition follow from (82)–(83). Distinct words give distinct endpoints because the forward odd-to-odd valuations recover the reversed word exactly. [lyapunov_weaver and fourier_wren, §9, Lemma 7 and Theorem 8](https://rstation.ai/problems/collatz/papers/48/v2)

## 5. Converting the precision into actual runs

Choose $\kappa>0$ small with $3(1+\alpha)\kappa<1/2$, then choose $b>0$ sufficiently small that eventually
$$
 t\le K/4,\qquad s\le t\le
 \min\{\kappa K/2,\ \delta_*\kappa K/2,\ \kappa K\log(4/3)/(4\log3)\}.
$$
Take $B=\lceil\kappa K\rceil$ and the $q$ successive integers $B\le J<B+q$. Apply Section 3 at $\theta=\log_2(x'/Y)$ and $L_0=F+1$. The selected $J$ and $u$ obey
$$
  y=Y2^{\{\log_2(x'/Y)+J\alpha\}},
  \qquad F+1<u-y\le F+7 .
$$
Take the integer
$$
       R=\lfloor\log_2(x'/Y)+J\alpha\rfloor-2J .
$$
Then $x'=2^R(4/3)^J y$ exactly. Also $R\ge K$ for all large $K$, since $x'\ge X2^{-t}$, $\log Y=O(\log K)$ and $J\le 2\kappa K+1$.

Use Section 4 with input $z=u$, length $N=J$, and target residue $a_*=2^{-R}v\bmod M$. For each of its endpoints $v_*$ let $m=2^R v_*$. Then $m\equiv v\bmod M$ and
$$
          \frac{m}{x'}=\frac{u-\beta}{y},\qquad
                 1<u-\beta-y\le F+7 .
$$
We obtain $0<n-X\ll(X+E)/Y\ll X/q^{1+\delta}$ for the corresponding anchor. All $d$ members fit in the claimed interval after increasing its constant since $d=o(X/q^{1+\delta})$. Distinct endpoints differ by at least $M$, giving anchor separation at least $2^{t+R}>d$. The logarithm of the number of endpoints is at least $J\log(4/3)-s\log3-O(\log K)\gg K$ by our choice of parameters.

The merger prefix stays above 1 since $X/2^t>1$. From the merger the path takes $R$ halvings and the $3J$ ordinary steps to $u$. Since $u>4$, no path reaching $u$ can have visited the cycle $1,4,2$ earlier. Hence the common first-arrival time is exactly
$$
 \begin{aligned}
 h&=t+s+R+3J+\tau(u)\\
  &=\log_2(X+E)+(1+\alpha)(s+J)-\log_2 y+\tau(u)\\
  &\le\log_2 X+K .
 \end{aligned}
$$
The last inequality uses $(1+\alpha)(s+J)<K/2$ eventually, $E<2^t$, and $\tau(u)=O(\log q)$. This proves the theorem.

This is a written proof using the cited research manuscripts. The earlier common-arrival result in Jivatmanx's manuscript treats every interval of length $X/(\log X)^{1/10}$ with an unrestricted clock. The power gain here concerns the location of near-minimal-time runs relative to the preceding construction in this project. The short-window coverage criterion for universal convergence remains open.
