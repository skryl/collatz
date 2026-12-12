# Fast visits to one in every interval at any fixed logarithmic power

Use [Rotation samples](CollatzRotationSamples.md) (RS) and [Sparse tail](CollatzSparseTail.md) (ST). The map $T$ sends $2n$ to $n$ and $2n+1$ to $3n+2$. Put $\alpha=\log_2 3$, $d=1-\alpha/2$. Unmarked logs are natural. We compare a thin deterministic sample to an entire octave by iterating a sparse Fourier operator. Its errors are tested **after actual iteration** by $T$. Last records of the affine slope give precisely the first-moment tail needed to compensate the loss in a residue count.

**Location theorem.** For each fixed $B>0$ and $\epsilon>0$, every sufficiently large real $X$ has a positive integer in
$$
                       (X,X+X/(\log X)^B]                             \tag{1}
$$
which first reaches 1 in at most $(1+\epsilon)\log_2 X$ ordinary steps. The ordinary map takes an odd input to $3n+1$ and counts the following division by two separately.

There is also a multiple-run version below. All the exponents $B$ here are fixed before taking $X$ to infinity. Intervals of length $X^{1-\epsilon}$ remain outside the scope of this conclusion.

## 1. Two samples

Fix $B>0$. Let $Y=2^y\to\infty$ be real and let $J\ge Y^{1/B}$ be an integer. For arbitrary real $s$ compare the two laws of $u$ given by
$$
 \mu:\quad u=Y 2^{\{s+j\alpha\}},\qquad j\text{ uniform on }0,\ldots,J-1,
 \qquad
 \nu:\quad u=Y2^w,\qquad w\text{ uniform on }[0,1).
$$
Put $n=\lfloor u\rfloor$. Throughout, errors are uniform in $s,J$.

Write $P_t(n)$ for the number of odd inputs in $t$ shortcut steps, continuing after visits to 1. We allow $N=n+e$ with any fixed bounded integer translation $e$.

**Sampling theorem.** There are constants $0<\rho,c<1$ depending only on $B$ such that, at $T_0=\lfloor(1-\rho)y/d\rfloor$,
$$
    d_{\rm TV}\left(\mathcal L_\mu(T^{T_0}N,P_{T_0}(N)),
                    \mathcal L_\nu(T^{T_0}N,P_{T_0}(N))\right)
                     \ll_e 2^{-cy}.                                 \tag{2}
$$
Under either law the probability of a visit to 1 through $T_0$ is exponentially small in $y$. In particular the comparison applies to every invariant label, and by determinism to the complete pair of ordinary and shortcut first-arrival times, including infinite times.

We use the following input from RS for some $0<\zeta<1/100$ depending on $B$, with $\mathrm e(z)=\exp(2\pi iz)$,
$$
   \sup_{1\le V\le Y^5,\ \xi\in\mathbb R}
       |(\mathbb E_\mu-\mathbb E_\nu)
                \mathrm e(\xi\lfloor Vu/Y\rfloor)|\ll 2^{-\zeta y}.  \tag{3}
$$
Indeed take exponent $5B$ there. Henceforth take $\rho=\zeta/20$ and $b=\lfloor \rho y/100\rfloor$. For either sample, all $2^{\rho y/2}\le V\le Y^5$ and any integer $r$,
$$
           \Pr(\lfloor Vu/Y\rfloor\equiv r\bmod 2^b)\ll 2^{-b}.       \tag{4}
$$
For $\nu$ this follows from the bounded relative density on a full octave of length $V$. For $\mu$ expand the residue indicator in additive characters and use (3).

## 2. Offsets at intermediate dates

Write $z_i=T^i N$, $\lambda_i=3^{P_i(N)}2^{-i}$ and
$$
   z_i=\lambda_i N+F_i,\qquad
   F_i=\sum_{j=1}^{i}\frac{\lambda_i}{2\lambda_j}
                 \mathbf1_{\{z_{j-1}\ \mathrm{odd}\}} .
$$
A record is a date $i\ge0$ at which $\lambda_i$ is minimal so far, allowing equality. At records $F_i\le i/2$ and $\lambda_i\le1$. For every $0\le i\le T_0$ and every nonnegative function $A$ on residues modulo $2^b$, (4) implies
$$
 \mathbb E\left[\mathbf1_{\{i\ \mathrm{record},\ \lambda_iY\ge 2^{\rho y/2}\}}
                              A(z_i)\right]
                         \ll_e (1+y)^2\langle A\rangle ,            \tag{5}
$$
where angle brackets denote the uniform period mean. Indeed there are $O(1+y)$ possibilities for $P_i(N)$. For each, $z_i-\lfloor\lambda_i u\rfloor$ on this event is an integer of size $O_e(1+y)$. Sum over both choices, using (4) separately for each. No conditional independence is asserted.

Take $\eta=\rho/1000$. Outside probability $O_e(2^{-c_1y})$, for every record in (5) and every $0\le j\le b$,
$$
       |-\log_2(\lambda_{i+j}/\lambda_i)-dj|\le\eta b .             \tag{6}
$$
This follows from (5) and the binomial bound for a uniform $b$-bit word, since these ratios only test the next $b$ parities. Decrease $c_1>0$ as needed in absorbing polynomial factors.

Let $\Omega$ denote this good event. On $\Omega$,
$$
      |-\log_2\lambda_t-dt|\le\rho y/4
                          \qquad(0\le t\le T_0).                     \tag{7}
$$
Start at record zero. At each record used, (6) places the minimum slope for the next $b$ dates at a new record more than $b/2$ steps ahead, since $d/2>2\eta$. Move to that record if $b$ full steps still fit and apply (6) also to all intermediate dates. At most $2T_0/b+1$ errors accumulate, totaling at most $\eta(2T_0+b)<\rho y/4$. This proves (7) by induction, as the same bound ensures $\lambda_iY\ge2^{\rho y/2}$ at every record used through $T_0$. Thus all states through $T_0$ exceed one on $\Omega$ for large $y$.

For $0\le t\le T_0$ define $W_t=1+F_t+(1+|e|)\lambda_t$. Crucially,
$$
                    \mathbb E[\mathbf1_\Omega W_t]
                                  \ll_e(1+y)^6 .                    \tag{8}
$$
Indeed let $i$ be the last record through $t$. It satisfies $t-i\le b$ on $\Omega$ by (6) and (7). Put $l=t-i$, and denote the slope and intercept of $l$ steps at $z_i$ by $L_l,D_l$. Then $F_t=L_l F_i+D_l$ and $\lambda_t=L_l\lambda_i$. For $z_i$ uniform modulo $2^b$, the expectations of $L_l,D_l$ are respectively $1,l/4$, since each fresh parity multiplies by a factor with mean one and adds an intercept of mean $1/4$. Use $F_i\le i/2$ and (5), dropping the last-record restriction after fixing $i$, then sum over the possible $i$. This proves (8).

As a result every nonnegative $2^b$-periodic error mask $A$ satisfies
$$
              \mathbb E[\mathbf1_\Omega A(z_t)]
                          \ll_e(1+y)^6\langle A^2\rangle^{1/2}.     \tag{9}
$$
To see this take a dyadic band $H\le W_t<2H$, $H\ge1$. Its probability on $\Omega$ is $O_e((1+y)^6/H)$ by (8). On this band $|z_t-\lfloor\lambda_t u\rfloor|\le 2H$. For each possible count in (7), $V=\lambda_tY$ satisfies the range of (4). Summing over the $O(1+y)$ counts and $O(H)$ integer differences bounds the expectation of $A(z_t)^2$ on this part of $\Omega$ by
$$
                    O\big((1+y)H\langle A^2\rangle\big).
$$
Cauchy–Schwarz cancels the factors of $H$ and there are $O_e(1+y)$ bands by the elementary exponential growth bound. This proves (9).

## 3. Fourier transfer

Divide $T_0$ into $m=\lceil T_0/b\rceil$ integer lengths $k_1,\ldots,k_m$ as equal as possible. Thus $b/3\le k_i\le b$ and $m$ is bounded by a constant depending only on $B$. Use the operator
$$
                   U_k h(z,r)=h(T^k z,r+P_k(z)).
$$
For any fixed $0<\delta_i<1/2$, ST §6 gives linear operators $G_i$ and nonnegative $2^{k_i}$-periodic functions $A_i$ with
$$
   \|G_i\|_{\infty\to\infty}\le2^{\delta_i k_i},\qquad
   |(U_{k_i}-G_i)h(z,r)|\le A_i(z)\|h\|_\infty,\qquad
               \langle A_i^2\rangle^{1/2}\le2^{-a_i k_i}
$$

for some $a_i=a(\delta_i)>0$. Each $G_i$ sends a single frequency in $z$ with bounded coefficients depending on $r$ to at most $2^{\delta_i k_i}$ frequencies independent of $r$. Choose parameters successively, so small that
$$
       \sum_i\delta_i k_i\le \min(c_1,\zeta)y/20,\qquad
                   \sum_{l>i}\delta_l k_l\le a_i k_i/2              \tag{10}
$$
for every $i$. This is possible with constants independent of $y$, using $b/3\le k_i\le b$, by taking each new $\delta_l$ smaller than $\min_{i<l}a_i/(10m)$ in addition to the first restriction. The finitely many possible lengths of the list use fixed parameter choices.

For any bounded $h$ with $\|h\|_\infty\le1$, under either law,
$$
      \mathbb E\big|[(U_{T_0}-G_1\cdots G_m)h]\,(N,0)\big|
                                      \ll_e 2^{-cy}.                 \tag{11}
$$
Indeed on $\Omega^c$ this follows directly by (10). On $\Omega$ telescope in products with **actual** operators on the left. The error at block $i$ is bounded pointwise by
$$
                   2^{\sum_{l>i}\delta_l k_l} A_i(z_{k_1+\cdots+k_{i-1}}).
$$
Since the period divides $2^b$, apply (9) and (10) and sum. The constant $c>0$ can be very small.

Now let $h$ be any test of the terminal pair with values in $[0,1]$. On $\Omega$ we have $\lambda_{T_0}Y\le 2^{5\rho y/4+1}$ by (7). Also the probability on $\Omega$ of $F_{T_0}>2^{2\rho y}$ is exponentially small by (8).

So we may replace $h$ by its first-argument periodic extension from $[0,2^{\lceil2\rho y\rceil+2})$, at exponentially small cost in the actual expectations. Apply (11) to this extended test. Then $g(n)=[G_1\cdots G_m h]\,(n+e,0)$ has at most $2^{\lceil2\rho y\rceil+2+\sum\delta_i k_i}$ distinct frequencies modulo one. Each coefficient has magnitude at most $\|g\|_\infty\le 2^{\sum\delta_i k_i}$ by extracting it via a Cesàro mean on the integers. Thus by (3) with $V=Y$,
$$
                |(\mathbb E_\mu-\mathbb E_\nu)g(n)|
                    \ll 2^{-\zeta y+2\rho y+2\sum\delta_i k_i}
                    \ll 2^{-\zeta y/2}.
$$
This proves (2).

## 4. A seed and one fast hit

For any fixed $C>0$, let $u_j=Y2^{\{s+j\alpha\}}$. There exists $0\le j<J$ and an odd positive unit $w$ modulo three such that
$$
                     C<w-u_j<C+10,\qquad
                     \tau(w)\le 8y .                             \tag{12}
$$
Here $\tau$ denotes the ordinary first visit to one. This holds for all sufficiently large $Y$ under §1. In fact by [the Gaussian clock theorem](CollatzGaussianClocks.md), a positive fraction of the reference integer starts $n=\lfloor u\rfloor$ under $\nu$ first reach one by $8y$, since $8>3/(2-\alpha)$ and the basin has positive density. This follows on the octave by subtracting the counts at its endpoints and using the lower bound on the real density there. The comparison (2) gives the same positive lower bound up to vanishing error for $\mu$.

For each $e\in\{\lceil C\rceil+2,\ldots,\lceil C\rceil+7\}$ the starts $n,n+e$ fuse with equal odd count by $b$ steps except on a set of $\mu$-probability $O_C(b^{-1/2})$ by (4) and [Fair pairs](CollatzFairPairProof.md) (4). This failure event depends only on $n\bmod 2^b$. Neither path can visit one before then. Thus for a positive fraction of indices all six shifts are fast. At least one is odd and prime to three, giving (12).

To prove (1), put $L=\log_2 X$, $Y=L^{B+1}$ and $J=\lfloor\lambda L\rfloor$ with $0<\lambda<\min(.01,\epsilon/4)$. Use (12) with exponent $B+2$ in the sampling theorem, $C=2$, $s=\log_2(X/Y)$. This gives a fast $w$ just above
$$
              u_j=3^j 2^{-t} X,\qquad
              t=\lfloor \log_2(X/Y)+j\alpha\rfloor .
$$
By [Inverse errors](CollatzInverseError.md) Theorem 1, every such $w$ has a positive preimage $x'$ with $T^t x'=w$, exactly $j$ odd departures and $0\le2^tw-3^j x'<2^t$. Indeed $t\ge L-O_B(\log L)$ and the required cost divided by $j$ tends to $1.64179412\ldots$, so all $0\le j<J$ qualify eventually, including bounded $j$. Hence
$$
     X<x'<X+12X/Y,\qquad
     \tau(x')\le t+j+8y\le L+(1+\alpha)\lambda L+O_B(\log L).
$$
This proves the location theorem.

## 5. Fast runs

The window (1) contains at least $X^{0.178301915}$ disjoint runs of length $\lfloor X^\gamma\rfloor$ for an absolute $\gamma>0$, with a common first ordinary arrival time at most $1.1\log_2 X$ across **all** the selected runs. This addition uses the routing and finite word inputs of [Polynomial runs](CollatzPolynomialRuns.md) (PR). The single-hit assertion does not need either input.

Here are the precise changes to PR §§2–5. Use the second version of that result with its budget parameter $L=\log_2 X$ and $\kappa=10^{-12}$. Keep the chosen fused residue and notation $x',s,H=\kappa L$ there. Replace the phase step (4) of PR §3. Put $Y=L^{B+1}$. Among the integers $J$ in $[H,2H)$ find one and an odd unit $u$ such that
$$
    y_*=x'3^{s+1+J} 2^{-A_1}\in[Y,2Y),\qquad
    2<u-y_*<12,\qquad
    \tau(u)\ll_B \log L .
$$
Indeed as $J$ varies the normalized numbers $y_*$, with $A_1$ chosen by the octave condition, are exactly a sequence of the type in (12) with initial phase $\log_2(x'3^{s+1+\lceil H\rceil}/Y)$ and $\asymp L$ points. Apply (12) with exponent $B+2$ and $C=2$. This gives $\xi=\log_2(u/y_*)\asymp1/Y$ uniformly, and $\log y_*=O_B(\log L)$ as required.

Use PR §§4–5 with $Y$ replacing the earlier width denominator $D$. In the lower bound for $R$ the logarithmic error is still $O_B(\log L)$ and is absorbed by the strict linear margin. Both losses in $m/x'$ are $O(2^{-\sqrt L})=o(1/Y)$ for every fixed $B$, so the starting points satisfy $0<n-X\ll X/Y$. Since the run length is at most $2^{\kappa L}=o(X/Y)$, all members lie in (1) eventually. The word count, disjointness and common-clock identity in PR §4 are unchanged. The seed time and $|\log_2 y_*|$ are $O_B(\log L)$ and the same strict linear margin in that identity absorbs them. Apply the refined count of PR §5 within this one residue to obtain the claim.

## 6. Finite checks

The [integer checker](../checks/verify_sparse_samples.py) implements the single-hit construction at $L=2048,4096$, $B=1,2,3$ and $X=2^L+\lfloor i2^L/3\rfloor$, $i=0,1,2$. Here it takes $Y=L^{B+1}$ and tries $1\le j<\lfloor L/100\rfloor$. Given the odd unit $w$ it chooses the first $r\in[4,7]$ with $2^rw\bmod9\in\{4,7\}$ and replaces $w$ by $(2^rw-1)/3$. Each pair of consecutive exponents of the required parity gives distinct residues among $1,4,7$, so this is always possible. Repeating $j$ times consumes at most $7j$ steps. Double the last integer for any unused steps. Each [recorded case](../checks/results/sparse_samples.txt) checks the exact endpoint, count and error inequality, the stronger width $X/L^B$ and the first ordinary time by forward iteration. In particular for $X=2^{2048}, B=3$ the witness first arrives at step 2162. These bounded examples provide a check on the arithmetic, with no inference about the asymptotic onset.
