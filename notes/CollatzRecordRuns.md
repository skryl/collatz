# Simultaneous critical runs of identical records

[Translation powers](CollatzTranslationPowers.md) · [Window profile](CollatzWindowProfile.md) · [Critical sets](CollatzCriticalSets.md)

A complete record consists of a landing site and two integer counts. We show that in a typical interval, **every** positive-mass selection of these records contains entire critical runs, simultaneously at every fixed number of prescribed spacings. Within each run even the record is constant. The spacings and the selection may depend on the interval. This is a lower bound on the occurrence of runs. It gives no upper bound excluding long runs of failures.

## 1. Main result

Use the shortcut map $T$ and let $x=\log_2 X$, $\alpha=\log_2 3$, $d=1-\alpha/2$. For integer $X,H\to\infty$ take
$$
        \log H/\log X\to\lambda\in(0,1),\qquad
        R=\lfloor X^{1-\lambda-\epsilon}\rfloor,
               \qquad 0<\epsilon<1-\lambda .
$$
The record $\mathcal R(n)$ of a positive integer is the triple of its first landing in $[1,R]$, elapsed shortcut steps and number of odd inputs up to that entrance. An input already in the set has zero costs. A path never entering receives a separate common symbol. Given an initial charge pair $(l,q)$, write $\mathcal R(n;l,q)$ for the record with those costs added, leaving the extra symbol fixed. It is unchanged on replacing its arguments by
$$
                 (Tn,l+1,q+(n\bmod2))\quad\text{when }n>R .
$$

Fix $A,C>0$, $0<\delta<1$ and a positive integer $r$. Put $D=\lceil 2^{A\sqrt x}\rceil$ and sample $M$ uniformly among the integers of $[X,2X)$.

**Theorem.** There is a constant $c>0$ depending only on these fixed parameters and $\lambda,\epsilon$ such that with probability tending to one the following holds. For every set $S$ of records with
$$
              H^{-1}\#\{0\le n<H:\mathcal R(M+n)\in S\}\ge\delta       \tag{1}
$$
and every list of integers $|D_i|\le CH$, $1\le i\le r$, there are at least $cH$ integers $0\le n<H$ satisfying
$$
    \text{for each }i,\qquad
       \mathcal R(M+n+D_i+j)=s_i\in S\qquad (0\le j<D).              \tag{2}
$$
Here $s_i$ may depend on $i$ and $n$. The positions of the runs are unrestricted relative to the endpoints of the sampling interval. Shorter runs follow by restriction.

An example of $S$ is the set of records leading to a miss by an arbitrary ordinary deadline, since a landing and its charges determine the further path including both total costs. Eventual convergence or failure also defines such a set.

Write TP for [Translation powers](CollatzTranslationPowers.md), CR for [Count reset](CollatzCountReset.md), WP for [Window profile](CollatzWindowProfile.md), CS for [Critical sets](CollatzCriticalSets.md), RP for [Rotation profile](CollatzRotationProfile.md) and FP for [Fair pairs](CollatzFairPairProof.md).

## 2. A fixed finite list covering a whole block

We use real $t$ uniform on $[0,H]$. For a real argument $U=M+t+D_i$ and integer depth and charge $V,j\ge0$ set
$$
  P(V,j)=V+\lfloor\alpha j\rfloor,\quad
  b(V,j)=3^j2^{-P(V,j)},\quad
  F(V,j;U)=\mathcal R\big(\lfloor b(V,j)U\rfloor;P(V,j),j\big).
$$

Put $m=\lceil44\log D\rceil$ with natural log. For $0<\xi<1$ use a deterministic grid $\mathcal J$ of integers in $[0,\lceil m/d\rceil]$ including the endpoints, with gaps at most $\xi^3\sqrt x+1$ and size $O_A(1+\xi^{-3})$. Then
$$
  \Pr_t\left\{
    \{\mathcal R(\lfloor U\rfloor+j):0\le j<D\}
                 \not\subseteq \{F(m,J;U):J\in\mathcal J\}
       \right\}
                    \ll_{A,\lambda} \xi^2+o(1)                       \tag{3}
$$
uniformly in $M,D_i$ for fixed $\xi$.

Here is the finite selection argument with the complete records. Given the first $m$ low bits of $\lfloor U\rfloor$, write $Z=\lfloor U/2^m\rfloor$. With $y=\log_2 H-m\sim\lambda x$, the conditional suffix $Z$ is uniform on an interval of length $2^y+O(1)$. It supplies $\lfloor y/3\rfloor$ fair bits with exponentially small error, also given the fractional part. The same complete-period observation applies to the initial $m$ bits. By CS §4, with probability $1-o(1)$ the $D$ states and charges after $m$ steps have $O(m^2)=O_{A,\lambda}(y)$ distinct classes of the form
$$
                   (3^g Z+c,m,g),\qquad
                  0\le g\le m,\qquad |c|\le e^{O_A(\sqrt x)} .
$$
In detail, with that probability all first crossings of slope $1/D$ occur by $m$. For a fixed crossing date the charges there agree and the bounded span of the linear terms and the record intercept allow $O(m)$ different states. This gives the stated class bound on the whole remaining suffix.

In cells of width at most $\xi$ in $g/(d\sqrt y)$ take a representative of least and greatest charge among the occupied classes, using $O_{A,\lambda}(1/\xi)$ representatives. The finite selection argument of WP §3, using CS §3 (6)–(7), ensures that except with probability $O_{A,\lambda}(\xi^2)+o(1)$ every class has the same state and accumulated odd charge as a representative after fewer than $y/3$ more steps. This is the intermediate conclusion on classes before any final labels are tested. It uses only those fair suffix bits, so it applies here on the translated interval. No path can have entered $[1,R]$ so far since its initial size is comparable to $X$ and $T(n)\ge n/2$.

For each selected representative choose a nearest $J\in\mathcal J$ to $g/d$. Put $p=\lfloor\alpha J\rfloor$. Spend $p$ steps on the selected state and compare with the reference in $F(m,J;U)$. Elapsed times agree. As in WP §3 the ternary exponent difference of the odd strides on the remaining suffix equals the odd charge gap up to sign. Its expected magnitude is
$$
            \mathbb E|g+{\rm Bin}(p,1/2)-J|
                       \ll \xi^3\sqrt x+x^{1/4}+1 .
$$
Indeed $g-dJ$ has absolute value $O(\xi^3\sqrt x+1)$. At the reference, flooring $3^J2^{-p}(Z+\{U/2^m\})$ leaves the same stride $3^J$ after $p$ suffix bits. Its additive term is fixed given those bits, the initial prefix and fractional part. Both affine offsets are at most $\exp(O_A(\sqrt x))$. Use the burn of $C_A\sqrt x$ steps in WP §3 and FP on another $\lfloor y/8\rfloor$ steps. This costs $O_{A,\lambda}(\xi^3)+o(1)$ per representative for failure of exact charged merger. All inputs remain above $R$ by the same time margin. Summing proves (3).

## 3. A useful single-site bin

Fix once and for all
$$
  0<\sigma<d\min(\lambda,\epsilon)/100,\qquad V=\lfloor\sigma x\rfloor.
$$
Use the one-step projection TP §§2,6.1 to this depth on the uniform interval $M+t$. Since $V/d<\min(\lambda-\sigma,\epsilon)x/20$, a single step suffices. For a real $e$ set
$$
        K(e)=\left\lceil V/(2d)+\sqrt x\,e+x^{.45}\right\rceil .
$$
There exists a fixed finite set $E\subset\mathbb R$ such that for every sufficiently large $X$, every $M$ and every $S$ as in (1), one can choose $e\in E$ with
$$
              \Pr_t\{F(V,K(e);M+t)\in S\}\ge\delta/2 .             \tag{4}
$$
Indeed apply TP (8) with a single site and the indicator of $S$. Use a fixed large box and sufficiently small fixed mesh, making the total error less than $\delta/2$. The left side is the mass in (1). The lower tests have nonnegative weights summing to at most one. Take $E$ to be the upper bin endpoints.

For each such $e$ we now have, **simultaneously** over $S$ and the $D_i$, except on a set of $M$ of probability $o(1)$,
$$
 \text{if (4) holds,}\qquad
      \Pr_t\{F(V,K(e);M+t+D_i)\in S\ \forall i\}
                     \ \ge\ c_*=\tfrac12(\delta/3)^r .              \tag{5}
$$
To see this put $b=b(V,K(e))$, $X'=\lfloor bX\rfloor$, $H'=\lfloor bH\rfloor$, $M'=\lfloor bM\rfloor$ and $D_i'=\lfloor bD_i\rfloor$. The new width exponent is $\lambda'=(\lambda-\sigma)/(1-\sigma)$.

Apply TP (11) at $X',H'$ to all shifts $D_i'$ and to
$$
     g'(n,l,q)=
       {\bf1}_{\{\mathcal R(n;l+P(V,K(e)),q+K(e))\in S\}} .
$$
This is admissible since $R\le\lfloor (X')^{1-\lambda'-\epsilon'}\rfloor$ with $\epsilon'=\epsilon/(2(1-\sigma))$. The law of $M'$ is within $o(1)$ in total variation of the uniform new octave, because $b\to0$ and $bX\to\infty$. Replacing $\lfloor b(M+t+D_i)\rfloor$ by $M'+\lfloor bt\rfloor+D_i'$ changes it by at most two, and $\lfloor bt\rfloor$ has $o(1)$ total variation error from uniform on $[0,H')$. For each possible bounded change FP gives a charged merger with probability $1-o(1)$, uniformly over $M,D_i$, by using a sufficiently small fixed fraction of $\log_2 H'$ bits before either path can reach $R$. This argument includes the unshifted singleton. Thus the lower mean in (4) yields at least $\delta/3$ in the new variables. TP (11) and Markov's inequality give (5), after the finite union over $E$.

## 4. Sending entire grids to one bin neighborhood

We work on $M$ for which (5) holds, with arbitrary $S$ and offsets, and fix the choice of $e$ from (4). The desired grid event is that for each $i$ all
$$
                   F(m,J;M+t+D_i),\qquad J\in\mathcal J,
$$
are the **same** record in $S$ within that list. Denote by $P_{\rm grid}$ its probability over $t$. The grid in §2 may grow as $\xi\downarrow0$, so the lower bound for $P_{\rm grid}$ must be independent of $\xi$ in the successive limits.

### 4.1. One step with many sites

Use a single step now **from $m$ to $V$** with $v=V-m$. The starting normalized positions
$$
                      a_J=(J-m/(2d))/\sqrt x
$$
lie in a fixed compact interval depending only on $A$, for every choice of the grid. Let $T_*=\lfloor v/d\rfloor$ and let $Y_{i,J}$ be $a_J$ plus the centered odd count in $T_*$ steps from the input in $F(m,J;M+t+D_i)$, divided by $d\sqrt x$. Let $K_{\rm law}$ be the joint law of these positions for uniform $t$ with the additional common shift of TP §2.1, uniform on $[0,2^{V-(\log x)^2}]$.

Use a fixed finite mesh on a compact interval in the $Y$ variables. For a tuple of bins $\mathbf I$, write $w_{i,J}$ for their upper endpoints. Let $P_{\mathbf I}$ be the probability over **unrestricted uniform** $t$ of the same grid requirement, using
$$
                         F(V,K(w_{i,J});M+t+D_i)
$$
at each site. For any subset of bin tuples,
$$
    P_{\rm grid}
       \ \ge\ \sum_{\mathbf I\ \mathrm{selected}}
                  K_{\rm law}(\mathbf I)P_{\mathbf I}
                          -O_{\xi}(\mathrm{mesh})-o(1),            \tag{6}
$$
where $\mathrm{mesh}$ is the maximal bin width. The first constant can also depend on the fixed parameters. This is the lower bound part of TP (8). Here are the details of its application. Starting at $m$ leaves $H2^{-m}=2^{\lambda x+o(x)}$ length before the first flooring, enough for every margin in §3. The delays $\lfloor\alpha J\rfloor$ are $O_A(\sqrt x)$. The crossing, adjacent-charge and octave adjustments of TP are exact charged mergers before entrance into $[1,R]$. They identify the records even for our joint equality test.

Use a union bound over the fixed grid for the comparison errors, before restricting to selected bins. On selected bins use the common shift, freezing the lower tests and applying CR (1) at $2^{-m}(M+t)$ to remove the bin condition. The scaled auxiliary shift has length $2^{v-(\log x)^2}$ and the primary interval is long enough for CR. This proves (6), omitting unselected tuples by nonnegativity without charging a tail probability.

### 4.2. Uniform positive weight

Fix $0<\rho<1$ for the moment. Use bins covering $[e-2\rho,e+2\rho]$ with mesh less than $\rho/4$. Select tuples in which every bin lies in $[e-\rho,e+\rho]$. Their total weight is at least a positive $c_1=c_1(A,r,\sigma,E,\rho)$ for sufficiently large $X$ with $\xi$ and the mesh fixed.

Indeed first keep just the two extreme indices of each list. By CR (2) on these $2r$ sites, the chance all their positions lie in $[e-\rho/2,e+\rho/2]$ is bounded below up to $o(1)$ by the product of the corresponding one-coordinate Gaussian probabilities with means $a_J$ and variance $\sigma/(4d^3)$. This uses the same interval test throughout, restoring the common displacement $-m/(2d\sqrt x)$ after CR, and is uniform by subsequences and the continuous limiting marginals. The product is bounded below away from zero independently of the grid by compactness.

Within each list the probability any position lies farther than $\rho/4$ outside the interval spanned by its extremes tends to zero for fixed $\xi$. We need only the individual list marginals. In a list the real factors are
$$
        3^J2^{-\lfloor\alpha J\rfloor}
$$
on a common argument $2^{-m}(M+t+D_i)$ with the auxiliary shift. Use their common-date charge martingales as in CR §2.2.
For clarity, if $J'\ge J$ let $G$ be the signed charge difference in this order. At the end of the initial delays it equals $d(J'-J)+O_{L^1}(x^{1/4}+1)$ by the binomial marginals. At that date the normalized affine offset is at most $\exp(O_A(\sqrt x))$ deterministically, because the linear terms in the common argument cancel after normalizing by the existing charge gap. Burn another $C_A\sqrt x$ steps to make its square-root moment bounded, changing $G$ by $O_{L^1}(x^{1/4})$. Thereafter the expected increase of $|G|$ to date $T_*$ is $O(1)$ by the bound on visits to zero of FP (2), as in CR §2.1. The signed gap is a martingale. Thus the expected negative part at $T_*$ is $O_A(x^{1/4}+1)$. The fair-bit calculation uses complete periods, valid up to exponentially small error by the interval lengths. The difference of the final $Y$ positions is $G/(d\sqrt x)+o_{L^1}(1)$ in that order by CR (4). This proves the asserted order up to $o_{\Pr}(1)$ for any fixed list. Unioning over the $r$ lists, without conditioning on the extremes, proves the weight bound.

### 4.3. One cost for the entire neighborhood

For every selected tuple,
$$
                P_{\mathbf I}\ge c_*-O_{r,\lambda,\epsilon}(\rho)-o(1).
                                                                    \tag{7}
$$
In fact every terminal index $K(w_{i,J})$ lies within $\rho\sqrt x+1$ of $K(e)$. For a fixed $i$ all records $F(V,k;M+t+D_i)$ over this full contiguous range coincide with probability at least $1-O_{\lambda,\epsilon}(\rho)-o(1)$ over $t$. Use the charged adjacent-index bound of WP §2.1 on every neighboring pair.

Explicitly the first argument before flooring ranges uniformly over an interval of length comparable to $H2^{-V}$ and the next equals it multiplied by $3\cdot2^{-p}$ with $p=P(V,k+1)-P(V,k)\in\{1,2\}$. Spending $p$ steps at the first input leaves a charge gap at most one and a bounded normalized offset on the common suffix. FP on a small fixed fraction of $\log_2 H'$ further bits costs $O_{\lambda,\epsilon}(x^{-1/2})$ for that pair with the same safety margin above $R$. Sum over the **integer indices**, paying no factor for the number of grid sites. Use (5) and sum the errors over the $r$ lists. This gives (7). In particular its error is multiplied in (6) by the selected weight, since the integral defining each $P_{\mathbf I}$ is already free of the count condition.

### 4.4. Choice of parameters

Choose $\rho$ small enough to give $P_{\mathbf I}\ge c_*/2$ in (7), and retain the resulting $c_1>0$. These constants are independent of $\xi$. Take $\xi$ small enough that the sum of the upper bounds (3) over all $r$ lists, apart from vanishing errors, is less than $c_1 c_*/8$. Then fix a sufficiently fine final mesh for the error in (6) to be less than $c_1c_*/8$ apart from vanishing errors. Taking $X$ large gives
$$
        \Pr_t\{\text{(2) holds with }n=\lfloor t\rfloor\}
                           \ge c_1 c_*/8 .
$$
Indeed (3) and the grid event imply (2). The integer $\lfloor t\rfloor$ is uniform on $[0,H)$. All estimates on the chosen good anchors hold simultaneously over the data by uniformity, so this proves the theorem.

## 5. Complete failures and complete early arrivals

Take either successes or misses for any clock in [Clock pairs](CollatzClockPairs.md) with a fixed finite limiting normalized deadline. In either case the local fraction in (1) has a limiting law with no atom at zero, by TP §5. For any $\eta_X\downarrow0$ it follows that with probability tending to one over $M$, **each** list of $r$ allowed offsets has at least $\eta_X H$ translations to simultaneous full runs of the specified type, satisfying even the identical-record condition in each run. Indeed at fixed $\delta$ the limsup failure probability is at most the probability that the limiting local fraction is at most $\delta$. Then let $\delta\downarrow0$. Both types of run occur in this sense on the same set of typical intervals by a union bound. The same reasoning applies to eventual convergence and its complement in the presence of a counterexample, by [Local fractions](CollatzLocalFractions.md) (19a)–(21) and the density criterion.

For instance if a counterexample exists, in almost every power-width interval there must be a complete failed run of length $\lceil 2^{A\sqrt{\log_2 X}}\rceil$ together with another at **each** prescribed distance up to the interval width, with the starting pair allowed to vary with the distance. Placing both runs inside the interval requires leaving room at the right. For every fixed $0<\beta<1$, all distances at most $\beta H$ are achieved inside the interval by applying the result to the initial subinterval of width $\lfloor(1-\beta)H/2\rfloor$. The argument does not exclude such behavior.
