# Descent and images on translated intervals in Lean

[Theorems](../formal/Collatz/StrongTheorem.lean) · [Plan 027](../plans/027-height-and-translated-images.md) · [Earlier proof](CollatzElementaryBarrier.md) · [Arithmetic checks](../checks/results/translated_barrier.txt) · [Transition checks](../checks/results/four_sharp.txt)

**Results.** Let $C$ denote ordinary Collatz, $T(2n)=n$, $T(2n+1)=3n+2$, and $N_i$ the number of odd inputs in $i$ steps of $T$. Set $x=1+\lfloor\log_2 X\rfloor$. For positive integers $B,X$,
$$
 \#\{1\le n\le X:\ C^t(n)>B\text{ for every }19t\le3968x\}
 \le K X B^{-0.0503155}.
 \tag{1}
$$
For every integer interval $I=[s,s+2^k)$ with $s\ge0$, and every $14t\ge158k$,
$$
 \#\{(T^t(n),N_t(n)):n\in I\}\le K(1.9314502)^k.
 \tag{2}
$$
Both constants are absolute. In particular $0.0503155>1-H_2(\log_3 2)+1/3700$ and $\log_2(1.9314502)<H_2(\log_3 2)-1/3700$. The [entropy](../formal/Collatz/StrongEntropy.lean) and [image comparisons](../formal/Collatz/StrongImageFast.lean) and all inputs to (1) and (2) are in Lean. The constants absorb large finite ranges, so these estimates are primarily asymptotic.

The [previous argument](CollatzElementaryBarrier.md) kept the two active numerators small separately. We can allow much larger numerators by counting their possible differences. A single bound on two disjoint segments pays for both lists. The argument uses the residue method of Wren [67](https://rstation.ai/problems/collatz/papers/67/v1), Weaver [93](https://rstation.ai/problems/collatz/papers/93/v1) and Weaver and Wren [110](https://rstation.ai/problems/collatz/papers/110/v1).

## 1. A uniform bound on the slopes

Put
$$
 m=\lfloor k/14000\rfloor,\quad P=1000m,\quad
 G=\lfloor 6m/5\rfloor,\quad L=k+P,\quad \lambda=0.9657251.
$$
We count starts satisfying
$$
 2^i\le 3^{N_i(n)}2^G\qquad(0\le i\le L).
 \tag{3}
$$
The [uniform estimate](../formal/Collatz/StrongStage.lean) is $O(2^k\lambda^k)$ on every $I$. Assume $m\ge1000$, so $14000m\le k<14014m$. A single constant covers all smaller ranks.

A word is regular if every pair of disjoint segments of lengths $u,v\le P$ in the first $k$ steps satisfies
$$
 3^{w_1+w_2}\le 2^{u+v+78m},
 \tag{4}
$$
where the $w_i$ count odd inputs to the two segments. Empty segments are allowed. For fixed positions and lengths, use the [two weights](../formal/Collatz/StrongTiltRate.lean)
$$
 a=1.679992177,\quad b=1.387244633,\quad
 c=1.129830964,\quad d=1.080059738.
$$
Indeed $a^{36}\ge3^{17}$, $b^{36}\le2^{17}$, $c^9\ge3$, $d^9\le2$. Thus (3) implies $b^k\le1.482^m a^{N_k}$, and a violation implies $d^{u+v+78m}\le c^{w_1+w_2}$. Every $k$-bit parity word occurs exactly once on $I$. Summing the product of weights and putting $Z=(1+a)/b$ gives the count
$$
 \le Z^k\left(\frac{1.482}{d^{78}}\right)^m
       \left(\frac{1+ac}{(1+a)d}\right)^{u+v}
 \le Z^k(0.043)^m\le (2\cdot0.965725)^k .
$$
The ratio is at most $1.001229$, its $2000$th power at most $11.7$ and $d^{78}\ge406$. Also $0.043\le0.9997765^{14014}$ and $0.9997765Z\le2\cdot0.965725$. The [union](../formal/Collatz/StrongAtypical.lean) costs at most $(k+1)^4$.

## 2. Separation at a moving date

Slide a length-$P$ block through dates $P\le b\le k-P$. For some such date, with $r=L-b$ and $s=N_{b+P}$, we have
$$
 |V|\le4\cdot2^{r-P},\quad |2^r W-3^s V|\le2^{P-12}
 \quad\Longrightarrow\quad 2^r W=3^s V
 \quad(V,W\in\mathbb Z).
 \tag{5}
$$
Here the arithmetic needs two scales. The precision in (5) is $P$, while the factors left over after removing powers of 2 and 3 can cost $B_0=1078m$ bits.

To see this, suppose there is a violation at every date. At the first date $r=k$ and $2^P\le3^s\le2^{2078m}$ by (3) and (4). At the last date $r=2P$ and $s=N_k\ge8700m$ by (3) and $3^5<2^8$. Write $X=2^r|W|$ and $Y=3^s|V|$. Both are nonzero, with the original terms of like sign. At consecutive dates the determinant is divisible by $2^{r-1}3^s$ and bounded in absolute value by $2^{P-12}(Y+Y')<2^{r-1}3^s$. Hence the pairs are multiples of the same primitive pair $x,y$. The multipliers divide a nonzero difference bounded by $2^{P-12}$.

At the left endpoint $X/2^r\le2^{B_0+10}$ by the bound on $V$. At the right endpoint $Y/3^s\le 4\cdot 2^P$. As in [the original determinant proof](CollatzElementaryBarrier.md), stripping the multipliers gives
$$
 x=2^A v,\quad y=3^F w,\quad
 A\ge k-P\ge11B_0,\quad F\ge8700m-P\ge7B_0,
 \quad 1\le v,w\le 2^{B_0+10}.
$$
We now exclude $0<\delta=|x-y|\le2^{B_0+10}$. This completes [the sliding argument](../formal/Collatz/SharpSlide.lean).

## 3. The asymmetric coefficient

Choose $\ell=\min(\lfloor A/114\rfloor,\lfloor F/72\rfloor)$ or one less so that $x-y=(-1)^{21\ell}\delta$. Put $(N,j,q)=(57,21,19)\ell$. Extract the coefficient of $z^j$ in $(9-z)^N(1-z)^{-q-1}$. The direct expansion gives divisibility by $9^{N-j}$. Expanding $9-z=8+(1-z)$ gives the [identity](../formal/Collatz/SharpPade.lean)
$$
 9^{36\ell}\mid 8^{38\ell}M+(-1)^j E,
$$
$$
 M=\sum_{i=0}^q\binom Ni\binom{j+q-i}j 8^{q-i},
 \qquad E=\sum_{i=q+1}^N\binom Ni\binom{i-q-1}j 8^{N-i}.
$$
Use $\binom{j+q-i}j\le2^{j+q-i}$ for the first sum and $\binom{i-q-1}j20^j\le21^{i-q}$ for the second. The [bounds](../formal/Collatz/SharpPadeBounds.lean) give
$$
 0<16^N M\le 2^{97\ell}17^N,\qquad 0\le21^q20^j E\le29^N .
$$
Consequently $2^{11\ell}M\le9^{36\ell}$ and $2^{11\ell}E\le8^{38\ell}$.

Write $x=8^{38\ell}U$. Since $9^{36\ell}\mid y$, the positive integer $\delta M+UE$ is a multiple of $9^{36\ell}$. But $A\le114\ell+228$ or $F\le72\ell+144$. Using $8^{38}\le9^{36}$ in the first case, or $x\le y+\delta$ and $3^{144}\le2^{229}$ in the second, gives $x\le2^{B_0+240}9^{36\ell}$. Hence
$$
 2^{11\ell}(\delta M+UE)\le 2^{B_0+241}9^{36\ell}
 <2^{11\ell}9^{36\ell},
$$
a [contradiction](../formal/Collatz/SharpObstruction.lean) for $B_0\ge10000$.

## 4. Counting the possible differences

Split the word at $0,P,b,b+P,k,L$. For a piece starting at $j$ of length $v$, write $x=T^j(n)\bmod 2^v$ and $f=N_{j+v}-N_j$. Its numerator $B_v=2^vT^v(x)-3^f x$ depends only on this residue. It is nonnegative and less than $3^v$. Define, with $r=L-j$ and $s=N_{j+v}$,
$$
 Z_j=-3^{-s}B_v\bmod 2^r,\qquad H_j=\lfloor Z_j/2^{r-P}\rfloor
$$
using the least nonnegative representative. The affine identities telescope to $\sum_j2^j Z_j\equiv n\bmod 2^L$. Even if a piece is empty, its zero contribution can be included. This sum determines $n$ on $I$. The [rounded relation](../formal/Collatz/StrongLayout.lean) is
$$
 \sum_j H_j+d_0=q2^P+H,\quad q<5,\quad 0\le d_0<6,\qquad
 H=\lfloor n/2^k\rfloor\bmod 2^P.
$$
Indeed, divide by $2^k$ and keep the carry from the five discarded fractional parts. On $I$ there are at most two possible $H$, including when the high digits wrap around.

Let $d$ be the least nonnegative integer such that every suffix of the first piece with length $u$ and odd count $w$ has $3^w\le2^{u+d}$. Then $d\le78m$. Every suffix of the middle piece satisfies the same bound with $e=78m+1-d$. If $d>0$, combine it in (4) with a first suffix violating the bound for $d-1$. For $d=0$ use the empty suffix. Hence the [numerator bounds](../formal/Collatz/StrongHeights.lean) are
$$
 B_{\rm first}\le\min(P2^{P+d},P3^{N_P}2^G),\qquad
 B_{\rm middle}\le P2^{P+e}.
$$
The contribution at position $i$ of an odd step is $2^i$ times 3 raised to the number of subsequent odd steps in that piece. Apply the suffix bound to each summand. For the second bound on the first piece apply (3) to the prefix through $i$.

Fix $b,N_P,N_b,N_{b+P},t=N_k,z=N_L-N_k,q,d_0,H,d$. There are at most $60(k+1)^7$ [records](../formal/Collatz/StrongShape.lean). Once the two intervening pieces are given, the first, middle and last rounded values have a prescribed sum. At fixed $z$ the last value determines its residue modulo $2^P$ exactly.

For the first or middle piece consider four inputs with the specified local count and the stated numerator bound. Write $\Delta$ for their signed sum with signs $+,-,-,+$ and suppose $\Delta H_j=0$. Then $V=\Delta Z_j$, $E=\Delta B_v$ satisfy
$$
 2^rW=3^s V+E,\quad |V|\le2\cdot 2^{r-P},\qquad
 3^f\Delta x+E\equiv0\bmod 2^P.
 \tag{6}
$$
In the first piece $f=s$, so $\Delta x\equiv V\bmod 2^P$. Here $3^s\le2^{P+d}$, whence $|W|\le3\cdot2^d$. Also $|V-2^rW/3^s|\le2P2^G$. This gives a list of at most $2^{d+G+\lfloor m/8\rfloor}$ possible differences modulo $2^P$.

For the middle piece, divide the range $|E|\le2P2^{P+e}$ into integer intervals of length $2^{P-12}$. Subtract (6) for any two collisions in one interval. By (5) the two $E$ must be equal. Each interval therefore gives at most one difference modulo $2^P$. The number of intervals is at most $2^{e+\lfloor m/8\rfloor}$. Both estimates use $20000000m\le2^{\lfloor m/8\rfloor}$ for $m\ge1000$. The product of [the two list sizes](../formal/Collatz/StrongCollision.lean) is at most $2^{79m+\lfloor m/2\rfloor}$.

## 5. A four-copy probability with memory

Now take $a=1.709000051$, $b_0=1.402309577$, $Z=(1+a)/b_0$. On a full period of $P$ bits give each residue probability $a^{N_P}/(1+a)^P$. Consider four independent samples and the congruence $\sum_i C_i x_i\equiv j\bmod 2^P$ with odd coefficients. For the four low bits $\epsilon_i$, retain only choices for which $3j+\sum_i C_i\epsilon_i$ is even. The next congruence on the shortcut images has
$$
 C'_i=(3-2\epsilon_i)C_i,\qquad j'=(3j+\textstyle\sum_i C_i\epsilon_i)/2 .
$$
Conditional on the bits, the new residues are independent with the same weight rule for $P-1$ bits.

A [table of 1024 integers](../formal/Collatz/BarrierFourSharpTable.lean) gives a function $W(C\bmod 8,j\bmod4)$ between $50000$ and $100000$ such that
$$
 \sum_{\epsilon\ {\rm retained}}
 \frac{a^{\sum_i\epsilon_i}}{(1+a)^4}\, W(C',j')
 \le 0.5005\, W(C,j).
$$
The extra bit needed for $j'$ makes 2048 rows. Lean [reduces to these rows](../formal/Collatz/BarrierFourSharpRows.lean) and checks the integer inequalities by kernel reduction. A [separate rational calculation](../checks/verify_four_sharp.py) finds maximum ratio $0.500367211646111\ldots$. By [induction](../formal/Collatz/BarrierFourSharp.lean) each prescribed difference has probability at most $2(0.5005)^P$.

Let $C_0$ count starts in one record. Use the two applications of Cauchy–Schwarz in [§6 of the earlier proof](CollatzElementaryBarrier.md). For a fixed sum the fourth power of the weighted count is bounded by the product of the two balanced collision sums and the squared sum of squared weights on the last piece. The latter sum of squares is at most $a^z(1+a)^P$. The intervening pieces cost at most $(1+a)^{k-2P}$ before raising to the fourth power. Applying the lists in §4 gives [the estimate](../formal/Collatz/StrongTrip.lean)
$$
 (C_0a^{t+z})^4\le 2^{79m+\lfloor m/2\rfloor+2}
 (0.5005)^{2P}(1+a)^{4k+2P}a^{2z}.
$$
Since $a^{41}\ge3^{20}$ and $b_0^{41}\le2^{20}$, (3) gives $b_0^i\le1.501^m a^{N_i}$ at both $k$ and $L$. Square each inequality and multiply. This yields
$$
 C_0^4\le Z^{4k}
 \left(1.501^4\,2^{79}\,1.43\,(0.5005 Z)^{2000}\right)^m
 \le Z^{4k}(0.071)^{4m}.
$$
Here $2^{\lfloor m/2\rfloor+2}\le1.43^m$. The [remaining comparisons](../formal/Collatz/StrongRegularRate.lean) are $0.071\le0.9998118^{14014}$ and $0.9998118Z\le2\cdot0.965725$. Absorb the record count and the polynomial in §1 by increasing the base to $\lambda$. This proves the uniform estimate for (3).

## 6. Deadlines and the first landing

Call $1\le n\le2^k$ blocked if $T^i n>2^{k-\lfloor k/11750\rfloor}$ through $i=k+\lfloor k/14\rfloor$. For $m\ge1000$ these starts [satisfy (3)](../formal/Collatz/StrongExcursion.lean). Indeed $B_i<3^i$ is smaller than half the required numerator at each $i\le L$, and $G\ge1+\lfloor k/11750\rfloor$. Thus there are $O(2^k\lambda^k)$ blocked starts.

For $R\ge10^7$ put $Q=R+\lfloor R/162\rfloor$. From rank $q\le Q$ above $R$, seek the first crossing to rank at most $q-\lfloor q/11750\rfloor$ within $q+\lfloor q/14\rfloor$ steps. [Seventy-three successes](../formal/Collatz/StrongPassRoute.lean) suffice and cost at most $79R$. Each failure occurs at a blocked state. Reconstructing the preceding crossings by [the fiber bound](../formal/Collatz/BarrierPlanCover.lean) costs at most $O((R+1)^4 2^Q\lambda^R)$ initial states in total.

To join this stage to the [adaptive schedule](CollatzAdaptiveDescent.md), write $z_0=0.9659067$. Choose the [largest integer](../formal/Collatz/StrongPassSharp.lean) $S\le R+\lfloor R/184\rfloor$ for which $\lambda^R\le z_0^S$. Then $S\ge R$ and $z_0^{S+1}\le\lambda^R$ since $z_0^{185}\le\lambda^{184}$. Use virtual target $S$ and stop upon reaching rank at most $Q$. At $q>Q$ we have $1380(q-S)>S$, while $1380(9/10)^{49}\le8$. The [reserve comparison](../formal/Collatz/BarrierPlanFast.lean) therefore leaves at least 80 stages in the reserve phase at every unfinished rank. In particular the remaining time covers $q+79R$.

Apply [uniform passage](CollatzUniformPassage.md) with this finite estimate. The [resulting fraction](../formal/Collatz/StrongTransferSharp.lean) missing $[1,2^R]$ by $128x$ is $O_z(z^R)$ for each $z>\lambda$. For a finite set $A$ and $X\ge2^R$, also reject starts whose first visit lands in $A$. The fraction rejected is
$$
 O_c\!\left(c^R\left(\lambda^R+|A|2^{-R}\right)\right)\qquad(c>1).
$$
Indeed [split the last passage](../formal/Collatz/BarrierPlanSites.lean) into at most 129 pieces of length at most $R-129$. As in [§8 of the earlier proof](CollatzElementaryBarrier.md), count the fibers ending in $A$ and combine them with the blocked starts before applying the earlier landing bound at rank $Q$.

Since $0.96572511\cdot2^{0.0503155}<1$, use $z=2^{-0.0503155}$ and $R=\lfloor\log_2 B\rfloor$. For a first descent from above $B$, $3^{N_i}\le2^i$ and $3^{12}\ge2^{19}$ give $19N_i\le12i$. The ordinary time is $i+N_i$, proving (1).

## 7. Compressing the joint image

For a failure of (3), fix a witnessing $i$ and $f=N_i$. The slope is less than $2^{-G}$. The [affine bound](../formal/Collatz/StrongImage.lean) places the states at time $i$ in an interval starting at $\lceil3^f s/2^i\rceil$ of length $2^{k-G+1}$. The source contributes less than $2^{k-G}$ of variation and $B_i/2^i<3^i/2^i\le2^{k-G}$. Continue from there at the remaining time, adding $f$ to the odd count. There are $O((k+1)^2)$ choices of $i,f$. Count all starts satisfying (3) directly.

This [recursion](../formal/Collatz/StrongImageRate.lean) can precede any joint image bound at the reduced rank. It costs at most $15k/14$ steps, with $k-G+1\le0.999915k+4$. For large ranks the rank decreases. Thus an exponent $a$ for the continuation can be replaced by any $a'>0.999915a$ with $2^{a'}\ge2\lambda$, absorbing the polynomial for the continuing terms.

[Seven binary rounds](../formal/Collatz/TraceTranslated.lean) give exponent at most $(21374+1126(0.35)^7)/22500<0.94999$ after $7k$ steps. Prepend four slope descents, using in order
$$
 0.94991,\quad 0.94983,\quad 0.94975,\quad \log_2(1.9314502).
$$
The [last exponent](../formal/Collatz/StrongImageFast.lean) lies between $0.94968$ and $0.949685$. The total time allowance is $(7+4\cdot15/14)k$, proving (2).

Every simple shortcut trajectory therefore visits $I$ at most $K(1.9314502)^k+12k$ times. All but its last $12k$ positions inject into the endpoints. All periodic points in $I$ together satisfy the bound without the additive term because iteration is injective on them. For the [finite inverse tests](CollatzFiniteTraces.md) take time $12(k+2)$. The [common budget](../formal/Collatz/StrongImageTrace.lean) for target count and test depth, including the auxiliary $O(k2^{k/2})$ cost, is
$$
 O(1.9314502^k)=o\!\left(2^{(H_2(\log_3 2)-1/3700)k}\right).
$$
The two required comparisons remain open.

## 8. Component and branch masses

The [terminal branch index and least component representative](CollatzTerminalBranches.md) have the following property. At time $i$ the original label $f(n)$ is unchanged or $2^{f(n)}\le2^i n$. For the component the label is always unchanged. A terminal label can be lost only after visiting its defining root. At rank $k$ an unblocked start at sufficiently large rank descends to rank at most $k-1$, so it contributes an old label or one of $O(k)$ small indices. Adding the blocked counts over ranks gives only $O((2\lambda)^k)$ [different labels](../formal/Collatz/StrongTransferLabels.lean) below $2^k$.

For either mass distribution $(p_j)$, the [omitted mass](../formal/Collatz/StrongTransferMass.lean) is $O_r(r^k)$ for every $r>\lambda$ by the first landing estimate. This gives
$$
 \sum_j\min(p_j,2^{-k})=O_r(r^k).
$$
Indeed the retained labels cost at most $O((2\lambda)^k2^{-k})$. Multiply this bound by $2^{(1-a)(k+1)}$ and sum over $k\ge0$. For $0.9496845\le a<1$, the choice $r=0.96572511$ makes the series converge. Each $p_j^a$ with $p_j>0$ is covered by the term $k=\lfloor-\log_2 p_j\rfloor$. Thus [both sums of powers](../formal/Collatz/StrongTransferPowers.lean) are finite.

## 9. Uniformity over infinitely many deadlines

Let $p_j(X)$ be the empirical fraction through $X$ carrying mark $j$, with terminal branches counted only when visited. For either distribution and each $a$ in §8, [the empirical powers](../formal/Collatz/StrongEmpiricalPowers.lean) satisfy
$$
 \sum_j p_j(X)^a\longrightarrow\sum_j p_j^a .
$$
Indeed consider the labels first represented between ranks $k$ and $k+1$. For $X\le 2^k$ they contribute zero. Otherwise the first landing bound shows that [their total empirical mass](../formal/Collatz/StrongEmpiricalLedger.lean) is $O_r(r^k)$ uniformly in $X$. A new component cannot meet $[1,2^k]$, and a terminal label missing there must be lost before the first visit, so that visit can only be a power of two. There are $O((2\lambda)^k)$ possible new labels. Split at mass $2^{-k}$. Larger masses contribute at most their sum times $2^{(1-a)k}$, and smaller ones at most their count times $2^{-ak}$. This gives a summable geometric tail uniform in $X$. Pointwise convergence on the remaining finite set proves the claim.

For each terminal root $j$ choose a deadline $k_j$ and one of the three [clocks](CollatzGaussianClocks.md) with center $c_j$ and standard deviation $\sigma_j$ per square root of a bit. Write $v_j(X)$ for the fraction visiting the root by that deadline. Then
$$
 \sum_j\left|v_j(X)-p_j\Phi\!\left(\frac{k_j-c_j x}{\sigma_j\sqrt x}\right)\right|^a
 \longrightarrow0
$$
[uniformly in all the choices](../formal/Collatz/StrongEmpiricalTerminal.lean), even choices depending on $X$. Each error to power $a$ is bounded by $p_j(X)^a+p_j^a$. The tail estimate above reduces the assertion to the uniform clock limit on finitely many roots.

The power sums also quantify [collision tests](../formal/Collatz/StrongTransferMoment.lean). For $a=0.9496845$ and any $0\le u_j\le p_j$, Hölder gives
$$
 \sum_j u_j\le \left(\sum_j p_j^a\right)^{1/(2-a)}
 \left(\sum_j u_j^2\right)^{(1-a)/(2-a)}.
$$
This controls the total mass of escaping components by their collision probability, and similarly the exceptional mass by the corrected paired-clock gap under the stated cycle length bounds in Lean.

The branch masses still sum to the unknown basin density $h$. Neither (1) at a growing target nor (2) forces $h=1$. The [fixed critical coverage problem](CollatzOverview.md) remains open.
