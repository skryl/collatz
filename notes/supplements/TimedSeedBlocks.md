# A fixed-target improvement using fast consecutive starts

Write T for the shortcut Collatz map, G for starts reaching 1, and α=log₂3. The result below concerns the fixed target 1. It uses two density estimates in addition to the elementary inverse construction.

**Claim.** Let K tend to infinity, let N=⌊K/4⌋, and let q be the largest continued-fraction denominator of α with q≤N. For all sufficiently large K and every x≥2^(3K), there is an integer n with

$$
 x<n\le x\left(1+\frac{C}{q\sqrt{\log q}}\right),
 \qquad T^t(n)=1,\qquad t\le \log_2 n+K.
$$

The constants are independent of x and K. Here and below log denotes the natural logarithm unless a base is shown. This argument is a deduction on paper. The elementary inverse walk and its finite trajectories are checked separately in Lean.

**Fast blocks.** Mazur's Theorem 1.1 supplies δ>0 such that at least δY integers up to every sufficiently large Y reach 1 in at most 10.46 log Y ordinary steps. At least δY/2 of these lie above δY/2. Leen's Lemma 10.1, with h=⌊(log₂Y)/2⌋, bounds the number of starts in [1,Y] whose block of H adjacent edges fails to merge by H(Y·O(h^(-1/2))+2^h). Choose H=⌊c√log Y⌋ with c>0 sufficiently small. Fewer than δY/2 starts are excluded, so some fast anchor m≥δY/2 has every edge in [m,m+H] absorbed. All members agree at ordinary time 2h. If m reaches 1 afterwards, its neighbors share the remaining orbit. If m reaches 1 beforehand, the shared state lies in the three-cycle containing 1. Thus every seed in the block reaches 1 in O(log Y) ordinary steps, hence also in O(log Y) shortcut steps. [Mazur, Theorem 1.1](https://proofatlas.ai/formalizations/positive-density-log-time-collatz/) · [Leen, Lemma 10.1 and Theorem 2.11](https://doi.org/10.5281/zenodo.23268751)

**Filling the gaps between rotations.** Choose Y=⌊κq√log q⌋ with κ>0 sufficiently small. The interval [log₂m,log₂(m+H)] has length at least 8/q, since m+H≤2Y and log(1+u)≥u/2 for 0≤u≤1. Along this interval the admissible seeds, those coprime to 3, have gaps O(1/Y) in logarithm, including the endpoints. The q points kα modulo 1, 0≤k<q, have largest circular gap at most 3/q. Indeed |α−p/q|<1/q² for the corresponding convergent, and each point is within 1/q of a distinct uniform grid point.

For any admissible seed u in the block, take j bounded inverse steps as in FastInverseWalk. Write u_j for the resulting start and B_j for its shortcut time back to u. The recurrence 3u_i+1=2^(b_i)u_(i−1), with 5u_(i−1)≤u_i≤171u_(i−1), gives

$$
 \log_2 u_j=\log_2 u+B_j-j\alpha-E_j,\qquad
 E_j=\sum_{i=1}^j \log_2(1+1/(3u_i))=O(1/Y).
$$

Every implicit constant here is uniform over j and the seed block. Let θ=log₂x modulo 1 and choose a fixed shift D/Y exceeding both the maximal admissible-seed spacing and the maximal E_j. There exists j<q such that θ+D/Y+jα lies in the seed interval modulo 1 with a margin of at least 1/q from its endpoints. Select the first admissible seed at or above that phase in the interval. Its inverse path has phase strictly above θ and within O(1/Y) of θ in the positive circular direction. Since u_j≤171^N·2Y≤x, a nonnegative dyadic dilation n=2^r u_j lies in the claimed interval. Its time through u to 1 is at most r+B_j+O(log Y). Substituting the formula for log₂u_j gives excess time at most jα+O(log Y)≤K.

**Rate.** Theorem 1 of Bondareva, Luchin and Salikhov gives ||qα||≫q^(-4.116201). Therefore q≫K^(1/4.116201), by the continued-fraction upper bound ||qα||<1/q_next and q_next>N. This yields a window of length O(x/((log x)^(1/4.116201)√loglog x)) when, for example, K=⌊(log₂x)/4⌋. For K=4q along the sequence of convergent denominators, the window length is O(x/(K√log K)). Both conclusions retain the displayed bound on the shortcut time. [Bondareva, Luchin and Salikhov, Theorem 1](https://www.chebsbornik.ru/jour/article/download/422/362)

## Larger fast blocks from balanced fusion

Jivatmanx’s December 3, 2026 research note proves the logarithmic fusion bound used in this section and at the endpoint below. Its final page also proves that a positive proportion of positions in every interval of length at least $Y/(\log Y)^{1/10}$ inside $[Y,2Y]$ begin whole blocks visiting a prescribed target at a common first-arrival clock. Here fast seeds and inverse rotations give a witness near each prescribed $x$ with an explicit upper bound on its arrival time. [Jivatmanx, theorem and “Whole blocks reaching a fixed target”](https://raw.githubusercontent.com/Jivatmanx/open-math-agents/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf)

Fix $0<a<1/2$ and put $W_a(y)=\lfloor\exp((\log y)^a)\rfloor$ for $y\ge 2$. Use the growing-block fusion estimate in the following form. Apart from $o(Y)$ anchors up to $Y$, every member of the consecutive block starting at $m$ of length $W_a(m)$ has the same shortcut state at some common time $F=O(\log Y)$. The balanced version also gives equality of accumulated odd-step counts. Equality of states at the common time suffices here. The same argument works if the block length is prescribed as $W_a(Y)$ throughout a fixed band $\sigma Y\le m\le Y$.

**Fixed-target consequence.** With $K,N,q$ as above, for all sufficiently large $K$ and every $x\ge 2^{3K}$ there is an integer $n$ and a shortcut time $t$ such that
$$
 x<n\le x\left(1+\frac{C_a}{qW_a(q)}\right),\qquad
 T^t(n)=1,\qquad t\le \log_2 n+K.
$$

To see this, set $H=W_a(q)$ and $Y=\lfloor qH/128\rfloor$. Let $d>0$ be the lower proportion in Mazur's fast-start theorem, decreased if necessary to absorb endpoint conventions. For every large $Y$ there are at least $dY/2$ fast anchors in $[dY/2,Y]$. The $o(Y)$ fusion exceptions cannot exhaust these anchors. Choose one fast, fused anchor $m$ in that band. Since $H\to\infty$, eventually $m\ge q$, so all $H$ members $m,\ldots,m+H-1$ are covered. If the anchor's first shortcut hit of 1 is at time $s\ge F$, all $H$ starts hit 1 at time $s$. If $s<F$, their common state at $F$ is on the shortcut cycle $1,2$, and they all hit 1 by $F+1$. In either case every seed has shortcut hitting time $O_a(\log Y)$. The ordinary hitting-time bound in Mazur's theorem bounds the shortcut first-hit time as well. [Mazur, Theorem 1.1](https://proofatlas.ai/formalizations/positive-density-log-time-collatz/)

The interval of seed phases has length
$$
 \log_2(m+H-1)-\log_2 m
 \ge \frac{H-1}{(m+H-1)\log 2}>\frac{8}{q}
$$
for large $q$, since $m+H-1\le2Y$. Successive integers coprime to 3 have gaps of at most two, so the admissible logarithmic phases have spacing $O(1/Y)$. Apply the earlier rotation-and-dilation argument to this interval, including its positive phase shift to enforce $n>x$. It gives $n/x=1+O_a(1/Y)$. The pre-dilation source is at most $171^{K/4}2Y\le x$, since $\log Y=\log q+(\log q)^a+O(1)=O(\log K)$. The total shortcut time is $r+B_j+O_a(\log Y)$, where $r$ counts the initial halvings of the dyadic dilation. Its excess over $\log_2 n$ is at most $j\alpha+O_a(\log Y)\le (\alpha/4)K+O_a(\log K)\le K$. Thus the longer seed block changes the spatial precision while respecting the same time budget.

A version using odd anchors and the odd progression $m,m+2,\ldots$ gives the same order. A positive proportion of odd anchors in some fixed band $[cY,Y]$ are fast. Indeed, among the fast starts in $[dY/2,Y]$, discard multiples of $2^{b+1}$ with $2^{-(b+1)}<d/4$. Taking the odd part sends the remaining starts into $[dY/2^{b+1},Y]$ with at most $b+1$ preimages per odd part, and preserves the fast upper bound. An $o(Y)$ exceptional set of odd anchors still leaves a fast, fused block. The admissible seeds on that progression have spacing at most four, which gives the same logarithmic precision.

**All scales and denominator scales.** With $\rho=1/4.116201$, the 2018 two-logarithm estimate gives $q\gg K^\rho$. Since $a<1$, $(\rho\log K+O(1))^a=(\rho\log K)^a+o(1)$. The window length is therefore
$$
 O_a\left(\frac{x}{K^\rho\exp((\rho\log K)^a)}\right).
$$
In particular one can take $K=\lfloor(\log_2 x)/4\rfloor$, replace $K$ by $\log x$ in this bound, and retain the stated hitting-time conclusion. At $K=4q$ for convergent denominators, the bound is $O_a(x/[K\exp((\log K)^a)])$ for every $x\ge2^{3K}$. If one uses Chudnovsky's preprint bound on the irrationality exponent as a further input, the all-scale formula holds for each fixed $0<\rho<1/2$, with a constant depending on $\rho$. [Bondareva, Luchin and Salikhov, Theorem 1](https://www.chebsbornik.ru/jour/article/download/422/362) · [Chudnovsky, Theorem 11.1](https://arxiv.org/abs/2610.28079)

**Comparison with the earlier fusion estimate.** The November 9 rStation preprint gives the Haar bound $O((1+\log D)^4/\sqrt t)$ and transfers it to integer anchors. At $t\asymp\log Y$ that bound already gives the required $o(Y)$ exceptional set for $\log D=o((\log Y)^{1/8})$. Consequently exactly the same fixed-target witness and time calculation already work for every fixed $a<1/8$ from that source. The finite bound also allows $D=\lfloor\exp(b(\log Y)^{1/8})\rfloor$ for a sufficiently small constant $b>0$ depending on the fast density, since the exceptional proportion is then $O(b^4)$, small enough to intersect the fast anchors. The December 3 estimate covers unit coefficient at $a=1/8$ and every fixed $1/8<a<1/2$ for the displayed witness. [Synchronization of growing Collatz blocks and selected references, Theorem 1 and integer transport](https://rstation.ai/problems/collatz/papers/124)

## Endpoint from a positive proportion of fast anchors

The logarithmic estimate of Jivatmanx, also obtained by the multistage argument, $\Pr(T_D>h)\le C(1+\log D)/\sqrt{h+1}$ also gives an endpoint for the witness estimate. There are constants $b>0$ and $C_1>0$ such that for every sufficiently large $K$ and every $x\ge2^{3K}$ there exist integers $n,t$ with
$$
 0<n-x\le \frac{C_1 x}{q\exp(b\sqrt{\log q})},
 \qquad T^t(n)=1,\qquad t\le\log_2 n+K .
$$
Here $q$ is again the largest continued-fraction denominator of $\log_2 3$ at most $K/4$. The constant $b$ may depend on the fast-start density and the absolute constant in the fusion estimate. [Jivatmanx, December 3 research note](https://raw.githubusercontent.com/Jivatmanx/open-math-agents/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf) · [Multistage derivation](../CollatzBlockFusion.md) · [Fast-start density, Theorem 1.1](https://proofatlas.ai/formalizations/positive-density-log-time-collatz/)

Let $d>0$ be the same fast-start density lower bound as above. At height $Y$, use the fixed width $D=\lfloor\exp(b\sqrt{\log Y})\rfloor$ and deadline $h=\lfloor(\log_2Y)/2\rfloor$. The unfused event is periodic in the anchor modulo $2^h$. Its fraction among the integer anchors up to $Y$ is at most its Haar probability plus $2^h/Y$. Thus that fraction is at most
$$
 C b\sqrt{2\log 2}+o(1) .
$$
Choose $b$ sufficiently small that the displayed constant is less than $d/4$. For every sufficiently large $Y$ the exceptional fraction is less than $d/2$, whereas at least $dY/2$ anchors in $[dY/2,Y]$ are fast. One fast anchor therefore has its entire block fused by $h$. The argument above gives a common $O(\log Y)$ bound for hitting 1 from every member, including when the anchor first reaches 1 before $h$. A fixed positive overlap suffices for this conclusion.

Now take $H=\lfloor\exp(b\sqrt{\log q})\rfloor$ and $Y=\lfloor qH/128\rfloor$. Eventually $Y\ge q$ and $D\ge H$. The fused fast block contains $H$ consecutive seeds, with log-phase span exceeding $8/q$ and admissible spacing $O(1/Y)$. Rotation, inverse descent and dyadic dilation give the claimed overshoot $O(x/Y)$, with $\log Y=O(\log K)$ and the same strict time margin $j\alpha+O(\log K)\le K$.

With the published two-logarithm bound $\rho=1/4.116201$, this gives the all-scale width
$$
 O\left(\frac{x}{K^\rho\exp(b\sqrt{\rho\log K})}\right).
$$
In particular $K=\lfloor(\log_2 x)/4\rfloor$ gives $O(x/[(\log x)^\rho\exp(b\sqrt{\rho\log\log x})])$. At $K=4q$ the denominator-scale width becomes $O(x/[K\exp(b\sqrt{\log K})])$. Indeed $\log q\ge\rho\log K-O(1)$ implies $\sqrt{\log q}\ge\sqrt{\rho\log K}-O(1/\sqrt{\log K})$. With the additional Chudnovsky input the all-scale formula holds for each fixed $0<\rho<1/2$. The preceding comparison with paper 124 gives the corresponding earlier endpoint with $(\log q)^{1/8}$ in the exponential. The present bound uses $\sqrt{\log q}$.

## Using nearly all of the odd-step budget

The logarithmic fusion theorem and the existence of long target-hitting blocks are prior results of Jivatmanx. The following refinement concerns the index range of the inverse rotations needed to find a fast hit near a prescribed $x$. It keeps the same condition $x\ge2^{3K}$.

Let
$$
 N_*=\left\lfloor \frac{K-20\log K}{\alpha}\right\rfloor .
$$
For large $K$, the endpoint witness bound above holds with $q$ equal to the largest denominator at most $N_*$. One can also use the actual largest circular gap $g$ between the points $j\alpha\pmod 1$ for $0\le j\le N_*$. Writing $R=1/g$, the upper bound on $n-x$ is
$$
 O\left(\frac{x}{R\exp(b\sqrt{\log R})}\right),
 \qquad T^t(n)=1,\quad t\le\log_2 n+K .
$$
Here $R\le N_*+1$ by the sum of the circular gap lengths, and $R\ge q/3$ by the continued-fraction grid estimate. The constants absorb this factor of three. Using $g$ takes account of points added between successive denominators.

A shorter inverse rule gives the necessary height control. For $u\ge4$ coprime to 3, among $b_0\in\{2,3,4,5\}$ there are two exponents of the parity for which $2^{b_0}u\equiv1\pmod3$. Their products modulo 9 are distinct, because the exponents differ by two and $4\not\equiv1\pmod9$. At least one product is 4 or 7 modulo 9. Choose that exponent. Then $v=(2^{b_0}u-1)/3$ is a positive odd integer coprime to 3 with
$$
 \tfrac54 u\le v\le\tfrac{32}{3}u .
$$
The lower inequality uses $u\ge4$. Exactly $b_0$ shortcut steps take $v$ to $u$. This alternative selector and the bounds in this section are proved here on paper.

Repeat from any admissible seed in the fast block. After $j$ inverse moves the same log-phase formula holds; its error is at most $4/(3u\log 2)$ by geometric summation. All resulting starts before dyadic dilation are at most $2Y(32/3)^{N_*}\le x$ for large $K$, since $\log_2(32/3)/\alpha<3$ and $\log Y=O(\log K)$. Take $H=\lfloor\exp(b\sqrt{\log R})\rfloor$, $Y=\lfloor RH/128\rfloor$. The block has log-phase span exceeding $8/R=8g$, so some rotation index $j\le N_*$ realizes the same strict overshoot of order $1/Y$. All its seeds have shortcut hitting time at most $10.46\log Y+1$, by the fast-anchor and common-state argument. Since $R\le N_*+1\le K$ for large $K$, $\log Y\le\log K+b\sqrt{\log K}+O(1)$. The total excess time therefore obeys
$$
 t-\log_2 n
 \le j\alpha+10.46\log Y+1+O(1/Y)
 \le j\alpha+20\log K
 \le K .
$$
For a convergent denominator $q$, taking $K=\alpha q+30\log q$ is sufficient for $N_*\ge q$ when $q$ is large. This replaces the earlier choice $K=4q$. For comparison, each actual odd step adds at least $\alpha$ to shortcut time in excess of $\log_2 n$ along a path from $n$ to 1. This follows by summing the logarithmic change at each step. The index range here comes within $O(\log K)$ of the resulting general ceiling for the number of odd steps. The unrestricted spatial gaps of the full target basin remain a separate question.

## An odd witness with the same time bound

There is also an odd start reaching 1 in a window of the same order. Let $q_2$ be the largest continued-fraction denominator of $\alpha/2$ at most $N_*$. For all large $K$ and $x\ge2^{3K}$ there is a positive odd integer $n$ with
$$
 0<n-x\le \frac{C_2 x}{q_2\exp(b\sqrt{\log q_2})},\qquad
 T^t(n)=1,\qquad t\le \log_2 n+K .
$$
The all-scale exponent estimates above also apply to $\alpha/2$. For example, a lower bound for $|q\alpha-p|$ for every integer $p$ applies to $2|q\alpha/2-p|=|q\alpha-2p|$.

Choose the fast block with $H=\lfloor\exp(b\sqrt{\log q_2})\rfloor$ and $Y=\lfloor q_2 H/256\rfloor$. Use its seeds $u\equiv1\pmod3$, which have spacing three. For every such $m$, exactly one $d\in\{2,4,6\}$ satisfies $2^d m\equiv4\pmod9$, since $2^2,2^4,2^6$ represent all three units congruent to 1 modulo 3. Its odd parent $(2^d m-1)/3$ is again 1 modulo 3 and for $m\ge4$ lies between $5m/4$ and $(64/3)m$. Thus all inverse exponents and their sums $B_j$ are even. Compare phases modulo **two** log units. The points $j\alpha$ for $1\le j\le q_2$ in that circle have maximum gap at most $6/q_2$, by the grid estimate for $\alpha/2$ and translation. This range guarantees a final odd inverse move. The seed-block phase span exceeds $16/q_2$ and the admissible-seed spacing and accumulated affine error remain $O(1/Y)$.

The phase construction now gives $x<2^r m_j\le x(1+O(1/Y))$ with $r\ge0$ **even**. The height check uses $\log_2(64/3)/\alpha<3$, and the excess-time check is the same as above. Write $3m_j+1=2^d m_{j-1}$ for the last inverse move. Absorb all $r$ extra halvings into that move by setting
$$
 n=\frac{2^{r+d}m_{j-1}-1}{3}=2^r m_j+\frac{2^r-1}{3}.
$$
Since $r$ is even, $n$ is an integer. It is odd, and $r+d$ shortcut steps take it to $m_{j-1}$. Its full certified hitting time is therefore the same as that of $2^r m_j$. The upward adjustment is at most $2^r m_j/(3m_j)=O(x/Y)$ because $m_j\ge u\gg Y$. It preserves the strict lower bound $n>x$, the spatial upper bound, and the time bound $t\le\log_2 n+K$. This removes the possibly long initial run of even steps from the chosen start.

## Every fixed number of consecutive starts

For each fixed integer $d\ge1$, every sufficiently large $K$ and $x\ge2^{3K}$, there is a block of $d$ consecutive integers in
$$
 \left(x,\ x+O_d\!\left(\frac{x}{K^\rho\exp(b\sqrt{\rho\log K})}\right)\right],
 \qquad \rho=1/4.116201 ,
$$
all of which first reach 1 at the same shortcut time $t$. For its least member $n$, one has $t\le\log_2 n+K$. The constant in the width and the onset may depend on $d$. Here $b>0$ may be taken from the endpoint fast-block estimate above. This statement places a fixed-length block near each prescribed $x$ and bounds its common arrival clock. Jivatmanx's existing result addresses much longer blocks in the wider intervals specified in that paper. [Jivatmanx, final page](https://raw.githubusercontent.com/Jivatmanx/open-math-agents/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf)

**Prescribing a unit residue.** Given $Q=3^s$ with $s\ge1$, fix a unit $c\pmod Q$. The preceding single-start construction can require the witness $m$ near a prescribed $y$ to satisfy $m\equiv c\pmod Q$. Write $L=2\cdot3^{s-1}$, the order of 2 modulo $Q$. Use only members of the fast block congruent to $c$. Their gaps in logarithm are $O_Q(1/Y)$. For each such current seed $u$, choose a bounded exponent $e\ge2$ with
$$
 2^e u\equiv3c+1\pmod{3Q} .
$$
The powers of 2 generate the units modulo $3Q$, so one may take $2\le e\le 3L+1$. The odd parent $(2^e u-1)/3$ again belongs to the required residue class, and successive parents grow by at least $5/4$ for large $u$. The primitive-root assertion here follows, for instance, from $v_3(4^{3^k}-1)=k+1$ by binomial induction. Every $e$ has the same residue $e_0\pmod L$, because $2^e\equiv (3c+1)c^{-1}\pmod Q$. Work on the circle of length $L$ with rotation parameter $\beta=(\alpha-e_0)/L$ on the unit circle. All dyadic dilations used to align with $y$ now have exponent divisible by $L$, preserving the prescribed residue.

For explicit parameter choices take $N=\lfloor K/(3L+5)\rfloor$, the largest denominator $q'$ of $\beta$ at most $N$, $H=\lfloor\exp(b\sqrt{\log q'})\rfloor$ and $Y=\lfloor q'H/(256L)\rfloor$. The seed block spans more than $8L/q'$ in log units and the maximal circular gap of the first $q'$ rotations is at most $3L/q'$. The inverse source before dilation is at most $2Y\cdot 2^{(3L+1)N}\le2^{2K}$ for large $K$. These choices give an $O_Q(y/Y)$ overshoot and excess hitting time at most $N\alpha+O_Q(\log K)$. They work for $y\ge c_0 2^{3K}$ for every fixed $c_0>0$, because the pre-dilation height bound has a strict margin. Also $\|q\beta\|\ge\|q\alpha\|/L$, so $q'\gg_Q K^\rho$. Thus the same all-scale spatial estimate holds for the residue-constrained witness. The fixed modulus only changes constants and onset.

**Lifting a synchronized block.** For $d\ge2$, the December 3 estimate guarantees a finite horizon $h$ and an integer residue representative $r$ for which $r,\ldots,r+d-1$ have identical $h$-step endpoints $v$ and the same odd-step count $s$. This follows by choosing $h$ large enough that fusion before $h$ has positive probability and using the exact binary cylinders. Here $s\ge1$, since a block containing two consecutive inputs cannot have zero odd steps on every path. The last odd step has a unit output modulo 3 and the subsequent halvings preserve that property, so $v$ is a unit modulo $Q=3^s$. The finite parity formula gives the exact affine identity
$$
 T^h(2^h z+r+i)=Qz+v\qquad(0\le i<d,\ z\ge0).
$$

Prescribe the comparison height $y=v+Q(x-r)/2^h$ and obtain a fast target visitor $m>y$ in the unit residue $v\pmod Q$ by the preceding argument. Then $z=(m-v)/Q$ is a nonnegative integer, and the block with least member $n=2^h z+r$ lies strictly above $x$. Its overshoot has the asserted order, since $y\asymp_d x$ and $d$ is fixed. Its common hitting time is at most $h+\log_2 m+N\alpha+O_d(\log K)$. As $m=Q(n-r)/2^h+v$, this is at most $\log_2 n+\log_2 Q+N\alpha+O_d(\log K)\le\log_2 n+K$. All states in the first $h$ steps exceed 1 for large $x$, by $T^j(n+i)\ge(n+i)/2^j$. Following the common state $m$ to its first hit of 1 therefore yields a common *first*-arrival clock. For $d=1$ the earlier theorem applies directly.

In the smallest example $T^3(8z+4)=T^3(8z+5)=3z+2$. A fast visitor in the class $2\pmod3$ near $3x/8$ consequently supplies an adjacent even and odd pair near $x$.

The residue can also be imposed after the phase selection by reallocating the last inverse move's halving steps. This yields a uniform bound when the run length grows with the time budget, and controls the **ordinary** clock. [Growing timed runs near a prescribed integer](../CollatzTimedRuns.md)
