# Sharp agreement bounds for every short translation pattern

Let $f$ be a binary invariant label of the shortcut Collatz map, with natural mean $h$. Set $\alpha=\log_2 3$, $d=1-\alpha/2=0.2075\ldots$. Write $P_{\lambda,h}$ for the law in [Local fractions](CollatzLocalFractions.md), (19a). We use the [rotation profile](CollatzRotationProfile.md), RP, and its [fair pair bounds](CollatzFairPairProof.md).

## 1. Results

For integers $X,H\to\infty$ with $\log H/\log X\to\lambda\in(0,d]$, choose any fixed number $m$ of integer translations $D_i$ with $|D_i|\le CH$. They can vary arbitrarily with $X$, including coincidences. Put
$$
 A(M)=H^{-1}\sum_{0\le n<H} f(M+n),\qquad
 B(M)=H^{-1}\sum_{0\le n<H}\prod_{i=1}^m f(M+n+D_i).
$$
Then, for uniform integer $X\le M<2X$,
$$
               \mathbb E_M(A(M)^m-B(M))_+\longrightarrow0.         \tag{1}
$$
The convergence is uniform in these deterministic translations. The shifts are fixed **before** sampling $M$.

In particular for every such list
$$
       \frac1X\sum_{X\le n<2X}\prod_i f(n+D_i)
                           \ \ge\ \mathbb E P_{\lambda,h}^m-o(1).   \tag{2}
$$
This is sharp even if one requires one shift to be zero and all the others to lie in $[0,H)$. We may use the complementary label for patterns consisting entirely of zeros. For one translation $|D|\le CH$, (2) and Local fractions (20) imply
$$
   \Pr_M(f(M+D)\ne f(M))
         \ \le\ \frac4\pi h(1-h)\arcsin\sqrt\lambda+o(1).          \tag{3}
$$
The maximum over $0\le D<H$ has this limit. Equivalently, if independent comparisons for a nonresonant slope give disagreement $2h(1-h)$, the maximal disagreement in the translation problem has ratio $(2/\pi)\arcsin\sqrt\lambda$ to that value whenever $0<h<1$.

Under $0<h<1$ it follows from (1) and absence of endpoint atoms in Local fractions (21) that, given any $\varepsilon_X\downarrow0$, a proportion tending to one of the length-$H$ intervals has at least $\varepsilon_X H$ starts for each of the two monochromatic patterns. This applies in particular to arithmetic progressions for **every** prescribed common difference of size $O(H)$, without removing an exceptional set of differences. We do not claim a single set of intervals working for all differences simultaneously. As in Local fractions, a counterexample to Collatz implies $0<h<1$ for the label indicating eventual arrival at one.

## 2. An empirical comparison for counts

We prove a one-sided comparison that permits arbitrary behavior at equal odd counts. In the scaling used below, the counts decorrelate away from coincidence. Near coincidence, negative covariance accumulates negligibly, while positive covariance has the required sign against an independent heat evolution of a common test. We need this comparison locally on average because the final test depends on the input.

Set $x=\log_2 X$. Fix $0<\tau<\lambda$, and put
$$
  v=\lfloor\tau x\rfloor,\quad T_*=\lfloor v/d\rfloor,\quad
  L=2^{v-(\log x)^2},\quad y=x-v .
$$
Here and below unmarked logarithms are natural. Let $u$ be uniform real on $[X,2X]$, and $z$ independently uniform real on $[0,L]$. For $n_i=\lfloor u+z+D_i\rfloor$ let $q_i(t)$ count odd inputs in $t$ shortcut steps and put
$$
         Y_i(t)=\frac{q_i(t)-t/2}{d\sqrt x},\qquad Y_i=Y_i(T_*).
$$
Let $Z$ be a centered normal of variance $\tau/(4d^3)$. For every fixed smooth $\psi:\mathbb R\to[0,1]$ with bounded derivatives through order four,
$$
  \mathbb E_u\left[
          (\mathbb E\psi(Z))^m
          -\mathbb E_z\prod_i\psi(Y_i)\right]_+\longrightarrow0.   \tag{4}
$$
The same statement holds for any fixed bounded step function taking values in $[0,1]$ with finitely many discontinuities and constant on the intervals between them. In either case we may select the function from any fixed finite list depending on $u$. Upper and lower half lines are allowed.

### 2.1. Brackets

In calculations with fresh digits first reveal the shifts and the fractional part of $u$. Since $T_*\le(1-c_\tau)x$ with $c_\tau>0$, discard an incomplete binary period at cost $o(1)$ in total variation. More explicitly we can replace $u$ by a uniform sample of a subinterval with integer endpoints and length a multiple of $2^{T_*}$, losing $O(2^{T_*}/X)$ of the law. This change does not depend on the shifts. Expose the first $T_*$ binary digits of $\lfloor u\rfloor$ from low to high. For each site the successive parity signs $S_i(t)=2(q_i(t+1)-q_i(t))-1$ are fair given the past. Products $S_i(t)S_j(t)$ are predictable, since both active slopes on the fresh digits are odd.

For two independent shifts $z,z'$ at the same $u$, every cross-copy pair satisfies
$$
  \max_{0\le b\le T_*}\left|
         \sum_{t<b} S_i(t) S'_j(t)\right|=o_{\Pr}(x).             \tag{5}
$$
Indeed RP §2.2 applies with zero delays. At fixed $u$ the two starts in question are independent with atom bounds $O(1/L)$ on intervals of length $O(L)$. At a fixed first crossing of depth $w$ and prescribed date, any specified next word of length $b=\lfloor x^{3/4}\rfloor$ thus has probability, including the crossing, $O(x2^{-b})$ if $w\le\log_2 L-b-1$. The nominal depths $dt$ at starts of the consecutive $b$-blocks satisfy this except for the last $O(b)$ dates, and the marginal binomial control moves the crossings by only $O(\sqrt x\log x)$ dates with high probability. This is exactly the two-word calculation in that proof and is unaffected by the arbitrary shifts $D_i,D_j$.

Within one copy write $K=q_j-q_i$, suppressing $t$. For any fixed $\eta>0$ and any weights $W_t$ bounded by a fixed constant and Lipschitz in $(t/x,\mathbf Y(t))$ with fixed constant, we have
$$
    \sum_{t<T_*} W_t\chi(K(t)/\sqrt x)
                          S_i(t)S_j(t)=o_{\Pr}(x)                \tag{6}
$$
for any fixed bounded Lipschitz cutoff $\chi$ vanishing on $[-\eta,\eta]$. We detail it since the gap can return arbitrarily often.

Use blocks of length $b_0=\lfloor x^{1/3}\rfloor$. With probability $1-o(1)$ every full block starting at $t\ge x^{2/3}$ with $|K(t)|\ge\eta\sqrt x$ has sign-product sum at most $\sqrt{b_0}\log x$ in absolute value. To see this, order the sites on each such test so that $k=K(t)>0$. As in RP §2.1, except on a negligible event the affine multipliers and intercepts $F_i,F_j$ at every date are bounded by $x^{10}$ and $k=O(\sqrt x\log x)$.
At fixed counts the integer difference
$$
 c=T^t(n_j)-3^k T^t(n_i)=3^{q_j(t)}2^{-t}(D_j-D_i)+F_j-3^k F_i
$$
lies in an interval of length $O(x^{10}3^k)$, with an arbitrary known center. Prescribing $c$ restricts $F_i$ to an interval of length $O(x^{10}3^{-k})$. The distinct intercept lattice of mesh $2^{-t}$ and the fair first words, using $2^t\ge 3^k\ge 2^{b_0}$, give probability $x^{O(1)}2^{-b_0}$ for a prescribed residue of $c$ modulo $2^{b_0}$ with these counts and current good bounds. Only prefix conditions are used at this date. Prescribed next words also fix the residue of the first state on the fresh bits, costing another $2^{-b_0}$. Thus Hoeffding and the union bound, including the two orders, counts and dates, give the block claim. Freezing the smooth weights including cutoff on each block costs $O(b_0/\sqrt x)=o(1)$ in the normalized sum by bounded increments. This proves (6).

The complementary estimate we need is only
$$
  \mathbb E\sum_{t<T_*}\mathbf1_{\{|K(t)|\le2\eta\sqrt x,\ S_i(t)\ne S_j(t)\}}
                                       \ll \eta x+\sqrt x.        \tag{7}
$$
Indeed when the signs differ the gap changes by a conditionally fair unit step. Otherwise it stays put. For any integer $r$ the expected number of moves from $r$ equals $\mathbb E|K(T_*)-r|-|r|\le\sqrt{T_*}$ by the elementary conditional drift of the absolute value and the second-moment bound. Sum over $r$. In particular, (7) needs no anti-concentration bound for the holding times.

### 2.2. The independent heat comparison

Let $\xi$ be standard normal and on $0\le s\le S=T_*/x$ set
$$
    F(s,w)=\mathbb E\psi(w+\sqrt{S-s}\,\xi/(2d)),\qquad
    G(s,\mathbf w)=\prod_i F(s,w_i).
$$
Then $G_s+(8d^2)^{-1}\sum_i G_{ii}=0$. The derivatives used below are bounded uniformly as $x$ varies, by differentiation under the Gaussian and the heat equation. Taylor expansion along $\mathbf Y(t)$ gives
$$
 \prod_i\psi(Y_i)-G(0,\mathbf 0)
     = M_z+\frac1{4d^2 x}\sum_{i<j}\sum_{t<T_*}
                       G_{ij} S_i(t)S_j(t)+O(x^{-1/2}),\qquad
 M_z=\frac1{2d\sqrt x}\sum_{t<T_*}\sum_i G_i S_i(t),              \tag{8}
$$
where all derivatives are evaluated at $(t/x,\mathbf Y(t))$. The diagonal second-order term has canceled exactly.

For each pair use (6) with a cutoff equal to one at $|K|\ge2\eta\sqrt x$ and vanishing at $|K|\le\eta\sqrt x$. On the complementary support,
$$
       G_{ij}=F_w(s,Y_i(t))F_w(s,Y_j(t))
                           \prod_{l\ne i,j}F(s,Y_l(t))\ge -C\eta,
$$
since $|Y_i(t)-Y_j(t)|\le 2\eta/d$. This is where it matters that the test is the **same** at all sites. The positive sign products on this support therefore cost at most $O(\eta)$ on the lower side, and the negative products have expected absolute cost $O(\eta+x^{-1/2})$ by (7). Taking $\eta$ to zero after $x\to\infty$ shows that the negative part of the full second-order term tends to zero in mean.

The linear term must still be removed conditionally. For independent shifts at the same $u$,
$$
   \mathbb E_u(\mathbb E_z M_z)^2=\mathbb E M_z M_{z'}
   =\frac1{4d^2x}\sum_{i,j}\mathbb E\sum_{t<T_*}
                           G_i G'_j S_i(t) S'_j(t)=o(1).          \tag{9}
$$
Here we work under the full-period replacement in §2.1. The middle equality is martingale orthogonality in the common digit filtration, and the last estimate uses (5) with bounded continuous weights. Explicitly partition time into at most $O(1/\rho)$ blocks of length at most $\rho x+1$. Freezing weights at their left endpoints costs $O(\sqrt\rho)+o(1)$ in mean by the Lipschitz derivative bounds and the martingale second moments of coordinate increments. For fixed $\rho$ the frozen estimate follows from (5) by boundedness, then let $\rho\downarrow0$.

Since $G(0,\mathbf0)\to(\mathbb E\psi(Z))^m$, (8)–(9) give (4). The bounded conclusion passes back to the original law of $u$. Step functions follow by smooth approximation off arbitrarily small fixed neighborhoods of their finitely many jumps, using the marginal binomial limits. For a finite choice of functions sum the positive-part errors. These last arguments apply to the conclusion (4), without changing any filtration by revealing the chosen test.

We also use the one-coordinate two-sided version, obtained from (4) for $m=1$ by testing $1-\psi$ as well. It holds with every fixed original $D_i$. Thus for every fixed interval $I$,
$$
     \mathbb E_u\left|\Pr_z(Y_i\in I)-\Pr(Z\in I)\right|\to0.      \tag{10}
$$

## 3. From counts to labels

Work at fixed $\tau<\lambda$. Partition a large compact interval in the rescaled count variable into finitely many bins $I$ of width at most $\delta$ and upper endpoints $w_I$. Write
$$
 l_I=\left\lceil T_*/2+\sqrt x\,w_I+x^{.45}\right\rceil,\quad
 t_l=\lceil v+\alpha l\rceil,\qquad
 C_{i,I}(u)=f\!\left(\left\lfloor3^{l_I}2^{-t_{l_I}}(u+D_i)\right\rfloor\right).
$$
Use $C_{0,I}$ for the version with no translation. All floors are positive for large $X$. Define
$$
       \psi_{i,u}(w)=\sum_I\mathbf1_I(w)C_{i,I}(u),\qquad
       p(u)=\mathbb E\psi_{0,u}(Z).
$$
The list of possible tests at fixed bins is finite, independent of $X$.

We claim
$$
 \mathbb E_{u,z}\left|f(\lfloor u+z+D_i\rfloor)
                              -\psi_{i,u}(Y_i)\right|
                  \le O_\tau(\delta)+\Pr(Z\text{ outside bins})+o(1).       \tag{11}
$$
This is the one-coordinate rounding argument of RP §4. We give the margins for the present $\tau$, which can be close to $d$. For $U=u+z+D_i$ let $q$ be the count at first crossing of depth $v$. The crossing is at date $t_q$, and RP (7) gives
$$
       q=T_*/2+\sqrt x\,Y_i+O_{\Pr}(x^{2/5})
$$
by binomial concentration through $T_*+O(x^{3/5})$. Thus on the selected bin $0\le l_I-q\le\delta\sqrt x+O(x^{.45})$ outside probability $o(1)$. All required dates through the next such counts lie below $(1-c_\tau)x$ with probability tending to one, decreasing $c_\tau>0$ if necessary.

At the crossing compare the true state to the linear floor at $q$. They have common odd stride on the residual bits and fixed discrepancy $O(x)$ after revealing the fractional part and the stopped prefix. There are at least $\lfloor c_\tau x/2\rfloor$ further fair bits up to exponentially small boundary error. The pair estimate therefore costs $o(1)$. Each adjacent comparison of linear floors from $l$ to $l+1$ costs $O_\tau(x^{-1/2})$ on revealing the digits through $t_{l+1}$, since the former takes one or two steps to leave odd stride and the resulting ternary exponents differ by at most one, with bounded normalized offset. As in RP §4, compare through the entire stated range from $q$ before testing the bin. The summed error is $O_\tau(\delta)+o(1)$ without a factor counting bins. Finally each fixed lower argument moves by $O(2^{-(\log x)^2})$ when $z$ is removed. By the uniform real marginal before rounding on an interval of length comparable to $2^y$, this has vanishing error over the finite list, proving (11).

For each bin,
$$
   \mathbb E_u|C_{i,I}(u)-C_{0,I}(u)|
       \ \ll\ \sqrt{\frac{1+\log(1+H2^{-v})}{y}}+o(1).             \tag{12}
$$
Indeed the signed shift of the integer argument has only two possible values, each $O(1+H2^{-v})$. Apply the equal-slope estimate with $\lfloor y/2\rfloor$ fair bits and atom domination by $O(2^{-y})$ on $O(2^y)$ integers. The constant here is independent of the bins and of $\tau$. Importantly, using (10),
$$
 \mathbb E_{u,z}|\psi_{i,u}(Y_i)-\psi_{0,u}(Y_i)|
     =\sum_I\Pr(Z\in I)\mathbb E_u|C_{i,I}-C_{0,I}|+o(1).
$$
Thus the loss from (12) is paid only once per coordinate. By telescoping (11), then (12), and applying (4) to the common $\psi_{0,u}$,
$$
 \mathbb E_u\left[p(u)^m-\mathbb E_z\prod_i
           f(\lfloor u+z+D_i\rfloor)\right]_+
 \le O_\tau(\delta)+m\Pr(Z\text{ outside bins})
           +O_{m,C}\!\left(\sqrt{\frac{\lambda-\tau}{1-\tau}}\right)+o(1).  \tag{13}
$$
Likewise (11) at shift zero and (10) give the two-sided estimate
$$
  \mathbb E_u|p(u)-\mathbb E_z f(\lfloor u+z\rfloor)|
       \le O_\tau(\delta)+\Pr(Z\text{ outside bins})+o(1).         \tag{14}
$$

## 4. Local averaging and sharpness

Replace $u$ in (13)–(14) by $M+w$, with $w$ independent uniform real on $[0,H]$. This changes the law by $O(H/X)$ in total variation, by counting the $H$ contributing integer anchors away from endpoints. At fixed $M,z$, averaging a bounded product at $M+w+z$ over $w$ differs from averaging at $M+w$ by at most $2L/H=o(1)$. The latter averages are exactly $A(M)$ and $B(M)$ for the respective tests. Jensen gives
$$
             (\mathbb E_w p(M+w))^m\le\mathbb E_w p(M+w)^m.
$$
Consequently (13)–(14) give
$$
        \limsup_{X\to\infty}\mathbb E_M(A(M)^m-B(M))_+
            \ll_{m,C}\sqrt{\frac{\lambda-\tau}{1-\tau}}
$$
after refining the bins and enlarging their range at fixed $\tau$. Let $\tau$ increase to $\lambda$ to prove (1), including $\lambda=d$.

For (2), average (1), discard the $O(H/X)$ boundary error and apply Local fractions (19a). For the reverse extremal bound, pick all $m$ shifts independently and uniformly in $[0,H)$. Their expected global product is exactly $\mathbb E_M A(M)^m$. Subtracting the minimum shift from them all costs $O(H/X)$ at the two endpoints. If desired we may condition on distinct shifts at cost $O_m(1/H)$. Thus (2) is attained asymptotically, and expanding the disagreement using the common mean $h+o(1)$ at both positions proves (3) with its asserted sharpness.

For $\log H=o(\log X)$ the corresponding statements hold with $P_{0,h}$ a single Bernoulli of mean $h$. This follows directly from the equal-slope pair estimate applied separately to each translation and averaged over the starts, and to the shifts defining $A(M)$. For powers larger than $d$ the first crossing argument used here no longer leaves the requisite fair suffix. The almost-every-difference comparison in [Local forms](CollatzLocalForms.md) has a different range.

## 5. A common low binary prefix

Here the permitted width can exceed $X^d$. Suppose all $D_i$ are divisible by $2^k$, where $k/x\to\gamma>0$. Assume
$$
         0<\gamma\le\lambda<1,\qquad
         \lambda'=\frac{\lambda-d\gamma}{1-d\gamma}\le d.
$$
Then (2) and (3) hold with $\lambda'$ on their right sides, still uniformly at the specified $X,H,k$. The restriction here is $\lambda\le d+d(1-d)\gamma$. The local result (1) also persists with its original local mean. For $\gamma<\lambda$ the bounds are again sharp among shifts in $[0,H)$ divisible by $2^k$. The lower agreement estimate uses the preceding proof, and sharpness uses [Prefix patterns](CollatzPrefixPatterns.md), PP, hence also its arithmetic inputs.

Choose
$$
         v=\lfloor dk-x^{3/4}\rfloor .
$$
Repeat the one-site comparison (11) through this depth. Its proof and (10) apply unchanged with $v/x\to d\gamma<d$, since their only margins are a positive linear supply of remaining bits and $v\asymp x$. Take fixed bins as in §3. For every $u,z$ the counts are identical at all sites through $T_*$ because $T_*<k$. At each fixed bin, $t_{l_I}<k$ eventually as well. Set
$$
        b_I=3^{l_I}2^{-t_{l_I}}\asymp 2^{-v},\qquad
        D'_{i,I}=b_I D_i\in\mathbb Z,\qquad
        H_I=\lfloor b_I H\rfloor .
$$
Use the common bin and (10) to replace the conditional products after (11) by
$$
       \sum_I p_I\prod_i f(\lfloor b_I u\rfloor+D'_{i,I}),
       \qquad p_I=\Pr(Z\in I)
$$
where the normal uses $\tau=d\gamma$. The mean absolute error is bounded by the right side of (11) times $m$, up to $o(1)$. Only finitely many bin tests occur. Similarly use the unshifted singleton test. On averaging over $u=M+w$ as in §4, the expression for $B(M)$ becomes, in the same sense,
$$
                   \sum_I p_I B_I(\lfloor b_I M\rfloor),
$$
where $B_I$ uses shifts $D'_{i,I}$ and width $H_I$. Indeed $b_I w$ is uniform on $[0,b_I H]$, so rounding loses only $O(1/H_I)$ at the endpoints. Use the corresponding expression with $A_I$ for $A(M)$.

For each bin $\lfloor b_I M\rfloor$ is within $o(1)$ in total variation of a uniform integer on $[\lfloor b_I X\rfloor,2\lfloor b_I X\rfloor)$ by $b_I\to0$ and $b_I X\to\infty$. The new logarithmic width ratio tends to $\lambda'$. Thus (1) at the reduced scale bounds $B_I$ below by $A_I^m$ in the one-sided mean sense. Jensen with weights $p_I$ (put zero on the omitted tails) and the usual bin limits prove (1) in the original variables. Instead taking expectations of $A_I^m$ gives $\mathbb E P_{\lambda',h}^m+o(1)$ by Local fractions, proving the asserted stronger global lower bound. This implies the stronger disagreement bound as before. The global estimates only require all pairwise differences divisible by $2^k$, by subtracting the first shift.

For sharpness take $\gamma<\lambda_0<\lambda$ and let $H_0$ be the largest multiple of $2^k$ at most $X^{\lambda_0}$. Choose the shifts independently and uniformly among multiples of $2^k$ in $[0,H_0)$. The expected global product is the $m$th moment of the moving progression mean
$$
                \frac{2^k}{H_0}\sum_{0\le j<H_0/2^k} f(M+2^k j).
$$
Partition the anchor octave into cells of length $H_0$ with arbitrary starting phase, discarding partial end cells. Within each cell replace $M$ in the progression mean by the cell's left endpoint plus an independent uniform integer in $[0,2^k)$. If the phase is chosen uniformly modulo $H_0$, this replacement changes the law of the start by $o(1)$ in total variation. Indeed replacing $M$ first by the cell's left endpoint amounts to subtracting an independent uniform integer in $[0,H_0)$ before the negligible endpoint exclusions, and the additional shift is $O(H_0)$. Now the progression mean is exactly the mean given the cell and a uniform residue. PP (2) at $b=1-\lambda_0$ applies uniformly over the phases, since it holds for every sequence of partitions and the end cells can be joined to adjacent ones at negligible cost. It gives limiting moment $\mathbb E P_{(\lambda_0-d\gamma)/(1-d\gamma),h}^m$. Let $\lambda_0$ increase to $\lambda$, using continuity by (19a) and the finite Brownian meeting laws. Subtracting the minimum shift and discarding coincidences is harmless as in §4. This proves sharpness.
