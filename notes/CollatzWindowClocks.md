# Sharp deadlines across Collatz windows

[Lean statements](../formal/Collatz/ClockCoverage.lean) · [Critical lower bound](../formal/Collatz/ClockBound.lean) · [Checks](../checks/results/clock_windows.txt)

## 1. How much time is necessary?

Choose an anchor uniformly from $1,\ldots,X$. Count a miss if **none** of $n,\ldots,n+D-1$ visits 1 by a common deadline $k$. The block may pass $X$. Call this fraction $M_X^{[k]}(D)$. Use any one of the [three clocks](CollatzGaussianClocks.md), including time zero. Put
$$
 x=1+\lfloor\log_2 X\rfloor,\qquad \alpha=\log_2 3,\qquad
 t_X=(k(X)-cx)/\sqrt x.
$$
The center per bit $c$ equals $3/(2-\alpha)$ for ordinary time, $2/(2-\alpha)$ for shortcut time and $1/(2-\alpha)$ for the count of odd inputs before arrival.

**Theorem 1.** Suppose eventually $1\le D(X)\le \lfloor e^{A\sqrt{\log X}}\rfloor$ with a fixed $A>0$. Then
$$
 M_X^{[k(X)]}(D(X))\to0
 \quad\Longleftrightarrow\quad
 \text{Collatz holds and } t_X\to+\infty.
$$
The equivalence holds along every prescribed sequence $X\to\infty$, using that same sequence on both sides. With a liminf of zero on the left the time condition is $\limsup t_X=+\infty$. No monotonicity is needed for the deadline or the width.

For the [dyadic gap test](../formal/Collatz/ClockGaps.lean) take $X=2^L$, $D=2^{\lfloor\sqrt L\rfloor}$ and any integer odd-input budget $j(L)$. Sum $(g-D)_+$ over gaps $g$ between consecutive certified hits with sentinels 0 and $X+D$. The [gap transition](../formal/Collatz/ClockCoverage.lean) gives
$$
  \sum_g(g-D)_+=o(2^L)
  \quad\Longleftrightarrow\quad
  \text{Collatz holds and }
  \frac{j(L)-(L+1)/(2-\alpha)}{\sqrt{L+1}}\to+\infty .
$$
This identifies the exact time restriction. Establishing the estimate for any adequate budget remains open.

**Theorem 2.** If $\log D=o(\sqrt x)$ and $t_X\to t$ in the extended real line, then
$$
 M_X^{[k(X)]}(D(X))\longrightarrow 1-h\,\Phi(t/\sigma),
$$
with $h$ the density of starts reaching 1, $\Phi$ the standard normal distribution function and $\sigma^2$ the [variance per bit](CollatzGaussianClocks.md). At the rounded center the limit is $1-h/2$. Under universal convergence this would still leave half of the short windows empty by that time.

The [critical profile for unlimited time](CollatzOverview.md) is a separate paper result. Neither of these Lean theorems uses that profile.

## 2. Agreement after a merger

Let $T$ be the shortcut map. The pair $(a,b)$ defines a cost $a+b(n\bmod2)$ for a step at $n$. Use $(1,1),(1,0),(0,1)$ for the three clocks. On the set $P$ of successful starts let $s(n)$ be the first visit cost. For arbitrary real $z$ write
$$
 F(z,n)=1-\mathbf1_{\{n\in P,\ s(n)\le-z\}}.
$$
Off $P$ the clock can be set to zero. Above a fixed threshold $2^R$ we have
$$
 F(z,n)=F(z+a+b(n\bmod 2),Tn).
$$
For a block of width $D$ let $Q(n)$ denote a balanced merger at step $r$. All paths then have equal odd counts and equal endpoints. For $n\ge2^{R+r}$ the first $r$ steps all start above threshold since $Tm\ge m/2$. Thus on $Q(n)$ every member has the same value of $F$ at every $z$. The size condition matters. For instance, 4 and 5 end at 2 after three shortcut steps, with one odd input each. Their ordinary first visits take two and five steps.

For Theorem 2 take $r=\lfloor(\log_2 X)/2\rfloor$. The event $Q$ has period $2^r$. Cover $1,\ldots,X$ by the next power of two, which consists of complete periods. The [merger tail](../formal/Collatz/BlockTail.lean) then bounds the probability of a nonmerger. Including the initial strip gives
$$
 \big|M_X^{[k]}(D)-M_X^{[k]}(1)\big|\ll_R
             (1+\log D)/\sqrt{\log X}
$$
uniformly in $k$. The [agreement bound](../formal/Collatz/ClockDiscord.lean) and the [one-start law](CollatzGaussianClocks.md) prove Theorem 2.

## 3. A positive fraction must arrive late

Fix $A$ and an upper bound $B$ for $t_X$. We show that **even with $h=1$** there is $\eta>0$ such that
$$
                  M_X^{[k]}(D)\ge\eta
$$
for all sufficiently large $X$ and every allowable width and deadline with $t_X\le B$. It suffices to prove this at the largest width.

Choose $q=4(100^{20}+2)$ and $r=\lfloor(\log_2 X)/q\rfloor$. Use $Q$ as in §2 at this $r$. By [critical merger abundance](../formal/Collatz/CriticalMerger.lean) there is an integer $p\ge1$ such that $Q$ holds on at least $1/p$ of the residues $w\bmod2^r$ for all large $X$. With $g(w)$ the odd count through $r$ steps, $\mathbb E|g-r/2|\le\sqrt r/2$. Consequently at least $1/(2p)$ of all residues are [selected](../formal/Collatz/ClockSelected.lean), meaning that
$$
                  Q(w),\qquad |g(w)-r/2|\le p\sqrt r .
$$
We have used no independence assumption about these two conditions.

Put $t=100^{20}r$, $M=\lfloor X/2^{r+t}\rfloor$, $Y_w=3^{g(w)}2^t M$ and $y_w=1+\lfloor\log_2 Y_w\rfloor$. Let $\langle\cdot\rangle_Y$ denote the average over $0,\ldots,Y-1$. The [restricted comparison](../formal/Collatz/ClockRestricted.lean) gives
$$
 M_X^{[k]}(D)
 \ge\mathbb E_w\Big[\mathbf1_{Q(w)}
       \big\langle F(-k+ar+bg(w),\cdot)\big\rangle_{Y_w}\Big]
          -3\cdot2^{-r}-\sum_{j<r}D_t(j),
$$

where $D_t(j)$ is the digit discrepancy. This is the [clock transfer](CollatzGaussianClocks.md) with a periodic indicator selecting whole rows. When shifting by $r+t$ steps discard $n<2^{R+r+t}$ once, which also handles §2. The retained anchors lie in $1,\ldots,X-1$ and agreement ensures a genuine window miss when $F=1$. The [schedule](../formal/Collatz/ClockPrefix.lean) gives $o(1)$ error and $x\le4y_w$ uniformly.

Write $g=g(w)$ and $y=y_w$. The rank discrepancy is $|y-(x-r+\alpha g)|\le2$. Since $c=(a+b/2)/(1-\alpha/2)$, on the selected rows
$$
 k-ar-bg\le cy+U\sqrt y,\qquad
 U=2\big(|B|+p|b+c\alpha|+2|c|\big).
$$
This [shift estimate](../formal/Collatz/ClockCenter.lean) keeps the dependence of the clock on the new rank. The single-start [Gaussian upper tail](../formal/Collatz/ClockTail.lean) gives a common positive lower bound $\delta$ for every selected row average. Indeed $1-h\Phi(U/\sigma)>0$ for finite $U$ and every $Y_w$ tends to infinity uniformly. Thus the missed fraction is at least $\delta/(2p)-o(1)$. The proof works with $\eta=\delta/(4p)$. It gives no practical numerical value for this constant.

## 4. The equivalences

If there is a counterexample, the [unlimited reduction](CollatzFormalReduction.md) gives a positive lower bound valid at every deadline. When the missed fraction tends to zero, §3 further forces the normalized deadline to tend to infinity. Conversely, if Collatz holds, $h=1$ and the single-start law gives arbitrarily small missed fractions at the anchor for sufficiently large normalized deadlines. Every nonempty window includes that anchor. The [uniform bounds](../formal/Collatz/ClockCritical.lean) also give the two assertions about subsequences and liminf in Theorem 1.

The [finite checker](../checks/verify_clock_windows.py) independently verifies the selection inequality and lifts balanced mergers to 73,818 blocks. It also finds examples with unequal first visits below the size cutoff. The [audit](../formal/Audit.lean) checks the ordinary statement with the map, width, centering and quantifiers expanded.

## 5. Uniformity over every width and deadline

For a fixed clock and target, let $h$ now denote the corresponding visiting density. There is $K>0$ such that for every $\varepsilon>0$, all sufficiently large $X$, every integer $k\ge0$ and every integer $D\ge1$,
$$
 \left|M_X^{[k]}(D)-\left(1-h\Phi\left(\frac{k-cx}{\sigma\sqrt x}\right)\right)\right|
 < \varepsilon + K\frac{1+\lfloor\log_2 D\rfloor}{\sqrt{\lfloor\log_2 X\rfloor}} .
$$
Here $\sigma^2$ is the variance per bit of the chosen clock. The [Lean theorem](../formal/Collatz/ClockAllWidths.lean) applies to any of the tracked deadline events of positive rate and nonzero amplitude. As before the width error need not be small at critical widths.

To prove the estimate, first use the one-start Gaussian limit at each fixed normalized time. The finite arrival fraction is nondecreasing as the deadline increases. Its upper bound is the fraction ever visiting the target, which tends to $h$. The [uniform approximation lemma](../formal/Collatz/ClockUniform.lean) takes a finite cover of the range $[0,h]$ of limiting probabilities, using fixed normalized deadlines to bracket each interior part of the cover. This gives error less than $\varepsilon$ for **all** integer deadlines after a common sample cutoff. Apply the disagreement bound of §2 to pass from the anchor to any window. No convergence assumption on the normalized deadline is needed.
