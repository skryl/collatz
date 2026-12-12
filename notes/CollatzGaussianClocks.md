# Gaussian first visits and the odd-budget gap test in Lean

[Three clocks](../formal/Collatz/ClockApplication.lean) · [Coverage](../formal/Collatz/ClockDeadline.lean) · [Gaps](../formal/Collatz/ClockGaps.lean) · [Audit](../formal/Audit.lean)

## 1. What is proved

Take a positive start uniformly through $X$. Write $x=1+\lfloor\log_2X\rfloor$, $\alpha=\log_2 3$, $d=1-\alpha/2$ and $h$ for the natural density of starts reaching 1. Let $\tau$ be the first visit to 1, including time zero. Later visits are ignored. Use any of three units for $\tau$.

| Unit | Center per bit $c$ | Variance per bit $\sigma^2$ |
| --- | --- | --- |
| Ordinary steps | $3/(2d)=7.2282625\ldots$ | $(1+\alpha)^2/(4d^3)$ |
| Shortcut steps | $1/d=4.8188416\ldots$ | $\alpha^2/(4d^3)$ |
| Odd inputs before arrival | $1/(2d)=2.4094208\ldots$ | $1/(4d^3)$ |

**Theorem.** For integer deadlines $k(X)$ with $(k(X)-cx)/\sqrt x\to t$,
$$
 \Pr\{\tau\le k(X)\}\longrightarrow h\,\Phi(t/\sigma),
$$
where $\Phi$ is the standard normal distribution function. This includes limits $t=\pm\infty$ with values $h$ and $0$ respectively. Starts with no visit contribute zero to the event.

There is a version for every fixed positive target. Use the visiting density for the chosen map. A shortcut can skip an intermediate ordinary visit to a target congruent to 4 modulo 6. The third clock counts odd inputs before a **shortcut** visit. The [first-visit identities](../formal/Collatz/ClockVisits.lean) handle this distinction.

The laws have precedents. See Leen's [Gaussian law for total stopping times](https://doi.org/10.5281/zenodo.23046896), [joint laws and local synchronization](https://doi.org/10.5281/zenodo.23268759) and the [paper argument and references](CollatzDensityClocks.md). The Lean proof here uses integer ranks, a recurrence for trigonometric averages and the pinned Mathlib. It uses no external Collatz limit law as an axiom. The [density implication](CollatzFormalReduction.md) is used to conclude $h>0$ and $h=1$ if and only if Collatz holds.

## 2. The coverage consequences

The [finite test](CollatzFiniteCoverage.md) works with $k=\lfloor7.23x\rfloor$ ordinary steps, as well as $8x$. Indeed $3^{200}<2^{317}$ puts all three center coefficients strictly below $7.23,4.82,2.41$ respectively. The proportion of late eventual visits tends to zero above the transition. This argument does not provide the power bound for uniform descent to a variable threshold that the longer deadline gives.

The following is the [original gap question](../plans/001-full-collatz-conjecture.md) with the exact budget proposed there. Set
$$
 X=2^L,\quad D=2^{\lfloor\sqrt L\rfloor},\qquad
 b=3L\quad\text{or}\quad b=\lfloor2.41(L+1)\rfloor.
$$

List in increasing order all positive integers through $X+D-1$ that reach 1 with at most $b$ odd inputs. Adjoin 0 and $X+D$ and write $g_i$ for successive differences. For either choice of $b$,
$$
 \boxed{\quad \text{Collatz}\quad\Longleftrightarrow\quad
 \liminf_{L\to\infty} 2^{-L}\sum_i(g_i-D)_+=0 . \quad}
$$
The liminf can also be replaced by a limit. The sum counts missed windows exactly. If Collatz holds, the odd clock law gives a hit at almost every anchor itself. Conversely, every missed window with unlimited time at the larger width $\lfloor e^{\sqrt{\log X}}\rfloor$ contributes a miss here. The [critical reduction](CollatzFormalReduction.md) applies along an arbitrary unbounded subsequence. This proves the converse to the earlier sufficient gap condition for these budgets.

At $L=18$ the [integer checks](../checks/results/clocks.txt) give 395 missed windows for $b=54$ and 2,264 for $b=45$. A miss only means the finite budget did not suffice. The required estimate on the sum at unbounded $L$ is open.

## 3. Joint transfer

Let $P$ be a set of positive integers with density $h$. Assume $P(n)\iff P(Tn)$ above $2^R$, where $T$ is the shortcut. For $n\in P$ above this threshold let a real clock $s$ satisfy
$$
 s(n)=s(Tn)+a+b(n\bmod 2).
$$
The eventual visiting sets and the three clocks meet these conditions. Put
$$
 c=(a+b/2)/d,\qquad \gamma=b+c\alpha,\qquad v=\gamma^2/(8d).
$$
The limit has variance coefficient $2v$. The [characteristic function proof](../formal/Collatz/ClockLimit.lean) allows arbitrary real $a,b$, including $\gamma=0$. The [distribution theorem](../formal/Collatz/ClockLaw.lean) assumes $\gamma\ne0$.

For real $u,\theta$ use the bounded test
$$
 F(z,n)=\mathbf1_P(n)(1+\cos(z+u s(n)))/2 .
$$
Write $\langle f\rangle_N=N^{-1}\sum_{0\le n<N} f(n)$. We need $\langle F(\theta-ucx,\cdot)\rangle_X$ at $|u|\sqrt x\le B$ for fixed $B$.

Choose $k,t$ with $V+t+2k+1\le x$ and $V\ge R$. Let $M=\lfloor X/2^{k+t}\rfloor$. For $w$ uniform in $[0,2^k)$ let $g$ be its number of odd inputs in $k$ steps, $Y=3^g 2^t M$ and $y$ the bit length of $Y$. The [one-step proof](../formal/Collatz/ClockStep.lean) gives
$$
 \left|\langle F(z,\cdot)\rangle_X
 -\mathbb E_w\langle F(z+u(ak+bg),\cdot)\rangle_Y\right|
 \le 3\cdot 2^{-k} + \sum_{j<k}D_t(j).
$$
Here $D_t(j)$ is the [digit discrepancy](CollatzUniformPassage.md). In the comparison of a progression and an interval after $t$ extra steps we retain the odd count in those steps. Each binary row has a fixed count, so its endpoint test can be indexed by the count at no extra cost. See [joint transfer](../formal/Collatz/ClockTransfer.lean).

Truncating the sample to $2^{k+t}M$, shifting by $k+t$ steps on that interval and shifting back by $t$ on the smaller intervals each cost at most $2^{-k}$. For the shifts one discards the initial segment that could meet the threshold before the shift ends. Thus the extra comparison steps make no net contribution to the clock.

## 4. Why the variance has this form

Compare the mean at rank $x$ with
$$
 H(x,\theta)=h(1+\cos\theta\,e^{-vu^2x})/2 .
$$
After centering at the next rank, the phase is $\theta'=\theta+u(ak+bg-c(x-y))$. The [rank comparison](../formal/Collatz/ClockRanks.lean) gives $|y-(x-k+\alpha g)|\le2$ on **all** words. Hence
$$
 |\theta'-\theta-u\gamma(g-k/2)|\le2|uc|,
 \qquad |y-(x-dk)|\le2+\alpha|g-k/2|.
$$
The term $c\alpha$ in $\gamma$ accounts for the fluctuation of the remaining rank.

Cosine and $s\mapsto e^{-s}$ on $s\ge0$ have Lipschitz constant one. The [fair count calculation](../formal/Collatz/ClockCos.lean) gives $\mathbb E|g-k/2|\le\sqrt k/2$ and
$$
 \left|\mathbb E\cos(\theta+u\gamma(g-k/2))-
       \cos\theta\,e^{-(u\gamma)^2k/8}\right|\le k(u\gamma)^4/64.
$$
Using $vd=\gamma^2/8$ to combine exponentials gives the [model estimate](../formal/Collatz/ClockModel.lean)
$$
       |\mathbb E H(y,\theta')-H(x,\theta)|\le C_B/\sqrt x .
$$
Here the constant may also depend on $a,b$. The estimate is uniform in phase.

## 5. Summing the errors

For $x>2V$ take $k=\lfloor x/(4(100^{20}+2))\rfloor$ and $t=100^{20}k$. Take $V$ sufficiently large so that $k\ge128$ and the [power estimate](../formal/Collatz/PassagePower.lean) applies. The probability of $5g>3k$ is at most $0.99^k$. Outside that event $V\le y\le x-\lfloor k/32\rfloor+1\le(1-\delta)x$ for a fixed $\delta>0$. The preceding errors and this exceptional probability together are at most $C'/\sqrt x$. Choose $J$ so that
$$
 C'/\sqrt x\le J/\sqrt y-J/\sqrt x
$$
on all retained words. This is the [schedule](../formal/Collatz/ClockSchedule.lean) and [square-root bound](../formal/Collatz/ClockBudget.lean).

At $V\le x\le2V$ first choose $V$ large to make the error in the density small. Then choose $|u|$ sufficiently small. Only finitely many values of $s$ occur, so the [base error](../formal/Collatz/ClockBase.lean) is at most $\varepsilon$ uniformly in $\theta$. The [comparison](../formal/Collatz/ClockComparison.lean) and [induction](../formal/Collatz/ClockIteration.lean) give error at most $\varepsilon+J/\sqrt V-J/\sqrt x$ at all higher ranks. In the next sample $|u|\sqrt y\le B$, which lets us use the same bound.

Now put $u=w/\sqrt x$ with $w$ fixed. Let $V$ be arbitrarily large before sending $X$ to infinity. Removing the constant term using the density gives
$$
 \left\langle \mathbf1_P(n)\cos\left(\theta+
           w(s(n)-cx)/\sqrt x\right)\right\rangle_X
 \longrightarrow h\cos\theta\,e^{-vw^2}.
$$
For a fixed cutoff give each unsuccessful input an artificial value strictly above it. This produces probability measures even when $h=0$. The limit is a mixture of the Gaussian of variance $2v$ and the same artificial point. [Lévy convergence and continuity at the cutoff](../formal/Collatz/ClockDistribution.lean) give the claimed limit. Translating the variable by a vanishing amount handles moving cutoffs. The [endpoint correction](../formal/Collatz/ClockScale.lean) costs at most $1/X$.

## Verification

The [audit](../formal/Audit.lean) restates the ordinary theorem with the map, coefficients and counting range expanded, checks the two budget criteria and audits the imported proofs. The [progression checks](../checks/results/digits.txt) cover 1,606 joint histograms. The [clock checker](../checks/verify_clocks.py) compares ordinary steps with shortcut and odd counts through 262,159 positive starts. These finite checks are independent of the proof of convergence.
