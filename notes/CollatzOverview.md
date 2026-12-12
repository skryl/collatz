# How the density controls the critical window law

Write $M_X(D)$ for the fraction of anchors $1\le n\le X$ whose window $[n,n+D)$ contains no start reaching 1. This uses ordinary positive integer trajectories with no deadline. The right end may exceed $X$. Define
$$
 x=\log_2 X,\qquad A_X=\frac{\log_2D}{\sqrt{x}},\qquad
 \alpha=\log_2 3,\qquad d=1-\alpha/2.
$$
The [natural density proof](CollatzNaturalDensity.md) in Lean gives one number $h\in(0,1]$, the proportion of starts eventually visiting 1 in the limit. Its value decides the conjecture. The paper arguments in the following chapters treat $h$ as a parameter. They show precisely how it affects a local search for a convergent start.

## 1. Three window sizes

For $0<h<1$, the limiting probability of a miss is
$$
 \lim M_X(D)=
 \begin{cases}
       1-h & A_X\to0,\\
       \Psi_h\big(A/(\kappa-\alpha)\big)& A_X\to A\in(0,\infty),\\
       0 & A_X\to\infty .
 \end{cases}                                                       \tag{1}
$$
If $h=1$ all positive starts reach 1, so every missed fraction is already zero. The middle line is the [critical sets theorem](CollatzCriticalSets.md). The first and third lines also follow by monotonicity from the middle line. They have separate proofs using [short mergers](CollatzNaturalDensity.md) and [long rotations](CollatzRotation.md).

Two inputs specify the function in the middle line.

* The inverse cost $\kappa$ is the limiting average number of shortcut steps needed per inverse odd step for an optimal path from a random ternary unit. Specifically, take $r$ successive moves $u\mapsto(2^e u-1)/3$, each of cost $e\ge1$, staying among units. Work modulo $3^{r+1}$, losing one digit per move. The minimum total cost divided by $r$ tends in probability to $\kappa$ for a uniform starting unit. The [inverse cost theorem](CollatzFullEntropy.md) identifies $\kappa=1.6417941207724803\ldots$ as the unique solution above one of $\kappa\log\kappa-(\kappa-1)\log(\kappa-1)=\log3$.
* To define $\Psi_h(B)$, start particles on an equally spaced grid in $[0,B]$ including the endpoints. Each moves as a Brownian motion with variance $1/(4d^3)$ per unit time. They move independently until they meet and then stay together. At time 1, independently mark each surviving particle with probability $h$. Take the probability that no particle is marked, in the limit as the mesh tends to zero. Equivalently, take the limit of $\mathbb E(1-h)^K$ where $K$ is the number of survivors.

The Brownian process describes a limit of deterministic integer counts when the anchor is sampled uniformly. In particular, the proof does not assign independent success probabilities to the starts in a window. Jensen's inequality and the survival probability of a pair give
$$
       (1-h)^{1+2d^{3/2}B/\sqrt\pi}\le\Psi_h(B)\le1-h .
$$
Thus a counterexample would leave a positive missed fraction at **every** fixed $A$. The [Lean reduction](CollatzFormalReduction.md) gives that implication separately, without any Brownian input.

For $D=\lfloor \exp(C\sqrt{\log X})\rfloor$ in natural logarithms the second line of (1) uses $A=C/\sqrt{\log 2}$. A formula for the missed fraction at an unspecified density is compatible with both $h=1$ and $h<1$.

## 2. How a binary prefix becomes a Brownian interval

The shortcut sends odd $n$ to $(3n+1)/2$ and halves even $n$. After $m$ steps with $q$ odd inputs the slope of the affine map for a fixed parity pattern is $3^q/2^m$. Expose the low $m=\lceil44\log D\rceil$ binary digits of the anchor. On each residue class the states in the block are of the form $3^{q_i}Z+b_i$, where $Z$ is the common unread suffix. Two steps are essential.

1. The [early range theorem](CollatzEarlyRange.md) finds the shape of the initial odd counts. After subtracting $(m-\log_2D)/2$ and dividing by $\log_2 D$, the set tends to the entire interval $[0,d/(\kappa-\alpha)]$ in Hausdorff distance in probability. The upper bound needs the [finite ternary transfer](CollatzSyracuseDigits.md). The reverse inclusion constructs an inverse word for every point of any fixed interior mesh. This also resolves the range hypothesis in the earlier [conditional merger law](CollatzCriticalLaw.md).
2. The [rotation profile](CollatzRotationProfile.md) finds the joint distribution of the success indicators on the suffix. It uses convergence of finite collections of centered counts to Brownian motions stopped together at meetings, then the long-rotation estimate to establish independent labels for distinct survivors. To pass from a fixed number of points to all points, the proof subtracts the chance that the two extremes remain distinct from the expected number of additional survivors in a short segment. The linear terms cancel. The error per segment is cubic in its length and hence summable over a refining partition.

The [conditional comparison](CollatzCriticalSets.md) applies even when the low digits determine which members of the window are tested. Translating the count set and dividing by $d\sqrt{x-m}$ now yields (1). The [exact values](../checks/results/carries.txt) give $1/(\kappa-\alpha)=17.5958383571\ldots$ and $d/(\kappa-\alpha)=3.6514663747\ldots$. The earlier [integer certificates](CollatzInverseWindow.md) use policies through depth 18. A [strict improvement theorem](CollatzStrictGain.md) shows why no fixed finite lookahead attains the optimal inverse frequency. The larger numerical bound there depends on an external depth-22 computation.

## 3. Why increasing the width does not settle the conjecture

Assume a counterexample exists, so $0<h<1$. Set $B=A/(\kappa-\alpha)$, $\lambda=2d^{3/2}/\sqrt{\pi}$. The [gap inequalities](CollatzNegativeGaps.md) give, for every fixed $B>0$,
$$
  (1-h)^{1+\lambda B}\le\Psi_h(B)\le(1-h)e^{-\lambda h B},
  \qquad
  (1-h)e^{-\rho_h B}\le\Psi_h(B)\le e^{-\rho_h B}.
$$
Here $\rho_h$ is the finite positive limiting exponential rate of the Brownian miss probability. The [simultaneous estimate](CollatzSupercritical.md) connects this rate to misses in the original integer problem. The [conditional variance estimate](CollatzAngularVariance.md) reached $A_X\le(\log x)^\zeta$ for $0<\zeta<1/14$. The [new estimate](CollatzReplicas.md) replaces that range by a fixed small multiple of $\log x$, using [sparse Fourier lists](CollatzSparseTail.md) to control [rotation averages](CollatzHighpass.md). For some $b_h>0$ one has
$$
  -\log M_X(D)\sim\frac{\rho_h}{\kappa-\alpha} A_X
       \quad\text{if } A_X\to\infty,\quad A_X\le b_h\log x .
$$
In particular, a proof of $-\log M_X(D)/A_X\to\infty$ along even one sequence with $A_X\to\infty$ and $A_X=o(\log x)$ would suffice for Collatz. This estimate remains open. At fixed $A$, translating a window by any $X^{o(1)}$ changes its miss indicator with probability tending to zero, even when the two windows are disjoint. Repeating a nearby search therefore gives little independent information.

At power widths $D=\lfloor X^\lambda\rfloor$ for fixed $0<\lambda<1$, the [local fractions proof](CollatzLocalFractions.md) gives the limiting variance of the fraction of successes within a window,
$$
                         h(1-h)\frac2\pi\arcsin\sqrt{1-\lambda}.
$$
This is positive under the same assumption even though the probability of no successes tends to zero. A [sibling calculation](CollatzSiblingLoss.md) gives another statistic proportional to $h(1-h)$ using the two starts $t,3t-1$. These formulas explain why estimating $h$ itself remains central. The [branch criterion](CollatzTerminalBranches.md) expresses it by disjoint sets of predecessors at specific odd targets.

## 4. Faster decay for polynomial widths

For $\lambda>0$ fixed the [outlier estimate](CollatzAngularOutliers.md) gives $M_X(\lfloor X^\lambda\rfloor)\ll_{\lambda,C}(\log X)^{-C}$ for **all** fixed $C>0$. Even $x^{-\exp(.154\sqrt{\log\log x})}$ works up to a constant by the [quantitative version](CollatzOutlierRate.md). The [sufficient rate](CollatzCoverageRate.md) is a power of $X$ along a subsequence at one sufficiently small fixed $\lambda$. All three statements are paper arguments.
