# First-visit phases and equal-time meetings

[Lean proof of phases](../formal/Collatz/PhaseCentral.lean) · [Uniform state estimates](../formal/Collatz/PhaseState.lean) · [Pair criterion](../formal/Collatz/PhaseAdjacent.lean) · [Statement audit](../formal/Audit.lean)

## 1. A pair test with no prescribed destination

Use the shortcut map $T$, including after a hit of 1. Independently sample $u,v$ uniformly from $1,\ldots,N$, allowing $u=v$. Put $x=1+\lfloor\log_2 N\rfloor$, $k=5x$. Count the pairs satisfying
$$
           T^k u = T^k v\qquad\text{or}\qquad T^k u=T^{k+1}v.      \tag{1}
$$
Call this integer $A(N)$. The first path has a fixed length. The second may take one extra step.

**Theorem.** Each statement below is equivalent to the ordinary Collatz conjecture.

* $A(N)/N^2\to1$.
* For every pair of natural numbers $a,K$ there is an $N\ge K$ with $aN^2<(a+1)A(N)$.
* The probability of ever meeting at equal times tends to $1/2$.
* For $s=\lfloor x/(1-\tfrac12\log_2 3)\rfloor$, the probability $\Pr(T^s u=T^s v)$ tends to $1/8$.

These are [finite integer](../formal/Collatz/PhaseAdjacent.lean), [eventual](../formal/Collatz/PhaseMeetings.lean) and [central](../formal/Collatz/PhaseCenter.lean) versions of the same obstruction. Even without specifying $k$, the possibility of getting arbitrarily close to $1/2$ from below in the equal-time comparison on arbitrarily large samples is [equivalent to Collatz](../formal/Collatz/PhaseCriterion.lean). None of these lower bounds is proved here.

### Exact limits

For a positive periodic state $y$ let $d_y$ be its least shortcut period and $h_y$ the natural density of starts ever reaching it. Define
$$
     p_y=h_y/d_y\quad\text{on cycles},\qquad
     p_y=0\quad\text{otherwise},\qquad
     H=\sum_y p_y,\qquad J=\sum_y p_y^2 .
$$
Write $h=h_1$ for the density of starts reaching 1. For each integer time $j$ use the [shortcut Gaussian](CollatzGaussianClocks.md)
$$
  d=1-\tfrac12\log_2 3,\quad \sigma=\frac{\log_2 3}{2d^{3/2}},\qquad
  G_N(j)=\Phi\left(\frac{j-x/d}{\sigma\sqrt x}\right),
$$
where $\Phi$ is the standard normal distribution function.

The following estimates hold **uniformly over all states and all times** as $N\to\infty$.
$$
 \begin{aligned}
   \Pr(T^j u=y)&=p_y G_N(j)+o(1),\\
   \Pr(T^j u=T^\ell v)&=J G_N(j)G_N(\ell)+o(1).
 \end{aligned}                                                     \tag{2}
$$
The [sum of the masses](../formal/Collatz/PhaseEscape.lean) $H$ equals the natural density of starts whose orbits are eventually periodic. Thus $1-H$ is the density of escape. Any orbit avoiding repetition must go to infinity because it meets every finite set only finitely often. The [bounds for the second moment](../formal/Collatz/PhaseCycles.lean) are
$$
                \frac{h^2}{2}\ \le J\le\
                        \frac{h^2}{2}+\frac{(1-h)^2}{3}.           \tag{3}
$$
Equality at the left is equivalent to absence of any other positive cycle. Together, $H=1$ and $J=h^2/2$ imply $h=1$.

## 2. Why the phases become uniform

For a positive target let $\tau$ be its first shortcut visit and $q$ the number of odd inputs before that visit. On the visiting set, of density $p$, the pair $(\tau\bmod a,q\bmod b)$ has limiting mass $p/(ab)$ at each pair of residues, for arbitrary fixed positive $a,b$. The analogous statement for ordinary visits concerns the numbers of even and odd departures. It works even if the shortcut map would skip the target. The [residue representatives](../formal/Collatz/PhaseVisits.lean) may depend on $N$.

Here are the main steps of the proof. Write $F_{ij}(n)$ for a phase indicator. Away from the target and finitely many exceptional inputs,
$$
            F_{i+1,j+(n\bmod 2)}(n)=F_{ij}(Tn).
$$
For a periodic family of labels the number of exceptions may be bounded independently of the label. If a deadline is present, add an argument recording the elapsed cost. The relation then shifts that argument by the cost of the step.

* A balanced merger identifies both clocks at the common endpoint. In a fixed number of steps, the chance of encountering one of a bounded number of exceptional states tends to zero, uniformly in their locations. Each state has at most two immediate shortcut preimages. The [row comparison](../formal/Collatz/PhaseRow.lean) uses the balanced merger theorem to replace a row in a fixed arithmetic progression by a full interval.
* Let $M_{ij}(N)$ be the mean over $0\le n<N$. Applying this comparison to $2n$, $2n+1$ and $3n+2$ gives
$$
 \begin{aligned}
 M_{i+1,j}(2N)&=M_{ij}(N)+o(1),\\
 M_{ij}(3N)&=M_{i,j+1}(N)+o(1).
 \end{aligned}
$$
Periodic repetition gives asymptotic invariance under scaling by $2^a$ and $3^b$. The [grid argument](../formal/Collatz/PhaseGrid.lean) uses the irrational ratio of their logarithms and the cost of changing a sample endpoint to compare any two means with endpoints in a common octave.
* Comparing $N,2N,3N$ now shows that both unit phase shifts have negligible effect. [Summing over the phases](../formal/Collatz/PhaseBalance.lean) gives the claimed factor. In the absence of a deadline this works also for [moving targets](../formal/Collatz/PhaseMoving.lean), with the current empirical visiting fraction in place of a limiting density. Only the number of exceptional states matters. For ordinary visits one must also allow the odd input whose next ordinary step reaches the target.
* A prescribed first-visit time is contained in one residue modulo every fixed positive integer. First take the limit in $N$, then increase this modulus. Thus the probability of any prescribed time is $o(1)$, even for a moving target. A fixed-width band around any time is negligible as well. This controls the cost of a bounded deadline shift, allowing the same argument [with a deadline](../formal/Collatz/PhaseGated.lean) for a fixed target.

## 3. Both clocks on the same start

Let $C$ be the ordinary map. Take a fixed positive target $z\not\equiv4\bmod6$. This condition prevents a shortcut from skipping the target. Its ordinary visit time is $\tau+q$ on the common visiting set. Changing residues from $(\tau,q)$ to $(\tau,\tau+q)$ preserves the uniform distribution. For unequal moduli one may first use a common multiple and sum the required entries.

If the fractions hitting the target by a shortcut deadline and an ordinary deadline tend to $a$ and $b$, the fraction meeting both deadlines and any specified clock residues modulo $r,s$ tends to
$$
                        \frac{\min(a,b)}{rs}.                       \tag{4}
$$
This [joint theorem](../formal/Collatz/PhaseCentral.lean) also gives the occupation of two specified cycle states at the two deadlines when $z$ is periodic, with $r,s$ the two periods. Each event differs from the corresponding first-visit condition by at most the probability of an arrival in the next lap.

The minimum comes from the order of the clocks. On the simple path before a first visit, the [reciprocal sum](../formal/Collatz/PhaseOrder.lean) is at most 152. In each octave pack states with enough steps remaining to have distinct binary images, then bound the other reciprocals geometrically in the remaining time. The affine product gives
$$
             3^q n\le 2^\tau z\le 3^q n e^{152}.
$$
On $N/D\le n\le N$ the ordinary clock therefore equals $(1+1/\log_2 3)\tau$ plus a common offset and an error bounded in terms of $D$. Opposite order can occur only within a fixed band. The mass of such a band vanishes by §2. The [intersection argument](../formal/Collatz/PhaseMin.lean) applies even inside a prescribed set of residues. Discard at most $1/D$ of the sample and then send $D\to\infty$.

At the two Gaussian centers for target 1, each of the six possible pairs from $(1,2)$ and $(1,4,2)$ has limiting probability $h/12$. Far enough past both transitions the limit becomes $h/6$. In particular at any shortcut deadline with $(j-x/d)/\sqrt x\to+\infty$, the limiting probability of reaching 1 eventually **and** having an odd endpoint at that deadline is [exactly $h/2$](../formal/Collatz/PhaseParity.lean). The ordinary counterpart is $h/3$.

## 4. One moving endpoint and the total mass

At a transient state any visit is a first visit, so §2 makes the probability of observing it at a specified time negligible. For targets $y_N\to\infty$ that happen to be periodic, choose a finite list of states visited at some time by all but an arbitrarily small fraction of the starts. This follows from [tightness of trajectory minima](../formal/Collatz/BiasTargets.lean). A single forward path contains only finitely many periodic states. Any orbit meeting a listed state and a cycle has to enter that same cycle. This controls [large periodic targets](../formal/Collatz/PhasePeriodic.lean) for either map. Thus [no sequence of individual states going to infinity](../formal/Collatz/PhaseDiffuse.lean) can carry positive limiting mass at any chosen observation times. The same holds uniformly beyond a sufficiently large fixed threshold by [choosing witnesses](../formal/Collatz/PhaseTight.lean).

For fixed periodic $y$ the probability at a time in the transition is $p_y$ times its Gaussian factor, by §2. To prove the first estimate of (2), even for deadlines with no normalized limit, follow the moving phase $T^{j+i}y$ at time $j$. Once there is agreement it persists. For each sample size and each chosen $i$ the fraction of agreements is nondecreasing in $j$. Its upper limit as $j$ increases is attained at some finite time because the sample is finite. One may increase this time to at least $5x$ and use the late phase law. This gives an upper bound tending to $p_y$ even if $i$ varies with $N$.

The [uniform approximation lemma](../formal/Collatz/ClockUniform.lean) applies to a nondecreasing statistic converging at fixed normalized times to a continuous increasing profile. Cover the range of the profile by finitely many small intervals. Choose two fixed times bracketing each interval, using zero and the empirical upper bound at the extremes. Monotonicity sandwiches all intermediate deadlines between their two values. Here one chooses $i$ to undo the rotation at the requested deadline. Combining finitely many fixed states and the tail estimate proves [uniformity in both variables](../formal/Collatz/PhaseState.lean).

The identity for $H$ needs a separate argument. Eventual periodicity and eventual visits to cycles meeting $[1,B]$ are invariant properties. At each fixed start their indicators agree for all sufficiently large $B$. The [uniform convergence of means](CollatzNaturalDensity.md) gives convergence of the densities as $B\to\infty$. A given finite collection of cycles contributes its basin density to $H$ by summing the phases. Hence $1-H$ is exactly the escape density. A single escaping start would have a whole positive-density component of escaping starts by the [component law](../formal/Collatz/BranchComponents.lean). Thus $H=1$ is equivalent to the absence of escape.

If $G_N(j)\to G$ in the transition or in the late regime, the fraction of endpoints above a moving threshold tending to infinity is at most $1-GH+o(1)$. It tends to $1-GH$ along [some sufficiently slowly growing threshold](../formal/Collatz/PhaseDiagonal.lean). Pointwise estimates alone would not justify passing to a sum over all states.

## 5. From individual states to pairs

Let $P_j(y)=\Pr(T^j u=y)$. Independence makes the left side of the second estimate in (2) equal to $\sum_y P_j(y)P_\ell(y)$. If the first estimate has uniform error at most $\delta$, replacing the second factor costs at most $\delta\sum_y P_j(y)=\delta$. Replacing the first then costs at most $\delta G_N(\ell)\sum_y p_y\le\delta$. This gives the [two-time formula](../formal/Collatz/PhaseCross.lean), even with escape.

The cycle of 1 contributes $h^2/2$ to $J$. Every other positive cycle has at least three states. Every one of its states has mass at most $(1-h)/3$, and their combined mass over all other cycles is at most $1-h$. This proves (3). Each existing cycle has positive basin density. The upper bound in (3) is strictly below $1/2$ whenever $0\le h<1$. Consequently $J=1/2$ is equivalent to $h=1$, which by [positive density of failures](CollatzFormalReduction.md) is equivalent to Collatz.

The probability of a meeting at any common time through $m$ equals the probability of agreement at time $m$. On each finite sample pick a common time by which every pair that ever agrees has agreed, and increase it to at least $5x$. Formula (2) gives a limiting fraction $J$, the same as at $5x$. At the center $G_N(s)\to1/2$, so the fraction is $J/4+o(1)$. In particular, conditional on ever meeting, the first equal-time meeting has limiting distribution function $\Phi(t)^2$ on the scale $(m-x/d)/(\sigma\sqrt{x})$. Here $J>0$ since $h>0$.

The alternatives in (1) are disjoint because $T$ has no positive fixed point. Their probabilities both tend to $J$. Thus $A(N)/N^2\to2J$, proving both versions of the integer test. Equivalently the deficit $1-2J$ is bounded below by $(1-h)(1+5h)/3$ and above by $1-h^2$.

## 6. Finite checks

The [checker](../checks/verify_phases.py) computes both first-visit clocks by descent, propagates the integer histogram of shortcut endpoints independently, verifies monotonicity of the equal-time counts and compares the dot products with direct ordered pairs on small samples. The [output](../checks/results/phases.txt) uses $s,t$ for the shortcut and ordinary centers and $k=5x$. The six entries $f_{ij}$ count starts meeting both deadlines in the indicated phases of the two cycles.

| $N$ | Agree at $s$ | Pass (1) | Ever agree |
| ---: | ---: | ---: | ---: |
| 2,047 | 0.213793 | 0.441125 | 0.500063 |
| 65,535 | 0.196510 | 0.427645 | 0.500023 |
| 1,048,575 | 0.194078 | 0.437574 | 0.500003 |

These are rounded proportions from exact counts. At the largest sample the deadline $5x$ is only four steps past the integer center. The limiting theorem provides no small finite error estimate there.
