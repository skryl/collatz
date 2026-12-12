# Conditional critical windows and subsets of early Collatz counts

Use the shortcut map $T(n)=n/2$ on even inputs and $T(n)=(3n+1)/2$ on odd inputs. Let $f$ be a binary label with $f(Tn)=f(n)$ and natural mean $0<h<1$. Define
$$
 M_X(D)=\frac1{\lfloor X\rfloor}
    \#\{1\le n\le X:f(n)=\cdots=f(n+D-1)=0\}.
$$
Put $\alpha=\log_2 3$, $d=1-\alpha/2$. All other logarithms are natural. We use the [critical rotation profile](CollatzRotationProfile.md) including its fair pair and bounded density estimates, and the [early count range theorem](CollatzEarlyRange.md). The result here gives a conditional probability for a block or any subcollection selected using its first $O(\sqrt{\log X})$ binary digits.

## 1. Main results

For a nonempty compact subset $K$ of the real line let $Q_h(K)$ be the infimum, over its finite nonempty subsets, of the probability that all points receive label zero under the Brownian rule of the critical rotation profile. The paths have variance rate $1/(4d^3)$ and coalesce on meeting. Each distinct survivor at time one independently receives a Bernoulli label of mean $h$. Set $Q_h(\varnothing)=1$. For an interval of length $B$ this probability is $\Psi_h(B)$ of that note.

Write $a=\log_2D$, $m=\lceil44\log D\rceil$. For each of $0\le i<D$ let $q_i$ be the number of odd inputs in the first $m$ shortcut steps from $n+i$. Given the anchor residue modulo $2^m$, choose any set of indices $\mathcal I\subseteq\{0,\ldots,D-1\}$ using that residue alone. Write
$$
        K(\mathcal I)=
         \left\{\frac{q_i-(m-a)/2}{a}:i\in\mathcal I\right\}.
$$
Take $n$ uniform through $X$ and suppose $a/\sqrt{\log_2 X}\to A\in(0,\infty)$. Then, uniformly over these choices,
$$
 \Pr\{f(n+i)=0\text{ for all }i\in\mathcal I\mid n\bmod2^m\}
         =Q_h\big((A/d)K(\mathcal I)\big)+o_{L^1}(1).                \tag{1}
$$
The $L^1$ error is over the anchor residue.

Let $\kappa$ be the limiting optimal inverse cost per odd step of the early count range theorem and put $\Gamma_0=d/(\kappa-\alpha)$. The full set $K(\{0,\ldots,D-1\})$ converges in Hausdorff probability to the entire interval $[0,\Gamma_0]$. Consequently
$$
             M_X(D)\longrightarrow \Psi_h(A/(\kappa-\alpha)).          \tag{2}
$$
This gives a second proof of the profile consequence of that theorem. Moreover, for a nonempty finite union $E\subseteq[0,\Gamma_0]$ of closed intervals of positive length, restrict the block to indices whose normalized counts lie in $E$. The limiting missed probability, even conditionally as in (1), is $Q_h((A/d)E)$. As $A\to\infty$ this has logarithmic rate
$$
             \lim_{A\to\infty}\frac{-\log Q_h((A/d)E)}{A}
                   =\frac{\rho_h |E|}{d},                            \tag{3}
$$
where $|E|$ is Lebesgue measure and $\rho_h$ is the positive finite interval rate from Section 7.1 of the critical rotation profile. We prove (3) for arbitrary fixed compact sets as well. For the full interval the rate is $\rho_h/(\kappa-\alpha)$. These statements take $X\to\infty$ at fixed $A$ first.

## 2. Brownian probabilities on compact sets

The function $Q_h$ is continuous on the compact subsets of a fixed bounded interval. To see this, divide the interval into closed cells of length at most $\xi$, with $O(1/\xi)$ cells. In each occupied cell retain the first and last point of the set there. The expected number of additional survivors upon inserting any further finite selection in one cell is $O(\xi^3)$. Indeed if the endpoint spacing is $u\le\xi$, its increase is at most
$$
       2d^{3/2}u/\sqrt\pi - \operatorname{erf}(d^{3/2}u)=O(u^3)
$$
by order, pairwise consistency and reflection. This count bounds the change of the zero-label probability under a common coupling. Thus the finite selection has zero-label probability within $O(\xi^2)$ of $Q_h$. If a second set is within Hausdorff distance $b$, choose nearby points of the second set for that selection. The change of its probability is $O(b/\xi)$ by the pair nonmeeting formula. Interchanging the two sets and then taking $b\downarrow0$ and $\xi\downarrow0$ proves continuity.

For every nonempty compact set $K$ and $r>0$,
$$
         Q_h(rK)\le \Psi_h(r|K|),\qquad
         \lim_{r\to\infty}\frac{-\log Q_h(rK)}r=\rho_h|K|.            \tag{4}
$$
We first prove that contracting any of the initial gaps in an ordered finite system cannot decrease its zero-label probability. Compare the original and contracted systems at any common horizon by induction on the particle count. Use independent Brownian drivers, the same driver for corresponding particles, up to the first contact in either system. Until that time each contracted adjacent gap is its original counterpart minus a fixed nonnegative quantity. The first contact therefore occurs in the contracted system, possibly also in the original. If there is no contact before the horizon the survivor counts agree. At contact remove one of the meeting particles from the contracted system. Also delete its counterpart from the original system for purposes of an upper bound on the original zero-label probability. This deletion only increases the probability by consistency under restriction, and the remaining gaps still satisfy the required ordering since new gaps are sums of old ones. With almost surely no simultaneous distinct contacts among initially distinct points, the strong Markov property and induction prove the comparison. Initial duplicates can be deleted in the same way at time zero.

The nondecreasing map $z\mapsto |K\cap(-\infty,z]|$ is 1-Lipschitz and maps $K$ onto $[0,|K|]$. Indeed it is continuous and constant across every complementary gap. Lift any finite grid of this interval to $K$ and apply the comparison, followed by refinement, to get the inequality in (4).

For the opposite asymptotic estimate cover $K$ by finitely many disjoint bounded intervals of total length below $|K|+\varepsilon$, using outer regularity and compactness. The zero-label probability on their dilated union is at least the product of the individual interval probabilities. This follows from the independent driver argument in Section 7.1 of the critical rotation profile, which also works across a positive gap. More explicitly, to join two ordered groups give priority to the left group and, within the right group, to the rightmost active drivers. A contact across the boundary removes only the leftmost remaining right driver. Those remaining form a suffix of the active drivers in the independent right system at all times. Deleting the leftmost cannot affect those to its right. The total survivor count is thus at most the sum from independent groups. Raise $1-h$ to those counts, take expectations and then refine finite grids. Applying this to the finite interval cover gives a lower bound for $Q_h(rK)$. The interval rate and $\varepsilon\downarrow0$ complete (4).

## 3. Conditioning on a short binary prefix

We give a uniform comparison for many starts on a single binary suffix. This permits the set of rotation indices to depend on the short prefix. Fix constants $C>0$ and $0<h<1$. Take $y\to\infty$ and $Z$ uniform over the integers in $[2^y,2^{y+1})$. Consider at most $Cy$ positive integer states
$$
             w_i=3^{k_i}Z+b_i,\qquad
             0\le k_i\le C\sqrt y,\qquad |b_i|\le e^{C\sqrt y},
$$
with integer coefficients and at least one state. Uniformly over these deterministic collections,
$$
          \Pr\{f(w_i)=0\text{ for every }i\}
             =Q_h\!\left(\left\{\frac{k_i}{d\sqrt y}:i\right\}\right)+o(1).
                                                                         \tag{5}
$$

**Fixed finite selections.** For any bounded number of chosen indices this follows by the comparison in Section 7.2 of the critical rotation profile. To verify the hypotheses take $j_i=\lfloor k_i/d\rfloor$ and $p_i=\lfloor\alpha j_i\rfloor$. Compare the state after $p_i$ steps from $w_i$ with
$$
            z_i=\lfloor 3^{j_i}2^{-p_i}Z\rfloor.
$$
On the prefix of $p_i$ bits the charged slopes in the remaining suffix are $3^{k_i+q}$ and $3^{j_i}$. Here $q$ is binomial with parameters $p_i,1/2$ under fair bits because the initial stride is odd. The mean of $k_i+q-j_i$ is bounded, and its expected absolute value is $O_C(1+y^{1/4})$. The normalized offset is at most $e^{O_C(\sqrt y)}$ by the affine formula and cancellation of the common suffix. Spending $C'\sqrt y$ additional bits with $C'$ sufficiently large contracts its square-root moment to a constant and increases the expected absolute gap by at most $O_C(y^{1/4})$. The [fair pair bound](CollatzFairPairProof.md) on another $\lfloor y/8\rfloor$ bits now implies equality of the labels with probability $1-o(1)$. The integer octave has exponentially small period error in all these tests. The references $z_i$ agree in label with the actual angular floors up to probability $o(1)$ by the bounded-shift comparison in Section 6.2 of the critical rotation profile, using a uniform real point with integer part $Z$ up to negligible boundary errors. Its angular density is $(\log2)2^s$ on $0\le s<1$. The weighted finite-dimensional result there applies. The approximation is uniform by taking subsequences of the bounded scaled coordinates, allowing coincidences, and using continuity from Section 2.

**Reducing the number of classes.** The remaining issue in (5) is a possible zero-label failure between a finite set of sampled indices. We work first with fair bits of $Z$. The prefix tests below always use fewer than $y/3$ bits. At time $t$ let $k_i(t)$ be the initial $k_i$ plus the accumulated count. Let $J_t$ count distinct charged classes, where equivalence means agreement of both charge and state on the remaining common suffix. For an ordered pair of charges with gap $g\ge0$, its two states have the form $w,3^g w+c$. The normalized offset is $|c|/3^g$. The initial normalized offsets are at most $2 e^{C\sqrt y}$. Their square-root moments contract by a fixed factor up to an additive constant at each step, including at ties.

Set $r=\lceil y^{3/4}\rceil$. From $r$ through $\lfloor y/3\rfloor$ all the normalized offsets stay bounded by $y^{30}$ except on probability $O_C(y^{-10})$ by this contraction and a union bound. At times $r,2r,3r$ the charge range is $O_C(\sqrt y)$ outside a still smaller exceptional set by binomial concentration. For $t=r,2r,3r$ and $r\le u\le y/3-t$, sort representatives at $t$ by their charges. The expected number of classes at $t+u$ is at most one plus the sum of the adjacent failure probabilities. Conditional on a good prefix at $t$, an adjacent pair of gap $g$ fails to merge within $u$ bits with probability $O((g+\sqrt{\log y})/\sqrt u)$ by spending $O(\log y)$ bits contracting its offset before applying the pair bound. Since the adjacent gaps telescope, we have
$$
      \mathbb E J_{t+u}\le 1+C_1\sqrt{y/u}
                  +C_1\sqrt{\log y/u}\,\mathbb E J_t+o(1).
$$
Here $C_1$ depends only on $C$, and the exceptional prefixes cost $o(1)$ even with all $Cy$ representatives. Applying this twice with $u=r$ gives $\mathbb E J_{3r}=O_C(y^{1/4}\log y)$. Applying it from $3r$ gives
$$
             \mathbb E J_s\ll_C 1+\sqrt{y/s}
                       \quad (4r\le s\le y/3).                      \tag{6}
$$

For fixed $0<\eta<1/20$ take $s_0=\lfloor\eta y\rfloor$. As first $y\to\infty$ and then $\eta\downarrow0$, with probability tending to one,
$$
      J_{s_0}\le\eta^{-2},\qquad
      \max_i |k_i(s_0)-k_i-s_0/2|\le C_2\eta^{1/4}\sqrt y .           \tag{7}
$$
The first bound follows by (6). For the second, the deviations through $4r$ are $o_{\Pr}(\sqrt y)$ by a binomial union bound. Double the time starting at $4r$ up to $s_0$, truncating the last increment. On an increment of length at most $s$ from time $s$, the chance of any centered charge change exceeding $v\sqrt{s_0}(s/s_0)^{1/4}$ is at most
$$
          2\mathbb E J_s\exp(-2v^2\sqrt{s_0/s})
$$
by using one representative per class. Sum with (6) and take $v=\eta^{-1/4}$. The thresholds sum to $O(\eta^{1/4}\sqrt y)$, proving (7).

**A finite mesh suffices.** Subdivide the bounded range of $k_i/(d\sqrt y)$ into $O_C(1/\xi)$ cells of length at most $\xi$. In each occupied cell sample indices with its least and greatest initial charge, using fixed tie choices. On a prefix satisfying (7) with the stated offset bounds, sort the current distinct classes within that cell by charge. After $u=\lfloor y/8\rfloor$ further steps let $J'$ count those remaining within that cell and $I'$ indicate that its two sampled representatives are still distinct. Then $J'-1-I'$ is nonnegative, and is positive if any class containing neither sampled representative remains.

By the uniform pair survival law (11) in the critical rotation profile, an adjacent gap $g$ has survival probability $\operatorname{erf}(g/\sqrt u)+o(1)$ on this prefix. Sum over adjacent gaps for an upper bound on $\mathbb E(J'-1)$ and subtract the corresponding survival probability for the sampled pair. The sum of gaps differs from the sampled pair gap by $O_C(\eta^{1/4}\sqrt y)$ by (7), and both are $O_C((\xi+\eta^{1/4})\sqrt y)$. The linear upper bound and cubic remainder of the error function give
$$
       \mathbb E(J'-1-I'\mid\text{prefix})
                \ll_C \xi^3+\eta^{1/4}+o_{y\to\infty}(1)
$$
for fixed $\eta,\xi$, since there are at most $\eta^{-2}$ terms. If all sampled labels are zero and any other is one, a class containing neither sampled representative must remain in at least one cell. Sum over the cells and use the negligible period error to pass to the actual octave. Sending $y\to\infty$ and then $\eta\downarrow0$ bounds the discrepancy by $O_C(\xi^2)$. The same approximation holds for $Q_h$ by Section 2. Apply the fixed finite comparison and send $\xi\downarrow0$ to obtain (5).

## 4. Applying the conditional comparison

For a uniform binary anchor, stop each path at the first time $t$ when its slope $3^{q_i(t)}2^{-t}$ is at most $2^{-a}$, with $q_i(t)$ the count through time $t$. By the binomial union bound in the early count range theorem all paths stop by $m$ except on probability $o(1)$. At the first crossing the count is determined by $t$ since $t-\alpha q_i(t)\in[a,a+1)$. Its affine intercept lies in $[0,t/2]$ by the record property. Thus for each crossing time the integer states of the paths span a range at most $1+t/2$, giving $O(m^2)$ distinct classes at time $m$. The same bound holds for every chosen subset on such a prefix.

On an octave $[2^x,2^{x+1})$ with $x=\log_2 X+O(1)$ condition on $n$ modulo $2^m$ and put $Z=\lfloor n/2^m\rfloor$, $y=x-m$. The prefix distribution has negligible period error. For each fixed prefix $Z$ is uniform in its octave up to at most two boundary cells. On a good prefix the surviving states are $3^{q_i}Z+b_i$ with $O(m^2)=O_A(y)$ distinct classes. Their nonnegative offsets are at most $e^{O_A(\sqrt y)}$, by applying the affine formula to a residue plus $i$. Apply (5) conditionally on that prefix. Its Brownian starting set is a translate of $(a/(d\sqrt y))K(\mathcal I)$. All these sets are bounded for fixed $A$. Translation invariance and uniform continuity give the approximation in (1) on the octave, uniformly over good prefixes, including the trivial empty case. Split the prefix through $X$ into any fixed number of successive dyadic octaves and a remaining initial segment. The mean conditional mass of that segment equals its unconditional fraction. Letting the number of octaves tend to infinity proves (1).

## 5. The entire early count interval

For dyadic $D=2^a$ write $K_a$ for the full normalized count set. Section 2 of the early count range theorem shows that all first-stop counts $j_i$ are at most $(1/(\kappa-\alpha)+o_{\Pr}(1))a$. It also gives, simultaneously over all paths,
$$
               q_i-(m-a)/2=dj_i+o_{\Pr}(a).
$$
In particular every point of $K_a$ is within $o_{\Pr}(1)$ of $[0,\Gamma_0]$.

For the reverse inclusion, fix any $0<B<1/(\kappa-\alpha)$. Section 3 of that theorem constructs, with probability $1-o(1)$, a path having count $j=r\lfloor Ba/r\rfloor$ at time $L=a+\lfloor\alpha j\rfloor-v\le m$, for constants $r,v$ depending on $B$. Existence through $L$ depends only on the first $L$ bits. Select such a path on this prefix and use the binomial law for its remaining increments. Its normalized charge in (1) is
$$
          (j-L/2+a/2)/a+o_{\Pr}(1)=dB+o_{\Pr}(1).
$$
One may do this for any fixed finite list of interior $B$ simultaneously by the union bound. Choosing arbitrarily fine finite nets of $[0,\Gamma_0]$ from interior points proves $K_a\to[0,\Gamma_0]$ in Hausdorff probability. The argument allows bounded changes in $m$. For general $D$ sandwich the block between the two adjacent dyadic widths with the same $m$. Replacing their log-widths by $a$ changes the normalized coordinates by $O(1/a)$, since all charges are $O(a)$. This proves the same convergence.

Apply (1) and Section 2 to get (2). For $E$ as in Section 1, the intersection of the full set with $E$ converges to $E$ in Hausdorff probability by choosing a finite net from the interiors of its component intervals. This proves the restricted statement. For a general nonempty compact $E\subseteq[0,\Gamma_0]$, one can first thicken it by distance $\varepsilon>0$ within that interval, a finite union of closed intervals of positive length, then let $\varepsilon\downarrow0$. The resulting iterated limit is again $Q_h((A/d)E)$ by continuity. Formula (4) proves (3). The thickening is needed for arbitrary compact tests because finite normalized counts may miss an isolated point exactly.
