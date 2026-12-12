# Stationary offset laws at every strictly positive bias

[Biased mergers](CollatzBiasedMerger.md) (BM) · [Stationary carries](CollatzFullEntropy.md) (SC) · [Leen, *Exact rates in Collatz synchronization*](https://doi.org/10.5281/zenodo.23268751)

Use the raw pair motion of BM §1 on $E=\mathbb Z_2^2$. Given the current state $(s,c)$, draw the first parity $a$ with probability $p_i\in(0,1)$ of one, where $i=c\bmod2$. The second parity is $a\oplus i$. The two parameters are arbitrary.

**Theorem 1.** Every stationary probability is a mixture of the point mass at the origin and product Haar.

The entropy argument of SC §§2–4 applies even for extremely small branch entropy. The low output digits of our fresh offset term are already forced by integrality, so none of that entropy need be spent on them. The level marginal provides separation in high digits.

## 1. Coordinates and words

As in BM §1 the level marginal after removing any stationary atom at the origin is absolutely continuous with respect to Haar. This uses only strictly positive branch probabilities and their constancy on the odd-offset section. Work with the remaining stationary probability. Write $z=3^{-s}c$. In one step with first parity $a$ and second parity $b$, the next state in these coordinates is
$$
        s'=s+b-a,\qquad
        2z'=3^a z+3^{-s'}b-a .
$$
Indeed the convention for raw states in BM is that the second endpoint is $3^s$ times the first plus $c$. The offset $z$ has the same parity as $c$.

For $r$ steps let $A,B$ be the two parity words with counts $u,v$ and affine numerators $C_A,C_B$ as in BM. Then
$$
      s_r=s+v-u,\qquad 2^r z_r=3^u z+F,\qquad
             F=3^{-s_r}C_B-C_A .                                  \tag{1}
$$
The numerators lie in $[0,2^{2r}]$. For fixed $u,v$ each numerator determines its word by peeling from the left. At fixed initial state, distinct first words give distinct second words since the first differing bit flips both parities. The law of the words depends only on $s$ and $z\bmod2^r$. Given these initial data and the two counts, $F\bmod2^r$ is determined by (1).

Except for a set of initial levels of vanishing stationary probability, for fixed counts the residue $F\bmod2^{6r}$ distinguishes all branch words for any initial offset. Indeed any collision would require
$$
               3^{-s+u-v}U\equiv V\pmod {2^{6r}}
$$
for nonzero signed integers $U,V$ of size at most $2^{2r}$. At common valuation $j$ there are $O(2^{4r-2j})$ pairs and each congruence costs $O(2^{j-6r})$ in Haar measure by the usual valuation formula in BM. Summing over $j$ and counts gives $o(1)$, so absolute continuity suffices for the assertion.

## 2. High digits

Use a stationary two-sided Markov realization and include all branch draws in the past up to but excluding the current transition. At time $t$, let $P_{t,h}$ be the conditional distribution of digit $h$ of $z_t$ given $s_t,z_t\bmod2^h$ (positions start at zero). Set
$$
    D_{t,h}=\sum_{i=0}^1(P_{t,h}(i)-1/2)^2,\quad
    d_h=\mathbb E D_{0,h},\qquad e_h=\mathbb E H_2(P_{0,h}).
$$
All entropies use bits. For $h\ge r$ condition on $s_0,z_0\bmod2^h$ and the words of length $r$. By (1) these data determine $s_r,z_r\bmod2^{h-r}$. The conditional distribution of digit $h-r$ at time $r$ is a permutation of $P_{0,h}$ since the words reveal nothing further about the initial offset. Thus $d_h$ is nondecreasing and $e_h$ is nonincreasing, both bounded. As in SC (4),
$$
       \mathbb E|D_{0,h}-D_{r,h-r}|^2\le4(d_h-d_{h-r})
$$
by the projection identity and Lipschitz continuity of squared distance on probabilities. By stationarity this gives the $L^2$ limits
$$
       D_t^*=\lim_{h\to\infty}D_{t-h,h},\qquad
               \mathbb E|D_{0,h}-D_h^*|\longrightarrow0 .
$$
The stationary sequence $D_t^*$ is measurable in the completed past through time zero. Let $\mathcal E=\{\exists t:D_t^*>0\}$, invariant up to null sets.


Write $\mathcal B=(s_0,z_0\bmod2^r,u,v)$, and for $h\ge r$ let $U_h$ be the entropy of the conditional distribution of digit $h$ of $F$ given $\mathcal B,F\bmod2^h$. For each past event $E$ we have, with $h_*>0$ the minimum entropy of the two branches,
$$
      \sum_{h=r}^{6r-1}\mathbb E[1_E U_h]
                              \ge h_* r\,\Pr(E)-o(r).             \tag{2}
$$
Indeed given the entire past through time zero the word entropy is at least $r h_*$ by the chain rule. Revealing the two counts costs $O(\log r)$, then outside exceptional levels the remaining uncertainty is encoded by $F\bmod2^{6r}$, with its lower $r$ bits known. Conditional on the past the law of the words uses only $s_0,z_0\bmod2^r$, so the chain rule gives exactly the displayed terms. The exceptional levels cost $o(r)$.

For fixed $k\ge1$ and $h\ge r$ condition on $s_0,z_0\bmod2^h,u,v,F\bmod2^h$. This leaves the length-$k$ windows at position $h$ of $3^u z_0$ and $F$ conditionally independent. Their sum and the fixed carry determine the output window at $h-r$. Call the input window laws $p,q$ on $\mathbb Z/2^k\mathbb Z$. With entropy $H$, we have
$$
      0\le\mathbb E[H(p*q)-H(p)]
                   \le\sum_{i=0}^{k-1}(e_{h-r+i}-e_{h+i})=o(1)
$$
uniformly for $h\ge r+\sqrt r$, by conditioning at the output on only its level and low digits. The lower bound is by concavity.


If $H(p*q)=H(p)$ and $U_h>0$, the support of $q$ meets both parities, so by strict concavity $p$ is invariant under translation by an odd element, hence uniform. The sum over the $k$ positions of expected squared bias of a conditional digit given the lower digits of the window is a continuous function of $p$, including at zero parent probabilities. It is preserved by affine permutations of odd slope. Its product with the entropy of the parity under $q$ vanishes when $H(p*q)=H(p)$. Compactness, the entropy bound and conditioning now give
$$
                \mathbb E\left[U_h\sum_{i<k}D_{0,h+i}\right]=o(1).
$$
Here multiplication by $3^u$ and any carry into the window preserve the sum of squared biases. The same bound holds with $D^*_{h+i}$ instead by the $L^2$ limits.

By stationarity the event of a last positive index in $D^*$ has probability zero. Therefore for arbitrarily small $\epsilon>0$ one can choose $k$ large and then $\eta>0$ with
$$
       \Pr(\mathcal E,\ \sum_{i<k}D^*_{h+i}<\eta)<\epsilon
$$
uniformly in $h$. This gives $\mathbb E[1_{\mathcal E}U_h]\le\epsilon+o(1)/\eta$ uniformly above the cutoff. Apply (2) with $E=\mathcal E$, allowing the first $O(\sqrt r)$ positions a trivial bound. Letting $\epsilon\to0$ shows $\Pr(\mathcal E)=0$. All $d_h$ vanish by monotonicity, giving product Haar after the level flux argument. This proves Theorem 1.


## 3. Growth rates for a third particle

Consider two normalized pairs $(s,z)$ and $(k,w)$ updated by the same first parity $a$ with probability $p_{z\bmod2}$ of one. The other parities are $b=a\oplus(z\bmod2)$ and $c=a\oplus(w\bmod2)$, respectively. Use counts $u,v,l$ and words $A,B,C$ for the three paths. The two additive terms of (1) are
$$
      F_1=3^{-s+u-v}C_B-C_A,\qquad
      F_2=3^{-k+u-l}C_C-C_A.
$$

**Theorem 2.** Every ergodic stationary law has the following form. Partition the three paths into classes of identical charged states. Relative to one representative the pairs representing the other classes have independent product Haar laws. In particular, with the first two paths distinct the mean odd rates are
$$
 m_A=(p_0+p_1)/2,\qquad
 m_B=(p_0+1-p_1)/2,\qquad
 m_C\in\{m_A,m_B,1/2\}.
$$
If the first two coincide, the third has mean $p_0$ or $1/2$.

Identical charged states means that the relative level and offset are both zero. This equality persists and has probability zero or one by stationarity and ergodicity. Theorem 1 therefore deals with the cases of coincidences involving the first path. It also covers the case when the second and third coincide. Conversely, to see existence of these stationary laws, observe that for independent Haar pairs, each choice of the vector of offset parities and branch gives independent Haar again at the output by the affine updates. The coincidence cases reduce to the same identity for one pair or the fixed state.

Suppose no two coincide. Then $(s,z)$ has product Haar law by Theorem 1, giving the first two rates. Suppose the offsets fail to be conditionally product Haar given the levels. Use [Triple entropy](CollatzTripleEntropy.md). By its projection lemma there is a fixed pair $(\xi,\zeta)\in\mathbb Z_2^2$, at least one entry odd, such that for every fixed positive integer $L$ the conditional entropy
$$
 H\big((\xi F_1+\zeta F_2)\bmod2^{Lr}\mid s,k,z,w,u,v,l\big)=o(r).   \tag{3}
$$
Moreover an independent transverse coordinate is **exactly** Haar given the levels and the projected coordinate $\xi z+\zeta w$, by (10) there.

### 3.1. A collision at two dates

For a realized prefix of length $r$, the probability of its conditional residue, given the indicated data, is at least $2^{-\epsilon r}$ with probability tending to one, for every $\epsilon>0$, by Markov on the information. Also with probability tending to one the realized triple of counts has probability at least $2^{-\epsilon r}$ given the initial state, by the polynomial bound on its possibilities. The probability of each literal first word conditional on the initial state is bounded by $p_*^r$ with $p_*=\max(p_0,p_1,1-p_0,1-p_1)<1$. Take $\epsilon$ small so $2^{-2\epsilon}>p_*$. Thus with probability tending to one there are two distinct words with the same counts and projected residue from that initial state.

Put $X=3^{-s}$ and $Y=3^{-k}$. Subtract their projected terms to get
$$
   \xi X b_1+\zeta Y c_1\equiv(\xi+\zeta)a_1\pmod{2^{Lr}}.        \tag{4}
$$
Here $a_1=3^r\Delta C_A$, $b_1=3^{r+u-v}\Delta C_B$ and $c_1=3^{r+u-l}\Delta C_C$ are nonzero signed integers of magnitude $\le 2^{6r}$. The nonvanishing follows by the first differing bit on all three paths and the injectivity at fixed count.

Suppose first that $\xi,\zeta,\xi+\zeta$ are all nonzero. We can take a deterministic time $t=t(r)$ and fixed integer $J$ such that the integer increments $\Delta s=s_t-s$, $\Delta k=k_t-k$ satisfy
$$
        20r<\max(|\Delta s|,|\Delta k|)\le Jr                    \tag{5}
$$
with probability bounded below by a positive constant.

* If the rates are not all equal, use $t=Jr$ with $J$ large by the ergodic theorem.
* Otherwise $p_1=1/2$. When $p_0\ne1/2$, equality $m_C=m_A$ forces probability zero for $z$ even and $w$ odd. Indeed this is the only parity pattern on which the conditional expectation of $c-a$ is nonzero. Thus **both** integer increments are sums of bounded martingale differences. This also holds if $p_0=1/2$. Moreover the increments of $s$ are iid with probabilities $1/4,1/2,1/4$ on $-1,0,1$, since given any pair history of branches and offset parities the first pair remains Haar at its output. At $t=10^4 r^2$ the probability of $|\Delta s|>20r$ is bounded below by the central limit theorem, while $\mathbb E[(\Delta s)^2+(\Delta k)^2]\le2t$. This proves (5) by choosing $J$ large.

By stationarity we may use (4) a second time at date $t$, hence again with coefficients
$$
        a'_2=3^{Jr}a_2,\qquad b'_2=3^{Jr-\Delta s} b_2,\qquad
         c'_2=3^{Jr-\Delta k}c_2
$$
in place of the first three coefficients, where $a_2,b_2,c_2$ are again nonzero with the same bounds. On (5) these are integers. Eliminate $Y$ to obtain
$$
                 \xi X B\equiv(\xi+\zeta)A\pmod{2^{Lr}}
$$
where
$$
            B=b_1 c'_2-b'_2c_1,\qquad A=a_1 c'_2-a'_2 c_1 .
$$
If both minors vanished, proportionality would express $3^{\Delta s},3^{\Delta k}$ as ratios of products of two nonzero integers of magnitude at most $2^{6r}$, contrary to (5). Both minors have magnitude at most $2^{H}$ with $H=(13+4J)r$. Take $L>3(13+4J)+1$. Then for large $r$ the congruence forces both minors nonzero. Each prescribed pair of such integers costs $O_\xi(2^{H-Lr})$ in probability by Haar measure of $s$. Summing over both minors gives $o(1)$, contradicting (5) since both instances of (4) hold with high probability.

### 3.2. Directions involving just two paths

If $\zeta=0$, (4) directly contradicts Haar measure of $s$ on taking $L$ large. If $\xi=0$, $z$ is Haar given levels and $w$. Thus the pair $(k,w)$ has a stationary law for the constant branch probability $(p_0+p_1)/2$ by conditioning and integrating out the first offset parity. By Theorem 1 and noncoincidence, $k$ is Haar as well. Now (4) directly contradicts Haar measure of $k$.

Finally if $\xi+\zeta=0$, $z$ is Haar given both levels and $w-z$. The normalized pair of the third relative to the second is
$$
                          (k-s,3^s(w-z)).
$$
Integrating out the first offset parity, the second particle's branch has constant probability $(p_0+1-p_1)/2$ of one given this pair. Apply Theorem 1 to deduce that $k-s$ is Haar. But now (4) gives $b_1\equiv 3^{s-k} c_1\bmod2^{Lr}$, again impossible with high probability for large $L$. This exhausts the directions, proving conditional product Haar.

The two relative levels now have the invariant law of a translation walk with fixed increments in distribution because the two offset parities are independent fair given the levels. The increments include both coordinate unit vectors with positive probability. Uniform measure is the unique invariant law on every finite binary quotient, proving Theorem 2.

## 4. Many rates

Consider $m+1$ paths relative to path zero. At each step branch $a$ has strictly positive probabilities determined by the $m$ offset parities, with all other parities given by their respective XORs with $a$. Suppose an ergodic stationary law has at least one absolutely continuous level marginal and has pairwise distinct mean rates $\lambda_0,\ldots,\lambda_m$. Then the $m$ offsets are conditionally product Haar given the levels.

Indeed if not, the general projection statement of [Triple entropy](CollatzTripleEntropy.md) as in (3) and the same two-word argument give a fixed vector $\rho\in\mathbb Z_2^{m+1}$ with a unit coordinate, with $\rho_0=-\sum_{i>0}\rho_i$, and a congruence
$$
        \sum_{i=0}^m\rho_i3^{-s_i} a_i\equiv0\pmod{2^{Lr}},
                 \quad 0<|a_i|\le 2^{6r}
$$
with probability tending to one. Here $s_0=0$ and $s_i$ are the initial relative levels. The coefficients again arise by multiplying the numerator differences by $3^r$ times $3$ to the difference of path-zero and corresponding counts.

Apply this simultaneously at times $t_j=jJr$, $0\le j\le m$, for an integer $J$ chosen below. Write $n_i(t)$ for the counts through time $t$. By multiplying the row at $t_j$ by $3^{t_j-n_0(t_j)}$, the vector $(\rho_i3^{-s_i})_i$ is annihilated modulo $2^{Lr}$ by the integer matrix
$$
                \big(a_{ji}\,3^{t_j-n_i(t_j)}\big)_{j,i=0}^m ,
             \qquad 1\le|a_{ji}|\le2^{6r}.
$$
The ergodic theorem gives $n_i(t_j)=\lambda_i jJr+o_{\Pr}(r)$. By the strict rearrangement inequality, there is a unique maximizer over permutations $\pi$ of $\sum_j j(1-\lambda_{\pi(j)})$. Let the gap to the next value be $\Delta>0$. Choose $J$ with $J\Delta\log_2 3>6(m+1)+1$. The determinant term of this permutation then dominates the sum of the magnitudes of all others with probability tending to one. The determinant is nonzero but has magnitude below $2^{Lr}$ on choosing $L$ sufficiently large after $J$, by the elementary entry bounds. This contradicts divisibility by $2^{Lr}$ from the adjugate and the unit coordinate. This proves the assertion.


### 4.1. Fair bits in arbitrary dimension

For a fair common bit **all** ergodic stationary laws arise as in Theorem 2, with any fixed number of paths. Merge the coincident classes and use one of them as reference. Every pair projected onto two distinct classes has a stationary law for a fair bit, since the XOR of this fair bit with a parity determined by the present is again fair given the whole past. Thus each such pair is Haar by Theorem 1.

Suppose there are $m+1\ge3$ distinct classes. Their centered count increments are martingale differences each with conditional variance $1/4$. The conditional cross products between two classes are $1/4$ times the sign of agreement of their parities, which is determined by their current relative offset. Their time averages tend to zero by pair Haar and the ergodic theorem. Hence the centered counts jointly have the finite-dimensional central limit theorem of independent Brownian motions of variance rate $1/4$. This uses just the bounded martingale CLT, applied to any fixed linear combination of the increments over a fixed number of macroscopic time intervals.

Use the determinant comparison of §4 at $t_j=j(Jr)^2$, $0\le j\le m$. Choose a small $\eta>0$. With probability bounded below by a fixed positive constant, simultaneously for all $i,j$,
$$
                 |n_i(t_j)-t_j/2-ijJr|\le\eta Jr.
$$
Indeed the normal increments on the positive time intervals have everywhere positive joint density. Clear the powers of three in row $j$ now by using $T_j=\lceil t_j/2+(m^2+1)Jr\rceil$ in place of $t_j$ in the row multiplier, thus using entries $a_{ji}3^{T_j-n_i(t_j)}$. All exponents are nonnegative and $O_m(Jr+1)$ on this event.
The maximizer of the sum of the exponents over permutations is unique, with gap at least $Jr/2$, by strict rearrangement of the distinct integer sequences and $2(m+1)\eta<1/2$. As in §4 choose $J$ large and then $L$ large. All the congruences are still valid with high probability since a power of three is a binary unit even when its exponent is negative. The determinant contradiction on an event of positive probability proves conditional product Haar. Uniformity of the levels follows as at the end of §3. Ergodicity follows since after fixing the coincident classes, decomposition into ergodic stationary laws leaves exactly the same equalities and noncoincidences almost surely.


### 4.2. Repeated rates with two controlled paths

**Theorem 3.** With any fixed finite number of paths and two designated paths $A,B$ controlling the strictly positive branch probabilities as in Theorem 2, the same full classification holds. After identifying coincidences, all relative levels and offsets are independent Haar in every ergodic stationary law.

Identify coincidences first. By Theorems 1 and 2, for $A,B$ distinct their rates are as in Theorem 2, and all auxiliary paths have rate $1/2$. If $A=B$ the common branch is drawn with probability $p_0$ and auxiliary paths have rate $1/2$, by Theorem 1. If every rate equals $1/2$, this is the fair kernel of §4.1. We may assume more than one path, hence at least one Haar level. Suppose the offsets fail conditional product Haar. Take **any** primitive vector present at every precision in the sense of [Triple entropy](CollatzTripleEntropy.md) §5 and extend it by $\rho_0$ as in §4. The congruence holds for this vector by (11) in the cited argument, which bounds entropy simultaneously for the saturated span of all such vectors.

Group the paths by equality of rates. We give an argument separating the linear congruence by groups. It applies also to the general setup of §4 with at least one absolutely continuous marginal. Form the matrix of §4 with $N$ rows at times $jJr$, $0\le j<N$, and $m+1$ columns, where $N$ depends only on $m$. With probability tending to one all congruences hold, and the rate errors are simultaneously $o(r)$, for fixed $N,J,L$.

For each $k\le m+1$, color $k$-subsets of rows according to which $k$-column minors on those rows vanish, for all columns drawn within one group at a time. By the finite Ramsey theorem, used successively with these finitely many colorings, one may fix $N$ sufficiently large that there are $m+1$ rows homogeneous for all $k$. Restrict to those rows. In each group of rank $d_i$ choose $d_i$ basis columns. On **any** $d_i$ of the selected rows the corresponding square minor is nonzero. Put $d=\sum_i d_i$ and take any $d$ selected rows. The concatenated basis matrix $M$ on them has nonzero determinant of magnitude at most $2^{Cr}$ for some $C=C(m,N,J)$, on choosing $J$ large.

Indeed expand by row allocations to the groups. For a group of rate $\lambda$ allocated rows $I$, its minor has magnitude
$$
       3^{(1-\lambda)\sum_{j\in I}t_j}
               \text{ times a factor between }
              2^{-o(r)}\text{ and } 2^{6|I|r+o(r)} .
$$
For the lower bound factor out from each row the minimum power of three indicated in that row of the group and use integrality and nonvanishing. The upper bound follows termwise. Strict rearrangement between groups gives a unique maximizing allocation. With two or more distinct rates, choose $J$ with $J\log_2 3$ times the smallest positive rate gap greater than $6(m+1)+1$. The maximizing term dominates absolutely. With one group there is just one term.


Let $b$ be the vector of left sides of the congruences on these rows and $b_i$ the part from group $i$. Over $\mathbb Q_2$ each part belongs to the span of the respective basis columns, so
$$
                 \det(M)b_i=M D_i\operatorname{adj}(M)b
$$
with $D_i$ the diagonal selector for those columns. Thus the separate congruences for each group hold modulo $2^{\lfloor(L-C)r\rfloor}$. The constants here are independent of $L$.

A rate other than $1/2$ is represented by one path or by the two controls together. In the former case its coefficient in $\rho$ must vanish by the integer bounds on the matrix entries, choosing $L$ sufficiently large. In the latter both coefficients vanish as well. Otherwise both would have to be nonzero, and on one of the selected rows we obtain
$$
                  a\rho_A+3^{-(s_B-s_A)} b'\rho_B\equiv0
                         \pmod{2^{\lfloor(L-C)r\rfloor}}
$$
for some nonzero integers $a,b'$ of magnitude at most $2^{C'r}$ with $C'$ independent of $L$. The Haar level difference from Theorem 1 and the same valuation union bound as in §3.1 make this impossible with high probability for large $L$.


Thus every present vector, extended to have sum zero, is supported on the paths with rate $1/2$. There must be at least two such paths. Change reference to one of them, say $i$, so the new offsets are $3^{s_i}(z_j-z_i)$ with $z_0=0$. Conditional on the levels this is an invertible integral change of coordinates. Every finite present frequency lifts to one of the vectors just considered. The vanishing of absent frequencies at height zero, as in (10) of [Triple entropy](CollatzTripleEntropy.md), therefore implies that the offsets of the removed controls of rate different from $1/2$ are independent Haar given **all** levels and the remaining offsets.

In particular averaging their parities leaves the remaining system stationary for the fair kernel. If both distinct controls are removed, independent fair offset parities give a fair reference bit by simultaneous flipping. The same holds if a single coincident control is removed. If one control is retained as the reference, its probability of one upon averaging over the other offset parity is its rate in Theorem 2, namely $1/2$. By §4.1 and ergodic decomposition the remaining relative levels are independent Haar. This use of stationarity involves only the single-step marginal.

But now the original congruence of §4, divided by $3^{-s_i}$, is impossible for any fixed present vector. Fix one nonzero coordinate other than $i$ and condition on the remaining relative levels except that one within the rate-$1/2$ system. For any signed integers $a_j$ of the stated sizes, the cost is $O_\rho(2^{6r-Lr})$, using the valuation bound on the one Haar level. A union bound for sufficiently large $L$ proves the contradiction. This gives conditional product Haar and hence the full claim by the level walk as before.


## 5. Steering up to the strict boundary

Let
$$
                  0<\theta<1/2,\quad 0\le\delta\le\theta,\qquad
                  \theta-\delta<2/\alpha-1 .                     \tag{6}
$$
Then both the curve BM (2) and [Steered preparation](CollatzSteeredPreparation.md) (3) hold with these parameters. No finite numerical verification of the third-path drift is needed.

In fact $p_0=1/2-\delta$, $p_1=1/2+\theta$. By Theorem 2 and ergodic decomposition, for **every** stationary law in BM §2 the third path's mean odd-input probability is at most
$$
       \max\{1/2,\ 1/2-\delta,\ 1/2\pm\theta/2-\delta/2\}
                 =1/2+(\theta-\delta)/2<1/\alpha.
$$
The law meant here is a stationary path law with the given Markov transition, so its ergodic components retain that kernel. For example the martingale differences of transition tests have vanishing Cesàro mean after multiplication by any fixed past cylinder test. This identifies the kernel on almost every component by the ergodic theorem and a countable family of cylinders.


Thus the occupation estimate of BM §4 holds. In BM §5 the exit chance used at high valuations of a hold is at least $1/2-\delta>0$. Replace $7+\nu_2(i)$ throughout by $2+(1/2-\delta)^{-1}+\nu_2(i)$. This suffices for the same summability bound at every fixed choice of parameters. Theorem 1 above supplies the classification used at the end of BM §5. The rest of BM §§3–6 and Steered preparation §§2–3 is unchanged, proving the assertion. In fact equality in the last inequality of (6) is also admissible since the active occupation bound needs only a nonpositive limiting mean excess. The strict contraction on fair pauses is unchanged.

For example, take $T=42.09$, $h=.013$, $\theta=.49995$ in Steered preparation. Its (2) has margin $.0001515\ldots$ and $C_*=51.6780121\ldots$. For all sufficiently large $D$, taking $N=\lceil51.68\log D\rceil$ gives
$$
 \begin{aligned}
 \Pr(T_D\le N,\ q\le 26.903\log D)&\ge D^{-3.901} &&(\delta=.2382),\\
 \Pr(T_D\le N,\ q\le 25.648\log D)&\ge D^{-6.655} &&(\delta=.49995).
 \end{aligned}                                                     \tag{7}
$$
The respective costs before slack are $3.9008064\ldots$ and $6.6544167\ldots$ by substitution. Thus under any counterexample [Prefix coverage](CollatzPrefixCoverage.md) (1) gives the lower bound $(\rho-o(1))D^{-3.901}$ for the missed fraction, $\rho>0$ the density of failures, through $D=\lfloor X^\lambda\rfloor$ for each fixed $0<\lambda<1/(51.68\log2)=.0279159\ldots$.

## 6. The sharp odd count and synchronized first visits

Use BM notation. A balanced merger of a positive interval means that at some common shortcut time the states and the odd-input counts agree for all members, with iteration continued even after visits to one. A synchronized run has a common **first** shortcut arrival time at one and a common first ordinary arrival time there. Its common odd count up to first arrival is their difference. Put
$$
             Q=\frac{1}{(\kappa-\alpha)\log 2}
               =25.3854287\ldots,\quad C_0=\kappa Q,\quad
             g=(1-\alpha/2)Q .
$$

**Theorem 4.** For every $D\ge1$ the possible common counts for balanced mergers are exactly the possible common counts for synchronized runs, and form an integer ray $[q_*(D),\infty)$. Moreover
$$
                 q_*(D)=(Q+o(1))\log D.                            \tag{8}
$$
For every sufficiently large prescribed $q$ the maximum possible length of either type of run with this count is $\exp\{((\kappa-\alpha)\log2+o(1))q\}$. For the synchronized version one can require infinitely many choices of the anchor for the given length and count.


**Lower bound.** Use [Forced counts](CollatzForcedCounts.md) §§1–2 at deletion exponent zero, with [Forced paths](CollatzForcedPaths.md) for the related Lean bounds. The former gives two distinct sites with the same elapsed shortcut time $(C_0-o(1))\log D$ and count $(Q-o(1))\log D$ in every interval. Thus equality cannot have occurred earlier, and the count bound applies also if one only requires a common finite odd count up to the respective first visits to one.

**Upper bound.** Choose $\theta=\delta$ arbitrarily close to $1/2$ from below in BM (2), permissible by §5. As $\theta\uparrow1/2$ and $C\downarrow C_0+2g$ with $C>C_0+g/\theta$, the count coefficient and cost before slack tend to
$$
           C_0/2+g-\frac{1}{2\log2}=Q,\qquad
                       2g\log 2=7.30293\ldots .
$$

Thus for every $\epsilon>0$ and all sufficiently large $D$, the probability of balanced merger by $N=\lceil(C_0+2g+\epsilon)\log D\rceil$ **with count at merger** at most $(Q+\epsilon)\log D$ is at least $D^{-2g\log2-\epsilon}$. To see this take $C<C_0+2g+\epsilon$ in the preceding limiting argument and restrict to its shorter prefix. This proves existence, also covering all smaller $D$ by restriction.

**Passing to first visits.** Suppose a given anchor merges its interval at shortcut date $t$ with count $q$ and endpoint $y$. Replacing the anchor by its translate by $2^t Z$ preserves all parities through that date and changes the common endpoint to $y+3^qZ$. Since the slope in $Z$ is odd, by successive binary choices one can prescribe any finite further parity string, hence reach every larger count at a balanced merger. If $q>0$ then $3\nmid y$, by the last odd departure and subsequent halvings. The powers of two exhaust the units modulo $3^q$, since $v_3(4^{3^i}-1)=i+1$ by induction. Hence for arbitrarily large $b$ we can take
$$
                    Z=(2^b-y)/3^q .
$$
The same prescription works for $q=0$. All states through time $t$ on the shifted interval tend to infinity with $b$, by their individual affine formulas. Then exactly $b$ further halvings give the first visit to one. This supplies the synchronized clocks $t+b$ and $t+b+q$ for infinitely many anchors. Conversely every synchronized run merges with its prescribed count, proving the equality of ranges. Inverting (8) gives the length asymptotic.

The same lifting construction can force synchronized first visits to any fixed target coprime to three by replacing $2^b$ with the target times $2^b$. The additional time $b$ in this construction need not be of order $\log D$. In particular we have not determined the sharp constant for the shortest shortcut merger itself.


## 7. Prescribed deletion exponents

Fix $0<\gamma<1$ and fix integer budgets $0\le m_D<D$ with $\log(1+m_D)/\log D\to\gamma$, allowing removal of up to $m_D$ starts, chosen separately for each interval. In bits write $w=\log_2D$. Let $u_-<u_+$ be the two roots of $E(u)=\gamma$ for the function (1) of [Critical probes](CollatzCriticalProbes.md), one on each side of $1/(2d)$, so $u_+$ is $u_\gamma$ of [Forced counts](CollatzForcedCounts.md) §2, where $d=1-\alpha/2$. Put
$$
    \tau_\pm=1+\alpha u_\pm,\quad
    b_\pm=du_\pm-1/2,\quad
    G=b_+-b_- .
$$

**Theorem 5.** The minimum common count for the retained starts is
$$
                         (u_++o(1))w                               \tag{9}
$$
both at a balanced merger and at synchronized first visits. For either notion the maximum length before deletion at prescribed common count $q$ is $2^{(1/u_++o(1))q}$. The possible counts form an integer ray for each fixed $D$. The minimum possible shortcut time of balanced merger lies between $(\tau_+-o(1))w$ and $(\tau_++2G+o(1))w$.

The lower bounds follow from [Forced counts](CollatzForcedCounts.md) §2, taking $u<u_+$ close enough to have $E(u)>\gamma$. Use the construction at both targets with exponent loss $\delta<E(u)-\gamma$. Since **each** has more than $m_D$ witnesses, both targets still occur after all deletions.

For the upper bounds use any $(\theta,\delta)$ from (6), and any fixed $C>\tau_++G/\theta$. For large $D$, at $N=\lceil Cw\rceil$ with a uniform anchor modulo $2^N$ the probability of a choice of deletions giving a balanced merger by $N$ with common count at $N$ at most
$$
       \left(C/2+b_-+(1-\delta/\theta)G/2+\epsilon\right) w
$$
is at least
$$
       2^{-\left(G(I(\theta)+I(\delta))/(2\theta\log2)+\epsilon\right)w}
                                                                    \tag{10}
$$
for each $\epsilon>0$, using the natural-log rate function $I$ of BM.

Indeed take $\eta>0$ sufficiently small. Use fair bits through $M=\lceil(\tau_++\eta)w\rceil$. Delete starts not reaching a first slope crossing $D3^{q(j)}2^{-j}\le1$ by $M$ or reaching one before $(\tau_--\eta)w$. For a fixed start its odds under fair bits are independent Bernoulli of parameter $1/2$. Writing $v=(j/w-1)/\alpha$, at the date $j=M$ a missed crossing requires $q(j)>vw$, and at any early date $w\le j<(\tau_--\eta)w$ a crossing requires $q(j)\le vw$. These are respectively upper and lower tails. The binomial Chernoff bound times $D$ is
$$
       2^{w-j(1-H_2(vw/j))}=D^{E(v)}
$$
for each date. Uniformly these exponents are strictly below $\gamma$, by a fixed margin. Thus the expected total deletions are $o(m_D)$, and we can declare failure if too many are required.


Apply the tagging and eight fair sorting intervals of BM §3 to the retained starts. A path crossing in the retained date range is kept at that crossing, with no need to inspect later bits to register its representative. At a first crossing $j$ the excess of $j-\alpha q(j)$ over $w$ is less than one, hence
$$
          q(j)-j/2=(dv-1/2)w+O(1).
$$
The polynomial list of representatives from these registrations undergoes only $o_{\Pr}(w)$ further changes in centered counts through the end of sorting, simultaneously by conditional fair tails and a union bound. At that point the count range is at most $(G+O(\eta)+o_{\Pr}(1))w$ and the centered maximum is at most $(b_++O(\eta)+o_{\Pr}(1))w$.

There is a small change to BM after merger, since the deletions could increase the minimum. If $G'$ is the actual range after sorting, then with probability tending to one the centered count at merger under the active rule is at most
$$
            (b_++O(\eta))w-(1+\delta/\theta)G'/2+o_{\Pr}(w),
$$
and the active duration is $G'/\theta+o_{\Pr}(w)$. This follows from BM §§4–6 with the same occupation and pause bounds, valid also for zero initial range. Use the first retained path to specify any further bits. After merger give this path conditional probability $1/2-(\theta+\delta)/2$ of one for the next
$$
                       \left\lfloor (Gw-G')_+/\theta\right\rfloor
$$
steps, or up to cutoff, then use fair steps. The slack in $C$ ensures completion with high probability if $\eta$ is sufficiently small. This extra bias contributes $-(1+\delta/\theta)(Gw-G')_+/2+o_{\Pr}(w)$ to the centered count. The log likelihood per step has conditional mean $I((\theta+\delta)/2)\le(I(\theta)+I(\delta))/2$ by convexity, so the same combined bound as in BM with $G'$ replaced by $(G+O(\eta))w$ holds. Taking $\eta$ small in terms of the slack proves (10).

Let $\theta=\delta\uparrow1/2$, $C\downarrow \tau_++2G$ and $\epsilon\downarrow0$. The count coefficient tends to $\tau_+/2+G+b_-=u_+$. This gives (9) by the corresponding lower bound. The same lifting argument as in §6 preserves the retained indices, proving the claims about synchronized first visits and exact larger counts. Inverting the uniform bounds proves the length assertion without requiring monotonicity in $D$.


## 8. Prescribing both first clocks

We can prescribe the two clocks jointly much earlier than the final power-of-two lift in §6 would suggest. The following extra conclusion uses Korobov's bound, which was unnecessary for §§1–7.

**Theorem 6.** Let $0\le\gamma<1$. Use $m_D$ as in §7, now also allowing $\gamma=0$ and in particular no deletion. Write $u_\gamma$ as in [Forced counts](CollatzForcedCounts.md) §2, with $u_0=1/(\kappa-\alpha)$. Fix $\epsilon>0$. There is a constant $K$ such that for every sufficiently large $D$ and **every** two integers $q,T_*$ satisfying
$$
       q\ge(u_\gamma+\epsilon)w,\qquad
       T_*\ge(\kappa+\epsilon)q+\exp(K w^{2/3}),
                     \qquad w=\log_2 D,                          \tag{11}
$$
there is a run of length $D$ such that after at most $m_D$ deletions all remaining starts have common first shortcut time $T_*$ and common first ordinary time $T_*+q$ at one. In fact there are at least $T_*^{c_\epsilon w}$ distinct anchors with these properties for some $c_\epsilon>0$.

In particular the sharp count asymptotic (9) holds even with first shortcut time prescribed at any sequence of dates satisfying $(\log T_*)/w^{2/3}\to\infty$, by taking $\epsilon$ arbitrarily small. The ordinary first time is then determined by the count.


### 8.1. Short inverse words of prescribed cost

Start at any positive integer $z$ coprime to three. Fix $C>0$. For sufficiently large integer $m$ and $1\le j\le Cm$, choose any unit class $y\bmod3^j$. Every integer
$$
                     A\ge \exp(K_C m^{2/3})
$$
is the total cost of at least $A^{m/2}$ different legal inverse words of $m$ odd inputs taking $z$ to this class, with all gaps at least four. Here $K_C$ is a sufficiently large constant.

Write $B_0=A$, $B_m=0$, and draw independent integers
$$
     (2(m-i)-1)H\le B_i<2(m-i)H\qquad(1\le i<m),
      \qquad H=2\lfloor A/(8m)\rfloor .
$$
All gaps $B_{i-1}-B_i$ exceed three. We need
$$
          \sum_{i=1}^m 3^{i-1}2^{B_i}
              \equiv 2^A z-3^m y\pmod{3^{m+j}}.                  \tag{12}
$$
To prove sufficiency, observe that modulo each $3^h$ with $h\le m$ the congruence gives integrality after the first $h$ inverse moves by cancellation of $2^{B_h}$. Every intermediate endpoint is a unit by integrality of the next inverse move, and the final one by (12). Positivity follows at each step from the gap size.


Use Fourier inversion on (12), multiplying the success probability by $3^{m+j}$. The trivial character contributes one and the two primitive characters of conductor three contribute $1/2$ together because the first term has equiprobable signs modulo three and the target is a unit.

For a primitive character of conductor $3^r$, $2\le r\le m+j$, the first $\min(r-1,m-1)$ variables contribute independent factors bounded in modulus by
$$
        C_1\exp\left(-c_1\min\{\log H,(\log H)^3/r^2\}\right)
$$
for absolute $C_1,c_1>0$. Indeed each has the form of a character average on consecutive powers of two with reduced conductor $3^{r-i+1}\ge9$. This is [Korobov's bound as quoted in Residual range](CollatzResidualRange.md#1-binary-digits-of-residues), absorbing the interval shift in the character. As there, complete periods vanish and an incomplete remainder shorter than $\sqrt H$ costs $O(1/\sqrt H)$, while longer remainders use the stated exponential sum bound.

There are at least $r/(2+2C)$ such factors, and the minimum in the exponent is bounded below eventually by $K_C^3/(8(1+C)^2)$, since $r\le(1+C)m$. Choosing $K_C$ large makes the product at most $3^{-3r}$ for every such character. Summing over fewer than $3^r$ characters at each conductor leaves less than $1/2$ total error. Thus there are at least $H^{m-1}/3^{m+j}\ge A^{m/2}$ successes for large $m$. Distinct words give distinct endpoints by parity recovery at fixed total and count.


### 8.2. Joining the two parts

By §§6–7 take a prefix with permissible deletions merging by a date $t=O(w)$ with count $j\le(u_\gamma+\epsilon/3)w$. For $\gamma=0$ use no deletions. Take the anchor representative in $[1,2^t]$ and denote its common endpoint by $y$. Then $1\le j=O(w)$ by [Forced counts](CollatzForcedCounts.md) for large $D$, $3\nmid y$, and $y\le2^{O(w)}$ since $t=O(w)$ and $T(n)\le2n$.

Put $m=\lceil\epsilon w/4\rceil$ and $n=q-j-m\ge1$. First take an inverse word from one of length $n$, beginning with the gap four to five and with total cost
$$
                     S\le (\kappa+\epsilon/2)n+O_\epsilon(1).
$$
Indeed after the first gap use fixed-length blocks from [Critical probes](CollatzCriticalProbes.md) §2 (5) with mean and tolerance chosen between $\kappa$ and $\kappa+\epsilon/2$, completing any remainder by gaps at most four. All moves are legal among units. Every inverse endpoint is odd, and none after the initial move is one, since the forward orbit of one cannot reach five. In particular the resulting $z$ first reaches one in $S$ shortcut steps with count $n$.


Now $A=T_*-t-S\gg_\epsilon T_*$ by (11). With $K$ sufficiently large, §8.1 applies at $z$ with target $y\bmod3^j$. Every resulting endpoint $Y$ satisfies
$$
                   Y\ge 2^{A-m}3^{-m} z
$$
by the inverse formulas and hence exceeds $y$ by far. It first reaches one in $A+S$ steps with count $m+n$. Lift the original anchor by $2^t(Y-y)/3^j$, so all retained starts reach $Y$ at date $t$ with count $j$. They cannot have reached one before then. The combined first clocks are exactly those in (11), with ordinary time increased by $q$. Distinct $Y$ give distinct anchors and $A^{m/2}\ge T_*^{c_\epsilon w}$ for a fixed positive $c_\epsilon$, as claimed.
