# The limit when residuals are counted through a binary depth

Use the notation and theorems of [the residual bounds](CollatzResidualBounds.md), denoted RB. We count through a binary depth $K$, allowing all relative odd counts. At the cut $r=\lceil2^k/3^a\rceil$ in $[0,2^k)$ a label is shared if it occurs as $(T^k n,Q_k(n))$ for an integer on either side, one below $r$ and another at least $r$. Here $T$ is shortcut Collatz, $Q$ counts odd departures. Define
$$
 D(A,K)=\#\{(u,w)\in\mathbb Z^2:\ u\ge0,\ w>2,\ (3^u+w,a+u)
        \text{ shared at some }1\le a\le A,\ 0\le k\le K\}.
$$

**Theorem.** There are absolute constants $c_0>0$ and $R$ such that along every integer schedule
$$
      A=A(K)\to\infty,\quad A\le c_0(\log K)^{3/2}/\sqrt{\log\log K},\qquad
                           D(A,K)/K\longrightarrow R .             \tag{1}
$$
For the set $E$ of starts never reaching 1,
$$
       R\le675\sum_{\substack{z\in E\\z\not\equiv2\bmod3}}
                              (8z+23)^{-2}.
$$
If $E\ne\varnothing$ and its least member is $m$, then $R\gg m^{-2}$ with an absolute constant. Consequently $R=0$ is equivalent to universal convergence. No zero limit is established here.

The limit has an exact formula using Haar measures of sets of launch times after identifying synchronized trajectories. The real $R$ is right-computably enumerable, meaning the limit of a computable nonincreasing sequence of rationals. A rational approximation to $R$ within a fixed constant times $N^{-2}$ determines all membership decisions for $E$ through $N$. The constant in this computability assertion is existential. In fact $R$ is computationally equivalent to deciding if two trajectories ever reach the same point with the same cumulative number of odd departures. An approximation with sufficiently small absolute coefficient times $N^{-4.3761}$ determines this full partition through $N$. We give no running-time bound.

## 1. Maximal inverse offsets at integer thresholds

For $y\in\mathbb Z_3$ take finite words of positive gaps $e_i$ legal from $y$, requiring integrality of $y_i=(2^{e_i}y_{i-1}-1)/3$ with $y_0=y$. Give such words their real offsets
$$
 B(v)=\sum_{i=1}^{|v|}3^{i-1}2^{-S_i},\qquad S_i=e_1+\cdots+e_i.
$$
Write $B_r(y)$ for the maximum over words of length at most $r$, allowing the empty word of value zero. The maximum is computable from $y\bmod3^r$. Replacing each exponent by its least positive representative modulo $2\cdot3^{r-1}$ preserves legality and cannot decrease the offset. Let $B_\infty=\lim B_r$. Use a superscript $*$ when nonempty words must begin with exponent one. The empty word of value zero is still allowed.

For Haar probability on all roots $y$ the RB §3 estimate gives the limiting bound
$$
                 \Pr(B_\infty>t)\le \min(2/3,150/(4t+9)^2)\le\min(1,16/(t+2)^2)\quad(t\ge0).
$$
In particular $B_\infty$ has finite mean and is finite almost surely. This holds simultaneously at all legal children and descendants. For any fixed word of length $r$, legality has probability $3^{-r}$ and conditional on legality the child is Haar on all of $\mathbb Z_3$.

For every positive integer $z$ and $0<\epsilon<z/2$ we have
$$
       \Pr\big\{|B_\infty^*-z|\le\epsilon\big\}
                  \ll (\epsilon/z)^\theta,\qquad \theta=\log_7 3.    \tag{2}
$$
The same holds for $B_\infty$ without the star. In particular the maximal offset has no atom at any positive integer. We do not assert this for arbitrary real thresholds.

To prove this, at a root with positive maximal offset $C_0$ choose a first exponent realizing
$$
             C_0=(1+3C_1)2^{-e_1},\qquad C_1=B_\infty(y_1).
$$
Existence holds almost surely because the supremum is over the displayed expressions for legal exponents, and these expressions tend to zero as $e_1\to\infty$ by Markov's inequality with the finite first moment and Borel–Cantelli. This applies at all descendants by countability. In the starred case $e_1$ is prescribed. Continue choosing a maximizing exponent while the remainder is positive. Every positive $C_i$ with $i\ge1$ is at least $1/4$, since a unit admits a legal gap one or two. For a prefix of length $r$ with positive remainder,
$$
       \frac{2^{S_r}}{3^r}=\frac{C_r}{C_0}
                \prod_{i=1}^r\left(1+\frac1{3C_i}\right)
                     \le(7/3)^r C_r/C_0.                           \tag{3}
$$
If the process stops at length $i\ge1$, the same product with final numerator $C_i+1/3=1/3$ gives $2^{S_i}\le7^{i-1}/C_0$. At that stop $C_0=B(v)$ has odd numerator over $2^{S_i}$.

Set $r=\lfloor\log_7(z/(2\epsilon))\rfloor$. For $|C_0-z|\le\epsilon$, a stop of length $1\le i\le r$ is impossible because the distance from $z$ would be at least $2^{-S_i}\ge C_0/7^{i-1}>\epsilon$. We can take $r\ge1$, since otherwise a constant suffices for (2).

For a prefix $v$ of length $r$ define
$$
                N_r(v)=2^{S_r}B(v),\qquad
                a_v=(2^{S_r}z-N_r(v))/3^r.
$$
The $a_v$ are distinct points of $3^{-r}\mathbb Z$ even without prescribing $S_r$. Indeed $M_i=2^{S_i}z-N_i$ is odd for $i\ge1$, and $M_i+3^{i-1}=2^{e_i}M_{i-1}$. Thus the last exponent can be recovered from the binary valuation until $M_1=2^{e_1}z-1$ remains, which determines $e_1$.

By (3) the chosen prefix satisfies
$$
             |a_v-C_r|\le 2(7/3)^r C_r\,\epsilon/z.
$$
For an upper bound take the union over all words of length $r$, forgetting optimality. Given any word's legality the remainder $B_\infty(y_r)$ has the same law as $B_\infty$. At each fixed value $C$ of this remainder the last interval condition permits at most $1+4\cdot7^r C\epsilon/z$ words by the lattice spacing. Integrate this count and multiply by $3^{-r}$ to prove (2).

## 2. Launch times

Take the inverse limit of the groups $\mathbb Z/(2\cdot3^{r-1})\mathbb Z$ for $r\ge1$, with Haar probability $\mu$. For a point $j$ in this group, $2^j$ is a well-defined 3-adic unit, uniform on the units for Haar $j$. Set
$$
 L_{z,r}=\{j:B_r^*(z+2^j)>z\},\qquad
 L_z=\bigcup_{r\ge1}L_{z,r}.
$$
They are empty for $z\equiv2\bmod3$. By RB §§3–4,
$$
 \mu(L_z)\le675/(8z+23)^2\le18/(z+5/2)^2,\qquad
 \mu(L_z)\gg z^{-2}\quad (z\not\equiv2\bmod3).                    \tag{4}
$$

For effective use we record
$$
          \sum_{z\ge1}\mu(L_z\setminus L_{z,r})
                            \le2048\cdot 2^{-\lfloor r/500\rfloor}. \tag{5}
$$
Take $r\ge200$, $\epsilon=2^{-r/100}$. If a root first passes the offset test after depth $r$, either its maximal offset is within $\epsilon$ of $z$ or there is a legal prefix $v$ at depth $r$ with
$$
                         3^r2^{-S_r}B_\infty(y_r)>\epsilon .
$$
For full Haar roots the first case costs at most $128\sqrt{\epsilon}$. In the proof of (2) use $\mathbb E B_\infty\le8$, $3^{-\lfloor\log_7(z/(2\epsilon))\rfloor}\le3\sqrt{2\epsilon/z}$ and the trivial bound when the floor is zero. In the second case apply Markov at power $p=4/3$ and sum over prefixes, costing at most
$$
  \mathbb E(B_\infty^p)\,\epsilon^{-p}
             \left(\frac{3^{p-1}}{2^p-1}\right)^r
                    \le33(.97)^r.
$$
Indeed use the integrated tail bound of §1 and $3^{1/3}<1.443$, $2^{4/3}>2.519$, $2^{1/75}<1.01$. Multiplying by $3/2$ accounts for the restriction to $z+$ units. Sum through $2^{\lfloor r/500\rfloor}$, then use (4) above this cutoff. This proves (5), including $r<200$ directly by (4).

## 3. A finite comparison

Write
$$
                P_z(j)=(Q_j(z),T^jz)\qquad(j\ge0).
$$
For fixed $r\ge1$ let $F(r,K)$ count distinct such pairs with second coordinate above 2, $0\le j\le K$ and $j\in L_{z,r}$. Because $z<(3/2)^r$, this is finite. There is a computable $C_r=O(r3^r)$ such that
$$
           F(r,K-C_r)\le D(r,K)\le F(r,K) .                       \tag{6}
$$
For the upper bound, as in RB §2, stop the left witness just after its $a$th odd departure to get $Y=2^j+z$. The reversed odd prefix has first exponent one and offset greater than $z$.

For the lower bound choose a witnessing word of length $a\le r$ at $Y$ with offset greater than $z$, reducing each exponent to $[1,2\cdot3^{r-1}]$ as in §1. A second word of length $a$ with offset less than one can be constructed by choosing a first exponent between $3r+1$ and $3r+6$ giving a unit child and continuing with legal gaps at most six ending at units. This is possible from each unit since powers of two cover the units modulo nine. The rest of the offset is bounded using $(3/2)^{a-1}-1$ for the unscaled continuation. Both total costs are at most $C_r=2r3^{r-1}+10r+6$. Pad with inverse doublings to any common total $k-j\ge C_r$.
The resulting starts have the form $2^{k-j}3^{-a}(Y-B(v))$. They are positive by the inverse recursion and below $2^k$ since $z<(3/2)^a-1$ implies $Y<3^a2^j$. The two offsets straddle $z$, so the starts straddle the cut. The next $j$ steps from $Y$ give the required pair by the affine formula. This proves (6). In particular, the upper/lower count discrepancy is bounded by a constant depending on $r$, even if many witnesses produce the same pair.

## 4. Identification of the limit

Each path $P_z$ is injective because any nonempty period between repetitions of a state contains an odd departure. All paths evolve by the same deterministic transformation of pairs. Partition $E$ into classes $C$ by eventual meeting of these paths, allowing different indices. This is an equivalence relation because a meeting forces all subsequent pairs to agree with the same lag. For each class choose a reference path, and let $l_z$ be the integer such that $P_z(j)=P_{\rm ref}(j+l_z)$ for all sufficiently large $j$. Injectivity makes this integer unique. Put
$$
  R_r=\sum_C\mu\left(\bigcup_{z\in C}(l_z+L_{z,r})\right),\qquad
  R=\sum_C\mu\left(\bigcup_{z\in C}(l_z+L_z)\right).                \tag{7}
$$
A change of reference translates a class union and leaves its measure unchanged. Both sums converge by (4), and $0\le R-R_r\le2048\cdot2^{-\lfloor r/500\rfloor}$ by (5).

For fixed $r$, (6) gives $D(r,K)/K\to R_r$. In fact only finitely many $z$ are eligible. Those reaching 1 give finitely many pairs with endpoint above 2. For the failing starts discard a bounded initial segment through the respective meetings. In the remaining tails two labels are the same exactly when their classes and shifted integer indices agree. Each periodic union contributes its density times $K$ up to $O_r(1)$, since shifting the endpoints of the time intervals by fixed integers costs a bounded number of indices.

Now take $A=A(K)$ as in (1). Monotonicity gives the lower limit at least $R$. For the upper bound let $r$ still be fixed. By (6) it suffices to estimate extra launches with $j\le K$ in $L_{z,A}\setminus L_{z,r}$.

Take $s=\lfloor\tfrac12\log_3 K\rfloor$ and fixed $0<\tau<1/2$. By (2) of [the longer cut range](CollatzResidualRange.md) with $U=K$, except for $o(K)$ pairs $(z,j)$ in total,
$$
                 B_s^*(z+2^j)>(1-\tau)z
$$
is necessary for such a launch. The truncated test has period $2\cdot3^{s-1}=o(K)$. Alternatively one may restrict (1) to $A\le1.0971\log_3 K$, take $s=\lfloor\log_3 K-\sqrt{\log_3 K}\rfloor$ and use only RB §6.1. Test also $j\notin L_{z,r}$ in the same period, since eventually $s\ge r$. The total count divided by $K$ is thus at most
$$
 o(1)+(1+o(1))\sum_{z\ge1}
       \mu\{B_\infty^*(z+2^j)>(1-\tau)z,\ j\notin L_{z,r}\}.
$$
The sum is dominated by a summable multiple of $\sum_z z^{-2}$ by RB §1. As $\tau\downarrow0$ it tends to $\sum_z\mu(L_z\setminus L_{z,r})$, by (2) and absolute continuity of the translated-unit law with respect to Haar probability. Use (5), then send $r\to\infty$, proving (1). The upper bound for $R$ follows by (4). Its lower bound uses the single term at the smallest failure $m$, which cannot be $2\bmod3$ since $(2m-1)/3$ would be a smaller failure.

## 5. A finite upper estimate and information in the limit

Write $p_r=2\cdot3^{r-1}$. Whenever $A\ge r$ and $K>C_r+p_r$,
$$
                  R\le\frac{D(A,K)}{K-C_r-p_r}
                             +2048\cdot 2^{-\lfloor r/500\rfloor}.   \tag{8}
$$
In each class and for each residue in its union for $R_r$, select one eligible $z$. At least $\lfloor(K-C_r)/p_r\rfloor$ of its indices through $K-C_r$ contribute by §3. They all have endpoint above two. Distinct classes or distinct shifted residues cannot produce the same pair even before the reference meeting, since a collision would persist forever with its own fixed lag. Each individual path is injective. This proves (8) using (7). For $A\ge\lfloor\frac12\log_3 K\rfloor$, taking $r$ equal to this floor gives, for some absolute $c>0$,
$$
                        D(A,K)/K\ge R-O(K^{-c}) .
$$
The upper estimates (8) with this choice and $A=r$ converge to $R$ by (1). Their running minimum is a computable nonincreasing rational approximation.

We record a stronger way to use this computable approximation from above. For fixed $r$ make a finite list of all $z<(3/2)^r$ with nonempty $L_{z,r}$. As computation time grows, remove entries certified to reach 1 and identify classes only by meetings of $P_z$ already verified through the computation time. Use the witnessed lags for these partial classes, computing the finite unions in (7) as rational fractions of a period. The resulting sum bounds $R_r$ from above, since any future identification translates the two pieces and takes a union, and any removal deletes an entire connected piece. It decreases to $R_r$ and actually stabilizes for each fixed $r$. Add the error of (5) to get upper bounds for $R$. Dovetailing across $r$ gives arbitrarily tight such bounds.

By (4) choose a fixed rational $\delta>0$ so small that $\mu(L_z)\ge 8\delta/z^2$ whenever $z\not\equiv2\bmod3$. Given an approximation to $R$ within $\delta/N^2$, form a rational lower bound by subtracting that tolerance. Search over the finite upper bounds just described until both of the following conditions hold.

* $\mu(L_{z,r})>4\delta/N^2$ for every $1\le z\le N$ with $z\not\equiv2\bmod3$.
* The upper bound exceeds the given lower bound by less than $3\delta/N^2$.

The search terminates by (4)–(7). At that stage any such $z$ not yet removed is a failure. Otherwise its entire current piece will disappear, lowering the same upper estimate by more than $4\delta/N^2$, impossible. For the excluded congruence class repeatedly replace $z$ by $(2z-1)/3$ until obtaining a smaller allowed start, preserving membership. This proves the computability claim.

## 6. The exact information content

In fact an oracle for $R$ is equivalent to deciding the binary relation
$$
  z\sim z'\quad\Longleftrightarrow\quad
       \exists i,i'\ge0\quad P_z(i)=P_{z'}(i').
$$
The two algorithms accept respectively arbitrary rational approximations to $R$ with specified error and exact yes/no decisions on positive integers. On positive instances one can also compute the unique eventual lag. Membership requires matching odd counts as well as a common state.

For the first direction, $z\sim1$ exactly if $z$ reaches 1. Indeed $P_1(2q)=(q,1)$ for all $q$. Thus given the relation one can classify the finitely many starts for each $R_r$, find witnesses to all positive relations by finite search, compute $R_r$ exactly and apply (5).

For the reverse direction we construct auxiliary starts in the same class as each $z$. Write $z=2^b o$ with $o$ odd, $Y=(3o+1)/2$. Choose $1\le f\le6$ with $2^fY\equiv1\bmod9$ and set
$$
        x=x(z)=(2^fY-1)/3,\qquad d_z=b+1-f.
$$
Then $x$ is a positive odd multiple of three, $x\le32z+11$, and
$$
    P_{2^s x}(j+s)=P_x(j)=P_z(j+d_z)\qquad(j\ge f,\ s\ge0).
$$
In the coordinates of $x$ take the union
$$
                 J_{x,r}=\bigcup_{s=0}^5(L_{2^s x,r}-s),\qquad
                 J_x=\bigcup_{r\ge1}J_{x,r}.
$$

For $x$ a positive multiple of three, $J_x$ is dense and open. Indeed it contains all $j$ for which some legal word at $x+2^j$ of first gap $1\le e\le6$ has offset above $x$. Replacing the root by $2^{e-1}(x+2^j)$ and the first gap by one preserves legality and multiplies the offset by $2^{e-1}$. In any cylinder of $j\bmod p_m$, $m\ge1$, the root $x+2^j$ fills a complete unit residue class modulo $3^m$. Choose a representative, and from it choose $m$ legal gaps at most six giving unit children, as in §3. The same word is legal throughout the cylinder, and its final 3-adic value ranges over all of $\mathbb Z_3$ by the affine formula. Taking that value equal to $-1$ permits arbitrarily many more inverse gaps one, making the offset arbitrarily large. This proves density.

Consequently, for any two such $x,x'$ and any profinite shift $l$, $J_x\cap(l+J_{x'})$ contains an open cylinder. Its measure is uniformly bounded below over $l$. Indeed, at each $l$ a finite depth suffices, and at this depth the intersection depends only on a finite residue of $l$. Compactness and monotonicity give one depth for all $l$. Thus
$$
 \inf_{\substack{z,z'\le N\\ l}}\mu(J_{x(z)}\cap(l+J_{x(z')}))\ \ge\ \delta_N>0.        \tag{9}
$$
A positive rational $\delta_N$ can be found by increasing $r$ until all finite intersections at depth $r$, for shifts modulo $p_r$, have positive measure. More generally for **any** supplied rational bound $\delta_N$ in (9), at all sufficiently large finite depths all corresponding measures exceed $\delta_N/2$, by the same compactness argument.

Use a rational approximation to $R$ of error at most $\delta_N/8$ and subtract that tolerance for a lower bound. Apply the upper-bound procedure of §5 with all the original and auxiliary starts through $N$ adjoined as vertices, even if their finite launch sets are empty. Identify the prescribed connections between these starts immediately. Search until all finite intersections just described exceed $\delta_N/2$ and the upper minus lower bound is less than $\delta_N/2$. This terminates.

At this time each original start still present must be a failure because its current piece has measure above $\delta_N/2$, from the translated $J_{x,r}$ alone. For any two original starts still present in separate pieces, a later identification would cost more than $\delta_N/2$, since the two translated $J$-sets would overlap by at least this amount. More explicitly, in the final partition of the current pieces, the sum of their measures minus the measure of their translated union is at least this pairwise intersection. Both types of loss are impossible by the lower bound for $R$. Thus the surviving pieces and the one removed class give the exact partition on $[1,N]$. This completes the reduction.

## 7. A power bound on the meeting precision

In §6 one can take
$$
                            \delta_N\gg N^{-4.3761}.
$$
In particular a single approximation to $R$ of this accuracy with sufficiently small absolute coefficient determines all the meeting decisions and the lags on affirmative answers for starts through $N$.

We prove the following uniform bound for the sets of §6, where $x=x(z)$ and $x'=x(z')$ are the auxiliary multiples of three for $z,z'\le N$. For every shift $l$ in the group of §2,
$$
                       \mu(J_x\cap (l+J_{x'}))\gg N^{-4.3761}.     \tag{10}
$$
We need only $s=0,1$ in both unions. Take $j$ of even parity and $s=1$ on the first side. On the second use $s'\in\{0,1\}$ such that $s'+j-l$ is odd. The corresponding roots are
$$
              y=2^s(x+2^j),\qquad y'=2^{s'}(x'+2^{j-l}).
$$
Both equal two modulo three. Among the three choices for $j\bmod6$ each rules out just one value if its gap-one child is to be a unit. Fix any simultaneous good choice, of probability $1/6$. Thus each root is uniform in a prescribed residue modulo nine. Fixing the first $m\ge2$ trits of either fixes those of the other and leaves its subsequent trits uniform, because each root is affine with unit coefficient in $2^j$. Both offset thresholds $2^sx,2^{s'}x'$ are at most $Z=C_0N$ with $C_0$ an absolute constant.

Put $\alpha=\log_2 3$ and
$$
   H(a)=a\log_2 a-(a-1)\log_2(a-1),\qquad a=1.2386,\qquad
                     d=\left\lceil\frac{\log_2(12Z)}{\alpha-a}\right\rceil.
$$
Take $C_0$ sufficiently large. For the first root, use gap one followed by the gap in $\{1,2\}$ making the next move legal. Since the child after one gap has known unit residue, after two gaps the new root is Haar on all ternary integers. From it use $d$ more gaps, of total $S_d=\lfloor ad\rfloor$, satisfying
$$
              S_d-S_{d-r}\le1.4r+C_1\quad(1\le r\le d)
$$
for a sufficiently large absolute constant $C_1$. The last term of their offset alone is $3^{d-1}2^{-S_d}\ge4Z$. The two initial gaps multiply this contribution by at least $9/8$. The first root therefore passes the required threshold.


The first success occupies cylinders modulo $3^{d+2}$ of combined probability
$$
                         \gg d^{-1/2}2^{(H(a)-\alpha)d}.
$$
Indeed at fixed total there are $\binom{S_d-1}{d-1}\asymp d^{-1/2}2^{H(a)d}$ words by Stirling. A fixed fraction satisfy the suffix restrictions, by the argument of RB §4.1 using independent positive geometric gaps of mean $a$. Explicitly, the upper-tail cost at length $r$ is $O(\exp(-c(r+C_1)))$ before conditioning, since $a<1.4$. Conditioning on the total costs a bounded factor for $r\le d/2$ by the maximal atom bound on the complementary total, and $O(\sqrt d)$ otherwise, so the sum is small for large $C_1$. Each word costs $3^{-d}$, and multiplicity is bounded by RB (7) at the terminal depth. The suffix restriction bounds $N_d/3^d$, the congruence fixes $N_d\bmod3^d$, and the binary valuations determine the word from $N_d$ and its total.

Condition on any one successful cylinder. After gap one at $y'$ the child is a prescribed unit modulo $3^{d+1}$ with Haar remaining trits. By [the finite slope theorem](CollatzFiniteSlope.md) choose a legal path of $d$ gaps ending at a unit with total at most $bd+O(1)$ for $b=1.6417942>\kappa$. Choose this path using only the prescribed residue. One further legal gap of size one or two, chosen from the terminal unit residue, leaves a Haar root on all ternary integers. A further offset greater than
$$
                         C_2 Z\, 2^{(b-\alpha)d}
$$
now suffices for the second threshold, with an absolute $C_2$, since the offset multiplier through the chosen prefix is at least a constant times $2^{(\alpha-b)d}$. By RB §4 a Haar root achieves this with probability $\gg Z^{-2}2^{-2(b-\alpha)d}$. To see the unconditional version directly, take an integer threshold at most two above the displayed quantity, not $2\bmod3$, in RB (5), and use the density of the translated-unit law, bounded by $3/2$ relative to Haar.

Multiplying the bounds gives (10), because the power of $N$ in the denominator, apart from $\sqrt d$, is
$$
                     2+\frac{2b-\alpha-H(a)}{\alpha-a}
                              <4.376099 .
$$
For [reproducible numerical comparisons](../checks/verify_residual_walk.py) use
$1.584962500<\alpha<1.584962501$,
$H(a)>.875634545$ and $H(b)>1.584962608$.
These follow by using the terms $0\le i<80$ of
$\log x=2\sum_{i\ge0} t^{2i+1}/(2i+1)$ with $t=(x-1)/(x+1)$ and bounding the absolute remainder by $2|t|^{161}/(161(1-t^2))$. Thus $b>\kappa$, and the strict margin absorbs the factor $\sqrt d$.
