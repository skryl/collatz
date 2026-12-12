# A finite proof of the inverse slope bound

[Lean theorem](../formal/Collatz/CarryUniform.lean) · [Inverse paths](CollatzFullEntropy.md) · [Capped exponents](CollatzCapEntropy.md) · [Critical windows](CollatzOverview.md) · [Exact checks](../checks/results/finite_slope.txt)

A unit is a residue prime to three. From a unit $x$ modulo $3^{N+1}$ a legal step chooses $e\ge1$ and goes to $I_e(x)=(2^e x-1)/3$ modulo $3^N$, with the numerator divisible by three and the new residue still a unit. Let $m_N(x)$ be the least total of the labels on a legal path of $N$ steps. We prove
$$
    \lim_{N\to\infty}\frac{\max_x m_N(x)}{N}=\kappa=1.64179412077\ldots,
    \qquad \kappa\log\kappa-(\kappa-1)\log(\kappa-1)=\log 3.
$$
All logarithms are natural. This gives a second proof of the uniform slope in [the inverse entropy theorem](CollatzFullEntropy.md). Particular roots can have lower costs. [Lean verifies](../formal/Audit.lean) the uniform limit, its rational tests and the strict finite lower bound. Section 8 explains how the formal proof differs from §§1–6.

The proof uses finite lists of weighted points. The main difficulty is turning a cheap path sampled together with a random root into a cheap path from **every** root. Sections 1–3 show that fresh random choices in a sequence of affine maps force an average conditional digit distribution close to uniform. Section 4 applies this first to the corrections needed in a cheap word construction. Section 5 applies it again to a randomized rule starting from any prescribed unit. Section 6 gives the exact threshold by integer comparisons.

## 1. A convex function of digit windows

Let $q$ be a power of three, $q\ge3$. Write $p$ for a probability vector on $\mathbb Z/q^k$, with digits ordered from least significant to most significant. Let $p_0$ be the law of the first digit and $p_a$ the law of the remaining digits given that the first is $a$. Null fibers contribute zero. Put
$$
 b(u)=\sum_{a<q}(u(a)-1/q)^2,\quad V_1(p)=b(p_0),\qquad
 V_{k+1}(p)=\max\left\{b(p_0),\sum_{a<q}p_0(a)V_k(p_a)\right\}.
                                                                    \tag{1}
$$
Each $V_k$ lies in $[0,1]$, is convex, and is invariant under affine permutations by units. Convexity of each weighted fiber term follows by mixing its normalized vectors with weights proportional to their fiber masses. An affine permutation permutes the first digits and acts affinely with unit multiplier on each fiber. The same recursion gives the following properties.

* Extending the window can only increase $V$. At any later starting digit, the conditional $V$ on a subwindow has mean at most the initial $V$ if the whole subwindow fits.
* $V_k(p)\le2\|p-\mathbf u\|_1$, with $\mathbf u$ uniform.

For the latter bound, the recursion chooses to evaluate $b$ at the current node or continue to its children. This partitions the leaves into disjoint prefix classes. At any selected prefix of mass $m$ with child masses $m_i$, its contribution is at most $\sum_i|m_i-m/q|$. This is at most twice the sum of absolute deviations of all leaf masses under that prefix from their global uniform weights, by the triangle inequality. Sum over the partition. Equivalently this bound holds by induction with an arbitrary constant comparison mass at each leaf in place of its uniform weight.

For $p,s$ on $\mathbb Z/Q$ with $Q=q^{k+1}$ set
$$
 u(s)=1-\sum_a s_0(a)^2,\quad
 B(p)=\sum_a p_0(a)V_k(p_a),\quad
 G(p,s)=\sum_y p(y)^2-\sum_y(p*s)(y)^2.
$$
Then for $0<\eta\le1$,
$$
              u(s)B(p)\le\eta+8Q^3 G(p,s)/\eta.                  \tag{2}
$$
Indeed let $\tilde p$ average $p$ over translations by multiples of $q$. By the preceding bound, $B(p)\le2\|p-\tilde p\|_1$. If $x,y$ differ modulo $q$, multiples of $x-y$ generate a subgroup containing every multiple of $q$. Each such translation is a sum of at most $Q$ copies of $x-y$. By telescoping and Cauchy,
$$
       B(p)^2\le 4Q^3\sum_z |p(z-x)-p(z-y)|^2 .
$$
Multiply by $s(x)s(y)$ and sum over pairs differing modulo $q$. The full weighted sum of squares equals $2G(p,s)$ by expansion, hence $u(s) B(p)^2\le8Q^3 G(p,s)$. Split according to whether $B(p)\le\eta$ to obtain (2).

## 2. The finite averaging argument

At time $j$ let the public record be $O_j$ and the hidden coordinate be $Z_j$. Only finitely many low digits are used. Write $\mathcal A_{j,g}$ for the data $(O_j,Z_j\bmod q^g)$. Denote the conditional law of the next $k$ digits of $Z_j$ given those data by $P_{j,g,k}$. Set
$$
 W_{j,g,k}=V_k(P_{j,g,k}),\quad
 v_{j,g,k}=\mathbb E W_{j,g,k},\qquad
 e_{j,g,k}=\mathbb E\sum_x P_{j,g,k}(x)^2.
$$
These numbers are between zero and one. A fixed integer $D\ge0$ is allowed for extra lookahead.

Here are the hypotheses of the finite lemma. For every length $r$ the next $r$ draws given the current record and hidden coordinate use only $\mathcal A_{j,r+D}$ and fresh random choices. The cell $\mathcal A_{j,r+D}$ and these draws determine a summary $S$ and a noise $F$. The transition is
$$
                  Z_{j+r}=u_S (Z_j+F-C_S)/q^r,                    \tag{3}
$$
where $u_S$ is a unit and both $u_S,C_S$ are known from $O_j,S$. The output record $O_{j+r}$ is determined by $O_j,S$. All digits through $g-r-1$ at the output are determined by $\mathcal A_{j,g},S,F\bmod q^g$ for $g\ge r+D$. The identity can simply be read modulo the required powers of $q$ after clearing the denominator.

Let $s_{h,k}$ be the conditional law of digits $h,\ldots,h+k-1$ of $F$ given $\mathcal A_{j,r+D},S,F\bmod q^h$, for $h\ge r+D$. Put $U_h=u(s_{h,1})$. Assume there are a fixed integer $c\ge2$, $\gamma>0$ and an integer $d_0\ge1$ such that for all sufficiently large multiples $r$ of $d_0$,
$$
        \sum_{h=r+D}^{cr-1}\mathbb E[U_h\mid\mathcal A_{j,r+D}]
                          \ge\gamma r                            \tag{4}
$$
on every positive-mass cell. The constants must be uniform over $j$ and initial laws under consideration.

**Finite lemma.** For every $\epsilon>0$ and all sufficiently large $N$,
$$
                  \frac1N\sum_{j<N}v_{j,D,1}\le\epsilon.           \tag{5}
$$
Only a finite amount of extra time and precision depending on $\epsilon$ is needed beyond the $N$ initial dates. All inequalities below are finite and uniform.

**Proof.** For $g\ge r+D$,
$$
       v_{j,g,k}\ge v_{j+r,g-r,k},\qquad
       e_{j,g,k}\ge e_{j+r,g-r,k}.                               \tag{6}
$$
Indeed conditioning on $\mathcal A_{j,g}$ and the draws fixes an affine permutation of the upper digit window, whose input law is unchanged by the draws. The output data are a coarsening of this partition. Apply convexity of $V_k$ or the sum of squares.

Fix $k\ge1$ and $h\ge r+D$. Condition on $\mathcal A_{j,h},S,F\bmod q^h$. Then the next $k+1$ digits of $Z_j,F$ have independent laws $p=P_{j,h,k+1}$ and $s=s_{h,k+1}$. The carry from the lower digits is fixed. Thus the output upper window has law a permutation of $p*s$, and
$$
     \mathbb E G(p,s)\le e_{j,h,k+1}-e_{j+r,h-r,k+1}.
$$
The conditional mean of $W_{j,h+1,k}$ is $B(p)$, so (2) yields, for $C_k=8q^{3(k+1)}/\eta$,
$$
 \mathbb E[U_h W_{j,h+1,k}]
       \le\eta+C_k(e_{j,h,k+1}-e_{j+r,h-r,k+1}).                 \tag{7}
$$

For $h<cr$ set $K=(c-1)r+k$. The quantity $W_{j,r+D,K}$ dominates both $W_{j,r+D,k}$ and $\mathbb E[W_{j,h+1,k}\mid\mathcal A_{j,r+D}]$ pointwise by (1). Moreover $U_h$ is a function of $\mathcal A_{j,r+D}$ and the draws, so is conditionally independent of the higher digits of $Z_j$ given $\mathcal A_{j,r+D}$. Multiplying by the conditional expectation of $U_h$, between zero and one, therefore gives
$$
 \mathbb E[U_h W_{j,r+D,k}]
   \le \mathbb E[U_h W_{j,h+1,k}]+v_{j,r+D,K}-v_{j,h+1,k}.        \tag{8}
$$
The maximum in (1) is taken after conditioning. This lets one use $u(A-B)\le H-B$ whenever $0\le u\le1$ and $H\ge A,B$, with $u$ the conditional expectation of $U_h$ and $H$ the value on the longer window.

Write $\bar v_{g,k},\bar e_{g,k}$ for the averages over $j<N$. By (6), increasing the first index of either average by $a$ from any $g\ge D$ decreases it by at most $a/N$, from shifting the time sum. Also $\bar v_{r+D,K}\le\bar v_{D,cr+k}$ by (1). For $1\le b\le r$ and $r>D+b$, summing (7) and (8) gives
$$
 \begin{aligned}
 \gamma\bar v_{D,1}
  \le {}& b/r+c\eta+c C_k
              (\bar e_{D+cr,k+1}-\bar e_{D+b,k+1})\\
        &+c(\bar v_{D,cr+k}-\bar v_{D,k})
              +5(c+1)^2(1+C_k)r/N.
 \end{aligned} \tag{9}
$$
To verify the summation, normalize $0<\gamma\le1$. The left side before dividing by $r$ and shifting time is $\gamma r\bar v_{r+D,k}$ by (4), bounded below by $\gamma r(\bar v_{D,1}-r/N)$. Bound the first $b$ terms trivially by one. For $r+D+b\le h<cr$, the averaged square difference in (7) is at most
$\bar e_{D+cr,k+1}-\bar e_{D+b,k+1}+(2c+1)r/N$ by time shifts. This upper bound is nonnegative by (6). The last difference in (8) is bounded above by $\bar v_{D,cr+k}-\bar v_{D,k}+cr/N$, again nonnegative. There are at most $cr$ terms.

Here is a purely finite choice of scales. Fix $0<\eta<1$ so that $(2+3c)\eta<\gamma\epsilon$. Start at $k_1=1$. For any candidate $k=k_i$, construct a list of $T\ge C_k/\eta$ pairs $(b_t,r_t)$ starting at $b_1=1$, taking each $r_t$ a sufficiently large multiple from (4) with $r_t>D+b_t$ and $b_t/r_t\le\eta$, and setting $b_{t+1}=cr_t$. Set $k_{i+1}=k_i+cr_T$. Repeat for at least $1/\eta$ successive candidates. Choose $N$ large enough that the final error term of (9) is at most $\eta$ for all the finitely many pairs.

Since $0\le\bar v\le1$, some candidate has
$\bar v_{D,k_{i+1}}-\bar v_{D,k_i}\le\eta$. By monotonicity in window length its difference in (9) is at most $\eta$ for every pair of this candidate. For that $k$, telescoping the $\bar e$ differences over $t$ gives at most one, so one pair has difference at most $\eta/C_k$. Substitution in (9) proves (5).

## 3. A counting test for (4)

Take $R=cr$. For each fixed cell of $\mathcal A_{j,r+D}$ suppose the pair of $S,F\bmod q^R$ determines the next $r$ draws and that $F\bmod q^{r+D}$ has at most $B_r$ possibilities given the cell and $S$. Suppose also that for every summary $S$ the probability of any individual draw list together with that summary, conditional only on the cell, is at most $w(S)$, with
$$
                      B_r\sum_S w(S)\le \theta^r
                         \quad(0<\theta<1)                       \tag{10}
$$
for all large $r$. The draws here can be the finite decisions actually used, with any auxiliary sampling randomness discarded.

Predict each successive digit of $F$ after the first $r+D$ by the most likely one given the cell, summary and preceding digits. At a predicted step the probability of an error is at most $U_h$ since $\sum p_i^2\le\max_i p_i$. For any $x\in(0,1)$ the number of strings for fixed summary and initial digits with at most $m$ errors is bounded by
$$
                   x^{-m}(1+qx)^R.
$$
Indeed the error positions and the digits at those positions suffice to reconstruct the string. This bound follows by expanding the binomial or by induction on string length, assigning weight one to the guessed digit and $x$ to each alternative. Choose rational $x>0$ with $A=\theta(1+qx)^c<1$, then a positive integer $d_0$ with $A^{d_0}<x$. At $r=md_0$ the probability of at most $m$ errors is bounded by $(A^{d_0}/x)^m$, below $1/2$ for large $m$. The expected number of errors is therefore at least $r/(2d_0)$, proving (4).

## 4. A low-cost word from a uniform source

Fix integers $L\ge2$, $A\ge L$ with
$$
       q=3^L,\qquad N_L=\binom{A-2}{L-2}>q,\qquad
                     2(6L+2)<2^{L-1}.                           \tag{11}
$$
We show that $A/L$ bounds the asymptotic worst minimum slope from above. All labels will be at most $M=\max(6,A)$.

Run the two modes of [the adaptive construction, §§1–2](CollatzCapEntropy.md) for finitely many blocks, with $D=0$ and initially $Z_0=0$. To spell out the choices, the lists $e_1,\ldots,e_L$ in regular mode are uniform among positive compositions of $A$ with last label one, with displacement $d=0$. In either mode put
$$
        a=d+\sum_{i\le L}e_i,\qquad
        B=(2^{-d}-1)/3+\sum_{i=1}^L3^{i-1}2^{-d-e_1-\cdots-e_i}.
$$
Given the public past $O_j$, let $p$ be the law of $(Z_j+B)\bmod q$ for an independent regular list. Choose regular with probability $1-\tau=1/(q\max p)$ and in that mode set $C=(Z_j+B)\bmod q$. In reserve mode draw $C$ with law $t(c)=(1/q-(1-\tau)p(c))/\tau$ independently of $Z_j$, omitting this case when $\tau=0$. For $y=(C-Z_j)\bmod q$ choose $d=0$ if $3\nmid y$ and $d=2$ otherwise. From the unit $2^d(y-(2^{-d}-1)/3)$ choose uniformly among the two legal labels in $[1,6]$ at each of $L-1$ steps. Take last label one or two to make the last step integral. This gives $B\equiv y\bmod q$ and $2^{L-1}$ equiprobable lists given $y$. Append the mode, $C,d,a$ to the public record and set $Z_{j+1}=2^a(Z_j+B-C)/q$. The record does not include the list or any sampling seeds.

Over any $r$ blocks, using local indices $i=0,\ldots,r-1$ from the start of that segment, let $s_i$ be the sum of preceding $a$'s in the segment. In (3) take the summary to be those $r$ records,
$$
   u_S=2^{s_r},\qquad F=\sum_{i<r}q^i2^{-s_i} B_i,\qquad
                     C_S=\sum_{i<r}q^i2^{-s_i} C_i.
$$
The dependence on just $r$ low digits is immediate by induction. Given $S$ the residue of $F$ modulo $q^r$ is fixed on the cell by (3). The integer $2^{s_r}F$ has absolute value bounded by a constant times $q^r2^{r(ML+2)}$. Choose $c$ with $q^c>q2^{ML+2}$. Then $S,F\bmod q^{cr}$ determine the rational $F$ for large $r$. After subtracting known displacement terms, the negative binary powers in the resulting sum have strictly increasing exponents. The last is the power of two in the reduced denominator since its coefficient is odd. Remove that term repeatedly to recover the whole list.

For a record extension the largest conditional probability of an individual list and this extension is bounded by $(1-\tau)/N_L$ for each regular digit. In reserve mode it is bounded by $\tau t(C)/2^{L-1}$ for each possible $C,d,a$. All these bounds depend only on preceding public data. Their sum over the possible record extensions is bounded by
$$
    (1-\tau) q/N_L+\tau\,2(6L+2)/2^{L-1}\le\theta<1
$$
uniformly by (11). Thus taking products gives (10) with $B_r=1$ by summing the summary tree. All the hypotheses of (5) hold.

The collision bias at the first digit in (5) therefore tends to zero in mean over the first $r$ dates. Since convolution with the regular list law cannot increase maximum deviation from uniform,
$$
            0\le\tau\le q\sqrt{W_{j,0,1}}.
$$
Thus the expected number of reserve blocks in the first $r$ is $o(r)$ by Cauchy.

Run one more block. The first $r+1$ public digits $C_j$ are each uniform conditional on the entire public past before the next mode choice. By (3) from $Z_0=0$,
$$
        Y=\sum_{j=0}^r q^j2^{-s_j}B_j
          \equiv\sum_{j=0}^r q^j2^{-s_j}C_j\bmod q^{r+1}.
$$
The right side is uniform by triangularity since $s_j$ is public before that choice. Let $n=1+rL$. Then $\rho=(1+3Y)/2\bmod3^{n+1}$ is uniform on the class two. The physical totals $T_{1+jL}=1+s_j+d_j$ and
$T_{1+jL+i}=1+s_j+d_j+e_{j,1}+\cdots+e_{j,i}$ for $1\le i<L$ furnish a legal $n$-label word $W$ there. Indeed expanding the sum gives the source series modulo $3^{n+1}$ through at least the $(n+1)$st term, so even the endpoint is a unit. The next displacement adds at most two to a terminal nominal label at most two. Thus all gaps meet the cap, and
$$
                  \mathbb E T_n\le rA+o(r).
$$
For a finite implementation all binary fractions in the ternary identities can be read by clearing powers of two. The sole distribution needed at the end is the joint law of the word and the finite root residue.

## 5. Transfer from uniform sources to every supplied root

Suppose the rule at a unit $X$ chooses legal labels $1\le e\le M$ with probabilities depending on $X\bmod3^{D+1}$ for some fixed $D\ge1$. Require each of the two legal labels among the first six to have positive probability. Other labels may have zero probability. We show the expected average label cost tends uniformly over **all** initial units to the cost computed with fresh trits at precision $D$.

Run this rule from a fixed input for finitely many steps, with public record empty and $Z_j=X_j$. Take $q=3$ in §§1–3. Over $r$ steps with preceding sums $s_i=e_1+\cdots+e_i$, the summary is only $s_r$ and
$$
        u_S=2^{s_r},\qquad F=-\sum_{i=1}^r3^{i-1}2^{-s_i},
                   \qquad C_S=0 .
$$
The next $r$ labels use just $r+D$ trits. The first $r$ digits of $F$ are fixed on the starting cell, so $B_r=3^D$ suffices. For $3^c>3\cdot2^M$ the same integer bound and terminal denominator recovery as in §4 give decoding. If $\beta<1$ is the largest individual transition probability, then $w(S)=\beta^r$ suffices, since each of at least two labels has positive probability on the finite partition. Thus $B_r\sum_S w(S)\le 3^D(Mr+1)\beta^r$ meets (10) for large $r$. Applying (5), the mean over $N$ dates of the conditional square bias of trit $D$ given the lower $D$ trits tends to zero uniformly over starting units.

Let $P$ be the finite transition matrix on unit residues modulo $3^D$ obtained by sampling the next trit uniformly, then the rule and the child residue. Let $f$ be its expected one-step label as a function of the starting residue. Write $\mu_j$ for the actual distribution on these residues and $\bar\mu$ for its time average. The mean total variation error from replacing trit $D$ by a fresh uniform trit tends to zero by (5) and Cauchy. Consequently
$$
    \|\bar\mu P-\bar\mu\|_1=o(1),\qquad
    N^{-1}\mathbb E\sum_{i=1}^N e_i=\bar\mu f+o(1).               \tag{12}
$$
For the first relation, average the errors between $\mu_jP$ and $\mu_{j+1}$ and telescope. For the second, use the uniform cost bound $M$.

The matrix $P^D$ is strictly positive. Indeed take any legal length-$D$ word using the first six labels from a lift of the initial residue. Pull back any lift of the desired terminal residue using the reverse maps $z\mapsto(1+3z)2^{-e}$ along this word. All states are units, and the new initial residue is unchanged by ternary contraction. The projected path has positive weight. Thus for any two probability vectors $\alpha,\alpha'$,
$$
     \|\alpha P^D-\alpha' P^D\|_1\le(1-\delta)\|\alpha-\alpha'\|_1
$$
for some $\delta>0$, by subtracting a common positive mass in one column. In particular **given** an invariant probability vector $\lambda$,
$$
         \|\bar\mu-\lambda\|_1
                 \le(D/\delta)\|\bar\mu P-\bar\mu\|_1=o(1).
$$
This proves the uniform cost assertion for every rule with such a vector. The vector needed below is supplied explicitly.

Take the word $W$ and residue $\rho$ from §4, and set $D=n+1$. Augment the residue with enough fresh independent uniform trits to follow the word to precision $D+1$ and append one extra label among the first six. Choose this extra label by the terminal residue modulo nine to give an output of class two modulo three. Such a label exists by the cycle of powers of two modulo nine. Given the original residue and word, the vertex after $n$ steps is uniform within its particular unit class. After this extra label the final residue modulo $3^D$ is uniform on class two, exactly as at the start. It suffices to supply the original root modulo $3^{D+n+1}$.

Average the joint distributions of the current vertex modulo $3^{D+1}$ and the chosen label over the $n+1$ steps. The starting and ending marginals modulo $3^D$ of this average agree by telescoping. Given just the current lower $D$ trits, the next trit is uniform. Indeed at position $i$ the additional trit comes from the initial trit at position $D+i$ by affine permutation, and was fresh conditional on the original word, its supplied residue and all lower trits. Mix this edge distribution with a small fraction $\zeta>0$ of the explicit distribution using a uniform unit modulo $3^{D+1}$ and choosing its two legal labels among one through six equiprobably. This second distribution is balanced as well. For each terminal unit residue modulo $3^D$ there is exactly one initial lift modulo $3^{D+1}$ for each of the six labels by affine reversal, all of equal weight.

Take as rule the resulting conditional law of the label given the current $D+1$ trits. Its balanced marginal $\lambda$ modulo $3^D$ is invariant for its fresh-trit matrix. Both required labels have positive probability, and
$$
                  \lambda f\le
              \frac{\mathbb E T_n+6}{n+1}+6\zeta.
$$
By (12), every supplied root has a word of length $N$ of cost at most $N(\lambda f+o(1))$, uniformly, since a minimum is at most an expectation. First choose $r$ large and $\zeta$ small, then $N$ sufficiently large. We have proved the following explicit implication of (11).

**Finite slope theorem.** For every pair $L,A$ satisfying (11) and every $\epsilon>0$, for all sufficiently large $N$ and every unit root, there is a legal word of length $N$ with total at most $(A/L+\epsilon)N$ and every label at most $\max(6,A)$.

For length $N$, the conclusion concerns just initial unit residues modulo $3^{N+1}$. In running a longer experiment for the proof one may take any lift to the extra precision needed. Both the final legality and the total depend only on the original finite data.

## 6. The endpoint by integer arithmetic

Integer tests suffice to determine the exact endpoint. Given integers $a>b>0$, write
$$
                 a^a\ \mathop{\gtrless}\ 3^b b^b (a-b)^{a-b}.    \tag{13}
$$
If the left side is larger, take $L=mb+2$ and $A=ma+2$ with $m$ large. Then
$$
 \binom{ma}{mb} b^{mb}(a-b)^{m(a-b)}
                  \ge a^{ma}/(ma+1)
$$
since this term is maximal in the binomial expansion, by adjacent ratios. The strict comparison raised to the power $m$ therefore gives (11) for large $m$, and $A/L<a/b$. Consequently the maximum minimum total through $N$ steps divided by $N$ is eventually below $a/b$.

Conversely, if the left side of (13) is smaller or equal, put $s=\lfloor Na/b\rfloor$ for $N\ge1$. The number of positive words of length $N$ with total at most $s$ is $\binom sN$, by recording the increasing cumulative sums. This is strictly below $3^N$. Indeed
$$
    \binom sN < (a/(a-b))^s ((a-b)/b)^N
$$
by the same binomial expansion keeping one term. Raise to the power $b$, use $sb\le Na$, and apply (13). Each word is legal at precisely two unit residues modulo $3^{N+1}$, by reversing the affine maps from the two possible terminal unit trits. The $2\cdot3^N$ starting classes therefore cannot all be covered. The maximum minimum total divided by $N$ exceeds $a/b$ for every $N$.

This gives the entire rational cut of the limit by integer comparisons. Taking logarithms only to identify this cut, its boundary is the unique $x>1$ with
$x\log x-(x-1)\log(x-1)=\log3$. In particular this proves the exact worst-source value of $\kappa$. The strict inequalities at all rational test points on opposite sides can instead serve directly as the endpoint specification.

## 7. Exact small examples

The [independent script](../checks/verify_finite_slope.py) uses rational weights. It checks (1)–(2) at $q=3,9$ and the conditional comparisons (6)–(8) on all $1{,}152$ paths from one distribution with 36 atoms. At $L=8,A=18$ the $8{,}008$ regular lists occupy just $3{,}670$ of $6{,}561$ digits when $Z=0$. The largest fiber has eight members, so the first reserve probability is $5560/6561$. The small long-run frequency of the reserve mode requires the averaging argument even in this example.

The script checks all $839{,}808$ reserve choices, then tests decoding, legality and the extra step of §5 on $3{,}600$ pairs of blocks. The table comes from direct minimization over labels, using the recurrence
$$
 m_N(x)=\min_{e\text{ legal at }x,\;e\le 4N}
   \left(e+m_{N-1}\bigl(I_e(x)\bmod 3^N\bigr)\right),\qquad m_0=0.
$$
At every unit one of the first four labels works, since the two choices of correct parity have prospective children $z,4z+1$. Thus pruning a search above $4N$ is exact. A second recurrence through $N=6$ also uses the period $2\cdot3^N$ of powers of two modulo $3^{N+1}$. The two searches agree at every starting residue through that depth.

| Steps $N$ | Largest minimum | First maximizing residue | Number of maximizers |
| ---: | ---: | ---: | ---: |
| 1 | 4 | 7 | 1 |
| 2 | 7 | 25 | 1 |
| 3 | 10 | 79 | 1 |
| 4 | 12 | 79 | 3 |
| 5 | 14 | 79 | 9 |
| 6 | 17 | 2023 | 1 |
| 7 | 19 | 565 | 3 |
| 8 | 21 | 1654 | 6 |
| 9 | 23 | 2023 | 9 |
| 10 | 25 | 9475 | 19 |

The [output](../checks/results/finite_slope.txt) illustrates finite parts of the proof. The growth of the scale choices in §2 makes the asymptotic upper argument impractical for small numerical bounds.

For a more precise lower estimate at finite lengths, see [Weaver, Theorem 3](https://rstation.ai/problems/collatz/papers/150/v2). Its logarithmic correction to the mean lower bound is beyond the counting argument of §6.

## 8. The checked proof

The [formal endpoint](../formal/Collatz/CarryUniform.lean) takes $m(n)$ to be the smallest integer $s$ with the following property. For every odd $x<2\cdot3^{n+1}$ prime to three there are arrays $y_0,\ldots,y_n$ and $e_0,\ldots,e_{n-1}$ of natural numbers satisfying
$$
  \begin{gathered}
       y_0=x,\qquad 3\nmid y_i\quad(0\le i\le n),\\
       e_i>0,\qquad 2^{e_i}y_i=3y_{i+1}+1\quad(0\le i<n),\qquad
       \sum_{i<n}e_i\le s.
  \end{gathered}
$$
There is one such odd representative of each unit class modulo $3^{n+1}$. The [word identity](../formal/Collatz/CarryWords.lean) transports legality and cost across each class. Every child in the displayed recurrence is positive and odd. The [audit](../formal/Audit.lean) restates the limit and the integer test with the arrays expanded.

For $n>0$ the checked results include **strictness** $m(n)/n>\kappa$, convergence $m(n)/n\to\kappa$ and attainment of $m(n)$ as a minimum at some odd input. Given integers $a>b>0$, some finite length admits $m(n)\le an/b$ exactly when $a^a>3^b b^b(a-b)^{a-b}$. Two applications of the integer test give
$$
   1.6417941206<\frac{111532}{67933}<\kappa<
        \frac{151357}{92190}<1.6417941209 .
$$
The proof of the limit is self-contained within the finite carry modules and Mathlib. The derivation of the full stationary entropy spectrum and the capped versions is separate.

### 8.1. Finite affine experiments

[CarryMain](../formal/Collatz/CarryMain.lean) gives a version of (5) at $D=0$. Each [stage](../formal/Collatz/CarryModel.lean) has a finite weighted space, an observed record and a hidden integer. On a segment of $r$ steps a fresh draw $a$ is made from a law determined by the record and the $r$ low digits of the integer $z$. Its summary $s$ determines the new record, the binary exponent and a shift. The next coordinate has the form
$$
                 (2^{d(s)}z+F(a)+C(s))/q^r .
$$
The exact transition is checked on points of positive mass. The [prediction test](../formal/Collatz/CarryPredict.lean) uses injectivity of the pair $(s,F)$ on the support, $2|F|<q^{cr}$, and a probability bound per draw whose sum over summaries is at most $\theta^r$. Normalizing the noise by a power of two is legitimate in every ternary residue ring.

The [continuation value](../formal/Collatz/CarryValue.lean) uses half the sum of absolute deviations from uniform as its first-digit score. The [convolution inequality](../formal/Collatz/CarryDigit.lean) uses the coefficient $2Q^4/\eta$ with this score in (2). The square norm still measures the loss under convolution. [Summation](../formal/Collatz/CarryAverage.lean) and [two finite scale selections](../formal/Collatz/CarryScale.lean) show that the time mean of the expected first-digit score tends to zero, uniformly in the allowed initial experiments.

### 8.2. Cheap words on average

For the first application the block parameters are exactly (11). On the current hidden low-digit law $p$, the [mixture](../formal/Collatz/CarryBlend.lean) chooses the regular mode with probability
$$
                 \alpha=(1+q\|p-\mathbf u\|_1)^{-1}.
$$
Each public digit receives its deficit from uniform via a reserve draw. The reserve probability is bounded by $q\|p-\mathbf u\|_1$, which has vanishing mean. The [reserve words](../formal/Collatz/CarryReserve.lean) use legal labels from one through six, including at the last step. Keep one [pending label](../formal/Collatz/CarryWitness.lean) at every block boundary. It absorbs the next displacement and provides the unit condition on the last retained vertex. With $n=kL$, $B=6L+2$ and $v_j$ the expected first-digit score, [the sum over classes](../formal/Collatz/CarryShare.lean) gives
$$
   \frac1{3^n}\sum_{i<3^n}m_n(3i+2)\le kA+2Bq\sum_{j<k}v_j .
$$
Thus the average cost per label is at most $A/L+o(1)$ at these lengths.

### 8.3. Transfer to a supplied root

The second use of the same digit lemma replaces the finite Markov argument in §5. [Enter class two](../formal/Collatz/CarryReturn.lean) with one label at most six. Write the current state as $3z+2$ and now use radix $q=3^{n+1}$. Take a minimum-cost length-$n$ word at $3(z\bmod3^n)+2$, lift it to the supplied root, then append one of two labels returning to class two, chosen by a fair bit. They have values $e$ and $e+6$, where $1\le e\le6$. The word is chosen from $z\bmod q$ and this bit. Its total is at most $m_n(3(z\bmod3^n)+2)+12$.

Over $r$ returns only the total label sum is needed as summary. The [offset decodes](../formal/Collatz/CarrySegment.lean) the word with that sum, and the different return labels distinguish the fair bits. The [segment test](../formal/Collatz/CarryRestart.lean) has at most $(4n+12)r+1$ summaries of weight $2^{-r}$, with product at most $(3/4)^r$ for $r\ge25(4n+12)$. The first-digit score now controls the mean cost of these returns from any initial $z$. For fixed $n$ the expected cost per return is at most the uniform mean minimum plus $12+o(1)$. A minimum is bounded by the expectation. Up to $n$ leftover steps at cost at most four each have vanishing average cost as $r\to\infty$. [Transfer](../formal/Collatz/CarryTransfer.lean), the [rational cut](../formal/Collatz/CarryCut.lean) and the [real limit](../formal/Collatz/CarryLimit.lean) finish the argument.

The [second checker](../checks/verify_carry_return.py) tests the mixture on three exact laws, 19,674 lifted return words and 4,096 coin histories with 79 different summary totals. It independently verifies the two rational comparisons. [Output](../checks/results/carry_return.txt)

\newpage

## 9. Typical starting classes

Write $m_n(x)$ for the minimum cost through $n$ labels. Sample $x$ uniformly among the $2\cdot3^n$ unit residues modulo $3^{n+1}$. Set $\lambda=\log\kappa-\log(\kappa-1)>0$. [Lean proves](../formal/Collatz/CarryTypical.lean), for every real $b$,
$$
 \Pr(m_n(x)\le b)\le\exp\big((b-\kappa n)\lambda\big).
$$
For negative $b$ the event is empty. For $b\ge0$ the positive words of cost at most $\lfloor b\rfloor$ number $\binom{\lfloor b\rfloor}{n}$. Each word allows exactly two source classes by the affine identity and the unit endpoint condition. For $s=\lfloor b\rfloor$, bound
$$
 \binom{s}{n}\le \kappa^n \left(\frac{\kappa}{\kappa-1}\right)^{s-n}
 =3^n e^{(s-\kappa n)\lambda}
$$
by keeping the term at $n$ of the binomial distribution with success probability $1/\kappa$. The case $n=0$ is immediate. Combining the estimate with the worst-root limit gives an exponential upper bound for the proportion with $|m_n/n-\kappa|\ge\epsilon$ for every fixed $\epsilon>0$ and all sufficiently large $n$.

More generally, take random unit representatives $x_n$ whose mass in each such residue is at most $C/(2\cdot3^n)$ for a fixed finite $C$. For each $p>1$, the probabilities of
$$
                 m_n(x_n)\le \kappa n - p\log n/\lambda
$$
are summable. Hence [almost surely](../formal/Collatz/CarryAlmost.lean) this happens only finitely often, and $m_n(x_n)/n\to\kappa$. No independence or consistency across levels is required. In particular a single Haar-random ternary unit works. The result gives no lower bound of this form at a specified integer root. Compare [rStation 229, §2](https://rstation.ai/problems/collatz/papers/229/v1) on the relation to the worst slope and [Weaver, Theorem 3](https://rstation.ai/problems/collatz/papers/150/v2) on the sharper finite correction.

At every given unit root the [path construction](CollatzLongClocks.md) realizes mean cost $\kappa$, possibly alongside paths of lower cost.
