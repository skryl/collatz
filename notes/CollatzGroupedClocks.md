# Local independence of groups of translated clock tests

[Local forms](CollatzLocalForms.md) · [Count reset](CollatzCountReset.md) · [Translation powers](CollatzTranslationPowers.md) · [Affine tests](CollatzAffineTests.md)

This extends local independence from single binary labels to **arbitrary joint tests of finitely many translated starts**. The shifts and the tests may be selected after seeing the interval. The comparison also permits varying integer slopes. We give a boundary example for the power of two dividing a slope.

## 1. Statement

Use the shortcut map $T$, its odd count $q_e(n)$ in $e$ steps, $x=\log_2 X$, $\alpha=\log_2 3$ and $d=1-\alpha/2$. Let $H$ be an integer with
$$
        \log H/\log X\to\lambda\in(0,1),\qquad
        R=\lfloor X^{1-\lambda-\epsilon}\rfloor,
               \quad 0<\epsilon<1-\lambda .
$$
A record is a triple $(n,l,q)$ of nonnegative integers. A test may use the records of a fixed finite list of starts and take values of modulus at most one. It must be unchanged by replacing **any one** record with $n>R$ by
$$
                   (Tn,l+1,q+(n\bmod 2)).
$$
For instance one may stop at first entrance into $[1,R]$, and use the exact landing sites, elapsed shortcut steps and odd counts in any joint way, assigning a separate symbol to a path that never enters. One may also compare clocks of first visits to one, including exact ties. On an initial list $(n_j)_j$ the notation $G((n_j)_j)$ uses all initial costs zero.

Take a fixed finite number of groups $i$, each with a fixed finite number of sites $j$. Let the integer anchors $a_{ij}\in[cX,CX]$ be jointly random with any law satisfying

$$
              \sup_s\Pr(a_{ij}\in[s,s+H))\ll H/X                   \tag{1}
$$
in each marginal, with fixed $0<c<C$. They may coincide. Take $\mathbf n$ independently uniform on $HB\cap\mathbb Z^r$ for a fixed bounded Jordan measurable $B\subset\mathbb R^r$ of positive volume. For each group choose a test $G_i$ and a nonzero integer linear form $A_i$ on $\mathbb Z^r$. Require
$$
 \begin{gathered}
 A_i\ne s A_{i'}\quad(s\in2^{\mathbb Z}3^{\mathbb Z},\ i\ne i'),\qquad
       L_i=\|A_i\|_\infty\le X^{o(1)},\\
  e_i=\min_\nu\nu_2(A_{i,\nu}),\qquad
       |b_i|\le C' L_i H,\qquad
       \left|q_{e_i}(a_{ij}+b_i)-e_i/2\right|=o(\sqrt x).
                                                                    \end{gathered}                                                       \tag{2}
$$
Here $A_{i,\nu}$ are the coefficients, $\nu_2(0)=\infty$, and the shift $b_i$ is a single integer for each group. The last condition is automatic for $e_i=o(\sqrt x)$, in particular for fixed forms. It is the imbalance on the initial parities fixed throughout the group sample.

**Theorem.** Define
$$
    Z_i(\mathbf n)=G_i\big((a_{ij}+b_i+A_i(\mathbf n))_j\big),
    \qquad \mu_i=\frac1H\sum_{0\le t<H}G_i\big((a_{ij}+t)_j\big).
$$

Then
$$
        \mathbb E_{\mathbf a}\sup_{G,A,b}
          \left|\mathbb E_{\mathbf n}\prod_i Z_i(\mathbf n)
                                      -\prod_i\mu_i\right|\to0 .     \tag{3}
$$
The supremum uses any given bounds in (2), i.e. $L_i\le X^{\delta_X}$ and imbalance at most $\delta_X\sqrt x$ for any sequence $\delta_X\downarrow0$. If there are no admissible choices use zero. All the data inside the supremum can thus depend on the anchors, before sampling $\mathbf n$. One can also move the anchors individually by any $O(H)$ shifts in both $Z_i$ and $\mu_i$, chosen under the supremum. Indeed the resulting anchors still satisfy (1) by covering the enlarged intervals. To justify this reduction, and throughout the proof, one can select choices within $X^{-1}$ of the supremum on each point of the finite anchor space and introduce a zero test on any empty cases.

For example take a single common anchor $M$ uniform in $[X,2X)$ and arbitrary sites $M+D_{ij}$ with $|D_{ij}|\le C'H$. Take $r=1$, $0\le n<H$, and slopes $1,-1$. This gives independence in the sense of (3) between two complete translated lists moving in opposite directions. One list may instead be based at $3X-M$, giving a local statement for summands with fixed sum $3X$. It applies to any events in the two lists simultaneously, including all choices of exact entry records. The conclusion for record sets is a supremum over product events, with no assertion of total variation on a growing product alphabet.

## 2. Empirical counts with several slopes

We will use [Count reset](CollatzCountReset.md), CR, in the following form, with its inputs RP ([Rotation profile](CollatzRotationProfile.md)) and FP ([Fair pairs](CollatzFairPairProof.md)). Keep its $x,v,T_*=\lfloor v/d\rfloor$, $U$ uniform real on an interval of length at least $2^{T_*+cx}$ for some $c>0$, and $z$ uniform real on $[0,L]$, $\log_2 L=v+o(x)$. The input at a site is now

$$
    X_{ij}=\left\lfloor3^{J_{ij}}2^{-p_{ij}}
                \big(a_i(U+z)+D_{ij}\big)\right\rfloor .           \tag{4}
$$
Here $a_i$ is a **slope** in this section only. It is odd, nonzero of either sign, with $|a_i|=2^{o(x)}$ and ratios outside $2^{\mathbb Z}3^{\mathbb Z}$ between groups. The real $D_{ij}$ are arbitrary. Assume
$$
    J_{ij},p_{ij}\ge0\text{ integers},\quad J_{ij}=O(\sqrt x),
    \qquad p_{ij}=o(x).
$$
Set
$$
  Y_{ij}=\frac{J_{ij}}{\sqrt x}
                   +\frac{q_{T_*}(X_{ij})-T_*/2}{d\sqrt x}.
$$
For rectangles $I_i$ in the respective group coordinates,
$$
       \mathbb E_U\left|\Pr_z\{\forall i,\ Y_i\in I_i\}
                       -\prod_i\Pr_{U,z}(Y_i\in I_i)\right|^2=o(1).
                                                                    \tag{5}
$$
Here uniformity throughout means the conclusion along every sequence meeting the stated bounds.

Use the two-copy proof of CR, regarding each group in each copy as a separate list. Here are the details of the changes.

**Conditional expectation within a list.** At common date $t\ge p_*=\max p_{ij}$ the charge is
$$
  K_{ij}=J_{ij}+q_{t-p_{ij}}(X_{ij}),\qquad
  B_{ij}=\frac{K_{ij}-t/2+(p_{ij}-\alpha J_{ij})/2}{d\sqrt x}.
$$
The deterministic adjustment cancels the mean delay exactly. Start interpolation at $t_0=\lceil x^{3/4}+\sqrt{x p_*}\rceil=o(x)$, so all delays and deterministic adjustments are $o(t_0)$. The initial normalized positions are $J_{ij}/\sqrt x+o_{L^2}(1)$ and the terminal ones are $Y_{ij}+o_{L^2}(1)$ by the marginal binomial estimates. In CR §3 use these adjusted coordinates in the test and throughout the deterministic functions, separately for each list. The remaining suffix has common odd multiplier $a_i$, which can be absorbed into its Haar law. In CR §3.2 the common real part before approximation is $a_i$ times the low part plus the shift as in (4), and is removed by exactly the same binary translation. The affine errors still come only from applying the shortcut steps to an initially rounded real value. The spread of the raw charges can be $o(x)$ rather than $O(\sqrt x\log x)$. This suffices since the expected discrepancy in CR (3) after resetting the common low digits is then $o(\sqrt x)$. The time estimate uses the same observation at a starting state in a fixed compact set of adjusted coordinates. The spatial Lipschitz estimate is unchanged. Thus along a joint convergent subsequence every list has its own bounded deterministic limiting function of time and that list's count vector, uniformly Lipschitz in space, representing the limiting conditional martingale for any bounded Lipschitz terminal test.

**Different lists.** The cross-copy sign bound CR (9) persists. At fixed $U$, each shifted integer is supported on an interval of length $2^{v+o(x)}$ with atom bound by a constant times the reciprocal of that length. In RP §2.2 omit $o(x)$ additional final dates to absorb the $o(x)$ log-length errors and delays. Explicitly, with $\delta_x$ the largest absolute deviation of any binary log-length from $v$, discard at most $C_d(1+\delta_x+p_*+x^{3/4})$ dates at each end. The crossing estimates in that proof then apply to the remaining blocks of length $\lfloor x^{3/4}\rfloor$, at their actual individual dates.

Between two groups in one copy apply the proportional-row estimate of [Affine tests](CollatzAffineTests.md), AT §3. To avoid needing bounded ratios of the real derivatives, first reveal through date $p_*$, conditioning on those bits, shifts and fractional parts. Then the current states on the common suffix $V$ are exactly
$$
                       3^{K_{ij}(p_*)} a_i V+c_{ij}
$$
with fixed integers $c_{ij}$. Apply AT with these states as initial states. This removes the floor errors entirely. We detail why no dependence on the $c_{ij}$ enters.

For a pair with suffix coefficients $M,N$ at a given date divide by their positive gcd, obtaining $M',N'$ with $|N'|\ge|M'|$ after reordering. The coefficients are the original signed odd slopes multiplied by powers of three with current charged exponents. The small reduced coefficients $|N'|<2^{2\eta\sqrt x}$ have expected occupation $O(\eta x+\sqrt x)$ by the first part of AT §3, valid for any initial charges because the signed ratio cannot equal a power of three.

On the high probability count and affine bounds as there, $\log_2|N'|=o(x)$. After omitting an initial deterministic $o(x)$ dates we have $2^{t-p_*}\ge |N'|$. At fixed counts, $M'$ times the second state minus $N'$ times the first is
$$
                  C_*+M'F_2-N'F_1 ,
$$
where $C_*$ is determined by the conditioned data and the counts, and $F_1,F_2$ are the affine intercepts on the $t-p_*$ suffix steps. Prescribing this integer restricts $F_1$ to width $O(x^{10}|M'/N'|)$. It fixes $2^{t-p_*}F_1$ modulo $|M'|$ by coprimality and the fact that the initial first state times three to the power of its additional odd count has fixed residue modulo $|M'|$. This last fact follows directly from the displayed common suffix coefficients. Thus the conditional cost of prescribing this integer and the counts with prefix bounds is $O(x^{10}/|N'|)$ by distinct intercepts and the uniform first parity word. From here the rest of AT §3 applies without changes. For $|N'|\ge2^{\eta\sqrt x}$ it gives the paired next-word estimate on blocks of length $\lfloor\eta\sqrt x/4\rfloor$. The small-coefficient blocks are controlled by the preceding occupation bound with twice the cutoff in the exponent. Letting $\eta\downarrow0$ proves vanishing normalized cross brackets. This applies uniformly to all partial sums by allowing one incomplete block.

**Products.** Thus in any subsequential limit the count vectors of different lists have zero mutual brackets. The argument of CR §4.2 gives zero mutual brackets for their conditional martingales too. Indeed in the proof there integrate from $s_1$ to $s_2-\delta$ and insert any bounded random multiplier measurable by date $s_1$. Frozen increments in the two lists remain conditionally independent after centering, and all error bounds still tend to zero.

The resulting identity says that the product of these two martingales is a martingale, giving the assertion on brackets. By the continuous product formula any product over distinct lists is then a martingale, since all factors are bounded. Its initial value is deterministic. The terminal joint test expectation therefore factors across lists in every subsequential limit. Apply this with one and with two copies, approximating rectangles by the continuous normal marginals, to obtain (5).

## 3. Projecting along a single direction

Choose an integer vector $\mathbf v$ such that, with $W=\|\mathbf v\|_\infty$ and $\lambda_i=A_i(\mathbf v)$,
$$
   1\le W\le X^{o(1)},\qquad |\lambda_i|\asymp L_i W,\qquad
   \nu_2(\lambda_i)\le e_i+C_0,\qquad
    \lambda_i/\lambda_{i'}\notin 2^{\mathbb Z}3^{\mathbb Z}\quad(i\ne i').
                                                                    \tag{6}
$$
All implied constants may depend on the number of groups and the dimension. For every nonproportional pair take a separate prime $p>3$ preserving rank two, prescribing the two values $0,1$ modulo $p$ as in [Local forms](CollatzLocalForms.md) §3. The primes can be chosen of size $X^{o(1)}$, since they need only exceed the sizes of finitely many nonzero minors and one another, using Bertrand's postulate. Proportional pairs satisfy the last condition automatically for nonzero values. Modulo a sufficiently large fixed $2^{C_0+1}$ avoid all zeros of the rows $2^{-e_i}A_i$, by the union bound since each has some odd coefficient. Combine the congruences, with total modulus $Q=X^{o(1)}$. Within this coset use a box $[0,C_1 Q]^r$ for large fixed integer $C_1$. Avoid the slabs $|A_i(\mathbf v)|\le c_1 L_i C_1 Q$ with small fixed $c_1>0$.

In the direction of a largest coefficient the excluded fraction in the box is $O(c_1+1/C_1)$ per row, so such a choice exists and satisfies (6).

Take $t$ uniform real on $[0,L_0]$, $L_0=\lfloor\eta H/W\rfloor$, for fixed $0<\eta<1$. Replacing $\mathbf n$ by $\mathbf n+\lfloor t\rfloor\mathbf v$ in (3) costs $o(1)+\omega_B(\eta)$ with $\omega_B(\eta)\to0$ as $\eta\downarrow0$, by the boundary argument of Local forms §3. We first work at every fixed $\mathbf n$ and fixed admissible data, with
$$
              z_{ij}=a_{ij}+b_i+A_i(\mathbf n).
$$

### 3.1. Taking continuous arguments

We may replace $z_{ij}+\lambda_i\lfloor t\rfloor$ by $\lfloor z_{ij}+\lambda_i t\rfloor$ with error $o(1)$ in mean in all tests. Indeed for $e=\nu_2(\lambda_i)$ the first $e$ parities on the original progression are fixed with count $e/2+o(\sqrt x)$ by (2) and (6). On the real interval the second input has a uniform residue modulo $2^e$ up to an exponentially small endpoint error, so its count also has this form in probability. Given the fractional part of $t$, both $e$-step prefixes are fixed. On the remaining integer variable the states have odd strides
$$
                   (\lambda_i/2^e)3^{q_e}
$$
with the respective counts, and an affine offset after ordering charges of size $2^{o(x)}$. The latter follows by cancellation of $z_{ij}$, the original displacement of size $O(|\lambda_i|)$ and the deterministic intercept bound $3^e$.

A burn of $o(x)$ bits as in [Fair pairs](CollatzFairPairProof.md) §3 gives bounded normalized square-root offset moment and an expected charge gap, conditional on the fractional part, at most the initial absolute gap plus $o(\sqrt x)$ by the second moment of the signed gap increment. Apply the pair estimate for $\lfloor\min(\lambda,\epsilon)x/8\rfloor$ further steps. The chance of failure to merge with equal charges is $o(1)$ on average, using boundedness by one when the initial gap is atypical. The fair bits are available by complete periods in $\lfloor t\rfloor$, and all intermediate states exceed $R$ by the bound $T(n)\ge n/2$. This proves the replacement. The same argument covers the unit slope for the means $\mu_i$.

### 3.2. Common transition probabilities for each group

Use the projection and bin notation of [Translation powers](CollatzTranslationPowers.md), TP §§2 and 6.1. Fix $0<\tau<\lambda$, split the total depth $\lfloor\tau x\rfloor$ into $s$ steps of limiting size $\tau x/s$ each, with individual depth $v$ satisfying $v/d<\min(\lambda-\tau,\epsilon)x/20$. At cumulative depth $V$ and individual nonnegative indices $j'_{ij}$ with
$$
                  w_{ij}=(j'_{ij}-V/(2d))/\sqrt x
$$
in a fixed compact range, use
$$
  P(V,j')=V+\lfloor\alpha j'\rfloor,\qquad b(V,j')=3^{j'}2^{-P(V,j')}.
$$
The records in $G_i$ are now
$$
   \big(\lfloor b(V,j'_{ij})(z_{ij}+\lambda_i t)\rfloor,
                         P(V,j'_{ij}),j'_{ij}\big).                \tag{7}
$$
The initial indices are zero. For the separate calculation of $\mu_i$ use the same formula with $z_{ij}=a_{ij}$ and $\lambda_i=1$, taking $t$ uniform on $[0,H]$.

Over one step record on every site the bin of
$$
           w_{ij}+\frac{q_{T_*}-T_*/2}{d\sqrt x},
                \qquad T_*=\lfloor v/d\rfloor ,
$$
where the additional odd count starts at the integer in (7). Introduce a common shift $t\mapsto t+\zeta$ with $\zeta$ uniform on
$$
            [0,\ 2^{V+v-(\log x)^2}/\max_i|\lambda_i|].
$$
This shifts the interval law by $o(1)$ in total variation and moves the real arguments at the next depth by $O(2^{-(\log x)^2})$.

Equation (5) applies to these bins. Indeed put $J=\min_{ij}j'_{ij}$ and $p=\max_i \nu_2(\lambda_i)$. Take
$$
   U=2^p b(V,J)t,\qquad z=2^p b(V,J)\zeta .
$$
Use in (4)
$$
   J_{ij}=j'_{ij}-J,\quad
   p_{ij}=P(V,j'_{ij})-P(V,J)+p-\nu_2(\lambda_i),\quad
   a_i=2^{-\nu_2(\lambda_i)}\lambda_i,\quad
   D_{ij}=2^{p-\nu_2(\lambda_i)}b(V,J)z_{ij}.
$$
Here $a_i$ denotes the odd slope only as in §2. These choices reproduce (7). The interval length for $U$ is at least $2^{(\lambda-\tau)x+o(x)}$ and the auxiliary length has binary logarithm $v+o(x)$. All delays are $o(x)$. The deterministic displacement $(J-V/(2d))/\sqrt x$ is restored in the bins.

For each group we may use the **same** bin law as in the separate calculation of $\mu_i$, uniformly in $\mathbf n$. To see this, consider all sites in (7) as functions of $y=b(V,J_i)t'$ where $J_i=\min_j j'_{ij}$ and $t'=b_i+A_i(\mathbf n)+\lambda_i(t+\zeta)$. Given $\zeta$ the variable $y$ is uniform on an interval of length $\gg_\eta H 2^{-V}$. After substituting $z_{ij}+\lambda_i(t+\zeta)=a_{ij}+t'$, the bin events are periodic in $y$ with common period
$$
            2^{T_*+\max_j(P(V,j'_{ij})-P(V,J_i))}.
$$
Indeed a full period changes the input integers by multiples of $2^{T_*}$. Use the uniform probability on this period as transition law $K_i$, including all tail outcomes. This changes either experiment by $o(1)$ by the length margin. The law may depend on the anchors within the group, but uses no indices outside it. Each one-site marginal before truncation has the binomial count law exactly, by taking complete periods of that coordinate.

### 3.3. Iterating the projection

By TP §2.2, update each index to
$$
        \left\lceil(V+v)/(2d)+\sqrt x\,w+x^{.45}\right\rceil
$$
for upper bin endpoint $w$. Use bins of width at most $\delta$ in $[-(r'+1)B_0,(r'+1)B_0]$ after step $r'+1$, with $0<\delta<1$, $B_0>3$. Kill the product if any coordinate leaves the bins. The transition probabilities now factor as the $K_i$ up to negligible error. More explicitly the integral of the product equals the sum over bin vectors of the product transition probabilities times the **unconditioned** integral of the updated product, with error per step

$$
       O_{\tau,s,\lambda,\epsilon}\big(\delta+
              \Pr(|Z|>B_0-2)\big)+o(1),\qquad
                  Z\sim N(0,\tau/(4d^3s)).
                                                                    \tag{8}
$$
The constant may depend also on the fixed list sizes. Indeed the real argument at each site of (7) has length range $\gg_\eta H2^{-V}$, greater than the needed binary periods by the margin of TP §6.1. Its absolute size is comparable to $2^{x-V}$. These are all the marginal hypotheses in TP for its crossing and adjacent comparisons and for freezing after the shift. A successful comparison identifies **exact** final records after additional steps with all intermediate inputs above $R$, so it works also for a joint test on any fixed list. Take the finite union of failures before restricting to bin vectors. At fixed bin vector freeze the lower arguments, then use (5) and the common group laws above to remove that bin condition. There are only finitely many such vectors for a fixed mesh. This proves (8).

Iterate for the $s$ steps, paying the sum of the errors. The terminal weight factors into independent subprobabilities on group histories, the same for the joint calculation and for the product of separate group calculations. In each group the weights are independent of the sampled $\mathbf n,t$ and may depend on the anchors. The last-bin marginal at an individual site, after killing, is dominated by a scalar subprobability $\pi$ independent of all anchor data. This is the scalar binomial transition at each stage, killing a path only when this site leaves its mesh. The assertion follows by the exact one-site marginal property and summation as in TP §6.1.

## 4. Comparing the terminal locations

To compare the two experiments use the same group histories. At the last depth replace $z_{ij}+\lambda_i t$ by $a_{ij}+t_i'$ with independent uniform real $t_i'\in[0,H]$ for each group, using the same $t_i'$ for all its sites. Since the weights factor, this gives the desired product of separate projected expressions. We justify the total cost, allowing adaptive choices of widths through $L_i$.

Fix one site and last bin. Set $V=\lfloor\tau x\rfloor$, $Y=x-V$, $L=H2^{-V}$ and $b=b(V,j'_{ij})$. The resulting pair of integers is
$$
      n=\lfloor b(a_{ij}+t_i')\rfloor,\qquad
      n+u=\lfloor b(z_{ij}+\lambda_i t)\rfloor .
$$
The first has atom bound $O(2^{-Y})$ on $O(2^Y)$ integers by (1). Given all the anchor data, $\mathbf n$ and $t_i'$, the signed difference $u$ lies in $|u|\le C_2 L_i L$ with atom bound $O_\eta(1/(L_i L))$ by (6) and the range of $t$. This upper bound on $|u|$ includes both the chosen shift and the fixed displacement $A_i(\mathbf n)$.

Color an integer $n$ by the exact pair
$$
  C_*(n)=\big(T^a n,q_a(n)\big),\qquad a=\lfloor \epsilon x/4\rfloor .
$$
Different colors are the only possible source of error at this site since the last-bin charges and elapsed times agree and all intermediate inputs exceed $R$. We claim that, even if $L_i$ varies with the data, the probability of different colors tends to zero in the successive limits $X\to\infty$, $\tau\uparrow\lambda$ at fixed $\eta$. The estimate will be uniform in the bin.

Let $D=\lceil(1+C_2)x X^{\delta_X}L\rceil=2^{(\lambda-\tau)x+o(x)}$. On a fixed enlarged range containing the relevant integers and their shifts by $2D$, of length $O(2^Y)$ and lying at scale $2^Y$, put
$$
       E(n)=\frac1{2D+1}\sum_{|j|\le D}
                  {\bf1}_{\{C_*(n)\ne C_*(n+j)\}},
$$
and extend $E$ by zero outside that range. By the equal-slope pair estimate of FP §3, as in TP §6.2,

$$
    2^{-Y}\sum_n E(n)
      \ll \sqrt{\frac{1+\log(1+D)}{\epsilon x}}+o(1).                \tag{9}
$$
Indeed use the bound for each fixed $j$, discarding at most two incomplete periods modulo $2^a$. In particular this estimate is independent of the adaptive choices and the terminal bin.

For $|u|\le D/x$, using a uniform reference integer in $[n-D,n+D]$ and then translating that reference law by $u$ gives
$$
      {\bf1}_{\{C_*(n)\ne C_*(n+u)\}}
                      \le E(n)+E(n+u)+O(1/x).
$$
Given the data as above, the conditional average of $E(n+u)$ over $t$ is at most $C_\eta\mathcal M E(n)$ for the centered discrete Hardy–Littlewood maximal operator on $\mathbb Z$. By its $\ell^2$ maximal inequality, Cauchy–Schwarz and the atom bound for $n$,
$$
       \mathbb E\,\mathcal M E(n)
            \ll \left(2^{-Y}\sum_n E(n)^2\right)^{1/2}.
$$
Since $0\le E\le1$, (9) proves the claim.

When summing over histories, bound the total error by twice the sum over sites of the color discrepancy indicators. At each site apply the last-bin domination by $\pi$ before averaging the data, as in TP §6.2. This charges the fixed-bin probability bound only once per site. After $X\to\infty$ refine the mesh and take $B_0\to\infty$ to remove (8) at fixed $\tau$. Let $\tau\uparrow\lambda$ to remove (9) and its maximal error. Finally let $\eta\downarrow0$ to remove the boundary loss. This proves (3).

## 5. A uniform example and a sharp obstruction

For a uniform anchor $M$ in $[X,2X)$ and any fixed list length $m$, write
$$
       F(n)=G\big((M+D_j+n)_{j=1}^m\big),\qquad
          F_0(n)=F(n)-H^{-1}\sum_{l<H} F(l)
$$
using any test as above, with $|D_j|\le C'H$. For every fixed integer $k>0$,
$$
 \begin{aligned}
     \mathbb E_M\sup_{G,\mathbf D}\|F_0\|_{U^k[0,H)}^{2^k}
                    &\longrightarrow0,\\
     \mathbb E_M\sup_{G,\mathbf D}
        \sup_{\substack{\psi\ {\rm multiplicative}\\|\psi|\le1}}
        \left|\frac1H\sum_{1\le n<H}F_0(n)\psi(n)\right|
                    &\longrightarrow0 .
 \end{aligned}
$$
Use the normalization of [Local forms](CollatzLocalForms.md) §5. For the first line take the cube polytope there, with one group for each vertex and the fixed nonproportional vertex forms. For each group use $G$ minus its local mean, divided by two, with conjugation for odd vertices. This is an admissible test and the separate means in (3) vanish. For the second line take finitely many distinct primes larger than three. Every off-diagonal pair of forms $pn,qn$ now satisfies (2). The same centered test argument gives $o(1)$ in expected supremum for each normalized off-diagonal inner product on $0<n<H/\max(p,q)$. The Kátai argument of Local forms §5 gives the result, since for a fixed set of primes the finitely many off-diagonal errors can be bounded by their separate suprema before averaging $M$. In particular the choices of the shifts and the clock tests here need not be made in advance.

The square-root scale in (2) cannot in general be included. Let $X=2^x$ with $x$ integral, $e=\lfloor c_0\sqrt x\rfloor$, $c_0>0$, and $H=2^{\lfloor\lambda x\rfloor}$. Use a single site, $a=2^e U$ with $U$ uniform on $[2^{x-e},2^{x-e+1})\cap\mathbb Z$, the form $2^e n$ for $0\le n<H$ and shift zero. This anchor meets (1). Take the test of reaching one by odd budget $\lfloor x/(2d)\rfloor$. On the original progression the first $e$ steps are even. The remaining start is $U+n$, uniform on the shorter octave up to $o(1)$ in total variation. The odd budget is unchanged. On the comparison side $a+t$ for $0\le t<H$ is uniform on the original octave up to $o(1)$ in total variation, by the uniform residue of $t$ modulo $2^e$ and negligible end error. Hence the [single-start law](CollatzGaussianClocks.md) gives the two limiting means
$$
         h\,\Phi(c_0\sqrt d),\qquad h/2 ,
$$
where $h>0$ is the mean of the basin of one and $\Phi$ the standard normal distribution function. Indeed the odd standard deviation per square root of rank is $1/(2d^{3/2})$, and restricting the single-start law to octaves follows by subtracting two prefixes. The two limits differ. Thus subpower size of coefficients alone does not permit comparison to the unconditioned local clock mean.
