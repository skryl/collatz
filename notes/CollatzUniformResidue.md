# Every prescribed odd residue after a Collatz descent

[Count spectrum](CollatzCountSpectrum.md) (CS) · [Initial residue](CollatzTernaryResidue.md) (IR) · [Fair pairs](CollatzFairPairProof.md) · [Grid](CollatzGrid.md)

Use the shortcut map $T$ continuing through visits to 1, and let
$Q_K(n)$ count odd departures in its first $K$ steps. Put
$$
 \mathcal L_K(n)=(Q_K(n),T^K n),\quad
 \alpha=\log_2 3,\quad d=1-\alpha/2.
$$
Total variation uses the supremum over events. Let $V$ tend to
infinity through positive integers, $x=\log_2 V$, and take a horizon
$K$ with $dK/x\to\gamma\in(0,1)$. Draw $n$ uniformly among $V$
consecutive positive integers, or $V$ consecutive odd positive integers.

**Theorem 1.** Fix a finite set $S$ of odd primes and $0<\beta<\gamma$.
Uniformly in the starting point of the interval, in every $q\le V^\beta$
with all prime factors in $S$, and in **every prescribed residue**
$r$ modulo $q$,
$$
 \left\|\mathcal L(\mathcal L_K(n)\mid n\equiv r\bmod q)
         -\mathcal L(\mathcal L_K(n))\right\|_{\rm TV}=o(1).       \tag{1}
$$
In particular any invariant label has the same average up to $o(1)$
on each such progression as on the full interval. One can retain
the entire future, with its accumulated odd and ordinary clocks.

This replaces the mean over residues in IR (1) by the maximum and
removes the restriction $\log_2 q < d\log_2(V/q)$ with fixed slack
of the [earlier uniform result](CollatzProgressions.md) for powers of
three. For example $q=3^a$ may exceed any fixed power of the number
of progression terms, by taking $\beta,\gamma$ close enough to one.
The estimate uses the $p$-adic Subspace Theorem and is ineffective.
Section 4 gives a converse above the exponent $\gamma$ even for
moduli without smoothness.

## 1. Two samples and fixed projections

First use consecutive integers. Take $A$ to be the first member of
the prescribed residue class in the interval, $H$ its number of members.
Compare the two samples
$$
           U=A+qu,\qquad
      u\text{ uniform on }\{0,\ldots,H-1\}\text{ or on }[0,H).
$$
Then $H=V/q+O(1)$ and $\lfloor U\rfloor$ in the second law is within
$O(q/V)$ in total variation of the full interval law. All subsequent
estimates allow any $A\ge1$.

Fix $\beta<c<\gamma$ and put $\sigma=c-\beta$.
Use $b$ stages of depth $v=\lfloor cx/b\rfloor$, with $D=\lfloor v/d\rfloor$,
$J=3D$. Choose the fixed $b$ sufficiently large that
$$
        20J<\min(1-c,\gamma-c)x.
$$
At stage $i=0,\ldots,b$ and integer indices $p_i,t_i$ use
$$
  \lambda_i=3^{p_i}2^{-t_i},\quad U_i=\lambda_i U,\quad
  L_i=(p_i+Q_{K-t_i}(\lfloor U_i\rfloor),T^{K-t_i}\lfloor U_i\rfloor).
$$
Start with $p_0=t_0=0$. All later choices will satisfy
$$
  t_i=iv/d+O(\sqrt x),\quad p_i=iv/(2d)+O(\sqrt x),\quad
                         \lambda_i=2^{-iv+O_b(1)}.                \tag{2}
$$

Here is the single-coordinate estimate used below, at any **fixed**
indices (2), for either sampling law. On reducing $U_i$ modulo
$2^J$, either it is within $o(1)$ in total variation of a uniform
integer modulo $2^J$ plus an independent fractional part of some law,
or $U_i/2^J$ has interval discrepancy $O(2^{-2J})$ modulo one.
For continuous sampling this follows from the length
$qH\lambda_i\gg_b 2^{(1-c)x}$. For discrete sampling apply IR §2.
In detail, if $2^{t_i+J}\le H2^{-J}$, complete periods of the
odd stride $q3^{p_i}$ give the first assertion. Otherwise,
when $q\lambda_i\le 2^{-2J}$, the mesh and two ends cost
$O(2^{-3J}+2^J/(qH\lambda_i))$. In the remaining case IR (5)
gives $\|h q3^{p_i}2^{-t_i-J}\|_{\mathbb R/\mathbb Z}\ge 2^{-4J}$
for $1\le h\le 2^{2J}$. Its proof requires only the fixed prime
set, height $2^{O(x)}$, $J\asymp x$, $t_i+J>2J$ and
$q\lambda_i>2^{-2J}$. Erdős–Turán gives the claimed discrepancy.
Thus tests depending on the low $J$ bits and having $O(x^C)$
interval pieces per unit cell in the fractional part can use an
independent fractional part and fair low bits with error $o(1)$.
In the discrepancy case use the uniform fractional part.

## 2. Simultaneous comparison of all the local decisions

For **fixed** indices satisfying (2) let $F_i$ be the indicator of
an arbitrary interval for the standardized count at length $D$,
as in CS. For any $|g|\le1$ on nonnegative integers the two sampling
laws give expectations differing by $o(1)$ for
$$
        g(\lfloor U_b\rfloor)\prod_{i<b} F_i(U_i).                \tag{3}
$$
Uniformity in $g$ is essential here. It can distinguish even exact
values of the terminal label.

Take $\epsilon>0$ so small that $\epsilon bD<\sigma x/8$ and
$\epsilon<1/2$. Use CS to replace each $F_i$ by its approximant
$G_i$. In each law the expectation of $|F_i-G_i|^2$ is at most
$\delta_i^2+o(1)$ with the accuracy chosen at stage $i$. This follows
from §1 and the translated-grid assertion of CS, directly for a
uniform integer plus an independent fractional part. For interval
discrepancy, the total variation of the real function $|F_i-G_i|^2$
on $[0,2^J]$ is $O(2^J 2^{\epsilon D})$. Indeed $F_i$ is constant
on unit cells and the polynomial has bounded coefficients, bounded
frequencies, at most $O(2^{\epsilon D})$ terms and bounded
supremum norm. Integration by parts gives the same bound on the
expectation up to $o(1)$. Make the replacements successively,
choosing $\delta_i$ after fixing the supremum bounds of the earlier
polynomials. The resulting total error can be made arbitrarily
small in both laws. These choices, and all lists of patterns, are
fixed before taking the limit.

Expand the polynomials. There are $O(2^{\epsilon bD})$ terms of
bounded coefficient. Apart from constant phases the frequency in $u$
of each term is
$$
      \theta=\sum_{i<b}\sum_j
                    h_{ij}\,q\,3^{p_i+b_{ij}}2^{-t_i-a_{ij}},      \tag{4}
$$
with $a_{ij},b_{ij},h_{ij}$ from the $i$th choice of CS (2).
In particular $\prod_{h_{ij}\ne0}|h_{ij}|\le 2^{\epsilon bD}$.
For all sufficiently large $V$ we have
$$
       |\theta-l|\ge 2^{-\sigma x/2}
                         \qquad(l\in\mathbb Z,\ l\ne0).            \tag{5}
$$

To prove (5) omit all zero terms and write $a=t_i+a_{ij}$ for
each successive binary denominator exponent, in increasing order
of stages and terms within stages. Each exponent exceeds its
predecessor $a'$ (initially zero) by at least
$\log_2 |h_{ij}|+\chi x$ for some fixed $\chi>0$. This follows from
the strict gaps in CS, since $t_{i+1}-t_i=D+O(\sqrt x)$ and only
finitely many patterns occur.

If (5) failed along an infinite sequence, pass to fixed patterns
and active terms. Let $a_*$ be the greatest binary exponent and
take as integer coordinates the terms of (4) multiplied by
$2^{a_*}$ together with $l2^{a_*}$. Use the rational $S$-adic
Subspace Theorem as in [the stride estimate](CollatzStrideBound.md)
§3, at $\infty$ and all primes in $S\cup\{2,3\}$. Take coordinate
forms, replacing the last at infinity by the sum of the others
minus the last. Their product of local absolute values is at most
$$
      |\theta-l|\prod_{h_{ij}\ne0}|h_{ij}|
                  \le 2^{-3\sigma x/8}.
$$
The finite places remove all smooth factors, including the entire
power $2^{a_*}$ of the last coordinate. All heights are $2^{O(x)}$
and the last coordinate grows exponentially, so a fixed nonzero
rational relation holds on a subsequence. Clear its denominators.
The latest ordinary term present would have to absorb the binary
gap to the preceding term since its smooth multiplier $q3^{p_i+b_{ij}}$
is odd. This contradicts the gap bound even after multiplication
by the fixed integer coefficient. A relation involving only the
last coordinate is impossible too, proving (5).

The terminal test in (3) is constant on intervals in $u$ of length
$(q\lambda_b)^{-1}\gg_b 2^{\sigma x}$ up to two ends. If
$|\theta|\ge2^{-\sigma x/2}$, then (5) gives the same lower bound
on distance to every integer. The geometric sum and the corresponding
integral on each interval both have size $O(2^{\sigma x/2})$.
Their normalized contributions over all intervals are
$O_b(2^{-\sigma x/2})$, using $H\gg 2^{(1-\beta)x}$.
If $|\theta|<2^{-\sigma x/2}$, compare directly by rounding $u$
down. The phase changes by $O(2^{-\sigma x/2})$, and the terminal
factor may change on a fraction $O_b(2^{-\sigma x})$.
This second case needs no separation from zero. Summing the errors
over the expansion and then sending the approximation errors to zero
proves (3).

## 3. Recovering the entire label

At deterministic current indices define
$$
     Z_i=\frac{Q_D(\lfloor U_i\rfloor)-D/2}{d\sqrt x}.
$$
Partition a large bounded interval into bins of mesh at most $\Delta$,
discarding its exterior. At a bin with upper endpoint $e$ set
$$
   j=\lceil D/2+\sqrt x\, e+x^{.45}\rceil,\quad
   \tau_j=\lceil v+\alpha j\rceil,\qquad
       (p_{i+1},t_{i+1})=(p_i+j,t_i+\tau_j).
$$
These choices satisfy (2), since each stage changes the multiplier
by a factor in $[2^{-v-1},2^{-v}]$.
Under either sampling law the actual equality
$$
                           L_i=L_{i+1}                            \tag{6}
$$
at the chosen bin holds outside probability $O(\Delta)+o(1)$ plus
the binomial tail for the discarded exterior. We explain why the
proof of IR (7) is valid **before averaging over any residues**.

Stop at the first crossing of binary depth $v$, with count $j_0$
and time $\tau_{j_0}$. With fair low bits the crossing is by
$D+\lceil x^{3/5}\rceil$ and
$$
           j_0=D/2+\sqrt x\,Z_i+O_{\Pr}(x^{2/5}).
$$
These assertions use only the indicated initial bits by IR §4.
Outside $o(1)$ and the discarded exterior,
$0\le j-j_0\le \Delta\sqrt x+3x^{.45}$. Write
$w_l=\lfloor3^l2^{-\tau_l}U_i\rfloor$.
Given the fractional part and the stopped prefix, the actual
state and $w_{j_0}$ differ by $O(x)$ with identical odd strides
on the fresh suffix, by the record intercept. They merge with equal
counts within $D$ steps except on probability $o(1)$ by Fair pairs.
For each $l$ in the indicated range from $j_0$, compare $w_l,w_{l+1}$
at their respective charges by spending
$\tau_{l+1}-\tau_l\in\{1,2\}$ steps on the former. Revealing the
prefix through $\tau_{l+1}$ leaves odd strides with ternary exponents
differing by the charged count difference, of size at most one.
The normalized offset is bounded, so the error for merger within $D$
more steps is $O(x^{-1/2})$. As in IR this uses only the stopping
count and revealed prefixes, without conditioning on the chosen bin.
All comparisons fit within $K-t_i$ by the fixed margin $\gamma-c$.

These failure tests involve only the low $J=3D$ input bits and
the fractional part. Indeed increasing the integer by $2^J$ adds
$3^l2^{J-\tau_l}$ to $w_l$, preserving the tested parities and
giving equal endpoint increments when charges agree at a common
time. The same argument holds for the actual state. There are
$O(x)$ possible floors $w_l$ under consideration, each with at most
one breakpoint inside a fixed input cell since $3^l2^{-\tau_l}\le1$.
All failure tests therefore transfer by §1. This proves (6).

For a desired error choose the first truncation and mesh, then each
successive one so that its unconditional error bound just obtained,
multiplied by the finite number of incoming histories, is arbitrarily
small. All choices precede $V\to\infty$. A union bound gives, in
each law and to that accuracy, the expectation of any bounded test
$|f|\le1$ at $L_0$ as a finite sum over histories. Each summand
uses the product of the selected bin indicators at **deterministic**
indices along that history, multiplied by $f(L_b)$. It has precisely
form (3). Thus the two original expectations differ by $o(1)$
uniformly in $f$, proving (1) for consecutive integers.

For the odd case write $n=2a+1$. One step gives $3a+2$ and charges
one odd departure. Conditioning on $n\bmod q$ prescribes $a\bmod q$.
The two image laws before and after conditioning are uniform on the
subprogressions of one interval of $3V$ integers of strides $3$ and
$3q$ respectively. Compare each to the full interval by the result
already proved, adjoining the prime three to $S$, raising $\beta$
slightly and reducing the horizon by one. This proves Theorem 1.

## 4. A converse from the number of labels

**Theorem 2.** Keep the same sampling and horizon. Let $\Phi$ be the
standard normal distribution function. For any odd modulus $q$, even
one varying with $V$, and every nonempty class, the distance in (1) is at least
$$
       \Phi\left(\frac{\log_2 q-dK}{\alpha\sqrt K/2}\right)-o(1).   \tag{7}
$$
Thus if $\log_2 q-dK\gg x$ with positive sign the distance tends to one.
The upper and lower statements establish the sharp boundary at
fixed power exponents for smooth odd moduli. They leave a transition
region when the two exponents agree.

Under the unconditioned law write $A_j=j-\alpha Q_j(n)$. Grid with
margin $(1-\gamma)x/2$ and the fair maximal inequality give
$$
    \frac{A_K-dK}{\alpha\sqrt K/2}\Longrightarrow N(0,1),\qquad
    \Pr\{\max_{0\le j\le K}A_j>A_K+x^{1/4}\}=o(1).
$$
Indeed the grid stopping time exceeds $K$ with probability tending to
one, and the maximum of the reversed fair increments of negative
drift is tight by Hoeffding's inequality and summation. For odd
sampling use the same proof after the first step. The new start
runs over a fixed progression of stride three, so conditioning the
full interval on that progression preserves the $o(1)$ exception
for the maximum. The final count CLT there follows from Theorem 1
for modulus three, or by comparing shifts of one and two on the
first fixed positive fraction of $x$ fair bits. The extra first
step adds only a bounded depth.

The exact identity
$$
  2^{A_K}T^Kn-n=\frac12
          \sum_{\substack{0\le i<K\\T^i n\ {\rm odd}}}2^{A_{i+1}}
$$
therefore puts all the good starts giving a fixed label in an
interval of length at most $K2^{A_K+x^{1/4}}$. Put $q'=\min(q,V)$
and let $E$ be the support of the conditional law. It has at most
$2V/q'$ labels since $q$ is odd. Restricted to
$A_K\le\log_2 q'-2x^{1/4}$, those labels hence account for
unconditioned mass $O(1/q'+K2^{-x^{1/4}})+o(1)$. For $q'\to\infty$
this tends to zero. Testing $E^c$ and using the CLT gives (7),
since when $q>V$ both normal probabilities tend to one. Bounded
$q'$ is trivial, completing the uniform assertion.


## 5. First visits, even moduli and rare prefixes

Let $n$ be uniform on a positive integer interval of length $V$ with
left endpoint $A_0$. Let $R\ge1$ be an integer. Allow any test
$|g(n,l,p)|\le1$ of nonnegative integers with
$$
      g(n,l,p)=g(Tn,l+1,p+(n\bmod2))\qquad (n>R).                 \tag{8}
$$
One example is membership of the first landing record in an
arbitrary set. This records the first site in $[1,R]$, time and odd
count, allowing initial charges $l,p$ and one extra symbol for
nonarrival.

Fix $\eta>0$ and allow any modulus $q=2^r m$ with $m$ odd and
supported on the fixed prime set $S$. Suppose
$$
         q\le V^{1-\eta},\qquad qR\le (A_0+V)V^{-\eta}.
$$
Fix **any** class modulo $q$. Its first $r$ parities are fixed,
with some count $p$. For $Z$ uniform real on $[A_0,A_0+V)$ we have
uniformly in all this data and the test
$$
  \mathbb E(g(n,0,0)\mid\text{class})
            =\mathbb E\,g(\lfloor 3^p2^{-r} Z\rfloor,r,p)+o(1).  \tag{9}
$$
This includes comparison in total variation of landing records,
since subset tests use (8). For odd $q$ it gives the ordinary
unconditional reference law. In particular the starting location
can supply the necessary height even if $V/R$ is small.

First take odd $q$. In §§1–3 use total depth $\log_2 q+\eta x/4$
rounded down in equal steps, and $b$ large enough that
$20J<\eta x/4$. In §1 the discrete length and the rescaled real
length are both $\gg 2^{3\eta x/4}$ up to a fixed factor. Use
$\eta/4$ in place of $\sigma$ in §2. Except for $o(1)$ of either
sample, $U\ge(A_0+V)V^{-\eta/4}$. Thus every projected input has
size $\gg R V^{\eta/2}$ up to a fixed factor. Through the
comparisons of §3 involving at most $J$ further steps the states
remain above $R$, since one step at most halves them. Consequently
$g(\lfloor U_i\rfloor,t_i,p_i)$ agrees at every successful charged
comparison. The same expansion by fixed histories proves (9).

For general $q$ all but $o(1)$ of the class stay above $R$
through the first $r$ steps, by the same initial lower bound and
$2^r\le q$. Their $r$-step image progression, computed on the
whole class, has odd stride $M=3^p m$ in the interval with real
endpoints $3^p2^{-r}A_0$ and $3^p2^{-r}(A_0+V)$, up to $O(1)$
terms at its ends. Indeed the affine intercept is bounded by
$3^p$ after $r$ steps. Use the positive integer interval inside
these endpoints and adjoin three to $S$. Its length $V'$ equals
$3^p2^{-r}V+O(1)$, with $V'/M\asymp V/q$ and
$V'\ll V^{1+\alpha}$. Both hypotheses of the odd case hold with
a smaller fixed $\eta$, for example $\eta/4$. The possible zero
cell and endpoint changes have negligible mass. Apply that case
with $r,p$ already charged to prove (9).

In particular if $A_0=O(V)$, every fixed bounded invariant label of
natural mean $h$ has average $h+o(1)$ on every class for
$q\le V^{1-\eta}$, by taking $R=1$. This is uniform even for an
arbitrary selection of the first $r$ parity strings, of any positive
probability, jointly with any prescribed residue modulo $m$.
Indeed each comparison interval has length tending to infinity
with left endpoint at most a constant times its length. The same
statement with a lower density and a lower bound holds for
$A_0=1$, since the rescaled left endpoint is then negligible.

For a deterministic horizon one may instead retain
$\mathcal L_K(n)$ in total variation against
$(p+Q_{K-r}(Y),T^{K-r}Y)$, $Y=\lfloor3^p2^{-r}Z\rfloor$,
provided $q\le V^{1-\eta}$ and
$$
               d(K-r)\ge\log_2(3^p m)+\eta x.
$$
Apply Theorem 1 to the image interval at a time with depth midway
between $\log_2 M$ and $\min(d(K-r),\log_2 V')$, then project
forwards by determinism. The fixed margins relative to $\log_2 V'$
justify this uniformly by subsequences. This extends IR (10)
from the averaged statement to arbitrary prescribed inputs meeting
the indicated charge restriction.

## 6. Sampling several forms at once

Fix $C,\eta>0$ and finitely many forms $A_l+q_l u$ on $[0,H)$
that stay nonnegative, with real intercepts. Allow either sign
of the nonzero coefficients, requiring each $|q_l|$ to be an odd
integer supported on $S$ and at most $H^C$. Take integers $K_l$
with
$$
                 dK_l\ge\log_2|q_l|+\eta\log_2 H.
$$
Then the vector
$$
       \left(\mathcal L_{K_l}(\lfloor A_l+q_l u\rfloor)\right)_l   \tag{10}
$$
has laws within $o(1)$ in total variation under uniform integer and
uniform real sampling on $[0,H)$ as $H\to\infty$ through integers.
Here $T0=0$. There is no nonresonance requirement on the slopes.
In particular coincident forms are allowed. One can also use several
independent coordinates $u$ on the same range with affine forms
nonnegative throughout the box. Require the same hypotheses for
each nonzero coefficient in the corresponding row and omit constant
rows from the hypotheses. Change the coordinates one at a time
conditional on all the others. This is a comparison between the
two samplings, with no claim that the components are independent.

To prove it set $x=\log_2 H$ in this section, and decrease $\eta$
if necessary so that $\eta<1$. For form $l$ use total depth
$\log_2|q_l|+\eta x/2$ rounded down in a fixed large number of
equal steps as in §1, with $20J_l<\eta x/4$. Both $D_l$ and $J_l$
are comparable to $x$ with fixed bounds. At each stage the rescaled
continuous length is $\gg H^{1-\eta/2}$, so the single-coordinate
argument of §1 applies. The real intercept merely translates the
fractional part in the complete-period case. Section 3 gives the
same replacements by fixed histories, with all errors charged
marginally. At the last depth the terminal test of the vector
of floors has $O(1+H^{1-\eta/2})$ intervals of constancy.
Thus §2 suffices with $\sigma=\eta/2$ if the frequency comparison
(5) remains available for joint products.

The binary gaps need no longer hold between patterns from different
forms. Use the following stronger way of excluding nonzero integers.
Order all individual local count factors arbitrarily. A Fourier
term of such a factor has coordinates
$$
             \xi_j=h_j m_j 2^{-a_j},                              \tag{11}
$$
where $m_j$ is odd and supported on $S\cup\{3\}$, includes the
absolute stride and has size $2^{O(x)}$. Include signs in the
integer $h_j$. Here $a_j$ includes the time $t_i$ in (4).
Choose the CS budgets successively small so that for the complete
expansion
$$
 \sum_j \log_2 |h_j| < \sigma x/8,\qquad
 \sum_{j\in B}\log_2|h_j|\le\max_{j\in B}a_j-\chi x
                     \quad\text{for every nonempty subset } B,    \tag{12}
$$
omitting zero terms. Here $\chi>0$ is fixed. Indeed within one
factor the second assertion with some positive margin follows by
summing the binary gap inequalities in §2 up to the last retained
term. This works uniformly over its finite list. After each choice
make the sum of all later budgets in bits smaller than half its
margin, using $D_l\asymp x$. Applying this to the first represented
factor in $B$ gives (12). Accuracies can be fixed in the same order
to absorb previously chosen supremum norms.

Suppose along some sequence that the sum of all terms (11) lies
within $2^{-\sigma x/2}$ of a nonzero integer $L$. Pass to fixed
patterns and terms. By taking subsequences and eliminating fixed
rational relations if necessary, express that sum as
$\sum_{j\in B} c_j\xi_j$ for fixed nonzero rationals $c_j$ such that
no fixed rational dependence of the retained coordinates occurs on
an infinite subsequence. Each elimination uses one fixed relation
valid along the chosen subsequence and reduces the number of terms,
so the process ends. The empty representation is impossible.

Apply the Subspace Theorem as in §2 to these retained coordinates
and $L$ with the fixed coefficients in the real form. The product
bound is $2^{-3\sigma x/8}$ by (12). The resulting relation must
involve $L$, so after passing to a subsequence and clearing fixed
denominators it yields
$$
        h L=\sum_{j\in B'} d_j\xi_j
$$
with $h,d_j$ fixed nonzero integers and $\varnothing\ne B'\subseteq B$.
Write $a_*=\max_{j\in B'}a_j$. Use just the integer coordinates
$Y_j=2^{a_*}\xi_j$ for $j\in B'$, and this time replace **at two**
one coordinate form attaining $a_*$ by $\sum d_jY_j$. Its 2-adic
absolute value is at most $2^{-a_*}$ since $hL$ is integral.
All other forms are coordinate forms. Thus the product is bounded by
$$
                   2^{-a_*}\prod_{j\in B'} |h_j|\le 2^{-\chi x}.
$$
Indeed every odd smooth multiplier and all powers $2^{a_*-a_j}$
are removed at finite places. The replaced coordinate has
$a_*-a_j=0$. In dimension one this bound contradicts the product
formula up to a fixed factor. Otherwise the heights are at most
$2^{O(x)}$ so the Subspace Theorem forces a fixed rational dependence
along a subsequence. The heights cannot stay bounded since the
nonzero integer sum has size at least $2^{a_*}$.
This contradicts the elimination step and proves (5) for the joint
product. The bound on the total number of terms follows from the
same first budget in (12), using the upper bounds on $|h_j|$.
This proves (10).

In any subset of the rows one can instead use charged tests (8),
or keep the whole first record, provided
$$
    R_l\le H^{1-\eta}
       \quad\text{or}\quad
    \inf_{0\le u<H}(A_l+q_lu)\ge R_l |q_l| H^\eta .
$$
For the first alternative omit inputs smaller than
$|q_l|H^{1-\eta/4}$, at negligible cost in either sampling. The
height check is now just that of §5. Joint bounded tests of the
resulting records are allowed by the same proof.
