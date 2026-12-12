# A uniform grid bound for translated Collatz labels

With $T,Q_k,A(k),F_k(r),M(k)$ as in
[The cost of translating a labelled Collatz interval](CollatzTranslationCost.md),
let $J$ be any set of allowed final odd counts. Write $A_J(k)$ and
$F_{k,J}(r)$ for the restricted counts. For every integer $r\ge0$,
$$
 0\le F_{k,J}(r)-A_J(k)\le
 \min\left\{\frac{k(k+61)}{12},\ \frac{k^2}{22}+13k\right\}.
$$
Thus $\limsup (M(k)-A(k))/k^2\le 1/22$. The first estimate is
verified in [CutGrid.lean](../formal/Collatz/CutGrid.lean) with an
exhaustive kernel check of 864 inequalities. The second uses the
[integer verifier](../checks/verify_clock_grid.py) with the complete
tables embedded. The improvement comes from using a later representative
of a label when its short continuation permits one, then comparing
nearby cut residues under doubling and tripling.

## 1. Representatives

By the shared-label identity in §1 of the translation note, or
[CutLabels.lean](../formal/Collatz/CutLabels.lean), it suffices to
count distinct labels shared by the two sides of the cut. The identity
holds on restricting the final odd count. We count all shared labels,
assuming a cut residue $r$ with $0<r<2^k$, since residue zero has no
excess.

For each such label $p$ we can find $i,q,u$ with $0\le q<i<k$,
$$
 X=X_{i,q}=r3^{q+1}/2^{i+1},\qquad 0\le u-X<1/2,\qquad
 u\equiv2\pmod 3,\qquad q>0\Longrightarrow u\not\equiv5\pmod9,
 \tag{1}
$$
$$
 p=(T^{k-i-1}u,\ q+1+Q_{k-i-1}(u)).
 \tag{2}
$$
Indeed at the first crossing in the translation note take
$i+1$ as the elapsed time and $q+1$ as the odd count. An odd step
gives residue 2 modulo 3. If there was an earlier odd step, its
successors are all units modulo 3, so this last odd step avoids
residue 5 modulo 9. All $i+1$ steps cannot be odd as then for the
initial $x<r$ we would have $u+1=(3/2)^{i+1}(x+1)\le X$.

For each $p$ take the **largest** possible $i$ satisfying (1)–(2).
We do not require this representative itself to come from an actual
crossing in the initial block. Choose one $q$ if necessary. Distinct
$p$ give distinct cells $(i,q)$ since (1) specifies at most one
integer $u$.

Fix $h\ge1$. Discard $q=0$ and $i+h\ge k$ at a cost of at most
$(h+1)k$ cells. The remaining $u$ satisfy $u\bmod9\in\{2,8\}$.
Two further tests eliminate possible representatives.

* For $1\le b\le h$ write $v=T^b u$, $p'=Q_b(u)$,
  $a=2^b v-3^{p'}u\ge0$. If $v\bmod9\in\{2,8\}$ and
  $2a+3^{p'}\le2^b$, then
  $$
   0\le v-X_{i+b,q+p'}
    =2^{-b}(a+3^{p'}(u-X))<1/2.
  $$
  Thus $(i+b,q+p',v)$ is a later representative.
* Suppose $0<y<u$, $3\nmid y$, and $T^h y=T^h u$,
  $Q_h(y)=Q_h(u)$. Then $y<X$ whereas
  $T^h y\ge 3^{Q_h(y)}2^{-h}X$. At the first crossing,
  $1\le b\le h$, take $(i+b,q+Q_b(y),T^b y)$. The crossing is
  an odd step from a unit, so (1) holds. Equation (2) follows by
  the common continuation after step $h$.

In each test the new odd count index remains strictly less than the
new time index, giving the required contradiction. It suffices to run
these tests on the least positive residue $u_0$ of $u$ modulo
$9\cdot2^h$. Adding a positive multiple $m$ of this modulus preserves
the first $h$ parity bits and adds $3^{Q_b(u_0)}2^{-b}m$ to each
$T^b u_0$, retaining both $a$ and $v\bmod 9$. In the second test
we add $m$ also to the witness $y$. We may therefore use the surviving
residues of the finite search as a necessary condition.

## 2. Comparing two grid directions

Use $\lfloor t\rfloor_-=\lceil t\rceil-1$.
For positive $m$ define residues
$$
 t_{i,q}=\lfloor 2X_{i,q}\rfloor_-\bmod m,\qquad
 j_{i,q}=\lfloor 12X_{i,q}\rfloor_-\bmod6m .
$$
At a representative the unreduced first quantity is $2u-1$. Writing
$j=j_{i,q}$, right-closed subdivision gives
$$
 t_{i,q}=\lfloor j/6\rfloor,\quad
 t_{i-1,q}=\lfloor j/3\rfloor\bmod m,\quad
 t_{i,q+1}=\lfloor j/2\rfloor\bmod m .
$$
Take nonnegative tables $U,V$ on residues modulo $m$, and $g_s$ on
residues modulo $6m$ for $0\le s\le d\le h$. Write
$G=\sum_{s=0}^d g_s$. Assume
$$
 G(j)+U(\lfloor j/3\rfloor\bmod m)+V(\lfloor j/2\rfloor\bmod m)
 \le D+U(\lfloor j/6\rfloor)+V(\lfloor j/6\rfloor)
 \tag{3}
$$
for every $j$, and that at every retained representative
$$
             \sum_{s=0}^d g_s(j_{i+s,q})\ \ge L>0 .
 \tag{4}
$$
All cells to which (4) refers satisfy $0\le q<i+s<k$. Distinct
representatives give distinct cells for each fixed $s$. If $P$ is
the number retained, we obtain
$$
 LP\le\sum_{1\le i<k}\sum_{0\le q<i}G(j_{i,q})
 \le D k(k-1)/2+(k-1)(\max U+\max V)
 \tag{5}
$$
for $k\ge1$. Indeed in each row the $V$ terms telescope in $q$,
leaving a cost at most $\max V$. The $U$ sum in row $i-1$ cancels
with the corresponding negative sum in row $i$, which has one extra
nonpositive term. Only the last positive sum requires payment.

## 3. Certificates

The Lean proof uses $m=144$, $h=3$, $d=0$, $D=1$, $L=6$.
Take $G(j)=6$ if $t=\lfloor j/6\rfloor$ satisfies
$$
 t\bmod18\in\{3,15\},\quad t\bmod72\ne15,\quad t\bmod48\ne9,
$$
and zero otherwise. The first test in §1 excludes $u\equiv8\bmod36$
by two even steps and excludes $u\equiv5\bmod24$ by an odd step then
two even steps. This proves (4). The two digit tables in the Lean file
satisfy (3) with $\max U\le4,\max V\le3$. Equation (5) and the $4k$
discard allowance give the first claim.

For the stronger estimate use $h=9$, $m=576$, $d=4$, $D=874$,
$L=11D$. Put $n=6m$. The verifier finds 420 surviving values
$w=2u_0-1$ by both tests in §1. In the second test it stores
$(T^h y,Q_h(y))$ for every earlier unit $y$, including any that did
not pass the other tests. Since $18\cdot 2^h=2^d m$, at every
retained representative
$$
 z=\lfloor 12X\rfloor_-\bmod (2^d n)
 \in\{6w,6w+1,\ldots,6w+5\},\qquad
 j_{i+s,q}=\lfloor z/2^s\rfloor\bmod n .
$$
Thus only 2520 paths in (4) need to be checked.

The table lists $U,V$ first, each on $m$ indices, then $g_s(j)$
for the 1557 pairs $(s,j)$ used in those paths, in lexicographic
order. The other entries are zero. A linear program was used to
find the data. The verifier only checks nonnegativity,
$\max U,\max V\le16D$, (3) at all 3456 indices, and (4) at all
paths, using integer arithmetic. Consequently
$$
 F_{k,J}(r)-A_J(k)
 \le 10k+\frac{k(k-1)}{22}+\frac{32(k-1)}{11}
 \le \frac{k^2}{22}+13k
$$
for $k\ge1$, with $k=0$ immediate.
