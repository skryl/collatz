# Long runs of clean counts at every bit length

[Plan 022](../plans/022-counting-exceptional-residuals.md) · [Residual endpoints](CollatzResidualEndpoints.md) · [Lean](../formal/Collatz/CutTailGaps.lean) · [Exact constants](../checks/results/residual_bounds.txt)

**Update.** The [larger initial segment](CollatzFirstDrops.md) raises 735 to $1\,505\,389$. Using the same verified range, the [reflected walk](CollatzResidualWalk.md) gives $28\,397\,374$ in Lean. A [paper argument with separate integer checks](CollatzResidualSurvival.md) gives $128\,465\,352\,894$.

For fixed $A$, arbitrarily far out there are **735 consecutive relative odd counts** for which only two endpoints are possible at every cut depth $1\le a\le A$ and every bit length $k$. Lean verifies this statement with all inputs, as well as the criterion obtained by replacing 735 by an arbitrary length. That generalization is equivalent to the Collatz conjecture.

## 1. Which counts are clean?

Write $T$ for the shortcut map and $Q_k(n)$ for the number of odd inputs among the first $k$ steps. Split $0\le n<2^k$ at $r=\lceil 2^k/3^a\rceil$. A label $(y,q)$ is shared if it occurs as $(T^kn,Q_k(n))$ on both $n<r$ and $n\ge r$. For $q=a+u$ with $u\ge0$, every shared label has $y=3^u+w$ for a positive integer $w$ by the [residual theorem](CollatzResidualEndpoints.md).

A relative count $u$ is **clean through depth $A$** if every such $w$ is 1 or 2, for every $1\le a\le A$ and $k\ge0$. This allows absence of shared labels. Both permitted residuals actually occur in [explicit families](../formal/Collatz/CutExamples.lean). Varying $a$ here also varies the absolute count $a+u$.

For integers $A\ge1$ and $U\ge0$ count distinct pairs
$$
 N(A,U)=\#\{(u,w):0\le u\le U,\ w>2,\,
     (3^u+w,a+u)\text{ shared for some }1\le a\le A,\ k\ge0\}.
$$
This bounds the number of unclean $u$ from above. The union over $k$ is infinite in principle.

## 2. A finite estimate

Assume all positive starts below an integer $M\ge1$ reach 1. Write $\tau(x)$ for the first shortcut time at 1, $C_M=\sum_{1\le x<M}\tau(x)$ and $T_*=\max_{1\le x<8194}\tau(x)$. The [small-range proof](../formal/Collatz/PhaseFloor.lean) ensures the latter exists regardless of $M$. Direct calculation gives $C_{8194}=452082$ and $T_*=165$. The [counting theorem](../formal/Collatz/CutTailCount.lean) gives
$$
 \boxed{N(A,U)\le C_M+
 \left(\left\lceil\frac{233U}{147}\right\rceil+A+T_*+2\cdot3^{A-1}\right)
                 \frac{225}{32M+44}.}                              \tag{1}
$$

Here is the proof, with the intermediate estimates detailed in [the inverse-offset argument](CollatzResidualBounds.md), §§1–3.

1. Stop the left witness just after its $a$th odd step. If $j$ steps remain, its state is $Y=2^j+z$ with $0<z<(3/2)^a-1$. Lifting by $2^j$ gives $u=Q_j(z)$ and $w=T^jz$. Thus a fixed $(z,j)$ accounts for at most one pair across the entire union. For $z<M$ we must have $j<\tau(z)$ since $w>2$, giving $C_M$.
2. For all remaining $z$, the [time bound](../formal/Collatz/CutTailClock.lean) is $j<H=\lceil233U/147\rceil+A+T_*$. Indeed each of the first $(j-T_*)_+$ inputs is at least 8194 or $w$ would already be in the cycle. On these steps $T(x)\le (3+1/8192)x/2$ on odd inputs and $T(x)=x/2$ otherwise. Use $(3+1/8192)^{147}<2^{233}$, $z<2^A$ and positivity at the end.
3. The left inequality forces an inverse offset exceeding $z$ at $Y$, starting with inverse exponent one. This is [proved from the forward path](../formal/Collatz/CutTailPath.lean). The fraction of roots modulo $3^a$ where any inverse word of at most $a$ odd steps has offset above $x\ge0$ is at most $\min(2/3,150/(4x+9)^2)$. The proof uses the [scalar inequality](../formal/Collatz/CutTailScalar.lean) and [induction on root sets](../formal/Collatz/CutTailRoots.lean). For each qualifying root take one witness. Since the root set is finite, only finitely many exponents are needed at each induction step.
4. Allowing all depths up to $A$ at once, the [period estimate](../formal/Collatz/CutTailPeriod.lean) bounds the fraction of eligible $j$ in a full period $P=2\cdot3^{A-1}$ by $675/(8z+23)^2$. This uses the mandatory first exponent and the fact that $2^j$ enumerates the units modulo $3^A$. No $j$ qualifies for $z\equiv2\bmod3$. Rounding up to full periods costs at most $H+P$ times each fraction. Summing over consecutive triples starting at $M$ gives (1).

The Lean statements use `A+1` for the upper depth, so the exponent in their period is `A`. They require a certificate of convergence on the given initial segment only.

\newpage

## 3. From pairs to runs

Write $\rho_M=(233/147)\cdot225/(32M+44)$. For any integer schedule $A=A(U)\ge1$ with $3^A=o(U)$, (1) gives
$$
           \limsup_{U\to\infty} N(A,U)/U \le \rho_M .
$$
This includes every fixed $A$. Let $R(A,L,U)$ count starts $0\le s<U-L$ where every $s,\ldots,s+L-1$ is clean through depth $A$. Any one exceptional pair can obstruct at most $L$ starts. Hence
$$
  U\le R(A,L,U)+L\,N(A,U)+L,\qquad
  \liminf_{U\to\infty}\frac{R(A(U),L,U)}U\ge1-L\rho_M.               \tag{2}
$$
At $M=8194$ we have $\rho_M=17475/12850348$. Thus [Lean proves](../formal/Collatz/CutTailLimit.lean) $735N(A,U)<U$ eventually, and [the run theorem](../formal/Collatz/CutTailGaps.lean) gives $R(A,735,U)>U/2100$ eventually.

For a separate calculation, [two integer checks](CollatzSimpleCorrection.md) verify every positive start below $M=2^{35}+2^{20}$. This gives $\rho_M=17475/53877713930348$ and $L=3\,083\,130\,983$ in (2) with a positive lower bound. This application uses Python and C++, outside the Lean check. The [constant checker](../checks/verify_residual_bounds.py) uses exact fractions.

## 4. The remaining step

If Collatz holds, each fixed depth has only finitely many exceptional pairs. Indeed there are finitely many possible $z$, all of which reach 1. Consequently every sufficiently late count is clean through any fixed $A$. In the opposite direction, if Collatz fails then the [persistence theorem](../formal/Collatz/CutResidual.lean) supplies fixed $A$ and $P$ such that every interval $[s,s+P]$ contains a count with a residual above two at depth $A$ for all sufficiently large bit lengths. Therefore `all_gaps_iff` proves the equivalence
$$
 \text{Collatz}\quad\Longleftrightarrow\quad
 \forall L,A,K\ \exists s\ge K\quad
     s,\ldots,s+L-1\text{ are clean through depth }A .
$$
Even a very small positive upper bound on the exceptional density allows bounded gaps between exceptions. The [paper estimates](CollatzResidualBounds.md), §§4–7, show why this is a real limitation of the offset argument. The inverse test alone has a matching lower bound of order $z^{-2}$ for the two admissible residue classes of $z$ once the depth is sufficiently large. One must exploit the subsequent dynamics or additional constraints to reach the universal quantifier over $L$.
