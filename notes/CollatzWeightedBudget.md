# Using the full local height in the Collatz count

We use [Endpoint](CollatzEndpoint.md), E, and its underlying [Fractional barrier](CollatzFractionalBarrier.md), FB, and [Sorted fragments](CollatzSortedFragments.md), SF. Keep their notation $T$ for the shortcut map, $N_j$ for the count of odd inputs in $j$ steps, $\rho=\log_2 3$, $a=1/\rho$, $h=H_2(a)$ and $D_j=\rho N_j-j$.

**Theorem.** In any interval of $2^r$ consecutive nonnegative integers, for each row of the table and every real $y$,
$$
    \#\{D_{\lfloor Lr\rfloor}\ge y\}
                 \ll 2^{Ar+B(-y)_+-.20(y)_+}.                     \tag{1}
$$

| $L$ | $A$ | $B$ |
|---:|---:|---:|
| $19/11$ | $.92113$ | $.343$ |
| $5/3$ | $.92158$ | $.369$ |
| $3/2$ | $.92598$ | $.437$ |

The [deadline and first-landing estimates](CollatzDeadline.md) therefore hold with $\beta=.07886$. Indeed the first row with $y=-10^{-7}r-1$ gives the barrier input there with $\gamma=.078869$. As in E, all constants are ineffective because of the Subspace Theorem. This controls descent to growing targets. Descent to one remains open.

The change to E is that a fragment of length $u$ containing $v$ ones can supply up to $\max(u,\rho v)$ bits of precision, even in an estimate using its binary moment. This permits a larger reciprocal exponent in other fragments. We prove the separation, allocate the exponents and give a rational certificate.

## 1. Wider boxes

Fix small $\epsilon>0$. Put $\ell=\lfloor Lr\rfloor$, $P=\ell-r$. As in E §§1–2 split the parity word into $2m$ consecutive pieces of length $u=\lfloor\ell/(2m)\rfloor$, leaving a bounded terminal segment. Take $m\ge1/\epsilon$ sufficiently large but bounded above in terms of $\epsilon$ alone to obtain
$$
 \sum_{j=1}^{2m} (d_j-H_j)+\sum_{j=2}^{2m}|v_j-v_{j-1}|\le\epsilon r,
 \qquad H_j=\max(u,\rho v_j),                                     \tag{2}
$$
where $d_j$ is SF's local height and $v_j$ the count. The compactness argument in E does not require a particular value of $L$. Fix the shape and exterior bits and let one family consist of the even pieces, the other of the odd. Set
$$
 \delta_j=(u-\rho(v_j+v_{j-1}))_+\quad(1<j<2m),\qquad
                   \delta_1=H_1,\quad\delta_{2m}=H_{2m}.
$$

For a rounded collision in one family, consider any subset $A'$ with
$\sum_{j\in A'} H_j\le P$. Given all integer numerator differences outside $A'$, the number of compatible choices inside $A'$ is at most
$$
           r^{O_\epsilon(1)}2^{\epsilon P+
                          \sum_{j\in A'}(d_j-H_j+\delta_j)} .      \tag{3}
$$
Indeed use half-open boxes of side lengths $2^{(1-\epsilon)(H_j-\delta_j)}$. It suffices to check uniqueness in each box, by SF's support bound $O(u2^{d_j})$. The end coordinates $1,2m$ are fixed whenever present.

Use the argument of E §1, with $x_j$ the change of coordinate $j$ inside a box. With $N=N_\ell$ we have
$$
  X_j=2^{(j-1)u}3^{N-N_{ju}}x_j,\qquad
  W=3^Nw,\quad |w|\ll_\epsilon 2^{\ell-P},\quad
  W+\sum X_j\equiv0\bmod2^\ell .
$$
For clarity, the width checks at each elimination step are as follows.

* For the original form at two, or any reduced rational form still using $W$ with nonzero coefficient, the product in the Subspace Theorem with pivot $W\ne0$ is
$\ll_\epsilon 2^{-P}\prod_{x_j\ne0}|x_j|\le O_\epsilon(2^{-\epsilon P})$.
* If $W$ has disappeared, take the earliest still active $X_i$ as pivot, allowing this case from the start when $W=0$. The product bound on the remaining set $A''$ of nonzero coordinates is
$$
   \ll_\epsilon 2^{-\ell+(i-1)u}\prod_{j\in A''}|x_j|
                       \le O_\epsilon(2^{-\epsilon u}) .
$$
Indeed $\ell-(i-1)u\ge2|A''|u$ since the indices alternate and $2m$ cannot occur. Each width exponent is at most $(1-\epsilon)\rho u$.

Thus, as in E, a nonzero sum would force finitely many rational relations for substitution in successively fewer variables, ending in an impossible one-coordinate estimate. This gives $W+\sum X_j=0$ over the integers. At the largest changed index $j$ we get $3^{v_j+v_{j-1}}\mid x_j$. But $H_j-\delta_j\le\rho(v_j+v_{j-1})$, so this is impossible. This proves (3).

## 2. Allocating the precision

For one family, take the difference weights $w_j(x)$ on integer numerators and their moment bounds
$$
          \sum_x w_j(x)^{q_j}\ll2^{-B_j},\qquad b'_j=1/q_j
$$
as in FB (2). Use counting measure on words with the given shape restrictions, as in E §3. The weights then count pairs of words in each piece. Fix the same exponents in the two pieces of each adjacent pair. We require in each family
$$
                     \sum_j (1-b'_j)H_j\ge P-O(\epsilon r).        \tag{4}
$$

There is a distribution on the sets in (3) with inclusion probabilities $p_j\le1-b'_j$ and
$$
                    \sum_j p_j H_j\ge P-O(\epsilon r).
$$
Indeed scale down the vector $(1-b'_j)$ uniformly if necessary so its scalar product with $H$ is at most $P$. Express the result as a convex combination of vectors in the unit cube with this scalar product and at most one fractional entry. To do this, vary any two fractional entries in opposite directions preserving the scalar product, stopping at the two endpoints, and proceed by induction. Round the single remaining fractional entry down. This costs at most $\rho u=O(\epsilon r)$.

Let $\mu$ count rounded sums in this family. In the proof of FB (3) use the complements of the random sets with $\alpha_j=1-p_j\ge b'_j$. By (3) of this note the resulting cost in $\log_2\|\mu\|_2^2$, apart from $O(\epsilon r)$ and logarithmic errors, is at most
$$
 \begin{aligned}
   &\sum_j\big[p_j(d_j-H_j+\delta_j)+d_j(\alpha_j-b'_j)-B_j b'_j\big]\\
   &\qquad\le -P+\sum_j\big[(1-b'_j)(d_j+\delta_j)-B_j b'_j\big]
                                                       +O(\epsilon r).
 \end{aligned}
$$
No power estimate at the interpolated order beyond Hölder is needed, and all constants in these estimates are uniform because the list of original rows is fixed.

Let $uz$ be the mean excess $\rho v-u$ for an adjacent pair, and write $\bar z$ for the average over pairs. Use the options of E §3, each with cost $C_i$, slope $s_i$ and reciprocal $b_i$. They are chosen by sign of $z$. Mixtures of options in the same pair are allowed, with all three parameters averaged. By (2), $H_j/u$ may be replaced by $1+z_+$ and $\delta_j/u$ by $(1-2(1+z))_+$, costing $O(\epsilon r)$ after summation with the lengths restored. Thus the last display gives exactly the same bound as E (5), with $1-\alpha_j$ bounded by $1-b'_j$. In particular the steep-piece calculation of E §2 still applies. After taking square roots, each piece contributes at most
$$
                    u(h+C_i-s_i z)
$$
above the family baseline $-P/2$, with summable errors as above. Meanwhile (4) holds if
$$
       \operatorname{mean}\big[b_i-(1-b_i)z_+\big]\le\beta_0,
                        \qquad\beta_0=2/L-1,                       \tag{5}
$$
since $m u(1-\beta_0)=P+O_\epsilon(1)$. Here and below means run over pairs and include each pair's own mixing weights.

## 3. Checking the prices

For each row in (1) put $C_* = .05004447-(1-A)/L$. For every $\theta\ge0$ there is a slope $s\in[.20,B]$ and there are two mixtures, one for each sign, satisfying
$$
 \begin{array}{ll}
   \overline C+\theta(\overline b-\beta_0)\le C_* & \text{for both},\\
   \overline s\le s & \text{for nonpositive excess},\\
   \overline s+\theta(1-\overline b)\ge s & \text{for positive excess}.
 \end{array}                                                       \tag{6}
$$
Bars denote the averages of the option parameters in the respective mixture.

The [rational checker](../checks/verify_weighted_budget.py) imports the conservative bounds in E's checker. It begins at $\theta=0$ and covers successive closed intervals. At the left endpoint select the smallest $s\ge.20$ admitted by a nonpositive option mixture satisfying the price restriction, and verify $s\le B$. This mixture remains valid since all its options have $b_i<\beta_0$. For this same $s$ the positive mixture's slope condition improves as $\theta$ increases. Thus one only needs to meet that condition at the left endpoint. For all mixtures meeting it there, test how far the price inequality can hold to the right. The checker uses only pure and two-option mixtures, which suffice since the inequality cuts a simplex by one half-space. A bounded next endpoint is rounded down to a multiple of $10^{-9}$, with strict progress verified. A mixture valid to infinity completes the argument.

At each $\theta$ the two mixtures in (6) give
$$
 \operatorname{mean}(C_i-s_i z)
      +\theta\big(\operatorname{mean}[b_i-(1-b_i)z_+]-\beta_0\big)
 \le C_*-s\bar z\le C_*+B(-\bar z)_+-.20(\bar z)_+ .
$$
The same compact convex separation argument as E §3 gives a choice meeting (5) with mean cost at most the far right. Strict feasibility of (5) alone follows from $1/8<\beta_0$ on positive pairs and the bound above for nonpositive pairs. Use this choice and apply Cauchy–Schwarz between the two families. Since $2mu\bar z=D_\ell+O_\epsilon(1)$ and $1-h>.05004447$, sufficiently small fixed $\epsilon$ absorbs the errors, giving (1) after summing over shapes.

## 4. Fixed times and trace tests

The conclusions of E §4 hold at each $L$ in (1) with the corresponding $A,B$. Thus in an interval of length $n\ge2$, $k=\lceil\log_2 n\rceil$, for $0\le\xi\le.07$ the shortcut at $\ell=\lfloor Lk\rfloor$ is less than $2^{-1-\xi k}$ times the initial value apart from $O(n^{A+B\xi})$ starts. The ordinary map has the corresponding assertion at $\lfloor(1+a)\ell\rfloor$ with $O(n^{A+2B\xi})$ exceptions. In the proof there take the discarded initial interval up to $2^{.87k}$ for the shortcut alone and up to $2^{(.87+\xi)k}$ for the ordinary map. This works since
$$
     (\rho-1)aL<L/2\le19/22<.87,\qquad
                .87+\xi<A+2B\xi,
$$
and even $(\rho-1)aL+.07<.87$.

For intervals $I$ of length $n$ we have
$$
        |\{(T^t y,N_t(y)):y\in I\}|\ll n^\eta
                         \qquad (t\ge C k)
$$
as follows.

| $C$ | $\eta$ | Stages before binary count |
|---:|---:|---:|
| 2 | .93887 | 1 |
| 3 | .93023 | 2 |
| 4 | .92518 | 2 |
| 5 | .92291 | 3 |
| 6 | .92205 | 3 |
| 7 | .92151 | 4 |
| 8 | .92134 | 5 |
| 9 | .92122 | 5 |
| 10 | .92118 | 6 |
| 12 | .921139 | 7 |
| 15 | .9211311 | 9 |
| 18 | .92113012 | 10 |
| 20 | .92113004 | 11 |

Use E §5 with $L=19/11$, $A=.92113$, $B=.343$ and the same final binary count with $b=.03461555$. The shortcut intercept on a continuing branch after $\lfloor Lr\rfloor$ steps remains below $2^{.65r}$, sufficient for $0\le G\le.07r$. At each stage reduce rank from $xk$ to $(x-g)k$ in $Lwk+O(1)$ steps, up to bounded rounding terms. The checker verifies the bounds on $g,w$, the cost of the last binary stage and the strict time margins.

Consequently the simple-trajectory visit bound in [Compression](CollatzCompression.md) §4 has the same exponents $\eta$ and its reciprocal sum uses $1-\eta$. As there, any exponent $\eta>.92113$ is possible with a constant time multiplier depending on $\eta$. In Compression §7 the number of retained tests per octave $[2^k,2^{k+1})$ is $O(2^{.92113012 k})$ and the depth parameter $m_M$ is $O(M^{.92113012})$ by the $C=18$ row. For the original list using $\lfloor 3k/2\rfloor$ steps, E §5 with our last row of (1) gives $O(2^{.92598 k})$ candidates. The comparisons required on the retained tests remain unproved.
