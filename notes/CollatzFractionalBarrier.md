# Fractional allocation for a two-factor Collatz barrier

Use the notation of [Sorted fragments](CollatzSortedFragments.md), SF, including $\rho=\log_2 3$, $D_i=\rho N_i-i$ and $h=H_2(1/\rho)$.

**Theorem.** For $0\le G\le .07r$ in any interval of $2^r$ consecutive nonnegative integers,
$$
       \#\{D_i\ge-G\text{ for every }0\le i\le\lfloor5r/3\rfloor\}
                      \ll 2^{.92255r+.396G}.                    \tag{1}
$$
Consequently [Deadline](CollatzDeadline.md) holds with $\beta=.07744$, using $G=10^{-7}r+1$ and $\gamma=.077449$ in its barrier input. The constants remain ineffective. The result gives descent towards growing targets, leaving descent to one open.

The longer horizon permits a stronger gain than the shorter one in SF. Use only two convolution factors, estimating both in the second moment. The main point is that different pieces in the same factor can be charged to different moments over different rings. The constraint on the reciprocal exponents is a single linear inequality.

## 1. The two factors

Retain $J=\lceil G+3\epsilon r\rceil$ for sufficiently small fixed $\epsilon>0$. Put
$$
               S=\lfloor(r-J)/6\rfloor,\qquad P=4S,\qquad \ell=r+P.
$$
Take $10H$ pieces of length $u=\lfloor S/H\rfloor$ starting at $J$. Choose $H$ sufficiently large in terms of $\epsilon$, bounded above in terms of $\epsilon$ alone, so that
$$
 \sum_j b_j\le\epsilon r,\qquad
 b_j=d_j-u-\max(e_j,0),\qquad e_j=\rho v_j-u,
$$
where $d_j$ denotes local height and $v_j$ local count. The proof of SF (4) applies verbatim on the normalized interval of length $10S$ and allows any fixed lower bound on $H$. Fix the shape as in SF §2, with the assignments to come also fixed by the shape. SF §1 applies to any $4H$ pieces since $4Hu\le P$, $u\gg_\epsilon r$ and the proof of separation uses no other relation involving $S$ or $\ell$ than the stated size conditions, $\ell=r+P$ and $P\asymp r$.

Split the pieces into two families of $5H$ each. Use restricted Bernoulli subprobabilities on the individual pieces without renormalization, and let $\mu_1,\mu_2$ be the resulting laws of the two rounded sums on the group modulo $2^P$. At a fixed choice of exterior bits the normalized source condition still allows $O_\epsilon(1)$ values of the total rounded sum. Use
$$
             \|\mu_1*\mu_2\|_\infty\le\|\mu_1\|_2\|\mu_2\|_2
$$
with counting measure. The rest of this section bounds one of these second moments.

Write $\Delta_j=d_j-u$. For piece $j$ let $w_j(x)$ be the mass of an integer numerator difference $x$ between two independent copies. Suppose we have individual moment bounds
$$
 \sum_x w_j(x)^{q_j}\ll2^{-B_j},\qquad q_j\ge1,\qquad
                    \sum_{j=1}^{5H}\frac1{q_j}\le H .              \tag{2}
$$
Then for the rounded sum in this family,
$$
 \|\mu\|_2^2\le
 r^{O_\epsilon(1)}
  2^{-P+\epsilon P+
      \sum_j[(1-1/q_j)d_j-B_j/q_j]}.                              \tag{3}
$$

To prove (3), enlarge $1/q_j$ to $\alpha_j\in[1/q_j,1]$ with $\sum_j\alpha_j=H$. Choose nonnegative weights $\lambda_U$ summing to one on the $H$-element sets of pieces, so that $\sum_{U\ni j}\lambda_U=\alpha_j$. For example arrange successive half-open intervals of lengths $\alpha_j$ covering $[0,H)$ and take the labels hit by a uniform random translate of $\{0,\dots,H-1\}$ by a number in $[0,1)$.

The collision probability is bounded by the sum of $\prod_j w_j(x_j)$ over vectors of integer differences compatible with a rounded collision. Write the product as the weighted geometric mean over $U$ of
$$
                         \prod_{j\in U} w_j(x_j)^{1/\alpha_j}
$$
and apply Hölder, omitting zero weights. For fixed values on $U$, the number of compatible remaining vectors is at most
$r^{O_\epsilon(1)}2^{\sum_{j\notin U}\Delta_j+\epsilon P}$ by SF (3). Also the support size of $w_j$ is $O(r2^{d_j})$, so
$$
      \left(\sum_x w_j(x)^{1/\alpha_j}\right)^{\alpha_j}
         \le r^{O(1)} 2^{d_j(\alpha_j-1/q_j)-B_j/q_j}.
$$
Combining these bounds, the total exponent apart from $\epsilon P$ and polynomial factors is
$$
    \sum_j\left[(1-\alpha_j)\Delta_j+
              d_j(\alpha_j-1/q_j)-B_j/q_j\right].
$$
Since $\sum_j(1-\alpha_j)u=4Hu=P-O_\epsilon(1)$, this proves (3) after absorption into the polynomial factor.

## 2. Assigning the moments

We use two kinds of individual bound in (2).

* A binary row of order $q$ with loss $\eta$ has $B_j=(q-1)u-q\eta u$. As in SF (6), project to residues modulo $2^u$ and then use [Mixed barrier](CollatzMixedBarrier.md), (2)–(3), with the indicated integer power. Its cost in the exponent of $\|\mu\|_2$ above the baseline $-P/2$ is
$$
 \tfrac12(1-1/q)\max(e_j,0)+\eta u/2+O(b_j).
$$
* A ternary row has $q_j=2$, $B_j=(1-\gamma)\rho v_j$. The sum of squared difference masses is a balanced four-copy collision, bounded by projection modulo $3^{v_j}$ as in SF §3. We take probability $o=11/17$, $\gamma=.00210$ by [Simultaneous projections](CollatzProjection.md). Use this row only for $e_j>0$. Its corresponding cost is
$$
                           \gamma(u+e_j)/4+O(b_j).
$$

Let $f$ be the fraction of all $10H$ pieces with $e_j\le0$. Take the last row of this table whose first entry is at most $10^4f$.

| $10^4 f$ lower endpoint | $1000t$ | $q$ | $10^6\eta$ | $10^5 z$ |
|---:|---:|---:|---:|---:|
|0|555|49|91|19916|
|1542|565|36|135|28366|
|2000|568|33|165|30909|
|2210|570|32|172|32607|
|2390|571|31|175|33457|
|2490|572|30|178|34307|
|2590|573|29|182|35158|
|2670|574|29|196|36009|
|2790|575|28|200|36861|
|2900|576|27|203|37713|
|3020|577|27|220|38566|
|3130|578|26|220|39419|
|3250|579|25|230|40273|
|3350|580|25|240|41127|
|3550|582|24|260|42837|
|3870|585|22|278|45407|
|4350|590|20|385|49703|
|5400|596|18|440|54879|
|8000|599|16|500|57476|

Assign every nonpositive piece the binary row $t,q,\eta$. Use $t$ on the exterior as well. Of the $M$ positive pieces assign the $\lceil zM\rceil$ largest $e_j$ the ternary row. The other positives use the binary row
$$
                 p=.647,\qquad q_p=8,\qquad \eta_p=.000450 .
$$
Arrange the pieces in these three types and alternate the assignment between the two families. This splits each type within one of half its count.

The numerical checks in §3 give, with a strict uniform margin,
$$
            f/q+(1-f)\big((1-z)/8+z/2\big)<1/5 .                 \tag{4}
$$
Thus the sum of reciprocal exponents in each family is less than $H$ when $H$ is sufficiently large, despite the bounded rounding and allocation errors. The price of rounding in length costs is $O(u)$, which is $O(\epsilon r)$ by taking $H\ge1/\epsilon$.

## 3. Counting and verification

With $c,\lambda$ from SF §4 define
$$
 \begin{array}{ll}
 C_t=c(t)+\eta/2,       &s_t=\lambda(t),\\
 C_p=c(p)+\eta_p/2,     &s_p=\lambda(p)-7/16,\\
 C_o=c(o)+\gamma/4,     &s_o=\lambda(o)-\gamma/4 .
 \end{array}
$$
Adding the negative log of the word probability in bits to the individual costs in §2 gives precisely
$(h+C_i)u-s_i e_j+O(b_j)$ for the type $i\in\{t,p,o\}$. The following hold with $c_*=.003574$ and $\kappa=.05004447<1-h$.
$$
 \begin{aligned}
  fC_t+(1-f)((1-z)C_p+zC_o)&<c_*,\\
             (1-z)s_p+zs_o&>s_t,\qquad s_o>s_p,\\
       .07745-\kappa+c(t)+s_t&<.396,\qquad
            (5/3)(\kappa-c_*)>.07745 .
 \end{aligned}                                                    \tag{5}
$$
The mean slope on the positive pieces is therefore at least $s_t$ when any are present. Assigning larger slopes to larger positive excesses makes their total slope saving at least $s_t$ times the sum of their excesses. All other pieces and the exterior use $s_t$ exactly.

Average the product of the two norm estimates over the exterior bits and divide by the common word probability on the shape. The total excess is $D_\ell\ge-G$, and an individual word specifies at most one start in the original interval. Using (3)–(5), the count exponent up to polynomial factors is at most
$$
 \begin{aligned}
      -P+(h+c_*)10S+(h+c(t))J+s_t G+O(\epsilon r)
      \le r-(5/3)(\kappa-c_*)(r-J)-(\kappa-c(t))J+s_tG+O(\epsilon r).
 \end{aligned}
$$
Because $r-J\gg r$, the last strict saving in (5) absorbs the $O(\epsilon r)$ loss at sufficiently small fixed $\epsilon$. The remaining positive margin absorbs all polynomial factors including the shape count. This proves (1).

The [checker](../checks/verify_fractional_barrier.py) runs beside the binary barrier checker with Python 3.9+ and a C++17 compiler. A search proposes positive integer tables at depth 10 for $p$ and depth 7 for the nineteen other binary rows. Exact integer checks then verify every inequality in MB (2), including both lifts. The rate calculation uses rational logarithm bounds. Since (4) and the length cost in (5) are affine in $f$ in each row it suffices to check the two endpoints.
