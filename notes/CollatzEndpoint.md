# A single terminal count for Collatz descent

Write $N_j(n)$ for the number of odd inputs in the first $j$ shortcut steps,
$\rho=\log_2 3$, $a=1/\rho$ and $D_j=\rho N_j-j$. Let $G\ge0$. We show that on any interval of $2^r$ consecutive nonnegative integers
$$
 \begin{aligned}
      \#\{D_{\lfloor5r/3\rfloor}\ge-G\}
                  &\ll 2^{.92255r+.37G},\\
      \#\{D_{\lfloor5r/3\rfloor}\ge G\}
                  &\ll 2^{.92255r-.20G}.
 \end{aligned}                                                     \tag{1}
$$
The implied constants are absolute and ineffective. In particular even the terminal test alone, with no conditions on preceding counts, gives the exponent of [Fractional barrier](CollatzFractionalBarrier.md), FB.

We use FB and [Sorted fragments](CollatzSortedFragments.md), SF. The change is to use alternate pieces of the word in the two families, so ternary divisibility can replace the dominance argument of SF §1. In steeply descending pieces the divisibility is too small, but we can retain the fixed count in their moment estimates.

## 1. Alternating pieces

Fix small $\epsilon>0$ and use
$$
     P=\lfloor2r/3\rfloor,\qquad \ell=r+P.
$$
Use $10H$ successive pieces of length $u=\lfloor r/(6H)\rfloor$ starting at **zero**, numbered $1,\ldots,10H$. This leaves only $O_\epsilon(1)$ terminal bits outside the partition. Here $H$ is sufficiently large depending on $\epsilon$ but bounded above in terms of $\epsilon$.

Use $v_j,e_j,d_j,b_j$ as in FB §1 for the local count, excess, height and extra height of piece $j$. For every word one can choose $H$ as above such that
$$
          \sum b_j+\sum_{j\ge2}|v_j-v_{j-1}|\le\epsilon r.          \tag{2}
$$
Indeed the compactness proof of SF (4) works with the second sum as well. On the limiting Lipschitz path with derivative $F$, the normalized consecutive differences are bounded in sum by a constant times the integral of $|F(t)-F(t-1/(10H))|$ on $[1/(10H),1]$. This tends to zero by approximation by continuous functions. Take $H\ge1/\epsilon$ so a bounded number of whole pieces costs only $O(\epsilon r)$.

Fix the shape as in SF §2, retaining all individual counts and heights. Use one family of the odd numbered pieces and the other of the even numbered pieces. For any piece define
$$
 \delta_1=u,\qquad
 \delta_j=\big(u-\rho(v_j+v_{j-1})\big)_+\quad(j\ge2).
$$
The box bound of SF (3) now holds for any $4H$ pieces from **one** family with the extra factor
$$
                        2^{\sum_j \delta_j}                   \tag{3}
$$
over those pieces.

To see this, use half-open boxes of side $2^{(1-\epsilon)(u-\delta_j)}$ in piece $j$. Write $x_j$ for the difference of two integer coordinates in the same box. As in SF §1 with $J=0$ we have
$$
 X_j=2^{(j-1)u}3^{N-n_j}x_j,\quad n_j=N_{ju},\quad N=N_\ell,
 \qquad W=3^N w,\quad |w|\ll_\epsilon 2^{\ell-P},
 \qquad W+\sum_j X_j\equiv0\bmod 2^\ell .
$$
If $w=0$, binary peeling directly gives each $x_j=0$. If $w\ne0$, we claim
$$
                        W+\sum_j X_j=0                         \tag{4}
$$
as an integer equality. Apply the Subspace Theorem as in SF §1. On the nonzero coordinates the product bound is $\ll_\epsilon 2^{-\epsilon P}$ since $4Hu\le P$, and the height is at most $2^{O(r)}$. This suffices whenever the sum does not vanish. Bounded heights with nonzero sum are impossible along an unbounded sequence by that product bound.

In the resulting finitely many rational relations some $X_j$ always has nonzero coefficient since $W\ne0$. Eliminate one such $X_j$ in the form at two. If the coefficient on $W$ is still nonzero, repeat as in SF §1. If it vanishes, the congruence now holds for a fixed rational combination of the remaining $X_j$'s alone. In this case use the earliest remaining coordinate as pivot as follows.

Discard $W$ and all coordinates of zero coefficient in the resulting form. More generally, if the original sum is now represented by a rational form $\sum_{j\in A} c_jX_j$ with every coefficient nonzero, take $i=\min A$. At two replace the coordinate $X_i$ by this form, retaining the other coordinate forms as before. The product bound becomes
$$
       2^{-\ell+(i-1)u}\prod_{j\in A}|x_j|
                             \le 2^{-\epsilon u}.
$$
Indeed $|A|u\le\ell-(i-1)u$ since the selected pieces lie after that start. We have $u\gg_\epsilon r$, so this again suffices. Obtain finitely many relations as before and eliminate a variable in each. Continuing in strictly smaller dimensions and dropping any new zero coefficients proves (4), since a nonzero form on one remaining coordinate is impossible by the same product estimate, or by binary divisibility directly.

Finally suppose (4) holds and take the largest index $j$ with $x_j\ne0$. Then $j\ge2$ by the singleton boxes in piece 1. All other selected pieces are at least two positions earlier. Dividing (4) by $3^{N-n_j}$ implies
$$
                       3^{v_j+v_{j-1}}\mid x_j,
$$
impossible since $|x_j|<2^{u-\delta_j}\le3^{v_j+v_{j-1}}$. This proves the box bound with (3).

## 2. Paying for the smaller boxes

Use the same assignments and constants as in FB §§2–3 with one change. Initially join pieces $2i-1,2i$ into pairs and classify each pair by its mean excess $\bar e_i=(e_{2i-1}+e_{2i})/2$. Let $f$ be the fraction of pairs with nonpositive mean excess. In FB assign the rows to these $5H$ pairs using this $f$ and the ordering of the positive $\bar e_i$, rounding the number of ternary pairs up as there. Assign the same row to both pieces of each pair. Thus each family has exactly the data needed for the reciprocal budget in FB (4), and the length and slope estimates hold at the mean excesses.

Apply the argument of FB (2)–(3) to both families. Keeping the notation there, the exponent of the second norm, above $-P/2$ and apart from polynomial factors and $O(\epsilon r)$, now has per-piece costs
$$
       \frac12\left[(1-1/q_j)d_j-B_j/q_j+(1-\alpha_j)\delta_j\right].
                                                                  \tag{5}
$$
Here $\alpha_j\ge1/q_j$ and the last term comes from (3). In the sum of these costs we can always replace $\delta_j$ by $(u-2\rho v_j)_+$ by (2), and discard $\sum b_j$, at cost $O(\epsilon r)$. For pairs of positive mean excess the $\delta_j$ terms therefore cost only $O(\epsilon r)$ in total. Their other costs are as in FB §2 with the same allowable error because the expressions are Lipschitz in the excess and (2) bounds the total change to pair means.

All remaining pieces are binary with tilt $t\in[.555,.599]$. Put $y=v_j/u$. For $y\ge1/(2\rho)$ use FB unchanged, again allowing the Lipschitz error if the actual excess is positive. For $y<1/(2\rho)$ retain the local count constraint. Writing
$$
        H(y)=H_2(y),\qquad D(y\|t)=-H(y)-y\log_2 t-(1-y)\log_2(1-t),
$$
each word has mass $2^{-u(H(y)+D(y\|t))}$ and their total mass is at most $2^{-uD(y\|t)}$. Their integer numerators are distinct by binary peeling at fixed count. Hence the difference masses satisfy
$$
 \max_x w_j(x)\le 2^{-u(H(y)+2D(y\|t))},\qquad
 \sum_x w_j(x)\le 2^{-2uD(y\|t)} .
$$
Take $B_j=u[(q_j-1)H(y)+2q_jD(y\|t)]$ in FB (2). With $d_j=u$ and the stated replacement of $\delta_j$, the cost in (5) is at most
$$
       u\big[1-\rho y-H(y)/2-D(y\|t)\big]\le0 .
$$
Indeed $2-2\rho y-H(y)\ge0$, and the final inequality holds even with $t$ replaced by $.555$, since $t>y$. By the binary entropy maximum,
$$
 \max_{0\le y\le1}
  \left[1-\rho y-H(y)/2-D(y\|t)\right]
   =\tfrac12\log_2\!\left(4(1-t)^2+4t^2/9\right)<0
                          \quad (t=.555).
$$
This is enough for the same upper bound as the nonpositive binary row in FB.

Thus FB §3 bounds the count exponent for a shape, apart from polynomial factors, by
$$
               -P+(h+c_*)\ell-s_t D_\ell +O(\epsilon r)
$$
where $h=H_2(a)$, $c_*=.003574$ and $s_t=\log_3(t/(1-t))$. In fact the row probabilities agree within each pair, so the reciprocal word-weight slope contribution adds exactly at the pair means. The fixed terminal remainder contributes only $O_\epsilon(1)$. By FB (5) we have $(5/3)(1-h-c_*)>.07745$, and
$$
         .20<\log_3(555/445)\le s_t\le\log_3(599/401)<.37
$$
by powering to exponents $5$ and $100$, respectively. Taking $\epsilon$ small enough and absorbing polynomial losses proves (1).

## 3. Interpolating the moment costs

A short rational calculation using the same moment tables as FB and SF improves (1) and also gives the shorter horizon below. For each row we have
$$
   \#\{D_{\lfloor Lr\rfloor}\ge y\}
       \ll 2^{Ar+B(-y)_+-.20(y)_+}
             \qquad(y\in\mathbb R).                             \tag{6}
$$

| $L$ | $A$ | $B$ |
|---:|---:|---:|
| $5/3$ | $.92237$ | $.37$ |
| $3/2$ | $.92605$ | $.45$ |

In particular the [deadline and first-landing theorem](CollatzDeadline.md) holds with $\beta=.07762$. Use its barrier hypothesis with $G=10^{-7}r+1$ and $\gamma=.077629$.

For $5/3$ keep the partition above. For $3/2$ use $P=\lfloor r/2\rfloor$, $\ell=r+P$ and $6H$ pieces of length $u=\lfloor r/(4H)\rfloor$. Conditions (2) and (3) again hold, with the latter applying on every $2H$ pieces of one family. In each case let $m$ denote the number of pieces in each family, and set
$$
                      \beta_0=2/L-1.
$$
The reciprocal budget in FB (2) is now $m\beta_0$, an integer. The length of its complementary group is $m(1-\beta_0)u=P-O_\epsilon(1)$, so FB §1 still applies with (5).

Use individual row costs $C_i$ and slopes $s_i$ as in FB §3. More explicitly, use the functions $c(t),\lambda(t)$ from SF §4 and the following list.

* For nonpositive pair mean excess, take any binary row of probability $t$, power $q_i$ and loss $\eta_i$ from either full table in FB §2 or SF §4. Set $C_i=c(t)+\eta_i/2,\ s_i=\lambda(t)$.
* For positive pair mean excess, the binary options are the $5/8$ row in SF and the $.647$ row in FB. Use the same $C_i$ and set $s_i=\lambda(t)-(1-1/q_i)/2$. The ternary options are $t=12/19,9/14,11/17$ with losses $.000515,.00155,.00210$ respectively by SF and [Simultaneous projections](CollatzProjection.md). Use $q_i=2$, $C_i=c(t)+\gamma_i/4,\ s_i=\lambda(t)-\gamma_i/4$ where $\gamma_i$ is the loss.

For a piece with pair mean excess $u z$, a row consumes $b_i=1/q_i$ of budget and costs at most
$$
                      (h+C_i-s_i z)u
$$
in the exponent after the baseline $-P/2$ in each family, apart from the errors summing to $O(\epsilon r)$ above. This includes counting the words themselves. The steep-piece calculation in §2 works for all $t$ used on nonpositive pairs since $t\ge.555$.

Any convex combination of these pairs (budget, cost) is allowed within one piece. Indeed use counting measure on its words instead of the Bernoulli law. Every permitted word has the same probability, so the norm bound for the difference counts is the corresponding norm bound for the masses multiplied by the squared reciprocal of the word probability. If the weights are $\pi_i$, interpolate these bounds by Hölder to obtain the norm at
$$
                         1/q=\sum_i\pi_i/q_i .
$$
The budget and the term $(1-1/q)d_j$ in (5) are affine in these weights. For the correction there use $1-\alpha_j\le1-1/q$, still affine on the right. This proves the assertion including the steep-piece treatment.

The [checker](../checks/verify_endpoint.py) gives the following exact test for both rows. Put
$$
             C_* = .05004447-(1-A)/L.
$$
For every $\theta\ge0$ there is a number $s\in[.20,B]$ such that the following two mixtures exist. One uses the nonpositive options with mean slope at most $s$, the other uses the positive options with mean slope at least $s$. Each satisfies
$$
                 \overline C+\theta(\overline b-\beta_0)\le C_* .
                                                                    \tag{7}
$$
Here bars denote averages in the mixture. To check (7), the script tries rational $s$ in steps of $.0002$, from $.2012$ to $B$. It uses conservative slope bounds, upper for the nonpositive options and lower for the positive ones. It tests individual rows and pairs mixed to put the conservative slope at $s$. All nonpositive options have $b_i<\beta_0$, so their allowed $\theta$ together form a closed ray. Intersect this ray with the interval or ray given by each positive choice at that $s$. The finite union over the choices and $s$ covers $[0,\infty)$.

For a shape let $\bar z$ be the average $z$ over its $m$ pairs. For every $\theta\ge0$, apply the two mixtures in (7) to their corresponding pairs. The resulting mean price obeys
$$
    \operatorname{mean}(C_i-s_i z)
             +\theta\big(\operatorname{mean} b_i-\beta_0\big)
     \le C_*-s\bar z\le C_*+B(-\bar z)_+-.20(\bar z)_+ .
$$
It follows that a single choice of mixtures gives both mean budget at most $\beta_0$ and mean cost bounded by the far right without the $\theta$ term. Indeed the compact convex set of attainable pairs of means cannot be strictly separated from this closed lower rectangle. Such a separator would have nonnegative coefficients, with a positive cost coefficient because a strictly feasible budget is available for either sign. Normalize that coefficient to one and use the displayed inequality at the resulting $\theta$.

Use those mixtures on the paired pieces, with the same assignment to both members. Then the budget holds in each family. Since $2mu\bar z=D_\ell+O_\epsilon(1)$, the total exponent for shapes with $D_\ell\ge y$ is at most
$$
         -P+(h+C_*)\ell+B(-y)_+-.20(y)_+ +O(\epsilon r)
$$
up to polynomial factors. The strict inequality $.05004447<1-h$ absorbs the errors for small enough $\epsilon$ and all large $r$. This proves (6).

## 4. Descent at two prescribed dates

Let $I$ be any interval of $m\ge2$ consecutive nonnegative integers and $k=\lceil\log_2 m\rceil$. Write $T$ for the shortcut and $C$ for the ordinary Collatz map. For either row of (6) take $\ell=\lfloor Lk\rfloor$ and $t=\lfloor(1+a)\ell\rfloor$. For $0\le\xi\le.07$, apart from
$$
                     O(m^{A+2B\xi})
$$
starts $n\in I$, the two prescribed dates satisfy
$$
                  T^\ell n<2^{-1-\xi k}n,\qquad
                  C^t n<2^{-1-\xi k}n.                           \tag{8}
$$
The first inequality alone has exceptional count $O(m^{A+B\xi})$.

Indeed let $p=N_\ell(n)$. The affine formula gives
$$
             T^\ell n+1\le 2^{D_\ell}n+(3/2)^p
$$
because the intercept plus one increases by a factor $3/2$ at each odd input and never increases at even inputs. Thus the first estimate follows on $D_\ell<-2-\xi k$ after discarding $n\le 2^{.91k}$ and absorbing bounded $k$, since $(\rho-1)p\le(\rho-1)a\ell<.62k$.

For the ordinary date assume $D_\ell<-8-2\xi k$. There are $s=t-\ell-p\ge0$ ordinary steps left from $T^\ell n$. Since no two consecutive inputs are odd, these steps increase the state plus one by a factor at most $3^{\lceil s/2\rceil}\le 3\cdot 2^{-D_\ell/2}$. Hence
$$
          C^t n+1\le3\cdot2^{D_\ell/2}n+
               3\cdot 2^{\ell/2+(\rho/2-1)p}.
$$
The second term is at most $3\cdot2^{5k/6}$, so the same discarded interval suffices since $5/6+.07<.91$. Applying (6) on an enclosing interval of size $2^k$ gives (8).

## 5. Compression and finite candidates

With the same $m,k,I$ put
$$
       \mathcal I_t(I)=\{(T^t n,N_t(n)):n\in I\}.
$$
Each of the following rows gives $|\mathcal I_t(I)|\ll m^\theta$ for all $t\ge Ck$.

| $C$ | $\theta$ | Barrier stages |
|---:|---:|---:|
| 2 | .94022 | 1 |
| 3 | .93110 | 2 |
| 4 | .92648 | 2 |
| 5 | .92403 | 3 |
| 6 | .92330 | 4 |
| 7 | .92278 | 4 |
| 8 | .92257 | 5 |
| 9 | .922465 | 5 |
| 10 | .922409 | 6 |
| 12 | .92238 | 7 |
| 15 | .922371 | 9 |
| 18 | .92237012 | 11 |
| 20 | .92237004 | 12 |

Apply [Compression](CollatzCompression.md) §§1–3, taking $A=.92237,\ B=.37,\ b=.03461555$. At a stage of rank $R\ge r$ use $\ell=\lfloor5r/3\rfloor$. In place of the stopping procedure take exactly $\ell$ steps and use (6) to discard at most $O(2^{R-(1-A)r+BG})$ starts with $D_\ell\ge-G$. Group all remaining starts over the whole interval by $N_\ell$. For $0\le G\le.07r$ each group's images occupy an interval of length at most $2^{\lceil R-G\rceil+2}$ by the same slope and intercept estimates as for (8). Thus Compression (6) holds with time cost $5wk/3+O(1)$, using its $w$.

Explicitly take $z=\theta-10^{-8}$ and $x=1$. While $x-z>bx$ use
$$
            g=\min(x-z,(z-Ax)/B),\qquad
            w=(x-z+Bg)/(1-A)
$$
and replace $x$ by $x-g$. The final binary estimate (5) of Compression uses $(x-z)k/b+O(1)$ steps. The checker verifies each condition and the strict time margins. As there, every exponent $\theta>A$ is possible in $O_\theta(k)$ steps. For simple trajectories the corresponding visit and reciprocal bounds in Compression §4 follow with these exponents.

The retained candidate list of Compression §7 now has $O(2^{.92237012k})$ entries per octave $[2^k,2^{k+1})$ and uses $m_M=O(M^{.92237012})$ by the row with $C=18$.

Even the original larger candidate list in Compression (10), using only $J=\lfloor3k/2\rfloor$ steps, has $O(2^{.92605k})$ entries. Indeed any such candidate $M$ is the endpoint of a path starting at $n<2^{k+2}$ with $T^J n=M\ge 2^k$. This forces $D_J(n)\ge-3$ for large $k$ by the affine formula and $(3/2)^J=o(2^k)$. Use the second row of (6) on four consecutive intervals of length $2^k$ and count endpoints by their starts. This applies without any intermediate path restriction. None of these counting bounds establishes the required comparisons on the surviving finite tests.
