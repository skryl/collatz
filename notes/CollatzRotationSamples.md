# Sampling exponential phases on a normalized rotation

Let $\alpha$ be a rotation angle with interval discrepancy $O(J^{-\sigma})$ over $J$ consecutive iterates for some fixed $0<\sigma\le 1$. This includes $\alpha=\log_2 3$ by [Supercritical coverage](CollatzSupercritical.md) §3.2. Write $e(x)=\exp(2\pi i x)$ and
$$
        w_j=\{s+j\alpha\},\qquad u_j=Y2^{w_j},\qquad u=Y2^w,
$$
with arbitrary real $s$, $Y>0$, and $w$ uniform on $[0,1]$. Use $\mathbb E_j$ for the average over $0\le j<J$. All bounds are uniform in $s$ and the frequencies. Constants may depend on the discrepancy bound and the specified fixed exponents.

**Theorem.** For each fixed $B>0$ there is a $\delta_B>0$ such that
$$
 \left|\mathbb E_j e(\xi u_j)-\mathbb E e(\xi u)\right|
             \ll J^{-\delta_B}\qquad (|\xi|Y\le J^B).                 \tag{1}
$$
Moreover when $1\le Y\le J^B$ there is a $\delta'_B>0$ with
$$
 \left|\mathbb E_j e(\xi\lfloor u_j+b\rfloor)
       -\mathbb E e(\xi\lfloor u+b\rfloor)\right|
             \ll J^{-\delta'_B}                                      \tag{2}
$$
for all real $\xi,b$. Both bounds hold also with each integrand restricted to any given subinterval of $[0,1]$ in the angle variable, without renormalization. The number of polynomial orders $B$ allowed here has no fixed ceiling. The exponent deteriorates with $B$.

## 1. Shift selection and differencing

Take
$$
    d=\frac{\sigma^2}{100(B+1)},\qquad
    a=\sigma-5d,\qquad
    r=\left\lceil\frac{B}{\sigma-6d}\right\rceil,\qquad
    \delta_B=d\,2^{-r}.
$$
Let $H=\lfloor J^d\rfloor$. We can select $H$ different integers $0\le h<J^{1-d}$ whose angles $\{h\alpha\}$ lie in $[0,J^{-a})$ and are mutually spaced by at least $J^{-a}/(2H)$. Indeed partition the angle interval into $2H$ equal cells and use alternate cells. Each contains an angle by the discrepancy bound at $\lfloor J^{1-d}\rfloor$, since $(1-d)\sigma>a+d$.

For an interval $I\subset[0,1]$ let
$$
 S(\mu,I)=\mathbb E_j \mathbf1_I(w_j)e(\mu 2^{w_j}).
$$
Replace the summand by the average of its shifts by the selected $h$. This changes the sum by $O(J^{-d})$ from the endpoints. By Cauchy–Schwarz the squared modulus of the new average is bounded by the average over $j$ of the squared modulus of the shift average. The diagonal terms cost $1/H$. Outside the wrap interval $w_j\ge1-J^{-a}$, whose mass is $O(J^{-a})$, a pair of distinct shifts gives the original type of summand on another interval, with parameter
$$
              \mu'=\mu(2^{\{h\alpha\}}-2^{\{h'\alpha\}}).
$$
In particular for large $J$,
$$
 |S(\mu,I)|^2\ll J^{-d}+
       \sup_{I',\,J^{-\sigma+3d}|\mu|\le|\mu'|\le J^{-\sigma+6d}|\mu|}
                                      |S(\mu',I')|.                  \tag{3}
$$

For $|\mu|\le J^{\sigma-d}$, interval discrepancy and the variation bound $O(1+|\mu|)$ give
$$
          S(\mu,I)=\int_I e(\mu 2^w)\,dw+O(J^{-d}).
$$
The integral is $O((1+|\mu|)^{-1})$ by integration by parts. Starting at $J^{\sigma-d}<|\mu|\le J^B$, apply (3) until $|\mu'|\le J^{\sigma-d}$ on each branch. The first parameter in this final range has magnitude at least $J^{2d}$. Every branch stops in at most $r$ steps, so successive square roots give $O(J^{-\delta_B})$ for $S$ in the starting range. The starting integral has at least the same decay. Taking $\mu=\xi Y$ proves (1).

## 2. Rounding

Reduce $\xi$ modulo one to $[-1/2,1/2]$. Write $z=u+b$, or $z=u_j+b$, and expand
$$
             e(\xi\lfloor z\rfloor)=e(\xi z)\,\psi(z),
       \qquad \psi(z)=e(-\xi\{z\}).
$$
Convolve $\psi$ with the normalized Fejér kernel of order $J$. The resulting trigonometric polynomial has degree at most $J$, supremum at most one and coefficient $\ell^1$ norm $O(\log J)$ by bounded variation. At distance at least $J^{-1/2}$ from the integers this replacement costs $O(J^{-1/2})$, by the uniform Lipschitz bound on either side of a jump and the kernel mass $O(J^{-1/2})$ beyond that distance. Indeed at distance $t$ from zero the kernel is $O(\min(J,1/(Jt^2)))$.

The continuous mass within $J^{-1/2}$ of the integers is $O(J^{-1/2})$, since $u$ has density $O(1/Y)$ on $[Y,2Y]$ and $Y\ge1$. For the sampled mass, majorize the exceptional indicator by twice the convolution of the same kernel with the indicator of the doubled neighborhood. Its continuous integral is again $O(J^{-1/2})$ by the same estimate uniform in a translate and its coefficient $\ell^1$ norm is $O(\log J)$. Use (1) at $B+2$ on this majorant, then on $e(\xi z)$ times the polynomial replacing $\psi$. These bounds give total error
$$
                O(J^{-1/2}+J^{-\delta_{B+2}}\log J).
$$
This proves (2) with $\delta'_B=\delta_{B+2}/2$, including the interval restrictions.

As a consequence any periodic test of the rounded integer whose Fourier coefficients on one period have total absolute value $L$ costs $O(L J^{-\delta'_B})$ in comparing the two averages. This includes interval tests modulo an arbitrary integer $q\ge2$ with $L=O(\log q)$ by the geometric series bound. The same conclusions hold for Hilbert-valued tests on replacing absolute values by norms.

## 3. An exponent of order $(1+B)^{-2}$

With one additional input we can use
$$
       a=\sigma/4,\qquad D=\max(4,\lceil2B/a\rceil),
        \qquad \delta_B=\frac a{12D^2}                             \tag{4}
$$
in (1), and again $\delta'_B=\delta_{B+2}/2$ in (2). We use [Bourgain, *On the Vinogradov mean value*, Theorem 5 (3.2)](https://arxiv.org/abs/1601.08173v1). For a real polynomial $P$ of degree $r\ge3$, if its leading coefficient is within $Q^{-2}$ of a reduced rational of denominator $Q$, that estimate gives
$$
 \left|\frac1H\sum_{h=1}^H e(P(h))\right|
 \ll_{r,\epsilon} H^\epsilon
                 (Q^{-1}+H^{-1}+QH^{-r})^{1/(r(r-1))}
$$
for every fixed $\epsilon>0$.

As before use discrepancy directly for $|\mu|\le J^{\sigma/2}$. Otherwise put
$$
      \tau=\log_J|\mu|,\qquad r=\lceil2\tau/a\rceil,\qquad
      \eta=\tau/(r+1/2),\qquad H=\lfloor J^{a-\eta}\rfloor .
$$
Then $4\le r\le D$ and $a/3<\eta\le a/2$. Choose $1\le q\le\sqrt J$ with $\vartheta=\{q\alpha\}\in[J^{-a},2J^{-a}]$, possible by discrepancy on these dates. Average over shifts $hq$ for $1\le h\le H$, at cost $O(H/\sqrt J)$ in the endpoints. The interval restriction is unchanged and wrapping is absent except when $w_j$ is within $H\vartheta$ of an interval endpoint or of the wrap point, costing $O(J^{-\eta})$ by discrepancy.

At a remaining angle $v=w_j$ the shifted phases have a common Taylor approximation
$$
      \mu 2^{v+h\vartheta}
        =\mu2^v\sum_{l=0}^r\frac{(h\vartheta\log 2)^l}{l!}
                             +O_D(J^{-\eta/2}).
$$
This uses $\tau-(r+1)\eta=-\eta/2$. Let $\lambda$ denote the leading coefficient. Its magnitude is comparable to $J^{\tau-ra}$ with constants depending only on $D$. Put $Q=\lfloor1/|\lambda|\rfloor$ so that the rational of numerator $\operatorname{sgn}(\lambda)$ over $Q$ meets the required tolerance. We have
$$
       Q^{-1}\ll_D J^{\tau-ra},\qquad
       H^{-1}\ll J^{-a/2},\qquad QH^{-r}\ll_D J^{-\eta/2},
$$
since $r\eta-\tau=-\eta/2$. Apply the polynomial estimate with $\epsilon=a/(12D^2)$ and $H\le J$. This bounds the shifted averages by $O_D(J^{-\delta_B})$, using $ra\ge2\tau$ and $\eta/2>a/6$. The phase integral has at least the same decay by the earlier integration by parts, proving (4). All degree and implicit-constant choices here are for fixed $B$.

## 4. An elementary mean value bound with uniform constants

The next two sections give a uniform version of §3 for growing $B$. They use only interval discrepancy, the classical congruence argument for Vinogradov's mean value and a bilinear shift. We include the estimates because an implicit constant depending freely on the degree would lose the uniformity.

For $r\ge 3$ write $K=r(r+1)/2$ and $J_{s,r}(H)$ for the number of solutions in $1\le x_i,y_i\le H$ to
$$
              \sum_{i=1}^s (x_i^j-y_i^j)=0
                              \qquad(1\le j\le r).
$$
For $s=40r^2$ and any positive integer $H$ we claim
$$
         J_{s,r}(H)\le
      \exp(Cr^3\log r)\,H^{2s-K+10^{-7}r^2},                       \tag{5}
$$
with absolute $C$.

Prove this for $s=r^2+lr$, $0\le l\le39r$, with $10^{-7}r^2$ replaced by $\Delta_l=r^2(1-1/(2r))^l$ and the constant by $M_l=\exp(Cr^3\log r+C l r\log r)$. Induct on $l$, and for each $l$ on $H$. The case $l=0$ is trivial since $\Delta_0\ge K$. Also $H\le r^{50r}$ follows trivially by enlarging $C$. To pass from $s$ to $s'=s+r$, at $H>r^{50r}$ choose by Bertrand's postulate a prime $H^{1/r}/2<p\le H^{1/r}$, and put $H'=\lceil H/p\rceil$. In all estimates below $(H'/(H/p))^{2s'}\le 2$.

We use orthogonality on the $r$-torus. Write $f$ for the sum over $1\le x\le H$ of $e(\sum_{j=1}^r\beta_j x^j)$ and $f_b$ for its restriction to the residue $b\bmod p$. Thus $\int|f|^{2s'}=J_{s',r}(H)$ and $\int|f_b|^{2s'}\le J_{s',r}(H')$ by translation and dilation of this system.

First suppose at least half the solutions have a repeated residue within the first $r$ variables on at least one side. For a given equal-residue pair on one side, its contribution is bounded by $\sum_b\int|f_b|^2|f|^{2s'-2}$. Hölder and a union bound therefore give
$$
 J_{s',r}(H)\le (2r^2p)^{s'} J_{s',r}(H').
$$
By induction on $H$ this suffices, since $K\le2s'/3$ and
$2(2r^2)^{s'}p^{-s'+K}\le1$.

Otherwise write $F$ for $f^r$ restricted in its expansion to ordered tuples with all residues distinct. We get
$$
 J_{s',r}(H)
   \le 2\int |F|^2|f|^{2s}
   \le 2p^{2s}\max_b \int |F|^2 |f_b|^{2s}.
$$
In the last integral fix the first $r$ variables on the left, with at most $H^r$ choices. Translating all variables by $-b$ shows that the power sums of the first $r$ translated variables on the right are prescribed modulo $p^j$ at degree $j$. These sums have $p^{r^2-K}$ possible joint lifts modulo $p^r$. For each lift there are at most $r!$ solutions modulo $p^r$. Indeed the power sums modulo $p$ determine the elementary symmetric functions by Newton's identities since $p>r$. Each ordering lifts at most once per precision since the Jacobian has determinant $\pm r!$ times the Vandermonde and is invertible modulo $p$. This lifting claim follows directly by expanding at the current solution modulo $p^v$ with increment $p^v$ times an unknown vector modulo $p$.

Consequently the number of choices of these right variables is at most
$$
         p^{r^2-K} r! (2H/p^r)^r=2^r r! H^r p^{-K}.
$$
For fixed choices on both sides the remaining count is bounded by $J_{s,r}(H')$, being a Fourier coefficient of $|f_b|^{2s}$. Substitution and the induction hypothesis at $s$ give
$$
       J_{s',r}(H)\le 2^{r+2}r!\, M_l H^{2s'-K+\Delta_l}p^{-\Delta_l}.
$$
Use $p\ge H^{1/(2r)}$ and the allowed increase in $M_l$. This completes the induction, and $\Delta_{39r}\le e^{-19.5}r^2$ proves (5) after changing $C$.

## 5. Uniform sampling for growing powers

Let $a=\sigma/4$. For $1\le B\le\sqrt{\log J}$, (1) holds uniformly with
$$
                         \delta_B=\frac{10^{-9}a^3}{(B+1)^2}.     \tag{6}
$$
Only the discrepancy bound and $\sigma$ affect the implicit constant and the onset in this statement. In (2) one can use $\delta'_B=\delta_{B+2}/2$ uniformly when $1\le B\le(\log J)^{1/3}$, for example. In fact the proof of §2 costs just a further logarithm.

For $|\mu|\le J^{8a}$ use §1 at the fixed exponent $8a$ (there $r\le3$). In the remaining range set
$$
     R=\frac{\log|\mu|}{a\log J},\qquad
     r=\lceil3R\rceil,\quad s=40r^2,\quad H=\lfloor J^{a/4}\rfloor.
$$
Choose $q,\vartheta$ as in §3 but average over shifts $uvq$, $1\le u,v\le H$. These shifts cost $O(H^2/\sqrt J)$ at the endpoints, with angular exceptions of mass $O(J^{-a/2})$ from the wrap and the chosen interval's boundaries. For each remaining angle $w_j$ the shifted phase equals a constant plus
$$
        \sum_{i=1}^r \lambda_i u^i v^i+O(J^{-a}),\qquad
        \lambda_i=\mu2^{w_j}(\vartheta\log 2)^i/i!.
$$
Indeed $\vartheta H^2\le 2J^{-a/2}$ and $R>8$. All estimates here use $r\le4R\ll_\sigma\sqrt{\log J}$.

Let $S$ denote the normalized double exponential sum with this polynomial phase. Write $\pi(z)$ for the law of the vector of differences of the first $r$ power sums of two independent lists of $s$ uniform integers in $[1,H]$. Two applications of the power mean inequality, first averaging over $u$ outside a $2s$-th power in $v$ and then over the resulting lists outside a $2s$-th power in $u$, give
$$
       |S|^{4s^2}\le
           \sum_{z,t}\pi(z)\pi(t)e\left(\sum_{i=1}^r\lambda_i z_i t_i\right).
$$
Each expectation in $t$ is nonnegative by the independent differences. Put $M_i=s H^i$. We have $|z_i|\le M_i$, and
$$
      \pi(z)\le\pi(0)=H^{-2s}J_{s,r}(H)
$$
by Cauchy–Schwarz on the two power-sum laws. Replace the outer probabilities by this bound and sum the characters over the box. Taking absolute values, applying the same probability bound to $t$ and using the geometric series estimate gives
$$
   |S|^{4s^2}
     \le \pi(0)^2
          \prod_{i=1}^r \left[
           (2M_i+1)\!\!\sum_{|n|\le M_i}
                  \min\left(1,\frac1{(2M_i+1)\|\lambda_i n\|}\right)\right],
$$
where $\|\cdot\|$ denotes distance to an integer and the minimum is one at zero distance.

Normally use $(2M_i+1)^2$ for the bracket. At each of the at least $R/8$ degrees with $3R/2\le i\le7R/4$ there is an extra factor at most $J^{-aR/10}$. Indeed
$$
    M_i|\lambda_i|\le J^{-aR/9},\qquad
    M_i^2|\lambda_i|\ge J^{aR/9}
$$
for large $J$. Before factorials and rounding, the exponents are $a(R-3i/4)\le-aR/8$ and $a(R-i/2)\ge aR/8$ respectively. The log errors are $O(r\log r)=o(R\log J)$ uniformly. Thus there is no reduction modulo one and the ratio to the usual bound is
$$
              O\left(M_i^{-1}+
               \frac{1+\log M_i}{M_i^2|\lambda_i|}\right)
                         \le J^{-aR/10}.
$$
Combining these savings with (5) gives
$$
 |S|^{4s^2}
   \le \exp(O(r^3\log r)) H^{2\cdot10^{-7}r^2}
                                J^{-aR^2/80}
   \le J^{-aR^2/160}.
$$
The last absorption uses $r^3\log r=o(R^2\log J)$ uniformly and $r\le4R$. Now $s\le640R^2$ and $R\le B/a$. Taking roots, restoring the errors of the shift and the Taylor approximation and using the integral bound proves (6).
