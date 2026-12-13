# A lower bound on the range of a positive integer cycle

Write $T(x)=x/2$ for even $x$ and $T(x)=(3x+1)/2$ for odd $x$.
All maxima, minima and periods in this note are on this shortcut clock.

**Theorem.** Let $m$ and $b$ be the least and greatest states of
a positive integer cycle of $T$. Then either $m=1$ and the cycle is
$1,2$, or

$$
                              4b>13m.                            \tag{1}
$$

In particular every nontrivial cycle would go strictly above
$3.25$ times its minimum. This rules out a class of possible cycles.
Larger ratios and nonperiodic escape remain open.

**Proof status.** This is a paper proof with two finite inputs.
[Wide.lean](../Collatz/Wide.lean) proves the exclusion through
64-bit minima in the kernel. [cycle_gap.py](../checks/cycle_gap.py)
checks explicit integer inequalities for the paper argument above
that range. The proof below includes a one-sided bound for linear
forms in $\log2,\log3$ to make the cutoff effective. It uses no
assumption about primes, typical paths, or the distribution of cycles.

## 1. The two opposing bounds

Suppose $m>1$ and $b\le13m/4$. Let $t$ be the least positive period
and $s$ its number of odd inputs. The $t$ states are distinct. Put
$k=\lfloor\log_2 m\rfloor+1$. For $k>64$ we will prove

$$
  \log_2 t \le 15+\frac{77}{1054}(k+2),\qquad
  m< 2^{90}t^{40/3}.                                             \tag{2}
$$

The first bound comes from the two wires at an input cut. A height
can be specified by its approximate logarithm together with the
parities of the next $k+2$ steps. In a narrow range the approximate
logarithm already determines almost all of the **cumulative** parity
counts. Only a small fraction still require a bit. The second bound
comes from the multiplicative change around a cycle.

The slopes in (2) satisfy $(77/1054)(40/3)<1$. The two bounds force
$k<12000$, and four rational approximations then reduce $k$ below
64. We address the small range separately in section 6.

## 2. Counting the bits left undetermined

Write $p=\log_3 2$, $g=\log_3(13/12)$, and $x_i=T^i(m)$ with indices
taken periodically. Put $z_i=\log_3(x_i/m)$, so $0\le z_i\le1+g$.
For $j\ge0$ let $a_{i,j}$ count odd inputs from time $i$ through
$i+j-1$. Then

$$
 z_{i+j}=z_i+a_{i,j}-pj+\delta_{i,j},\qquad
 \delta_{i,j}=\sum_{\substack{0\le l<j\\ x_{i+l}\ {\rm odd}}}
             \log_3(1+1/(3x_{i+l})).
$$

We have $0\le\delta_{i,j}\le j/(3m\log3)$. Here and below unsubscripted
logs are natural. For $m\ge2^{64}$ this is at most $10^{-7}$ for
$j\le\max(k+2,1054)$, using $m\ge2^{k-1}$.

Put $K=k+2$, $D=2^{14}$, $\xi=D^{-1}+10^{-7}$. Give the starting
point the label $r=\lfloor Dz_i\rfloor$, with fewer than $2^{15}$
possible labels. Given $r$, for every $1\le j\le K$ the integer
$a_{i,j}$ lies in

$$
         [pj-r/D-\xi,\ pj-r/D+1+g].                              \tag{3}
$$

This interval contains at most two integers. Call a date $j$
ambiguous for the label $r$ if it contains two. If these integers are
$u,u+1$, then $r/D-pj+u\in[-\xi,g]$. In either case the actual
fractional part of $z_{i+j}$ lies in the following arc modulo one:

$$
                              [-\xi,g+\xi].                      \tag{4}
$$

**Frequency of the arc.** Use $q=1054$ and the integer estimates

$$
 0<665-qp<1/25000,\qquad \gcd(665,q)=1,\qquad
 g<3643/50000,\qquad
 q(g+2\xi+1/25000+10^{-7})<77.                                   \tag{5}
$$

These are checked in [cycle_gap.py](../checks/cycle_gap.py).
For any $q$ consecutive positions $i,\ldots,i+q-1$ the fractional
parts have the form

$$
 z_i-\frac{665l}{q}+e_l\pmod1,\qquad
             0\le e_l\le1/25000+10^{-7},\quad 0\le l<q.
$$

Thus visits to (4) require distinct grid points in an arc enlarged
**on the left** by $1/25000+10^{-7}$. Its length is less than $77/q$.
At most 77 visits are possible. Averaging over all $t$ starting
times of such blocks bounds the fraction of visits in the entire
cycle by $77/q$, even if $t$ is shorter than $q$.

Let $h_r$ count ambiguous dates for the label $r$ and let $t_r$
count occurrences of that label in the period. For each fixed $j$,
(4) is necessary for ambiguity and cyclic translation preserves
uniform measure on the period. Therefore

$$
                \frac1t\sum_r t_r h_r\le\frac{77K}{1054}.          \tag{6}
$$

For each label the list $a_{i,1},\ldots,a_{i,K}$ has at most
$2^{h_r}$ choices. Taking differences recovers the entire parity
word. By [the input bijection](../Collatz/Boundary.lean), its
length-$K$ word fixes $x_i$ modulo $2^K$. Here $x_i\le13m/4<2^K$,
so this fixes $x_i$ exactly. Distinctness of states gives
$t_r\le2^{h_r}$. By the arithmetic-geometric mean inequality,

$$
 2^{-77K/1054}
 \le 2^{-\sum_r t_rh_r/t}
 \le \frac1t\sum_r t_r\,2^{-h_r}
 \le \frac{2^{15}}t .
$$

This is the first inequality of (2). The averaging in (6) is useful
because the incomplete part of a rotation block costs no extra bits.

## 3. Separating powers of two and three

The product of the height ratios over the cycle is one. Hence

$$
 \Lambda=t\log2-s\log3
     =\sum_{x_i\ {\rm odd},\ 0\le i<t}
        \log(1+1/(3x_i))\ \in\ (0,t/(3m)).
                                                                    \tag{7}
$$

In particular $s<t$. Also $2^t=\prod_{x_i\ {\rm odd}}(3+1/x_i)<4^s$
since $m>1$, so $t<2s$. We will prove the one-sided estimate

$$
 \Lambda>2^{-90}t^{-37/3}
 \quad\text{for }s<t<2s,\quad \Lambda>0.                          \tag{8}
$$

This implies the second inequality of (2). We give the details
to avoid an unspecified large-height threshold.

Let $L_j=\operatorname{lcm}(1,\ldots,j)$. Section 4 verifies
$L_j^4\le85^j$. Define the polynomial

$$
 P(x)=(x-2)^2(x-3)^3(x-4)^2(5x-12).
$$

The finite polynomial bounds are

$$
 308|P(x)|\le x^4\quad(2\le x\le4),\qquad
 |P(-3)|=88200\cdot 3^4 .
$$

For the first, partition into 200 intervals of length $1/100$.
On the interval starting at $r/100$, $200\le r<400$, substitute
$x=(r+(r+1)y)/(100(1+y))$ for $0\le y<\infty$. After multiplication
by $[100(1+y)]^8$, both $x^4+308P(x)$ and $x^4-308P(x)$
have strictly positive coefficients. The script checks these
integer coefficients. Continuity covers the right endpoints.

Choose the least positive **even** integer $n$ with $(308/85)^n\ge8t$.
Consider $F(x)=(x-3)P(x)^n$ and let $a$ be its coefficient of $x^{4n}$.
Every root is positive and the degree is $8n+1$, so $a<0$ and

$$
              |a|\le |F(-3)|/3^{4n}=6\cdot88200^n.                \tag{9}
$$

Form the integrals

$$
 I_1=\int_2^3\frac{F(x)}{x^{4n+1}}\,dx,\qquad
 I_2=\int_3^4\frac{F(x)}{x^{4n+1}}\,dx .
$$

With $L=L_{4n+1}$ both $L(I_1-a\log(3/2))$ and
$L(I_2-a\log(4/3))$ are integers. To verify the denominators,
the coefficient of $x^i$ in $P$ is divisible by $12^{4-i}$
for $0\le i<4$, as the finite script checks. Upon multiplying
polynomials, the coefficient of $x^i$ in $F$ is consequently
divisible by $12^{4n-i}$ for $i<4n$. This cancels all negative
powers at the endpoints $2,3,4$. The remaining integration
denominators have absolute value at most $4n+1$.

The factor $x-3$ gives $I_1<0<I_2$, because $n$ is even.
Thus $I=(t-2s)I_1+(t-s)I_2$ is positive. The same combination
of $\log(3/2)$ and $\log(4/3)$ is $\Lambda$.
Since $a<0$ and $\Lambda>0$, $L(I-a\Lambda)$ is a positive
integer and therefore at least one. This sign check excludes a
zero integer without taking a second approximant. Now

$$
 L\le4\cdot85^n,\qquad
 0< I\le t\,308^{-n}\int_2^4\frac{dx}{x}<t\,308^{-n},
 \qquad LI\le1/2.
$$

By (9),

$$
 \Lambda\ge\frac1{2L|a|}
        \ge\frac1{48\cdot7497000^n}.
$$

Finally $n<2+\log(8t)/\log(308/85)$,
$7500000^3<(308/85)^{37}$ and
$48\cdot7500000^2\cdot8^{37/3}<2^{90}$. This proves (8).

## 4. The elementary least-common-multiple bound

The required estimate is $L_m^4\le85^m$ for every positive integer
$m$. Use $m$ here only as the index of the least common multiple.
The script checks it through 20,000, testing at each point where
$L_m$ changes. For larger $m$ take $N=30\lceil m/30\rceil$ and set

$$
 C=\frac{N!(N/30)!}{(N/2)!(N/3)!(N/5)!},\qquad
 A=2^{15}3^{10}5^6/30=1007769600000.
$$

For a prime power $p^j$ the contribution to the exponent of $p$
in $C$ is

$$
 G(\lfloor N/p^j\rfloor),\qquad
 G(i)=i-\lfloor i/2\rfloor-\lfloor i/3\rfloor
          -\lfloor i/5\rfloor+\lfloor i/30\rfloor.
$$

The function is periodic modulo 30, nonnegative, and equal to one
on $1,\ldots,5$. Hence $C$ is integral and $L_N\mid C L_{N/6}$,
as every prime power in $(N/6,N]$ contributes one.

Integrating the increasing function $\log x$ gives

$$
 j\log j-j+1\le\log(j!)\le j\log j-j+1+\log j.
$$

Using the upper estimates in the numerator of $C$ and the lower
ones in its denominator gives $C\le9N^2 A^{N/30}$.
Induction yields

$$
             L_m\le L_N\le9N^2 A^{N/30}85^{N/24}.
$$

This is at most $85^{(N-30)/4}\le85^{m/4}$, since

$$
 (9N^2)^{120}85^{900}\le (5/3)^N <(85^{25}/A^4)^N .
$$

The first comparison holds at $N=20000$ by exact arithmetic and
persists since $(1+1/20000)^{240}<5/3$. The second is a fixed
integer comparison. This completes the induction.

## 5. Removing the finite gap in the exponents

From (2) and $2^{k-1}\le m$,

$$
 k-1<90+\frac{40}3\left(15+\frac{77(k+2)}{1054}\right).
$$

This fails at $k=12000$ and thereafter. We use the following
contraction four times. Given $k\le K_0$ with $k>64$, put
$e=15+\lceil77(K_0+2)/1054\rceil$. The first bound of (2)
gives $t\le2^e$. Find a coprime pair $r,q$ with

$$
                q>2^e,\qquad 2^{e+1}|r\log3-q\log2|<\log3.
$$

Then $rt-qs\ne0$, since $0<t<q$. Consequently

$$
 q\Lambda= (rt-qs)\log3 -t(r\log3-q\log2)>\tfrac12\log3>\tfrac12.
$$

We used positivity of $\Lambda$ to take the positive sign.
Equation (7) now gives $m<2tq/3$. The new upper bound for $k$
is $e$ plus the bit length of $q$.

| Starting $K_0$ | $e$ | Bits in $q$ | New $K_0$ |
| ---: | ---: | ---: | ---: |
| 12,000 | 892 | 906 | 1,798 |
| 1,798 | 147 | 161 | 308 |
| 308 | 38 | 53 | 91 |
| 91 | 22 | 37 | 59 |

The script uses continued fractions only to find candidates. It
checks the required inequalities separately. For $b=3,2$ it encloses

$$
 \log\frac{b+1}{b-1}
       =2\sum_{j\ge0}\frac{1}{(2j+1)b^{2j+1}}
$$

in units of $2^{-2048}$, rounding each retained term down, adding
one unit per term for the upper enclosure and one more for the tail.
After $J$ terms the tail is at most
$2b^2/(b^{2J+1}(b^2-1))$. These intervals verify both (5) and
the four displayed contractions. Since the last bound is below
65, there is no cycle in the proposed range with $k>64$.

## 6. The 64-bit certificate

[`wide_exit`](../Collatz/Wide.lean) proves

$$
 1<n<2^{64}\quad\Longrightarrow\quad
 \exists j\le73:\ T^j(n)<n\quad\text{or}\quad4T^j(n)>13n .
$$

Here is the finite algorithm. At a cut after $i$ parities, the
input and current height are $r+hq$ and $y+aq$ with $h=2^i$,
$a=3^{s_i}$, and $0\le q<2^{64-i}$. Prune all extensions if
either

$$
 (y<r\ \land\ a\le h)\qquad\text{or}\qquad
 (4y>13r\ \land\ 4a\ge13h).
$$

These are exact affine inequalities for every $q\ge0$. Otherwise
split $q=d+2q'$ for $d=0,1$. The new parameters are

$$
 r'=r+dh,\qquad h'=2h,\qquad y'=T(y+da),\qquad
 a'=a3^{(y+da)\bmod2}.
$$

At the last cut $q=0$. Check the current height and the next nine
steps directly, exempting inputs 0 and 1. The initial parameters
are $(0,1,0,1)$. The theorem `bandCheck_sound` proves this pruning
and branching argument, and `wide_certificate` evaluates the
finite tree in the kernel. The minimum of the proposed cycle could
never exit, contradicting `wide_exit`. This proves (1).

## 7. Consequence for paths without a return

For every $M>1$ a path staying inside $[M,13M/4]$ has distinct
states by (1). In fact the maximum number of consecutive steps
inside is

$$
                        O(M^{77/1054}).
$$

For $M\ge2^{64}$ take $k$ to be the bit length of $M$ and $K=k+2$.
In a path of length $l\ge K$ there are $L=l-K+1$ available
starting points for length-$K$ words. For each fixed $j$ the number
of visits to the arc in (4) is at most $77\lceil L/1054\rceil$.
The same counting proof gives

$$
             L\le2^{15+77K/1054+77K/L}.
$$

If $L>77K$ the last term in the exponent is less than one.
Otherwise $L=O(\log M)$. Both bounds give the claim. Smaller $M$
can be absorbed into the constant by distinctness. Consequently
an orbit that stays at or above $M$ must keep exceeding $13M/4$
in successive windows of this order of length. This leaves open
the possibility of an orbit with larger excursions.
