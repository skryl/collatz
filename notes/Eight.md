# Crossing the factor of four with eight-term sums

For a positive integer cycle of the shortcut map $T$, let $m$ be
the least state and $b$ the greatest. Here $T(x)=x/2$ on even
inputs and $T(x)=(3x+1)/2$ on odd inputs.

**Theorem.** If $m>1$, then

$$
             b>\frac{1024}{243}m-\frac{m^{1-1/1024}}{1000}
                         >4.212m.                                \tag{1}
$$

The earlier [thirteen-term argument](Sumset.md) stops short of four
when two nearby parity changes can cancel with a new ratio. We can
allow that cancellation by reading the ternary carry backward. This
forces all sums of **eight** states from a short phase interval to be
distinct up to order. Eight terms suffice because the binary wire
encodes those states using a small number of variable bits. An
averaging argument bounds how large such a binary code can be.

This is a restriction on a hypothetical cycle. Larger excursions
and nonperiodic escape are open. The proof is on paper. The
[backward carry](../Collatz/Backward.lean) and [finite tree](../Collatz/Wide.lean)
have Lean proofs. The other finite inequalities use
[eight.py](../checks/eight.py), [floor_lcm.py](../checks/floor_lcm.py)
and the earlier [polynomial](../checks/sumset.py) and
[lcm](../checks/cycle_gap.py) certificates.

## 1. Controlling the phase error

Suppose (1) fails. Put $k=\lfloor\log_2 m\rfloor+1$.
By [`large_exit`](../Collatz/Wide.lean), every $1<n<2^{35}$
leaves $[n,1024n/243]$ within 53 steps. It follows that $k\ge36$.
The finite tree uses [affine pruning](CycleRange.md#6-the-64-bit-certificate)
through 35 levels, then at most 18 direct steps.

Take $x_i=T^i(m)$ with least period $t$ and $s$ odd inputs.
Let $\sigma=s/t=r/q$ in lowest terms. Define

$$
 \begin{aligned}
 p&=\log_3 2,&
 g&=\log_3((1024/243-m^{-1/1024}/1000)/3),\\
 z_i&=\log_3(x_i/m)\in[0,1+g],&
 v_i&=(-ri)\bmod q\quad(0\le v_i<q).
 \end{aligned}
$$

Write $a_{i,j}$ for the number of odd inputs from time $i$ through
$i+j-1$. As in [Sumset, section 1](Sumset.md#1-the-two-clocks),

$$
 z_{i+j}=z_i+a_{i,j}-pj+\delta_{i,j},\qquad
 \delta_{i,j}=\sum_{\substack{0\le u<j\\x_{i+u}\ {\rm odd}}}
                         \log_3(1+1/(3x_{i+u})).
$$

Thus $0\le\delta_{i,j}\le j/(3m\log3)$, with natural logs when the
base is omitted. In particular

$$
 0<q\log2-r\log3<\frac{r}{3m},\qquad
 0.63092<\sigma<p<0.63093.                                       \tag{2}
$$

We claim

$$
                      t\le51\cdot2^{27(k-3)/80}.                  \tag{3}
$$

**Averaging the origin of the labels.** Take $K_0=k-3$.
For $\theta$ uniform in $[0,1)$, give a start the label
$u=\lfloor38 z_i+\theta\rfloor$. There are at most 51 labels
since $g<10p-6<0.3093$. Two heights in the same label differ by
less than $(1024/243)m(\log3)/38<m/8<2^{K_0}$ by the mean value
theorem. Their $K_0$ parities therefore distinguish them by the
[input bijection](../Collatz/Boundary.lean).

For $j\le\max(K_0,1054)$ we have $\delta_{i,j}<\tau=10^{-7}$.
Write $V=\{38z_i+\theta\}$ for the fractional part. Given the
label, the count $a_{i,j}$ lies in

$$
 [pj-(u-\theta)/38-1/38-\tau,\ pj-(u-\theta)/38+1+g].
$$

If this contains two integers, $z_{i+j}$ modulo one lies in

$$
             [(V-1)/38-\tau,\ V/38+g+\tau]\pmod1 .               \tag{4}
$$

This follows by substituting the smaller integer and allowing a
change of one. For each fixed $i$, $V$ is uniform, so when
averaging (4) over $\theta$ and $i$ we may integrate over the same
$V$ for all $i$. At any fixed $V$, each block of 1054 successive
times visits (4) at most 354 times. Indeed
$0<665-1054p<1/25000$, $\gcd(665,1054)=1$, and the actual phases
over such a block are a translated $1054$-point grid displaced to
the right by at most $1/25000+\tau$. We have

$$
       1054(0.3093+1/38+3\tau+1/25000)<354.
$$

Averaging the blocks cyclically gives the visit bound $354/1054$.
Hence some $\theta$ has average number of ambiguous dates per
start at most $354K_0/1054<27K_0/80$. If label $u$ occurs $t_u$
times and has $h_u$ such dates, $t_u\le2^{h_u}$ because consecutive
differences of the counts recover all parities. Convexity gives
$2^{-27K_0/80}\le\sum t_u 2^{-h_u}/t\le51/t$, proving (3).

Set $\rho=2^{-k/1024}$, $\epsilon=10^{-4}\rho$,
$\eta=2\cdot10^{-6}\rho$. At $k=36$ and increasingly thereafter,
(3) gives

$$
                 t^2<3m,\qquad t/(3m)<\eta .
$$

The errors $\Delta_i=\delta_{0,i}-i(p-\sigma)$ are periodic since
$\delta_{0,t}=t(p-\sigma)$. Taking one period of representatives
gives the two bounds

$$
 |\Delta_i|<\min(\eta,1/q),\qquad z_i\equiv v_i/q+\Delta_i\pmod1. \tag{5}
$$

The strict error below one phase spacing will isolate a single
coefficient at the minimum.

## 2. The possible dates of a parity change

Let $v_*=\lfloor q/2\rfloor$, $R=\lfloor\epsilon q\rfloor+1$.
For $0\le u<R$ choose $i_u\in[0,t)$ with $v_{i_u}=v_*+u$.
These phases are in $(0.4,0.501)$ by (2), so the only possible
height lift is $z_{i_u}=(v_*+u)/q+\Delta_{i_u}$. Set $X_u=x_{i_u}$.
For each integer $j\ge0$ define $l_j,w_j$ by

$$
 w_j=v_*-rj+q l_j,\qquad
                  -\epsilon-\eta\le w_j/q<1-\epsilon-\eta .
$$

As in [the reference word construction](Sumset.md#2-the-set-of-states),

$$
 h_{u,j}=a_{i_u,j}-l_j\in\{0,1\},\qquad
 z_{i_u+j}=(w_j+u)/q+h_{u,j}+\Delta_{i_u+j}.                     \tag{6}
$$

In fact the bounds on $z$ give $-1<h_{u,j}<2$.
The bit is zero except possibly on the dates $J$ with
$w_j/q\le g+\eta$. Put

$$
 y_j=w_j/q+\epsilon+\eta=\{v_*/q+\epsilon+\eta-\sigma j\},\quad
 W=g+\epsilon+2\eta,\quad D=2-3\sigma,\quad E=2\sigma-1 .
$$

The dates in $J$ are exactly those with $y_j\in[0,W]$. We have

$$
 0<D<E<W,\qquad W<2E-2D=10\sigma-6<0.3093<3D.                    \tag{7}
$$

Indeed $g>0.3$ and, by $\log(1-x)\le-x$ and $\log3<1.1$,

$$
 g\le10p-6-\rho/4700,\qquad
                 \epsilon+2\eta+10(p-\sigma)<\rho/4700 .
$$

Neither $0$ nor $t$ is in $J$. Differences of one or four between
dates in $J$ are impossible since $\|\sigma\|,\|4\sigma\|>W$,
where $\|x\|$ is distance to the nearest integer. At a date in $J$
the consecutive increments of $l$ into and out of that date are
zero and one. This follows from $y_j+\sigma<1$ and $y_j<\sigma$.
Consequently the bits $h_{u,j}=1$ change the parity pair at
$j-1,j$ from `01` to `10`. Even for a two-step gap these pairs are
disjoint.

For successive dates $j,j'$ of $J$ the only possibilities are

| $j'-j$ | $y_{j'}-y_j$ | $l_{j'}-l_j$ |
| ---: | ---: | ---: |
| 2 | $-E$ | 1 |
| 3 | $D$ | 2 |
| 5 | $D-E$ | 3 |

The displacements follow by reduction modulo one. To see there
must be a return by step five, at least one of $y-E,y+D,y+D-E$
lies in $[0,W]$ whenever $y$ does. The inequalities $D<E\le W$
give this directly.

Call a phase low for this argument if it is in the union

$$
         \mathcal L=\bigcup_{v=0}^2 [vD,vD+W-E].
$$

By (7), this union lies strictly below $E$. A two-step gap can
only start outside $\mathcal L$ and always lands inside it.
A three-step gap starting inside $\mathcal L$ stays inside it,
since $3D>W$. A five-step gap will reset the carry.

## 3. The ternary calculation

Suppose two sums of eight of the $X_u$ agree. Subtract
multiplicities to obtain integers $c_u$ with

$$
       \sum c_u=\sum c_u X_u=0,\qquad \sum_{c_u>0}c_u\le8.
$$

Define $b_j=\sum c_u h_{u,j}$, so $|b_j|\le8$. A swap changes the
affine offset of the length-$t$ word by $-2^{j-1}3^{s-l_j-1}$.
The period identity $B=(2^t-3^s)X_u$ therefore gives, exactly as in
[the earlier swap calculation](Sumset.md#3-what-an-equality-of-two-sums-would-force),

$$
           \sum_{j\in J,\ 0<j<t} b_j\,2^{j-1}3^{s-l_j-1}=0.       \tag{8}
$$

For a date $j$ in this sum define its normalized remaining total

$$
 P_j=\sum_{\substack{a\in J\\j\le a<t}}
                  b_a\,2^{a-j}3^{l_j-l_a}.
$$

It is an integer. Its denominator divides a power of three, while
(8) expresses it as the negative of the earlier sum with denominator
a power of two. This earlier sum also gives $3\mid P_j$, because
$l_j-l_a\ge1$ for all earlier dates in $J$.

We prove by backward induction that

$$
              |P_j|\le16,\qquad y_j\in\mathcal L
                                  \ \Longrightarrow\ P_j=b_j . \tag{9}
$$

At the last date $P_j=b_j$. Otherwise
$P_j=b_j+2^{j'-j}P_{j'}/3^{l_{j'}-l_j}$. The added term is
integral. In particular the indicated power of three divides $P_{j'}$.

* At gap five, $27\mid P_{j'}$ forces $P_{j'}=0$.
* At gap three, $9\mid P_{j'}$ leaves only $0,\pm9$. The added
  term is $0,\pm8$. If $y_j\in\mathcal L$, also
  $y_{j'}\in\mathcal L$, giving $|P_{j'}|=|b_{j'}|\le8$ and
  forcing zero.
* At gap two we have $y_j\notin\mathcal L$ and
  $y_{j'}\in\mathcal L$, so $|P_{j'}|\le8$. It is a multiple of
  three, and the added term has magnitude at most eight.

This proves (9). [`backward_bound`](../Collatz/Backward.lean)
checks the induction. Its phase variables can be integers by
using $w_j+\lfloor q(\epsilon+\eta)\rfloor$ for the phase,
$\lfloor q(g+\eta)\rfloor+\lfloor q(\epsilon+\eta)\rfloor$
for the width, and $qD,qE$ for the shifts. This preserves the
membership test for $J$ and the gap rules.

**Align one term with the minimum.** Take $j=t-i_u$.
Here $w_j=-u$, so $0<j<t$, $j\in J$ and $y_j\in[0,W-E]$.
By (6) and $x_t=m$ we have $h_{u,j}=0$. For each $v<u$,
$(w_j+v)/q\le-1/q$, so (5) forces $h_{v,j}=1$ by nonnegativity
of $z$. By (9), $3\mid b_j$. Subtracting $\sum c_v=0$ gives

$$
                 0\equiv -c_u+\sum_{v>u} c_v(h_{v,j}-1)\pmod3 .
$$

Starting at the greatest $u$ and descending gives $3\mid c_u$
for every $u$. Apply the same argument to the coefficients $c_u/3$.
Now $9\mid c_u$, while $|c_u|\le8$. Every coefficient vanishes.
Thus all eight-term sums are distinct up to order, with repetitions
allowed.

## 4. How many bits could encode these sums?

Take $K=k+6$. For each $u$ form a vector $H_u$ of the bits
$h_{u,j}$ at the $N$ dates in $J\cap[1,K]$.
If sums of eight vectors agree coordinate by coordinate, the
corresponding sums of heights agree modulo $2^K$. To see this,
apply the swap calculation to any whole number of periods with
total length greater than $K$. All terms through $K$ cancel, and
later terms contain $2^K$. The multiplier $2^{nt}-3^{ns}$ for
$n$ periods is odd, so it cancels modulo $2^K$.
Since $8b<2^K$, the height sums agree as integers. Section 3
then recovers their multiplicities. In particular all the $H_u$
are distinct.

We can bound $N$ without a large rounding loss. Put
$\gamma=10\sigma-6$. Since $0\le y_j<1$ and
$y_{j+10}=\{y_j-\gamma\}$,

$$
    [j\in J]\le [y_j<\gamma]=\gamma+y_{j+10}-y_j.
$$

Summing gives $N\le0.3093K+10$.

**A bound for a binary code.** Let $\mu$ be the uniform probability
on the $R$ vectors. The probability that two independent ordered
samples of eight vectors each have equal sums is at most $8!/R^8$
by uniqueness up to order. On the other hand, for any probability
on the $N$-dimensional binary cube, the same probability is at least

$$
                 \left(\frac{\binom{16}8}{2^{16}}\right)^N.
$$

For a proof, write
$\widehat\mu(\theta)=\sum_x \mu(x)\exp(2\pi i\langle x,\theta\rangle)$.
Orthogonality identifies the collision probability with
$\int_{[0,1]^N}|\widehat\mu|^{16}$. This is convex in $\mu$.
Reflecting any subset of coordinates $x_j\mapsto1-x_j$ preserves
the probability, since the same eight terms occur on each side.
Averaging the reflected laws gives the uniform law on the whole
cube, which therefore minimizes the probability. For that law the
bits are independent and the single-coordinate probability is
$\sum_{i=0}^8\binom8i^2/2^{16}=\binom{16}8/2^{16}$.

Combining these bounds, using $R\ge\epsilon q$ and
$2^{16}/\binom{16}8<2^{47/20}$, yields

$$
 (\epsilon q)^8\le 8!\,2^{47N/20},
          \qquad q^8<2^{151+0.735k}.                            \tag{10}
$$

This is where the binary wire improves on counting height sums
only by their numerical range.

## 5. A tighter elementary bound on the lcm

We need $\psi(n)=\log\operatorname{lcm}(1,\ldots,n)\le26n/25$.
Here is a finite certificate and proof for all positive integers.
It uses a weighted sum of factorials chosen by linear programming.
Only the integer weights and their checked inequalities are needed
to verify it.

Let $u_1,\ldots,u_{300}$ be the [listed integer weights](../checks/data/floor_weights.txt),
$a_j=ju_j$, $M=99998794$, $B=75000$, $A=\sum_j\max(0,a_j)$ and
$F(i)=\sum_j a_j\lfloor i/j\rfloor$.
[The script](../checks/floor_lcm.py) verifies

$$
 \begin{aligned}
 &\sum u_j=0,\quad \sum |a_j|\le77M,\quad
                \min_{1\le i\le B} F(i)=M,\\
 &-\frac{1}{M}\sum u_j\log j+
           \frac{1.111(M+A)}{M(B+1)}<1.035.
 \end{aligned}                                                    \tag{11}
$$

For larger $i$, $F(i)=-\sum a_j\{i/j\}\ge-A$. Define

$$
                Q(n)=\sum_{j=1}^{300} a_j\log(\lfloor n/j\rfloor!).
$$

In this sum the contribution of each prime power $p^v\le n$ is
$F(\lfloor n/p^v\rfloor)\log p$. Hence

$$
 Q(n)\ge M\psi(n)-(M+A)\psi(\lfloor n/(B+1)\rfloor)
$$

with $\psi(0)=0$. For $x\ge1$, comparing $\log x$ with its integral
gives
$|\log(\lfloor x\rfloor!)-(x\log x-x)|\le1+\log x$.
For $n\ge2^{18}$ the cancellation $\sum u_j=0$ therefore gives

$$
               Q(n)\le -n\sum u_j\log j+77M(1+\log n).
$$

Apply [the previous lcm estimate](CycleRange.md#4-the-elementary-least-common-multiple-bound)
$\psi(l)\le l\log(85)/4<1.111l$ for positive $l$ to the tail.
By (11), $\psi(n)<1.035n+77(1+\log n)\le1.04n$ on this range,
with the last comparison checked at $2^{18}$ and improving thereafter.

The script checks the smaller values by an upper sum of $\log p$
at each prime power. For the floor test it uses
$F(i)-F(i-1)=\sum_{j\mid i}a_j$. All logarithms are enclosed by
reducing to powers of two and a factor in $[1,2]$ and summing
$2\sum_{j=0}^{19}x^{2j+1}/(2j+1)$ for $x\in[0,1/3]$.
Rounding down in units of $2^{-60}$, the omitted tail is less
than one unit and the upper enclosure adds one more unit per term.

## 6. A finite contradiction

Use the degree 34 polynomial and the proof in
[Sumset, section 5](Sumset.md#5-counting-sums-and-separating-powers).
There $C=54000000000$ and $H=1788600993782400000000$.
The only change is the bound on the denominator. By section 5,

$$
 \operatorname{lcm}(1,\ldots,17n+1)\le4D_0^n,
                           \qquad D_0=48000000 .
$$

Take the least positive even $n$ with $(C/D_0)^n\ge8q$.
The same integral gives
$q\log2-r\log3\ge1/(48(D_0H)^n)$.
Now $(D_0H)^2<(C/D_0)^{19}$ and $48(D_0H)^2 8^{10}<2^{240}$,
so by (2),

$$
             m<2^{240}q^{21/2}.
$$

Since $2^k\le2m$, (10) gives
$q^{8-0.735\cdot21/2}<2^{151+0.735\cdot241}$, hence $q<2^{1536}$.

For completeness, given $q\le2^e$ take coprime $a,b'$ with
$b'>2^e$ and $2^{e+1}|a\log3-b'\log2|<\log3$. Then $aq-b'r\ne0$.
As in [the previous contraction](Sumset.md#6-closing-the-finite-gap),
$b'(q\log2-r\log3)>\tfrac12\log3>\tfrac12$, so
$m<2^{e+1}b'/3$. Its floored upper bound gives a bound $k_0$ on
the bit length. Equation (3) then bounds
$q^{80}\le51^{80}2^{27(k_0-3)}$. The certified sequence of
exponents $e$ is

$$
 1536,\ 1043,\ 710,\ 485,\ 334,\ 231,\ 161,\ 115,\
                  83,\ 63,\ 48,\ 38,\ 31,\ 27,\ 24,\ 21 .
$$

[The exact checks](../checks/eight.py) use 4096-bit enclosures of
$\log2,\log3$ and verify every rational candidate independently.

To finish, bracket $p$ by the following pairs $a/b'<p<c/d$.

| Bound on $q$ | Lower end | Upper end | Consequence |
| ---: | ---: | ---: | ---: |
| $2^{21}$ | $190537/301994$ | $(7\cdot190537+111202)/(7\cdot301994+176251)$ | $m<2^{40}$ |
| $301993$ | $79335/125743$ | $111202/176251$ | $m<2^{35}$ |

Each pair satisfies $cb'-ad=1$ and $b'+d$ exceeds the bound on
$q$. A fraction strictly between them has denominator at least
$b'+d$ by cross multiplication. Thus $\sigma\le a/b'$ in each
row when applicable. This gives the stated consequences using

$$
 \log2-(a/b')\log3\le\log2-\sigma\log3<0.631/(3m).
$$

The first row gives $k\le40$, hence $q\le t<301994$ by (3).
The second row contradicts $k\ge36$, finishing the proof.

The limiting width in this argument occurs at $W=2E-2D$.
Then two gaps of two can be separated by just two gaps of three,
before the next five-step gap. This is exactly where the low arcs in
section 2 can meet the region that starts a two-step gap.
