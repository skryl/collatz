# Sums of nearby cycle states

For $T(x)=x/2$ on even inputs and $T(x)=(3x+1)/2$ on odd inputs,
write $m$ and $b$ for the minimum and maximum of one positive
integer cycle.

**Theorem.** If $m>1$, then

$$
                  b>4m-\frac{m^{1-1/1024}}{1000}.                 \tag{1}
$$

In particular $b>3.999m$. The ratio in (1) tends to four with $m$.
The result does not exclude cycles reaching much higher or an
orbit that tends to infinity.

The key point is an **additive restriction**. If the range were
too small, a set of nearby states would have *all* its sums of
thirteen terms distinct up to permutations, including sums with
repetitions. There would be too many sums for their numerical range.
Here is why a collision is hard. The parity network would have to
cancel signed differences of local swaps. The binary wire forces
the cancellations into blocks of at most three dates. The ternary
wire then prescribes a ratio $8/9$ inside each block. Read the
same data in order of height phase and this ratio forces a
polynomial of impossibly small degree to have a particular root.

**Proof status.** This is a paper argument. [Sums.lean](../Collatz/Sums.lean)
checks the signed block arithmetic, [Wide.lean](../Collatz/Wide.lean)
proves the small-height exclusion and [sumset.py](../checks/sumset.py)
verifies the numerical inequalities using integers. The separation
argument also uses the elementary least-common-multiple estimate in
[CycleRange, section 4](CycleRange.md#4-the-elementary-least-common-multiple-bound)
and its [certificate](../checks/cycle_gap.py).

## 1. The two clocks

Assume (1) fails. Write $k=\lfloor\log_2 m\rfloor+1$. By
[`four_exit`](../Collatz/Wide.lean), every $1<n<2^{35}$ leaves
$[n,4n]$ in at most 53 steps. This uses the two affine inequalities
of [the earlier finite check](CycleRange.md#6-the-64-bit-certificate)
with upper wall $4n$, 35 input bits and 18 further steps.
Consequently $k\ge36$.

Take $x_i=T^i(m)$ with indices extended periodically, least period
$t$, $s$ odd inputs per period and $s/t=r/q=\sigma$ in lowest
terms. In particular $q$ divides $t$. Write

$$
 p=\log_3 2,\qquad g=\log_3((4-m^{-1/1024}/1000)/3),\qquad
 z_i=\log_3(x_i/m)\in[0,1+g].
$$

For $j\ge0$ let $a_{i,j}$ count odd inputs in the $j$ steps from
$i$ and put

$$
 \delta_{i,j}=
   \sum_{\substack{0\le u<j\\x_{i+u}\ {\rm odd}}}
         \log_3(1+1/(3x_{i+u})).
$$

Then

$$
 z_{i+j}=z_i+a_{i,j}-pj+\delta_{i,j},\qquad
 0\le\delta_{i,j}\le j/(3m\log3).
$$

Here $\log$ without a subscript is natural. Going around the cycle gives

$$
 0< p-\sigma=\delta_{0,t}/t<1/(3m),\qquad
                 0<q\log2-r\log3<q/(3m).                         \tag{2}
$$

In particular $0.63092<\sigma<p<0.63093$. The only use of the full
period $t$ in the next estimate is to make the errors small uniformly
over an entire circuit.

**Period bound.** We have

$$
                      t\le91\cdot 2^{7(k-4)/24}.                 \tag{3}
$$

Here are the details. Set $K=k-4$ and label a start by
$u=\lfloor72z_i\rfloor$. There are at most 91 labels since
$1+g\le2p<1.262$. Two heights with the same label differ by
less than $4m(\log3)/72<m/16<2^K$ by the mean value theorem.
Their first $K$ parities therefore distinguish them by the
[input bijection](../Collatz/Boundary.lean).

As in [the label count](CycleRange.md#2-counting-the-bits-left-undetermined),
put $\xi=1/72+10^{-7}$. For $1\le j\le K$ the possible integers
$a_{i,j}$ lie in $[pj-u/72-\xi,pj-u/72+1+g]$. Indeed the error
$\delta_{i,j}$ is below $10^{-7}$ for $j\le\max(K,1054)$.
If there are two integers, the phase of $z_{i+j}$ modulo one lies
in $[-\xi,g+\xi]$. In any 1054 consecutive positions, the phases
are a translated $1054$-point grid with one-sided displacements
of at most $1/25000+10^{-7}$, since $0<665-1054p<1/25000$ and
$\gcd(665,1054)=1$. Thus the arc receives at most 306 visits since

$$
           1054(0.262+2\xi+1/25000+10^{-7})<306.
$$

If label $u$ occurs $t_u$ times and has $h_u$ ambiguous dates, then
$t_u\le 2^{h_u}$ since the cumulative counts determine the word.
Averaging visits over cyclic translates gives
$\sum t_u h_u/t\le306K/1054<7K/24$. Convexity gives
$2^{-7K/24}\le\sum t_u 2^{-h_u}/t\le91/t$, proving (3).

Put

$$
 \rho=2^{-k/1024},\qquad \eta=10^{-6}\rho,\qquad
                 \epsilon=10^{-4}\rho.
$$

By (3), $t/(3m)<\eta$ at $k=36$ and the comparison improves as $k$
increases. Define $\Delta_i=\delta_{0,i}-i(p-\sigma)$ for $i\ge0$.
It is periodic by (2), and $|\Delta_i|<\eta$ by considering
$0\le i<t$. If $v_i$ is the residue of $-ri$ in $[0,q)$, then

$$
                          z_i\equiv v_i/q+\Delta_i\pmod1.         \tag{4}
$$

The $v_i$ visit every residue exactly $t/q$ times per period.
Finally, from the assumed failure of (1) and $\log3<1.1$,

$$
 g\le 2p-1-\rho/4400,\qquad
                 g+\epsilon+2\eta < 2\sigma-1 .                 \tag{5}
$$

Indeed $m^{-1/1024}>\rho$ and $\log(1-x)\le-x$. In the last
comparison $p-\sigma<\eta$ and $104\eta<\rho/4400$.

## 2. The set of states

Let $v_*=\lfloor q/2\rfloor$, $R=\lfloor\epsilon q\rfloor+1$.
For each $u=0,\ldots,R-1$ choose a time $i_u$ with $v_{i_u}=v_*+u$,
and write $X_u=x_{i_u}$. From $0.63092<r/q<0.63093$ we have $q>10$.
The chosen phases are between $0.4$ and $0.501$, so (4) has only
one possible lift there. In particular

$$
 z_{i_u+j}=(v_*+u)/q+a_{i_u,j}-\sigma j+\Delta_{i_u+j}.           \tag{6}
$$

For each $j$ take the unique integer $l_j$ for which

$$
 w_j=v_*-rj+q l_j,\qquad
       -\epsilon-\eta\le w_j/q<1-\epsilon-\eta .
$$

Then $l_0=0$, $l_t=s$, and $l_{j+1}-l_j$ is zero or one. These
increments form a reference parity word of length $t$. By (6),

$$
 z_{i_u+j}=(w_j+u)/q+h_{u,j}+\Delta_{i_u+j},
                   \qquad h_{u,j}=a_{i_u,j}-l_j.
$$

The bounds on $w_j,z_{i_u+j}$ give $-1<h_{u,j}<2$.
The bit $h_{u,j}$ must vanish off the set

$$
 J=\{j\in[0,t]\cap\mathbb Z:
                    -\epsilon-\eta\le w_j/q\le g+\eta\}.
$$

Neither endpoint $0,t$ belongs to $J$. For $j\in J$, the preceding
and following phase representatives are $w_j/q+\sigma$ and
$w_j/q+1-\sigma$. Both are inside the chosen interval of
representatives. Thus $l_{j-1}=l_j$ and $l_{j+1}=l_j+1$.

**Spacing.** The interval defining $J$ has length less than
$2\sigma-1$ by (5). The distances of $\sigma,2\sigma,4\sigma$ to
the nearest integer are all at least this large. No two dates in
$J$ differ by $1,2,4$. At distance three the only possible change
of representatives is

$$
                w_{j+3}-w_j=d=2q-3r,\qquad l_{j+3}=l_j+2.
$$

Since $d/q>0.107$ and the interval has length below $0.262$,
a run of consecutive gaps of three has at most three dates.
Partition $J$ into maximal such blocks. The gap from the last
date of one block to the first date of the next is at least five.

## 3. What an equality of two sums would force

Suppose two sums of thirteen of the $X_u$ agree. Subtract their
multiplicities to get integers $c_u$ with

$$
 \sum_u c_u X_u=0,\qquad \sum_u c_u=0,\qquad
                         \sum_{c_u>0} c_u\le13 .
$$

Set $D_j=\sum_u c_u h_{u,j}$. Thus $|D_j|\le13$.
For a word with $s$ ones and cumulative counts $a_j$, its affine
offset is

$$
 B=\sum_{j:\ a_{j+1}-a_j=1}2^j3^{s-a_{j+1}},
                   \qquad 2^t T^t(X)=3^s X+B
$$

when the word is read from $X$. See [the word identity](Words.md).
The word read from $X_u$ is obtained from the reference word by
changing `01` to `10` at positions $j-1,j$ wherever $h_{u,j}=1$.
These pairs are disjoint by spacing. Each change subtracts exactly
$2^{j-1}3^{s-l_j-1}$ from $B$. Since $T^t(X_u)=X_u$, summing the
offsets with coefficients $c_u$ gives

$$
             \sum_{j\in J} D_j\,2^{j-1}3^{s-l_j-1}=0.             \tag{7}
$$

Take the first remaining block of $n$ dates, starting at $j$.
Factor $2^{j-1}$ and the smallest power of three in that block
out of its contribution. The part left is one of

| Dates | Signed value | Required divisor |
| ---: | --- | ---: |
| $1$ | $D_j$ | $32$ |
| $2$ | $9D_j+8D_{j+3}$ | $256$ |
| $3$ | $81D_j+72D_{j+3}+64D_{j+6}$ | $2048$ |

The next block starts at least $3(n-1)+5$ positions later, so
$2^{3(n-1)+5}$ divides this value by (7) and oddness of the
removed power of three. For the last block the value is already zero.

In all three rows **divisibility forces equality to zero**. The first
two follow by size. In the last, $D_j$ is a multiple of eight
and $|D_j|\le13$. Thus $9D_j/8+D_{j+3}$ is an integer of magnitude
at most 22, itself a multiple of eight by the same congruence. Its
magnitude is at most 16. After two divisions by eight the last
value has magnitude at most $9\cdot16/8+13=31$ and is divisible by
32. The three [block lemmas](../Collatz/Sums.lean) check this
directly. The choice of thirteen matters since
$81\cdot8+72\cdot7+64\cdot14=2048$.

Remove this zero block and repeat. This permits cancellations
such as $(8,-9)$ inside one block. The useful conclusion is that
with $\alpha=(8/9)^{1/d}$ we have

$$
                        \sum_{j\in J}D_j\alpha^{w_j}=0 .          \tag{8}
$$

Indeed successive exponents within a block increase by $d$.
The table gives exactly the evaluation at $\alpha^d=8/9$ after
clearing the denominators.

## 4. Reading the same array by phase

We show (8) forces $c_u=0$ for every $u$. Write $L=t/q$.
For any integer $w$ let

$$
 U(w)=
 \begin{cases}
 L & w/q<-\eta,\\
 \#\{i\in[0,t)\cap\mathbb Z:\ v_i\equiv w\pmod q,\
                 z_i=1+w/q+\Delta_i\} & -\eta\le w/q\le g+\eta,\\
 0 & w/q>g+\eta .
 \end{cases}
$$

This counts the upper lift at a given phase and extends the count
by its forced values. In particular $0\le U(w)\le L$. For every
integer $w$,

$$
             \sum_{\substack{j\in J\\w_j=w}} D_j
                        =\sum_{u=0}^{R-1} c_u U(w+u).             \tag{9}
$$

To see this inside the interval defining $J$, the dates with $w_j=w$
give all $L$ times in a single residue class modulo $q$. Translating
these dates by $i_u$ modulo $t$ gives exactly the times with phase
$w+u$ modulo $q$. Equation (6) shows $h_{u,j}=1$ precisely on the
upper lift. If $(w+u)/q<-\eta$ that lift is forced by nonnegativity,
and if $(w+u)/q>g+\eta$ it is impossible. For $w$ outside the
interval, all the $U(w+u)$ are the same constant, so both sides
vanish. This also handles $L>1$ without any assumption about how
the lifts vary between laps of the reduced rotation.

Set $V(w)=U(w)-U(w+1)$, a finitely supported sequence. Multiplying
(8) by $1-\alpha^{-1}$ and using (9) gives

$$
  0=\left(\sum_u c_u\alpha^{-u}\right)
                 \left(\sum_{w\in\mathbb Z} V(w)\alpha^w\right).
$$

Only finite sums occur here. One first differences the right side
of (9) in $w$, then interchanges the sums. The second factor is
positive. Choose $A<B$ with $U(w)=L$ on $w\le A$ and $U(w)=0$ on
$w>B$. Since $0<\alpha<1$,

$$
 \sum_w V(w)\alpha^w
    =L\alpha^A-(1-\alpha)\sum_{w=A+1}^B U(w)\alpha^{w-1}
    \ge L\alpha^B>0.
$$

The degree of $\alpha$ over the rationals is $d$. Indeed if its
minimal polynomial has degree $e$, all its roots have modulus
$\alpha$ since they solve $Y^d=8/9$. The absolute value of its
monic constant coefficient is $\alpha^e$, a rational. Taking the
prime valuations at two and three of $(\alpha^e)^d=(8/9)^e$ gives
$d\mid3e$ and $d\mid2e$. Thus $d\mid e$ and $e=d$.

Multiplication of the first factor by $\alpha^{R-1}$ now gives a
vanishing polynomial of degree at most $R-1\le\epsilon q<d$. Its
coefficients are zero, as claimed.

## 5. Counting sums and separating powers

All the multisets of thirteen chosen states give distinct positive
integer sums at most $13b<52m$. Thus

$$
 \frac{(\epsilon q)^{13}}{13!}\le\binom{R+12}{13}<52m,\qquad
                    q^{13}<2^{211+13k/1024} m .                 \tag{10}
$$

We need a modest improvement of the power separation used for the
[earlier bound](CycleRange.md#3-separating-powers-of-two-and-three).
In the notation of (2) we will show

$$
            q\log2-r\log3>2^{-240}q^{-35/3},
                  \qquad m<2^{240}q^{38/3}.                    \tag{11}
$$

Use the degree 34 polynomial

$$
 P(x)=(x-2)^8(x-3)^{13}(x-4)^9(5x-12)^3(11x-24).
$$

Set $C=54000000000$, $D=160000000$, $H=1788600993782400000000$.
The [integer checks](../checks/sumset.py) certify

$$
 \begin{aligned}
 C|P(x)|&\le x^{17}\quad (2\le x\le4),&
      |P(-3)|&=H\cdot3^{17},\\
 12^{17-i}&\mid [x^i]P\quad (0\le i<17),&
                        85^{17}&<D^4,\\
 (DH)^3&<(C/D)^{35},&
                 48(DH)^2 8^{12}&<2^{240}.
 \end{aligned}
$$

For the interval check put $x=(u+(u+1)y)/(100(1+y))$, $y\ge0$,
for each $u=200,\ldots,399$. The script checks strict positivity of
all coefficients of $x^{17}\pm CP(x)$ after multiplying by
$[100(1+y)]^{34}$. Continuity covers the endpoints.

For completeness, take the least positive even $n$ with
$(C/D)^n\ge8q$. Use $F=(x-3)P(x)^n$ and let $a=[x^{17n}]F$.
All roots are positive and $34n+1-17n$ is odd, so
$a<0$ and $|a|\le6H^n$. Put $I_1,I_2$ equal to the integrals
of $F(x)/x^{17n+1}$ over $[2,3]$ and $[3,4]$ respectively.
Then $I_1<0<I_2$, and

$$
 I=(q-2r)I_1+(q-r)I_2\in(0,q C^{-n})
$$

because $r<q<2r$ and $\int_2^4 dx/x<1$.
Let $M=\operatorname{lcm}(1,\ldots,17n+1)\le4D^n$ by
[the elementary bound](CycleRange.md#4-the-elementary-least-common-multiple-bound).
Termwise integration gives
$M(I-a(q\log2-r\log3))\in\mathbb Z$. Indeed every negative endpoint
power is cleared by $12^{17n-i}\mid[x^i]F$ for $i<17n$.
The remaining nonlogarithmic denominators divide $M$.
The logarithms combine as
$(q-2r)\log(3/2)+(q-r)\log(4/3)=q\log2-r\log3$.

The integer is positive by signs and $MI\le1/2$. Hence

$$
 q\log2-r\log3\ge 1/(2M|a|)\ge 1/(48(DH)^n).
$$

Since $n<2+\log(8q)/\log(C/D)$ the certified inequalities prove
(11), using (2) for the second part.

By (10), (11) and $2^k\le2m$ we get

$$
 q^{13-(38/3)(1+13/1024)}<2^{211+240+241\cdot13/1024}.
$$

At $q=2^{3072}$ the left side is $2^{530}$ and already larger
than the right. Thus $q<2^{3072}$.

## 6. Closing the finite gap

Given $q\le2^E$, find coprime $a,b'$ satisfying

$$
             b'>2^E,\qquad 2^{E+1}|a\log3-b'\log2|<\log3 .
$$

As in [the rational separation step](CycleRange.md#5-removing-the-finite-gap-in-the-exponents),
$aq-b'r$ is a nonzero integer. Positivity in (2) gives

$$
 b'(q\log2-r\log3)
      =(aq-b'r)\log3-q(a\log3-b'\log2)>\tfrac12\log3>\tfrac12 .
$$

Thus $m<2^{E+1}b'/3$. The bit length $K_0$ of
$\lfloor 2^{E+1}b'/3\rfloor$ bounds $k$. If $K_0>35$, (3)
bounds $q^{24}$ by $91^{24}2^{7(K_0-4)}$ and gives a new $E$.
The script uses continued fractions to find candidates, checks
the inequalities with 6656-bit integer log enclosures and verifies
every contraction.

| $E$ | Bits in $b'$ | $K_0$ | $E$ | Bits in $b'$ | $K_0$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3072 | 3076 | 6148 | 56 | 58 | 113 |
| 1799 | 1801 | 3600 | 39 | 41 | 79 |
| 1056 | 1057 | 2113 | 29 | 30 | 58 |
| 622 | 624 | 1245 | 23 | 25 | 47 |
| 369 | 372 | 741 | 20 | 24 | 44 |
| 222 | 223 | 445 | 19 | 24 | 43 |
| 136 | 138 | 273 | 18 | 19 | 36 |
| 85 | 88 | 173 | 16 | 17 | 33 |

The last column contradicts $k\ge36$. This proves (1).

The strict gap in (5) is used to rule out dates two steps apart.
At the exact wall $4m$ that exclusion no longer follows. Such a
pair can carry the ratio $4/3$ in place of $8/9$, so one would
need an additional argument to go through this wall.
