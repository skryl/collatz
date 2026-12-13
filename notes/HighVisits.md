# How often must a cycle leave the low interval?

**Theorem.** In a positive integer shortcut cycle of least period $t$
and minimum $m>1$, the number of visits in a period to heights strictly
greater than $13m/4$ is **greater than $t/10000$**.

This strengthens the [range bound](CycleRange.md). The argument is
on paper. It uses the finite integer comparisons in
[cycle_gap.py](../checks/cycle_gap.py) and
[visit_gap.py](../checks/visit_gap.py) and the
[64-bit Lean certificate](../Collatz/Wide.lean).

## 1. Coding occasional high visits

Call a position low when $x_i\le13m/4$ and high otherwise. Use the
notation of [CycleRange, section 2](CycleRange.md). In particular
$p=\log_3 2$, $g=\log_3(13/12)$, $k$ is the bit length of $m$,
$K=k+2$ and $z_i=\log_3(x_i/m)$. Suppose the fraction $v$ of high
positions is at most $1/10000$. There are $U=(1-v)t$ low starts.

Partition **only the low starts** by the label
$r_i=\lfloor Dz_i\rfloor$. If $x_{i+j}$ is low, its cumulative
odd count $a_{i,j}$ lies in

$$
           [pj-r_i/D-\xi,\ pj-r_i/D+1+g],                       \tag{1}
$$

where $\xi=1/D$ plus a bound for the additive logarithmic error
through $K$ steps. This follows from the same identity as before,
since **every** height is at least $m$ even when some exceed the
upper wall. Denote by $h_r$ the number of dates $1\le j\le K$
for which the interval in (1) contains two integers. We shall have
$g+\xi<1$. At every such date $z_{i+j}$ modulo one belongs to the
arc $[-\xi,g+\xi]$, even when the actual position is high. Indeed
the residue of $z_{i+j}$ is determined by $z_i-pj+\delta_{i,j}$
modulo one regardless of the cumulative count.

Suppose the arc occupies a fraction at most $f$ of **all** cycle
positions. The bound on visits to this arc will use only the lower
wall. Write $B_i\subset\{1,\ldots,K\}$ for the dates at which
$x_{i+j}$ is high. Summing over low starts gives

$$
    \sum_{i\ {\rm low}}h_{r_i}\le K f t,\qquad
    \sum_{i\ {\rm low}}|B_i|\le Kvt.                            \tag{2}
$$

Given the label $r$ and the entire set $B$ of high dates there
are at most $2^{h_r+|B|}$ possible low starts. To see this, read the
dates in order. At each low date, give the cumulative count using
at most one bit on ambiguous dates. At a high date, give just the
preceding parity, since the previous cumulative count is already
known. The recovered counts fix the length-$K$ word and hence the
start. Only low starts are being decoded, so they all fit below $2^K$.

Assign each low start the positive weight

$$
  w_i=2^{-h_{r_i}}(\beta/2)^{|B_i|}(1-\beta)^{K-|B_i|},
      \qquad \beta=2^{-13}.
$$

Summing these weights first at a given label and set, then over
all sets, gives at most one per label by the binomial theorem.
If there are at most $2^b$ labels, the arithmetic-geometric mean
inequality implies

$$
 \log_2 U
 \le b + U^{-1}\sum_{i\ {\rm low}}(-\log_2 w_i)
 \le b + \frac{K}{1-v}
            \big(f+14v-\log_2(1-\beta)\big).
$$

The sign in the last bracket comes from the cost of all the
unmarked dates. Both $-\log_2(1-\beta)$ and $-\log_2(1-v)$ are
less than $1/5000$. Consequently

$$
     \log_2 t
       \le b+\frac1{5000}
        +K\,\frac{10000}{9999}\left(f+\frac{16}{10000}\right).  \tag{3}
$$

## 2. Excluding large minima

For $k>46$ take $D=2^{14}$, $b=15$ and $q=1054$. The logarithmic
error through either $K$ or $q$ steps is still below $10^{-7}$
since $m\ge 2^{46}$. The grid bound
[CycleRange (5)](CycleRange.md) applies verbatim. It counts visits
to an arc modulo one using $0\le\delta_{i,j}\le j/(3m\log3)$.
There is no upper bound on the heights in this use of the grid.
Thus $f=77/1054$ suffices, and (3) yields

$$
                   \log_2 t < 16+\frac{747}{10000}(k+2).         \tag{4}
$$

The power separation proof in [CycleRange, sections 3–4](CycleRange.md)
also uses no upper wall. It gives $m<2^{90}t^{40/3}$.
The slope product is $0.996<1$, and substituting (4) forces
$k<80000$.

Use the same rational approximation test as in
[CycleRange, section 5](CycleRange.md), now with
$e=16+\lceil747(k_{\rm bound}+2)/10000\rceil$. The integer checks
in [visit_gap.py](../checks/visit_gap.py) enclose the logs in units
of $2^{-16384}$ and verify each pair of coprime integers $r,q$ with
$q>2^e$ and $2^{e+1}|r\log3-q\log2|<\log3$.

| Current bit bound | $e$ | Bits in $q$ | Next bound |
| ---: | ---: | ---: | ---: |
| 80,000 | 5,993 | 6,008 | 12,001 |
| 12,001 | 913 | 928 | 1,841 |
| 1,841 | 154 | 169 | 323 |
| 323 | 41 | 54 | 95 |
| 95 | 24 | 38 | 62 |
| 62 | 21 | 24 | 45 |

This contradicts $k>46$.

## 3. The remaining minima

For $4096\le m<2^{46}$ we have $13\le k\le46$. Use $D=128$,
$b=8$, $q=19$. The error through $K$ steps is below $1/800$,
since $(k+2)/(3\cdot2^{k-1})$ decreases and is already small
enough at $k=13$. Through 19 steps the error is below $1/640$.
Set $\xi=1/128+1/800$. The checked inequalities

$$
 0<12-19p<1/80,\qquad 19(g+2\xi+1/80+1/640)<2
$$

give at most two visits to the arc in every 19 positions.
Take $f=2/19$ in (3) to obtain

$$
             \log_2 t <8+1/5000+48\cdot107/1000<66/5.
$$

This gives $t<10000$. If $m<4096$ instead, there are at most
$9m/4+1$ distinct low states, and $t\le(9m/4+1)/(1-v)<10000$
again. In either case $vt$ is an integer strictly below one,
so there are no high positions. This contradicts
[`wide_exit`](../Collatz/Wide.lean) at the cycle minimum.

The proof only uses the supposed upper bound on the *frequency*
of high states. Their heights, and the lengths of individual runs
at high altitude, were unrestricted.
