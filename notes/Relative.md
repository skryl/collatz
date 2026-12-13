# Relative counts for Collatz survival at a proportional delay

Let $T$ be the shortcut map, $p_*=\log_3 2$, and
$H_*=h_2(p_*)=0.9499555\ldots$, with $h_2$ binary entropy.
For a word $w$ let $s_j$ be the number of ones among its first $j$
bits. Write

$$
 \mathcal F_N=\{w\in\{0,1\}^N:3^{s_j}\ge2^j\ (0\le j\le N)\},
 \qquad f_N=|\mathcal F_N|.
$$

These are the safe words. Their counts can be obtained by a Pascal
recurrence deleting the forbidden states at each time. Write
$\sigma(n)=\inf\{j\ge1:T^j(n)<n\}$, with the empty infimum infinite.

**Theorem (paper proof).** For each fixed $A>0$ there is a $c>0$
such that, for all integers $0\le d\le cN$ and every interval $I$
of $2^{N-d}$ consecutive nonnegative integers,

$$
 \#\{n\in I:\sigma(n)>N\}
       =2^{-d} f_N\big(1+O_A(N^{-A})\big).                       \tag{1}
$$

The same relative formula holds for safe starts, and for starts with
at least $p_*N$ odd inputs if $f_N$ is replaced by the binomial tail
$\sum_{j\ge p_*N}\binom Nj$. For some fixed $c>0$ and $0\le d\le cN$
the rank over any field of the live input-to-height matrix satisfies

$$
 \operatorname{rank}P_{I,N}\asymp
             2^{-d} f_N\asymp 2^{H_*N-d}N^{-3/2}.                \tag{2}
$$

For the shell $I=[2^k,2^{k+1})$ take $N=k+d$. This includes a
positive fixed fraction of extra steps. The slope here is unspecified
and may be very small. The [exponential-rate estimate](Rate.md)
has the explicit range $d/k<1/256$ at the cost of a larger
subexponential error. Neither estimate implies that a given start
eventually descends.

The main ingredients of this argument are [Spread](Spread.md),
[Phases](Phases.md) and [HighMoments](HighMoments.md).
For related relative counts at smaller delays, see
[Weaver and Wren, paper 91](https://rstation.ai/problems/collatz/papers/91/v1).
The argument here uses the Subspace Theorem and is ineffective.
The rank implication uses the same offset statistic as [Width](Width.md).

## 1. An interval comparison with a relative error

Let $\nu$ be a finite positive measure of mass $M$ on the circle
and let $I$ be any arc of length $l$. Put
$E_H=\sum_{0<|h|\le H}|\widehat\nu(h)|$ and $\delta=H^{-1/2}$.
For $H\ge16$,

$$
             |\nu(I)-lM|\ll\delta M+(l+2\delta)E_H.               \tag{3}
$$

Indeed the Fejér kernel $H^{-1}|\sum_{j=0}^{H-1}e(jx)|^2$ has
integral one, frequencies of absolute value below $H$ and Fourier
coefficients bounded by one. Its mass at distances at least $\delta$
from zero is at most $1/(2H\delta)$ by the geometric sum and
$|\sin(\pi x)|\ge2\|x\|$. Enlarge the arc by $\delta$ on each
side, using the whole circle if necessary, and convolve its indicator
with the kernel. On $I$ this is at least $1-\delta/2$.
Integrating against $\nu$ gives the upper bound, as each nonconstant
Fourier coefficient of the enlarged indicator is at most its length.
Shrinking the arc at both ends instead gives a function at most
$\delta/2$ off $I$ and at most one everywhere. This gives the lower
bound, using the empty arc if needed. Endpoint conventions do not matter.

## 2. Applying the comparison to words

Use the product law of mean $p_*$. Under a prescribed total $s$,
each word has mass

$$
        2^{-H_*N}\exp\big(\lambda(s-p_*N)\big),
      \qquad \lambda=\log(p_* /(1-p_*))>0.                       \tag{4}
$$

Let $E$ specify this total, optionally with safety and one prefix
count as in [Spread](Spread.md), and let $X$ be the decoded residue.
For any fixed $B>0$ the pushforward of $\mathbf1_E$ times the
product law under $X/2^N$ has $E_H=O_B(N^{-B})$ for
$H=\lfloor2^{c_0N}\rfloor$ with $c_0=c_0(B)>0$.
Take $d\le c_0N/4$. Membership of $X$ in the residue image of the
given integer interval is one circular arc of length $l=2^{-d}$,
taken half open. The arc may wrap around zero. By (3),

$$
 \Pr(E,\ X\in I\bmod 2^N)=2^{-d}\big(\Pr(E)+O_B(N^{-B})\big).     \tag{5}
$$

The error here is absolute inside the parentheses. It is uniform
even for very rare prefix counts. The residue map is bijective on
words of length $N$, and each residue in the interval occurs once.

Divide by (4) and sum (5) over $s\ge p_*N$. The resulting count
has error $O_B(2^{H_*N-d}N^{-B})$ since the factors
$\exp(-\lambda(s-p_*N))$ have bounded sum. The local binomial lower
bound and rotation argument in [Width, section 3](Width.md) give
$f_N\gg2^{H_*N}N^{-3/2}$. Take $B>A+2$ for the claimed relative
error, both for the safe event and the terminal count alone.

All safe starts survive. If a survivor of height $n$ has a first
unsafe prefix at $j\le N$, its affine offset through that time is
at most $j3^{s_j}/3$ by the slope inequalities at all earlier
steps. Hence

$$
         (2^j-3^{s_j})n\le j3^{s_j}/3.
$$

The [power separation bound](Gap.md) gives
$1-3^{s_j}/2^j\gg (1+j)^{-C}$ for an absolute constant $C$.
All such $n$ are polynomially bounded in $N$. Even in an interval
beginning at zero, these exceptions are absorbed by the error in
(1), reducing $c$ if necessary. This proves (1) for actual heights.

## 3. Keeping distinct final heights

Let $F$ prescribe safety and total $s=\lceil p_*N\rceil$.
Write $S_j=s_j-p_*j$. Equation (5) and the lower bound used above
give $\Pr(F,X\in I\bmod2^N)\gg 2^{-d}N^{-3/2}$.
For the normalized affine offset,

$$
       D(w)=\frac{B(w)}{3^s}
            =\frac13\sum_{j<N:\,w_j=1} 3^{-S_j},
$$

the two-sided walk estimates in [Width, section 3](Width.md) give

$$
 \mathbb E\left[\mathbf1_F\sum_{j<N}3^{-S_j}\right]\ll N^{-3/2}.
$$

Indeed for $S_j\in[v,v+1)$ with $v$ a nonnegative integer, the
probability of this bin and $F$ is at most
$C(v+3)^2((j+1)(N-j+1))^{-3/2}$. Multiply by $3^{-v}$ and sum.
Apply (5) at each $j$ and each possible value of $s_j$ on $F$.
There are $O(N^2)$ such choices and the weights $3^{-S_j}$ are
at most one. Taking $B=6$ shows that the restricted expectation
of $\mathbf1_F D$ on the interval is $O(2^{-d}N^{-3/2})$.

Thus at least half of the resulting inputs have $D$ bounded by
an absolute constant. Within this fixed total every endpoint equals
$3^s(n+D)/2^N$. Inputs sharing an endpoint must differ by at most
that constant. There are therefore $\gg2^{H_*N-d}N^{-3/2}$
distinct endpoints. Nonzero rows are coordinate vectors, so the
rank equals their number of distinct endpoints. The upper bound
follows from (1) and $f_N\ll2^{H_*N}N^{-3/2}$ in [Width](Width.md).
This proves (2).

## 4. The next bits on actual surviving trajectories

The same estimate gives a conditional statement about the next
steps of the surviving starts. Fix $A>0$. For a possibly smaller
$c>0$, suppose $d+t\le cN$. Draw a start uniformly from the interval
of $2^{N-d}$ consecutive integers, conditional on $\sigma(n)>N$.
For **every** prescribed length-$t$ parity word $v$,

$$
 \Pr\big(\mathrm{code}(T^N(n),t)=v\mid\sigma(n)>N\big)
             = 2^{-t}(1+O_A(N^{-A})).                            \tag{6}
$$

The same formula holds if we condition on safety through time $N$.
This is a relative estimate even for individual words of exponentially
small mass. It can be summed over any specified collection of words.

To see this, let $b$ decode $v$ modulo $2^t$. For a fixed prefix $w$
of length $N$ with $s$ ones and offset $B(w)$, the full requirement
on the starting integer is precisely

$$
 3^s n+B(w)\equiv2^N b\pmod{2^{N+t}}.
$$

The equivalence in terms of nonnegative integer multiples, and
uniqueness modulo the enlarged period, are checked in
[Continuation.lean](../Collatz/Continuation.lean).
Reduction modulo $2^N$ gives the prescribed prefix by parity
bijection, and division by $2^N$ then gives the required next
input modulo $2^t$. Thus the full starting residue is

$$
     X_t+2^N b[3^{-s}]_{2^t}\pmod{2^{N+t}},\qquad
     X_t=[-3^{-s}B(w)]_{2^{N+t}}.
$$

The translation depends only on the prescribed count and the
selected future word. The first estimate of [Spread](Spread.md)
applies at precision $t$. Replace the arc length in (5) by
$2^{-d-t}$ and translate the arc by the displayed amount in
normalized coordinates. Summing exactly as before gives
$2^{-d-t}f_N(1+O_A(N^{-A}))$ for the numerator count, with uniform
error in $v$. The polynomially many small starts are again negligible.
Divide by (1) to obtain (6).

The conditioning is on prior survival alone. It would be invalid to
iterate (6) while also conditioning on the complete earlier itinerary.
For example, in an interval of width $2^{N-d}$ that itinerary can
already identify a single start. The problem of excluding one
permanent row therefore remains.
