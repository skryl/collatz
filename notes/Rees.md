# Odd endpoints and shifted inverse digits

The result below concerns a random finite input selected by its
division counts. It gives pointwise probabilities for the next
linearly many binary digits of the endpoint. It does not settle
descent on every deterministic trajectory.

**Status.** This is a proposed analytic proof. The main estimates
are in [Spread](Spread.md), [Phases](Phases.md) and
[HighMoments](HighMoments.md). The integer changes of coordinates
have [Lean proofs](../Collatz/Raw.lean). The analytic estimates
are outside the Lean development. The use of the Subspace Theorem
makes the thresholds ineffective.

## 1. Exact and truncated divisions

For an odd positive integer $x$ write
$\operatorname{Syr}(x)=(3x+1)/2^{v_2(3x+1)}$.
Fix $s\ge1$ positive division counts $e_1,\ldots,e_s$.
Write $j_i=e_1+\cdots+e_{i-1}$, $N=\sum_i e_i$ and $Q=3^s$.
Use the length-$N$ parity word with ones exactly at positions
$j_i$, numbering from zero. Define

$$
 \begin{aligned}
 B&=\sum_i2^{j_i}3^{s-i},\qquad X=[-3^{-s}B]_{2^N},\\
 W&=\sum_i3^{s-i}[2^{-(N-j_i)}]_{3^i},
       \qquad u=[W]_Q.
 \end{aligned}
$$

The brackets indicate least nonnegative residues. Let $x_*$ be
the **least positive odd input** whose first $s$ divisions have
the specified exact counts. Write $Y=\operatorname{Syr}^s(x_*)$.

The two candidates below $2^{N+1}$ with the required first $N$
parities are $X$ and $X+2^N$. The shortcut endpoints are $u$ and
$u+Q$. In fact $2^NT^N(X)=QX+B$, and the carry is below $Q$ by
[the boundary theorem](../Collatz/Boundary.lean). The first bit is
odd, so $X>0$. The exact last division requires that the endpoint be
odd, which selects precisely one of the two. Thus

$$
                       Y=\begin{cases}
                         u&u\text{ odd},\\
                         u+Q&u\text{ even}.
                         \end{cases}                             \tag{1}
$$

The theorems `exactLift_spec`, `exactLift_le` and `carry_to_odd`
in [ExactLift.lean](../Collatz/ExactLift.lean) check the selection,
minimality and residue identity at the parity-word level.
The unreduced digit sum $W$ can differ from $u$ by many multiples
of $Q$. An argument controlling only one of these laws needs an
additional step to address the other.

## 2. Statement

Take the $e_i$ independent with
$\Pr(e_i=j)=p(1-p)^{j-1}$, $j\ge1$, so their mean is $\mu=1/p$.
For each compact interval of means in $(1,\infty)$ and each fixed
$A>0$, there is a $c>0$ such that uniformly in the mean,
$1\le d\le cs$, $R=2^d$ and $0\le z<R$,

$$
 \begin{aligned}
 \Pr(W\equiv z\bmod R)&=\frac{1+O(s^{-A})}{R},\\
 \Pr(u\equiv z\bmod R)&=\frac{1+O(s^{-A})}{R},\\
 \Pr(Y\equiv z\bmod R)&=
       \begin{cases}
       2(1+O(s^{-A}))/R & z\text{ odd},\\
       0 & z\text{ even}.
       \end{cases}
 \end{aligned}                                                  \tag{2}
$$

The same statements hold under the uniform law on positive
compositions of any prescribed total $N$ with $N/s$ in the
given compact interval.

This addresses the bound asked for in [Mary Rees, Conjecture 1](https://arxiv.org/abs/2404.12279v2)
and the shifted-digit estimate of her Conjecture 4.1 for a fixed
mean or compact interval of means. In particular, by summing over
any set of residues $D$, the bound $4s\,|D|/R$ for the exact
endpoint follows for large $s$. The proof here allows the slope
$c$ to depend on both ends of the compact interval. It does not
supply uniformity as $\mu\to\infty$ or the exponential bound on
individual characters in Conjecture 4.5. See also the coordinate
identities in [paper 30, section 2](https://rstation.ai/problems/collatz/papers/30/v2).

## 3. The probability calculation

For fixed $N$, all words with $s$ ones and first bit 1 are in
bijection with the compositions. Each has original probability
$p^s(1-p)^{N-s}$, precisely its independent-bit probability.
This is an unnormalized equality, with no factor for the last gap.
Let $E_N$ be the event of these two restrictions for $N$ independent
bits. Then $\sum_{N\ge s}\Pr_p(E_N)=1$.

Apply (2) of [Spread](Spread.md) with exponent $A+4$ and slope
$c_0$. Choose $c\le c_0/4$. Since $N\ge s$, we can use the same
precision $d$ for every $N$. Fourier inversion on $\mathbb Z/R$
gives

$$
 \Pr_p(E_N,\ W\equiv z\bmod R)
        = R^{-1}\big(\Pr_p(E_N)+O(N^{-A-4})\big).                 \tag{3}
$$

For $u$, put $V=[2^{-d}u]_Q$. The condition $u\equiv z\bmod R$
is precisely that $V$ belongs to the circular interval

$$
       [2^{-d}z]_Q+\{0,1,\ldots,L_z-1\}\pmod Q,\qquad
       L_z=\#\{j\ge0:z+jR<Q\}.
$$

Indeed $u=z+jR$ is mapped to $[2^{-d}z]_Q+j$ and multiplication
by $R$ modulo $Q$ is bijective. For $V/Q$ this is an arc of length
$L_z/Q=R^{-1}+O(Q^{-1})$. Use [the interval estimate](Relative.md)
with $H=\lfloor 2^{c_0N}\rfloor$ and the second bound of (2) in
[Spread](Spread.md), reducing $c$ below $1/4$ if necessary.
This gives

$$
 \Pr_p(E_N,\ u\equiv z\bmod R)
  = R^{-1}\big(\Pr_p(E_N)+O(N^{-A-4})\big)+O(Q^{-1}\Pr_p(E_N)).
                                                                    \tag{4}
$$

In particular the rounding error carries the actual mass of the
event. Sum (3) and (4) over all $N\ge s$. The sum of $N^{-A-4}$
is $O(s^{-A-3})$ and $R/Q$ is exponentially small in $s$.
For an odd $z$, (1) gives the disjoint union of the two events
$u\equiv z$ and $u\equiv z-Q$ modulo $R$. They enforce opposite
parities. This proves the remaining claim in (2).

For a prescribed total choose $p=s/N$. Then
$\Pr_p(E_N)=p\Pr(\operatorname{Bin}(N,p)=s)\gg N^{-1/2}$ by
Stirling's formula. Divide (3) and (4) by that probability, use
$N\asymp s$ and apply (1) again. The conditional law does not
depend on the tilt.

## 4. The digit formula

Put $a_{i,t}=[-3^{-i}]_{2^t}$ and $b_{i,t}=[2^{-t}]_{3^i}$ for
$i\ge1$. The Euclidean identity
$2^t b_{i,t}=1+3^i a_{i,t}$ follows by reduction and the size
of the two representatives. The next $d$ binary digits of $-3^{-i}$
after position $t-1$ are

$$
       D_{i,t,d}=\lfloor a_{i,t+d}/2^t\rfloor,\qquad
       2^d b_{i,t+d}=b_{i,t}+3^i D_{i,t,d}.
$$

Multiply by $3^{s-i}$ and sum with $t=N-j_i$ to get

$$
                     W\equiv -3^s\sum_i D_{i,N-j_i,d}\pmod R.
$$

The right side is the raw observable in Rees (4.1.1).
[Raw.lean](../Collatz/Raw.lean) constructs both residues recursively.
`inverse_pair` and `inverse_ranges` give the identity and ranges,
`inverse_shift` handles the shifted window and `raw_congruence`
checks the sum. The two reductions in `raw_reduction` also recover
the actual decoded source and endpoint. For small exact checks of
these formulas and the phase computations, see
[spread.py](../checks/spread.py).

## 5. Consequence for further shortcut steps

Prescribing $d$ shortcut steps from an odd start amounts to specifying
one odd residue modulo $2^d$. Thus (2) gives the same relative error
for **every** collection of those words starting at $Y$, even after
fixing the original total in the indicated range. For example the
chance of a slope at least one over these next $d$ steps is at most
$O(2^{-(1-h_2(\log_3 2))d})$, by the binomial tail and the forced
initial one. This estimate allows exceptions. Reusing it on a set
selected by earlier survival requires controlling the selection.
