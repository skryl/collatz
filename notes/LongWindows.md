# Short visits to a band without assuming a cycle

Let $T$ denote the shortcut Collatz map and let $L_c(M)$ be the
greatest number of steps that can be taken with every height,
including both endpoints, in $[M,cM]$. Here $M>1$ and the starting
point is free. We show that the [Hankel return test](Hankel.md)
can be used even when the observed path has no return.

**Fixed widths.** For every fixed $3<c<4$, put
$g=\log_3(c/3)$, $p=\log_3 2$. Choose an integer $G\ge3$ with

$$
  g<\min_{1\le j<G}\|jp\|,\qquad
         h=2^G-1,\qquad \beta_h=\log_2\left(4^h/\binom{2h}{h}\right).
$$

The norm is distance to the nearest integer. Then

$$
                L_c(M)\le M^{2\beta_h g/h+o(1)} .                 \tag{1}
$$

Such a $G$ exists since $g<2p-1$. Here are convenient strict
upper exponents, checked by [integer arithmetic](../checks/hankel.py).
Each gives an $O(M^{\text{exponent}})$ bound.

| Upper wall | Minimum spacing $G$ | Summands $h$ | Exponent |
| --- | ---: | ---: | ---: |
| $13M/4$ | 8 | 255 | 0.0028 |
| $10M/3$ | 8 | 255 | 0.0037 |
| $7M/2$ | 3 | 7 | 0.0906 |
| $15M/4$ | 3 | 7 | 0.1310 |

**A widening of the logarithmic corridor.** Put $k=\lfloor\log_2 M\rfloor+1$,
$G=1+\lceil 2\log_2 k\rceil$, and
$\delta=\min_{1\le j<G}\|jp\|$. Then

$$
           L_{3^{1+\delta/4}}(M)=O(k^2),\qquad
           \delta\gg (\log k)^{-19/2}.                          \tag{2}
$$

The bound for the exact wall $3M$ is [linear in $k$](Corridor.md).
The bounds above imply that a path from $M$ which has not yet
descended must cross the indicated higher wall within the stated
time. They do not force descent after an upper exit.

**Method.** Nearby starting heights in one long path have parity
choices that can vary only at widely spaced dates. Equal sums of
heights then force equal counts at every such date, by reading the
binary wire from its low end. On a long path, this is a linear
recurrence in the shifts of a sequence of monomials. The symmetric
square forces the recurrence to continue with valid parity steps.
The integer argument forces a return. Finally, the small order of
the recurrence would put the cycle's mean parity too close to
$\log_3 2$ for its denominator.

This is a paper proof. The arithmetic soundness of the return test
is checked in [Hankel.lean](../Collatz/Hankel.lean). The logarithm
estimates use [the eight-term argument](Eight.md) and its integer
certificates.

## 1. A short recurrence would be impossible

Consider a path $x_i=T^i(x_0)$ staying in $[M,4M]$ through time $L$,
where $L=o(M)$. Write $a_i$ for the cumulative number of odd steps
and $z_i=\log_3(x_i/M)$. Then

$$
 z_i=z_0+a_i-pi+\Delta_i,\qquad
                0\le \Delta_i\le L/(3M\log3).
$$

In particular $|a_i-pi|\le2$ on the segment for large $M$.
The same estimates apply to any subsegment using its own start.

Suppose on a subsegment of length $N\ge L/2$ the formal sequence
$Z^{a_j}$, with counts reset to zero at that start, satisfies a
nonzero linear recurrence over $\mathbb Q(Z)$ of order $r$ with
nonzero first and last coefficients. Assume

$$
 r\le B,\qquad L\ge4B^2,\qquad B\ge k,\qquad B\le M^{9/100}.     \tag{3}
$$

For large $M$, $N\ge r(r+1)/2$ and $2^N>10^r(4M)$.
By [the formal return criterion](Hankel.md#5-a-formal-variable)
the integer start returns to itself. Write its period mean of odd
inputs as $\sigma=a/q$ in lowest terms. We have $q\le r$ and
every value $a_j-\sigma j$ on the entire periodic continuation
occurs within the first $r$ positions.

In particular $a_N-\sigma N=a_i-\sigma i$ for some $i<r$.
The bounds on the given path imply $|p-\sigma|\le4/(N-r)$.
Consequently $|a_j-\sigma j|\le3$ for the first $r$ positions
for large $M$, hence for **all** positions of the cycle.
Put $U_j=3^{a_j-\sigma j}$, let $b_j$ be the parity bit and set
$\lambda=3^\sigma/2$. The height divided by $U_j$ satisfies

$$
      \frac{x_{j+1}}{U_{j+1}}
        =\lambda\frac{x_j}{U_j}+\frac{b_j}{2U_{j+1}}.
$$

Indices here refer to the returning start. We have $\lambda<1$
by the strict additive gain over a period, and $\lambda>1/2$.
Since $1/U_j\le27$, taking a maximum over the period yields

$$
      M\le \frac{27}{2(1-\lambda)},\qquad
      0<q\log2-a\log3=-q\log\lambda\le 27q/M .
$$

The returning start exceeds two, so the cycle avoids 1 and
$a<q<2a$ by the period product formula.
The [one-sided separation bound](Eight.md#6-a-finite-contradiction)
gives $q\log2-a\log3>2^{-240}q^{-19/2}$.
It follows that

$$
                     M<27\cdot2^{240} B^{21/2}.
$$

This contradicts (3) when $M$ is large, since
$(9/100)(21/2)<1$. Thus such a recurrence cannot occur.

## 2. From equal sums to a formal recurrence

Now restrict heights to $[M,3^{1+g}M]$. Fix a bin width
$\epsilon>0$ with $g+\epsilon+L/M<\min_{1\le j<G}\|jp\|$.
Partition the first $B$ starts, indexed $0,\ldots,B-1$, into
bins of width $\epsilon$ in $z$. Use a largest bin $I$.
For each $i\in I$ define

$$
 A_{i,j}=a_{i+j}-a_i,\qquad
 l_j=\min_{i\in I} A_{i,j},\qquad
 h_{i,j}=A_{i,j}-l_j,\qquad 0\le j\le L-B.
$$

For fixed $j$, $A_{i,j}$ varies by less than two since all
$z_i$ in this bin differ by at most $\epsilon$ and the full
range of $z$ has width at most $1+g$. Thus $h_{i,j}$ is zero
or one. If it varies, the left endpoint $u$ of the bin must satisfy

$$
           -\epsilon-L/(3M\log3)\le u-pj+l_j\le g .              \tag{4}
$$

This follows by using an input with $h_{i,j}=0$ for the lower
bound and one with $h_{i,j}=1$ for the upper. The variable dates
are separated by at least $G$ by the width of this arc.

Suppose two sums of at most $h$ heights from $I$, of equal numbers
of terms, are equal. Write $c_i$ for their difference of
multiplicities. Thus $\sum c_i=\sum c_i x_i=0$ and
$|D_j|\le h$ for $D_j=\sum c_i h_{i,j}$. Put $n=L-B$.

The increments of $l_j$ are parity bits. At each interior variable
date $j$, both neighboring dates are fixed. The reference pair of
increments is `01` since both values $l_j,l_j+1$ occur. A high
bit $h_{i,j}=1$ changes the pair to `10`. The input residue of a
word of length $n$ is

$$
              -\sum_{v:\ {\rm odd\ step}} 2^v3^{-A_{i,v+1}}
                       \pmod {2^n}
$$

by [the word identity](Words.md), with inverses modulo $2^n$.
A swap changes this by $2^{j-1}3^{-l_j-1}$. If $j=n$ is variable,
only the first step of the swap is visible. Its change has the
opposite sign, which is the same residue modulo $2^n$.
Thus

$$
                   \sum_{j=1}^n D_j2^{j-1}3^{-l_j-1}
                             \equiv0\pmod{2^n}.
$$

At the first nonzero $D_j$, if $j\le n-G+1$ the remaining terms
and the modulus give $2^G\mid D_j$. This contradicts $h<2^G$.
For every $0\le j\le n-G+1$ we therefore have the Laurent
polynomial identity

$$
 \sum_{i\in I} c_i Z^{-a_i} Z^{a_{i+j}}
          = Z^{l_j}\Big(\sum_{i\in I}c_i+(Z-1)D_j\Big)=0.         \tag{5}
$$

If some coefficient is nonzero, let $v,w$ be the smallest and
greatest indices with that property. Then $w>v$ and (5) gives
a recurrence of order $w-v<B$ on the segment starting at $v$
of length $N=n-G+1+w-v$. Translating all counts by $a_v$ only
multiplies the terms by a common factor.
With $G=o(L)$ we have $N\ge L/2$ for large $M$. Section 1
excludes the recurrence under (3). This proves uniqueness of all
these sums, including those with repeated terms.

## 3. The code bound for a fixed wall

Fix $G,h,\epsilon$ as above. Take $K=k+\lceil\log_2(4h)\rceil$,
so the sums in section 2 are below $2^K$.
Keep just the bits $h_{i,j}$ at the variable dates $1\le j\le K$.
If sums of $h$ such binary vectors agree, the height sums agree
modulo $2^K$ by the same swap formula. They agree as integers,
so their multiplicities coincide.

Let $d$ be the number of retained dates and $R=|I|$.
As $p$ is irrational, (4) gives
$d\le(g+\epsilon+o(1))K$ uniformly over translations of the arc.
For instance, one can first use a fixed fine rational rotation
grid as in section 4 below and then increase its denominator.
By the [reflection argument](Eight.md#4-how-many-bits-could-encode-these-sums)
on the binary cube,

$$
          R^h\le h!\left(4^h/\binom{2h}{h}\right)^d
                         =h!2^{\beta_h d}.                       \tag{6}
$$

Here $R\gg_\epsilon B$. To prove (1) choose any
$2\beta_h g/h<\alpha<0.18$ and take $\epsilon$ small enough that
$2\beta_h(g+\epsilon)/h<\alpha$. The interval for $\alpha$
is nonempty since $\beta_h/h$ decreases with $h$ and
$2\beta_7(2p-1)/7<0.18$. Indeed
$\beta_h=\sum_{j=1}^h\log_2(2j/(2j-1))$ has decreasing increments.
If a path lasts $L=\lfloor M^\alpha\rfloor$ steps, put
$B=\lfloor\sqrt L/2\rfloor$. This satisfies (3).
Now $\log_2 R=(\alpha/2+o(1))k$, contradicting (6).
Letting $\alpha$ decrease proves the bound.

## 4. A quadratic window for a slowly shrinking excess

We give the details for (2) because the number of summands is
now allowed to increase. We use the two-sided estimate

$$
                         \|jp\|\gg j^{-19/2}.                     \tag{7}
$$

Here is a modification of [the integral proof](Sumset.md#5-counting-sums-and-separating-powers)
that supplies the other sign. Use $q=j$, $a$ the nearest integer
to $jp$ and $\Lambda=q\log2-a\log3$. For large $j$ we have
$a<q<2a$. Keep the same polynomial $P$, constants $C,H$ and the
improved lcm constant $D_0=48000000$ from
[Eight](Eight.md#6-a-finite-contradiction). If $\Lambda>0$ use
$F=(x-3)P^n$ as before. For $\Lambda<0$ use
$F=x(x-3)P^n$. With even $n$ the coefficient of $x^{17n}$ now
has positive sign, so in both cases the product of the coefficient
with $\Lambda$ is negative. The integral combination remains
positive and is bounded by $4q C^{-n}$. The divisibility for
negative powers is preserved. The coefficient has magnitude at
most $18H^n$, and the lcm through $17n+2$ is at most $9D_0^n$.
Taking the least positive even $n$ with $(C/D_0)^n\ge72q$ gives
$|\Lambda|\ge1/(324(D_0H)^n)$ and proves (7).
The finitely many smaller $j$ are harmless by irrationality.

Take $G,\delta$ as in (2). Then $\delta\to0$ by the pigeonhole
principle, and $\delta\gg(\log k)^{-19/2}$ by (7).
Set $g=\delta/4$, $\epsilon=\delta/8$, $h=k^2<2^G$,
$B=512k$ and $L=4B^2$. The conditions of sections 1 and 2 hold
for large $M$. There are at most $16/\delta$ bins, hence
$R\ge32\delta k$. Take $K=k+\lceil\log_2(4h)\rceil$.

The number $d$ of variable dates through $K$ is at most
$2\delta k$ for sufficiently large $k$. In fact, by Dirichlet
approximation with $Q=\lfloor\sqrt k\rfloor$, take coprime
$a,q$ with $q\le Q$, $|qp-a|\le1/Q$. Equation (7) gives
$q\gg Q^{2/19}$, so $1/q=o(\delta)$. In each block of $q$
positions the rotation lies within $1/Q$ of a translated rational
grid. Thus the arc in (4), of width at most $\delta/2$, receives
at most $q(\delta/2+2/Q)+1$ visits. The incomplete block costs at
most $Q=o(\delta k)$ visits, as required.

Use $R'=\lceil 8\delta k\rceil$ of the chosen states, at most $k$
for large $k$. Give each a multiplicity between zero and $k$.
The number of terms is at most $h$. Record this number and the
$d$ coordinate sums. By sections 2 and 3 this determines all
multiplicities. It would follow that

$$
                    (k+1)^{R'}\le(k^2+1)^{d+1}.
$$

But $R'>2(d+1)$ for large $k$, which is impossible. This proves (2).
