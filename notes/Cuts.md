# Which information can a cut forget?

Write $s_j$ for the number of odd entries before time $j$. A word is
**safe** through $k$ if $3^{s_j}\ge 2^j$ at each prefix $j\le k$. A start is
**alive** if its actual height never goes below its starting value through
time $k$. Safety implies survival. The converse has to account for the
added ones.

## The error at the first deficit

[Drift.lean](../Collatz/Drift.lean) proves

$$
2^j T^j(n)=3^{s_j} n + B_j,\qquad B_0=0.
$$

An even step leaves $B$ unchanged. An odd step at time $j$ replaces $B$ by
$3B+2^j$. In the normalized units $B/3^s$, the increment on that step is
$2^j/(3\cdot 3^{s_j})$. This is at most $1/3$ whenever the prefix through
time $j$ is safe.

Consequently $3B_t\le s_t 3^{s_t}$ up to **and including** the first
deficit $t$ where $D=2^t-3^{s_t}>0$. If the start is still alive,
$Dn\le B_t$. Thus

$$
3Dn\le s_t 3^{s_t},\qquad 3n<k 2^k \quad(t\le k).
$$

This bound is about a first crossing. Applying it at an arbitrary later
time would require an additional argument. A weaker bound works at every
prefix of any live path of length $k\le n$. The theorem `alive_band`
proves $2^j\le 2\cdot 3^{s_j}$ and $3B_j\le 2s_j 3^{s_j}$ there.
Inductively, the first inequality limits the next normalized increment
to $2/3$. The second then bounds $2^j n$ by $3^{s_j}(n+2s_j/3)$.

## Two different matrices

1. Split the input into low and high bits. The scalar survival matrix is
   $M_k(r,q)=W_k(r+2^k q)$, for $0\le r<2^k$ and $q\ge0$.
2. Leave the output open. The time channel is
   $P_k(n,m)=W_k(n)[T^k(n)=m]$.

For the first matrix each row is an initial interval of ones, possibly
empty or infinite. Indeed every prefix with slope at least one passes.
At a deficient prefix, raising $q$ lowers the difference between the
height and the start. Safety depends only on $r$. By the error bound all
columns $q\ge \lceil k/3\rceil$ equal the same safety indicator.
[Columns.lean](../Collatz/Columns.lean) proves the exact factorization

$$M_k(r,q)=M_k(r,\min(q,\lceil k/3\rceil)).$$

Over any field the rank is at most $1+\lceil k/3\rceil$. Under the power
gap $s\le 3(2^t-3^s)$ whenever $s\le t\le k$ and $3^s<2^t$, every positive
column is already the safety indicator. For $k\ge1$ the rows $0,2^k-1$
and columns $0,q$ for any $q>0$ contain the minor

$$\begin{pmatrix}1&0\\1&1\end{pmatrix}.$$

This lower bound uses the zero input. It concerns the full matrix, before
restricting to positive starts greater than one.

For the second matrix, every surviving row is a coordinate vector.
Rank counts the distinct surviving endpoints. For safe words with the same
$s=s_k$, two inputs ending at the same height differ by at most
$\lfloor s/3\rfloor$ by the normalized error bound. The theorem
`fiber_span` even allows the smaller input to have a deficit at the last
step. Thus any collection of $N$ safe inputs with a common $s$ forces rank
at least $N/(1+\lfloor s/3\rfloor)$ in the open channel. Compressibility
at the first cut alone says little about this cost.

## The zero column

In the closed contraction for $L$-bit starts, all inputs have $q=0$ once
$k\ge L$. This is exactly the exceptional column. Moreover
[Obstruction.lean](../Collatz/Obstruction.lean) proves that $n=2^L-1$
has its first $L$ parities all odd. It stays safe for every $k$ with
$2^k\le 3^L$, since $s_j\ge L$ after the first $L$ steps. Therefore

$$Z(L,k)=0\quad\Longrightarrow\quad 2^k>3^L \qquad(L\ge2).$$

The hard part is to control the integer trajectory with the now fixed
zero continuation. Unrestricted growing parity words always exist.
