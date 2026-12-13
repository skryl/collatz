# Two boundary conditions on a parity word

[Word.lean](../Collatz/Word.lean) and
[Criteria.lean](../Collatz/Criteria.lean) give a formulation of the
ordinary Collatz conjecture that only refers to finite binary words.

## From a word to an affine equation

Read a proposed parity word $w=p_0\cdots p_{k-1}$ from left to right.
The Lean representation packs $p_0$ into the **least** significant bit.
Begin with $s_0=B_0=0$ and update

$$
s_{j+1}=s_j+p_j,\qquad
B_{j+1}=3^{p_j} B_j+p_j 2^j.
$$

Write $s=s_k$ and $B=B_k$. An input $n$ and output $y$ match the whole
word exactly when

$$3^s n+B=2^k y.$$

This is an equivalence, including the intermediate parity constraints.
There is one residue $r(w)$ modulo $2^k$ solving $3^s r+B\equiv0$
because $3^s$ is odd. The parity bijection supplies a start with the
required word, whose residue must be that solution. Hence

$$r(w)=(-B\,(3^s)^{-1})\bmod 2^k.$$

For example, the time word **11010** gives $s=3$, $B=23$,
$r=11$ and $y=10$ at that least representative. All starts
$11+32q$ end at $10+27q$ through the same word.

## Open input and free output

Keep only words with $3^{s_j}\ge 2^j$ for every prefix. Call their set
$S_k$. This condition can be checked without knowing any starting value.
The all-ones word belongs to $S_k$, so the integer

$$R_k=\min_{w\in S_k} r(w)$$

is always defined. Extending a word either leaves its residue unchanged
or adds $2^k$, so $R_k$ is nondecreasing. The open-boundary problem is

$$R_k\to\infty.$$

The statement `Clear X k` means exactly $R_k\ge X$. If every positive
start has a prefix deficit then every finite set of starts does so by
some common time, taking the maximum. Zero itself fails the first step.
In the other direction clearance for every $X$ applies to every individual
start. The [escape criterion](Escape.md) identifies this with no escape.

Counting safe words only gives the size of $S_k$. The minimum depends on
where those words land under the inverse permutation. A vanishing
proportion near zero still permits a single permanent path.

## Feeding the output back to the input

For a nonempty word to return a positive input to itself the same
equation requires $D=2^k-3^s>0$ and $B=Dn$. Conversely whenever $D>0$
and $D$ divides $B$, the quotient is a valid fixed point of $T^k$ with
precisely that word. There is no second parity check to perform.

The closed-boundary problem, `Diagonal`, is therefore

$$
D>0\quad\text{and}\quad D\mid B\quad\Longrightarrow\quad B\le 2D
$$

for **every** nonempty word. The two time words **10** and **01**
have $D=1$ and $B=1,2$ respectively. They exhibit the allowed shortcut
cycle in its two phases. The all-zero word returns the extra input 0
used for bookkeeping.

## Status

The theorem `conjecture_iff_words` proves the equivalence

$$\text{ordinary Collatz}\quad\Longleftrightarrow\quad
(R_k\to\infty)\ \land\ \mathrm{Diagonal}.$$

The equivalence, the exact word equation and both boundary tests are
formalized in Lean. Proving the two conditions uniformly remains open.
