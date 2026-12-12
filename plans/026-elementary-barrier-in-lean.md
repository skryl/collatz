# 026 · A binary barrier improvement in Lean

Working plan, 12 December 2026. [Index](README.md) · [Effective passage](025-coverage-and-effective-passage.md) · [Adaptive schedule](012-adaptive-descent-and-finite-window-law.md)

The [paper argument](../notes/CollatzDeadline.md) uses the Subspace Theorem. Aim for a fully checked exponent strictly greater than $1-H_2(\log_3 2)=.05004447\ldots$ for descent below a growing barrier. Test every numerical comparison inside Lean. Preserve the [earlier theorem](../formal/Collatz/Deadline.lean) and distinguish an improvement for a growing barrier from the missing proof for target 1.

## 1. Reduce the first stage to two kinds of parity words

Let $T$ denote shortcut Collatz, $N_i$ its odd count and $D_i=(\log_2 3)N_i-i$. For a large rank $k$ aim to bound
$$
 \#\{1\le n\le2^k:\ T^j n>2^{k-\lfloor k/100000\rfloor}
            \ \ (0\le j\le k+\lfloor k/20\rfloor)\}
 \le K\,2^k(.9659)^k.
$$
Set $m=\lfloor k/20000\rfloor$, $P=1000m$, $U=976m$, $\ell=k+P$. Allow bounded adjustments for rounding. Use the affine formula to deduce $D_i\ge-G$ through $\ell$ with $G\le m/4$ for large $m$.

Weight each word of length $k$ by $a^{N_k}$ with $a$ close to $3^{20/41}$ as in the adaptive proof. If any segment of at most $U$ steps inside these $k$ has excess greater than $20m$, use a second tilt close to $3^{1/20}$ on that segment. Check that the saving pays for the number of segment choices.

## 2. Separate a middle block using only integer arithmetic

In a remaining word, every block of $U$ steps in the first $k$ has numerator $B=2^UT^U x-3^{N_U(x)}x$ at most $U2^{U+20m}$. For a block beginning at $b$, let $r=\ell-b$, $s=N_{b+U}$. Its contribution to the initial residue, before multiplying by $2^b$, is $Z=-3^{-s}B\bmod2^r$.

Find $U\le b\le k-U$ at which
$$
 |V|\le4\cdot2^{r-P},\qquad |2^r W-3^s V|\le2^{P-12}
$$
force equality $2^r W=3^s V$. Otherwise compare witnesses at consecutive positions. The determinant is divisible by $2^{r-1}3^s$ and has smaller absolute value. The common primitive pair would give nearby numbers $2^A u$ and $3^C v$ with $A\ge17P$, $C\ge11P$, with positive $u,v$ and nonzero difference of magnitude at most $2^{P+10}$, and with both multipliers at most this bound.

Rule this out with the coefficients of $(9+z)^{14l}(1+z)^{-5l-1}$, taking $l$ close to $\min(A/27,C/18)$ with the required parity. Expand $9+z$ as $8+(1+z)$. Check the binomial bounds and the sign of the remainder, including all divisibility steps.

## 3. Bound the three-block collision count

Use the first $U$ steps, the selected middle block and the last $P$ steps. Fix their counts and the two intervening counts. Round each contribution to its high $P$ bits. Only boundedly many ordinary sums of the three rounded values are possible after fixing the intervening words.

Bound each sum by Cauchy–Schwarz, using the second moment on the last block and the two fourth moments on the others. For a balanced collision the selected block has zero numerator difference. For the first block bound the number of possible differences using $2^{U-G}\le3^s\le2^P$. For each possible difference, reduce the resulting congruence on the four local source residues one bit at a time. With arbitrary odd multipliers, the chance of the required parity is at most $.5024$ under the tilted law. The final block is injective and retains its count. Use both $D_k$ and $D_\ell$ to combine its weight with that of the whole word. Sum over all shapes and absorb polynomial losses.

## 4. Transfer to the ordinary map

Use the earlier first-landing bound down to rank $R+\lfloor R/5000\rfloor$. Declare a landing exceptional if it misses the target rank $R$ after enough further steps. Estimate this smaller set by repeated applications of the new bound. Check the reconstruction, time budget and uniform estimates. Aim for at least $.050045$ in the ordinary statement, tracking the cost in steps. Try also to retain the earlier deadline. Rerun the full declaration audit, clean build and independent replay. Report any weaker intermediate theorem with its exact hypotheses and the remaining work.
