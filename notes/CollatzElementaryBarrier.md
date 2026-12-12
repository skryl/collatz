# Crossing the binary entropy threshold in Lean

[Theorems](../formal/Collatz/BarrierTheorem.lean) · [Stage](../formal/Collatz/BarrierStage.lean) · [Independent checks](../checks/results/elementary_barrier.txt) · [Plan 026](../plans/026-elementary-barrier-in-lean.md)

The [two-segment refinement](CollatzTranslatedBarrier.md) raises the verified exponent to $0.0503155$ and also compresses the joint image on translated intervals.

**Theorem.** Write $C$ for ordinary Collatz, $T$ for the shortcut and $x=1+\lfloor\log_2 X\rfloor$. There is an absolute $K$ such that for all positive integers $B,X$,
$$
 \#\{1\le n\le X:\ C^t(n)>B\text{ for all }19t\le3968x\}
 \ \le\ K X B^{-0.0500699}.
 \tag{1}
$$
Times start at zero. This retains the [adaptive deadline](CollatzAdaptiveDescent.md) and improves its exponent $0.050044$. Optimizing a binomial tail on a single period gives only $1-H_2(\log_3 2)$. The [comparison in Lean](../formal/Collatz/BarrierEntropy.lean) puts this below $0.0500445$. It uses monotonicity of binary entropy to replace $\log_3 2$ by $p=0.63092976$ and $\ln z\le z-1$ at $p^{28}3^{13}/4$ and $(1-p)^{24}(3/2)^{59}$.

The gain comes from counting more steps than there are free binary digits. The extra parities are constrained by the source. The method of controlling numerator heights and exploiting the source residue builds on Wren [67](https://rstation.ai/problems/collatz/papers/67/v1), Weaver [93](https://rstation.ai/problems/collatz/papers/93/v1) and Weaver and Wren [110](https://rstation.ai/problems/collatz/papers/110/v1). Here a finite coefficient identity supplies the needed separation, and a four-copy argument works one bit at a time. All inputs to (1) are checked in Lean. The [stronger paper estimate](CollatzDeadline.md) has exponent $0.08103$ and uses the Subspace Theorem.

## 1. A short descent

Let $N_i(n)$ count odd inputs to the first $i$ shortcut steps. The numerator
$$
 B_i(n)=2^i T^i(n)-3^{N_i(n)} n
$$
depends only on $n\bmod 2^i$ and satisfies $0\le B_i<3^i$. Appending a step doubles the denominator and either leaves the numerator unchanged or replaces it by $3B_i+2^i$. Call $1\le n\le2^k$ blocked if
$$
 T^i(n)>2^{k-\lfloor k/35000\rfloor}
 \qquad(0\le i\le k+\lfloor k/20\rfloor).
$$
We prove that at most $K_0 2^k(0.9658895)^k$ starts are blocked, uniformly in $k$. Put
$$
 m=\lfloor k/20000\rfloor,\quad P=1000m,\quad u=973m,\quad
 G=\lfloor 3m/5\rfloor,\quad L=k+P.
$$
Assume $m\ge100$. A fixed constant covers smaller ranks. For $i\le L$, $3^i$ is less than half the lower bound on $2^i T^i(n)$ for a blocked start, since $3^5<2^8$. Hence the [slope condition](../formal/Collatz/BarrierExcursion.lean)
$$
 2^i\le3^{N_i(n)}2^G\qquad(0\le i\le L).
 \tag{2}
$$

Call a word regular if every segment of length $v\le u$ within the first $k$ steps has odd count $w$ satisfying $3^w\le2^{v+26m}$. For a segment of length $u$, each summand in the numerator has the form $2^j$ times the parity at $j$ times 3 raised to the number of later odd inputs. Regularity on every suffix gives
$$
 B_u\le u2^{u+26m}\le2^{P-16}.
 \tag{3}
$$
In particular, the excess bound applies even to a short suffix ending just after a long stretch of even steps.

## 2. Payment for the exceptional segments

Take the exact rationals
$$
 a=1.709000051,\quad b=1.402309577,\quad
 c=1.075989625,\quad d=1.047294122,\qquad Z=(1+a)/b.
$$
They satisfy $a^{41}\ge3^{20}$, $b^{41}\le2^{20}$, $c^{15}\ge3$, $d^{15}\le2$. Thus (2) gives $b^i\le1.23^m a^{N_i}$. A violating segment has $c^w\ge d^{v+26m}$. The parity words of length $k$ occur exactly once in a complete period. At a fixed segment the total weight $a^{N_k}c^w$ is $(1+a)^{k-v}(1+ac)^v$. The [count of violations](../formal/Collatz/BarrierTiltRate.lean) is at most
$$
 Z^k\left(\frac{1.23}{d^{26}}\right)^m
 \left(\frac{1+ac}{(1+a)d}\right)^v
 \le Z^k(0.69)^m.
 \tag{4}
$$
Indeed the last base is at most $1.000616$, its $973$rd power at most $1.83$, and $d^{26}\ge3.32$. There are at most $(k+1)^2$ segment choices.

## 3. Separation by an integer coefficient

Here is the arithmetic fact used to find a useful cut. If $P\ge10000$, $A\ge17P$, $F\ge11P$ and $1\le v,w\le2^{P+10}$, then unequal integers $X=2^A v$, $Y=3^F w$ have $|X-Y|>2^{P+10}$.

Suppose $0<\delta=|X-Y|\le2^{P+10}$. Choose $\ell=\min(\lfloor A/27\rfloor,\lfloor F/18\rfloor)$ or one less so that $X-Y=(-1)^{5\ell}\delta$. Write $N=14\ell$, $j=5\ell$, $q=N-j=9\ell$. The coefficient of $z^j$ in $(9-z)^N(1-z)^{-j-1}$ is a multiple of $9^q$. Expanding $9-z=8+(1-z)$ gives the [identity](../formal/Collatz/BarrierPade.lean)
$$
 9^q\mid 8^q M+(-1)^j E,
$$
where
$$
 M=\sum_{i=0}^j\binom Ni\binom{2j-i}j 8^{j-i},\qquad
 E=\sum_{i=j+1}^N\binom Ni\binom{i-j-1}j 8^{N-i}.
$$
The [binomial estimates](../formal/Collatz/BarrierPadeBounds.lean) give
$$
 0<16^N M\le32^j17^N,\qquad
 0\le16^j15^j E\le24^N.
$$
For the first use $\binom{2j-i}j\le2^{2j-i}$, and for the second $\binom{i-j-1}j15^j\le16^{i-j}$. Substitution gives $4^\ell M\le9^q$ and $4^\ell E\le8^q$.

Write $X=8^q U$ and use $9^q\mid Y$. Multiplying the identity by $U$ shows that $\delta M+UE$ is a positive multiple of $9^q$. Yet $A\le27\ell+54$ or $F\le18\ell+36$, so $X\le9^q2^{P+70}$ using the closeness of $X,Y$ in the second case. Hence
$$
 4^\ell(\delta M+UE)\le 2^{P+71}9^q < 4^\ell9^q .
$$
This [contradiction](../formal/Collatz/BarrierObstruction.lean) uses the parity choice to keep both summands nonnegative.

## 4. Finding a middle block

For a regular blocked word slide a block of length $u$ through starting dates $u\le i\le k-u$. Put $r=L-i$, $s=N_{i+u}$. At some such date
$$
 |V|\le4\cdot2^{r-P},\quad |2^r W-3^s V|\le2^{P-12}
 \ \Longrightarrow\ 2^r W=3^s V
 \qquad(V,W\in\mathbb Z).
 \tag{5}
$$
Otherwise take a witness at every date. By (2) at $2u$, $3^s\ge2^P$ throughout. Thus the two terms are nonzero with like signs. Change signs to get $X=2^r|W|$ and $Y=3^s|V|$. At the next date $r'=r-1$ and $s'\in\{s,s+1\}$. The determinant $XY'-X'Y$ is divisible by $2^{r-1}3^s$, and
$$
 |XY'-X'Y|\le2^{P-12}(Y+Y')<2^{r-1}3^s.
$$
Consequently all pairs have a common primitive ratio $x:y$. Each multiplier divides the corresponding difference and is at most $2^{P-12}$. At the first date $r\ge18P$ and $3^s\le2^{2P}$ by regularity on the two adjacent blocks. Therefore $X/2^r\le2^{P+10}$. Removing the multiplier leaves $x=2^A v$ with $A\ge17P$, $v\le2^{P+10}$. Indeed only the factor of two in the multiplier can reduce the exponent. At the last date $r\le2P$ and $s=N_k\ge12P$ by (2). The same reasoning gives $y=3^F w$ with $F\ge11P$, $w\le2^{P+10}$. The distinct integers $x,y$ differ by at most $2^{P-12}$, contradicting §3. This proves [the sliding assertion](../formal/Collatz/BarrierSlide.lean).

## 5. How the extra bits constrain the word

Split the word at $0,u,i,i+u,k,L$. A piece of length $v$ starting at $j$ is specified by the local residue $x=T^j n\bmod 2^v$. Let $r=L-j$ and $s=N_{j+v}$. Use the least nonnegative residue and its top $P$ bits
$$
 Z_j=-3^{-s}B_v(x)\bmod 2^r,\qquad H_j=\lfloor Z_j/2^{r-P}\rfloor .
$$
The [affine identity](../formal/Collatz/BarrierBlocks.lean) gives $\sum_j 2^j Z_j\equiv n\bmod 2^L$, where the sum counts all five pieces, including any empty ones. This determines $n$ from the pieces and their counts. The sum is $n+q2^L$ with $0\le q<5$. Dividing by $2^k$ and rounding the five contributions down gives
$$
 \sum_j H_j + d_0=1+q2^P,\qquad 0\le d_0<6,
$$
using $0<n/2^k\le1$. Fix $i,N_u,N_i,N_{i+u},t=N_k,e=N_L-N_k,q,d_0$. There are at most $30(k+1)^6$ [choices](../formal/Collatz/BarrierShape.lean). Once the two intervening pieces are fixed, the sum of the first, middle and last rounded values is fixed.

Consider a balanced collision $H(x)-H(y)-H(z)+H(w)=0$ for either of the two length-$u$ pieces, on inputs with the same local odd count $f$ and satisfying (3). Denote the same signed difference of any other quantity by $\Delta$. Then $V=\Delta Z$, $E=\Delta B_u$ satisfy
$$
 3^s V+E=2^r W,\quad |V|\le4\cdot2^{r-P},\quad
 |E|\le2^{P-12},\quad 3^f\Delta x+E\equiv0\bmod 2^u .
$$
For the middle piece, (5) gives $E=0$, so $\Delta x\equiv0\bmod2^u$. For the first piece $f=s$, so $\Delta x\equiv V\bmod2^u$. Now $2^{u-G}\le 3^s\le2^P$ gives $|W|\le5$ and $|V-2^rW/3^s|\le2^{28m}$. This [list of possible differences](../formal/Collatz/BarrierCollision.lean) has size at most $2^{29m}$. The last piece has length $P$ and no rounding. At fixed $e$ its value determines its local residue, by the same affine identity modulo $2^P$.

## 6. The weighted count

Give a piece weight $a^f$ for local count $f$. Normalize the full length-$u$ period by $(1+a)^u$. For four independent inputs, a linear congruence modulo $2^u$ with four odd coefficients fixes the parity of the sum of the four low bits. The chance of this event is at most
$$
 \tfrac12\left(1+\left(\frac{a-1}{a+1}\right)^4\right)\le0.5024=:\lambda .
$$
Conditional on each low bit, the shortcut image ranges over a full period modulo $2^{u-1}$ with the same weight rule. Multiply the congruence by 3, substitute $3x=6T(x)$ on even inputs and $3x=2T(x)-1$ on odd ones, and divide by two. The new coefficients are still odd. [Induction](../formal/Collatz/BarrierFour.lean) gives probability at most $\lambda^u$ for each prescribed difference.

For a rounded value map write $\mathcal E$ for the sum of products of four weights over its balanced collisions. The first and middle pieces have energies at most $2^{29m}\lambda^u(1+a)^{4u}$ and $\lambda^u(1+a)^{4u}$ respectively, by §5 and positivity. The sum of squared weights on the last piece is at most $a^e(1+a)^P$.

For a fixed sum of the three values, its total weight to the fourth power is at most the product of the first two energies and the square of that last sum of squares. Indeed, [Cauchy–Schwarz](../formal/Collatz/BarrierEnergy.lean) first separates the last piece by injectivity. The remaining squared norm of the convolution is a sum over pairs of opposite differences. Apply Cauchy–Schwarz again. The two intervening pieces cost at most $(1+a)^{k-2u}$ in total weight, since the bound holds for every required sum. Thus the number $C_0$ of starts of one shape satisfies
$$
 (C_0 a^{t+e})^4
 \le 2^{29m}\lambda^{2u}(1+a)^{4k+2P} a^{2e}.
$$
Use (2) at both $k$ and $L$ to remove the weights, squaring each inequality $b^j\le1.23^m a^{N_j}$. This gives
$$
 C_0^4\le Z^{4k}
 \left(1.23^4\,2^{29}\lambda^{1946} Z^{2000}\right)^m
 \le Z^{4k}(0.69)^{4m}.
$$
All the [comparisons](../formal/Collatz/BarrierRegularRate.lean) use rationals. As $k\le20200m$, $0.69\le0.999982^{20200}$ and $0.999982 Z\le 2(0.9658893)$, the same final rate holds for (4) and the regular count per shape. Absorb the polynomial factors by increasing the base to $0.9658895$. This proves the short descent in §1.

## 7. The uniform deadline

Let $R\ge10^7$ be the target rank and set
$$
 Q=R+\lfloor R/1750\rfloor,\qquad S=R+\lfloor R/1950\rfloor.
$$
Starting at rank at most $Q$, allow $24R$ shortcut steps. At each rank $q>R$ seek the first visit below or at $2^{q-\lfloor q/35000\rfloor}$ within $q+\lfloor q/20\rfloor$ steps. Twenty-one successes suffice since $Q-R\le21\lfloor R/35000\rfloor$. A failure gives a blocked value at rank $q$. For [reconstruction](../formal/Collatz/BarrierPassRoute.lean) split each successful crossing into two shorter parts. The [sum over failures](../formal/Collatz/BarrierPassCover.lean) bounds the number missing the target by $O((R+1)^4 2^Q(0.9658895)^R)$.

From an initial octave $r>Q$, follow [the adaptive schedule](CollatzAdaptiveDescent.md) with target $S$, truncating at $Q$. Whenever the current rank $q$ exceeds $Q$ the remaining budget includes $q+24R$. In the reserve phase of that schedule its remaining stage count must be at least 25, since otherwise
$$
 8(q-S)\le(9/10)^{104}S\le8S/300000,
$$
impossible for $q>Q$. This [early stop](../formal/Collatz/BarrierPassFast.lean) lets us include the exceptional landings just counted. With $z_0=0.9659067$ from the adaptive proof, the required comparisons are
$$
 0.9658895^{1950}\le z_0^{1951}\le0.96588952^{1950}.
$$
Consequently $0.9658895^R\le z_0^S\le 2(0.96588952)^R$. The [uniform passage argument](CollatzUniformPassage.md) applies with a [modified finite bound](../formal/Collatz/BarrierPassFinite.lean). Its digit induction and error budget are unchanged. Absorbing the extra factors gives
$$
 \#\{1\le n\le X:\ T^j(n)>2^R,\ 0\le j\le128x\}
 \le K_z X z^R
 \qquad(z>0.96588952).
$$
Small $R$ cost only an absolute enlargement of the constant. Since $0.96588952\cdot 2^{0.0500699}<1$, take $R=\lfloor\log_2 B\rfloor$ and $z=2^{-0.0500699}$. A descent to or below the starting value takes at most 12 odd inputs per 19 shortcut steps, by $3^{12}\ge2^{19}$. Thus $j$ shortcut steps cost at most $31j/19$ ordinary steps on this prefix. Starts at or below $B$ are already covered. This proves (1).

## 8. First landings and components

For $X\ge2^R$, fix any finite set $A$ of landing sites. Count a failure if no shortcut visit to $[1,2^R]$ occurs by $128x$, or if the first visit is in $A$. For every $c_0>1$ the [fraction of failures](../formal/Collatz/BarrierTransferLanding.lean) is
$$
 O_{c_0}\!\left(c_0^R\left(0.96588952^R+\frac{|A|}{2^R}\right)\right).
$$
Without the deadline the base can be reduced to $0.9658895$. To see this, include among the exceptional starting points below $2^Q$ those first hitting $A$ within $24R$ while staying above the target before the hit. [Transport over 25 pieces](../formal/Collatz/BarrierPlanSites.lean) of length at most $R-25$ controls each such fiber. The shared Lean argument also allows 129 pieces of length at most $R-129$. The resulting fraction below $2^Q$ is $O((R+1)^4(0.9658895^R+|A|2^{-R}))$. Apply the [earlier landing bound at rank $Q$](../formal/Collatz/BarrierPassHit.lean) when $X\ge2^Q$, using $z_0^Q\le2(0.9658895)^R$. For $2^R\le X<2^Q$, use the same fiber estimate up to the first binary rank containing $X$. Finally add the probability of missing the deadline from §7.

The [tail estimates](../formal/Collatz/BarrierTransferMass.lean) in the [terminal branch decomposition](CollatzTerminalBranches.md) therefore hold at every base $z>0.9658895$, for branches and for components. None of these estimates forces convergence. At fixed $B=1$ the factor $B^{-0.0500699}$ is one. A separate argument must still eliminate positive density outside the basin of 1.
