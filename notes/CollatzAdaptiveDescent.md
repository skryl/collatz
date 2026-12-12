# A target-dependent descent schedule in Lean

[Ordinary statement](../formal/Collatz/Deadline.lean) · [Finite bound](../formal/Collatz/AdaptiveCover.lean) · [Audit](../formal/Audit.lean) · [Plan 012](../plans/012-adaptive-descent-and-finite-window-law.md)

**Theorem.** For the ordinary Collatz map $C$, an absolute constant $K$ and every pair of integers $B,X\ge1$,
$$
 \#\{1\le n\le X:\ C^t(n)>B\ \text{whenever }19t\le3968x\}
      \le K X B^{-0.050044},\qquad x=1+\lfloor\log_2 X\rfloor .
$$
This improves the earlier Lean exponent $0.045$. The [longer word calculation](CollatzElementaryBarrier.md) raises the exponent again to $0.0500699$ at the same deadline. The proof also sharpens [the first-landing estimate](CollatzUniformPassage.md) and the [tail estimates for components and terminal branches](CollatzTerminalBranches.md). It does not use the [paper bound](CollatzDeadline.md) or Diophantine approximation.

## 1. Paying for first crossings

Let $T$ be the shortcut, and fix $R\ge8$. Start in $(2^{r-1},2^r]$ with $r>R$. At rank $q>R$ the current value is at most $2^q$. Put $z=q-R$ and
$$
 p=\begin{cases}
     R & 5\,000\,000 z\le R,\\
     R+\lfloor9z/10\rfloor &\text{otherwise}.
   \end{cases}
$$
Seek the first crossing to $[1,2^p]$ in at most $q$ steps. Record a failure if no crossing occurs. Continue at rank $p$ upon success, stopping when $p=R$. A crossing taking zero steps is allowed.

The [budget](../formal/Collatz/AdaptiveSchedule.lean) is $128r$. For elapsed time $t$, maintain $t+128q\le128r$ while $8z>R$. Indeed $q<9z$ and $128(q-p)\ge12.8z$. When $8z\le R$, reserve $i=128$ further stages and maintain
$$
  t+iR+10z\le128r,\qquad 8z\le(9/10)^{128-i}R .
$$
Each nonterminal stage costs at most $R+z$ and reduces $z$ by at least $z/10$, so these inequalities persist with $i$ reduced by one. With $i=1$ we have $5\,000\,000z\le R$ by the integer comparison $5\,000\,000\cdot9^{127}<8\cdot10^{127}$. This forces the last attempt to be at the target.

## 2. A weighted count at one rank

Put $\rho=0.9659067$, $\sigma=0.9993$. The [stage estimate](../formal/Collatz/AdaptiveParity.lean) is
$$
   \#\{1\le v\le2^q:T^q(v)>2^p\}
               \le4\cdot2^q \rho^R\sigma^{q-R}.                    \tag{1}
$$
A failed stage lies in this set even though the reverse need not hold. Let $s$ be the number of odd inputs through step $q$. The affine bound gives $2^p\le 2\cdot3^s$ on this set. For
$$
     a=1.709000051,\qquad b=1.402309577,
$$
we have $3^{20}\le a^{41}$ and $b^{41}\le 2^{20}$. Hence $b^p\le2a^s$. By the parity bijection the sum of $a^s$ over the entire period is $(1+a)^q$, giving the bound
$$
       2\cdot2^q w^q b^{q-p},\qquad w=(1+a)/(2b).
$$
The tilt $20/41$ approximates the minimizer of $(1+3^t)/(2\cdot 2^t)$. The limiting exponent suggested by that single-period optimization is $1-H_2(\log_3 2)=0.05004447\ldots$, with $H_2$ binary entropy. The proof needs only the rational comparisons.

Write $u=1.00000009$, $v_0=1.0345$. We have
$$
 q-p\le1+\lfloor R/5\,000\,000\rfloor+\lfloor z/10\rfloor,
 \qquad b\le\min(u^{5\,000\,000},v_0^{10}).
$$
For the first power use Bernoulli's inequality. Thus $b^{q-p}\le2u^R v_0^z$. Now $wu\le\rho$ and $wv_0\le\sigma$, proving (1).

## 3. Counting all first crossings

The [reconstruction argument](CollatzFiniteDescent.md) works once $9q\le10p+9$, since $2(q+1)+q\le4(p+1)$ for $q\ge8$. This is the [wider transport lemma](../formal/Collatz/DescentTransport.lean). With a prescribed elapsed time, rank $q$ and value, at most $16(q+1)2^{r-q}$ starts in the original octave can reach that stage. There are at most $128r+1$ choices of elapsed time. By (1), summing over stages thus costs at most
$$
 64(128r+1)2^r\rho^R\sum_{q=R+1}^r(q+1)\sigma^{q-R}
 \le4\,480\,000(128r+1)2^r(R+33)\rho^R.
$$
Indeed the sum starting at $b\ge R$ is at most $1500(b+1500)\sigma^{b-R}$, by backward induction. At the final crossing add the same reconstruction bound at $q=R$ for each prohibited site.

Summing through $2^x$, the [schedule theorem](../formal/Collatz/DescentLanding.lean) and [its application](../formal/Collatz/AdaptiveCover.lean) bound the count missing $[1,2^R]$ through shortcut time $128x$ or first landing there in $A$ by
$$
 (128x+1)\left(8\,960\,000 (R+33)\rho^R 2^x
                +32(R+1)|A|2^{x-R}\right)\quad(x\ge R).
$$
At or below the barrier the landing is the start itself. The original finite bound remains available and has a smaller prefactor.

The [uniform proof](CollatzUniformPassage.md) removes the factor linear in $x$ at every decay rate strictly above $\rho$. To check $\rho 2^{0.050044}<1$, [Lean verifies](../formal/Collatz/AdaptivePower.lean)
$$
 2\rho^{20}\le0.999387,\qquad
 0.999387^{125}\le0.92625,\qquad 2^{11}0.92625^{100}<1 .
$$
This gives $\rho^{250000}2^{12511}<1$. The [clock conversion](CollatzFiniteCoverage.md) yields the stated deadline.

## 4. Checking a complete period of over two trillion starts

The [independent checker](../checks/verify_adaptive.py) counts the set in (1) by splitting $q=l+k$. Use inputs $x+2^l i$ with $0\le x<2^l$, $0\le i<2^k$. Replacing zero by $2^q$ changes the endpoint from zero to one, both below the test. Fix $x$ and write $y=T^l x$ with $a$ odd inputs. Then
$$
 T^l(x+2^l i)=y+3^a i=z+2^k h,\quad 0\le z<2^k,\quad 0\le h<3^a,
$$
since $0\le y<3^a$. Each $z$ occurs once. Put $t=T^k z$, with $b$ odd inputs. The full endpoint is $t+3^b h$ with $h=(y-z)2^{-k}\bmod3^a$. Sort the residues $y2^{-k}$ by $a$ and count each allowed cyclic interval by binary search.

The [recorded counts](../checks/results/adaptive.txt) agree with direct enumeration for every $0\le R<q\le17$. With $q=41$, $R=40$ and $l=21$, exactly $95\,433\,511\,546$ out of $2^{41}$ endpoints exceed $2^{40}$. The upper bound in (1) rounds down to $2\,194\,789\,345\,213$. This is the first rank where (1) excludes any starts, since $4\rho^{39}\sigma\ge1>4\rho^{40}\sigma$. The count tests a single endpoint and says nothing about the eventual minimum of any one of those paths.
