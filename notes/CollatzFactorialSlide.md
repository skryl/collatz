# A factorial certificate for a shorter Collatz slide

In [Charged slide](CollatzChargedSlide.md), replace the lower bounds on $m$ and $K-D$ by $m\ge100000$ and
$$
                         K-D\ge5492m.                              \tag{1}
$$
Then the same conclusion holds. In particular $K\ge5522m$ suffices for $D=\lfloor11m/5\rfloor+G$ with $G\le27m$. The argument changes only the coefficient estimates in the proof of that lemma. This improvement concerns the location of a usable date.

## 1. Which prime powers can be charged?

Let $N,r,s$ be nonnegative integers with $r+s\le N$. Write $M_0,E_0$ for the Padé coefficients of [Translated barrier](CollatzTranslatedBarrier.md) §3. For a positive integer $d$ write $R=r\bmod d$, $S=s\bmod d$, $Q=(N-r-s)\bmod d$. Consider the test
$$
 A_d=\lfloor N/d\rfloor-\lfloor r/d\rfloor-\lfloor s/d\rfloor
                       -\lfloor(N-r-s)/d\rfloor=2 .              \tag{2}
$$
Whenever (2) holds at a prime power $d=p^j$, at least one of the two binomials of each nonzero summand of either coefficient has a carry at $d$ in the binomial valuation formula.

Indeed $R+S+Q\ge2d$. Put $I=i\bmod d$ for the summation index $i$. If $\binom Ni$ has no carry then $I\le N\bmod d=R+S+Q-2d$, so $I+d<R+S$. For a term in $M_0$ we have $i\le s$. Thus $I+((s-i)\bmod d)\ge S$, giving a carry in $\binom{r+s-i}r$. For a nonzero term of $E_0$ write $u=i-s-1\ge r$. Without a carry in $\binom ur$, we have $U=u\bmod d\ge R$. Now $I\equiv S+U+1\pmod d$ and $d<S+U+1<2d$. Hence $I+d\ge R+S+1$, a contradiction. The carries at different powers of one prime add, even if they come from different binomials.

## 2. A finite test for a factorial quotient

Use $N=H\ell$, $r=s=A\ell$, with $0<2A<H$. Choose two finite lists $P,Q$ of positive integers with equal sum $S\ge H$. Require $Q=(A,Q')$ and every entry of $P,Q'$ to divide $H$. For $0\le i<H$ set
$$
 b_i=\left\lfloor\frac{(H-2A)(i+1)-1}{H}\right\rfloor .
$$
Our certificate consists of the $H$ inequalities
$$
 \sum_{t\in P}\lfloor it/H\rfloor-\sum_{t\in Q'}\lfloor it/H\rfloor
       \le \max\!\left(\lfloor iA/H\rfloor,
                              \lfloor(i-b_i)/2\rfloor\right).       \tag{3}
$$
If they hold, then the reduced numerator of
$$
                 Z=\frac{\prod_{t\in P}(t\ell)!}
                         {\prod_{t\in Q}(t\ell)!}               \tag{4}
$$
divides both Padé coefficients.

For a prime power $d$, put $z=\{\ell/d\}$ and $i=\lfloor Hz\rfloor$. Equal sums cancel the integer part of $\ell/d$ in the factorial formula for the valuation. For $t\mid H$ we have $\lfloor tz\rfloor=\lfloor ti/H\rfloor$. Thus the contribution of $d$ to the valuation of (4) equals the left side of (3) minus $u=\lfloor Az\rfloor$. Now $u\ge\lfloor Ai/H\rfloor$, and $v=\lfloor(H-2A)z\rfloor\le b_i$. Since $A_d=i-2u-v\in\{0,1,2\}$, the contribution is at most
$$
            \max(0,\lfloor(i-v)/2\rfloor-u)=\mathbf1_{A_d=2}.
$$
Apply §1. After removing all factors of three from the reduced numerator we still have a common divisor $F$ with $F\ge Z/(S\ell+1)$. In fact at most one factor per power of three up to $H\ell$ contributes, and at higher powers all terms vanish.

## 3. Size at all scales

Let $J$ be a positive integer with
$$
                2^J\left(\prod_{t\in Q}t^t\right)
                        \le\left(\prod_{t\in P}t^t\right) .     \tag{5}
$$
Write $L=1+|Q|$. Comparing two multinomial coefficients gives
$$
                  F\ge \frac{2^{J\ell}}{(S\ell+1)^L} .         \tag{6}
$$
Indeed for a list $D$ of sum $S$ with entries $d_j$, the term of $(\sum d_j)^{S\ell}$ with multiplicities $d_j\ell$ is maximal. If a term has one multiplicity $n_i>d_i\ell$ and another $n_j<d_j\ell$, moving one from $i$ to $j$ multiplies its size by $n_id_j/((n_j+1)d_i)\ge1$. Repetition reaches the claimed term. It is therefore at least $S^{S\ell}/(S\ell+1)^{|D|}$ and at most $S^{S\ell}$. Divide the lower bound for $Q$ by the upper bound for $P$ and use (4), (5) and §2.

By the elementary bound $(n+1)^{20000}\le2^{300000+n}$ of [Symmetric divisor](CollatzSymmetricDivisor.md), (6) gives $F\ge 2^j$, where
$$
       g=J-SL/20000,\qquad j=\lfloor g\ell-15L\rfloor .
$$

## 4. Four ranges of the reduced difference

The [integer checker](../checks/factorial_slide.py) specifies the lists, with multiplicity, and checks (3), (5), and all the inequalities below. The lists were found by optimizing the linear expression $\sum_{t\in P} t\log_2t-\sum_{t\in Q}t\log_2t$ over integer multiplicities subject to the equal sums and (3). Verification uses neither logarithms nor optimization.

Use the [charged slide](CollatzChargedSlide.md) proof with the same definitions of $x,y,\delta,d,a,c,u,v$ there. Here $d$ again denotes the number $\lfloor\log_2\delta\rfloor$, and $h=d/m$. In place of its (2) we have
$$
                 a\ge4492m+d,\qquad317c\ge200(4492m+d)
$$
by (1). Set $p=H-A$ and use the following parameters.

|$h$|$H$|$A$|$p$|$T$|$w$|$M$|$E$|$J$|$S$|$L$|
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|$[0,600]$|5040|1869|3171|20104|24|282|1337|926|5384|13|
|$[600,832]$|5040|1833|3207|20332|22|577|1117|1022|6095|31|
|$[832,895]$|8400|3017|5383|34128|21|1273|1636|1603|12136|43|
|$[895,1000]$|12600|4493|8107|51398|21|2175|2265|2579|18739|57|

Here $A$ is odd, $6p\le T$, $3^{4p}\le 2^T$. The main and remainder bounds of Charged slide §2 use
$$
    2^M13^{2A}8^A110^H\le9^p 42^A104^H,\qquad
    2^E(w+9)^H\le8^p(w(w+1))^A.
$$
Thus $2^{M\ell}M_0\le9^{p\ell}$ and $2^{E\ell}E_0\le8^{p\ell}$. The sign choice in that section yields $\ell\ge m t(h)$ with
$$
             t(h)=\frac{100(4492+h)}{317p}-\frac2{100000}.
$$
At both endpoints of each row,
$$
   gt(h)\ge15L/100000,\qquad
   (M+g)t(h)\ge h+(15L+3)/100000,\qquad
   (E+g)t(h)\ge1002+(15L+T+13)/100000.
$$
By linearity this holds over the full interval. Since $d$ is integral and $m\ge100000$, we conclude $j\ge0$, $M\ell+j\ge d+3$ and $E\ell+j\ge1002m+T+13$. The same positive divisibility contradiction of Charged slide §3 proves the claim.

## 5. Checking a whole row at once

The [Lean verifier](../formal/Collatz/FactorFast.lean) accelerates (3) using only natural number arithmetic. Put $U=2^{32}$, $B=2U$, and use $[f]=\sum_{0\le i<H}f(i)B^i$. For $t\mid H$ write $j=H/t$. Grouping consecutive terms in blocks of length $j$ gives
$$
 (B-1)[\lfloor i t/H\rfloor]
       =(t-1)B^H+1-\frac{B^H-1}{B^j-1}.
$$
In particular $t=H$ gives $[i]$, and $[1]=(B^H-1)/(B-1)$. Thus the two sides
$$
 x_i=H\sum_{t\in P}\lfloor it/H\rfloor,\qquad
 y_i=A(i+1)+H\sum_{t\in Q'}\lfloor it/H\rfloor
$$
can each be packed by a short sum. Both are bounded above by $H(\sum P+\sum Q)<U$. Hence the digits of $U[1]+[y]-[x]$ are exactly $U+y_i-x_i$, with neither carries nor borrows. Its bitwise AND with $U[1]$ equals $U[1]$ precisely when $x_i\le y_i$ for every $i$. This proves (3) since $\lfloor(i-b_i)/2\rfloor=\lfloor A(i+1)/H\rfloor$. The [four certificates](../formal/Collatz/FactorSpeed.lean) use this comparison in the Lean kernel, while the Python checker evaluates (3) directly at each point.
