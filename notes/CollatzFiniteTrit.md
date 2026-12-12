# A ternary fourth moment for finite Collatz words

[Lean theorem](../formal/Collatz/TritEnergy.lean) · [Table](../formal/Collatz/TritTable.lean) · [Integer checks](../checks/results/trit_table.txt) · [Application](CollatzStoppedBlocks.md) · [Plan 030](../plans/030-landing-information-and-descent.md)

Let $T(2x)=x$, $T(2x+1)=3x+2$. Write $N_j(x)$ for the number of odd inputs in the first $j$ steps and
$$
 B_j(x)=2^j T^j x-3^{N_j(x)}x,\qquad
 E_{j,m}=\{0\le x<2^j\mid N_j(x)=m\}.
$$
Use $a=1709000051/10^9$, $p=a/(1+a)$, $b=1/(1+a)$ and $\lambda=17171/50000=0.34342$.

**Theorem.** For every $L,m\ge0$ and $j\in\mathbb Z$, let $\Delta F=F(x)-F(y)-F(z)+F(w)$. Then
$$
 \sum_{x,y,z,w\in E_{L,m}} a^{4m}
      {\bf1}_{\Delta B_L\equiv j\bmod 3^m}
 \le 10^{25}\lambda^m(1+a)^{4L}. \tag{1}
$$
The estimate uses the original Bernoulli weights restricted to the specified odd count. Conditioning and renormalizing that count would change the bound. The constant is deliberately large. The exact rate enters the descent calculation through $3\lambda=1.03026$.

The idea is related to the residue estimates in [Weaver and Wren, paper 110](https://rstation.ai/problems/collatz/papers/110/v1) and the [third moment for differences](CollatzTritCubic.md). The argument here uses finite words throughout. Lean reduces explicit integer inequalities and then proves the estimate for arbitrarily many digits.

## 1. Remove one bit at a time

Give an input in $E_{u,m}$ weight $a^m/(1+a)^u$. The total is at most one by the parity-word bijection. Use the product weight for pairs of inputs. For $3\nmid c$, define two masses at residue $x\bmod 3^m$.

* $F_m(u,v,c,x)$ counts pairs $(i,j)\in E_{u,m}\times E_{v,m}$ with $T^ui\equiv cT^vj+x$.
* $H_m(u,v,c,x)$ counts pairs in $E_{u,m-1}\times E_{v,m}$ with $3T^ui+1\equiv cT^vj+x$.

The second mass is used only at $m>0$. Both are between zero and one. Choose $d$ with $2d\equiv c\bmod 3^m$. The [two recursions](../formal/Collatz/TritStep.lean) at $m>0$ are
$$
\begin{aligned}
 F_m(u+1,v,c,x)
 &\le p H_m(u,v,2c,2x)+b F_m(u,v,2c,2x),\\
 H_m(u,v+1,c,x)
 &\le b H_m(u,v,d,x)\\
 &\quad+p\,{\bf1}_{x+d\equiv1\bmod3}
 F_{m-1}(u,v,d,\lfloor(x+d)/3\rfloor).
\end{aligned} \tag{2}
$$
At these depths $F_m(0,v,c,x)=H_m(u,0,c,x)=0$.

For the first inequality remove the last bit of the first word. Its representative $i$ becomes $i\bmod2^u$. Changing the representative by $2^uh$ changes the endpoint by $3^{N_u(i)}h$. The doubled endpoint at the next step is $T^ui$ or $3T^ui+1$, so both cases retain precision $3^m$. The last bit contributes weight $b$ or $p$. There is no multiplicity loss. Two representatives with the same shorter word and the same total count have the same last bit, hence the same full word. The [removal proof](../formal/Collatz/TritPeel.lean) handles zero-length prefixes too.

For the second inequality remove the last bit of the second word. In the odd case the remaining congruence is $3Y+1\equiv d(3Z+1)+x$. Reduction modulo three forces $x+d\equiv1$, after which subtraction and division leave $m-1$ digits. Only the odd term lowers the ternary precision.

## 2. A finite bound on all deeper residues

For a function $f$ of residues modulo $3^{n+5}$ put
$$
 \|f\|_{n,x}^2=\sum_{0\le t<3^n} f(x+243t)^2.
$$
The certificate uses integer functions $U,W$ on $(c,x)\bmod243$ and $A$ on $(c,x)\bmod81$. They lie between $1$ and $10^{10}$. Lean checks, for all unit first coordinates,
$$
\begin{aligned}
 p U(2c,2x)+b W(2c,2x)&\le W(c,x),\\
 b U(d,x)+3p\,{\bf1}_{x+d\equiv1\bmod3} A(d,\lfloor(x+d)/3\rfloor)&\le U(2d,x),\\
 \sum_{i=0}^2 W(d,y+81i)^2&\le 9\lambda A(d,y)^2 .
\end{aligned} \tag{3}
$$
For the last line it suffices to take $0\le y<81$ by cyclic permutation. The [checker](../formal/Collatz/TritChecks.lean) uses $162\cdot243$ tests in each of the first two lines and $162\cdot81$ in the last. The [independent Python check](../checks/verify_trit_table.py) reads the actual packed rows in the Lean source. The largest ratio of the last sum to $3A(d,y)^2$ is $2295682809401/2228273530668\le1.03026$. Table generation can use floating point. Verification uses integers.

We claim for $m=n+5$, uniformly in $u,v$,
$$
 \|F_m(u,v,c,\cdot)\|_{n,x}^2\le W(c,x)^2\lambda^n,\qquad
 \|H_m(u,v,c,\cdot)\|_{n,x}^2\le U(c,x)^2\lambda^n. \tag{4}
$$
At $n=0$ the bounds follow from the total masses. Increase $n$ by one. First prove the $H$ bound by induction on $v$. The even term in (2) uses the shorter second word at the same precision. If the odd term is allowed, the new argument runs through $\lfloor(x+d)/3\rfloor+81t$ for $0\le t<3^{n+1}$. Writing $t=3j+i$ partitions this into three families at depth $n$. By the previous $F$ bound and (3) the squared norm is at most $9A^2\lambda^{n+1}$. The triangle inequality and the second line of (3) now give the claimed $H$ bound.

Next use induction on $u$ in the first inequality of (2). Doubling permutes the $3^{n+1}$ lifts of $x$ onto those of $2x$. The new $H$ estimate and the shorter first word give the two bounds required by the first line of (3). See [the square-sum lemmas](../formal/Collatz/TritLift.lean) and [the induction](../formal/Collatz/TritTransfer.lean).

## 3. Every shift costs at most the zero shift

Sum (4) over $x<243$ to bound $\sum_x F_m(L,L,1,x)^2$ by $243\cdot10^{20}\lambda^{m-5}\le10^{25}\lambda^m$. For $m<5$ the bound follows from $F_m\le1$. On the fixed-count class $B_L(i)\equiv2^LT^Li\bmod3^m$. Thus the left side of (1), divided by $(1+a)^{4L}$, is the inner product of $F_m(L,L,1,\cdot)$ with its translate by $2^{-L}j$. Cauchy–Schwarz proves (1). The [formal translation argument](../formal/Collatz/TritFour.lean) includes arbitrary signed shifts and modulus one.

This controls a weighted collision count. It leaves open the probability of missing every successful landing in a critical window.
