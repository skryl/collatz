# A shorter slide from Euclidean floor sums

The conclusion of [Charged slide](CollatzChargedSlide.md) holds whenever
$$
                 m\ge10^7,\qquad K-D\ge5000m.                 \tag{1}
$$
For example $K\ge5030m$ suffices when $D=\lfloor11m/5\rfloor+G$ and $G\le27m$. The [earlier factorial bound](CollatzFactorialSlide.md) applies from $m=10^5$ under the stronger separation $K-D\ge5492m$. We keep its notation.

## 1. Allowing arbitrary indices

Use $N=H\ell$, $r=s=A\ell$ with $0<2A<H$. For integer lists $P,Q=(A,Q')$ of equal sum $S\ge H$, allow each entry of $P,Q'$ to be any integer in $[1,H]$. Replace (3) of the earlier bound by the cellwise inequalities
$$
 \sum_{t\in P}\left\lfloor\frac{(i+1)t-1}{H}\right\rfloor
       \le \left\lfloor\frac{(i+1)A}{H}\right\rfloor
            +\sum_{t\in Q'}\left\lfloor\frac{it}{H}\right\rfloor
    \qquad(0\le i<H).                                         \tag{2}
$$
For $z\in[i/H,(i+1)/H)$, the two types of floor on the lists are respectively upper and lower bounds on $\lfloor tz\rfloor$. They coincide when $t\mid H$. With $b_i=\lfloor((H-2A)(i+1)-1)/H\rfloor$, the standalone term is $\lfloor(i-b_i)/2\rfloor$. Thus the proof of §§1–3 there still gives a common divisor $F$ coprime to three with
$$
 F\ge 2^{J\ell}(S\ell+1)^{-L},\qquad
 L=1+|Q|,\qquad
 2^J\prod_{t\in Q}t^t\le\prod_{t\in P}t^t.
$$

For integers $1\le n_0\le 2^a$ and $n\ge0$, putting $t=\lfloor n/n_0\rfloor$ gives $n+1\le n_0(t+1)\le 2^{t+a}$. Consequently $(n+1)^{n_0}\le2^{n+an_0}$. Take $n_0=10^8$ and $a=27$. Then $F\ge2^j$ for
$$
             g=J-SL/10^8,\qquad j=\lfloor g\ell-27L\rfloor.      \tag{3}
$$

## 2. Four ranges

Use $h=d/m$ as in [Factorial slide](CollatzFactorialSlide.md) §4. The [integer checker](../checks/euclidean_slide.py) supplies the lists for (2) and the [Lean certificates](../formal/Collatz/EulerRows.lean) check (2) and (3) at each row.

|$h$|$H$|$A$|$p=H-A$|$T$|$w$|$M$|$E$|$J$|$S$|$L$|
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|$[0,500]$|12600|4725|7875|49927|25|278|3674|2718|20808|74|
|$[500,815]$|43680|15899|27781|176128|22|4897|9764|10013|80788|172|
|$[815,967]$|55440|19847|35593|225655|21|8936|10421|13068|111996|156|
|$[967,1000]$|55440|19737|35703|226352|21|9835|9777|13066|106360|164|

Each $A$ is odd and $6p\le T$, $3^{4p}\le2^T$. The same estimates for the main coefficient and remainder use
$$
  2^M13^{2A}8^A110^H\le9^p42^A104^H,\qquad
  2^E(w+9)^H\le8^p(w(w+1))^A .
$$
The scale after the sign choice now obeys $\ell\ge m t(h)$ with
$$
 t(h)=\frac{100(4000+h)}{317p}-\frac{2}{10^7}.
$$
For each row check the following linear inequalities at both endpoints.
$$
\begin{aligned}
 gt(h)&\ge 27L/10^7,\\
 (M+g)t(h)&\ge h+(27L+3)/10^7,\\
 (E+g)t(h)&\ge 1002+(27L+T+13)/10^7 .
\end{aligned}
$$
The [exact margins](../checks/results/euclidean_slide.txt) are all positive. Thus $j\ge0$, $M\ell+j\ge d+3$ and $E\ell+j\ge1002m+T+13$, as needed for the same divisibility contradiction.

## 3. Kernel evaluation by the Euclidean algorithm

[FactorFast](../formal/Collatz/FactorFast.lean) applies the previous bit test with $B=2^{37}$ and digit guard $2^{36}$. In each row $2HS<2^{36}$. The numerator now uses the upper floors of (2). The [new evaluator](../formal/Collatz/EulerPack.lean) packs an entire floor sequence in a logarithmic number of recursion steps.

For $u,v\ge1$ define
$$
 l_i=\lfloor iv/u\rfloor,\qquad h_i=\lfloor((i+1)v-1)/u\rfloor,\qquad
 G(u,v,p,q)=\sum_{i<u}p^i q^{l_i},\quad H(u,v,p,q)=\sum_{i<u}p^i q^{h_i}.
$$
Here $p,q$ denote integer bases. Splitting the rectangle $[0,u)\times[0,v)$ along the line of slope $v/u$ gives
$$
 (p-1)G(u,v,p,q)+p(q-1)H(v,u,q,p)=p^u q^v-1.                 \tag{4}
$$
Indeed $\sum_{i<u}p^i\sum_{j<l_i}q^j$ can be summed in the other order using $i>h_j(v,u)$, where $h_j(v,u)$ denotes the high floor with the dimensions interchanged. Multiply by $(p-1)(q-1)$ and sum the geometric series. With $q=1$ before multiplication, summing again for $j<h_i$ using $i\ge l_{j+1}(v,u)$ gives the two [packed identities](../formal/Collatz/EulerFloor.lean)
$$
\begin{aligned}
 (p-1)\sum_{i<u}p^i l_i+p H(v,u,1,p)&=v p^u,\\
 (p-1)\sum_{i<u}p^i h_i+G(v,u,1,p)&=(v-1)p^u+1 .
\end{aligned}
$$

Write $v=du+r$, $b=pq^d$. For $r>0$ we have $G(u,v,p,q)=G(u,r,b,q)$ and $H(u,v,p,q)=q^d H(u,r,b,q)$. Now use (4) in the appropriate orientation to recurse on $(r,u,q,b)$ with the other choice of sum. For $r=0$ the two sums equal $(b^u-1)/(b-1)$ and $q^{d-1}(b^u-1)/(b-1)$ respectively. The initial base $p=1$ in the recursive call is harmless since the initial slope is at least one. All divisions in the recursion are exact.
