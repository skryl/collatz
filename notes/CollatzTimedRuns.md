# Consecutive starts reaching 1 near a prescribed integer

Let $C$ be the ordinary Collatz map and $T$ the shortcut map, which sends an odd $m$ directly to $(3m+1)/2$. Write $\alpha=\log_2 3$, and let $\rho=1/4.116201$. Unqualified logarithms are natural.

**Result.** There are absolute constants $c_1,c_2,A>0$ such that, for every sufficiently large $K$ and **every** $x\ge 2^{3K}$, the interval
$$
 \left(x,\ x+\frac{Ax}{K^\rho\exp(c_1\sqrt{\log K})}\right]
$$
contains a run of $d=\left\lfloor\exp\!\left(c_2\sqrt{\min\{K,\log(\log_2 x)\}}\right)\right\rfloor$ consecutive integers that reach 1. They all first reach 1 at the same ordinary Collatz time, at most $\log_2 n+K$ for the least member $n$. They also have a common shortcut first-arrival time obeying that bound. Since $x\ge2^{3K}$, the result gives at least $\lfloor\exp(c_2\sqrt{\log K})\rfloor$ consecutive starts for every allowed $x$. Taking $K=\lfloor(\log_2 x)/4\rfloor$ gives a run of order $\exp(c_2\sqrt{\log\log x})$ near every sufficiently large location. The proof below is a mathematical deduction from the following external results and finite affine identities.

* Jivatmanx's December 3 research note gives $\Pr(\tau_D>h)\le C_0(1+\log D)/\sqrt{h+1}$. Here fusion means that all $D$ consecutive starts have the same shortcut endpoint and the same number of odd inputs. The note already obtains positive proportions of anchors for much longer blocks reaching a prescribed target at a common ordinary first-arrival time, in intervals of length at least $Y/(\log Y)^{1/10}$ in $[Y,2Y]$. Here the clock budget and the size of the interval are both prescribed. [Jivatmanx, theorem and last page](https://raw.githubusercontent.com/Jivatmanx/open-math-agents/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf)
* Mazur proves a positive lower proportion of starts reaching 1 within $10.46\log Y$ ordinary steps among starts up to every sufficiently large $Y$. [Mazur, Theorem 1.1](https://proofatlas.ai/formalizations/positive-density-log-time-collatz/)
* Theorem 1 of Bondareva, Luchin and Salikhov yields $\|j\alpha\|\ge c_0j^{-1/\rho}$ for every integer $j\ge1$, where $\|\cdot\|$ denotes distance to the nearest integer. Apply their linear-form bound to $j\log3-p\log2$, with $p$ nearest $j\alpha$, and reduce $c_0>0$ to cover the finitely many small $j$. [Published two-logarithm estimate](https://www.chebsbornik.ru/jour/article/download/422/362)

## A fast interval of seeds

There exist absolute $b,\sigma>0$ such that, at every sufficiently large $Y$, some block of $D=\lfloor\exp(b\sqrt{\log Y})\rfloor$ consecutive integers starting in $[\sigma Y,Y]$ consists entirely of starts reaching 1 in $O(\log Y)$ ordinary steps. Indeed, take $f=\lfloor(\log_2 Y)/2\rfloor$. The unfused event is periodic modulo $2^f$, since exchanging any start for its translate by $2^f$ adds $3^s$ to its shortcut endpoint when its prefix has $s$ odd inputs. The exceptional fraction up to $Y$ is at most $C_0(1+\log D)/\sqrt{f+1}+2^f/Y$. Choose $\sigma$ and then $b$ sufficiently small relative to Mazur's positive density. At least one fast anchor in $[\sigma Y,Y]$ fuses with its full block. If it first reaches 1 at or after the common shortcut time $f$, each block member follows it from that time. If it has reached 1 already, the shared state is on the cycle $1,2$. In both cases each member needs at most $O(\log Y)$ shortcut steps and hence $O(\log Y)$ ordinary steps.

## A common continuation for the run

Write $U=\log K$ and $V=\log_2 x$. Choose $c_2$ sufficiently small. The fusion estimate provides a horizon $h\le C_3(1+\log d)^2$ for which a block of length $d$ has positive probability of counted fusion. We can take $h\ge\log_2d$ and, for large $K$, have
$$
 h\le 0.01\min(K,\log V).
$$
Choose an integer representative $1\le r_0\le2^h$ of a successful binary cylinder. Let $v$ be the common endpoint of $r_0,\ldots,r_0+d-1$ after $h$ shortcut steps, and $s$ the common count of odd inputs. Since $d\ge2$, $s\ge1$. Its last odd input produces a unit modulo 3 and the later halvings preserve this property, so $v$ is a unit modulo $Q=3^s$. For all $z\ge0$ and $0\le i<d$, preservation of the parity prefix gives the exact identity
$$
 T^h(2^hz+r_0+i)=Qz+v .
$$

Set $y=v+Q(x-r_0)/2^h$. A visitor $m$ to 1 just above $y$ and congruent to $v\pmod Q$ gives the desired anchor $n=2^h(m-v)/Q+r_0$. Uniformly for the stated parameters, $y=(Qx/2^h)(1+o(1))$ and $\log_2 y\ge V-h-1$. Indeed $d,r_0\le2^h$, $v\le2^h(r_0+d)\le2^{2h+1}$ by $T(w)\le2w$, and $V\ge3K$. Also $Q\le3^h\le V^{0.01\log3}=o(V)$. This last bound will permit an exact residue adjustment.

## A spatially localized fast visitor

Let $N=\lfloor K/8\rfloor$ and $q$ be the largest continued-fraction denominator of $\alpha$ at most $N$. The next denominator exceeds $N$, so $c_0 q^{-1/\rho}\le\|q\alpha\|<1/N$ gives $q\gg K^\rho$. Set
$$
 H=\lfloor\exp(b\sqrt{\log q})\rfloor,\qquad Y=\lfloor qH/256\rfloor .
$$
Then $Y\ge q$, $\log Y=O(\log K)$, and the fast interval at height $Y$ contains $H$ consecutive fast seeds. Its interval of base-two logarithms has width greater than $8/q$ because the seeds lie in $[\sigma Y,2Y]$ and $(H-1)/(2Y\log2)>8/q$. Within this interval the seeds coprime to 3 have log spacing $O(1/Y)$, also at its ends.

From any admissible seed $w$ take $j$ successive inverse moves. For each current unit $u$ choose $4\le e\le9$ with $2^eu\equiv4\pmod9$, and let $u'=(2^eu-1)/3$. The order of 2 modulo 9 is six, so this choice exists. Then $u'$ is odd, $u'\equiv1\pmod3$, $5u\le u'\le171u$, and the specified path takes $e$ shortcut steps back to $u$ with a single odd input. Let $w_j$ be the resulting start and $B_j$ the sum of the $j$ exponents. The identity
$$
 \log_2 w_j=\log_2w+B_j-j\alpha-E_j,\qquad
 E_j=\sum_{i=1}^j\log_2(1+1/(3w_i))=O(1/Y)
$$
follows by multiplication; geometric growth makes the bound uniform in $j$.

The circular gaps of $j\alpha\pmod1$ for $1\le j\le q$ are at most $3/q$. Indeed these points are within $1/q$ of a translate of the uniform grid, by the convergent approximant $p/q$. Using only positive indices here ensures a final inverse move. Translate by $\log_2 y+D_0/Y$, with $D_0$ larger than the uniform bound on $YE_j$. Some translated point is in the log-seed interval with a margin of at least $1/q$ from either end. Choose the first admissible seed at or above it, at log distance $O(1/Y)$. Thus a dyadic multiple $m_0=2^r w_j$ satisfies $0<m_0-y\ll y/Y$. Its exponent obeys
$$
 r\ge\log_2 y-\log_2(2Y)-N\log_2(171)\ge V/2
$$
for all sufficiently large $K$, using $V\ge3K$, $h\le0.01K$, $\log Y=O(\log K)$, and $\log_2(171)<8$. In particular $r\ge2Q$ uniformly.

## An exact adjustment to the required residue

Write $3w_j+1=2^e w_{j-1}$ for the final inverse move, and put $E=r+e$. The integer $2^E w_{j-1}-3v$ is a unit modulo $3Q$. Since 2 generates all units modulo $3Q=3^{s+1}$, there is $0\le r'<2Q$ satisfying
$$
 2^{r'}\equiv 2^Ew_{j-1}-3v\pmod{3Q}.
$$
For completeness the order is $2\cdot3^s$, by $v_3(4^{3^i}-1)=i+1$ from binomial induction. Now set
$$
 m=\frac{2^E w_{j-1}-2^{r'}}{3}
  =2^{r'}\frac{2^{E-r'} w_{j-1}-1}{3}
  = m_0+\frac{2^r-2^{r'}}{3}.
$$
The first expression gives $m\equiv v\pmod Q$. The congruence gives exact divisibility in the middle expression, and its quotient is positive and odd since $E-r'\ge e\ge4$. After $r'$ initial halvings, exactly $E-r'$ further shortcut steps take this quotient to $w_{j-1}$ with one odd input. The total time and number of odd steps in the altered segment therefore agree with those of the original route from $m_0$. The final expression and $r'\le r$ give
$$
 y<m_0\le m\le m_0+2^r/3=m_0\big(1+1/(3w_j)\big).
$$
As $w_j\ge w\ge\sigma Y$, the adjustment preserves $m-y\ll y/Y$. Its cost has no factor depending on the modulus $Q$.

## Location and first arrival

Lift $m$ to $n=2^h(m-v)/Q+r_0$. The overshoot is $0<n-x=2^h(m-y)/Q\ll x/Y$ uniformly. Since $q\gg K^\rho$, we have $H\gg\exp(b\sqrt{\rho\log K})$. Thus $1/Y\ll K^{-\rho}\exp(-b\sqrt{\rho\log K})$; adding $d-1$ for the last block member fits the same width. For this last observation $d\le\exp(c_2\sqrt K)$ and $x\ge2^{3K}$ suffice. For instance one can use $c_1=b\sqrt\rho/2$ in the stated result.

The ordinary time from $m$ to 1 along the specified route is at most $r+B_j+j+O(\log Y)$. By the log identity and $m\ge m_0$, this is at most $\log_2 m+(\alpha+1)N+O(\log K)$. The block first takes $h+s$ ordinary steps to $m$. Since $m=(Qn/2^h)(1+o(1))$, $\log_2Q=s\alpha$, and $s\le h$, the combined clock is at most
$$
 \log_2 n+(\alpha+1)(N+s)+O(\log K)
 \le \log_2 n+K,
$$
using $N\le K/8$ and $s\le0.01K$. All shortcut states along the initial $h$ steps are at least $n/2^h>1$, and any intermediate ordinary tripling step only increases the state. Every member consequently follows the common continuation to its first hit, at identical ordinary times and also at identical shortcut times.

### Using the measured rotation gaps

The same construction admits a sharper pointwise parameter. Once the fusion cylinder has been chosen, take
$$
 N'=\left\lfloor\frac{K}{\alpha+1}-h-20\log K\right\rfloor .
$$
Let $g$ be the largest circular gap among $j\alpha\pmod1$ for $1\le j\le N'$, and put $R=1/g$. One can replace the displayed spatial width by $O(x/[R\exp(b\sqrt{\log R})])$ with the same $d$ and the same ordinary-time budget. If $q'$ is the last denominator at most $N'$, then $q'/3\le R\le N'$. In particular this version retains the information from the orbit points between denominator scales.

Here use an inverse exponent $e\in\{2,3,4,5\}$ with $2^e u\equiv4$ or $7\pmod9$. The two exponents of the needed parity give distinct residues congruent to 1 modulo 3, so at least one avoids 1 modulo 9. Its parent is still a unit, growing by a factor between $5/4$ and $32/3$ for $u\ge4$. The logarithmic error is again $O(1/Y)$. Take $H=\lfloor\exp(b\sqrt{\log R})\rfloor$ and $Y=\lfloor RH/256\rfloor$. The seed arc exceeds $8g$, so the phase selection holds with margins $g$. The largest pre-dilation seed is at most $2Y(32/3)^{N'}$, whose base-two logarithm is at most $1.33K+O(\log K)$. The required $r\ge V/2$ still holds, and the residue adjustment goes through.

For the explicit clock reserve, the fused seed block at height $Y$ can use ordinary hitting time at most $10.46\log Y+2$. If the fast anchor first hits after fusion, the equal odd counts up to $f$ give the same ordinary clock. A hit before fusion puts the common state on the ordinary cycle by time $2f$. Here $\log Y\le2\log K$ for large $K$. In the last clock estimate above we can therefore replace $O(\log K)$ by $21\log K+O(1)$. The reserve of $20\log K$ inverse indices absorbs it after multiplication by $\alpha+1$, and $s\le h$.
