# A sparse approximation with a smaller supremum norm

Use $T(2n)=n,\ T(2n+1)=3n+2$ on integers, let $Q_t(n)$ count the odd inputs in $t$ steps, and put $\alpha=\log_2 3,\ e(s)=\exp(2\pi i s)$. All unmarked logarithms are natural. The only orbit estimate used is [Fair pairs](CollatzFairPairProof.md) (4), FP, for two starts at a fixed additive displacement. The proof uses a complex deformation of the frequency lifts in the argument for [logarithmic intervals](CollatzAnyLog.md). This strengthens the supremum bound of [Sparse tails](CollatzSparseTail.md) §6 while retaining an exponentially small pointwise error envelope.

## 1. Operator theorem

Fix integers $b,m\ge1$, $k=bm$, and $0<\delta<1/100$. Write
$$
                         u=\delta^4 m .
$$
We require $u\ge C(\delta^{-4} b+\log(2+k))$ for a sufficiently large absolute $C$. Partition the $m$ successive blocks of length $b$ into consecutive groups of lengths from $\lceil C_0\delta^{-4}\rceil$ to twice this number in **blocks**, for a sufficiently large absolute $C_0$. All these choices are fixed independently of the input. Let $J(n)$ be the tuple of odd counts on these groups. Fix any test of the tuple, accepting only tuples such that every suffix of whole groups, of total length $l$ in steps and total count $p'$, satisfies
$$
                            \alpha p'-l\le S                   \tag{1}
$$
where $0\le S\le c_0 u$ and $c_0>0$ is a sufficiently small absolute constant.

Use the restricted operator
$$
 Uh(n,r)=\mathbf1_{\{J(n)\ \mathrm{accepted}\}}
                     h(T^k n,r+Q_k(n))
$$
on bounded tests of an integer state and a nonnegative integer register. There are a linear operator $G$ and a nonnegative function $A$ of period $2^k$ with the following properties for absolute $c,C'>0$.

* For all $n,r$ and all bounded tests, including Hilbert-valued tests,
$$
       \|(U-G)h(n,r)\|\le A(n)\|h\|_\infty,\qquad
       \big(2^{-k}\sum_{0\le n<2^k} A(n)^2\big)^{1/2}
                                            \le e^{-cu}.        \tag{2}
$$
* The absolute row sums of $G$ are at most $\exp(C'm)$. The transitions ending at $(n',r+p)$ have accepted counts of total $p$. Except for absolute row mass $\le e^{-k^2}$, all satisfy
$$
            |n'-3^p2^{-k}n|\le 2^{S+C'(\delta^{-4}b+\log(2+k))}.   \tag{3}
$$
* A single mode $h(n,r)=e(\xi n)v_r$ goes to a sum of modes from a common list independent of $r$ and the bounded coefficients $v_r$. Even over the entire signed frequency interval the output frequencies lie on at most
$$
                     \exp(C'(\delta k+m\log(2b)))              \tag{4}
$$
affine pieces modulo one. Each piece has slope $3^p2^{-k}$ for an accepted total $p$.
* With the notation of Sparse tails §1, the operator norm of $U-G$ from $\|\cdot\|_{v-k}$ to $\|\cdot\|_v$ is at most $e^{-cu}$ whenever $v\ge k$.

Under uniform input modulo $2^k$ the test accepting all tuples satisfying (1) rejects with probability at most $m2^{-S}$, by the fair parity law and $\mathbb E[3^{p'}2^{-l}]=1$ on each suffix. One may also test the total odd count against any desired interval.

## 2. A contraction with a complex parameter

An operator on state and count will be represented by its kernel in the last integer state $v$ and the **remaining** total count $p$. When $t$ steps remain the kernel is an array $W(n,L;p,v)$ where $L$ records the group counts already read, including the current partial group. The set of registers $L$ depends only on the date. Give the array the norm
$$
        \|W\|_{(t)}=
       \max_L\left(2^{-t}\sum_{0\le n<2^t}
                     \sum_{p=0}^t\sum_{v\in\mathbb Z}|W(n,L;p,v)|^2
             \right)^{1/2}.
$$
We require the covariance
$$
               W(n+2^t,L;p,v)=W(n,L;p,v-3^p).                     \tag{5}
$$
At $t=0$ use $W(n,L;0,v)=\mathbf1_{\{L\ \mathrm{accepted}\}}\mathbf1_{v=n}$.

An exact pullback of $l$ steps sends $W$ to $W(T^l n,L';p-q,v)$ with $q=Q_l(n)$, $L'$ obtained by updating $L$, and out-of-range terms zero. This has norm at most one from date $t$ to $t+l$ and preserves (5). Indeed after fixing the low $l$ bits the count and the register are fixed and $T^l n$ advances by the odd stride $3^q$ on the quotient. The squared row norm is periodic. We write $V$ for the pullback of one block, so $V^j$ pulls back $jb$ steps, updating group counts according to the date.

Use an integer convolution $P$ with a symmetric probability kernel $\pi$ such that its multiplier belongs to $[0,1]$, vanishes outside $\|\xi\|\le 2^{-2b-2}$, and
$$
                     \Pr_\pi\{|h|>2^{2b} R\}\ll e^{-c\sqrt R}
                            \qquad(R\ge1).                          \tag{6}
$$
Here $\|\xi\|$ is distance to the nearest integer. For example take weights proportional to $\phi(2^{-2b}h)$, where
$$
               \phi(x)=\prod_{j\ge1}
                   \left(\frac{\sin(x/(10j^2))}{x/(10j^2)}\right)^2 .
$$
They sum to order $2^{2b}$ before normalization. The product is positive near zero and its first $\lfloor\sqrt{|x|/20}\rfloor$ factors give the square-root exponential bound. The Fourier transform is nonnegative and supported inside $[-1/4,1/4]$ by the triangular transforms of the factors, convolution and dominated convergence. Periodizing the rescaled transform gives the stated multiplier by its absolutely summable Fourier coefficients.

Convolution acts in the $n$ variable. Translation by one in (5) is unitary in the Hilbert norm for each fixed $L$, since crossing the boundary translates $v$ by an integer depending on $p$. Therefore $P$ is a positive self-adjoint contraction there, by the spectral theorem for the translation. Put $D=1-P$. In particular
$$
           F(z)=\big[(P+zD)V\big]^m W_{\rm terminal}
               \quad\text{satisfies}\quad
           \|F(z)\|_{(k)}\le 1\quad(|z|\le1).                       \tag{7}
$$
At $z=1$ this polynomial is the kernel of $U$. Its coefficients already include the test of the full tuple.

## 3. Growth at the evaluation point

If the next $j$ blocks lie in a single group, then at any date
$$
                         \|D V^j\|\ll j^{-1/4},                      \tag{8}
$$
in the array norms between the corresponding dates. Indeed compare $n$ and $n+h$ with $h\sim\pi$. Under a uniform low word of $jb$ bits their endpoints and counts agree except on probability at most
$$
       C\,\mathbb E_\pi\sqrt{(1+\log(1+|h|))/(jb)}
                               \ll j^{-1/2}
$$
by FP (4) and (6). Agreement is determined by those bits, as equal counts give equal slopes in the remaining quotient. It also makes the updated register identical because these steps are in one group. On each failed word and shift the squared row difference, averaged over the remaining quotient, is at most four times the squared norm at the later date. Both input paths use fixed register updates and odd strides as in §2. Apply Jensen in $h$ to conclude (8).

For $0<r<1/10$ and $|z-1|\le 2r$ expand $(P+zD)V=(1+(z-1)D)V$ in one group of length $a$ blocks. A term with $l$ perturbations consists of some initial exact blocks followed by factors $(z-1)DV^{j_i}$ with $j_i\ge1$. The initial length is forced by $a$ and the $j_i$. Taking $\beta=C_1 r^{4/3}$ with sufficiently large absolute $C_1$, its total norm summed over all terms is bounded by
$$
     e^{\beta a}\sum_{l\ge0}
       \left(C_2 r\sum_{j\ge1} j^{-1/4}e^{-\beta j}\right)^l
                            \le 2e^{\beta a}.
$$
Here $C_2$ includes (8), and the inner sum is $O(\beta^{-3/4})$ by integration. Thus
$$
           \log\|F(z)\|_{(k)}
               \le C_1 m r^{4/3} + m\delta^4(\log 2)/C_0
                          \qquad(|z-1|\le2r).                    \tag{9}
$$

## 4. Discarding coefficients

Set $r=c_1\delta^3$ with a sufficiently small absolute $c_1>0$, then choose $C_0$ sufficiently large. The right side of (9) is at most $\delta m r/100$. Write $F(z)=\sum_j F_j z^j$, $M=\lfloor\delta m\rfloor$, $N=\lceil 100/r\rceil$, $l=\lfloor M/(2N)\rfloor$. Define
$$
             A(w)=\big((1+w+\cdots+w^{N-1})/N\big)^l
                  =\sum_j a_j w^j .
$$
Here $l\gg \delta m r$, $\sum a_j=1$, $a_j\ge0$ and $\deg A\le M/2$ by the size hypothesis. Use the following kernel for $G$,
$$
                     \sum_{j\le M} F_j \sum_{q\le M-j}a_q .
$$
The omitted kernel is exactly
$$
             \frac1{2\pi i}\oint
                   F(z) z^{-M-1} A(z)\,\frac{dz}{z-1}               \tag{10}
$$
for any positively oriented simple curve enclosing zero and one. This follows by first integrating on a circle of radius greater than one and extracting coefficients. The integrals are of a finite linear combination of vectors.

Take the unit circle except for $|\arg z|<r$, and connect the remaining ends by two radial lines out to radius $1+r$ and the intervening outer arc. On all portions with $|\arg z|\ge r$ and $1\le |z|\le1+r$,
$$
            |A(z)|\le |z|^{M/2}
                 \left(\frac{2}{N|1-z|}\right)^l
                             \le |z|^{M/2} 10^{-l}.
$$
On the unit arc use (7). On the radial lines one needs to absorb (9) as well. Since $l\ge\delta m r/500$ for the stated large constants, choose $c_1$ smaller and $C_0$ larger so that (9) is at most $\delta m r/1000$. This adjustment is independent of all parameters. On the outer arc $|A(z)|\le |z|^{M/2}$, so (9) and $(1+r)^{-M/2}$ give exponential decay there too. Both the radial lines and outer arc lie in $|z-1|\le2r$. Bounding the integral of $|dz|/|z-1|$ by $O(1/r)$ and absorbing it by the size hypothesis proves
$$
                       \|F(1)-G\|_{(k)}\le e^{-c_2 u}.            \tag{11}
$$

## 5. Rows and frequencies

Each factor $P$ or $D$ is a linear combination of shifts of total absolute mass at most one or two respectively. Thus the defining sum for $G$ has total absolute row mass at most $3^m$. Expanding each $D=1-P$, the total absolute row mass involving any shift above $2^{2b} k^6$ in magnitude is less than $e^{-2k^2}$ for large $k$ by (6). Every path has the affine slope specified by its total count. For paths with the other shifts, each shift and each odd-step additive correction is multiplied by a suffix slope bounded by
$$
                         2^{S+O(\delta^{-4} b)}
$$
using (1) and at most one partial group. Summing these contributions proves (3), also for the exact kernel.

By (5) the $\ell^1$ row norm of $F(1)-G$ is periodic in the starting integer $n$. Call this norm $A(n)$, with the initial empty register. Within (3) there are at most
$$
                     2^{S+O(\delta^{-4}b+\log(2+k))}
$$
possible terminal pairs of endpoint and total. Cauchy–Schwarz there and the absolute tail estimate elsewhere prove (2) from (11), choosing $c_0$ small and $C$ large. To obtain the progression estimate, fix the first $k$ bits of the progression index and sum the absolute row weights. For each endpoint and total the remaining $v-k$ bits have an odd stride by (5). The triangle inequality bounds this part of the norm by $A(n)\|h\|_{v-k}$. Squaring and averaging over the first bits proves the assertion since their initial values run once through the residues.

Finally, for a single test frequency $\xi$ at the end of one block, the pullback $V$ uses, for each count $p$ on that block, frequencies $\xi'$ satisfying
$$
                            2^b \xi'=3^p\xi\bmod 1 .
$$
This follows by the affine identity on each low word. The coefficient depends on the count through the decomposition into those low words and the updated registers. A factor $P$ keeps only $|\xi'|\le 2^{-2b-2}$ in signed representatives, at most one lift per count. For $D$ we allow all $2^b$ lifts per count. Multiplying these bounds for a fixed $\xi$ and summing over terms with at most $M$ factors $D$ proves (4) at fixed frequency.


For the affine-piece version, if the current input interval came from $P$, it lies within $2^{-2b-2}$ of zero. At the next $P$-step the condition $|2^b\xi'|\le2^{-b-2}$ forces the lifting integer to vanish since $|3^p\xi|\le 3^b 2^{-2b-2}<1/4$. Thus one affine piece suffices per count on this transition. At a $D$-step or a step immediately following one in reverse order, or at the first step in that order, use the crude $O(3^b+2^b)$ affine pieces per count by bounding the lifting integer. The number of these exceptional steps is at most $2M+1$. Hence at most
$$
                    2^m(b+1)^m(C_3 3^b)^{2M+1}
$$
pieces suffice, counting every block count separately. This proves (4) also for variable input frequency. The total slope is the product of the individual slopes. The construction applies the final indicator of acceptance for each tuple, so rejected count sequences contribute nothing. This completes the proof.

## 6. A quadratic deformation bound

The operator theorem in §1 also holds with a better exponent and a different choice of group sizes. Put
$$
       u=\delta^2 m,\qquad
       a=\lceil C_0\delta^{-2}\log(2b/\delta)\rceil ,
       \qquad a\le\text{group length in blocks}\le 2a .            \tag{12}
$$
Replace $\delta^{-4} b$ in the size hypothesis and in (3) by $ab$. All other conclusions remain unchanged. We give the argument separately since the simpler proof above handles the case of fixed $\delta$ already.

### 6.1. Isometric pullbacks

Keep the entire tuple of future counts as orthogonal coordinates, with no earlier register as input. Thus the array at each date has coordinates $(n,\mathbf q,v)$, with $\mathbf q$ the vector of counts on the remaining portion of each group, padded by zeros on already completed groups. In (5) use $p=\sum q_i$. The norm now has only the average over $n$ and the sum of squares over all $\mathbf q,v$. At the terminal date start with the vector of unit masses at $(\mathbf0,n)$.

In reverse order number the blocks $1,\ldots,m$, using Hilbert spaces $\mathcal H_i$ at the dates with $i$ remaining blocks in forward time. The exact pullback $V_i:\mathcal H_{i-1}\to\mathcal H_i$ evaluates the previous vector at $T^b n$ and translates its count coordinate for the current group by $Q_b(n)$. This is an **isometry**. At each fixed low word, the translation is injective on coordinates, and the squared norm at $T^b n$ is averaged over its full period by the odd quotient stride. The proof of (5) works with the total count. All the convolution estimates apply on these Hilbert spaces, and in particular the unit disk bound (7) still holds.

Write $V_{i:j}=V_j\cdots V_{i+1}$, with $V_{i:i}=1$, and denote the operator $1-P$ in space $\mathcal H_i$ by $D_i$. Whenever $i+1,\ldots,j$ belong to the same group,
$$
                       \|D_j^{1/2} V_{i:j}\|
                                 \ll (j-i)^{-1/4}.                  \tag{13}
$$
Indeed the squared norm of $D^{1/2}g$ is half the $\pi$-average squared norm of the shift differences of $g$, by symmetry. Use the argument for (8). On every successful pair, the entire count translation agrees as there is only one group involved.

### 6.2. Triangular estimates

On any interval of $L$ indices in a single group, renumbered $1,\ldots,L$ for convenience, (13) implies
$$
 \begin{aligned}
   \left\|\sum_{i=1}^L V_{i:L}D_i^{1/2}h_i\right\|
                     &\le C L^{1/4}\left(\sum_i\|h_i\|^2\right)^{1/2},\\
   \left(\sum_{j=1}^L
       \left\|\sum_{i<j}D_j^{1/2} V_{i:j}D_i^{1/2}h_i\right\|^2
                                                     \right)^{1/2}
                     &\le C L^{1/2}\left(\sum_i\|h_i\|^2\right)^{1/2}.
 \end{aligned}                                                       \tag{14}
$$
For the first estimate use induction and cut at $M=\lfloor L/2\rfloor$. Write $W$ for the left contribution in $\mathcal H_M$. The contributions of the two halves to the squared norm without their cross term are at most $C^2\lceil L/2\rceil^{1/2}\sum_i\|h_i\|^2$. The inner product between them is
$$
             \sum_{j>M} \langle D_j^{1/2} V_{M:j} W,h_j\rangle
$$
by the isometry after $j$. In absolute value this is at most
$$
        C' L^{1/4}\|W\|\left(\sum_{j>M}\|h_j\|^2\right)^{1/2}
                         \le C' C L^{1/2}\sum_i\|h_i\|^2
$$
using (13) and induction. Since $\lceil L/2\rceil\le 2L/3$ for $L\ge2$, a sufficiently large $C$ proves the first estimate.

For the second estimate split the triangular operator by the same cut. The block diagonal norm is the larger of the two inductive bounds. The only other nonzero block sends the left half to the right by passing through $W$. Its norm is $O(L^{1/2})$ by the first estimate and (13), after summing the squares over the right half. Thus induction works again with a larger absolute constant.

### 6.3. A neighborhood of one

For $|z-1|\le 2r$, $r>0$ sufficiently small, use an interval of $L\le c_3/r^2$ successive indices inside one group, with $c_3$ sufficiently small. Starting from $W_0$ in the initial Hilbert space of the interval, put
$$
        W_j=(1+(z-1)D_j)V_j W_{j-1},\qquad
        h_j=D_j^{1/2} V_j W_{j-1}.
$$
Expansion at the last perturbation before $j$ gives
$$
       h_j=D_j^{1/2}V_{0:j}W_0+
                (z-1)\sum_{i<j}D_j^{1/2} V_{i:j} D_i^{1/2}h_i .
$$
In the sum-of-squares norm, (13) bounds the first part by $O(L^{1/4})\|W_0\|$. The second part costs at most half the norm of $(h_i)$ by (14). Therefore $\sum_i\|h_i\|^2\ll\sqrt L\|W_0\|^2$. Also
$$
              \|W_j\|^2\le\|W_{j-1}\|^2+C r\|h_j\|^2
$$
by isometry and $0\le D_j\le1$. The norm gain on this interval is consequently bounded by an absolute constant.

Split each group into such intervals using at most $O(mr^2+m/a)$ in total, rounding the maximum length down to an integer. In the new array norm this proves
$$
             \log\|F(z)\|\le C_4(mr^2+m/a)
                            \qquad(|z-1|\le2r).
$$
Take $r=c_1\delta$ for a sufficiently small absolute $c_1$, then $C_0$ sufficiently large. This gives the required bound $\delta m r/1000$ from §4. The proof of (10) and (11) now gives error at most $e^{-c_2\delta^2m}$, with $c_2>0$ independent of any further increase of $C_0$.

Finally sum over accepted tuples, grouping contributions with a common total. By Cauchy–Schwarz this increases the row Euclidean norm by at most
$$
       (1+2ab)^{m/(2a)}\le \exp(c_2\delta^2m/2)
$$
by further increasing $C_0$ in (12). The kernels obtained after that summation are exactly the ones in §5 with this group convention and the new coefficient cutoff. The remaining argument of §5 applies with $ab$ controlling the partial group in (3). This proves the improvement.
