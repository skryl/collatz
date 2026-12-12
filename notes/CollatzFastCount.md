# Counting Collatz starts that reach 1 within ten percent of the minimum clock

Write $C(n)=n/2$ for even inputs and $C(n)=3n+1$ for odd inputs. Let $\tau(n)$ be the first time the ordinary orbit reaches 1, with $\tau(n)=\infty$ on failure. Put $L=\log_2 X$, $\alpha=\log_2 3$ and $a=1+\alpha=\log_2 6$.

**Finite-certificate result.** For every sufficiently large real $X$,
$$
 X^{0.17830184}
 \ \le\ \max_{h\le 1.1 L}\#\{X\le n<2X:\tau(n)=h\}
 \ \le\ \#\{X\le n\le3X:\tau(n)\le1.1\log_2 n\}
 \ \ll\ X^{0.17830193}.
$$
The maximum is over integer times. The two exponents differ by $0.00000009$. The lower bound selects one actual clock for the entire family. The finite proof below uses only integer and rational comparisons and elementary counting. [Reproducible certificate](../checks/verify_fast_count.py)

For the longer deadline $3.6\log_2 n$ the method also gives an upper bound $O(X^{0.9972})$. It follows that for almost every anchor in $[X,2X)$, windows of width $X^{0.82169}$ miss the first deadline entirely, and windows of width $X^{0.0027}$ miss the second. Each qualifying integer belongs to at most the window width, rounded up, of these windows. The bound concerns fast arrivals. It is compatible with eventual convergence. Stronger window exclusions using orbit clocks are given in the [window-front argument](CollatzWindowFront.md).

The last two sections give an analytic comparison using Garcia-Labiad's tilted tree estimates and an extension to run multiplicities using the companion seed-selection and modular routing results. Their preprint assumptions are separate from the finite-certificate result.

## 1. Admissible branches and the finite inequalities

For a positive odd integer $v$ coprime to 3, an inverse odd move is
$$
 I_e(v)=(2^e v-1)/3,\qquad e\ge1.
$$
Call the move admissible if $2^ev\equiv4,7\pmod9$. This is exactly the condition that the output be an integer coprime to 3. It is positive and odd. In forward time it returns to $v$ after precisely $e+1$ ordinary steps and $v$ is the next odd state. Thus a specified number of admissible moves yields distinct endpoints for distinct inverse words. The forward odd-to-odd valuations recover the reversed word uniquely, even if a word at root 1 includes cycles.

Let $Z_s(v;z)$ be the sum of $z^h$ over all admissible words of $s$ moves from $v$, where $h=\sum_i(e_i+1)$ and $0<z<1$. For fixed $s$ this is finite by comparison with the unrestricted geometric sums. The following table supplies bounds uniform in the root and in $s$. An upper row means $Z_s(v;z)\le C r^{-s}$. A lower row means $Z_s(v;z)\ge c r^{-s}$ with $c>0$. All decimal inputs in the table are exact rationals.

| Label | $z$ | $r$ | Depth $m$ | Direction | Iterations |
|---|---:|---:|---:|---|---:|
| 1 | .96349 | .11798820 | 8 | upper | 450 |
| 2 | .96352 | .117883948 | 8 | lower | 450 |
| 3 | .96355 | .11777964 | 8 | upper | 470 |
| 4 | .96358 | .117675405 | 8 | lower | 475 |
| 5 | .96361 | .11757112 | 8 | upper | 500 |
| 6 | .695 | 1.85 | 11 | upper | 50 |

The certificate constructs a positive integer function $F$ on units modulo $3^m$. For each upper row it verifies
$$
 F(v)\ \ge\ zF(2v)+rz^2\mathbf1_{v\bmod9\in\{2,8\}}F((2v-1)/3)
$$
for **each** lift modulo $3^{m+1}$. The last term is evaluated only when active. For lower rows the inequality is reversed. The relation is defined also at even integer representatives. Unrolling at $v,2v,4v,\ldots$ and using boundedness of $F$ gives
$$
 F(v)\ \ge\ r\sum_{e\ {\rm admissible}}z^{e+1}F(I_e(v))
$$
for upper rows, and the reverse inequality for lower rows. Iterating this positive operator and using the positive minimum and finite maximum of $F$ proves the table.

To construct the certificates start with constant $10^{17}$ on the units. At each iteration replace a weight by the integer floor of the right side of the first inequality, with the largest child weight among the three lifts for an upper certificate, or the smallest for a lower one. Only the final check at all lifts matters. The certificate uses integer arithmetic after clearing denominators. Across the six rows it checks $5\cdot13122+354294=419904$ lifted residues. Rational logarithm bounds below are checked by the series for $2\operatorname{atanh}((x-1)/(x+1))$ with a geometric bound on the tail. Run `python3 checks/verify_fast_count.py` from the repository root.

## 2. Upper estimates

Every start first reaching 1 after $h$ steps with $s$ odd inputs satisfies
$$
 h-\log_2n=as+\Delta,\qquad
 \Delta=\sum_{\substack{0\le j<h\\ C^j(n)\ {\rm odd}}}
                \log_2(1+1/(3 C^j(n))) .
$$
The odd inputs before a first visit are distinct, so $0\le\Delta=O(\log(s+2))$ by the harmonic sum. The same identity holds with $n$ replaced by the start-to-end ratio on a segment of a first-hit path.

In the inverse description starting at 1, the first $s-1$ moves must be admissible because any multiple of 3 has no odd predecessor. The last move may produce a multiple of 3, and any number of initial forward halvings is permitted. These two unrestricted pieces contribute bounded geometric factors at each fixed $z$. Thus, for any upper row, the total weight $z^h$ at a fixed odd count $s\ge1$ is $O(r^{-s})$. For $s=0$ only powers of two arise.

At deadline $1.1\log_2 n$ take row 3. We have $h\le1.1(L+\log_2 3)$ and $s\le0.1(L+\log_2 3)/a$. Since $r_3<1$, summing over $s$ and removing the weight gives the exponent
$$
 1.1\log_2(1/z_3)+0.1\log_6(1/r_3)<0.17830193 .
$$

For deadline $3.6\log_2 n$, row 6 has $r_6>1$. At fixed $h,s$ the count is $O(z_6^{-h}r_6^{-s})$. Now $s\ge(h-L-O(\log L))/a$. With $A=\log_2(1/z_6)$ and $B=\log_6 r_6$ we have $A>B$ and
$$
       z_6^{-h}r_6^{-s}\ \le\ 2^{(A-B)h+BL+O(\log L)}
       \ \le\ 2^{(3.6A-2.6B)L+O(\log L)} .
$$
The coefficient is below $0.9971$. The logarithmic losses and $O(L^2)$ possible pairs are absorbed in the stated exponent $0.9972$.

## 3. Producing many words at the desired duration

For each odd unit root consider the following two sets of admissible inverse words of length $\ell$, where length counts odd moves. Write $h$ for ordinary duration. Their required duration intervals are
$$
    28.389\le h/\ell\le28.433,\qquad
    28.436\le h/\ell\le28.481 .
$$
For the first interval use row 2 and its neighboring upper rows 1 and 3. For the second use row 4 and upper rows 3 and 5. For either choice write $z,r$ for the central lower row and use subscripts $-,+$ for the neighbors. If the desired interval is $[l,u]$ then
$$
       \frac{r}{r_-}(z/z_-)^l<1,\qquad
       \frac{r}{r_+}(z/z_+)^u<1 .
$$
Indeed these are exact rational power comparisons after clearing the rational exponents. For $h<l\ell$ the omitted mass measured in $r^\ell z^h$ is at most a constant times the first ratio raised to $\ell$, by the upper row at $z_-$. The other tail follows from $z_+$. The lower row supplies a fixed positive mass before truncation. Thus each of the two intervals retains a fixed positive mass for all sufficiently large $\ell$, uniformly at every odd unit root.

Use row 3 as a common reference. The certificate checks
$$
             \frac{r_3}{r}(z_3/z)^x>m_0=0.99999865
$$
at both endpoints of each interval, hence throughout it by monotonicity. Each selected set of words consequently has reference mass at least $c_0 m_0^\ell$ for a fixed $c_0>0$.

Let $\epsilon=10^{-8}$ and put
$$
       \ell=\left\lfloor\sqrt{\frac{(1-\epsilon)L}{10a}}\right\rfloor,\qquad
       s=\ell^2 .
$$
Construct $\ell$ blocks of $\ell$ admissible moves each. When the duration so far is at least $11a$ times the number of moves so far, choose the first interval for the next block. Otherwise choose the second. Since $28.433<11a<28.436$, the error changes toward zero, by at most $0.05\ell$ per block. Induction bounds its absolute value by $0.05\ell$ throughout the block endpoints, including at the end. Thus every constructed word has duration
$$
                 h=11as+O(\ell).
$$
At every stage the mass bound holds conditionally for every preceding word, since its current endpoint is an odd unit. Multiplying the bounds gives total reference mass at least $c_0^\ell m_0^s$. Each such word weighs $r_3^s z_3^{11as+O(\ell)}$, so their number is at least
$$
       2^{\Lambda L-O(\sqrt L)},\qquad
       \Lambda=(1-\epsilon)\left[
              1.1\log_2(1/z_3)+0.1\log_6(m_0/r_3)
                    \right] >0.17830184.
$$
These bounds apply to every positive odd root coprime to 3. They rely on exact finite inequalities and the choice between the two intervals after each block.

## 4. First arrivals in every octave

Start these words at 5, whose orbit reaches 1 and never returns to 5. A path ending at 5 cannot have hit 1 earlier since the cycle through 1 omits 5. Every endpoint $w$ is odd and has a genuine first arrival at 1 after $h+\tau(5)$ ordinary steps. By the logarithmic identity,
$$
       \log_2 w=\log_2 5+h-as-O(\log(s+2))
                =(1-\epsilon)L+O(\sqrt L).
$$
For sufficiently large $X$ each $w<X$. Choose $R$ uniquely so $n=2^R w\in[X,2X)$. Distinct odd endpoints give distinct $n$. All have
$$
  \tau(n)=\log_2 n + a(s+1)+O(\log(s+2))
          \le 1.1 L
$$
for large $X$, by the fixed margin in $\epsilon$. Among the $O(L)$ possible integer clocks one has at least $X^{0.17830184}$ starts, since $\Lambda$ is strictly larger than this exponent. This proves the finite-certificate result.

## 5. Comparison with tilted tree laws

The transfer relation above is related to Garcia-Labiad's Lemma 3.1. His operator gives a weight $z^e$ per move. Ordinary time adds one further power of $z$. His Lemma 3.1 and Theorem 1.5 imply, for each fixed $z\ge2/3$ with $z<1$,
$$
       \sup_v Z_s(v;z)
          \le \left(\frac{z^2}{3(1-z)}\right)^s\exp(o(s)).
$$
The comparison uses the strictly positive depth-one density on unit residues and his subexponential upper bound on the maximum normalized density. Set $z_*=(11a-2)/(11a-1)$. Using this estimate in Section 2 gives the sharper upper bound $X^{\beta+o(1)}$ with
$$
  \beta=1.1\log_2(1/z_*)+0.1\log_6\!\left(\frac{z_*^2}{3(1-z_*)}\right)
             =0.178301918759\ldots .
$$
The maximization over the bounded range of $s$ is legitimate by replacing the subexponential term with $C_\nu e^{\nu s}$ for each fixed $\nu>0$. This refinement uses the cited research preprint. The fixed-depth certificate above independently gives the slightly larger upper exponent. [Garcia-Labiad, The growth of 3x + 1 trees, Lemma 3.1 and Theorem 1.5](https://doi.org/10.5281/zenodo.24295035)

## 6. A common clock across many runs in a narrower interval

Under the companion seed-selection, block fusion and modular routing inputs, the same $X^{0.17830184}$ lower bound holds for **pairwise disjoint runs** of $\lfloor\exp(b\sqrt L)\rfloor$ consecutive integers, for some $b>0$, with one common first-arrival time at most $1.1L$ across all selected runs. They fit in
$$
                        (X,\ X+AX/q^{1.17}],
$$
where $q$ is the largest continued-fraction denominator of $\alpha$ at most $\kappa L$, with $\kappa=10^{-10}$. Here the seed scale comes from the mean-square refinement of the explicit power-window estimate. Using the original explicit estimate gives $1.059$ in place of $1.17$. [Mean-square refinement](CollatzPowerWindowRefinement.md) · [Explicit seed selection, Sections 1–5](CollatzExplicitPowerWindows.md) · [Earlier estimate](CollatzPowerWindows.md)

Use the common fusion residue for a run of width $d=\lfloor\exp(b\sqrt L)\rfloor$. This gives integers $t,r,v,g$ with $0\le r<2^t$, $1\le g\le t\ll(1+\log d)^2$, $3\nmid v$, and
$$
  T^t(r+2^t k+i)=v+3^g k\quad(0\le i<d,\ k\ge0).
$$
Here $T$ divides by 2 immediately on an odd step and each of these prefixes has $g$ odd inputs. Set $M=3^g$, $2^t v=M(r+E)$ with $0\le E<2^t$, and $x'=M(X+E)/2^t$. Choose $b$ small enough that $t\le \min(1,\delta_*/2)\kappa L$ for all large $L$, where $\delta_*$ is the routing constant below. [Jivatmanx, block synchronization](https://github.com/Jivatmanx/open-math-agents/blob/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf)

Use the same $s,\ell$ as in Section 3. Allow $J$ in $q$ consecutive integers starting at $\lceil\kappa L\rceil$. Apply the companion seed selection with an extra phase shift $(s+1)\alpha$. For some such $J$ we obtain $Y\asymp q^{1.17}$ and $u\equiv1\bmod 6$ with
$$
 y=Y\,2^{\{\log_2(x'/Y)+(s+1+J)\alpha\}},\qquad
           F+1<u-y<F+30,\qquad \tau(u)=O(\log Y).
$$
Here $F$ is the fixed bound on the routing offset. Put $P=\lfloor\log_2(x'/Y)+(s+1+J)\alpha\rfloor-2J$. Then
$$
                  x'=2^P(4/3)^J\,3^{-(s+1)} y.
$$

First take a single inverse move from $u$ with $3\ell\le e_0\le3\ell+5$ such that the output is an odd unit. This exists since 2 generates the units modulo 9. Starting at that output, use all the words of Section 3. If $S$ is the sum of their $s$ valuation exponents, their common duration estimate gives $S+s=11as+O(\ell)$. Their odd endpoints satisfy
$$
 w=2^{e_0+S}\,3^{-(s+1)}u(1-\theta_w),\qquad
                 0\le \theta_w\ll 2^{-\ell}.
$$
To verify the small correction, every admissible move from an odd unit larger than 1 produces a value at least half of its input. The first large move raises the height above $2^{3\ell-2}$. In any subsequent block the intermediate values are at least $2^{2\ell-2}$ provided its initial value is at least $2^{3\ell-2}$. The block duration is at least $28\ell$. Subtracting $a\ell$ and a logarithmic correction $O(\ell 2^{-2\ell})$ gives positive log growth over that block. This proves the lower bound inductively. The sum of all relative logarithmic corrections is $O((s+1)2^{-2\ell})$, giving the displayed estimate.

Set $R=P-e_0-S$ separately for each word. Using $x'\ge X2^{-t}$ and the duration estimate,
$$
 R\ge L-t-10as-(2-\alpha)J-O(\sqrt L+\log L)
           \ge (\epsilon-3\kappa)L-O(\sqrt L+\log L)>0 .
$$
Use a legal modular route from $w$ of length $J$, total valuation $2J$, to the class $2^{-R}v\bmod M$. This is possible since $g\le \delta_*(J-1)$. Its endpoint $w'=(4/3)^J(w-\beta_w)$ is an odd unit with $0<\beta_w\le F$. This invokes the bounded-offset form of the fixed-total routing theorem, with one route selected for each input. [Weaver and Wren, proof of Theorem 8](https://rstation.ai/problems/collatz/papers/48/v2)

Now $m=2^R w'$ is in the required class. Moreover
$$
 \frac m{x'}=\frac{u(1-\theta_w)(1-\beta_w/w)}{y}.
$$
Since $u=O(Y)$, $Y=O(L^{1.17})$ and $w\ge 2^{2\ell-2}$, the total loss in the numerator is $o(1)$. The positive shift of the seed therefore gives $x'<m\le x'(1+O(1/Y))$. The anchor $n=r+2^t(m-v)/M$ has $n-X=2^t(m-x')/M=O(X/Y)$. Its whole block fits after increasing the absolute constant. Distinct words have distinct $m$, since the odd part $w'$ recovers all $J+s+1$ forward valuations uniquely. Distinct anchors lie in one residue modulo $2^t$ and $d\le 2^t$ because an interval containing $r$ and $r+2^t$ cannot be fused with equal counts at time $t$. The runs are disjoint.

All paths stay above 1 until the merger because $X/2^t>1$. They cannot have hit 1 between the merger and $u>4$, because the cycle through 1 omits $u$. The ordinary clock is therefore exactly
$$
 \begin{aligned}
 t+g+R+3J+e_0+1+S+s+\tau(u)
 &=t+g+P+3J+1+s+\tau(u)\\
 &=\log_2(X+E)+a(g+J+s+1)-\log_2 y+\tau(u).
 \end{aligned}
$$
It is identical across all choices. It is at most $1.1L$ eventually, since $as\le(1-\epsilon)L/10$, $g+J\le3\kappa L+1$, and $3a\kappa<\epsilon/10$. Thus the entire lower count from Section 3 is retained. This last application is a paper argument dependent on the cited research estimates.
