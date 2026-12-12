# How the number of fast Collatz runs grows with their location

For the ordinary Collatz map \(C\), let \(\tau(n)\) be the first time a positive integer \(n\) reaches 1, with value infinity if its orbit misses 1. Put \(\alpha=\log_2 3\). The result counts pairwise disjoint runs on which every integer, across the entire family, has the same value of \(\tau\).

**Theorem.** For each fixed \(0<\epsilon<1/2\), there exist constants \(b_1,b_2,\kappa,A>0\) and an integer \(K_0\) such that the following holds for every integer \(K\ge K_0\) and every real \(X\ge2^{3K}\). Let \(q\) be the largest continued-fraction denominator of \(\alpha\) at most \(\kappa K\). The common first-arrival time is at most \(\log_2X+K\), the run width is \(d=\lfloor\exp(b_2\sqrt K)\rfloor\), and all runs lie in
\[
 \left(X,\ X+\frac{AX}{q\exp(b_1\sqrt{\log q})}\right].
\]
Unmarked logarithms are natural. The routing, seed-density and synchronization inputs are the same as in the companion proof. [Companion theorem and its sources](CollatzRoutedFastRuns.md) · [Fixed-total routing, §9](https://rstation.ai/problems/collatz/papers/48/v2) · [Fusion of consecutive starts](https://raw.githubusercontent.com/Jivatmanx/open-math-agents/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf) · [Mazur, fast-start density](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf)

Put \(J_*=K/(1+\alpha)\). The number of disjoint runs is at least
\[
 2^{j_0}\binom{\lfloor(\log_2 X)/40\rfloor+j_0}{j_0},
 \qquad j_0=\lfloor(1-\epsilon)J_*\rfloor.
\]
The integer \(j_0\) depends on the budget and \(\epsilon\) alone.

## The seed and the merger residue

Sections 2 and 3 of the companion theorem supply the following data. A fusion residue \(r\bmod 2^t\), with \(0\le r<2^t\) and \(t\le C(1+\log d)^2\), makes the \(d\) starts \(r+2^tk+i\), \(0\le i<d\), reach the same endpoint \(v+3^s k\) with the same odd count \(1\le s\le t\) after \(t\) shortcut steps. Here \(3\nmid v\). Put \(M=3^s\), define \(E\) by \(2^tv=M(r+E)\) with \(0\le E<2^t\), and set \(x'=M(X+E)/2^t\). Any \(m>x'\) in the class \(v\bmod M\) gives the lifted anchor \(n=r+2^t(m-v)/M>X\).

Take \(H=\lfloor\exp(b_1\sqrt{\log q})\rfloor\) and \(Y=\lfloor qH/128\rfloor\). For small absolute \(b_1>0\) the companion fast-block argument gives an interval of \(H\) consecutive fast seeds in \([pY/2,2Y]\), for an absolute \(p>0\). Each reaches 1 in \(O(\log Y)\) ordinary steps. Their logarithmic phases span more than \(8/q\), and the odd units within the block have log spacing \(O(1/Y)\). Let \(B=B_*+1+\lceil s/\delta_*\rceil\) as in the routing theorem. Choose \(\kappa,b_2\) sufficiently small that \(s+B+q\le\epsilon J_*/2\) and \(t<K/4\). Now allow \(j=j_0,\ldots,j_0+q-1\). The \(q\) ideal phases for the seed are \(\log_2 x'-(2-\alpha)B+j\alpha\bmod 1\), again with gaps at most \(3/q\). Select a single \(j\), fast odd unit \(u\), and integer \(P\) exactly as in Section 3 so that
\[
 \log_2 u=\log_2 x'+j\alpha-(2-\alpha)B-P+\xi,
 \qquad L_0/Y\le\xi\le (L_0+C_2)/Y.
\]
Here the absolute shift \(L_0\) may be enlarged once to absorb the errors of both inverse segments below.

## Constructing distinct words

At every one of \(j\) preliminary moves with odd unit source \(z\), exactly two of the six numbers \(2,\dots,7\) give \(2^{e_0}z\equiv4,7\bmod9\), since 2 generates the units modulo 9. Choose either, and use \(e=e_0+6k_i\), where \(k_i\ge0\). Then \((2^e z-1)/3\) is a positive odd unit and is at least \(5z/4\) for \(z\ge4\). Allow all weak compositions \(\sum k_i\le L=\lfloor(\log_2 X)/40\rfloor\). There are \(2^j\binom{L+j}{j}\) distinct preliminary words. Writing \(S=\sum e_i\) and \(z_j\) for their endpoints gives
\[
 \log_2 z_j=\log_2 u+S-j\alpha-E_j,
 \quad 0<E_j=\sum_{i=1}^j\log_2(1+1/(3z_i))\le C_4/Y.
\]
The bound follows from geometric growth and \(u\ge pY/2\).

For each word take \(R=P-S\), depending on the word. It is positive for large \(K\), uniformly for \(X\ge 2^{3K}\). In detail,
\[
 R\ge\log_2 X-t-(7-\alpha)j-6L-(2-\alpha)B-O(\log K).
\]
Since \(j\le J_*\) and \((7-\alpha)/(3(1+\alpha))<0.70\), the third term removes at most \(0.70\log_2X\), and \(6L\le0.15\log_2X\). Choose \(b_2\) so that \(t+(2-\alpha)B<0.02\log_2 X\) for all sufficiently large \(K\), which is possible uniformly since \(B=O(t+1)\). In particular \(R>0.1\log_2 X\).

The modular router supplies one length-\(B\), total-\(2B\) word starting at \(z_j\) and ending at \(w\equiv 2^{-R}v\pmod M\). Its bounded offset gives \(\log_2 w=\log_2 z_j+B(2-\alpha)+O(1/Y)\). Thus \(m=2^R w\) has the required residue and \(\log_2(m/x')=\xi+O(1/Y)\), strictly positive after choosing \(L_0\) large enough. The identity \(n-X=2^t(m-x')/M=O((X+E)/Y)\), and \(d=o(X/Y)\) put each entire run inside the asserted interval. If two such \(m\)'s agree, their 2-adic valuations force the same \(R\) because \(w\) is odd. Their common odd part then recovers all \(j+B\) valuations by forward iteration, so their preliminary words coincide. Distinct anchors are separated by at least \(2^t\), and \(d\le2^t\) since a fused block cannot contain both \(r\) and \(r+2^t\).

## One actual first-arrival clock

Although \(S,R\) vary, their sum is always \(P\). All successful runs have actual first-arrival clock
\[
 \begin{aligned}
 h&=t+s+P+j+3B+\tau(u)\\
  &=\log_2(X+E)+(1+\alpha)(s+j+B)-\log_2u+\xi+\tau(u).
 \end{aligned}
\]
The choice \(s+B+q\le\epsilon J_*/2\) leaves a time margin of order \(\epsilon K\), which absorbs \(\tau(u)=O(\log K)\). During the merger all starting heights stay above 1 since \(X/2^t>1\). After the merger, hitting 1 earlier on the way to \(u>4\) would keep the trajectory inside the cycle \(1,4,2\). Hence the common clock is the actual first arrival. Since \(j\ge j_0\), the displayed count is uniform even when the phase selection changes with \(X\).

## The exponent allowed by parity records

Hold \(K\) fixed above the onset. As \(X\to\infty\), this proof guarantees at least \(c_{K,\epsilon}(\log X)^{j_0}\) runs. For an upper comparison, fix any possible common clock \(h\le\log_2 X+K\). Telescoping the logarithmic changes along a path from \(n>X\) to 1 gives
\[
 h-\log_2 n=(1+\alpha)o+\sum_{0\le i<h:\, C^i(n)\ {\rm odd}}\log_2(1+1/(3C^i(n))),
\]
where \(o\) is the number of odd ordinary steps before the first hit. In particular \(o\le J_{\max}=\lfloor J_*\rfloor\). At fixed terminal state 1, the parity word determines \(n\) by reversing each step, bounding all eligible starts with clock \(h\) by \(\sum_{i=0}^{J_{\max}}\binom hi\).

For a family of disjoint runs one can save additional powers. Put \(\ell=\lfloor\log_2d\rfloor\). Every run contains an integer \(n\equiv-1\bmod2^\ell\), and disjoint runs give distinct representatives. For the first \(\ell\) shortcut steps their inputs are odd because
\[
 T^i(n)=3^i(n+1)/2^i-1\quad (0\le i\le\ell).
\]
Thus their first \(2\ell\) ordinary parity symbols are \((\mathrm{odd},\mathrm{even})^\ell\). The number of runs at this fixed clock is at most
\[
   \sum_{i=0}^{J_{\max}-\ell}\binom{h-2\ell}{i}
   =O_K\big((\log X)^{J_{\max}-\ell}\big).
\]
Here \(h\ge\log_2 n>3K\) for any eligible start and \(2\ell=O(\sqrt K)\). The bound is uniform over the value of the common clock. With no possible word the sum is zero.

The lower power \(j_0\) and upper power \(J_{\max}-\ell\) need not coincide for a fixed budget. As \(K\) increases, their coefficients after division by \(K\) approach \((1-\epsilon)/(1+\alpha)\) and \(1/(1+\alpha)\), respectively. Taking arbitrarily small fixed \(\epsilon>0\) makes the leading coefficient in the guaranteed power arbitrarily close to the upper limit. The admissible constants, including the run-width coefficient \(b_2\), can depend on \(\epsilon\). This conclusion compares powers in the fixed-budget limit \(X\to\infty\), followed by large budgets.

There is also a single family with equal limiting coefficients on both sides. For sufficiently large \(K\), use
\[
 d=\left\lfloor\exp\big(\sqrt K/\log K\big)\right\rfloor,\quad
 q=\max\{q_n:q_n\le K/\log K\},\quad
 j_0=\left\lfloor J_*-2K/\log K\right\rfloor ,
\]
where \(q_n\) are the convergent denominators of \(\alpha\). Use the same interval length \(AX/[q\exp(b_1\sqrt{\log q})]\). Now \(t+s+B=O(K/(\log K)^2)\) and \(q\le K/\log K\), so every \(j\in[j_0,j_0+q)\) satisfies \(s+B+j\le J_*-K/(2\log K)\) for sufficiently large \(K\). This leaves a deadline margin exceeding the \(O(\log K)\) seed clock. The height, spatial bounds, weak-composition count, and parity upper bound follow as above. For these fixed choices the guaranteed lower power of \(\log X\) divided by \(K\), and its upper counterpart, both tend to \(1/(1+\alpha)\) as \(K\to\infty\) after the fixed-budget comparison.


For $d\ge3$ a short initial segment forces at least $\lfloor\log_2d\rfloor+1$ odd inputs on some member of every run. For fixed $K,d$ this sharpens the upper degree to $\lceil K/\log_2 6\rceil-2-\lfloor\log_2d\rfloor$, with no such runs at sufficiently large heights when this is negative. The limiting coefficient above is unchanged. A prior fixed-clock multiplicity theorem counts continuations of a specified merger at a freely chosen location. The lower bound here also locates its runs in the stated interval. [Forced odd prefix](CollatzForcedOddPrefix.md) · [Earlier multiplicity theorem](https://rstation.ai/problems/collatz/papers/307)
