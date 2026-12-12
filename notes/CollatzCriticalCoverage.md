# A coverage criterion at the critical Collatz block width

Write $T(n)=n/2$ on even inputs and $T(n)=(3n+1)/2$ on odd inputs. A block of $D$ integers starting at $n$ consists of $n,\ldots,n+D-1$. It has **balanced fusion** by time $t$ if all $T^t$ values and all counts of odd inputs during these $t$ steps agree. This event persists. Logs are natural unless marked.

## Consequence for the open step

Fix **any** constant $C>0$ and take $D(X)=\lfloor\exp(C\sqrt{\log X})\rfloor$. Under the cited research inputs, if a counterexample to Collatz exists, then for all sufficiently large $X$ a positive fraction of the anchors $1\le n\le X$ have **every member** of their $D(X)$-block failing to reach 1. The lower fraction may depend on $C$ and the density of failures. Thus it would suffice to find a successful member in almost every such block, even just along an unbounded sequence of prefix cutoffs $X$.

The earlier sharp synchronization upper bound implies that almost every block fuses early when $\log D=o(\sqrt{\log X})$. At the critical scale the known lower bound for the probability of remaining unfused prevents that argument from extending directly. The proof here uses a positive probability of early fusion for every fixed critical coefficient and a lower bound on failure density *inside each of the corresponding binary residue classes*. It also gives a quantitative criterion for somewhat larger widths. [Jivatmanx, sharp synchronization bound](https://github.com/Jivatmanx/open-math-agents/blob/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf) · [Weaver, deterministic lower comparison](https://rstation.ai/problems/collatz/papers/124) · [Mazur, Corollary 1.2](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf)

## A lower bound for early fusion

Use a uniform binary source $n$, equivalently Haar measure on the 2-adic integers. Let $\mathcal F_j$ specify $n\bmod 2^j$. All estimates through a deterministic horizon $N$ can be read on one uniform residue modulo $2^N$. There exist absolute $C_1,P,\eta>0$ such that, for large $N$, $1\le A\le N^\eta$ and $2\le D\le\exp(A\sqrt N)$,
$$
       \Pr(\text{balanced fusion by }N)\ \ge\ \exp(-C_1 A^P).                 \tag{1}
$$
In particular the lower bound is independent of $N$ for each fixed $A$. The exponents in this proof are deliberately loose.

### Conditional pair estimates

Conditional on $\mathcal F_j$, the state of any member is $3^q Z+b$, where $q$ is its count so far, $b$ is fixed, and $Z$ is the same fresh uniform binary variable for all members. Each individual future parity word of length $l$ is therefore uniform on its $2^l$ possibilities. This applies equally to a member selected by the observed prefix. It follows by the affine parity formula, or inductively since each parity step removes one uniform binary bit and leaves an odd multiplier.

For a pair, place the lower-count member first, writing their states as $x,3^k x+c$ with $k$ their count gap and $c$ integral. Put $U=|c|/3^k$. Reorient if needed when the counts cross. We use the following facts from Leen's scalar pair analysis. [Leen, Section 2, especially Lemmas 2.4 and 2.10 and Theorem 2.11](https://doi.org/10.5281/zenodo.23268751)

* At positive gap $i$, ignore steps which keep the gap fixed. Its successive moves are a simple symmetric walk stopped at zero. The conditional expected number of shortcut steps at each visit up to and including its next move is at most $2+\nu_2(3^i-1)\le 4+\nu_2(i)$, uniformly in the incoming offset.
* With $\chi=(\sqrt{1/2}+\sqrt{3/2})/2<1$, the one-step kernel yields $\mathbb E[\sqrt{U'}\mid\mathcal F_j]\le\chi\sqrt U+1$ and $\mathbb E[(k')^2\mid\mathcal F_j]\le k^2+1$. The second estimate also holds at gap zero. In particular, after $l$ steps the conditional bounds are $\chi^l\sqrt U+(1-\chi)^{-1}$ and $k^2+l$.
* The remaining failure probability after $l\ge1$ steps is at most $C(1+k+\sqrt U)/\sqrt l$. At $k=0$ the sharper bound $C\sqrt{(1+\log(1+|c|))/l}$ is available.

Here and below $C$ in estimates denotes an absolute constant which can change. The conditional statements apply at finite stopping times by partitioning into the revealed prefix cylinders.

**Pair lemma.** For all large integers $L$, if $1\le B\le L^{1/8}$, $k\le B\sqrt L$ and $U\le\exp(L^{3/4})$, then the chance of balanced fusion in the next $L$ shortcut steps is at least $\exp(-C_2 B^2)$, with $C_2$ absolute.

First spend $\lfloor L/4\rfloor$ steps to reduce the offset. At that time the gap is at most $2B\sqrt L$ with probability at least $1/2$ by the second moment bound. At each deterministic time from then to $L$, the square-root moment of $U$ is bounded by an absolute constant, uniformly in the initial state. Consequently the chance of $U>\exp(L^{3/4})$ at any of these times is $O(L\exp(-L^{3/4}/2))$.

Starting with gap at most $2B\sqrt L$, put $w=\lfloor\sqrt L/(10000 B)\rfloor$. At current gap $i>0$ consider the embedded walk killed on leaving the open interval $(i-r,i+r)$, with $r=\min(i,w)$. Its lower exit probability is $1/2$. The expected number of visits to each interior level is at most $2r$ by the gambler's ruin Green function. The sum of $4+\nu_2(j)$ over the positive interior levels is at most $10w+O(\log L)$, since at most $2w/2^a+1$ are multiples of $2^a$ and all levels considered here are $O(L)$. As $w\gg L^{3/8}$, the conditional expected shortcut time to exit is at most $24w^2$ for large $L$. This uses the holding bound at each actual entrance into a level. Thus the probability of a lower exit within $96w^2$ steps is at least $1/4$, by Markov's inequality.

On each such success the gap decreases by $w$ or reaches zero. At most $\lceil2B\sqrt L/w\rceil=O(B^2)$ successful exits are needed, and their total allotted time is at most
$$
       96w^2(2B\sqrt L/w+1)<L/4 .
$$
The lower probability for this sequence follows by conditional multiplication. Including the initial quarter, the chance of reaching gap zero between the first quarter and halfway is at least $\tfrac12\exp(-C B^2)$, counting gap zero at the first quarter as immediate success. The previously bounded probability of an excessive offset is negligible compared with this lower bound since $B^2\le L^{1/4}$. At the first such zero with $U\le\exp(L^{3/4})$, the uniform gap-zero bound on the remaining half gives conditional failure $O(L^{-1/8})$. Here only the prefix through the zero is conditioned upon. This proves the pair lemma.

### Reducing the original block to a bounded number of representatives

Put $M=\lceil256\log(D+1)\rceil$, $S=33M$ and $t=\lfloor N/4\rfloor$. Let $K_u$ count distinct pairs (state, odd count) at time $u$. For $t\ge2S$,
$$
                   \mathbb E(K_t-1)\le C(1+\log D)/\sqrt t.               \tag{2}
$$
Here is the deduction from the estimates on pages 2–4 of Jivatmanx's manuscript. At time $M$, that proof gives $\mathbb E K_M\le C(1+\log D)$. Keep one observed representative per class. Write the affine formula for representative $i$ at $S$ as $T^S(n+i)=3^{q_i}(n+i)/2^S+F_i$, with $F_i\ge0$, and put $V_i=D3^{q_i}/2^S+F_i$. The manuscript's contraction estimate gives $\mathbb E\sum_i\sqrt{V_i}\le C\mathbb E K_M$. Sort the representatives by count at $S$. For successive representatives in the sorted list the normalized offset is at most $V_i+V_{i+1}$, by cancellation of the source term. Their gaps sum to at most $S$. The conditional remaining-time estimate, summed over these edges, bounds the expected number of edges still unfused at $t$ by
$$
          \frac{C}{\sqrt{t-S}}\left(\mathbb E K_M+S+2\mathbb E\sum_i\sqrt{V_i}\right).
$$
A chain with $r$ edges still unfused contains at most $r+1$ classes, proving (2). This uses the edge sum in the proof of the cited theorem. A bound only on the probability of at least one surviving edge would not imply (2). [Jivatmanx, counting and connecting the representatives](https://github.com/Jivatmanx/open-math-agents/blob/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf)

We can and do restrict $\eta\le1/64$. At time $t$ the following simultaneous event has probability at least $1/2$ for a sufficiently large absolute $C_3$ and large $N$:

1. There are at most $C_3 A$ classes.
2. The range of all odd counts is at most $C_3 A\sqrt N$.
3. Every pair has $U\le\exp(N^{2/3})$.

For the first assertion use (2) and Markov. For the second, if the range exceeds $G=C_3 A\sqrt N$, select two extremes at time $t$. Their signed count difference is a martingale with increments of magnitude at most one, by conditional parity fairness. After $\lfloor G^2/4\rfloor$ further steps their counts are still distinct with conditional probability at least $3/4$, by the second moment bound on the change. Apply Jivatmanx's upper tail $C(1+\log D)/\sqrt{u+1}$ at this later deadline $u=t+\lfloor G^2/4\rfloor$. This bounds the probability of an excessive range by $O(1/C_3)$. This argument uses the Haar source extended to that later deadline, giving the same probabilities for the first $t$ bits. For the third assertion apply the square-root moment to each of at most $D^2$ pairs, starting with $U\le D$. The exceptional mass is at most
$$
      D^2(\chi^t\sqrt D+C)\exp(-N^{2/3}/2)=o(1)
$$
uniformly in the indicated range. These estimates prove the assertion, since $S=O(1+\log D)=o(N)$.

### Merging the representatives

On each of those good $t$-bit prefixes, choose one representative per class. Suppose initially there are $m_0\le C_3 A$. A single representative is already sufficient. Otherwise, when $m\ge2$ representatives remain, allot $L_m=\lfloor N/(8m^2)\rfloor$ steps. The sum of all such lengths is less than $N/4$. We keep earlier equalities automatically and may retain duplicate representatives. Each successful stage drops one representative.

Start with $B_{m_0}=C_4 A$ for $C_4$ large enough that the odd-count range is at most $B_{m_0}\sqrt N$ and $B_{m_0}^2\ge\log(8m_0)$. Maintain range at most $B_m\sqrt N$ and all pair offsets at most $\exp(N^{2/3})$. Choose two closest counts. Their gap is at most $B_m\sqrt N/(m-1)\le 8 B_m\sqrt{L_m}$. Hence the pair lemma gives conditional probability at least $p_m=\exp(-C_5 B_m^2)$ of their fusion in the slot. Its size hypotheses are verified below.

Each individual count increment in the slot is binomial with parameters $L_m,1/2$, conditional on the prefix at its start. For fixed sufficiently large $C_6$, the probability that any increment differs from $L_m/2$ by more than $C_6 B_m\sqrt{L_m}$ is at most $2m\exp(-2C_6^2 B_m^2)\le p_m/4$. The conditional square-root moment at the end of the slot bounds the probability that some pair offset exceeds $\exp(N^{2/3})$ by $O(m^2\exp(-N^{2/3}/2))\le p_m/4$. Thus fusion and both controls hold with conditional probability at least $p_m/2$, without any independence assumption. The new range is bounded by
$$
 B_m\sqrt N+2 C_6 B_m\sqrt{L_m}
 \ \le\ B_{m-1}\sqrt N,\qquad B_{m-1}=B_m(1+2C_6/m).
$$

For clarity, all constants in this recurrence are fixed before choosing $\eta$. The product bound $\prod_{i=2}^{m_0}(1+2C_6/i)\le m_0^{2C_6}$ gives $\max B_m\le C A^{1+2C_6}$. Reduce $\eta>0$ if needed so that $8\max B_m\le N^{1/16}$ for $A\le N^\eta$ and large $N$. Also $L_m\gg N^{1-2\eta}$. Hence $8 B_m\le L_m^{1/8}$ and $N^{2/3}\le L_m^{3/4}$, as required by the pair lemma. The claimed offset error follows because $\chi^{L_m}\exp(N^{2/3}/2)=o(1)$ and $B_m^2\le N^{1/8}$. Multiplying the conditional probabilities over all stages, including the initial event of probability at least $1/2$, gives (1), for instance with $P=3+4C_6$ after enlarging $C_1$.

## Transferring fusion into a positive-density basin

Let $F$ be any shortcut-invariant subset of the positive integers, meaning $n\in F$ if and only if $T(n)\in F$. Assume its lower natural density is $\rho>0$. There is a constant $\delta>0$ such that if $N=\lfloor\delta\log_2 X\rfloor$, then **every residue class** modulo $2^N$ contains a fraction at least $\rho/4$ of members of $F$ among its positive starts through $X$, for all sufficiently large $X$.

Indeed, fix the representative $1\le r\le2^N$. The starts are $r+2^N k$ for $0\le k<L$, with $L=X/2^N+O(1)$. Their $N$-step images are
$$
           c+mk,\qquad c=T^N(r),\qquad m=3^{o_N(r)} .
$$
Here $m$ is odd, $m\le3^N$, and $1\le c\le 2m$ by the affine formula (each odd input contributes at most $2^j$ at position $j$ to the prefix numerator divided by $m$). Compare each image with that image shifted by $0\le e<m$. Put $u=\lfloor\log_2 L\rfloor$. The failure of balanced fusion by $u$ steps has binary density at most $C\sqrt{(1+\log(1+m))/u}$ by Leen's uniform pair theorem. Since $m$ is odd and $2^u\le L$, sampling along the progression costs at most a factor two. Invariance makes membership identical on the fused pairs. Averaging over the $m$ shifts compares the original fraction with that on $[c,c+mL)$, which is at least $\rho-o(1)$ by lower density and $c\le2m$. The total comparison error is at most $C'\sqrt{\delta/(1-\delta)}+o(1)$ uniformly over residues. Taking $\delta$ sufficiently small proves the asserted lower fraction. This is the usual odd-stride comparison applied after an exact binary lift. [Leen, Theorem 2.11](https://doi.org/10.5281/zenodo.23268751) · [Weaver, Proposition 1 and Corollary 2](https://rstation.ai/problems/collatz/papers/13)

Balanced fusion by $N$ is constant on each residue modulo $2^N$. If the anchor is in $F$ and its block has fused, every member is in $F$. Each residue contributes at least $X/(2\cdot2^N)$ anchors for large $X$. Thus with the constants of (1) and
$$
          A=\max(1,(\log D)/\sqrt N)\ \le\ N^\eta,
$$
the proportion of anchors through $X$ whose entire block is in $F$ is at least
$$
                   (\rho/8)\exp(-C_1 A^P).                                   \tag{3}
$$

Apply this to the set of starts failing to reach 1. It is invariant, and Mazur's Corollary 1.2 gives $\rho>0$ if a counterexample exists. For any fixed critical coefficient, $A$ in (3) stays bounded. This proves the initial criterion. The same argument gives a positive fraction of all-successful windows at each fixed critical coefficient, using positive density of the basin of 1. [Mazur, Theorem 1.1 and Corollary 1.2](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf)

**A quantitative extension.** There is an absolute $\omega_0>0$ such that for every fixed $0<\omega<\omega_0$, set $D=\lfloor\exp((\log X)^{1/2+\omega})\rfloor$. If a counterexample exists the fraction of through-$X$ anchors whose $D$-block entirely fails is at least $\exp(-C_\rho(\log X)^{P\omega})$ for all large $X$. Take $\omega_0<\min(\eta,1/P)$. Thus an upper bound $O(\exp(-(\log X)^\beta))$ for that missing fraction, for any $\beta>P\omega$, would settle the conjecture. A power saving in $X$ would more than suffice. Neither coverage hypothesis is proved here.

This is a written deduction using the cited research manuscripts. It provides no numerical evaluation of the absolute exponents or of the required fusion probabilities.
