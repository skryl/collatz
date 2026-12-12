# Inverse entropy at every cap from six onward

Fix $M\ge6$. At $x\in\mathbb Z_3^\times$ a legal label is $1\le e\le M$ for which $I_e(x)=(2^e x-1)/3$ is again a unit. Use the slopes $a_M,b_M$ and pressure $P_M$ of [the inverse cost theorem](CollatzFullEntropy.md). In particular
$$
  P_M(v)=\lim_{n\to\infty}\frac1n\min_x\log\sum_w e^{v A(w)},
  \qquad H_M(a)=\inf_{v\in\mathbb R}(P_M(v)-va)
$$
where the sum runs over legal words of length $n$ from $x$, with $A(w)$ their total. All logarithms are natural. Let $h_M(a)$ be the maximum entropy of a distribution on $\{1,\ldots,M\}$ with mean $a$.

**Theorem.** For every $M\ge6$,
$$
     [a_M,b_M]=\{a\in[1,M]:h_M(a)\ge\log3\},\qquad
     H_M(a)=h_M(a)-\log3\quad(a_M\le a\le b_M).
$$

This determines the pressure entropy. Counting words with a prescribed exact total and terminal residue additionally requires routing. The cap threshold for this conclusion is sharp. For $M=4,5$, the unit $1/13\equiv7\bmod9$ admits only label four, leading back to itself. Its sole trajectory has zero entropy, whereas the claimed law would give positive entropy at the mean $(M+1)/2$. In particular $P_M(0)=0$ since every unit has a legal label among the first four.

The proof adapts [the stationary carry argument, §§2–4](CollatzFullEntropy.md). A reserve word now depends on the low digit of the hidden state. It has many possible realizations even after we prescribe the output digit. We keep its total public, at logarithmic cost.

## 1. Nominal blocks

Fix $a\in(1,M)$ with $h_M(a)>\log3$. Take a large fixed integer $L$ and put $q=3^L$. A nominal block consists of a displacement $d\in\{0,2\}$ and a list $W=(e_1,\ldots,e_L)$ with labels in $[1,M]$ and $e_L\le2$. Define
$$
 u_i=d+\sum_{\ell=1}^i e_\ell,\quad A=u_L,\qquad
 B=\frac{2^{-d}-1}{3}+\sum_{i=1}^L3^{i-1}2^{-u_i}.                 \tag{1}
$$
In particular $2^A B$ is integral. All residues use least nonnegative representatives.

* In a regular block use $d=0$, $A=\lfloor aL\rfloor$, $e_L=1$, with the list uniform among the $N_L$ possibilities. Then $\log N_L=Lh_M(a)+o(L)$. Indeed the maximizing distribution has weights proportional to $\exp(ve)$ for a finite $v$. Round its expected counts at labels $3,\dots,M$ for $L-1$ samples and solve for counts at one and two for exact length $L-1$ and total $A-1$. Deviations are bounded independently of $L$ and all counts are eventually positive. Stirling gives the lower bound, and exponential weighting gives the upper bound.
* For any prescribed $y\bmod q$, a reserve block is uniform among the following $2^{L-1}$ lists with $B\equiv y\bmod q$. Use $d=0$ if $y$ is a unit and $d=2$ otherwise. Thus $x=2^d(y-(2^{-d}-1)/3)$ is a unit. Starting at $x$, take $L-1$ successive legal labels among the first six. At each step there are exactly two choices since powers of two run through all units modulo nine, and the required products are $4,7\bmod9$. Finally use the unique $e_L\in\{1,2\}$ for which the last inverse step is integral. Its output need not be a unit. Reversing the affine steps proves $B\equiv y\bmod q$. These nominal choices use only the specified residue. Legality of the eventual path will follow separately.

## 2. Public observations and hidden states

The public state $\lambda$ is a probability on $\mathbb Z_3$ giving the law of the hidden state $Z$. Write $p$ for the law of $(Z+B)\bmod q$ under $\lambda$ and an independent regular block. Choose the mode $J$ independently of $Z$ given $\lambda$, with reserve probability
$$
                 \tau=1-\frac{1}{q\max_c p(c)}.
$$
In regular mode take the independent regular block and set $C=(Z+B)\bmod q$. In reserve mode first draw $C$ independently of $Z$ given $\lambda,J$, with probabilities
$$
               t(c)=\frac{q^{-1}-(1-\tau)p(c)}{\tau}.
$$
These are nonnegative and sum to one for $\tau>0$, and reserve mode never occurs at $\tau=0$. Take the reserve block of §1 for $y=(C-Z)\bmod q$. In both modes
$$
              Z'=2^A(Z+B-C)/q\in\mathbb Z_3.
$$
The public record is exactly $O=(J,C,d,A)$. The new public state is the posterior law of $Z'$ given $\lambda,O$. No random seeds or additional data on hidden lists are observed. In particular $C$ is uniform conditional on the public past before the mode choice.

This kernel on probability measures is Feller. All joint probabilities for the finite draws conditional on $Z$ use only $Z\bmod q$ and continuous functions of $\lambda$, including $\tau t(c)=q^{-1}-(1-\tau)p(c)$. The hidden update is continuous on each relevant residue class. Thus the conditional integral for any positive-probability observation is continuous and a vanishing observation contributes a vanishing term to expectations of bounded continuous tests. The state space is compact metrizable.

## 3. Stationary uniformity with digit-dependent lists

**Claim.** Under any stationary law on posteriors, $\lambda\bmod q$ is uniform almost surely.

Use the two-sided stationary lift $(\lambda_j,Z_j)$ and past $\mathcal F_0$ as in [the stationary carry argument, §2](CollatzFullEntropy.md). It exists by posterior consistency. For $r$ successive blocks starting at zero put
$$
 S_j=\sum_{i<j}A_i,\quad F=\sum_{j<r}q^j2^{-S_j}B_j,\qquad
 Z_r=2^{S_r}q^{-r}
             \left(Z_0+F-\sum_{j<r}q^j2^{-S_j}C_j\right).          \tag{2}
$$
The joint law of all future lists and records through block $r-1$ given the past depends only on $\lambda_0,Z_0\bmod q^r$. Indeed each step uses only the public posterior and one low digit of the hidden variable, and removes one base-$q$ digit. For $h\ge r$, conditioning on $\lambda_0,Z_0\bmod q^h$ and those lists and records therefore gives the same permutation of the upper digit law as in §2 there. It determines $\lambda_r,Z_r\bmod q^{h-r}$. Thus the bias projection (4), stationary limits (5) and monotonicity of $e_{h,k}$ there apply.

Given the records, $F$ determines every hidden list. Subtract the known displacement terms in (1) to obtain $\sum_{i=1}^{rL}3^{i-1}2^{-T_i}$ with strictly increasing exponents $T_{jL+i}=S_j+u_{j,i}$ for $1\le i\le L$. The exact power of two in the reduced denominator gives the last exponent. Subtract that term and repeat. Moreover $2^{S_r}F$ is an integer of absolute value at most $C_L q^r2^{(ML+2)r}$ for some constant at fixed $M,L$. Thus $F\bmod q^{\lceil cr\rceil}$ suffices to decode all lists for large $r$ if $q^c>q\,2^{ML+2}$. Its first $r$ digits are already fixed by $Z_0\bmod q^r$ and the records by (2).

Fix almost any entire past through $(\lambda_0,Z_0)$. In this conditional law,
$$
 \begin{aligned}
 H(W_0,\ldots,W_{r-1}\mid O_0,\ldots,O_{r-1})&\ge\gamma r,\\
 \gamma&=\min\{\log N_L-\log q,\,
                (L-1)\log2-\log(2(ML+2))\}>0
 \end{aligned}\tag{3}
$$
for sufficiently large $L$. To see this expand the joint entropy of lists and records and subtract the entropy of records alone, both by forward chain rules. For each step the mode entropy cancels because $\lambda_j$ is determined by $\lambda_0$ and the preceding records. In regular mode the joint draw contributes $\log N_L$ while the record apart from the mode costs at most $\log q$. In reserve mode the entropy of $C$ cancels as well, since its law $t$ is unchanged by knowing earlier hidden lists given earlier records. Given the entire past, earlier lists and records, and $J,C$ at this step, the reserve list contributes $(L-1)\log2$. Revealing $d,A$ costs at most $\log(2(ML+2))$. The mode weights in the two chain rules agree after averaging. This proves (3) even for a past in which the current hidden value is known exactly.

For $h\ge r$ let $Q_{h,k}$ be the conditional law of the $k$ digits of $F$ beginning at $h$, given $\lambda_0,Z_0\bmod q^r$, all $r$ records and $F\bmod q^h$. Let $U_h=H(Q_{h,1})$. These are the same future digit laws as with the entire past supplied by the low-digit dependence above. From (3), decoding and the chain rule, for every $E\in\mathcal F_0$,
$$
             \sum_{h=r}^{\lceil cr\rceil-1}\mathbb E[1_E U_h]
                            \ge\gamma r\Pr(E).
$$
This is precisely (6) of the carry argument. Now condition on $\lambda_0,Z_0\bmod q^h$, the records and $F\bmod q^h$. These determine $\lambda_r,Z_r\bmod q^{h-r}$. The upper windows of $Z_0,F$ are conditionally independent with laws $P_{0,h,k},Q_{h,k}$ since the joint draw law depends on the hidden state only through its first $r$ digits. The output window in (2) is a fixed affine permutation of their sum. Hence the convolution gain bound (7) and the whole contradiction of §4 there apply unchanged. This proves the claim.

In particular, from the point mass at $Z_0=0$, the expected number of reserve blocks up to $r$ is $o(r)$ for fixed $L$. Indeed $\tau$ is continuous and vanishes at all posteriors uniform modulo $q$. Every weak subsequential limit of expected empirical laws is stationary by telescoping and the Feller property.

## 4. Physical words and pressure

Start at $Z_0=0$ as above. In $\mathbb Z_3$, (2) gives
$$
      Y=\sum_{j\ge0}q^j2^{-S_j}B_j
       =\sum_{j\ge0}q^j2^{-S_j}C_j .
$$
Here $S_j$ and all earlier terms on the right are known before choosing the mode at step $j$. The digit $C_j$ is then uniform and its coefficient after removing $q^j$ is a unit, so $Y$ is Haar. Set
$$
 T_0=0,\quad T_{1+jL}=1+S_j+d_j,\qquad
 T_{1+jL+i}=1+S_j+u_{j,i}\quad(1\le i<L).
$$
These are the physical cumulative totals. The first gap is at most three and the gap into the next boundary is $e_{j,L}+d_{j+1}\le4$. All other gaps are labels in $[1,M]$. By (1),
$$
           \rho=\sum_{i\ge1}3^{i-1}2^{-T_i}=(1+3Y)/2.
$$
Indeed each terminal term of a block supplies the next boundary with zero displacement, and the following block adds the displacement correction. The root $\rho$ is Haar on the class $2\bmod3$. At any step the remaining normalized series is a unit, so all physical labels are legal.

For $n=1+rL$ let $W$ be the first $n$ physical labels. At fixed $L$,
$$
          \mathbb E T_n=r\lfloor aL\rfloor+o(r),\qquad
          H(W)\ge r(\log N_L-\log 2)-o(r).
$$
The first follows from the expected reserve count and $d_r\le2$. For the second, record each regular list and a single marker for each reserve block. By the chain rule their entropy is at least the expected regular count times $\log N_L$, since each fresh regular list is uniform even given all previous lists and the present mode. Given $W$ and the $r$ modes these records are determined. In each regular block the first $L-1$ nominal labels equal the physical gaps after its initial boundary, and its final nominal label is one.

By [the direct transfer, §3](CollatzCarryTransfer.md),
$$
         (n+1)P_M(v)\ge H(W)-n\log3-\log2
                              +v\,\mathbb E T_n-6|v|.
$$
Let $r\to\infty$ and then $L\to\infty$ to obtain $P_M(v)\ge h_M(a)-\log3+va$ for every real $v$. By continuity in $a$ this also holds at both endpoints where $h_M(a)=\log3$.

For the reverse inequality, the Haar probability on units of legality for any fixed word of length $n$ is $3^{-n}$, by contracting the unit endpoint back along its inverse affine maps. Averaging over roots bounds $P_M(v)$ above by $\log\sum_{e=1}^M\exp(ve)-\log3$. Thus $H_M(a)\le h_M(a)-\log3$ throughout $[1,M]$ by the finite exponential family formula. Finally for $v\le0$ one has
$$
                 va_M\le P_M(v)\le va_M+\log M
$$
by keeping one least-total word at every root and by taking a root with largest minimum total, respectively. For $v\ge0$ the same holds with $b_M$ in place of $a_M$ by greatest-total words. Consequently $H_M(a)\ge0$ exactly on $[a_M,b_M]$, with value $-\infty$ outside. This proves the theorem.

The [finite checker](../checks/verify_carries.py) verifies the reserve lists for every residue through $L=7$, including $139\,968$ lists at the largest depth. It also checks the fixed root at caps four and five. [Output](../checks/results/carries.txt)
