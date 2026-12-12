# A faster construction for balanced Collatz mergers

Use the shortcut map $T(n)=n/2$ for even $n$ and $T(n)=(3n+1)/2$ for odd $n$. Write $T_D$ for the first time that $D$ consecutive starts have the same value and odd-input count. The anchor is uniform modulo $2^N$ when we observe $N$ steps. Logs without a subscript are natural. Put $L=\log D$.

**Theorem.** For all sufficiently large $D$, at $N=\lceil62 L\rceil$,
$$
 \Pr\{T_D\le N,\ \text{common odd count at }N\le 33L\}
                     \ \ge\ D^{-3.66}.                         \tag{1}
$$
In particular, denoting the least possible balanced merger time by $t_{\min}$ and the longest block merging with exactly $r$ odd inputs on every path by $D_{\max}(r)$, we obtain
$$
 t_{\min}(D)\le\lceil62\log D\rceil,
 \qquad D_{\max}(r)\ge\lfloor\exp(r/33)\rfloor.               \tag{2}
$$
The second statement holds for all sufficiently large integers $r$. The proof of (1) uses a [four-level calculation](CollatzFourLevels.md) with 512 small cases. A direct two-level argument below gives $63$ and $33.5$ in place of $62$ and $33$ without that calculation.

The [early merger theorem](CollatzFusionProbability.md) gives $250$ and $130$, and a stronger probability estimate at longer times. We use its fair preparation and tie rule, including the [elementary pair estimates](CollatzFairPairProof.md) due to Leen. The new step is to spend a controlled number of binary digits forcing the gap to decrease. This can be faster than applying a small bias to every move. We keep track of how many bits are fixed and how often we must return to fair bits.

## 1. The range after the first part of the construction

Write $q_i(t)$ for each path's count at time $t$, $G_t$ for the maximum minus the minimum, and $B_t$ for the average of those two extremes. A **class** comprises paths with identical count and value. These identities persist. Given the low $t$ binary digits, each endpoint equals $3^{q_i(t)}Z+b_i$ for a common fresh suffix $Z$, by one-step induction. The class partition is known. A fair next digit gives each individual path a fair next parity.

Use fair bits for $M=\lceil41.7L\rceil$ steps. With probability $1-o(1)$ every count at $M$ is at most $x M$ where $x=0.6091$. Indeed the binomial Chernoff bound and a union bound apply since
$$
 41.7[x\log(2x)+(1-x)\log(2(1-x))]>1,\qquad
 41.7(\log2-x\log3)>1.
$$
The second inequality gives a first crossing of slope $\lambda_j=3^{q_i(j)}/2^j\le1/D$ on every path by $M$. At each first crossing $j$, the slope is in $(1/(2D),1/D]$, the count is determined by $j$ and the affine intercept $F_i(j)=T^j(n+i)-\lambda_j(n+i)$ belongs to $[0,j/2]$ by the record property. Thus the endpoints for the same $j$ span length at most $1+j/2$. Tag one path per distinct endpoint at its crossing, choosing by the revealed prefix. At most $N^3$ tags suffice and they represent all paths by $M$ on the stated event.

Put $a=\log_2 D$, $\alpha=\log_2 3$. At its crossing a tag has centered count
$$
 q_i(j)-j/2=(1/\alpha-1/2)j-a/\alpha+O(1)\ge-a/2-O(1)
$$
because $j\ge a$. A path starting with $\lfloor a\rfloor$ even inputs exists by the parity bijection and has centered count $-a/2+O(1)$ then. Track this path from that time as well. At any fixed later fair observation time the additional centered counts of all tags and this path are $O(\sqrt{N\log N})$ with high probability. Apply binomial tails conditional on each tagging prefix before imposing any later event, then sum over all possible tag ranks and times. Thus the minimum at $M$ is $M/2-a/2+o(L)$.

Apply the eight fair sorting intervals of [the early merger proof, Section 3](CollatzFusionProbability.md), each of length $\lfloor N/(\log N)^2\rfloor$. At their end $t_1=M+o(N)$ there are $O(\sqrt N(\log N)^2)$ distinct classes with probability $1-o(1)$. Indeed Section 2 there gives polynomial offsets throughout these fair intervals, and the sorted adjacent gaps sum to at most $N$. With $m$ current classes and interval length $l$, the conditional expected number of extra classes after the interval is $O((N+m\sqrt{\log N})/\sqrt l)$ on these starting prefixes. Applying Markov with factor $\log N$ eight times gives the claim. The further centered count increments of the tags are $o(L)$ with high probability. Consequently
$$
 G_{t_1}\le 5.271 L,\qquad B_{t_1}\le t_1/2+1.915 L              \tag{3}
$$
with probability tending to one. The two constants bound $41.7(x-1/2)+1/(2\log 2)$ and $[41.7(x-1/2)-1/(2\log 2)]/2$, respectively.

## 2. The rule for choosing the remaining bits

Set $K=\lceil(\log N)^4\rceil$, $P=\lceil(\log N)^5\rceil$, and $b=3.84$. Use the following probability law $Q$ through time $N$. On failed preliminary conditions use fair bits. Otherwise always keep one representative per class, and take fair bits after success. Truncate any operation at time $N$.

* If two distinct classes have the same odd count, choose such a pair by a fixed rule and use $P$ fair bits. Repeat if ties remain.
* When all counts are distinct, start a group. At each step with equal extreme parities use a fair bit. This is a hold. If the extreme parities differ, force the bit giving an odd input to the lower count and an even input to the upper. This is a downward move. Whether the two parities differ is known before choosing the bit.
* End the active part of the group after $K$ moves or at the first count tie, including any exact merger. If its elapsed time is less than $\lceil bK\rceil$, fill the rest to this length with fair bits. Then examine the surviving classes again. A success during the group can be followed by fair bits throughout its remaining scheduled time.

During an active part the original two extremes stay extreme up to and including the last step, since a count difference changes by at most one. Thus the range decreases by one at each move and stays constant at holds. A premature group termination incurs a cost against either a class loss or a tie. At the end of the active part first remove duplicates, charging an exact merger to the class loss. If distinct classes still tie, **immediately begin a fair pause of length $P$** for a deterministically selected tied pair. Count these fair steps toward any required filling. This convention also applies on the $K$th move. It ensures that a tie disappearing during the filling is charged to a pause. All started groups, except possibly the terminal one, last at least $bK$ steps. We account for the pause separately when estimating times, allowing an overcount.

## 3. Why fair pauses still work

Every interval of length $s$ contains at most $s/b+2K$ forced bits, by counting full groups and its two end pieces. For each tagged path the sum over fair steps of its odd indicator minus $1/2$ is a martingale, with zero increments on forced steps. For a fixed interval starting no earlier than its tag time, the probability of a centered sum above $0.0005s+K$ is at most $\exp(-cK)$ by Azuma, for an absolute $c>0$. A union bound over intervals and tags applies, conditioning at the tag time or using increments zero before the tag. With probability $1-o(1)$ every such interval has odd count at most
$$
            (1/2+1/(2b)+0.0005)s+2K.
$$
The coefficient of $s$ is strictly below $1/\alpha$, even at $b=3.84$. Thus all interval slopes on the tags are $\le 3^{2K}$. At tagging, $V_i=D\lambda_i+F_i\le1+N/2$. Each later step sends it to $(3^e V_i+e)/2$ with odd indicator $e$. Expanding this recurrence gives $V_i\le(1+N)3^{2K}$ at all subsequent times on the event just proved. At a tie the absolute endpoint difference is at most $V_i+V_{i'}$ by cancellation of the anchor term.

For a chosen tied pair with difference bounded by $2(1+N)3^{2K}$, the conditional probability of failing to merge in $P$ fair steps is $O(\sqrt{(K+\log N)/P})=o(1)$ by [the pair estimate (4)](CollatzFairPairProof.md). Check this offset cutoff only at the start of a proposed pause. If it fails, abandon the procedure and use fair bits thereafter. Otherwise finish all $P$ fair steps unless the horizon intervenes. This costs $o(1)$ in total, without conditioning a fair pause on future offsets. Whether a full trial fits before $N$ is known at its start. For each full trial the conditional success probability then is at least $3/4$ for large $N$. Each successful trial loses a class. The expected number of completed trials is at most $4/3$ times the initial class bound, by summing conditional probabilities. There is at most one truncated trial. With high probability the number of pauses, and hence the number of groups interrupted by ties or exact mergers, is $O(\sqrt N(\log N)^3)$. Even allowing $O(P+K)$ extra steps per interruption costs $o(N)$.

## 4. Time for a group of downward moves

At positive gap $i$ write the two endpoints as $z,3^i z+c$. A hold occurs when $c$ is even and replaces it by $c/2$ or $(3c+1-3^i)/2$ with equal probability. A downward move occurs when $c$ is odd and replaces it by $(c-3^{i-1})/2$. Let $v_i=\nu_2(3^i-1)$ and $w(i)=v_i+2$. The duration through one move is dominated by $v_i$ plus a geometric variable of parameter $1/2$ on the positive integers. Indeed before the move each hold below valuation $v_i$ drops the valuation by one, and at or above it the chance of leaving that region is at least $1/2$.

Here is the direct two-level estimate. Start at an even $i\ge2$. Then $v_i\ge3$. If any holds occur, the last hold starts at valuation one. Its two possible results differ by $c-(3^i-1)/2\equiv2\pmod4$, so the moving offset is uniform over the two odd residues modulo four. After the downward move the next offset is odd with probability $1/2$. The expected duration at level $i-1$ is then at most $(1+3)/2=2$ on average. If the initial offset was already odd, the two moves cost at most $1+3$ in expectation. Hence the expected pair cost from every state is at most $w(i)+2$, saving one from $w(i)+w(i-1)$.

Over any $K$ consecutive positive levels at most $N$ the sum of $w$ is at most $4.5K+O(\log N)$ by counting multiples of powers of two. Thus the two-level estimate gives $4K+O(\log N)$ in the sum of successive conditional mean bounds. The [four-level estimate](CollatzFourLevels.md) improves this to
$$
                   (4-117/512)K+O(\log N)<3.78K
$$
for sufficiently large $N$. To apply such estimates even when another class would interrupt, follow the two original extremes hypothetically for $\min(K,G)$ downward moves, where $G$ is the initial gap. Until the interruption these paths agree with the actual procedure. The same estimates apply to the shorter list, allowing $O(\log N)$ at the ends.

For completeness, truncate each group of four successive level durations in this auxiliary calculation at $C\log N$ for a sufficiently large absolute $C$. The probability any truncation is needed over at most $N$ starts and $K$ levels per start is $o(1)$ by the geometric tail. The capped durations minus their conditional expectations form martingale differences bounded by $C\log N$. Azuma with error $K/(\log N)^{1/4}$ costs $\exp(-\Omega((\log N)^{3/2}))$ per group. A union bound therefore gives a total active duration of at most $(b+o(1))K$ for every group, including a truncated one. The fair filling takes the maximum with $\lceil bK\rceil$, preserving this bound. The same proof with pairs alone works at $b=4$.

## 5. Total time and return to fair bits

There are $O(N/K+1)$ groups. During an uninterrupted fair filling of at most $\lceil bK\rceil$ steps each of the surviving representatives has centered count increment $O(\sqrt{K\log N})$ simultaneously with high probability, by binomial tails conditional at the start of each filling and a union bound. This bounds the absolute range change by $O(\sqrt{K\log N})$ there, with total $o(N)$. For pauses and interrupted groups' filling use their entire lengths as an error, still $o(N)$. During the active parts every forced bit reduces the range by one, so the number $F$ of forced bits through time $N$ satisfies
$$
                 F\le G_{t_1}+o(N)\le 5.271 L+o(L).
$$
There are at most $F/K$ groups with all $K$ moves and the interrupted and terminal groups cost $o(N)$ altogether. Consequently on nonmerger by time $N$ the elapsed time would satisfy
$$
       N\le t_1+(b+o(1))F+o(N)
                  \le (41.7+3.84\cdot5.271+o(1))L<62 L,
$$
an impossibility. The probability of success under $Q$ tends to one.

The midpoint increases by exactly $1/2$ on forced steps and by a fair zero or one on active holds. After success the one remaining path has fair increments. The centered sum over those predictable steps is $o(N)$ with high probability by Azuma. For fair fillings use the simultaneous count estimates just proved, and for pauses their entire length. By (3) the common count at $N$ is at most $N/2+1.915L+o(L)<33L$. With the two-level estimate alone the calculation gives $41.7+4\cdot5.271<63$ and count below $33.5L$ at $N=\lceil63L\rceil$.

Every realized binary prefix of length $N$ under $Q$ has probability $2^{F-N}$, since its choices are predictable. Its fair mass is $2^{-N}$. On the high-probability event above $F\le 5.28L$ for large $D$. As $5.28\log2<3.66$, summing fair masses proves (1). For $D=\lfloor e^{r/33}\rfloor$ use any successful residue. The common endpoint is affine in the fresh binary suffix with odd coefficient. We can prescribe as many successive odd inputs as required to raise the common count to $r$, proving (2).

Finally, for $62\log D\le N<250\log D$ persistence and (1) give a fair probability at least $D^{-3.66}$. This is larger than $\exp(-3600(\log D)^2/N)$. Combining with the early merger proof extends its probability bounds and its sharp order $-\log\Pr(T_D\le N)\asymp u+u^2$, $u=(\log D)/\sqrt N$, to the full range $2\le D\le\exp(N/62)$ for all sufficiently large $N$.

## 6. Probability at longer horizons

We can reduce the numerical loss in the probability estimate using the exact likelihood of a successful path. For $R=\max(\sqrt N,\log D)$, $2\le D\le \exp(N/62)$ and all sufficiently large $N$,
$$
 \Pr(T_D\le N)\ge \frac1{100}\exp(-C R^2/N),\qquad
 C=\begin{cases}190&N\ge150R,\\550&N<150R.\end{cases}           \tag{4}
$$
When $N<150R$ we have $R=\log D$ eventually and (1) suffices since $3.66\cdot150<550$.

Suppose $N\ge150R$. Run the [early merger proof, Sections 2–5](CollatzFusionProbability.md) with $M=\lceil41.7R\rceil$ and bias $\theta=17.9R/N<0.12$. As in Section 1 above, $D\le e^R$ permits the Chernoff estimate, the slope crossing and the lower bound $-(\log_2 D)/2-o(R)$ on all centered counts after the eight fair intervals. The additional deviations over those intervals of total length $O(N/(\log N)^2)$ are $O(\sqrt{N/\log N})=o(R)$ simultaneously on the polynomially many tagged paths. The starting range is therefore $g\le5.28R$ with probability $1-o(1)$. The eight sorting steps leave $O((R/\sqrt N)(\log N)^2)$ classes with high probability as in the earlier proof. All offset estimates there use only the bound $1/2+\theta\le0.62$ and remain valid.

The expected time estimate in that proof, on a good starting prefix, becomes
$$
 \frac{4.5}{35.8}\left(5.28+\frac1{35.8}\right)N+o(N)<0.67N.
$$
The time available before the cutoff is at least $(1-41.7/150-o(1))N$. The probability of success under the changed law is therefore at least $0.06$ for large $N$ by Markov and the vanishing probability of abandonment. The expected time in pauses on good prefixes is $O((R/\sqrt N)(\log N)^3)=o(R)$, so the event of success from a good prefix with at most $0.01R$ paused steps has probability at least $0.05$ eventually.

On this event let $A,B$ count the downward and upward biased moves, respectively. Since holds preserve the range and every paused step changes it by at most one, $A-B\le5.29R$. The likelihood ratio $Z$ of the changed law to the fair law satisfies
$$
 Z=(1+2\theta)^{A-B}(1-4\theta^2)^B
       \le(1+2\theta)^{5.29R}\le\exp(190R^2/N).
$$
Indeed $2\cdot5.29\cdot17.9<190$. Dividing the probability under the changed law by this upper bound on $Z$ proves (4).
