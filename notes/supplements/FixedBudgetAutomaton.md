# Computing exact multiplicative gaps for any fixed odd-step budget

Fix a positive integer target \(a\) and an integer \(N\ge0\). Let \(S_N(a)\) be the starts that reach \(a\) under the shortcut Collatz map using at most \(N\) odd inputs before that visit. Define \(R_N(a)\) as the infimum of the \(r\ge1\) for which every sufficiently large interval \((X,rX]\) meets \(S_N(a)\).

**Claim.** \(R_N(a)\) is rational and computable for every fixed \(a,N\). The algorithm also gives rational endpoints of a largest open gap on the circle of dyadic mantissas. Its number of states can grow rapidly with \(N\). The exact tables calculated using the inverse tree are a separate computation.

This computability also follows from an established theorem on quotients of regular languages. Encode pairs of consecutive successful integers \((v,u)\), with \(u<v\), in synchronized ordinary binary, padding only the shorter component. The conditions \(u,v\in S_N(a)\), \(u<v\), and the absence of an intermediate \(w\in S_N(a)\) are regular by projection and complement. Each pair has a unique encoding. The limsup of \(v/u\) along these pairs is the largest limit along distinct accepted words, and coincides with \(R_N(a)\). It is finite since \(2u\) is successful whenever \(u\) is. Schaeffer and Shallit's Theorem 14 and Corollary 16 therefore give rationality and computability. The construction below reads the endpoints directly from the single-number automaton. [Schaeffer and Shallit, *The Critical Exponent is Computable for Automatic Sequences*, §4](https://arxiv.org/pdf/1104.2303)

## A finite automaton for the eligible starts

For \(a=1\), Caucal and Rispal prove that the language of positive integers with exactly \(i\) odd operations before reaching 1 is regular in reverse binary and explicitly deduce regularity in ordinary, most-significant-digit-first binary. Their zero-budget case consists of powers of two. The ordinary and shortcut maps count the same odd inputs before a first visit to 1. The finite union over \(0\le i\le N\) gives our language. Retain canonical representations of positive integers, which begin with 1 in ordinary binary. [Caucal and Rispal, *On the powers of the Collatz function*, §2, Lemma 2](https://www-igm.univ-mlv.fr/~caucal/Accepte.pdf)

A direct construction handles every fixed target, including even targets for the shortcut map. Let \(L_i\) be the least-significant-digit-first encodings of \(S_i(a)\). Start with \(L_0=0^*\operatorname{revbin}(a)\). To construct \(L_{i+1}\), retain \(L_0\) and add the encodings of \(2^j u\) for \(j\ge0\) and positive odd \(u\) satisfying \(3u+1\in 2S_i(a)\). Indeed, a path either hits its target during the initial halvings or performs its first odd shortcut \((3u+1)/2\) before continuing. A first visit at time zero belongs to \(L_0\).

The reverse-binary language for \(2S_i(a)\) is \(0L_i\). To test the condition on \(u\), start a carry at \(c=1\). For each input bit \(b\) feed \((3b+c)\bmod 2\) to an automaton for \(0L_i\), then replace \(c\) by \(\lfloor(3b+c)/2\rfloor\). The carry stays in \(\{0,1,2,3\}\). At the end feed the binary digits of the remaining carry, least significant first. Intersect with canonical odd input words (first and last bits both 1), prefix arbitrarily many zeros for \(2^j\), and take the union with \(L_0\). These finite operations build \(L_{i+1}\). Reverse and determinize \(L_N\) to obtain a finite deterministic automaton for ordinary binary words of \(S_N(a)\).

## From accepted words to the largest gap

For \(n\ge1\), write \(\operatorname{man}(n)=n/2^{\lfloor\log_2n\rfloor}\). Let \(K\subset[1,2]\) be the closure of the mantissas of \(S_N(a)\), including 2 if it is a limit from below. In the ordinary-binary automaton, call a state **live** if it has a path to acceptance. From the mandatory leading 1, follow only transitions to live states. Interpret any resulting infinite path \(1d_1d_2\ldots\) as the real number \(1+\sum_{j\ge1}d_j 2^{-j}\). The set of such values is exactly \(K\).

To see this, each finite prefix of an infinite path extends to an accepted word, whose mantissa agrees to the precision of that prefix. Conversely, appending zeros to an accepted word preserves membership because doubling adds an initial halving. Each accepted mantissa therefore has an infinite path representation. The space of live infinite paths is compact and its value map is continuous, so it contains every limit of accepted mantissas. This treatment allows both expansions of a dyadic rational.

For each live state, the minimum and maximum attainable infinite tails come from choosing the smallest or largest available bit at each step. Every reachable live state has an infinite continuation, by the zero-extension property. Each greedy path becomes periodic after a finite prefix since its transition rule is deterministic on finitely many states. Its tail value is therefore an exactly computable rational.

For each state \(s\) reachable after the leading 1, find a numerically smallest positive prefix \(P_s\) reaching it, with \(P_s\) regarded as the integer encoded by the entire prefix. A shortest path with lexicographically smallest digits does this. If both outgoing transitions are live, let \(u_s\) be the largest fractional tail after this prefix starting with 0, and \(v_s\) the smallest starting with 1. Always \(u_s\le v_s\). For any particular prefix of length \(\ell\) and value \(P\) ending at \(s\), the gap between the child sets has endpoints
\[
  \frac{P+u_s}{2^{\ell-1}},\qquad \frac{P+v_s}{2^{\ell-1}}.
\]
Their ratio is \((P+v_s)/(P+u_s)\), which decreases with \(P\) when the gap is positive. Thus only \(P=P_s\) need be tested for each state. Every interior complementary interval arises at such a split: choose path expansions for its two distinct endpoints and take their first differing digit. The absence of any intervening point makes the endpoints the extremal tails of the two child sets.

Finally, compute \(m=\min K\) and \(M=\max K\) by the same greedy procedure from the leading 1. Include the **wraparound ratio** \(2m/M\) between consecutive octaves. In particular, an isolated singleton \(K\) gives ratio 2. Do not insert 1 or 2 as extra attainable points for a general target. The largest of 1, the wraparound ratio, and the finitely many state ratios is \(R_N(a)\).

For justification of the infimum, a multiplier larger than this maximum gives, from every starting phase, an open forward arc containing an actual successful mantissa. The open arcs of starting phases served by each such mantissa cover the circle. Compactness gives a finite subcover. Beyond the largest representative used, upward dyadic dilations alone supply a witness in every \((X,rX]\). A smaller multiplier fits strictly inside the largest open gap, whose upward dyadic copies give arbitrarily high failures of coverage, including for integer anchors after rounding inside a strict margin. The algorithm determines the infimum without presupposing attainment at that multiplier.

## An inverse-tree check on rationality

There is a second argument that every gap endpoint is rational. Write a path with \(s\le N\) odd inverse steps and exponents \(e_1,\ldots,e_s\ge1\). Up to a dyadic factor, its initial value is
\[
 3^{-s}\left(a-\sum_{i=1}^{s}\frac{3^{i-1}}{2^{e_1+\cdots+e_i}}\right).
\]
For a sequence of such mantissas, pass to a subsequence with \(s\) fixed. Fix the initial exponents successively on further subsequences until all are fixed or one tends to infinity. In the latter case every summand from that index onward tends to zero. The remaining expression is a positive rational because the finite prefix is an actual positive inverse path. Normalizing its limit by a dyadic factor yields a rational mantissa, allowing either 1 or 2 at the dyadic boundary. Thus \(K\) is countable and compact. Its complement has a positive gap, and the largest gap exists because only finitely many disjoint arcs have angular length exceeding any fixed positive number. This proves rationality independently. The finite automaton supplies a terminating method to identify which gap is largest.

An independent target-1 implementation of the state algorithm reproduced the inverse-tree ratios for budgets 0 through 9. At budget 9 its minimized ordinary-binary automaton had 40,052 states and gave \(261/256\).
