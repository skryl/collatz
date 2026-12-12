# 007 · Natural density and local coverage in Lean

Working plan, 12 December 2026. [Plan index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Digit estimates](006-binary-blocks-and-uniform-descent.md)

## Target

Prove the existence of a natural mean for every bounded function $0\le f\le1$ satisfying $f(Tn)=f(n)$ above a fixed threshold, for the shortcut $T$. Apply it to the convergence indicator and to visits to fixed targets. Establish the limiting missed proportion in windows whose log width is small compared with the square root of the log sample size. Distinguish existence of a density from proving its value is one.

The density and clock literature already contains density results of this kind. The objective here is a complete local Lean proof from the elementary finite estimates. Seek uniformity over all functions with a common threshold and use it to control varying sets of targets.

## 1. A recurrence with summable error

Write $F(N)$ for the average on $0,\ldots,N-1$ and take $m=\lfloor N/2\rfloor$. Separate even and odd inputs. The odd branch samples $3u+2$ for $u<m$. Use the exact progression identity and power bounds of plan 006, first on full binary periods and then allowing an incomplete last period. Shift the future clock away from the exceptional inputs. Aim to prove
$$
          |F(N)-(F(m)+F(3m))/2| \le k^{-4},
             \qquad k=\lfloor\log_2 N\rfloor
$$
for all sufficiently large $k$. The cutoff should depend only on the fixed threshold.

## 2. A maximum principle

At rank $k$ the two children have ranks $k-1$ and at most $k+1$. The average of the child reciprocals exceeds $1/k$ by at least $1/(k(k^2-1))$. Therefore $F(N)+1/k-\varepsilon k$ is strictly below at least one of its child values for every $\varepsilon>0$ and all sufficiently large ranks. It tends to minus infinity so its maximum on a tail is attained on the initial octave. Repeat with $1-F$. Send $\varepsilon$ to zero. Bound the oscillation of all later averages by that on one octave plus an explicit error.

## 3. Flattening a single octave

Use balanced fusion of neighboring starts to compare $F(2N)$ with $F(N)$. The recurrence then compares $F(3N)$ with $F(N)$. Extend to every fixed power of 2 and of 3. Distinct powers of 3 normalized to one binary octave yield two arbitrarily close ratios by the pigeonhole principle. These yield arbitrarily small multiplicative steps. Moving by a bounded number of these steps, and using the elementary estimate for changing a sample endpoint, cover the entire octave. Another option is to propagate near-maxima down both branches of the recurrence.

Combine steps 2 and 3 to prove the Cauchy criterion for the natural mean. Test the proof against oscillating bounded sequences, especially those constant on integer multiples of just one base.

## 4. Applications and parallel work

* Apply to convergence, failure, hitting a fixed target, and the first landing in a subset of a bounded barrier. Use the positive-density theorem to relate the limiting values to counterexamples.
* Use the checked merger tail for windows with $\log D=o(\sqrt{\log X})$. Prove their limiting missed fraction equals the limiting failure density. Continue the research on the profile when these two scales have a positive limiting ratio and on sufficient estimates at larger widths.
* Retain the exact first-landing law and deadline bounds as separate inputs. Explore reducing their exponential base by varying the rational weights and descent ranks. Keep effective and ineffective estimates distinct.
* Maintain the independent approaches to the coverage obstruction, sparse cycles and inverse traces. Verify numerical inequalities exactly and review the paper results before publication.

## Verification

Check every formal dependency, restate the main conclusions in terms of the ordinary map and positive integer averages, run the full axiom audit and a clean build, and publish proofs and scope limitations with the research record.
