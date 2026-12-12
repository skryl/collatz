# 011 · How the deadline changes window coverage

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Previous plan](010-lean-clocks-and-critical-deadlines.md)

The [Gaussian law](../notes/CollatzGaussianClocks.md) identifies the transition for one start. The open coverage estimate asks for at least one success in an entire window. Determine how much the extra opportunities can change that transition. The primary target is a proof in Lean with the same ordinary-map and endpoint conventions as the [finite test](../notes/CollatzFiniteCoverage.md).

## 1. Subcritical windows

For $x=1+\lfloor\log_2 X\rfloor$, show that if $\log D=o(\sqrt{x})$, testing the window agrees with testing the anchor alone outside $o(X)$ exceptions, **uniformly in the deadline**. Use balanced mergers at a positive fraction of the binary rank. First visits can occur before the merger, so bound those exceptions explicitly. Transfer the Gaussian transition, including the two infinite limits, to these windows. Preserve the distinction between a mass $h<1$ and certain convergence.

## 2. Critical windows

Let $1\le D(X)\le\lfloor\exp(A\sqrt{\log X})\rfloor$ for some fixed $A>0$. Ask whether the fraction missed by ordinary time $k(X)$ tends to zero precisely when Collatz holds and
$$
  (k(X)-c x)/\sqrt x\longrightarrow+\infty,
  \qquad c=3/(2-\log_2 3).
$$
The sufficiency follows from plan 010. For necessity, first use the unlimited-time reduction. Seek a uniform lower bound for the missed fraction whenever the centered deadline is bounded above. A critical width can have many chances to succeed on a single sample. The estimate should retain a fixed positive fraction of prefixes on which every opportunity has the same first-visit time.

* Use the proved merger abundance at a short, fixed fraction of the binary rank. Intersect with a bounded range of centered odd counts using a moment estimate.
* Transfer first-visit events from each selected binary progression to a smaller interval using the joint digit estimate of plan 010. Keep the conditioning on the prefix. Bound the clock shift, rank change, incomplete periods and any early hits uniformly.
* Use the nonzero upper tail of the single-start Gaussian law at a fixed finite argument on every comparison interval. Check whether the argument gives the sharper criterion for an arbitrary unbounded subsequence. Extend to shortcut steps and odd-input budgets when the proof applies.
* Distinguish lower bounds that hold even if all starts converge from lower bounds using a hypothetical counterexample. No fixed finite experiment by itself implies the needed asymptotic upper bound.

## 3. Continue the independent work

Continue the coverage, survivor, descent, inverse and cycle investigations from plans 009 and 010. Prioritize results that improve an existing bound or remove an unproved input. In particular, review the candidate passage exponent, check uniform image compression for arbitrary intervals, and assess what the proposed inverse routing estimates imply about forward coverage. Record external assumptions and independent checks in the proof collection and bibliography. Publish each verified milestone separately and rerun the Lean audit on any extension of the imported library.
