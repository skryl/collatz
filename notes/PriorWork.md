# How these results relate to prior work

A checked proof establishes a statement from its hypotheses. Establishing priority also requires a literature search. The distinctions below reflect the sources located as of 13 December 2026. They do not establish priority.

## A specific problem with a checkable answer

Sébastien Palcoux's [MathOverflow question 288807](https://mathoverflow.net/questions/288807) asks whether the two inverse branches at each fork eventually have different sizes. It proposes the exact list of record holders. The question gives finite checks, and [Collag3n's answer](https://mathoverflow.net/a/289157) identifies an important path of odd predecessors. The answer leaves open whether other branches can affect the first difference.

[Inverse levels](InverseLevels.md) proves both statements. The new step relative to that discussion is a cancellation argument using periodicity at each depth. It gives the first distinguishing level and the sign and size of the difference for **every** fork. It also recovers the ordinary Collatz triples from the unlabeled shortcut arrows. The record sequence and its proposed scores come from the question. I found no earlier complete proof in the sources checked.

## Three-vertex edges

Using a graph or hypergraph for iterations has a long history. See Jeffrey Lagarias, [*The 3x+1 Problem, An Annotated Bibliography (1963–1999)*](https://arxiv.org/pdf/math/0309224#page=18), entry 42 on Lothar Collatz's 1986 account. There is also a 1977 chapter by Collatz, [*Verzweigungsdiagramme und Hypergraphen*](https://doi.org/10.1007/978-3-0348-5579-2_1). Only bibliographic information for that chapter was available in this review.

The specific model here discards the order, labels on edges and multiplicity of repeated edges. Three results worth comparing against future sources are

* [Definability of the ordinary arrow](Triples.md) using incidence and equality.
* [Sharp outer vertex expansion of $2/5$](Expansion.md) after removing all multiples of three and the edges touching them.
* [The rank formula](Rank.md) and the [reciprocal-sum test on just the even starts with odd rank](EvenStarts.md).

I found no matching theorem in the material screened. The boundary and the retained graph matter for comparisons. For example, [rStation 195](https://rstation.ai/problems/collatz/papers/195) studies reciprocal costs for cuts of inverse rays, and [rStation 325](https://rstation.ai/problems/collatz/papers/325) studies operators arising from modular Syracuse maps. The expansion constant here concerns the **number of distinct exterior neighbors** of a finite set in the induced hypergraph. The constant in the full hypergraph is zero.

## Inputs and overlapping results

* Arithmetic progressions are known sufficient sets. See Kenneth M. Monks, *The sufficiency of arithmetic progressions for the 3x+1 conjecture* (2006) and K. Monks, K. G. Monks, K. M. Monks and M. Monks, [*Strongly sufficient sets and the distribution of arithmetic sequences in the 3x+1 graph*](https://arxiv.org/abs/1204.3904).
* The [binary pair proof](BinaryPairs.md) builds on David Leen's [*Exact rates in Collatz synchronization*](https://doi.org/10.5281/zenodo.23268751). Petojević and Tamura's [preprint](https://arxiv.org/abs/2611.39424) treats general maps, balanced coalescence and invariant densities. The [short windows note on the original branch](https://github.com/skryl/collatz/blob/6f250a458fba31f78de1d3bdb733f16055850c3a/notes/CollatzShortWindows.md) gives a sharper asymptotic for changes of invariant labels at fixed offsets. The root project supplies a finite integer proof in Lean and applies it to the parity of a hypergraph minimum.
* The [density extension](../density/README.md) imports the [AxiomMath positive density proof](https://github.com/AxiomMath/CollatzPositiveDensity/tree/c2e1f71e5ac8f54292d633cda70d23853c4e2c42). The role of that input is explicit in the root theorems.
* The [earlier literature review](https://github.com/skryl/collatz/blob/6f250a458fba31f78de1d3bdb733f16055850c3a/notes/CollatzWindowLiterature.md) covers fixed targets, consecutive windows and synchronization. Claims about the novelty of finding long blocks would need to account for those sources.

## Scope of the search

The search covered the MathOverflow question, its answer and linked discussions, historical bibliographies, and metadata from arXiv, zbMATH, Crossref, Zenodo and rStation. Terms included preimage counts, records, champions, graph symmetries, reconstruction, hypergraphs, boundaries, expansion, amenability and rank. Some entries yielded only titles, abstracts or snippets. There may be equivalent results under different terminology, in inaccessible texts, or outside these indices.
