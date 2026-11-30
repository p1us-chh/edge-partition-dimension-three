# Subcubic graphs of edge partition dimension three and unbounded edge metric dimension

[![Zenodo DOI for version 0.1.0](https://zenodo.org/badge/DOI/10.5281/zenodo.24667490.svg)](https://doi.org/10.5281/zenodo.24667490)

**Haohe Chen** · [ORCID](https://orcid.org/0009-0007-5511-6050)

Kuziak, Maritz, Vetrík and Yero asked whether every connected graph with edge partition dimension three has edge metric dimension between two and three. A ten-vertex subcubic graph has the two dimensions **3 and 4**. Moreover, for every integer $q\ge 2$, there is a subcubic tree $F_q$ with

$$
|V(F_q)|=5q+1,\qquad \operatorname{epd}(F_q)=3,\qquad \operatorname{edim}(F_q)=q.
$$

Thus there is no upper bound on edge metric dimension at fixed edge partition dimension three, even among trees of maximum degree three. The original question is Problem 3.1 on p. 38 of *The edge partition dimension of graphs*, Discrete Mathematics Letters 12 (2023), 34–39. [Original paper](https://doi.org/10.47443/dml.2023.010)

## Constructions and verification

For the ten-vertex graph, take two copies of a square with a triangle on one of its edges. Join the two triangle tips by a single edge. For $F_q$, start with a path $s_0,\ldots,s_{2q}$. At each odd-indexed vertex, attach a new neighbour and give that neighbour two new leaves.

An edge is identified by its vector of distances to landmarks (for edge metric dimension) or to the nonempty blocks of a vertex partition (for edge partition dimension). The distance from a vertex to an edge is the smaller of its distances to the endpoints. For a block, take the minimum over its vertices. Each dimension is the smallest number of coordinates that distinguishes every pair of edges.

| Lean theorem in the `EdgeDimensions` namespace | Statement checked by the kernel |
| --- | --- |
| `houses_dimensions` | The explicit ten-vertex graph is a connected chemical graph of maximum degree at most three, with dimensions 3 and 4. |
| `fork_tree_dimensions` | For every $q\ge 2$, the construction is a subcubic tree of order $5q+1$ with dimensions 3 and $q$. |
| `problem31_false` | A finite connected chemical graph violates the implication in Problem 3.1. |
| `unbounded_at_three` | For every proposed upper bound there is a subcubic tree with edge partition dimension three and edge metric dimension exceeding that bound. |

All four kernel reports list `propext`, `Classical.choice` and `Quot.sound`. The repository contains the [frozen targets](Target.lean), the [Lean proofs](Proof.lean), the [build and axiom log](results/lean-build.txt) and a [mathematical proof with distance certificates, in Chinese](PROOF.zh-CN.md).

## The smallest order

Two independent integer algorithms agreed on all 104,000 connected isomorphism classes of maximum degree at most four through order ten. There were no counterexamples among the 14,598 graphs below order ten. Of the 89,402 at order ten, exactly eleven were counterexamples, including one of maximum degree three. Corollary 2.3 of the original paper gives $\Delta(G)\le 2^{\operatorname{epd}(G)-1}$, so this exhausts every possible smaller connected graph for this question. A separate tree census found its first counterexamples at order twelve, where three of 355 chemical trees qualified. These minimal-order statements come from enumeration. [Search data and witnesses](results/search.json)

## Reproduce the results

Install Python 3.10 or later, Git, elan and nauty. Place the nauty executables `geng` and `gentreeg` on `PATH` or set `NAUTY_BIN` to their directory. The Python search uses the standard library. Lean 4.36.0 and the mathlib revision are pinned in this repository.

```sh
git clone https://github.com/p1us-chh/edge-partition-dimension-three.git
cd edge-partition-dimension-three
git checkout v0.1.0
lake exe cache get
python -B verify.py
python -B search.py
```

The verifier checks the frozen source bytes, runs Lake and recompiles the individual modules. For the minimum-order census alone, run `python -B search.py --stage minimum`. Add `--individual-partitions` to cross-check each partition separately in the second implementation. The canonical digest of the `B6_minimum` result is `0fda20df62297c6202850dfdb6c8dbc8195e9776bf47b2b9312d609ff7ba97d7`. It excludes platform-specific executable hashes. The bibliographic queries and results are recorded in the [literature audit](results/literature-audit.json).

## Citation and licensing

Cite Haohe Chen (2026), *Subcubic graphs of edge partition dimension three and unbounded edge metric dimension*, version 0.1.0, Zenodo. [Version DOI](https://doi.org/10.5281/zenodo.24667490) · [All versions](https://doi.org/10.5281/zenodo.24667489) · [Citation metadata](CITATION.cff)

Code and Lean proofs are licensed under MIT. Original documentation and data are licensed under CC BY 4.0. [License terms](LICENSE)
