# Polynomial-size families of balanced chains

Jiachen Ren · Southwest Petroleum University, China · [ORCID](https://orcid.org/0009-0003-6606-5413)

## Reproducing the checks

Use Python 3.9 or later without optimization, Lean 4.12.0 and a built Mathlib v4.12.0 with its Lake dependencies. No network access is needed after setup. Use the supplement root as the working directory. In the arXiv package, run these commands from `anc/` and compile the article from its parent instead.

```
python -B -X utf8 outputs/balanced-chains/checks.py
python -B -X utf8 outputs/balanced-chains/verify.py --lean /absolute/path/to/lean --mathlib /absolute/path/to/mathlib4
```

The driver builds all 18 local proof modules from source in an empty temporary directory. It reports the definitions, theorem signatures and dependencies in [verification.txt](verification.txt) and invokes [Replay.lean](../carry-scaling-audit/Replay.lean). The replay covers 585 local theorem declarations including compiler-generated ones. The transitive axioms are `propext`, `Classical.choice` and `Quot.sound`. The trusted base includes the Lean kernel and imported Mathlib environment.

## The formal statement

[ChainFinal.balanced_chains](ChainFinal.lean) proves the existence and size assertions of Theorem 1. Let a finite type X with decidable equality be partitioned into disjoint sets L and R of equal positive size d. For n = |X| = 2d, there is a family F of at most 20480 n^(2 + log₂ 56) sets. The only inputs are X, the sides, their sizes, disjointness, coverage and positivity.

Read `ChainFinal.Balanced` for the quantifiers. One F works for every signing of X by ±1 of sum zero. For each such signing there is a nested chain in F from the empty set to X. Its j-th set has size j and absolute discrepancy at most one. The two insertions in each successive pair come from L and then R. In particular the chain may depend on the signing, while F is chosen first.

The success probability and running time of the randomized construction, the prior rank transfer and its application in Corollary 2 are written arguments. The formal proof makes no rank or algorithmic assumptions.

## From the paper to the declarations

Some modules count words for a general number of colors. Here there are two. A histogram is a multiset of colors. For binary words of fixed length the number of ones determines it. The log gives the exact hypotheses of each step.

| Paper | What is checked |
| --- | --- |
| §2, Lemma 3 | `ChainSides.Book` contains independent locations for every option. `Route` includes the tip permutations. `budget` and `presentations` give the prefix sets for each length from `small`, the height and tip-size condition. |
| (2) and (3) | `ChainCover.first`, `second` count successful plans and ordered pairs under the same store. `ChainSides.rotate` conjugates the relative matching. `ChainCover.fraction` and `simultaneous` use finite counting and repeated covering. |
| Lemma 4 | `ChainSchedules.exact_count`, `conditional` and `two_grids` count permutations for specified internal indices, mixtures with equal stopping cuts and independent tapes. The indices are fixed independently of all shuffle values. |
| Lemma 5 | `ChainSides.exchange_fixed`, `lift_type` and `total` relate the product to the doubled permutation. `ChainSwaps.product_identity` is a rooted-tree version of (4), with factorial and color counts from `ChainWords` and `ChainCopies`. It takes an actual earlier-slot exchange layout. |
| Lemma 6 and (5) | `ChainHistogram.weighted` and `ChainCut.invariant_bound` control one prescribed histogram using positive path lengths. `ChainTransfer.unweighted` works directly on tapes with a fixed final permutation. `cap` relates the largest block to the number of stops. |
| Lemma 7 and (6) | `ChainGaps.split` and `shift` update products of gap lengths plus one. `ChainScale.product` proves the bound on the two staggered grids, using the clipping inequalities in `ChainMean`. |
| (7) and (8) | `ChainMean.step`, `cost`, `charged`, `estimate` and `average` sum over pairs of internal plans. `ChainDraw.moment_bound` converts to the common store and bounds the normalized moment for each histogram by ten. The sharper 28/3 appears in the article. |
| (9) | `ChainSides.binary_family` gives the simultaneous covering argument. `ChainAssembly.finite_family` discharges the grid, plan and moment hypotheses and bounds the count by 5120(2d+1)² 56^m for every d > 0 and d ≤ 3·2^m. |
| Theorem 1 | `ChainFinal.signed` translates to opposite signs and transports all prefixes to the prescribed sides. `scale` picks m with 2^m ≤ d ≤ 3·2^m. `growth` yields the real power bound and `exponent` proves 2 + log₂ 56 < 8. |

## How the finite models fit together

**Shared randomness.** In [ChainDraw](ChainDraw.lean), `Deck` assigns a separate terminal permutation at every tip of every option copy, including unused ones. The equivalence `merge` packages one shared book and two decks into one tape. The lemma `read_deck` checks the resulting order. The equivalence `put` includes both pairs of internal plans, ordered j,i on the left and i,j on the right as in (3). Reindexing the finite sum counts unused choices with their full multiplicities. No independence assumption on the two completed orders is needed.

**Retained boundaries.** [ChainGrid.grids](ChainGrid.lean) constructs both clipped trees. For every pair of internal plans it identifies the permutations preserving their stopping blocks by the retained cuts. [ChainScale.product](ChainScale.lean) removes a finest surviving cut, choosing a right cut first at a tie. This reverses the insertion order of §5. The surviving coarser cuts and the clipped ends give the distances used for the factors 2 and 9/4.

**Block overlaps.** [ChainScan.shape](ChainScan.lean) starts with the first left block and orders the other blocks by their starting positions. Disjoint internal boundaries ensure each new block meets just one earlier block. The earlier partners exchange slots at equal times. [ChainLayout.value](ChainLayout.lean) uses this ordering to apply the tree identity. The lemmas `vertices` and `edges` in `ChainScan` identify the factors in (4). In [ChainAssembly](ChainAssembly.lean), `block_law` identifies the permutation support and `expectation` gives the exact count with its tape multiplicity. Then `estimate` proves the grid estimate used by the moment bound.

## Independent finite calculations

[checks.py](checks.py) uses only the Python standard library and exact integers and fractions. For side lengths 1 through 384 it inserts every split, the extremal case for proximity to old cuts. Through length six it enumerates every pair of interval partitions with disjoint cuts and all their block shuffles. It counts fixed words from the cycle lengths of the product and of the doubled exchange. The aligned eight-slot control reproduces the forbidden multiplier 25/9. At four slots it computes the two-option moment from actual stores up to relabeling and separately from conditional block averages. The seven/eight option check weights the latter cases with their actual probabilities. The final check iterates the two scalar recurrences on full trees.

```
Cropped splits 24384 24597 max ratios 49601/25025 912673/413985
Disjoint-boundary pairs 364 shuffle pairs 1599009 histograms 2369
Four-slot fixed-word means (2,2) 1 37/36 37/36 37/36 1
Four-slot fixed-word means (7,8) 1 505/504 505/504 505/504 1
Exact split recurrences through depth 12
```

These finite diagnostics can be run separately. The Lean proof uses no data from them.
