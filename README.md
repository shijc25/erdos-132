# Erdős problem 132 · Rare distances in finite planar point sets

Jiacheng Shi

[Paper](https://github.com/shijc25/erdos-132/blob/v1.0.0/paper/main.pdf) · [Problem](https://www.erdosproblems.com/132) · [Statement](Challenge.lean) · [Solution](Solution.lean) · [Sources and AI disclosure](formalization.yaml)

This branch contains the modular Lean 4.36.0 proof for comparison with a
separately stated challenge. The [original release](https://github.com/shijc25/erdos-132/tree/v1.0.0)
preserves the single-file Lean 4.33.1 proof, the paper and its source,
the proof index and the original verification records.

## Statements

For a finite set of $n$ distinct points in the Euclidean plane, call a
distance rare if it occurs between at least one and at most $n$ unordered
pairs of distinct points.

| Declaration | Result |
| --- | --- |
| [`Erdos132.First.erdos132_first`](Erdos132/Finite/S18Conclusion.lean) | Every planar set of at least five points determines at least two rare distances. |
| [`OMA.S_erdos_132.tendsto_minRareCount_atTop`](Erdos132/Growth.lean) | For every fixed bound, every sufficiently large planar set determines more rare distances than that bound. |
| [`OMA.S_erdos_132.main`](Solution.lean) | The conjunction of these two statements. |

The point type is the two-dimensional real Euclidean space. Filtering
the ordered off-diagonal pairs counts each pair twice, since distances
are symmetric. Dividing the count by two gives the unordered multiplicity.
The minimum in the second question is the infimum in the natural numbers
over all sets of the given cardinality. Such sets exist for every cardinality,
for instance on a line. The minimum is coerced to the reals for the limit.
Neither proof assumes convex position or general position. The four-point
sharpness example and any quantitative rate of growth are outside the
comparison.

## Proof structure

[Counting](Erdos132/Counting.lean) contains the common definitions, the
diameter bound and pair counts. The [finite proof](Erdos132/Finite) rules
out a counterexample by first excluding cycles in the diameter graph.
It then counts pairs at the second and third largest distances together.
The two cases for the gaps between the three largest distances lead to
incompatible geometric configurations. The [asymptotic proof](Erdos132/Growth.lean)
uses ordered blocks on a convex chain, distance tables, conic constraints
and rotations. It is independent of the finite proof.

## Verification

Use the committed toolchain and package manifest. In a clean checkout on
a Linux host with the sandbox support required by Lake, run

```sh
lake exe cache get
lake build Solution
lake comparator --config comparator.json
```

[Challenge.lean](Challenge.lean) imports only Mathlib and deliberately
leaves the three target proofs open for Comparator. [Solution.lean](Solution.lean)
imports the two proof branches and never imports Challenge. The definitions
of multiplicity, rare distances and their minimum are explicit on both
sides. No Python calculation or external mathematical assumption enters
the proofs. The only permitted axioms are `propext`, `Classical.choice`
and `Quot.sound`.

## Provenance

The port preserves the statements of the original release. The changes
concern module boundaries, visibility, induction syntax and a coordinate
calculation with complex numbers. See [NOTICE](NOTICE) for the code adapted
from earlier formalizations by Tomasz Tarłowski, YourFriendPollux and sanchan.
The asymptotic proof builds on Rohan Gupta's ordered blocks and common-centre
argument. Dwij Mehta also formalized the asymptotic assertion independently.
The [public record](https://github.com/shijc25/erdos-132/blob/v1.0.0/docs/history.md)
documents the versions and dates of these results.

OpenAI ChatGPT and Codex contributed extensively to the proof arguments,
formalization, testing, manuscript and port under the author's direction.
The paper is a preprint. No independent human review of the full proof
is claimed. The code is distributed under [Apache-2.0](LICENSE). The
separately published manuscript carries CC BY 4.0.
