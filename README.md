# Rare distances in finite planar point sets and Erdős problem #132

**Jiacheng Shi** · Version 1.0.0 · December 13, 2026

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](Erdos132.lean) · [Reproduction](docs/REPRODUCING.md)

A positive distance is *rare* in a set of `n` points if it occurs between
at least one and at most `n` unordered pairs. The paper and the accompanying
Lean 4 module prove both assertions of [Erdős problem #132](https://www.erdosproblems.com/132).

1. **Every planar set of at least five points determines at least two rare distances.**
   Four points need not suffice. Two equilateral triangles sharing an edge
   give five copies of the side length and one larger distance.
2. **The minimum number of rare distances among all planar sets of size `n`
   tends to infinity with `n`.** For each fixed `k` the conclusion holds
   for every sufficiently large `n`.

## Reading the proof

Sections 2–9 treat the finite assertion. The main count compares the
multiplicities of the second and third largest distances after the
diameter graph has been reduced to a forest. Section 9 gives the final
six-point contradiction. Sections 10–13 give the independent argument
for divergence, using convex chains, finite distance tables and rotations.

This is a computer-assisted proof. Some lengthy subsidiary case distinctions
are summarized in the paper and proved in detail in Lean. Appendix E gives
source references. The [proof index](docs/proof-map.json) includes line
ranges and the corresponding parts of the manuscript. For large files,
download the [raw module](https://raw.githubusercontent.com/shijc25/erdos-132/v1.0.0/Erdos132.lean)
to navigate by line number or declaration name.

| Result | Declaration |
| --- | --- |
| Finite assertion | [`Erdos132.First.erdos132_first`](Erdos132.lean#L77511-L77518) |
| Limit | [`OMA.S_erdos_132.tendsto_minRareCount_atTop`](Erdos132.lean#L85040-L85042) |
| Both assertions | [`OMA.S_erdos_132.main`](Erdos132.lean#L85052-L85055) |

## Verification

The [recorded checks](audit/clean-verification.json) used Lean 4.33.1
and Mathlib v4.33.1. The standalone module was compiled from source
and replayed with `leanchecker`, including a fresh-environment replay.
All three declarations report only `propext`, `Classical.choice` and
`Quot.sound`. The author performed these checks with AI assistance.
This release is a preprint.

```sh
python3 tools/verify_artifact.py
python3 tools/finite_checks.py
lake exe cache get
lake build Erdos132
lake env leanchecker -v --fresh Erdos132
lake env lean --run tools/CheckClosure.lean
```

The two Python checks use the standard library. They check the recorded
source and selected finite calculations. Kernel verification requires
Lean. See the [reproduction guide](docs/REPRODUCING.md) for build details,
the formal statement and the scope of the checks.

## Sources and distribution

The paper credits prior work, including Rohan Gupta's block and
common-centre argument. The formalization includes adaptations of work
by Tomasz Tarłowski, YourFriendPollux and sanchan. See [NOTICE](NOTICE)
and the [public submission history](docs/history.md). The earlier public
proof of the limit is identified there at its original revision.

OpenAI ChatGPT and Codex contributed extensively to the research,
formalization, testing and writing under the author's direction.
The manuscript includes an AI-use disclosure.

The paper and its source are licensed under [CC BY 4.0](paper/LICENSE.txt).
The software and Lean code are licensed under [Apache-2.0](LICENSE).
Citation metadata is in [CITATION.cff](CITATION.cff).
