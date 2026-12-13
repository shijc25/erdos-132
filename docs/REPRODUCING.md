# Reproducing the proofs of Erdős problem #132

Use the v1.0.0 tree with Git, Python 3.10 or newer for the optional
checks, and a Lean installation managed by Elan. All commands below
start at the repository root unless indicated otherwise.

## 1. Check the source

```sh
python3 tools/verify_artifact.py
python3 tools/finite_checks.py
```

The first script checks the proof source and Lake files against the
[recorded SHA-256 digests](../audit/clean-verification.json). It checks
that the manuscript labels, citation keys, declaration names and source
ranges in the [index](proof-map.json) agree with this version. The
dependency flags in the index come from the author-side transitive
dependency inspection. The Python script checks consistency and does
not reconstruct the Lean dependency graph.

The second script uses rational arithmetic, polynomial operations and
finite enumeration to reproduce the eliminations in Section 7, the
bisector and rank calculations in Appendix A, and the interval table
in Appendix B. Leave Python assertions enabled. Neither script is
called by the formal proof.

## 2. Build the proof from source

The committed [toolchain](../lean-toolchain) selects Lean 4.33.1.
The [manifest](../lake-manifest.json) pins nine packages, including
Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.
Use the manifest as distributed to reproduce these versions.

```sh
lake exe cache get
lake build Erdos132
```

A fresh checkout needs network access to obtain the pinned dependencies
and their caches. The proof is one large module and needs substantial
memory. The reported build and replay times are observations on a Linux
CPU system with compiled Mathlib dependencies already available.
The 65 warnings in the recorded build are linter diagnostics.

The last lines of [Erdos132.lean](../Erdos132.lean) ask Lean to print
the axioms of the two theorems and their conjunction. Each reports
`[propext, Classical.choice, Quot.sound]`.

## 3. Replay and inspect dependencies

```sh
lake env leanchecker -v Erdos132
lake env leanchecker -v --fresh Erdos132
lake env lean --run tools/CheckClosure.lean
```

The first replay checks the module using the imported environment.
The second replays from an empty environment, including dependencies.
The [closure inspector](../tools/CheckClosure.lean) separately follows
constants in the types and bodies reachable from the final theorem.
It is an executable tool and is not imported by the proof.

| Recorded check | Elapsed time | Exit status |
| --- | ---: | ---: |
| Build | 608.827 s | 0 |
| Replay | 85.219 s | 0 |
| Fresh replay | 1,918.966 s | 0 |

The conjunction reached 54,000 constants, including 11,069 project
declarations and generated helpers. The inspection reported zero
unsafe and zero partial declarations. The finite and asymptotic proofs
reach 10,231 and 862 project declarations respectively, with 25 in
common. The conjunction itself adds one more.

## 4. Check the mathematical statement

The [initial definitions](../Erdos132.lean#L12-L26) use a finite set of
points of the Euclidean plane. Ordered off-diagonal pairs are counted
and divided by two. The lower and upper multiplicity bounds are
inclusive. The minimum over all sets of a fixed cardinality is a
natural number. The [last theorem](../Erdos132.lean#L85052-L85055)
asserts the finite bound for every set of at least five points and
the divergence of this minimum, cast to the reals, at positive infinity.

These checks concern the formal statement and terms. They do not
independently verify each sentence or alternative derivation in the
paper. The [public submission history](history.md) distinguishes the
standalone project from files using an externally supplied statement.

## 5. Build the manuscript

Use a TeX installation with pdfLaTeX, BibTeX, the AMS packages, Latin
Modern, microtype, enumitem, mathtools, booktabs, longtable, xcolor
and hyperref. The reference build used TeX Live 2025.

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error main.tex
bibtex main
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

Run pdfLaTeX once more if a cross-reference or long-table width has
changed. The PDF metadata, font subsets and pagination may depend on
the local TeX installation. No Lean build is needed to typeset the paper.
