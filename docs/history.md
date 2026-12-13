# Public proof records for Erdős problem #132

The [first assertion](https://www.erdosproblems.com/132) concerns every
planar set of at least five points. The second is a limit over all
cardinalities. The dates below are GitHub pull request opening and merge
times in UTC. The links identify the source available at each opening.

## The finite assertion

On **13 December 2026 at 11:06:06 UTC**, Jiacheng Shi submitted
[#284400](https://github.com/lefttosolve2/open-math-agents/pull/284400).
The [initial revision, lines 77489–77496](https://github.com/lefttosolve2/open-math-agents/blob/c8600fc5b75162b83c0fa1a085d886bd5d47bfd9/proofs/erdos-132.lean#L77489-L77496)
states the finite theorem with the sole size restriction `5 ≤ A.card`.
The [last lines of that file](https://github.com/lefttosolve2/open-math-agents/blob/c8600fc5b75162b83c0fa1a085d886bd5d47bfd9/proofs/erdos-132.lean#L85014-L85022)
combine it with the limit. The four earlier pull requests entitled
`erdos-132` submitted the statement of the problem
([#443](https://github.com/lefttosolve2/open-math-agents/pull/443/files),
[#990](https://github.com/lefttosolve2/open-math-agents/pull/990/files),
[#1052](https://github.com/lefttosolve2/open-math-agents/pull/1052/files),
[#3981](https://github.com/lefttosolve2/open-math-agents/pull/3981/files)).

Earlier results include special cases and theorems for all sufficiently
large sets. See the [Erdős Problems discussion](https://www.erdosproblems.com/forum/thread/132),
[proof claims](https://www.erdosproblems.com/forum/thread/132/proof-claims)
and the discussion of previous work in the [paper](../paper/main.pdf).
The latter explains why a
[proposed cross-layer energy estimate](https://github.com/DeckardShaw31/erdos-132-proof/blob/c78061d9ef03e5892aeccc7c38f324b6ba995c12/paper.tex#L279-L291)
does not hold. Two concentric regular polygons give a cubic lower bound.

## The limit

| Public submission | Opened | Merged |
| --- | --- | --- |
| Jiacheng Shi (shijc25), [R1.H2, #164276](https://github.com/lefttosolve2/open-math-agents/pull/164276) | 2026-12-01 00:31:09 | 2026-12-11 07:03:18 |
| Jiacheng Shi (shijc25), [R2.H2, #164533](https://github.com/lefttosolve2/open-math-agents/pull/164533) | 2026-12-01 02:40:14 | 2026-12-11 06:56:22 |
| factory-ahmet-demirbas, [R1.H2, #167694](https://github.com/lefttosolve2/open-math-agents/pull/167694) | 2026-12-01 12:47:21 | 2026-12-10 17:08:34 |

The first submission already contained a proof of the **unrestricted limit**.
See the [original file, lines 7734–7745](https://github.com/lefttosolve2/open-math-agents/blob/732642cde2bef6a981abffefa46167d88aaa418f/proofs/erdos-132.R1.H2.lean#L7734-L7745).
The theorem `tendsto_minRareCount_atTop` is proved before deducing the
[restricted statement R1.H2](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/erdos-132.R1.lean#L15-L20).
The original submission reported Lean 4.36.0. The later revision ported
this proof to the platform's Lean version. The order of the merges
differs from that of the submissions.

Rohan Gupta's [earlier large-set argument](https://github.com/rohanisgupta/erdos132-large-n/tree/f0bce0654656855f15f1071913e5b614c43530a9)
is a mathematical starting point for the block and common-centre analysis.
Dwij Mehta's [paper on the limit](https://doi.org/10.5281/zenodo.24765427)
is dated 2 December 2026. The [Zenodo record](https://zenodo.org/records/24765427)
was created on 3 December at 00:49 UTC. His
[formalization](https://github.com/dwijm12/erdos-132/tree/83ad87b6d1ca47cb606b9518ca75f7042833d17f)
and [aiXiv entry](https://aixiv.online/abs/2612.02370) appeared on 6 December.

## Source identification

The following SHA-256 digests refer to the original files linked above.

| Pull request | SHA-256 |
| --- | --- |
| #164276 | `288199c23c452b9121264cdb34037037a02af8d80eb4344178a2f65d7156273d` |
| #284400 | `014229371f6cf47d6f3d9aadc6f5aebe978f0c5d8de841e7210f9794b1cad13f` |

The standalone module includes the definitions supplied by the platform
and exposes the conjunction directly. Its hash and author-run kernel
checks are recorded [separately](../audit/clean-verification.json).

The priority statements in the paper refer to public proofs we could
locate as of 13 December 2026. An opening time records public availability.
It establishes neither the time of private discovery nor independent
acceptance of the proof.
