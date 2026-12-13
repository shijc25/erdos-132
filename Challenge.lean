module

public import Mathlib

@[expose] public section

/-!
# Rare distances in finite planar point sets (Erdős problem 132)

For a finite set of n points in the Euclidean plane, count distances with
multiplicity between one and n inclusive. The first assertion has the sharp
lower threshold n = 5. The second concerns the minimum over all such sets
as n tends to infinity. The last theorem gives the two answers together.
-/

/- The statement and definitions below come from statements/erdos-132.lean
   in lefttosolve2/open-math-agents, contributed by YourFriendPollux, Apache-2.0.
   The corresponding proofs are exported by Solution.lean. -/

namespace OMA.S_erdos_132

open Filter
open scoped Topology Classical

/-- The number of unordered pairs of distinct points of `A` at distance `d`. -/
noncomputable def pairMultiplicity (A : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ) : ℕ :=
  ((A.offDiag.filter (fun p => dist p.1 p.2 = d)).card) / 2

/-- The set of distances that occur between at least one and at most `A.card` pairs of
points of `A`. -/
noncomputable def rareDistances (A : Finset (EuclideanSpace ℝ (Fin 2))) : Finset ℝ :=
  (A.offDiag.image (fun p => dist p.1 p.2)).filter
    (fun d => 1 ≤ pairMultiplicity A d ∧ pairMultiplicity A d ≤ A.card)

/-- The least number of rare distances of an `n`-point set: the value whose growth the
second question of the source asks about. -/
noncomputable def minRareCount (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ A : Finset (EuclideanSpace ℝ (Fin 2)),
    A.card = n ∧ (rareDistances A).card = k}

end OMA.S_erdos_132

namespace Erdos132.First

/-- The first question of Erdős problem 132. Every finite set of at least five
    points in the Euclidean plane determines at least two different distances,
    each attained by at least one and at most as many unordered pairs as there
    are points. -/
theorem erdos132_first :
    ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ A.card →
      2 ≤ (OMA.S_erdos_132.rareDistances A).card :=
  sorry

end Erdos132.First

namespace OMA.S_erdos_132

open Filter
open scoped Topology Classical

/-- For every fixed bound, all sufficiently large finite planar point sets
have more than that many distinct rare distances. -/
theorem tendsto_minRareCount_atTop :
    Tendsto (fun n : ℕ => (minRareCount n : ℝ)) atTop atTop :=
  sorry

/-- Both assertions of Erdős problem 132. -/
theorem main :
    (∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ A.card → 2 ≤ (rareDistances A).card) ∧
    Tendsto (fun n : ℕ => (minRareCount n : ℝ)) atTop atTop := by
  sorry

end OMA.S_erdos_132
