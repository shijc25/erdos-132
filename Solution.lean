module

public import Erdos132.Finite.S18Conclusion
public import Erdos132.Growth

@[expose] public section

namespace OMA.S_erdos_132

open Filter
open scoped Topology Classical

theorem main :
    (∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ A.card → 2 ≤ (rareDistances A).card) ∧
    Tendsto (fun n : ℕ => (minRareCount n : ℝ)) atTop atTop := by
  exact ⟨Erdos132.First.erdos132_first, OMA.S_erdos_132.tendsto_minRareCount_atTop⟩

end OMA.S_erdos_132
