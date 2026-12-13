module

public import Erdos132.Counting

@[expose] public section

/-! ## Part I. All finite sets of cardinality at least five -/
namespace Erdos132.First

open Finset Matematyka.Erdos132
open scoped Classical

noncomputable section

-- Counterexample
section
/-- The diameter is the only available exception to the multiplicity lower bound. -/
structure Bad (X : Finset Pt) (D : ℝ) : Prop where
  size : 5 ≤ X.card
  mem : D ∈ distSet X
  bound : ∀ a ∈ X, ∀ b ∈ X, dist a b ≤ D
  frequent : ∀ d ∈ distSet X, d ≠ D → X.card + 1 ≤ distMult X d

variable {X : Finset Pt} {D d : ℝ} {a b : Pt}

theorem realize (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    dist a b ∈ distSet X := (mem_distSet_iff X _).mpr ⟨a, ha, b, hb, hab, rfl⟩

theorem bad_of_failure (h : 5 ≤ X.card) (hrare : ¬ 2 ≤ (OMA.S_erdos_132.rareDistances X).card) :
    ∃ D, Bad X D := by
  obtain ⟨D, hD, hmax, hmult⟩ := diameter_multiplicity_le_card (X := X) (by omega)
  rw [OMA.S_erdos_132.rareDistances_eq] at hrare
  refine ⟨D, h, hD, hmax, ?_⟩
  intro d hd hne
  by_contra! hlt
  apply hrare
  have sub : ({d, D} : Finset ℝ) ⊆ rareDistances X :=
    insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hd, Nat.le_of_lt_succ hlt⟩,
      singleton_subset_iff.mpr (mem_filter.mpr ⟨hD, hmult⟩)⟩
  simpa only [card_pair hne] using card_le_card sub

theorem first_of_no_bad (h : ∀ X D, ¬ Bad X D) :
    ∀ X : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ X.card →
      2 ≤ (OMA.S_erdos_132.rareDistances X).card := by
  intro X hX
  by_contra hf
  obtain ⟨D, hD⟩ := bad_of_failure hX hf
  exact h X D hD

namespace Bad

variable (B : Bad X D)
include B

lemma pos : 0 < D := pos_of_mem_distSet B.mem

lemma le (hd : d ∈ distSet X) : d ≤ D := by
  obtain ⟨a, ha, b, hb, _, rfl⟩ := (mem_distSet_iff X d).mp hd
  exact B.bound a ha b hb

lemma budget : ((distSet X).card - 1) * (X.card + 1) + distMult X D ≤ X.card.choose 2 := by
  rw [← sum_distMult_eq_choose, ← add_sum_erase _ _ B.mem, add_comm]
  have eq : (distSet X).card - 1 = ((distSet X).erase D).card :=
    (card_erase_of_mem B.mem).symm
  rw [eq]
  apply Nat.add_le_add_left
  calc
    _ = ∑ _ ∈ (distSet X).erase D, (X.card + 1) := by simp
    _ ≤ _ := sum_le_sum fun d hd => B.frequent _ (mem_erase.mp hd).2 (mem_erase.mp hd).1

lemma double_budget :
    2 * (distSet X).card * (X.card + 1) + 2 * distMult X D ≤ X.card * (X.card + 1) + 2 := by
  have b := B.budget
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)] at b
  have hq := card_pos.mpr (show (distSet X).Nonempty from ⟨D, B.mem⟩)
  have hn := B.size
  have h₁ := congrArg (fun t => t * (X.card + 1)) (Nat.sub_add_cancel hq)
  have h₂ := congrArg (fun t => X.card * t) (Nat.sub_add_cancel (show 1 ≤ X.card by omega))
  dsimp at h₁ h₂
  nlinarith only [b, h₁, h₂]

lemma twice_palette : 2 * (distSet X).card ≤ X.card := by
  have h := distMult_pos_of_mem_distSet B.mem
  have b := B.double_budget
  by_contra! hlt
  have := Nat.mul_le_mul_right (X.card + 1) hlt
  nlinarith

lemma strict_palette (hm : 2 ≤ distMult X D) : 2 * (distSet X).card < X.card := by
  by_contra! h
  have := Nat.mul_le_mul_right (X.card + 1) h
  have b := B.double_budget
  omega

end Bad
end

-- Incidence
section
def shell (X : Finset Pt) (p : Pt) (d : ℝ) : Finset Pt :=
  X.filter (fun q => dist p q = d)

def active (X : Finset Pt) (d : ℝ) : Finset Pt :=
  X.filter fun p => ∃ q ∈ X, dist p q = d

variable {X Y : Finset Pt} {a b c : Pt} {d D s : ℝ}

@[simp] lemma mem_shell : b ∈ shell X a d ↔ b ∈ X ∧ dist a b = d := mem_filter
@[simp] lemma mem_active : a ∈ active X d ↔ a ∈ X ∧ ∃ b ∈ X, dist a b = d := mem_filter

lemma shell_sub : shell X a d ⊆ X := filter_subset _ _
lemma active_sub : active X d ⊆ X := filter_subset _ _

lemma ne_of_length (h : dist a b = d) (hd : 0 < d) : a ≠ b := dist_pos.mp (h.symm ▸ hd)

lemma active_support (ha : a ∈ active X d) : ∃ b ∈ active X d, dist a b = d := by
  obtain ⟨haX, b, hb, h⟩ := mem_active.mp ha
  exact ⟨b, mem_active.mpr ⟨hb, a, haX, (dist_comm _ _).trans h⟩, h⟩

lemma active_eq (X : Finset Pt) (d : ℝ) : distMult (active X d) d = distMult X d := by
  unfold distMult
  congr 1
  ext t
  simp only [mem_filter, mem_powersetCard]
  constructor
  · exact fun h => ⟨⟨h.1.1.trans active_sub, h.1.2⟩, h.2⟩
  · rintro ⟨⟨h, hc⟩, hd⟩
    refine ⟨⟨?_, hc⟩, hd⟩
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
    obtain ⟨ha,hb⟩ := insert_subset_iff.mp h
    replace hb := singleton_subset_iff.mp hb
    replace hd := (pairHasDist_pair_iff hab _).mp hd
    exact insert_subset_iff.mpr ⟨mem_active.mpr ⟨ha, b, hb, hd⟩,
      singleton_subset_iff.mpr (mem_active.mpr ⟨hb, a, ha, (dist_comm _ _).trans hd⟩)⟩

lemma mult_bound (hs : 0 < s) (h : ∀ a ∈ X, ∀ b ∈ X, dist a b ≤ s) :
    distMult X s ≤ (active X s).card := by
  rw [← active_eq]
  exact hopf_pannwitz_aux _ _ rfl s hs (fun _ ha _ hb => h _ (active_sub ha) _ (active_sub hb))

lemma mult_add (ha : a ∈ X) (hd : 0 < d) :
    distMult X d = distMult (X.erase a) d + (shell (X.erase a) a d).card := by
  have split : ((X.powersetCard 2).filter (PairHasDist d)) =
      (((X.erase a).powersetCard 2).filter (PairHasDist d)) ∪
      (shell (X.erase a) a d).image (fun b => ({a, b} : Finset Pt)) := by
    ext t
    simp only [mem_filter, mem_powersetCard, mem_union, mem_image, mem_shell]
    constructor
    · rintro ⟨⟨h, hc⟩, ht⟩
      by_cases hat : a ∈ t
      · right
        obtain ⟨b,c,hbc,rfl⟩ := card_eq_two.mp hc
        replace ht := (pairHasDist_pair_iff hbc _).mp ht
        simp only [mem_insert, mem_singleton] at hat
        rcases hat with rfl | rfl
        · exact ⟨c, ⟨mem_erase.mpr ⟨hbc.symm, h (mem_insert_of_mem (mem_singleton_self c))⟩,
            ht⟩, rfl⟩
        · exact ⟨b, ⟨mem_erase.mpr ⟨hbc, h (mem_insert_self b _)⟩, (dist_comm _ _).trans ht⟩,
            pair_comm _ _⟩
      · exact Or.inl ⟨⟨fun b hb => mem_erase.mpr ⟨fun e => hat (e ▸ hb), h hb⟩, hc⟩, ht⟩
    · rintro (⟨⟨h,hc⟩,ht⟩ | ⟨b, ⟨hb,hb'⟩, rfl⟩)
      · exact ⟨⟨h.trans (erase_subset _ _),hc⟩,ht⟩
      · have hn := ne_of_length hb' hd
        exact ⟨⟨insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr (mem_erase.mp hb).2⟩,
          card_pair hn⟩, (pairHasDist_pair_iff hn _).mpr hb'⟩
  have inj : Set.InjOn (fun b => ({a,b} : Finset Pt)) ↑(shell (X.erase a) a d) := by
    intro p hp q _ h
    change ({a,p} : Finset Pt) = {a,q} at h
    have ht : p ∈ ({a,q} : Finset Pt) := h ▸ mem_insert_of_mem (mem_singleton_self p)
    exact mem_singleton.mp ((mem_insert.mp ht).resolve_left
      (mem_erase.mp (shell_sub hp)).1)
  have hdis : Disjoint (((X.erase a).powersetCard 2).filter (PairHasDist d))
      ((shell (X.erase a) a d).image (fun b => ({a, b} : Finset Pt))) := by
    rw [disjoint_left]
    intro t ht ht'
    obtain ⟨b,_,rfl⟩ := mem_image.mp ht'
    exact notMem_erase a X ((mem_powersetCard.mp (mem_filter.mp ht).1).1 (mem_insert_self a {b}))
  unfold distMult
  rw [split, card_union_of_disjoint hdis, card_image_of_injOn inj]

lemma deg_three (hd : 0 < d) (h : X.card < distMult X d) :
    ∃ a ∈ X, 2 < (shell X a d).card := by
  by_contra! hdeg
  have he : 2 * distMult X d = ∑ a ∈ X, (shell X a d).card := two_mul_edgeCount_eq_sum_deg X d hd
  have hle := sum_le_sum (s := X) (g := fun _ => 2) hdeg
  simp only [sum_const, smul_eq_mul] at hle
  omega

lemma choose_three {α : Type*} {S : Finset α} (h : 2 < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have hc := card_erase_add_one hx
  obtain ⟨y,hy,z,hz,hyz⟩ := one_lt_card.mp (show 1 < (S.erase x).card by omega)
  obtain ⟨hyx,hy'⟩ := mem_erase.mp hy
  obtain ⟨hzx,hz'⟩ := mem_erase.mp hz
  exact ⟨x,hx,y,hy',z,hz',hyx.symm,hzx.symm,hyz⟩

/-- The second largest distance exists in any putative counterexample. -/
structure Top (X : Finset Pt) (D s : ℝ) : Prop extends Bad X D where
  runner : s ∈ distSet X
  gap : s < D
  cap : ∀ a ∈ X, ∀ b ∈ X, dist a b ≠ D → dist a b ≤ s

lemma Bad.top (B : Bad X D) : ∃ s, Top X D s := by
  have hne : ((distSet X).erase D).Nonempty := by
    by_contra h
    have he : distSet X = {D} := by
      ext d
      exact ⟨fun hd => mem_singleton.mpr (by
          by_contra hn
          exact h ⟨d, mem_erase.mpr ⟨hn,hd⟩⟩),
        fun hd => (mem_singleton.mp hd).symm ▸ B.mem⟩
    have b := sum_distMult_eq_choose X
    rw [he, sum_singleton, Nat.choose_two_right] at b
    have hle : distMult X D ≤ X.card := hopf_pannwitz_aux _ _ rfl D B.pos B.bound
    have cn := B.size
    have hm := Nat.mul_le_mul_left X.card (show 4 ≤ X.card - 1 by omega)
    omega
  let s := ((distSet X).erase D).max' hne
  have hs : s ∈ (distSet X).erase D := max'_mem _ _
  obtain ⟨hne', hd⟩ := mem_erase.mp hs
  refine ⟨s, B, hd, lt_of_le_of_ne (B.le hd) hne', ?_⟩
  intro a ha b hb h
  by_cases e : a = b
  · rw [e,dist_self]
    exact (pos_of_mem_distSet hd).le
  exact le_max' _ _ (mem_erase.mpr ⟨h, realize ha hb e⟩)

lemma Top.positive (T : Top X D s) : 0 < s := pos_of_mem_distSet T.runner
lemma Top.many (T : Top X D s) : X.card + 1 ≤ distMult X s :=
  T.frequent _ T.runner T.gap.ne
end

-- Geometry
section
/-- Rectangular coordinates scaled by the length of the chosen base. -/
def along (x y z : Pt) : ℝ := inner ℝ (y - x) (z - x)
def turn (x y z : Pt) : ℝ := det2 (y - x) (z - x)

variable {x y p q z : Pt} {s r e : ℝ}

lemma along_eq (x y z : Pt) :
    2 * along x y z = dist x y ^ 2 + dist x z ^ 2 - dist y z ^ 2 := by
  simp only [along, inner_pt, PiLp.sub_apply, dist_sq_pt]
  ring

lemma turn_cycle (x y z : Pt) : turn x y z = turn y z x := by
  simp only [turn, det2, PiLp.sub_apply]
  ring

lemma turn_swap (x y z : Pt) : turn x y z = -turn x z y := by
  simp only [turn, det2]
  ring

lemma turn_rev (x y z : Pt) : turn x y z = -turn y x z := by
  rw [turn_cycle, turn_swap]

lemma along_rev (x y z : Pt) : along y x z = dist x y ^ 2 - along x y z := by
  linarith only [along_eq x y z, along_eq y x z, congrArg (fun v : ℝ => v ^ 2) (dist_comm x y)]

lemma coords (x y z : Pt) :
    along x y z ^ 2 + turn x y z ^ 2 = dist x y ^ 2 * dist x z ^ 2 := by
  rw [add_comm, turn, along, lagrange2, ← dist_eq_norm, ← dist_eq_norm,
    dist_comm y x, dist_comm z x]

lemma coords_dist (x y p q : Pt) :
    (along x y p - along x y q) ^ 2 + (turn x y p - turn x y q) ^ 2 =
      dist x y ^ 2 * dist p q ^ 2 := by
  simp only [along, inner_pt, turn, det2, PiLp.sub_apply, dist_sq_pt]
  ring

lemma oriented_coords (he : e ^ 2 = 1) (x y p : Pt) :
    along x y p ^ 2 + (e * turn x y p) ^ 2 = dist x y ^ 2 * dist x p ^ 2 := by
  rw [mul_pow, he, one_mul, coords]

lemma oriented_dist (he : e ^ 2 = 1) (x y p q : Pt) :
    (along x y p - along x y q) ^ 2 + (e * turn x y p - e * turn x y q) ^ 2 =
      dist x y ^ 2 * dist p q ^ 2 := by
  rw [← mul_sub, mul_pow, he, one_mul, coords_dist]

lemma coord_inj (hxy : x ≠ y) (hp : along x y p = along x y q)
    (ht : turn x y p = turn x y q) : p = q := by
  have h := coords_dist x y p q
  rw [hp, ht, sub_self, sub_self] at h
  have h' : dist x y ^ 2 * dist p q ^ 2 = 0 := by linarith
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp h').resolve_left (pow_ne_zero _ (dist_pos.mpr hxy).ne')))

lemma eq_of_radii_on_side (hxy : x ≠ y) (hx : dist x p = dist x q)
    (hy : dist y p = dist y q) (ht : 0 ≤ turn x y p * turn x y q) : p = q := by
  have he : along x y p = along x y q := by
    have ha := along_eq x y p
    rw [hx, hy] at ha
    linarith only [ha, along_eq x y q]
  apply coord_inj hxy he
  have h := coords x y p
  rw [he, hx] at h
  have hh : turn x y p ^ 2 = turn x y q ^ 2 := by linarith only [h, coords x y q]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h' | h'
  · exact h'
  · rw [h'] at ht ⊢
    have : turn x y q = 0 := by
      apply sq_eq_zero_iff.mp
      nlinarith
    rw [this, neg_zero]

lemma inside_along (h : dist y z ≤ dist x y) : 0 ≤ along x y z := by
  nlinarith only [along_eq x y z, sq_nonneg (dist x z),
    sq_le_sq₀ dist_nonneg dist_nonneg |>.mpr h]

lemma strict_along (h : dist y z ≤ dist x y) (hx : x ≠ z) : 0 < along x y z := by
  nlinarith only [along_eq x y z, sq_pos_of_pos (dist_pos.mpr hx),
    sq_le_sq₀ dist_nonneg dist_nonneg |>.mpr h]

lemma inside_along_right (h : dist x z ≤ dist x y) : along x y z ≤ dist x y ^ 2 := by
  rw [dist_comm x y] at h
  linarith only [along_rev x y z, inside_along h]

lemma strict_along_right (h : dist x z ≤ dist x y) (hy : y ≠ z) :
    along x y z < dist x y ^ 2 := by
  rw [dist_comm x y] at h
  linarith only [along_rev x y z, strict_along h hy]

lemma lens_half (he : e ^ 2 = 1) (_hxy : x ≠ y)
    (hxp : dist x p ≤ dist x y) (hyp : dist y p ≤ dist x y)
    (hxq : dist x q ≤ dist x y) (hyq : dist y q ≤ dist x y)
    (hp : 0 ≤ e * turn x y p) (hq : e * turn x y p ≤ e * turn x y q)
    (h : dist x y ≤ dist p q) : p = x ∨ p = y := by
  by_contra! hne
  have h₁ := strict_along hyp hne.1.symm
  have h₂ := strict_along_right hxp hne.2.symm
  have a := oriented_coords he x y q
  have b := oriented_dist he x y p q
  have b' := mul_le_mul_of_nonneg_left ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr h)
    (sq_nonneg (dist x y))
  have h₃ : (e * turn x y p - e * turn x y q) ^ 2 ≤ (e * turn x y q) ^ 2 := by
    nlinarith only [mul_nonneg hp (sub_nonneg.mpr hq), sq_nonneg (e * turn x y p)]
  rcases le_total (along x y p) (along x y q) with k | k
  · have hq' := mul_le_mul_of_nonneg_left ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr hxq)
      (sq_nonneg (dist x y))
    nlinarith only [a, b, b', hq', h₃, sq_pos_of_pos h₁, mul_nonneg h₁.le (sub_nonneg.mpr k)]
  · have ha := oriented_coords he y x q
    rw [turn_rev, mul_neg, neg_sq, along_rev, dist_comm y x] at ha
    have hq' := mul_le_mul_of_nonneg_left ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr hyq)
      (sq_nonneg (dist x y))
    nlinarith only [ha, b, b', hq', h₃, sq_pos_of_pos (sub_pos.mpr h₂),
      mul_nonneg (sub_nonneg.mpr h₂.le) (sub_nonneg.mpr k)]

lemma side_opposite (he : e ^ 2 = 1) (hxy : x ≠ y)
    (hxp : dist x p ≤ dist x y) (hyp : dist y p ≤ dist x y)
    (hxq : dist x q ≤ dist x y) (hyq : dist y q ≤ dist x y)
    (hp : 0 ≤ e * turn x y p) (hq : 0 ≤ e * turn x y q)
    (h : dist x y ≤ dist p q) : p = x ∨ p = y ∨ q = x ∨ q = y := by
  rcases le_total (e * turn x y p) (e * turn x y q) with k | k
  · exact (lens_half he hxy hxp hyp hxq hyq hp k h).imp_right Or.inl
  · rw [dist_comm p q] at h
    exact Or.inr (Or.inr (lens_half he hxy hxq hyq hxp hyp hq k h))
end

section
variable {X Y : Finset Pt} {a b x y z : Pt} {r s D : ℝ}
-- Arc
section
lemma norm_dir (hr : 0 < r) (hx : dist a x = r) :
    ‖r⁻¹ • (x - a)‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, ← dist_eq_norm, dist_comm,
    hx, inv_mul_cancel₀ hr.ne']

lemma close_dir (hr : 0 < r) (a : Pt) (hxy : dist x y ≤ r) :
    ‖r⁻¹ • (x - a) - r⁻¹ • (y - a)‖ ≤ 1 := by
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hr).le, ← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left hxy (inv_pos.mpr hr).le).trans_eq (inv_mul_cancel₀ hr.ne')

lemma norm_expand (u v : Pt) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * inner ℝ u v := by
  simp only [norm_sq_pt, inner_pt, PiLp.sub_apply]
  ring

lemma arc_dot (hr : 0 < r) (hx : dist a x = r) (hy : dist a y = r) (hxy : dist x y ≤ r) :
    (1/2 : ℝ) ≤ inner ℝ (r⁻¹ • (x-a)) (r⁻¹ • (y-a)) := by
  have h := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mpr (close_dir hr a hxy)
  rw [norm_expand, norm_dir hr hx, norm_dir hr hy] at h
  linarith

/-- An interior point of a short arc cannot be farthest from another center. -/
lemma arc_not_tight (hr : 0 < r) (hx : dist a x = r) (hy : dist a y = r)
    (hz : dist a z = r) (hab : b ≠ a)
    (hbx : dist b x ≤ dist b z) (hby : dist b y ≤ dist b z)
    (hbz : dist b z ≤ r)
    (hm : ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ 1 < α + β ∧
      r⁻¹ • (z-a) = α • (r⁻¹ • (x-a)) + β • (r⁻¹ • (y-a))) : False := by
  obtain ⟨α, β, hα, hβ, hsum, hcomb⟩ := hm
  have dinv := inv_ne_zero hr.ne'
  have hcomb' : z-a = α • (x-a) + β • (y-a) := by
    apply smul_right_injective Pt dinv
    dsimp only
    rw [smul_add, smul_comm r⁻¹ α, smul_comm r⁻¹ β]
    exact hcomb
  have hit : along a b z = α * along a b x + β * along a b y := by
    unfold along
    rw [hcomb', inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hz' := along_eq a b z
  have hx' := along_eq a b x
  have hy' := along_eq a b y
  rw [hz] at hz'
  rw [hx] at hx'
  rw [hy] at hy'
  have hp : 0 < along a b z := by
    nlinarith only [hz', sq_pos_of_pos (dist_pos.mpr hab.symm),
      (sq_le_sq₀ dist_nonneg hr.le).mpr hbz]
  have hl : along a b z ≤ along a b x := by
    linarith only [hx', hz', (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hbx]
  have hk : along a b z ≤ along a b y := by
    linarith only [hy', hz', (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hby]
  nlinarith only [hit, mul_lt_mul_of_pos_right hsum hp, mul_le_mul_of_nonneg_left hl hα.le,
    mul_le_mul_of_nonneg_left hk hβ.le]

lemma dir_ne (hr : 0 < r) (a : Pt) (h : x ≠ y) :
    r⁻¹ • (x-a) ≠ r⁻¹ • (y-a) := by
  intro e
  have h' : x - a = y - a := smul_right_injective Pt (inv_ne_zero hr.ne') e
  exact h (sub_left_inj.mp h')

/-- At most two points on an arc can be reached from other centers. -/
lemma arc_bound (hr : 0 < r) (a : Pt)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ r)
    (hs : ∀ z ∈ X, dist a z = r)
    (ht : ∀ z ∈ X, ∃ b, b ≠ a ∧ dist b z ≤ r ∧ ∀ x ∈ X, dist b x ≤ dist b z) :
    X.card ≤ 2 := by
  by_contra! h
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := choose_three h
  have kill (u v w : Pt) (hu : u ∈ X) (hv : v ∈ X) (hw : w ∈ X)
      (hm : ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ 1 < α + β ∧
        r⁻¹ • (w-a) = α • (r⁻¹ • (u-a)) + β • (r⁻¹ • (v-a))) : False := by
    obtain ⟨b,hb,hbw,hc⟩ := ht w hw
    exact arc_not_tight hr (hs u hu) (hs v hv) (hs w hw) hb (hc u hu) (hc v hv) hbw hm
  rcases unit_cone_middle_vector (norm_dir hr (hs _ hx)) (norm_dir hr (hs _ hy))
      (norm_dir hr (hs _ hz)) (dir_ne hr a hxy) (dir_ne hr a hxz) (dir_ne hr a hyz)
      (arc_dot hr (hs _ hx) (hs _ hy) (hdiam _ hx _ hy))
      (arc_dot hr (hs _ hx) (hs _ hz) (hdiam _ hx _ hz))
      (arc_dot hr (hs _ hy) (hs _ hz) (hdiam _ hy _ hz)) with h | h | h
  · exact kill x y z hx hy hz h
  · exact kill y z x hy hz hx h
  · exact kill z x y hz hx hy h

lemma active_shell_bound (hs : 0 < s) (hr : s ≤ r)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ s) (ha : a ∉ X) :
    (shell (active X s) a r).card ≤ 2 := by
  apply arc_bound (hs.trans_le hr) a
  · exact fun _ hx _ hy => (hdiam _ (active_sub (shell_sub hx)) _
      (active_sub (shell_sub hy))).trans hr
  · exact fun _ hz => (mem_shell.mp hz).2
  intro z hz
  obtain ⟨_,b,hb,hbz⟩ := mem_active.mp (shell_sub hz)
  rw [dist_comm] at hbz
  refine ⟨b, fun e => ha (e ▸ hb), hbz.le.trans hr, fun x hx => ?_⟩
  rw [hbz]
  exact hdiam _ hb _ (active_sub (shell_sub hx))

lemma circles_bound (hab : a ≠ b)
    (hx : ∀ x ∈ X, dist a x = r) (hy : ∀ x ∈ X, dist b x = s) : X.card ≤ 2 := by
  by_contra! h
  obtain ⟨p,hp,q,hq,u,hu,hpq,hpu,hqu⟩ := choose_three h
  have opp (v w : Pt) (hv : v ∈ X) (hw : w ∈ X) (hne : v ≠ w) :
      turn a b v * turn a b w < 0 :=
    lt_of_not_ge fun h => hne (eq_of_radii_on_side hab ((hx _ hv).trans (hx _ hw).symm)
      ((hy _ hv).trans (hy _ hw).symm) h)
  have hl := mul_pos_of_neg_of_neg (opp p q hp hq hpq) (opp p u hp hu hpu)
  nlinarith only [hl, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (turn a b p))
      (opp q u hq hu hqu).le]
end
end

-- Hub
section
/-- All diameters are incident with the specified point. -/
structure Hub (X : Finset Pt) (D s : ℝ) (p : Pt) : Prop extends Top X D s where
  pin : p ∈ X
  inner : ∀ a ∈ X.erase p, ∀ b ∈ X.erase p, dist a b ≤ s

/-- Two specified points are the only possible diameter endpoints. -/
structure Single (X : Finset Pt) (D s : ℝ) (p q : Pt) : Prop extends Top X D s where
  left : p ∈ X
  right : q ∈ X
  long : dist p q = D
  only : ∀ a ∈ X, ∀ b ∈ X, dist a b = D → (a = p ∧ b = q) ∨ (a = q ∧ b = p)

variable {X Y : Finset Pt} {a b p q : Pt} {D s : ℝ}

namespace Hub
variable (H : Hub X D s p)
include H

lemma tight :
    (shell (active (X.erase p) s) p s).card = 2 ∧
      ∀ a ∈ X.erase p, a ∈ active (X.erase p) s ∨ dist p a = s := by
  let Y := X.erase p
  let R := active Y s
  let P := shell Y p s
  have hsub : R ⊆ Y := active_sub
  have hp : P ⊆ Y := shell_sub
  have hcard : Y.card + 1 = X.card := card_erase_add_one H.pin
  have hupper : distMult Y s ≤ R.card := mult_bound H.positive H.inner
  have hi : R ∩ P = shell R p s := by
    ext a
    simp only [P, mem_inter, mem_shell]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hsub h.1,h.2⟩⟩
  have hu : R ∪ P ⊆ Y := union_subset hsub hp
  have hs : (shell R p s).card ≤ 2 := active_shell_bound H.positive le_rfl H.inner
      (notMem_erase _ _)
  have hcap := card_le_card hu
  have he := card_union_add_card_inter R P
  rw [hi] at he
  have hm : X.card + 1 ≤ distMult Y s + P.card :=
    H.many.trans_eq (mult_add H.pin H.positive)
  have hall : R ∪ P = Y := eq_of_subset_of_card_le hu (by omega)
  change (shell R p s).card = 2 ∧ ∀ a ∈ Y, a ∈ R ∨ dist p a = s
  refine ⟨by omega, fun a ha => ?_⟩
  exact (mem_union.mp (show a ∈ R ∪ P by rwa [hall])).imp_right fun h => (mem_shell.mp h).2

lemma reached (ha : a ∈ X.erase p) : ∃ b ∈ X, dist a b = s := by
  rcases H.tight.2 _ ha with h | h
  · obtain ⟨_,b,hb,hb'⟩ := mem_active.mp h
    exact ⟨b, (mem_erase.mp hb).2, hb'⟩
  · exact ⟨p,H.pin,(dist_comm _ _).trans h⟩

/-- This eliminates arbitrary stars with three or more leaves, at every size. -/
theorem at_most_two : (shell X p D).card ≤ 2 := by
  have sub : shell X p D ⊆ shell (active (X.erase p) s) p D := by
    intro a ha
    obtain ⟨haX,haD⟩ := mem_shell.mp ha
    have ha' : a ∈ X.erase p := mem_erase.mpr ⟨(ne_of_length haD H.pos).symm,haX⟩
    exact mem_shell.mpr ⟨(H.tight.2 _ ha').resolve_right (fun h => H.gap.ne (h.symm.trans haD)),haD⟩
  exact (card_le_card sub).trans (active_shell_bound H.positive H.gap.le H.inner
    (notMem_erase _ _))

end Hub

def core (X : Finset Pt) (p q : Pt) := (X.erase p).erase q

@[simp] lemma mem_core : a ∈ core X p q ↔ a ∈ X ∧ a ≠ p ∧ a ≠ q := by
  simp only [core, mem_erase]
  tauto

lemma core_sub : core X p q ⊆ X := fun _ h => (mem_core.mp h).1

lemma core_comm (X : Finset Pt) (p q : Pt) : core X p q = core X q p := by
  ext x
  simp only [mem_core, and_comm (a := x ≠ p)]

namespace Single

variable (H : Single X D s p q)
include H

lemma flip : Single X D s q p := by
  refine ⟨H.toTop, H.right, H.left, (dist_comm _ _).trans H.long, ?_⟩
  exact fun a ha b hb h => (H.only a ha b hb h).symm

lemma distinct : p ≠ q := ne_of_length H.long H.pos

lemma card : (core X p q).card + 2 = X.card := by
  have hq : q ∈ X.erase p := mem_erase.mpr ⟨H.distinct.symm,H.right⟩
  unfold core
  have := card_erase_add_one hq
  have := card_erase_add_one H.left
  omega

lemma hub : Hub X D s p := by
  refine ⟨H.toTop, H.left, ?_⟩
  intro a ha b hb
  obtain ⟨hna,haX⟩ := mem_erase.mp ha
  obtain ⟨hnb,hbX⟩ := mem_erase.mp hb
  apply H.cap _ haX _ hbX
  intro h
  exact (H.only _ haX _ hbX h).elim (fun hz => hna hz.1) (fun hz => hnb hz.2)

lemma limit (ha : a ∈ core X p q) (hb : b ∈ X) : dist a b ≤ s := by
  obtain ⟨haX, hap, haq⟩ := mem_core.mp ha
  apply H.cap _ haX _ hb
  intro h
  exact (H.only _ haX _ hb h).elim (fun hz => hap hz.1) (fun hz => haq hz.1)

lemma support (ha : a ∈ core X p q) : ∃ b ∈ X, dist a b = s :=
  H.hub.reached (erase_subset _ _ ha)

lemma two_pins :
    ∃ a ∈ core X p q, ∃ b ∈ core X p q, a ≠ b ∧ dist p a = s ∧ dist p b = s ∧
      a ∈ active (X.erase p) s ∧ b ∈ active (X.erase p) s := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp
    (show 1 < (shell (active (X.erase p) s) p s).card by rw [H.hub.tight.1]; decide)
  obtain ⟨ha',hd⟩ := mem_shell.mp ha
  obtain ⟨hb',he⟩ := mem_shell.mp hb
  refine ⟨a,mem_erase.mpr ⟨?_,active_sub ha'⟩,b,mem_erase.mpr ⟨?_,active_sub hb'⟩,
    hab,hd,he,ha',hb'⟩
  · rintro rfl
    exact H.gap.ne (hd.symm.trans H.long)
  · rintro rfl
    exact H.gap.ne (he.symm.trans H.long)

end Single
end

-- Caps
section
/-- A common disk intersection with a segment of length equal to the disk radius.
The set W consists of supported points in the intersection. -/
structure Lens (X W : Finset Pt) (s : ℝ) (x y : Pt) : Prop where
  positive : 0 < s
  sub : W ⊆ X
  left : x ∈ W
  right : y ∈ W
  base : dist x y = s
  bound : ∀ a ∈ W, ∀ b ∈ X, dist a b ≤ s
  support : ∀ a ∈ W, ∃ b ∈ X, dist a b = s

structure Leaf (X W : Finset Pt) (s : ℝ) (x y : Pt) : Prop extends Lens X W s x y where
  unique : ∀ z ∈ W, dist x z = s → z = y

def bank (W : Finset Pt) (x y : Pt) (e : ℝ) : Finset Pt :=
  W.filter fun p => 0 < e * turn x y p

variable {X W : Finset Pt} {s e : ℝ} {x y p q z a b : Pt}

@[simp] lemma mem_bank :
    p ∈ bank W x y e ↔ p ∈ W ∧ 0 < e * turn x y p := mem_filter

lemma bank_sub : bank W x y e ⊆ W := filter_subset _ _

@[simp] lemma turn_first (x y : Pt) : turn x y x = 0 := by simp [turn, det2]
@[simp] lemma turn_last (x y : Pt) : turn x y y = 0 := by rw [turn_rev,turn_first,neg_zero]
@[simp] lemma along_first (x y : Pt) : along x y x = 0 := by simp [along]
@[simp] lemma along_last (x y : Pt) : along x y y = dist x y ^ 2 := by
  have h := along_rev x y y
  rw [along_first] at h
  linarith

lemma bank_ne_left (h : p ∈ bank W x y e) : p ≠ x := by
  rintro rfl
  simp at h

lemma bank_ne_right (h : p ∈ bank W x y e) : p ≠ y := by
  rintro rfl
  simp at h

lemma sign_neg (h : e ^ 2 = 1) : (-e)^2 = 1 := by rwa [neg_sq]

namespace Lens

variable (L : Lens X W s x y)
include L

lemma ne : x ≠ y := ne_of_length L.base L.positive
lemma flip : Lens X W s y x :=
  ⟨L.positive,L.sub,L.right,L.left,(dist_comm _ _).trans L.base,L.bound,L.support⟩

lemma left_le (hp : p ∈ X) : dist x p ≤ dist x y := (L.bound _ L.left _ hp).trans_eq L.base.symm
lemma right_le (hp : p ∈ X) : dist y p ≤ dist x y := (L.bound _ L.right _ hp).trans_eq L.base.symm

lemma cut_aux (he : e^2 = 1)
    (hp : p ∈ X) (hq : q ∈ X) (hpx : p ≠ x) (hpy : p ≠ y) (hqx : q ≠ x) (hqy : q ≠ y)
    (h : s ≤ dist p q) (h₁ : 0 ≤ e * turn x y p) : e * turn x y q < 0 := by
  by_contra! h₂
  exact (side_opposite he L.ne (L.left_le hp) (L.right_le hp) (L.left_le hq) (L.right_le hq)
    h₁ h₂ (L.base.le.trans h)).elim hpx fun r => r.elim hpy fun r => r.elim hqx hqy

lemma cut (he : e^2 = 1)
    (hp : p ∈ X) (hq : q ∈ X) (hpx : p ≠ x) (hpy : p ≠ y) (hqx : q ≠ x) (hqy : q ≠ y)
    (h : s ≤ dist p q) :
    (0 < e * turn x y p ∧ e * turn x y q < 0) ∨
    (e * turn x y p < 0 ∧ 0 < e * turn x y q) := by
  have h₁ := L.cut_aux he hp hq hpx hpy hqx hqy h
  have h₂ := L.cut_aux (sign_neg he) hp hq hpx hpy hqx hqy h
  simp only [neg_mul, neg_lt_zero, neg_nonneg] at h₂
  rcases lt_trichotomy 0 (e * turn x y p) with l | l | l
  · exact Or.inl ⟨l,h₁ l.le⟩
  · exact ((h₁ l.le).not_ge (h₂ l.ge).le).elim
  · exact Or.inr ⟨l,h₂ l.le⟩

lemma support_sign (he : e ^ 2 = 1) (hp : p ∈ bank W x y e) (hc : a ∈ X)
    (h : dist p a = s) : e * turn x y a ≤ 0 := by
  by_cases hax : a = x
  · simp [hax]
  by_cases hay : a = y
  · simp [hay]
  exact (L.cut_aux he (L.sub (bank_sub hp)) hc (bank_ne_left hp) (bank_ne_right hp)
    hax hay h.ge (mem_bank.mp hp).2.le).le

lemma off (he : e ^ 2 = 1) (hp : p ∈ W) (hpx : p ≠ x) (hpy : p ≠ y) :
    e * turn x y p ≠ 0 := by
  intro h
  obtain ⟨a,ha,heq⟩ := L.support _ hp
  rcases le_total 0 (e * turn x y a) with k | k
  · exact (lens_half he L.ne (L.left_le (L.sub hp)) (L.right_le (L.sub hp))
      (L.left_le ha) (L.right_le ha) h.ge (h.le.trans k)
      (L.base.trans heq.symm).le).elim hpx hpy
  · have h' : -e * turn x y p = 0 := by rw [neg_mul, h, neg_zero]
    have k' : 0 ≤ -e * turn x y a := by rwa [neg_mul, neg_nonneg]
    exact (lens_half (sign_neg he) L.ne (L.left_le (L.sub hp)) (L.right_le (L.sub hp))
      (L.left_le ha) (L.right_le ha) h'.ge (h'.le.trans k')
      (L.base.trans heq.symm).le).elim hpx hpy

lemma partition (he : e ^ 2 = 1) :
    (bank W x y e).card + (bank W x y (-e)).card + 2 = W.card := by
  have h : bank W x y e ∪ bank W x y (-e) = (W.erase x).erase y := by
    ext p
    simp only [mem_union,mem_bank,neg_mul,neg_pos,mem_erase]
    constructor
    · intro h
      have k : e * turn x y p ≠ 0 := h.elim (fun t => t.2.ne') (fun t => t.2.ne)
      exact ⟨fun hy => k (by simp [hy]),fun hx => k (by simp [hx]),h.elim And.left And.left⟩
    · rintro ⟨hpy,hpx,hp⟩
      exact (L.off he hp hpx hpy).lt_or_gt.elim
        (fun k => Or.inr ⟨hp,k⟩) (fun k => Or.inl ⟨hp,k⟩)
  have hd : Disjoint (bank W x y e) (bank W x y (-e)) := by
    rw [disjoint_left]
    intro p hp hp'
    have h₁ := (mem_bank.mp hp).2
    have h₂ := (mem_bank.mp hp').2
    rw [neg_mul] at h₂
    linarith
  rw [← card_union_of_disjoint hd,h]
  have := card_erase_add_one L.left
  have := card_erase_add_one (show y ∈ W.erase x from mem_erase.mpr ⟨L.ne.symm,L.right⟩)
  omega

end Lens
end

-- Chain
section
/-- A finite chain supported by disks with centers below the horizontal axis.
Coordinates in this frame scale squared distances by k. -/
structure Arch (C : Finset Pt) (f g : Pt → ℝ) (k s : ℝ) : Prop where
  positive : 0 < k
  metric : ∀ a b, (f a - f b)^2 + (g a - g b)^2 = k * dist a b ^ 2
  span : ∀ a ∈ C, 0 ≤ f a ∧ f a < k ∧ 0 ≤ g a
  support : ∀ a ∈ C, ∃ u, 0 < f u ∧ f u ≤ k ∧ g u ≤ 0 ∧ dist a u = s ∧
    (0 - f u)^2 + (0 - g u)^2 ≤ k * s^2 ∧
    (k - f u)^2 + (0 - g u)^2 ≤ k * s^2 ∧
    ∀ z ∈ C, dist z u ≤ s

variable {X W C : Finset Pt} {k s e : ℝ} {x y a b c u v p q z : Pt} {f g : Pt → ℝ}

def chain (W : Finset Pt) (x y : Pt) (e : ℝ) := insert x (bank W x y e)

@[simp] lemma mem_chain : p ∈ chain W x y e ↔ p = x ∨ p ∈ bank W x y e := mem_insert

lemma Leaf.chain_sub (L : Leaf X W s x y) (e : ℝ) : chain W x y e ⊆ W :=
  insert_subset_iff.mpr ⟨L.left,bank_sub⟩

lemma Leaf.arch (L : Leaf X W s x y) (he : e^2 = 1) :
    Arch (chain W x y e) (along x y) (fun p => e * turn x y p) (dist x y ^ 2) s := by
  have hk := sq_pos_of_pos (dist_pos.mpr L.ne)
  have anch (u : Pt) (hu : u ∈ X) (v : Pt) (hv : v ∈ W) :=
    (oriented_dist he x y v u).le.trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ dist_nonneg L.positive.le).mpr (L.bound _ hv _ hu)) hk.le)
  refine ⟨hk, oriented_dist he x y, ?_, ?_⟩
  · intro p hp
    rcases mem_chain.mp hp with rfl | hp
    · simpa using hk
    · have h := L.sub (bank_sub hp)
      exact ⟨inside_along (L.right_le h), strict_along_right (L.left_le h)
        (bank_ne_right hp).symm, (mem_bank.mp hp).2.le⟩
  · intro p hp
    rcases mem_chain.mp hp with rfl | hp
    · refine ⟨y, by simpa using hk, by simp, by simp, L.base,
        by simpa using anch y (L.sub L.right) p L.left,
        by simpa using anch y (L.sub L.right) y L.right, ?_⟩
      exact fun z hz => L.bound _ (L.chain_sub e hz) _ (L.sub L.right)
    obtain ⟨u,hu,hu'⟩ := L.support _ (bank_sub hp)
    have hxu : x ≠ u := by
      rintro rfl
      exact bank_ne_right hp (L.unique _ (bank_sub hp) ((dist_comm _ _).trans hu'))
    refine ⟨u, strict_along (L.right_le hu) hxu, inside_along_right (L.left_le hu),
      L.support_sign he hp hu hu', hu',
      by simpa using anch u hu x L.left, by simpa using anch u hu y L.right, ?_⟩
    exact fun z hz => L.bound _ (L.chain_sub e hz) _ hu

namespace Arch
variable (H : Arch C f g k s)
include H

lemma compare (a b c : Pt) (h : dist a c ≤ dist b c) :
    (f a - f c)^2 + (g a - g c)^2 ≤ (f b - f c)^2 + (g b - g c)^2 := by
  rw [H.metric, H.metric]
  exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr h) H.positive.le

lemma closer (a b c : Pt)
    (h : (f a - f c)^2 + (g a - g c)^2 < (f b - f c)^2 + (g b - g c)^2) :
    dist a c < dist b c := by
  exact lt_of_not_ge fun h' => h.not_ge (H.compare _ _ _ h')

lemma inj_aux (ha : a ∈ C) (hb : b ∈ C) (hf : f a = f b) : g a ≤ g b := by
  obtain ⟨u,_,_,hu,hs,_,_,ht⟩ := H.support _ hb
  have hh := H.compare _ _ _ ((ht _ ha).trans_eq hs.symm)
  rw [hf] at hh
  have hz := (H.span _ hb).2.2
  by_contra! h
  nlinarith only [hh, sq_pos_of_pos (sub_pos.mpr h),
    mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr (hu.trans hz))]

lemma inj : Set.InjOn f (C : Set Pt) := by
  intro a ha b hb h
  have he := le_antisymm (H.inj_aux ha hb h) (H.inj_aux hb ha h.symm)
  have hu := H.metric a b
  rw [h,he,sub_self,sub_self] at hu
  have h0 : k * dist a b ^ 2 = 0 := by linarith only [hu]
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left H.positive.ne'))

lemma no_dip (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hab : f a < f b)
    (hbc : f b < f c) : g a < g b ∨ g c < g b := by
  obtain ⟨u,_,_,hu,hs,_,_,ht⟩ := H.support _ hb
  have hz : g u ≤ g b := hu.trans (H.span _ hb).2.2
  by_contra! h
  rcases le_total (f u) (f b) with he | he
  · have he' := H.compare _ _ _ ((ht _ hc).trans_eq hs.symm)
    have hh := (sq_lt_sq₀ (sub_nonneg.mpr he) (sub_nonneg.mpr (he.trans hbc.le))).mpr
      (sub_lt_sub_right hbc (f u))
    have hg := (sq_le_sq₀ (sub_nonneg.mpr hz) (sub_nonneg.mpr (hz.trans h.2))).mpr
      (sub_le_sub_right h.2 (g u))
    linarith only [he',hh,hg]
  · have he' := H.compare _ _ _ ((ht _ ha).trans_eq hs.symm)
    have hh := (sq_lt_sq₀ (sub_nonneg.mpr he) (sub_nonneg.mpr (hab.le.trans he))).mpr
      (sub_lt_sub_left hab (f u))
    have hg := (sq_le_sq₀ (sub_nonneg.mpr hz) (sub_nonneg.mpr (hz.trans h.1))).mpr
      (sub_le_sub_right h.1 (g u))
    nlinarith only [he',hh,hg]

omit H in
lemma strict_above {a b c A B G u v : ℝ}
    (hab : a < b) (hbc : b < c) (hv : v ≤ B)
    (ha : (a-u)^2 + (A-v)^2 ≤ (b-u)^2 + (B-v)^2)
    (hc : (c-u)^2 + (G-v)^2 ≤ (b-u)^2 + (B-v)^2) :
    (c-b)*(B-A) + (b-a)*(B-G) > 0 := by
  by_contra! h
  have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv) h
  have hp := mul_pos (sub_pos.mpr hbc) (sq_pos_of_pos (sub_pos.mpr hab))
  have hq := mul_nonneg (sub_nonneg.mpr hab.le) (sq_nonneg (c-b))
  have hr := mul_nonneg (sub_nonneg.mpr hab.le) (sq_nonneg (B-G))
  have ht := mul_nonneg (sub_nonneg.mpr hbc.le) (sq_nonneg (B-A))
  nlinarith only [hh,hp,hq,hr,ht,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hbc.le),
    mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hab.le)]

omit H in
lemma grow_numeric {a b c A B G u v : ℝ}
    (hab : a < b) (hbc : b < c) (hgc : G < B)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : v ≤ 0) (hp : 0 < a ∨ 0 < u)
    (hh : a * B ≤ b * A)
    (hs : (b-u)^2 + (B-v)^2 ≤ (c-u)^2 + (G-v)^2) :
    (b-a)^2 + (B-A)^2 < (c-a)^2 + (G-A)^2 := by
  have h₀ : b^2 + B^2 + 2*(c-b)*u ≤ c^2 + G^2 := by
    nlinarith only [hs, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hgc.le) hv]
  have h₁ := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hab.le)
  have h₂ := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hgc.le)
  have hl : 0 < a * (c-b)^2 + (b-a)*(c-b)*u := by
    rcases hp with hp | hp
    · exact add_pos_of_pos_of_nonneg (mul_pos hp (sq_pos_of_pos (sub_pos.mpr hbc)))
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hbc.le)) hu)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (sq_nonneg _))
        (mul_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hbc)) hp)
  apply lt_of_mul_lt_mul_left _ (ha.trans hab.le)
  nlinarith only [h₁,h₂,hl,mul_nonneg ha (sq_nonneg (G-B)),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hbc.le)) hu]

lemma grow_right (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hab : f a < f b)
    (hbc : f b < f c) : dist a b < dist a c := by
  rw [dist_comm a b,dist_comm a c]
  apply H.closer
  rcases le_or_gt (g b) (g c) with h | h
  · have hga := (H.no_dip ha hb hc hab hbc).resolve_right h.not_gt
    have hf := (sq_lt_sq₀ (sub_nonneg.mpr hab.le) (sub_nonneg.mpr (hab.trans hbc).le)).mpr
      (sub_lt_sub_right hbc (f a))
    have hg := (sq_le_sq₀ (sub_nonneg.mpr hga.le) (sub_nonneg.mpr (hga.le.trans h))).mpr
      (sub_le_sub_right h (g a))
    linarith only [hf,hg]
  obtain ⟨u,hfu,_,hgu,hs,_,_,ht⟩ := H.support _ hc
  obtain ⟨hf,_,hg⟩ := H.span _ ha
  refine grow_numeric hab hbc h hf hfu.le hgu (Or.inr hfu) ?_
    (H.compare _ _ _ ((ht _ hb).trans_eq hs.symm))
  rcases hf.eq_or_lt with hx | hx
  · rw [← hx, zero_mul]
    exact mul_nonneg (hf.trans hab.le) hg
  obtain ⟨w,_,_,hw,hw',hw₀,_,hwc⟩ := H.support _ ha
  rw [← hw', ← H.metric] at hw₀
  have := strict_above hx hab (hw.trans hg) hw₀ (H.compare _ _ _ ((hwc _ hb).trans_eq hw'.symm))
  linarith only [this]

lemma grow_left (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hab : f a < f b)
    (hbc : f b < f c) : dist b c < dist a c := by
  apply H.closer
  rcases le_or_gt (g b) (g a) with h | h
  · have hgc := (H.no_dip ha hb hc hab hbc).resolve_left h.not_gt
    have hf := (sq_lt_sq₀ (sub_nonneg.mpr hbc.le) (sub_nonneg.mpr (hab.trans hbc).le)).mpr
      (sub_lt_sub_left hab (f c))
    have hg := (sq_le_sq₀ (sub_nonneg.mpr hgc.le) (sub_nonneg.mpr (hgc.le.trans h))).mpr
      (sub_le_sub_right h (g c))
    nlinarith only [hf,hg]
  obtain ⟨u,_,hfu,hgu,hs,_,_,ht⟩ := H.support _ ha
  obtain ⟨_,hf,hg⟩ := H.span _ hc
  obtain ⟨w,_,_,hw,hw',_,hw₀,hwc⟩ := H.support _ hc
  rw [← hw', ← H.metric] at hw₀
  have hm := strict_above hbc hf (hw.trans hg) (H.compare _ _ _ ((hwc _ hb).trans_eq hw'.symm)) hw₀
  have hh := H.compare _ _ _ ((ht _ hb).trans_eq hs.symm)
  have h' := grow_numeric (sub_lt_sub_left hbc k) (sub_lt_sub_left hab k) h
    (sub_nonneg.mpr hf.le) (sub_nonneg.mpr hfu) hgu (Or.inl (sub_pos.mpr hf))
    (A := g c) (by nlinarith only [hm]) (by nlinarith only [hh])
  nlinarith only [h']

end Arch
end

-- Balance
section
def smaller (X : Finset Pt) (D s : ℝ) := ((distSet X).erase D).erase s

variable {X C W : Finset Pt} {e s k D : ℝ} {a b c x y p q : Pt} {f g : Pt → ℝ}

@[simp] lemma mem_smaller {d : ℝ} :
    d ∈ smaller X D s ↔ d ≠ s ∧ d ≠ D ∧ d ∈ distSet X := by simp [smaller]

lemma Top.smaller_card (T : Top X D s) :
    (smaller X D s).card + 2 = (distSet X).card := by
  have hu := card_erase_add_one T.mem
  have hv := card_erase_add_one (mem_erase.mpr ⟨T.gap.ne,T.runner⟩)
  unfold smaller
  omega

lemma Top.below (T : Top X D s) {d : ℝ} (h : d ∈ smaller X D s) : d < s := by
  obtain ⟨hne, hD, hd⟩ := mem_smaller.mp h
  obtain ⟨a,ha,b,hb,_,rfl⟩ := (mem_distSet_iff X _).mp hd
  exact lt_of_le_of_ne (T.cap _ ha _ hb hD) hne

namespace Leaf
variable (L : Leaf X W s x y)
include L

lemma small (T : Top X D s) (ha : a ∈ W) (hax : a ≠ x) (hay : a ≠ y) :
    dist x a ∈ smaller X D s :=
  mem_smaller.mpr ⟨fun h => hay (L.unique _ ha h),
    ((L.bound _ L.left _ (L.sub ha)).trans_lt T.gap).ne, realize (L.sub L.left) (L.sub ha) hax.symm⟩

lemma bank_lt (he : e^2 = 1) (ha : a ∈ bank W x y e) (hb : b ∈ bank W x y e)
    (h : along x y a < along x y b) : dist x a < dist x b := by
  have H := L.arch he
  exact H.grow_right (mem_insert_self _ _) (mem_insert_of_mem ha) (mem_insert_of_mem hb)
    (by rw [along_first]; exact strict_along (L.right_le (L.sub (bank_sub ha))) (bank_ne_left ha).symm) h

lemma bank_inj (he : e^2 = 1) : Set.InjOn (dist x) ↑(bank W x y e) := by
  intro a ha b hb h
  rcases lt_trichotomy (along x y a) (along x y b) with l | l | l
  · exact ((L.bank_lt he ha hb l).ne h).elim
  · exact (L.arch he).inj (mem_insert_of_mem ha) (mem_insert_of_mem hb) l
  · exact ((L.bank_lt he hb ha l).ne h.symm).elim

lemma bank_palette (T : Top X D s) (e : ℝ) :
    (bank W x y e).image (dist x) ⊆ smaller X D s := by
  intro d hd
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
  exact L.small T (bank_sub ha) (bank_ne_left ha) (bank_ne_right ha)

lemma bank_count (T : Top X D s) (he : e^2 = 1) :
    (bank W x y e).card ≤ (smaller X D s).card := by
  have h := card_le_card (L.bank_palette T e)
  rwa [card_image_of_injOn (L.bank_inj he)] at h

lemma balance_of_card (T : Top X D s) (hw : 2 * (smaller X D s).card + 2 ≤ W.card)
    (he : e ^ 2 = 1) : (bank W x y e).card = (smaller X D s).card := by
  have := L.partition he
  have := L.bank_count T he
  have := L.bank_count T (sign_neg he)
  omega

lemma balance (T : Top X D s) (hw : W.card + 2 = X.card) (he : e^2 = 1) :
    (bank W x y e).card = (smaller X D s).card := by
  have := L.partition he
  have := L.bank_count T he
  have := L.bank_count T (sign_neg he)
  have := T.smaller_card
  have := T.twice_palette
  omega

lemma filled (T : Top X D s) (hw : W.card + 2 = X.card) (he : e^2 = 1) :
    (bank W x y e).image (dist x) = smaller X D s := by
  apply eq_of_subset_of_card_le (L.bank_palette T e)
  rw [card_image_of_injOn (L.bank_inj he), L.balance T hw he]

omit L in
lemma chain_card (e : ℝ) : (chain W x y e).card = (bank W x y e).card + 1 := by
  exact card_insert_of_notMem (by simp)

lemma chord (T : Top X D s) (he : e^2 = 1)
    (ha : a ∈ chain W x y e) (hb : b ∈ chain W x y e) (hab : a ≠ b) :
    dist a b ∈ smaller X D s := by
  have H := L.arch he
  have small' (p q : Pt) (hp : p ∈ chain W x y e) (hq : q ∈ chain W x y e)
      (h : along x y p < along x y q) : dist p q < s := by
    have hm : q ∈ bank W x y e := (mem_chain.mp hq).resolve_left (by
      rintro rfl
      have := (H.span _ hp).1
      rw [along_first] at h
      exact h.not_ge this)
    have hk := T.below (L.small T (bank_sub hm) (bank_ne_left hm) (bank_ne_right hm))
    rcases mem_chain.mp hp with rfl | hp
    · exact hk
    · exact (H.grow_left (mem_insert_self _ _) (mem_insert_of_mem hp) hq
        (by rw [along_first]; exact strict_along (L.right_le (L.sub (bank_sub hp))) (bank_ne_left hp).symm) h).trans hk
  have lt : dist a b < s := by
    rcases lt_trichotomy (along x y a) (along x y b) with l | l | l
    · exact small' a b ha hb l
    · exact (hab (H.inj ha hb l)).elim
    · rw [dist_comm]; exact small' b a hb ha l
  exact mem_smaller.mpr ⟨lt.ne,(lt.trans T.gap).ne,realize (L.sub (L.chain_sub e ha))
    (L.sub (L.chain_sub e hb)) hab⟩

end Leaf
end

section
variable {C : Finset Pt} {k s : ℝ} {a b c t u v : Pt} {f g : Pt → ℝ}
    {P : Finset ℝ}
-- Pivot
section
namespace Arch
variable (H : Arch C f g k s)
include H

/-- Instead of indexing vertices, put all chords starting at a into an increasing
list, followed by chords from the last point to vertices preceding a. -/
lemma pivot (hcard : C.card = P.card + 1)
    (hch : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → dist a b ∈ P)
    (ha : a ∈ C) (hc : c ∈ C) (hac : f a < f c)
    {d : ℝ} (hd : d ∈ P) (hlt : d < dist a c) :
    ∃ t ∈ C, f a < f t ∧ f t < f c ∧ dist a t = d := by
  obtain ⟨z,hz,hmax⟩ := exists_max_image C f ⟨a,ha⟩
  have haz := hac.trans_le (hmax _ hc)
  let F (t : Pt) := if f a < f t then dist a t else dist t z
  have cases' (t : Pt) (ht : t ∈ C.erase a) :
      (f a < f t ∧ F t = dist a t ∧ F t ≤ dist a z) ∨
      (f t < f a ∧ F t = dist t z ∧ dist a z < F t) := by
    obtain ⟨hne,htC⟩ := mem_erase.mp ht
    rcases lt_or_gt_of_ne (show f t ≠ f a from fun h => hne (H.inj htC ha h)) with h | h
    · right
      simp only [F, if_neg h.not_gt]
      exact ⟨h,trivial,H.grow_left htC ha hz h haz⟩
    left
    simp only [F,if_pos h]
    refine ⟨h,trivial,?_⟩
    rcases (hmax _ htC).eq_or_lt with h' | h'
    · rw [H.inj htC hz h']
    exact (H.grow_right ha htC hz h h').le
  have inj : Set.InjOn F ↑(C.erase a) := by
    intro u hu v hv he
    have huC := (mem_erase.mp hu).2
    have hvC := (mem_erase.mp hv).2
    rcases cases' _ hu with ⟨hu',hue,hul⟩ | ⟨hu',hue,hul⟩ <;>
      rcases cases' _ hv with ⟨hv',hve,hvl⟩ | ⟨hv',hve,hvl⟩
    · rw [hue,hve] at he
      rcases lt_trichotomy (f u) (f v) with h | h | h
      · exact ((H.grow_right ha huC hvC hu' h).ne he).elim
      · exact H.inj huC hvC h
      · exact ((H.grow_right ha hvC huC hv' h).ne he.symm).elim
    · exact (hvl.not_ge (he ▸ hul)).elim
    · exact (hul.not_ge (he.symm ▸ hvl)).elim
    · rw [hue,hve] at he
      rcases lt_trichotomy (f u) (f v) with h | h | h
      · exact ((H.grow_left huC hvC hz h (hv'.trans haz)).ne he.symm).elim
      · exact H.inj huC hvC h
      · exact ((H.grow_left hvC huC hz h (hu'.trans haz)).ne he).elim
  have sub : (C.erase a).image F ⊆ P := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
    obtain ⟨hne,htC⟩ := mem_erase.mp ht
    rcases cases' _ ht with ⟨_,he,_⟩ | ⟨h,he,_⟩
    · rw [he]; exact hch _ ha _ htC hne.symm
    rw [he]
    exact hch _ htC _ hz (fun eq => (h.trans haz).ne (congrArg f eq))
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injOn inj]
    have := card_erase_add_one ha
    omega)
  obtain ⟨t,ht,he⟩ := mem_image.mp (eq.symm ▸ hd : d ∈ (C.erase a).image F)
  have htC := (mem_erase.mp ht).2
  have hlt' : F t < F c := by rw [he, show F c = dist a c by simp [F,hac]]; exact hlt
  have hc' : F c ≤ dist a z := ((cases' c (mem_erase.mpr
    ⟨fun eq => hac.ne (congrArg f eq.symm),hc⟩)).resolve_right
      (fun t => hac.not_gt t.1)).2.2
  rcases cases' _ ht with ⟨ht',he',_⟩ | ⟨_,_,ht'⟩
  · refine ⟨t,htC,ht',?_,he'.symm.trans he⟩
    rw [← he,he'] at hlt
    rcases lt_trichotomy (f t) (f c) with h | h | h
    · exact h
    · rw [H.inj htC hc h] at hlt
      exact (lt_irrefl _ hlt).elim
    exact ((H.grow_right ha hc htC hac h).not_ge hlt.le).elim
  · exact (ht'.not_ge (hlt'.le.trans hc')).elim

lemma above (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hab : f a < f b)
    (hbc : f b < f c) :
    0 < (f c - f b) * (g b - g a) + (f b - f a) * (g b - g c) := by
  obtain ⟨u,_,_,hu,hs,_,_,ht⟩ := H.support _ hb
  exact strict_above hab hbc (hu.trans (H.span _ hb).2.2)
    (H.compare _ _ _ ((ht _ ha).trans_eq hs.symm))
    (H.compare _ _ _ ((ht _ hc).trans_eq hs.symm))

end Arch
end

-- Contact
section
namespace Arch

lemma meet_left {a b A B p q r t : ℝ}
    (hab : a < b) (hA : q ≤ A) (_hB : q ≤ B)
    (hpr : p ≤ r) (htq : t < q)
    (ha : (a-r)^2 + (A-t)^2 ≤ (a-p)^2 + (A-q)^2)
    (hb : (b-p)^2 + (B-q)^2 < (b-r)^2 + (B-t)^2)
    (hh : (b-p)^2 + (B-q)^2 ≤ (a-p)^2 + (A-q)^2) : False := by
  have hp : p < a := by
    by_contra! h
    nlinarith only [ha, sq_pos_of_pos (sub_pos.mpr htq),
      mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr htq.le),
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hpr), sq_nonneg (r-p)]
  have hba : B ≤ A := by
    by_contra! h
    nlinarith only [hh, sq_pos_of_pos (sub_pos.mpr h),
      mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr h.le),
      mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hab.le), sq_nonneg (b-a)]
  nlinarith only [ha, hb, mul_nonneg (sub_nonneg.mpr hpr) (sub_nonneg.mpr hab.le),
    mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr htq.le)]

variable (H : Arch C f g k s)
include H

/-- Contact with any one of the disks is an interval along the chain. -/
lemma interval (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hab : f a < f b)
    (hbc : f b < f c) (hv : g v ≤ 0)
    (hd : ∀ z ∈ C, dist z v ≤ s) (hva : dist a v = s) (hvc : dist c v = s) :
    dist b v = s := by
  by_contra he
  have hl := lt_of_le_of_ne (hd _ hb) he
  obtain ⟨u,_,_,_,hs,_,_,ht⟩ := H.support _ hb
  have comp (z : Pt) (hz : z ∈ C) (h : dist z v = s) :
      (f z - f u)^2 + (g z - g u)^2 ≤ (f z - f v)^2 + (g z - g v)^2 := by
    rw [H.metric,H.metric,h]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ dist_nonneg (dist_nonneg.trans hl.le)).mpr
      (ht _ hz)) H.positive.le
  have h₁ := comp _ ha hva
  have h₂ := comp _ hc hvc
  have h₃ : (f b - f v)^2 + (g b - g v)^2 < (f b - f u)^2 + (g b - g u)^2 := by
    rw [H.metric,H.metric,hs]
    exact mul_lt_mul_of_pos_left ((sq_lt_sq₀ dist_nonneg (dist_nonneg.trans hl.le)).mpr hl)
      H.positive
  have hgu : g u < g v := by
    by_contra! h
    have hm := H.above ha hb hc hab hbc
    have h₄ := mul_nonneg (sub_nonneg.mpr h) hm.le
    have hv₁ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hbc.le)
    have hv₂ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hab.le)
    have hv₃ := mul_lt_mul_of_pos_left h₃ (sub_pos.mpr (hab.trans hbc))
    nlinarith only [h₄,hv₁,hv₂,hv₃]
  rcases le_total (f v) (f u) with h | h
  · exact meet_left hab (hv.trans (H.span _ ha).2.2) (hv.trans (H.span _ hb).2.2)
      h hgu h₁ h₃ (H.compare _ _ _ (hl.le.trans_eq hva.symm))
  · have hc' := H.compare _ _ _ (hl.le.trans_eq hvc.symm)
    exact meet_left (neg_lt_neg hbc) (hv.trans (H.span _ hc).2.2) (hv.trans (H.span _ hb).2.2)
      (neg_le_neg h) hgu (by nlinarith only [h₂]) (by nlinarith only [h₃])
      (by nlinarith only [hc'])

/-- Among at least three contacts there is a triple of consecutive vertices. -/
lemma consecutive (hv : g v ≤ 0) (hd : ∀ z ∈ C, dist z v ≤ s)
    (h : 2 < (shell C v s).card) :
    ∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C, f a < f b ∧ f b < f c ∧
      dist a v = s ∧ dist b v = s ∧ dist c v = s ∧
      ∀ z ∈ C, f a < f z → f z < f c → z = b := by
  let R := shell C v s
  have hr : R.Nonempty := card_pos.mp (by change 0 < (shell C v s).card; omega)
  obtain ⟨u,hu,hl⟩ := exists_min_image R f hr
  obtain ⟨w,hw,hh⟩ := exists_max_image R f hr
  have hz : ((R.erase u).erase w).Nonempty := by
    apply card_pos.mp
    change 2 < R.card at h
    rw [card_erase_eq_ite, card_erase_of_mem hu]
    split <;> omega
  obtain ⟨b,hb⟩ := hz
  obtain ⟨hbw,hbu,hbr⟩ := show b ≠ w ∧ b ≠ u ∧ b ∈ R by simpa using hb
  have h₁ := lt_of_le_of_ne (hl _ hbr) fun e =>
    hbu (H.inj (shell_sub hbr) (shell_sub hu) e.symm)
  have h₂ := lt_of_le_of_ne (hh _ hbr) fun e =>
    hbw (H.inj (shell_sub hbr) (shell_sub hw) e)
  obtain ⟨a,ha,ha'⟩ := exists_max_image (C.filter (fun z => f z < f b)) f
    ⟨u, mem_filter.mpr ⟨shell_sub hu,h₁⟩⟩
  obtain ⟨c,hc,hc'⟩ := exists_min_image (C.filter (fun z => f b < f z)) f
    ⟨w, mem_filter.mpr ⟨shell_sub hw,h₂⟩⟩
  obtain ⟨haC,hab⟩ := mem_filter.mp ha
  obtain ⟨hcC,hbc⟩ := mem_filter.mp hc
  have tight (t : Pt) (ht : t ∈ R) : dist t v = s := (dist_comm _ _).trans (mem_shell.mp ht).2
  have hbC := shell_sub hbr
  refine ⟨a,haC,b,hbC,c,hcC,hab,hbc,?_,tight _ hbr,?_,?_⟩
  · rcases (ha' _ (mem_filter.mpr ⟨shell_sub hu,h₁⟩)).eq_or_lt with he | hlt
    · rw [← H.inj (shell_sub hu) haC he]
      exact tight _ hu
    exact H.interval (shell_sub hu) haC hbC hlt hab hv hd (tight _ hu) (tight _ hbr)
  · rcases (hc' _ (mem_filter.mpr ⟨shell_sub hw,h₂⟩)).eq_or_lt with he | hlt
    · rw [H.inj hcC (shell_sub hw) he]
      exact tight _ hw
    exact H.interval hbC hcC (shell_sub hw) hbc hlt hv hd (tight _ hbr) (tight _ hw)
  · intro z hz haz hzc
    rcases lt_trichotomy (f z) (f b) with k | k | k
    · exact (haz.not_ge (ha' _ (mem_filter.mpr ⟨hz,k⟩))).elim
    · exact H.inj hz hbC k
    · exact (hzc.not_ge (hc' _ (mem_filter.mpr ⟨hz,k⟩))).elim

end Arch
end
end

section
variable {X : Finset Pt} {a b c p v : Pt} {δ d s D : ℝ}
-- Short
section
lemma arc_formula (hac : a ≠ c)
    (h₁ : dist a b = δ) (h₂ : dist b c = δ)
    (ha : dist a v = s) (hb : dist b v = s) (hc : dist c v = s) :
    s^2 * (4 * δ^2 - dist a c ^ 2) = (δ^2)^2 := by
  have ea := along_eq a c b
  rw [h₁, dist_comm c b,h₂] at ea
  have ev := along_eq a c v
  rw [ha,hc] at ev
  have hm : along a c b = dist a c ^ 2 / 2 := by linarith
  have hn : along a c v = dist a c ^ 2 / 2 := by linarith
  have hu := coords a c b
  have hw := coords a c v
  have h := coords_dist a c b v
  rw [hm,h₁] at hu
  rw [hn,ha] at hw
  rw [hm,hn,hb] at h
  let t := dist a c ^ 2
  let B := 2 * turn a c b
  let V := 2 * turn a c v
  have hB : B^2 = t * (4*δ^2-t) := by unfold B t; nlinarith only [hu]
  have hV : V^2 = t * (4*s^2-t) := by unfold V t; nlinarith only [hw]
  have hBV : B*V = t * (2*δ^2-t) := by unfold B V t; nlinarith only [hu,hw,h]
  have he : B^2*V^2 = (B*V)^2 := (mul_pow B V 2).symm
  rw [hB,hV,hBV,mul_pow t] at he
  have h' : (4*δ^2-t)*(4*s^2-t) = (2*δ^2-t)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (show t ≠ 0 from pow_ne_zero 2 (dist_pos.mpr hac).ne'))
    linear_combination he
  change s^2 * (4 * δ^2 - t) = _
  nlinarith only [h']

/-- A gap directly above the minimum length. -/
structure FirstGap (X : Finset Pt) (δ d : ℝ) : Prop where
  positive : 0 < δ
  gap : δ < d
  cover : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → dist a b = δ ∨ d ≤ dist a b
  many : X.card < distMult X δ

lemma three_energy (p a b c : Pt) :
    dist a b ^ 2 + dist a c ^ 2 + dist b c ^ 2 ≤
      3 * (dist p a ^ 2 + dist p b ^ 2 + dist p c ^ 2) := by
  simp only [dist_sq_pt]
  nlinarith only [sq_nonneg (a 0 + b 0 + c 0 - 3*p 0),
    sq_nonneg (a 1 + b 1 + c 1 - 3*p 1)]

lemma two_against_one (h₁ : dist p a = δ) (h₂ : dist p b = δ)
    (h₃ : dist p c = δ) (h₄ : dist a b = δ) (h₅ : d ≤ dist a c) (h₆ : d ≤ dist b c)
    (hd : 0 < d) (hl : 2*δ^2 ≤ d^2) : (d^2-2*δ^2)^2 ≤ 3 * (δ^2)^2 := by
  let x := (a - p) + (b - p)
  let y := c - p
  have hx : ‖x‖^2 = 3 * δ^2 := by
    have hh : ‖x‖^2 = 2 * dist p a ^ 2 + 2 * dist p b ^ 2 - dist a b ^ 2 := by
      simp only [x, norm_sq_pt, PiLp.add_apply, PiLp.sub_apply, dist_sq_pt]
      ring
    rw [hh,h₁,h₂,h₄]
    ring
  have hy : ‖y‖^2 = δ^2 := by rw [show y = c-p from rfl,← dist_eq_norm,dist_comm,h₃]
  have he : 2 * inner ℝ x y = dist p a ^ 2 + dist p b ^ 2 + 2 * dist p c ^ 2 -
      dist a c ^ 2 - dist b c ^ 2 := by
    simp only [x,y,inner_pt,PiLp.add_apply,PiLp.sub_apply,dist_sq_pt]
    ring
  rw [h₁,h₂,h₃] at he
  have hi : d^2 - 2*δ^2 ≤ -inner ℝ x y := by
    linarith only [he, (sq_le_sq₀ hd.le dist_nonneg).mpr h₅,
      (sq_le_sq₀ hd.le dist_nonneg).mpr h₆]
  have h := lagrange2 x y
  rw [hx,hy] at h
  nlinarith only [h,sq_nonneg (det2 x y),
    (sq_le_sq₀ (sub_nonneg.mpr hl) ((sub_nonneg.mpr hl).trans hi)).mpr hi]

namespace FirstGap

variable (H : FirstGap X δ d)
include H

lemma constraint (hl : 3*δ^2 < d^2) : (δ^2)^2 ≤ d^2*(4*δ^2-d^2) := by
  obtain ⟨p,hp,hp'⟩ := deg_three H.positive H.many
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := choose_three hp'
  have hi := H.positive.trans H.gap
  have eq_two (u v w : Pt) (hu : u ∈ shell X p δ) (hv : v ∈ shell X p δ)
      (hw : w ∈ shell X p δ) (huw : u ≠ w)
      (h₁ : dist u v = δ) (h₂ : dist v w = δ) : False := by
    have hf (z : Pt) (hz : z ∈ shell X p δ) : dist z p = δ :=
      (dist_comm _ _).trans (mem_shell.mp hz).2
    have hx := arc_formula huw h₁ h₂ (hf _ hu) (hf _ hv) (hf _ hw)
    have hz : 4*δ^2 - dist u w ^ 2 = δ^2 := by
      apply mul_left_cancel₀ (sq_pos_of_pos H.positive).ne'
      rw [hx, sq (δ^2)]
    rcases H.cover _ (shell_sub hu) _ (shell_sub hw) huw with h | h
    · rw [h] at hz
      nlinarith only [hz,sq_pos_of_pos H.positive]
    · linarith only [hl,hz,(sq_le_sq₀ hi.le dist_nonneg).mpr h]
  have eq_one (u v w : Pt) (hu : u ∈ shell X p δ) (hv : v ∈ shell X p δ)
      (hw : w ∈ shell X p δ) (huw : u ≠ w) (hvw : v ≠ w)
      (h₁ : dist u v = δ) : (δ^2)^2 ≤ d^2*(4*δ^2-d^2) := by
    rcases H.cover _ (shell_sub hu) _ (shell_sub hw) huw with h₂ | h₂
    · exact (eq_two v u w hv hu hw hvw ((dist_comm _ _).trans h₁) h₂).elim
    rcases H.cover _ (shell_sub hv) _ (shell_sub hw) hvw with h₃ | h₃
    · exact (eq_two u v w hu hv hw huw h₁ h₃).elim
    have hx := two_against_one (mem_shell.mp hu).2 (mem_shell.mp hv).2 (mem_shell.mp hw).2
      h₁ h₂ h₃ hi (by nlinarith only [hl,sq_nonneg δ])
    nlinarith only [hx]
  rcases H.cover _ (shell_sub ha) _ (shell_sub hb) hab with h₁ | h₁
  · exact eq_one a b c ha hb hc hac hbc h₁
  rcases H.cover _ (shell_sub ha) _ (shell_sub hc) hac with h₂ | h₂
  · exact eq_one a c b ha hc hb hab hbc.symm h₂
  rcases H.cover _ (shell_sub hb) _ (shell_sub hc) hbc with h₃ | h₃
  · exact eq_one b c a hb hc ha hab.symm hac.symm h₃
  have h := three_energy p a b c
  rw [(mem_shell.mp ha).2,(mem_shell.mp hb).2,(mem_shell.mp hc).2] at h
  linarith only [hl,h,(sq_le_sq₀ hi.le dist_nonneg).mpr h₁,
    (sq_le_sq₀ hi.le dist_nonneg).mpr h₂,(sq_le_sq₀ hi.le dist_nonneg).mpr h₃]

lemma no_arc (h : d < s) (hac : a ≠ c) (hab : dist a b = δ)
    (hbc : dist b c = δ) (he : dist a c = d)
    (ha : dist a v = s) (hb : dist b v = s) (hc : dist c v = s) : False := by
  have hf := arc_formula hac hab hbc ha hb hc
  rw [he] at hf
  have h₁ := (sq_lt_sq₀ H.positive.le (H.positive.trans (H.gap.trans h)).le).mpr (H.gap.trans h)
  have h₂ := (sq_lt_sq₀ (H.positive.trans H.gap).le (H.positive.trans (H.gap.trans h)).le).mpr h
  have h₃ : 4*δ^2 - d^2 < δ^2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg s)
    rw [hf,sq (δ^2)]
    exact mul_lt_mul_of_pos_right h₁ (sq_pos_of_pos H.positive)
  have h₄ : 0 < 4*δ^2 - d^2 := by
    apply pos_of_mul_pos_right _ (sq_nonneg s)
    rw [hf]
    exact sq_pos_of_pos (sq_pos_of_pos H.positive)
  linarith only [hf, H.constraint (by linarith only [h₃]),mul_lt_mul_of_pos_right h₂ h₄]

end FirstGap
end
end

section
variable {X C W : Finset Pt} {s k e D : ℝ} {a b c p q x y v : Pt} {f g : Pt → ℝ}
-- Saturation
section
lemma Arch.gap (H : Arch C f g k s) (T : Top X D s)
    (hc : C.card = (smaller X D s).card + 1)
    (hch : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → dist a b ∈ smaller X D s)
    (ha : a ∈ C) (hb : b ∈ C) (hc' : c ∈ C)
    (hab : f a < f b) (hbc : f b < f c)
    (hmid : ∀ z ∈ C, f a < f z → f z < f c → z = b) :
    FirstGap X (dist a b) (dist a c) ∧ dist b c = dist a b := by
  have ne (u w : Pt) (h : f u < f w) : u ≠ w := fun h' => h.ne (congrArg f h')
  have hd := hch _ ha _ hb (ne _ _ hab)
  have hs := T.below (hch _ ha _ hc' (ne _ _ (hab.trans hbc)))
  have hh {d : ℝ} (h : d ∈ smaller X D s) (hl : d < dist a c) : d = dist a b := by
    obtain ⟨t,ht,hat,htc,he⟩ := H.pivot hc hch ha hc' (hab.trans hbc) h hl
    rw [hmid t ht hat htc] at he
    exact he.symm
  have hl := H.grow_right ha hb hc' hab hbc
  refine ⟨⟨dist_pos.mpr (ne a b hab),hl,?_,T.frequent _ (mem_smaller.mp hd).2.2
    (mem_smaller.mp hd).2.1⟩, hh (hch _ hb _ hc' (ne _ _ hbc)) (H.grow_left ha hb hc' hab hbc)⟩
  intro z hz u hu hzu
  rcases lt_or_ge (dist z u) (dist a c) with he | he
  · exact Or.inl (hh (mem_smaller.mpr ⟨(he.trans hs).ne, (he.trans (hs.trans T.gap)).ne,
      realize hz hu hzu⟩) he)
  exact Or.inr he

/-- When the count is sharp, no one disk can have three contacts along the chain. -/
theorem Arch.contact_bound (H : Arch C f g k s) (T : Top X D s)
    (hc : C.card = (smaller X D s).card + 1)
    (hch : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → dist a b ∈ smaller X D s)
    (hv : g v ≤ 0) (hd : ∀ z ∈ C, dist z v ≤ s) :
    (shell C v s).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc',hab,hbc,he,he',he'',hm⟩ := H.consecutive hv hd h
  obtain ⟨G,hbc'⟩ := H.gap T hc hch ha hb hc' hab hbc hm
  have hac : a ≠ c := fun h => (hab.trans hbc).ne (congrArg f h)
  exact G.no_arc (T.below (hch _ ha _ hc' hac)) hac rfl hbc' rfl he he' he''

namespace Leaf
variable (L : Leaf X W s x y)
include L

theorem contacts (T : Top X D s) (hw : 2 * (smaller X D s).card + 2 ≤ W.card)
    (he : e^2 = 1) (hv : v ∈ X) (hl : e * turn x y v ≤ 0) :
    (shell (chain W x y e) v s).card ≤ 2 := by
  refine (L.arch he).contact_bound T ?_ (fun _ ha _ hb => L.chord T he ha hb) hl
    (fun _ hz => L.bound _ (L.chain_sub e hz) _ hv)
  rw [chain_card, L.balance_of_card T hw he]

lemma outside_contact (T : Top X D s) (hw : 2 * (smaller X D s).card + 2 ≤ W.card)
    (hv : v ∈ X) (hv' : v ∉ W) :
    (shell (W.erase y) v s).card ≤ 2 := by
  have aux (e : ℝ) (he : e^2 = 1) (hl : e * turn x y v ≤ 0) :
      (shell (W.erase y) v s).card ≤ 2 := by
    apply le_trans _ (L.contacts T hw he hv hl)
    apply card_le_card
    intro z hz
    obtain ⟨hzW,hz'⟩ := mem_shell.mp hz
    obtain ⟨hzy,hz⟩ := mem_erase.mp hzW
    refine mem_shell.mpr ⟨mem_chain.mpr ?_,hz'⟩
    by_cases hx : z = x
    · exact Or.inl hx
    have hvx : v ≠ x := fun h => hv' (h ▸ L.left)
    have hvy : v ≠ y := fun h => hv' (h ▸ L.right)
    have hk := L.cut_aux (sign_neg he) hv (L.sub hz) hvx hvy hx hzy hz'.ge
      (by rwa [neg_mul,neg_nonneg])
    rw [neg_mul,neg_lt_zero] at hk
    exact Or.inr (mem_bank.mpr ⟨hz,hk⟩)
  rcases le_total (turn x y v) 0 with h | h
  · exact aux 1 (by norm_num) (by simpa)
  · exact aux (-1) (by norm_num) (by simpa)

end Leaf
end
end

section
variable {X W : Finset Pt} {x y p q a b z v : Pt} {D s e : ℝ}
-- Replacement
section
namespace Lens
variable (L : Lens X W s x y)
include L

lemma radial (he : e ^ 2 = 1) (hp : p ∈ X) (_hz : z ∈ X)
    (ha : a ∈ X) (hxa : x ≠ a)
    (hp' : 0 ≤ e * turn x y p) (hz' : 0 ≤ e * turn x y z) (ha' : e * turn x y a ≤ 0)
    (hr : dist x p = dist x z) (hl : along x y p < along x y z) :
    dist z a < dist p a := by
  have hf := oriented_coords he x y p
  rw [hr] at hf
  have hf' := oriented_coords he x y z
  have h₁ := inside_along (L.right_le hp)
  have h₂ := strict_along (L.right_le ha) hxa
  have hh : e * turn x y z < e * turn x y p := by
    by_contra! h
    have hs := (sq_le_sq₀ hp' hz').mpr h
    have ht := (sq_lt_sq₀ h₁ (h₁.trans hl.le)).mpr hl
    linarith only [hf,hf',hs,ht]
  have hu := oriented_dist he x y p a
  have hv := oriented_dist he x y z a
  by_contra! h
  have hw := mul_le_mul_of_nonneg_left ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr h)
    (sq_nonneg (dist x y))
  nlinarith only [hf,hf',hu,hv,hw,mul_lt_mul_of_pos_right hl h₂,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh.le) ha']

lemma radial_eq (he : e ^ 2 = 1) (hp' : 0 ≤ e * turn x y p) (hz' : 0 ≤ e * turn x y z)
    (hr : dist x p = dist x z) (hl : along x y p = along x y z) : p = z := by
  have hf := oriented_coords he x y p
  rw [hr,hl] at hf
  have ht : e * turn x y p = e * turn x y z := by
    apply le_antisymm
    · apply (sq_le_sq₀ hp' hz').mp
      linarith only [hf,oriented_coords he x y z]
    · apply (sq_le_sq₀ hz' hp').mp
      linarith only [hf,oriented_coords he x y z]
  exact coord_inj L.ne hl (mul_left_cancel₀ (by rintro rfl; norm_num at he : e ≠ 0) ht)

lemma choose_sign (hp : p ∈ X) (hq : q ∈ X) (hp' : p ∉ W) (hq' : q ∉ W)
    (h : s ≤ dist p q) :
    ∃ e : ℝ, e^2 = 1 ∧ 0 < e * turn x y p ∧ e * turn x y q < 0 := by
  have xn (a : Pt) (ha : a ∉ W) : a ≠ x := fun h => ha (h ▸ L.left)
  have yn (a : Pt) (ha : a ∉ W) : a ≠ y := fun h => ha (h ▸ L.right)
  rcases L.cut (by norm_num : (1 : ℝ)^2 = 1) hp hq (xn _ hp') (yn _ hp')
      (xn _ hq') (yn _ hq') h with h | h
  · exact ⟨1,by norm_num,h⟩
  · exact ⟨-1,by norm_num,by simpa using h⟩

end Lens

namespace Single

variable (H : Single X D s p q)
include H

lemma left_out : p ∉ core X p q := by simp
lemma right_out : q ∉ core X p q := by simp

lemma lens (hx : x ∈ core X p q) (hy : y ∈ core X p q) (hxy : dist x y = s) :
    Lens X (core X p q) s x y :=
  ⟨H.positive,core_sub,hx,hy,hxy,fun _ ha _ hb => H.limit ha hb,fun _ ha => H.support ha⟩

/-- Repeating the radius xp on the p side forces the witness to have the sole
support q. In particular it is an additional contact beyond the two active ones. -/
lemma replace_pin (L : Leaf X (core X p q) s x y) (hxp : dist x p ≠ s) :
    ∃ z ∈ core X p q, z ≠ y ∧ dist q z = s ∧ z ∉ active (X.erase q) s := by
  obtain ⟨e,he,hp,hq⟩ := L.choose_sign H.left H.right H.left_out H.right_out
    (H.gap.le.trans_eq H.long.symm)
  have h₀ : dist x p ∈ smaller X D s := mem_smaller.mpr ⟨hxp,
    ((H.limit L.left H.left).trans_lt H.gap).ne,realize (core_sub L.left) H.left
      (mem_core.mp L.left).2.1⟩
  rw [← L.filled H.toTop H.card he] at h₀
  obtain ⟨z,hz,hr⟩ := mem_image.mp h₀
  have hzW := bank_sub hz
  have hz' := (mem_bank.mp hz).2
  have hzX := core_sub hzW
  have hl : along x y p < along x y z := by
    rcases lt_trichotomy (along x y p) (along x y z) with h | h | h
    · exact h
    · exact ((mem_core.mp hzW).2.1.symm (L.radial_eq he hp.le hz'.le hr.symm h)).elim
    · have h' := L.radial he hzX H.left H.right (mem_core.mp L.left).2.2 hz'.le hp.le hq.le hr h
      exact (H.gap.not_ge (H.long.symm.le.trans (h'.le.trans (H.limit hzW H.right)))).elim
  have forcing (a : Pt) (ha : a ∈ X) (hs : dist z a = s) : a = q := by
    by_contra h
    have hxa : x ≠ a := by
      rintro rfl
      exact hxp (hr.symm.trans ((dist_comm _ _).trans hs))
    have hh := L.radial he H.left hzX ha hxa hp.le hz'.le (L.support_sign he hz ha hs) hr.symm hl
    have ha' : dist p a ≤ s := by
      apply H.cap _ H.left _ ha
      intro hD
      exact (H.only _ H.left _ ha hD).elim (fun e => h e.2) (fun e => H.distinct e.1)
    exact hh.not_ge (ha'.trans_eq hs.symm)
  obtain ⟨a,ha,ha'⟩ := H.support hzW
  rw [forcing a ha ha'] at ha'
  refine ⟨z,hzW,bank_ne_right hz,(dist_comm _ _).trans ha',?_⟩
  intro h
  obtain ⟨_,b,hb,hb'⟩ := mem_active.mp h
  exact (mem_erase.mp hb).1 (forcing _ (mem_erase.mp hb).2 hb')

lemma opposite_pin (L : Leaf X (core X p q) s x y) (hxp : dist x p ≠ s) :
    dist y q = s := by
  by_contra hy
  obtain ⟨z,hz,hzy,hzq,hza⟩ := H.replace_pin L hxp
  obtain ⟨a,ha,b,hb,hab,hqa,hqb,haa,hba⟩ := H.flip.two_pins
  rw [core_comm] at ha hb
  let R := shell ((core X p q).erase y) q s
  have sub : ({a,b,z} : Finset Pt) ⊆ R := by
    have add (w : Pt) (hw : w ∈ core X p q) (h : dist q w = s) : w ∈ R := by
      have hne : w ≠ y := by
        rintro rfl
        exact hy ((dist_comm _ _).trans h)
      exact mem_shell.mpr ⟨mem_erase.mpr ⟨hne,hw⟩, h⟩
    exact insert_subset_iff.mpr ⟨add a ha hqa, insert_subset_iff.mpr
      ⟨add b hb hqb,singleton_subset_iff.mpr (add z hz hzq)⟩⟩
  have haz : a ≠ z := fun h => hza (h ▸ haa)
  have hbz : b ≠ z := fun h => hza (h ▸ hba)
  have h := (card_le_card sub).trans (L.outside_contact H.toTop (by
    have := H.smaller_card; have := H.twice_palette; have := H.card; omega) H.right H.right_out)
  simp [hab,haz,hbz] at h

end Single
end

-- CoreEdges
section
lemma empty_mult (_hp : 0 < s) (h : ∀ a ∈ X, ∀ b ∈ X, dist a b ≠ s) :
    distMult X s = 0 := by
  have he : active X s = ∅ := by
    ext a
    simp only [mem_active, notMem_empty, iff_false]
    rintro ⟨ha,b,hb,hb'⟩
    exact h _ ha _ hb hb'
  rw [← active_eq, he]
  simp [distMult]

namespace Single
variable (H : Single X D s p q)
include H

lemma core_edge : ∃ x ∈ core X p q, ∃ y ∈ core X p q, dist x y = s := by
  by_contra! h
  let W := core X p q
  have hc : distMult W s = 0 := empty_mult H.positive h
  have hq : q ∈ X.erase p := mem_erase.mpr ⟨H.distinct.symm,H.right⟩
  have hs : shell (X.erase p) p s = shell W p s := by
    ext z
    simp only [mem_shell,W,core,mem_erase]
    have hne : dist p z = s → z ≠ q := by
      intro hh he
      rw [he,H.long] at hh
      exact H.gap.ne hh.symm
    tauto
  have hm := H.many
  rw [mult_add H.left H.positive, mult_add hq H.positive,hs] at hm
  change X.card + 1 ≤ distMult W s + (shell W q s).card + (shell W p s).card at hm
  have h₁ : (shell W q s ∩ shell W p s).card ≤ 2 :=
    circles_bound H.distinct (fun _ hz => (mem_shell.mp (mem_inter.mp hz).2).2)
      (fun _ hz => (mem_shell.mp (mem_inter.mp hz).1).2)
  have h₂ : (shell W q s ∪ shell W p s).card ≤ W.card :=
    card_le_card (union_subset shell_sub shell_sub)
  have h₃ := card_union_add_card_inter (shell W q s) (shell W p s)
  have h₄ : W.card + 2 = X.card := H.card
  omega

lemma common_hits (hz : z ∈ core X p q) (hp : dist p z = s) (hq : dist q z = s)
    (L : Lens X (core X p q) s x y) : z = x ∨ z = y := by
  by_contra! h
  obtain ⟨e,he,hp',hq'⟩ := L.choose_sign H.left H.right H.left_out H.right_out
    (H.gap.le.trans_eq H.long.symm)
  obtain ⟨_, hxp, hxq⟩ := mem_core.mp L.left
  obtain ⟨_, hyp, hyq⟩ := mem_core.mp L.right
  have ha := L.cut_aux he H.left (core_sub hz) hxp.symm hyp.symm h.1 h.2 hp.ge hp'.le
  have hb := L.cut_aux (sign_neg he) H.right (core_sub hz) hxq.symm hyq.symm h.1 h.2
    hq.ge (by rw [neg_mul]; exact neg_nonneg.mpr hq'.le)
  rw [neg_mul,neg_lt_zero] at hb
  exact ha.not_ge hb.le

lemma common_leaf (hz : z ∈ core X p q) (hp : dist p z = s) (hq : dist q z = s)
    (hx : x ∈ core X p q) (h : dist x z = s) : Leaf X (core X p q) s x z := by
  refine ⟨H.lens hx hz h, fun y hy hxy => ?_⟩
  exact ((H.common_hits hz hp hq (H.lens hx hy hxy)).resolve_left
    (ne_of_length h H.positive).symm).symm

end Single

lemma turn_transfer (x y a b : Pt) :
    dist x y ^ 2 * turn x a b =
      along x y a * turn x y b - turn x y a * along x y b := by
  simp only [turn,det2,along,inner_pt,PiLp.sub_apply,dist_sq_pt]
  ring

lemma bank_strict (L : Lens X W s x y) (_he : e^2 = 1)
    (ha : a ∈ W) (_hay : dist x a = s) (h : 0 < e * turn x y a) :
    (bank W x a e).card < (bank W x y e).card := by
  apply card_lt_card
  constructor
  · intro b hb
    obtain ⟨hbW,hb'⟩ := mem_bank.mp hb
    refine mem_bank.mpr ⟨hbW,?_⟩
    have hua := inside_along (L.right_le (L.sub ha))
    have hub := inside_along (L.right_le (L.sub hbW))
    have hh := mul_pos (sq_pos_of_pos (dist_pos.mpr L.ne)) hb'
    have h' := congrArg (fun t : ℝ => e*t) (turn_transfer x y a b)
    by_contra! h₁
    nlinarith only [hh,h',mul_nonpos_of_nonneg_of_nonpos hua h₁,mul_nonneg h.le hub]
  · intro hsub
    have : a ∈ bank W x a e := hsub (mem_bank.mpr ⟨ha,h⟩)
    simp at this

lemma Leaf.no_fork (L : Leaf X W s x y) (K : Leaf X W s a y)
    (T : Top X D s) (hw : W.card + 2 = X.card) : x = a := by
  by_contra h
  have extra := L.flip.off (by norm_num : (1:ℝ)^2 = 1) K.left K.ne (Ne.symm h)
  obtain ⟨e,he,hpos⟩ : ∃ e : ℝ, e^2 = 1 ∧ 0 < e * turn y x a := by
    rcases extra.lt_or_gt with ht | ht
    · exact ⟨-1,by norm_num,by linarith⟩
    exact ⟨1,by norm_num,ht⟩
  have hi := bank_strict L.flip he K.left K.flip.base hpos
  have rev (u v : Pt) : bank W u v e = bank W v u (-e) := by
    ext b
    simp only [mem_bank,turn_rev u v,neg_mul,mul_neg]
  rw [rev y a,rev y x,L.balance T hw (sign_neg he),K.balance T hw (sign_neg he)] at hi
  exact (lt_irrefl _ hi)
end

-- Corner
section
/-- The intersection of the two equilateral disks subtends a strict sixty
degree cone at either common point. -/
lemma Lens.thin (L : Lens X W s x y) (he : e^2 = 1) (ha : a ∈ bank W x y e)
    (hp : p ∈ X) (hxp : dist x p = s) (hyp : dist y p = s)
    (ht : e * turn x y p ≤ 0) : 3 * turn x y a ^ 2 < along x y a ^ 2 := by
  have hs := L.positive
  have h₁ := coords x y p
  have h₂ := coords x y a
  have h₃ := coords_dist x y a p
  have h₄ := along_eq x y p
  rw [L.base,hxp] at h₁
  rw [L.base] at h₂ h₃
  rw [L.base,hxp,hyp] at h₄
  have h₅ := (sq_le_sq₀ dist_nonneg hs.le).mpr (L.bound _ (bank_sub ha) _ hp)
  have h₆ := mul_pos (sq_pos_of_pos hs) (sq_pos_of_pos (dist_pos.mpr (bank_ne_left ha).symm))
  have hs' := mul_le_mul_of_nonneg_left h₅ (sq_nonneg s)
  have h : -(turn x y a * turn x y p) < along x y a * along x y p := by
    nlinarith only [h₁,h₂,h₃,h₆,hs']
  have h₇ := mul_nonpos_of_nonneg_of_nonpos (mem_bank.mp ha).2.le ht
  rw [mul_mul_mul_comm, ← sq, he, one_mul] at h₇
  have h₈ := (sq_lt_sq₀ (neg_nonneg.mpr h₇) ((neg_nonneg.mpr h₇).trans h.le)).mpr h
  rw [neg_sq,mul_pow,mul_pow] at h₈
  have htp : turn x y p ^ 2 = 3 * along x y p ^ 2 := by
    have hh : along x y p = s^2 / 2 := by linarith only [h₄]
    rw [hh] at h₁ ⊢
    nlinarith only [h₁]
  rw [htp, ← mul_assoc, mul_comm (turn x y a ^ 2)] at h₈
  exact lt_of_mul_lt_mul_right h₈ (sq_nonneg _)

lemma cone_compare {u v g h t : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h₁ : 3*g^2 < u^2) (h₂ : 3*h^2 < v^2)
    (h₃ : u^2+g^2=t) (h₄ : v^2+h^2=t) : (u-v)^2+(g-h)^2 < t := by
  have h₅ : 3*t < 4*u*v := by
    rcases le_total u v with l | l
    · nlinarith only [h₁,h₃, mul_le_mul_of_nonneg_left l hu]
    · nlinarith only [h₂,h₄, mul_le_mul_of_nonneg_right l hv]
  nlinarith only [h₁,h₂,h₃,h₄,h₅,sq_nonneg (g+h)]

namespace Single

variable (H : Single X D s p q)
include H

lemma common_impossible (L : Leaf X (core X p q) s x y)
    (hpx : dist p x = s) (hpy : dist p y = s) (hqx : dist q x = s) (hqy : dist q y = s) :
    False := by
  have hn : (smaller X D s).Nonempty := by
    apply card_pos.mp
    have := L.partition (by norm_num : (1:ℝ)^2=1)
    have := L.balance H.toTop H.card (by norm_num : (1:ℝ)^2=1)
    have := L.balance H.toTop H.card (by norm_num : (-1:ℝ)^2=1)
    have := H.card
    have := H.size
    omega
  let r := (smaller X D s).min' hn
  have hr : r ∈ smaller X D s := min'_mem _ hn
  obtain ⟨e,he,hp,hq⟩ := L.choose_sign H.left H.right H.left_out H.right_out
    (H.gap.le.trans_eq H.long.symm)
  obtain ⟨a,ha,h₁⟩ := mem_image.mp (show r ∈ (bank (core X p q) x y e).image (dist x) by
    rw [L.filled H.toTop H.card he]; exact hr)
  obtain ⟨b,hb,h₂⟩ := mem_image.mp (show r ∈ (bank (core X p q) x y (-e)).image (dist x) by
    rw [L.filled H.toTop H.card (sign_neg he)]; exact hr)
  have ha' := L.thin he ha H.right ((dist_comm _ _).trans hqx) ((dist_comm _ _).trans hqy) hq.le
  have hb' := L.thin (sign_neg he) hb H.left ((dist_comm _ _).trans hpx)
    ((dist_comm _ _).trans hpy) (by rw [neg_mul]; exact neg_nonpos.mpr hp.le)
  have ca := coords x y a
  have cb := coords x y b
  rw [h₁] at ca
  rw [h₂] at cb
  have hlt := cone_compare (inside_along (L.right_le (L.sub (bank_sub ha))))
    (inside_along (L.right_le (L.sub (bank_sub hb)))) ha' hb' ca cb
  rw [coords_dist] at hlt
  have hr' := H.below hr
  have hd := pos_of_mem_distSet (mem_smaller.mp hr).2.2
  have hl := (sq_lt_sq₀ dist_nonneg hd.le).mp (lt_of_mul_lt_mul_left hlt (sq_nonneg _))
  have hab : a ≠ b := by
    rintro rfl
    have hu := (mem_bank.mp ha).2
    have hv := (mem_bank.mp hb).2
    rw [neg_mul] at hv
    linarith
  have hsmall : dist a b ∈ smaller X D s := mem_smaller.mpr
    ⟨(hl.trans hr').ne,(hl.trans (hr'.trans H.gap)).ne, realize (L.sub (bank_sub ha))
      (L.sub (bank_sub hb)) hab⟩
  exact hl.not_ge (min'_le _ _ hsmall)

lemma no_common (hz : z ∈ core X p q) (hp : dist p z = s) (hq : dist q z = s) : False := by
  obtain ⟨x,hx,hxz⟩ : ∃ x ∈ core X p q, dist x z = s := by
    obtain ⟨a,ha,b,hb,hab⟩ := H.core_edge
    rcases H.common_hits hz hp hq (H.lens ha hb hab) with rfl | rfl
    · exact ⟨b,hb,(dist_comm _ _).trans hab⟩
    · exact ⟨a,ha,hab⟩
  have L := H.common_leaf hz hp hq hx hxz
  have other (a : Pt) (ha : a ∈ core X p q) (hn : a ≠ z) (hpa : dist p a = s)
      (hat : a ∈ active (X.erase p) s) : a = x := by
    obtain ⟨_,b,hb,hab⟩ := mem_active.mp hat
    by_cases e : b = q
    · rw [e] at hab
      have hf := H.common_hits ha hpa ((dist_comm _ _).trans hab) L.toLens
      exact hf.resolve_right hn
    have hb' : b ∈ core X p q := mem_erase.mpr ⟨e,hb⟩
    have hz' := (H.common_hits hz hp hq (H.lens ha hb' hab)).resolve_left hn.symm
    rw [← hz'] at hab
    exact (H.common_leaf hz hp hq ha hab).no_fork L H.toTop H.card
  obtain ⟨a,ha,b,hb,hab,hpa,hpb,hat,hbt⟩ := H.two_pins
  have hpx : dist p x = s := by
    by_cases e : a = z
    · rw [← other b hb (by rw [← e]; exact hab.symm) hpb hbt]
      exact hpb
    rw [← other a ha e hpa hat]
    exact hpa
  have hxq : dist q x = s := by
    by_contra h
    obtain ⟨c,hc,d,hd,hcd,hqc,hqd,hct,hdt⟩ := H.flip.two_pins
    rw [core_comm] at hc hd
    have claim (u : Pt) (hu : u ∈ core X p q) (hqu : dist q u = s)
        (hut : u ∈ active (X.erase q) s) : u = z := by
      by_contra hh
      obtain ⟨_,v,hv,huv⟩ := mem_active.mp hut
      by_cases e : v = p
      · rw [e] at huv
        have he := (H.common_hits hu ((dist_comm _ _).trans huv) hqu L.toLens).resolve_right hh
        exact h (he ▸ hqu)
      have hv' : v ∈ core X p q := mem_core.mpr ⟨(mem_erase.mp hv).2,e,(mem_erase.mp hv).1⟩
      have hz' := (H.common_hits hz hp hq (H.lens hu hv' huv)).resolve_left (Ne.symm hh)
      rw [← hz'] at huv
      have he := (H.common_leaf hz hp hq hu huv).no_fork L H.toTop H.card
      exact h (he ▸ hqu)
    exact hcd ((claim _ hc hqc hct).trans (claim _ hd hqd hdt).symm)
  exact H.common_impossible L hpx hp hxq hq

end Single
end
end

section
variable {X : Finset Pt} {x y p q a b z v : Pt} {D s e : ℝ}
-- Unique
section
namespace Single
variable (H : Single X D s p q)
include H

lemma pin_edge : ∃ x ∈ core X p q, ∃ y ∈ core X p q, dist x y = s ∧
    dist p x = s ∧ dist p y = s := by
  by_contra! hn
  obtain ⟨x,hx,b,hb,hxb,hpx,hpb,hxt,_⟩ := H.two_pins
  obtain ⟨_,y,hy,hxy⟩ := mem_active.mp hxt
  have hyq : y ≠ q := by
    rintro rfl
    exact H.no_common hx hpx ((dist_comm _ _).trans hxy)
  have hyW : y ∈ core X p q := mem_erase.mpr ⟨hyq,hy⟩
  have hqx : dist q x ≠ s := H.no_common hx hpx
  have more : ∃ z ∈ core X p q, dist x z = s ∧ z ≠ y := by
    by_contra! h
    have L : Leaf X (core X q p) s x y := by
      rw [core_comm]
      exact ⟨H.lens hx hyW hxy,h⟩
    have h' := H.flip.opposite_pin L (fun hh => hqx ((dist_comm _ _).trans hh))
    exact hn _ hx _ hyW hxy hpx ((dist_comm _ _).trans h')
  obtain ⟨z,hz,hxz,hzy⟩ := more
  let Y := (X.erase q).erase x
  have hy' : ∀ u ∈ core X p q, dist x u = s → u ∈ active Y s := by
    intro u hu hxu
    have hux := (ne_of_length hxu H.positive).symm
    have huY : u ∈ Y := mem_erase.mpr ⟨hux,
      mem_erase.mpr ⟨(mem_core.mp hu).2.2,core_sub hu⟩⟩
    apply mem_active.mpr
    refine ⟨huY,?_⟩
    by_contra! h
    have L : Leaf X (core X p q) s u x := by
      refine ⟨H.lens hu hx ((dist_comm _ _).trans hxu),?_⟩
      intro w hw huw
      by_contra hh
      exact h w (mem_erase.mpr ⟨hh,mem_erase.mpr ⟨(mem_core.mp hw).2.2,core_sub hw⟩⟩) huw
    have h' := H.opposite_pin L (fun hh => hn _ hx _ hu hxu hpx ((dist_comm _ _).trans hh))
    exact hqx ((dist_comm _ _).trans h')
  have hpY : p ∈ active Y s := by
    refine mem_active.mpr ⟨mem_erase.mpr ⟨(mem_core.mp hx).2.1.symm,
      mem_erase.mpr ⟨H.distinct,H.left⟩⟩, b,?_,hpb⟩
    exact mem_erase.mpr ⟨hxb.symm, mem_erase.mpr ⟨(mem_core.mp hb).2.2,core_sub hb⟩⟩
  have sub : ({p,y,z} : Finset Pt) ⊆ shell (active Y s) x s := by
    refine insert_subset_iff.mpr ⟨mem_shell.mpr ⟨hpY,(dist_comm _ _).trans hpx⟩,?_⟩
    exact insert_subset_iff.mpr ⟨mem_shell.mpr ⟨hy' _ hyW hxy, hxy⟩,
      singleton_subset_iff.mpr (mem_shell.mpr ⟨hy' _ hz hxz,hxz⟩)⟩
  have lim : ∀ a ∈ Y, ∀ b ∈ Y, dist a b ≤ s :=
    fun _ ha _ hb => H.flip.hub.inner _ (mem_erase.mp ha).2 _ (mem_erase.mp hb).2
  have hcard := (card_le_card sub).trans
    (active_shell_bound H.positive le_rfl lim (notMem_erase _ _))
  simp [(mem_core.mp hyW).2.1.symm,(mem_core.mp hz).2.1.symm,hzy.symm] at hcard

theorem impossible : False := by
  obtain ⟨x,hx,y,hy,hxy,hpx,hpy⟩ := H.pin_edge
  obtain ⟨a,ha,b,hb,hab,hqa,hqb⟩ := H.flip.pin_edge
  rw [core_comm] at ha hb
  have L := H.lens hx hy hxy
  obtain ⟨e,he,_,hq⟩ := L.choose_sign H.left H.right H.left_out H.right_out
    (H.gap.le.trans_eq H.long.symm)
  have aux (z : Pt) (hz : z ∈ core X p q) (hqz : dist q z = s) :
      z ≠ x ∧ z ≠ y ∧ 0 < e * turn x y z := by
    have hzx : z ≠ x := by
      rintro rfl
      exact H.no_common hz hpx hqz
    have hzy : z ≠ y := by
      rintro rfl
      exact H.no_common hz hpy hqz
    have h := L.cut_aux (sign_neg he) H.right (core_sub hz) (mem_core.mp hx).2.2.symm
      (mem_core.mp hy).2.2.symm hzx hzy hqz.ge (by rw [neg_mul];exact neg_nonneg.mpr hq.le)
    rw [neg_mul,neg_lt_zero] at h
    exact ⟨hzx,hzy,h⟩
  obtain ⟨hax,hay,ha'⟩ := aux _ ha hqa
  obtain ⟨hbx,hby,hb'⟩ := aux _ hb hqb
  exact hb'.not_ge (L.cut_aux he (core_sub ha) (core_sub hb) hax hay hbx hby hab.ge ha'.le).le

end Single

lemma Bad.multiple (H : Bad X D) : 2 ≤ distMult X D := by
  by_contra! h
  obtain ⟨s,T⟩ := H.top
  obtain ⟨p,hp,q,hq,hpq,hd⟩ := (mem_distSet_iff X D).mp H.mem
  apply Single.impossible (X := X) (D := D) (s := s) (p := p) (q := q)
  refine ⟨T,hp,hq,hd,?_⟩
  intro a ha b hb hab
  let E := (X.powersetCard 2).filter (PairHasDist D)
  have edge (u v : Pt) (hu : u ∈ X) (hv : v ∈ X) (h : dist u v = D) :
      ({u,v} : Finset Pt) ∈ E := by
    have hn := ne_of_length h H.pos
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hv⟩, card_pair hn⟩,
      (pairHasDist_pair_iff hn D).mpr h⟩
  have hh : E.card ≤ 1 := Nat.le_of_lt_succ h
  have he := card_le_one.mp hh _ (edge _ _ ha hb hab) _ (edge _ _ hp hq hd)
  have ha' : a ∈ ({p,q} : Finset Pt) := he ▸ mem_insert_self _ _
  have hb' : b ∈ ({p,q} : Finset Pt) := he ▸ mem_insert_of_mem (mem_singleton_self b)
  have hn := ne_of_length hab H.pos
  simp only [mem_insert,mem_singleton] at ha' hb'
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp_all

theorem Bad.palette (H : Bad X D) : 2 * (distSet X).card < X.card :=
  H.strict_palette H.multiple
end
end

section
variable {X W Y : Finset Pt} {P : Finset ℝ} {x y p q a b z : Pt} {s t d D : ℝ}
-- Uniform
section
structure Spread (Y : Finset Pt) (P : Finset ℝ) : Prop where
  positive : ∀ d ∈ P, 0 < d
  cover : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → dist x y ∈ P

/-- All points realize all lengths exactly twice. -/
structure Uniform (Y : Finset Pt) (P : Finset ℝ) : Prop extends Spread Y P where
  degree : ∀ x ∈ Y, ∀ d ∈ P, (shell Y x d).card = 2

lemma shell_count (p : Pt) (h : ∀ z ∈ Y, dist p z ∈ P) :
    Y.card = ∑ d ∈ P, (shell Y p d).card :=
  card_eq_sum_card_fiberwise (show (Y : Set Pt).MapsTo (dist p) P from fun _ hz => h _ hz)

lemma shell_erase (hd : 0 < d) (p : Pt) (Y : Finset Pt) :
    shell (Y.erase p) p d = shell Y p d := by
  ext z
  simp only [mem_shell, mem_erase]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨(ne_of_length h.2 hd).symm,h.1⟩,h.2⟩⟩

lemma Spread.sum_degree (H : Spread Y P) (hx : x ∈ Y) :
    Y.card - 1 = ∑ d ∈ P, (shell Y x d).card := by
  rw [← card_erase_of_mem hx]
  have cov (z : Pt) (hz : z ∈ Y.erase x) : dist x z ∈ P :=
    H.cover _ hx _ (mem_erase.mp hz).2 (mem_erase.mp hz).1.symm
  rw [shell_count x cov]
  exact sum_congr rfl fun d hd => by rw [shell_erase (H.positive _ hd)]

lemma Lens.two_small (L : Lens X W s x y) (hd : 0 < d) (hlt : d < s) :
    (shell W x d).card ≤ 2 := by
  have side (e : ℝ) (he : e^2 = 1) : (shell (bank W x y e) x d).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,ha'⟩ := mem_shell.mp ha
    obtain ⟨hb,hb'⟩ := mem_shell.mp hb
    have haW := bank_sub ha
    have hbW := bank_sub hb
    have ha₁ := (mem_bank.mp ha).2
    have hb₁ := (mem_bank.mp hb).2
    have aux (u v : Pt) (hu : u ∈ bank W x y e) (hv : v ∈ bank W x y e)
        (hu' : dist x u = d) (hv' : dist x v = d) (h : along x y u < along x y v) : False := by
      obtain ⟨w,hw,hw'⟩ := L.support _ (bank_sub hv)
      have hne : x ≠ w := by
        rintro rfl
        exact hlt.ne (hv'.symm.trans ((dist_comm _ _).trans hw'))
      have hlt' := L.radial he (L.sub (bank_sub hu)) (L.sub (bank_sub hv)) hw hne
        (mem_bank.mp hu).2.le (mem_bank.mp hv).2.le (L.support_sign he hv hw hw')
        (hu'.trans hv'.symm) h
      exact hlt'.not_ge ((L.bound _ (bank_sub hu) _ hw).trans_eq hw'.symm)
    rcases lt_trichotomy (along x y a) (along x y b) with h | h | h
    · exact (aux a b ha hb ha' hb' h).elim
    · exact L.radial_eq he ha₁.le hb₁.le (ha'.trans hb'.symm) h
    · exact (aux b a hb ha hb' ha' h).elim
  have sub : shell W x d ⊆ shell (bank W x y 1) x d ∪ shell (bank W x y (-1)) x d := by
    intro a ha
    obtain ⟨ha,ha'⟩ := mem_shell.mp ha
    have hay : a ≠ y := fun h => hlt.ne (ha'.symm.trans ((congrArg (dist x) h).trans L.base))
    have hx := L.off (by norm_num : (1:ℝ)^2=1) ha (ne_of_length ha' hd).symm hay
    rcases hx.lt_or_gt with he | he
    · exact mem_union_right _ (mem_shell.mpr ⟨mem_bank.mpr ⟨ha,by linarith⟩,ha'⟩)
    · exact mem_union_left _ (mem_shell.mpr ⟨mem_bank.mpr ⟨ha,he⟩,ha'⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  exact h.trans (Nat.add_le_add (side 1 (by norm_num)) (side (-1) (by norm_num)))

lemma force_uniform (H : Spread Y P) (hs : s ∈ P)
    (hm : ∀ d ∈ P, d ≤ s)
    (hbd : ∀ x ∈ Y, ∀ y ∈ Y, dist x y ≤ s)
    (hsup : ∀ x ∈ Y, ∃ y ∈ Y, dist x y = s)
    (hcard : 2 * P.card < Y.card) :
    Y.card = 2 * P.card + 1 ∧ Uniform Y P := by
  have hp := H.positive _ hs
  have other (x : Pt) (hx : x ∈ Y) (d : ℝ) (hd : d ∈ P.erase s) : (shell Y x d).card ≤ 2 := by
    obtain ⟨y,hy,hxy⟩ := hsup _ hx
    have L : Lens Y Y s x y := ⟨hp,Subset.rfl,hx,hy,hxy,hbd,hsup⟩
    obtain ⟨hne,hd'⟩ := mem_erase.mp hd
    exact L.two_small (H.positive _ hd') (lt_of_le_of_ne (hm _ hd') hne)
  have cap (x : Pt) (hx : x ∈ Y) :
      Y.card ≤ (shell Y x s).card + 2 * P.card - 1 := by
    have hu := H.sum_degree hx
    rw [← add_sum_erase _ _ hs] at hu
    have hl := sum_le_sum (s := P.erase s) (g := fun _ => 2) (other _ hx)
    have hc := card_erase_add_one hs
    simp only [sum_const,smul_eq_mul] at hl
    omega
  have lb (x : Pt) (hx : x ∈ Y) : 2 ≤ (shell Y x s).card := by have := cap _ hx; omega
  have he : ∑ x ∈ Y, (shell Y x s).card = ∑ _ ∈ Y, 2 := by
    apply le_antisymm _ (sum_le_sum lb)
    have eq : 2 * distMult Y s = ∑ x ∈ Y, (shell Y x s).card := two_mul_edgeCount_eq_sum_deg Y s hp
    have hh : distMult Y s ≤ Y.card := hopf_pannwitz_aux _ _ rfl _ hp hbd
    simp only [sum_const,smul_eq_mul]
    omega
  have ht : ∀ x ∈ Y, (shell Y x s).card = 2 :=
    fun x hx => ((sum_eq_sum_iff_of_le lb).mp he.symm x hx).symm
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < Y.card by omega)
  have hcount : Y.card = 2 * P.card + 1 := by
    have := cap _ hu
    have := ht _ hu
    omega
  refine ⟨hcount,H,?_⟩
  intro x hx
  have hle (d : ℝ) (hd : d ∈ P) : (shell Y x d).card ≤ 2 := by
    by_cases h : d = s
    · rw [h,ht _ hx]
    exact other _ hx _ (mem_erase.mpr ⟨h,hd⟩)
  apply (sum_eq_sum_iff_of_le hle).mp
  rw [← H.sum_degree hx]
  simp only [sum_const,smul_eq_mul]
  omega
end
end

section
variable {X Y : Finset Pt} {P : Finset ℝ} {x y p q a b c z : Pt} {r : ℝ}
-- OddCircle
section
lemma circles_unique_pair (ha : z ≠ a) (hr : 0 < r) (hbc : b ≠ c)
    (hb : dist z b = r) (hc : dist z c = r) (hab : dist a b = r) (hac : dist a c = r)
    (hza : dist z a = r) :
    c = z + a - b := by
  let v := z + a - b
  have hv (u w : Pt) (h : v = u + w - b) : dist u v = dist w b := by
    apply le_antisymm
    · apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
      rw [h,dist_sq_pt,dist_sq_pt]
      simp only [PiLp.sub_apply,PiLp.add_apply]
      exact le_of_eq (by ring)
    · apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
      rw [h,dist_sq_pt,dist_sq_pt]
      simp only [PiLp.sub_apply,PiLp.add_apply]
      exact le_of_eq (by ring)
  have hzv := (hv z a rfl).trans hab
  have hav := (hv a z (by unfold v; rw [add_comm])).trans hb
  have hne : b ≠ v := by
    intro e
    have he : z + a - b = b := e.symm
    have eq : dist z a ^ 2 = 4 * dist z b ^ 2 := by
      have hh : a = b+b-z := by
        have he' := sub_eq_iff_eq_add.mp he
        rw [add_comm] at he'
        exact eq_sub_of_add_eq he'
      rw [hh,dist_sq_pt,dist_sq_pt]
      simp only [PiLp.sub_apply,PiLp.add_apply]
      ring
    rw [hza,hb] at eq
    nlinarith only [eq,sq_pos_of_pos hr]
  change c = v
  by_contra h
  have h₁ : ∀ t ∈ ({b,c,v} : Finset Pt), dist z t = r := by
    simp only [mem_insert,mem_singleton]
    rintro t (rfl | rfl | rfl) <;> assumption
  have h₂ : ∀ t ∈ ({b,c,v} : Finset Pt), dist a t = r := by
    simp only [mem_insert,mem_singleton]
    rintro t (rfl | rfl | rfl) <;> assumption
  have := circles_bound ha h₁ h₂
  simp [hbc,hne,h] at this

lemma antipodal_eq (hza : dist z a = r) (hzb : dist z b = r)
    (hab : dist a b ^ 2 = 4*r^2) : b = z+z-a := by
  have eq : dist b (z+z-a) ^ 2 + dist a b ^ 2 = 2*dist z a ^ 2 + 2*dist z b ^ 2 := by
    simp only [dist_sq_pt, PiLp.sub_apply, PiLp.add_apply]
    ring
  rw [hza,hzb,hab] at eq
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linarith only [eq]

namespace Uniform
variable (U : Uniform Y P)
include U

lemma no_center (hy : Y.Nonempty) (hr : r ∈ P) (hz : ∀ a ∈ Y, dist z a = r) : False := by
  obtain ⟨a,ha⟩ := hy
  have hp := U.positive _ hr
  obtain ⟨b,hb,c,hc,hbc⟩ := one_lt_card.mp
    (show 1 < (shell Y a r).card by rw [U.degree _ ha _ hr]; decide)
  obtain ⟨hbY,hab⟩ := mem_shell.mp hb
  obtain ⟨hcY,hac⟩ := mem_shell.mp hc
  have eq := circles_unique_pair (ne_of_length (hz _ ha) hp) hp hbc (hz _ hbY) (hz _ hcY)
    hab hac (hz _ ha)
  have he : a ∈ shell Y b r := mem_shell.mpr ⟨ha,(dist_comm _ _).trans hab⟩
  have hne : ((shell Y b r).erase a).Nonempty := by
    rw [← card_pos, card_erase_of_mem he,U.degree _ hbY _ hr]; decide
  obtain ⟨t,ht⟩ := hne
  obtain ⟨hta,ht⟩ := mem_erase.mp ht
  obtain ⟨htY,hbt⟩ := mem_shell.mp ht
  have et := circles_unique_pair (ne_of_length (hz _ hbY) hp) hp hta.symm (hz _ ha)
    (hz _ htY) ((dist_comm _ _).trans hab) hbt (hz _ hbY)
  have ht' : t = z+z-c := by
    rw [et,eq]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply]
    ring
  have hd : dist c t ^ 2 = 4*r^2 := by
    rw [ht',← hz _ hcY]
    simp only [dist_sq_pt, PiLp.sub_apply, PiLp.add_apply]
    ring
  have hct : c ≠ t := by
    intro h
    rw [h, dist_self] at hd
    nlinarith only [hd,sq_pos_of_pos hp]
  have hr' := U.cover _ hcY _ htY hct
  have sub : shell Y c (dist c t) ⊆ {t} := by
    intro u hu
    obtain ⟨huY,hu⟩ := mem_shell.mp hu
    exact mem_singleton.mpr ((antipodal_eq (hz _ hcY) (hz _ huY)
      (by rw [hu,hd])).trans ht'.symm)
  have hh := card_le_card sub
  rw [U.degree _ hcY _ hr',card_singleton] at hh
  omega

end Uniform
end
end

section
variable {Y : Finset Pt} {P : Finset ℝ} {x y p q a b z : Pt} {s d : ℝ}
-- Centroid
section
def bary (Y : Finset Pt) : Pt :=
  mkPt ((∑ u ∈ Y, u 0) / (Y.card : ℝ)) ((∑ u ∈ Y, u 1) / (Y.card : ℝ))

lemma energy (Y : Finset Pt) (x : Pt) :
    ∑ u ∈ Y, dist x u ^ 2 =
      (Y.card : ℝ) * (x 0 ^ 2 + x 1 ^ 2) +
        ∑ u ∈ Y, (u 0 ^ 2 + u 1 ^ 2) -
        2*x 0*(∑ u ∈ Y, u 0) - 2*x 1*(∑ u ∈ Y, u 1) := by
  have eq (u : Pt) : dist x u ^ 2 = (x 0 ^ 2 + x 1 ^ 2) +
      (u 0 ^ 2 + u 1 ^ 2) - 2*x 0*u 0 - 2*x 1*u 1 := by
    rw [dist_sq_pt]; ring
  simp only [eq,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  ring

lemma same_radius (hy : Y.Nonempty)
    (he : ∑ u ∈ Y, dist x u ^ 2 = ∑ u ∈ Y, dist y u ^ 2) :
    dist (bary Y) x = dist (bary Y) y := by
  rw [energy,energy] at he
  have hp : (Y.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hy).ne'
  have h : dist (bary Y) x ^ 2 = dist (bary Y) y ^ 2 := by
    rw [dist_sq_pt,dist_sq_pt,bary,mkPt_zero,mkPt_one]
    field_simp
    linear_combination (Y.card : ℝ) * he
  exact le_antisymm ((sq_le_sq₀ dist_nonneg dist_nonneg).mp h.le)
    ((sq_le_sq₀ dist_nonneg dist_nonneg).mp h.ge)

namespace Uniform
variable (U : Uniform Y P)
include U

lemma energy_value (hx : x ∈ Y) :
    ∑ u ∈ Y, dist x u ^ 2 = ∑ d ∈ P, 2 * d^2 := by
  calc
    _ = ∑ u ∈ Y, ∑ d ∈ P, if dist x u = d then d^2 else 0 := by
      apply sum_congr rfl
      intro u hu
      by_cases h : x = u
      · simp [h]
      simp [U.cover _ hx _ hu h]
    _ = ∑ d ∈ P, ∑ u ∈ shell Y x d, d^2 := by
      rw [sum_comm]
      simp only [shell,sum_filter]
    _ = _ := by
      refine sum_congr rfl fun d hd => ?_
      rw [sum_const,nsmul_eq_mul,U.degree _ hx _ hd]
      norm_num

lemma cocircular (hx : x ∈ Y) (hy : y ∈ Y) : dist (bary Y) x = dist (bary Y) y :=
  same_radius ⟨x,hx⟩ ((U.energy_value hx).trans (U.energy_value hy).symm)

/-- An outside point would need a new length. -/
lemma cannot_add (hcard : 2 * P.card < Y.card)
    (hz : ∀ x ∈ Y, dist z x ∈ P) : False := by
  have ht : ∃ d ∈ P, 2 < (shell Y z d).card := by
    by_contra! h
    have hh := sum_le_sum (s := P) (g := fun _ => 2) h
    rw [← shell_count z hz] at hh
    simp only [sum_const,smul_eq_mul] at hh
    omega
  obtain ⟨d,hd,h⟩ := ht
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (shell Y z d).card by omega)
  have huY := shell_sub hu
  have he : z = bary Y := by
    by_contra hne
    exact h.not_ge (circles_bound (show z ≠ bary Y from hne)
      (fun _ hv => (mem_shell.mp hv).2)
      (fun _ hv => U.cocircular (shell_sub hv) huY))
  apply U.no_center ⟨u,huY⟩ hd
  intro a ha
  have h' := U.cocircular ha huY
  rw [← he] at h'
  exact h'.trans (mem_shell.mp hu).2

end Uniform
end
end

section
variable {X Y W : Finset Pt} {p q x y z : Pt} {D s : ℝ}
-- Dense
section
namespace Top
variable (T : Top X D s)
include T

lemma palette_small : 2 * (smaller X D s).card + 4 < X.card := by
  have := T.palette
  have := T.smaller_card
  omega

/-- A subconfiguration omitting the diameter cannot have nearly all its points
at the ends of second-largest edges. -/
lemma few_active (hY : Y ⊆ X) (hd : ∀ x ∈ Y, ∀ y ∈ Y, dist x y ≤ s)
    (hc : 2 * ((distSet X).erase D).card + 1 < Y.card) :
    (active Y s).card ≤ 2 * ((distSet X).erase D).card := by
  let P := (distSet X).erase D
  let R := active Y s
  have cover (x : Pt) (hx : x ∈ Y) (y : Pt) (hy : y ∈ Y) (hxy : x ≠ y) :
      dist x y ∈ P :=
    mem_erase.mpr ⟨((hd _ hx _ hy).trans_lt T.gap).ne,realize (hY hx) (hY hy) hxy⟩
  have sub : R ⊆ Y := active_sub
  have H : Spread R P := ⟨fun _ h => pos_of_mem_distSet (mem_erase.mp h).2,
    fun _ hx _ hy => cover _ (sub hx) _ (sub hy)⟩
  have hm (d : ℝ) (h : d ∈ P) : d ≤ s := by
    obtain ⟨hne,h⟩ := mem_erase.mp h
    obtain ⟨x,hx,y,hy,_,rfl⟩ := (mem_distSet_iff X _).mp h
    exact T.cap _ hx _ hy hne
  by_contra! h
  obtain ⟨he,U⟩ := force_uniform H (mem_erase.mpr ⟨T.gap.ne,T.runner⟩) hm
    (fun _ hx _ hy => hd _ (sub hx) _ (sub hy)) (fun _ hx => active_support hx) h
  have hn : ¬ Y ⊆ R := fun h => (hc.not_ge ((card_le_card h).trans_eq he))
  obtain ⟨z,hz,hz'⟩ := not_subset.mp hn
  exact U.cannot_add h (z := z) fun x hx => cover _ hz _ (sub hx) (fun he => hz' (he ▸ hx))

end Top

def trim (X : Finset Pt) (p : Pt) (D : ℝ) := (X.erase p) \ (shell X p D)

@[simp] lemma mem_trim : z ∈ trim X p D ↔ z ∈ X ∧ z ≠ p ∧ dist p z ≠ D := by
  simp only [trim,mem_sdiff,mem_erase,mem_shell]
  tauto

lemma trim_sub : trim X p D ⊆ X.erase p := sdiff_subset
lemma trim_subset : trim X p D ⊆ X := trim_sub.trans (erase_subset _ _)

namespace Hub
variable (H : Hub X D s p)
include H

lemma many_contacts : 4 ≤ (shell (trim X p D) p s).card := by
  have hc := card_erase_add_one H.pin
  have hq := card_erase_add_one H.mem
  have hb := H.palette
  have h := H.few_active (erase_subset p X) H.inner (by omega)
  let Y := X.erase p
  let R := active Y s
  have hs : shell Y p s = shell (trim X p D) p s := by
    ext z
    simp only [mem_shell, Y, mem_erase,mem_trim]
    exact ⟨fun u => ⟨⟨u.1.2,u.1.1,fun e => H.gap.ne (u.2.symm.trans e)⟩,u.2⟩,
      fun u => ⟨⟨u.1.2.1,u.1.1⟩,u.2⟩⟩
  have hu : R ∪ shell Y p s = Y := by
    apply Subset.antisymm (union_subset active_sub shell_sub)
    intro z hz
    exact mem_union.mpr ((H.tight.2 _ hz).imp_right fun hh => mem_shell.mpr ⟨hz,hh⟩)
  have hi : R ∩ shell Y p s = shell R p s := by
    ext z
    simp only [mem_inter, mem_shell]
    exact ⟨fun u => ⟨u.1,u.2.2⟩,fun u => ⟨u.1,active_sub u.1,u.2⟩⟩
  have ha := card_union_add_card_inter R (shell Y p s)
  rw [hu,hi,H.tight.1,hs] at ha
  change R.card ≤ _ at h
  change Y.card + 1 = _ at hc
  omega

lemma trim_size : X.card ≤ (trim X p D).card + 3 := by
  have h := H.at_most_two
  have hc := card_erase_add_one H.pin
  unfold trim
  rw [card_sdiff]
  have := card_le_card (inter_subset_left (s₁ := shell X p D) (s₂ := X.erase p))
  omega

lemma trim_limit (hx : x ∈ trim X p D) (hy : y ∈ X) : dist x y ≤ s := by
  by_cases e : y = p
  · rw [e,dist_comm]
    exact H.cap _ H.pin _ (trim_subset hx) (mem_trim.mp hx).2.2
  exact H.inner _ (trim_sub hx) _ (mem_erase.mpr ⟨e,hy⟩)

lemma trim_lens (hx : x ∈ trim X p D) (hy : y ∈ trim X p D)
    (h : dist x y = s) : Lens X (trim X p D) s x y :=
  ⟨H.positive,trim_subset,hx,hy,h,fun _ hx _ hy => H.trim_limit hx hy,
    fun _ hz => H.reached (trim_sub hz)⟩

lemma no_leaf (L : Leaf X (trim X p D) s x y) : False := by
  have hs := H.palette_small
  have hn := H.trim_size
  have ht := L.outside_contact H.toTop (by omega) H.pin (by simp)
  have sub : (shell (trim X p D) p s).erase y ⊆ shell ((trim X p D).erase y) p s := by
    intro z hz
    simp only [mem_shell, mem_erase] at *
    exact ⟨⟨hz.1,hz.2.1⟩,hz.2.2⟩
  have hh := (card_le_card sub).trans ht
  have := H.many_contacts
  rw [card_erase_eq_ite] at hh
  split at hh <;> omega

end Hub
end
end

section
variable {X W : Finset Pt} {p q a b x y z : Pt} {D s : ℝ}
-- StarEdges
section
lemma Lens.must_hit (L : Lens X W s x y) (hp : p ∈ X) (hq : q ∈ X)
    (hp' : p ∉ W) (hq' : q ∉ W) (hd : s ≤ dist p q)
    (hz : z ∈ W) (hpz : dist p z = s) (hqz : dist q z = s) :
    z = x ∨ z = y := by
  by_contra! h
  obtain ⟨e,he,hp₀,hq₀⟩ := L.choose_sign hp hq hp' hq' hd
  have hx (u : Pt) (hu : u ∉ W) : u ≠ x := fun e => hu (e ▸ L.left)
  have hy (u : Pt) (hu : u ∉ W) : u ≠ y := fun e => hu (e ▸ L.right)
  have hu := L.cut_aux he hp (L.sub hz) (hx _ hp') (hy _ hp') h.1 h.2 hpz.ge hp₀.le
  have hv := L.cut_aux (sign_neg he) hq (L.sub hz) (hx _ hq') (hy _ hq') h.1 h.2
    hqz.ge (by rw [neg_mul]; exact neg_nonneg.mpr hq₀.le)
  rw [neg_mul,neg_lt_zero] at hv
  exact hu.not_ge hv.le

namespace Hub
variable (H : Hub X D s p)
include H

lemma no_trim_turn (hx : x ∈ trim X p D) (hpx : dist p x = s)
    (hy : y ∈ trim X p D) (hxy : dist x y = s) : False := by
  let W := trim X p D
  let Y := (insert p W).erase x
  have hmore (u v : Pt) (hu : u ∈ W) (hv : v ∈ W) (huv : dist u v = s) :
      ∃ w ∈ W, dist u w = s ∧ w ≠ v := by
    by_contra! h
    exact H.no_leaf ⟨H.trim_lens hu hv huv,h⟩
  obtain ⟨z,hz,hxz,hzy⟩ := hmore _ _ hx hy hxy
  have act (u : Pt) (hu : u ∈ W) (h : dist x u = s) : u ∈ active Y s := by
    obtain ⟨w,hw,huw,hwx⟩ := hmore u x hu hx ((dist_comm _ _).trans h)
    exact mem_active.mpr ⟨mem_erase.mpr ⟨(ne_of_length h H.positive).symm,mem_insert_of_mem hu⟩,
      w,mem_erase.mpr ⟨hwx,mem_insert_of_mem hw⟩,huw⟩
  have hp : p ∈ active Y s := by
    have hn : ((shell W p s).erase x).Nonempty := by
      have h : 4 ≤ (shell W p s).card := H.many_contacts
      rw [← card_pos,card_erase_of_mem (mem_shell.mpr ⟨hx,hpx⟩)]
      change 0 < (shell W p s).card - 1
      omega
    obtain ⟨w,hw⟩ := hn
    obtain ⟨hwx,hw⟩ := mem_erase.mp hw
    obtain ⟨hwW,hw⟩ := mem_shell.mp hw
    exact mem_active.mpr ⟨mem_erase.mpr ⟨(mem_trim.mp hx).2.1.symm,mem_insert_self _ _⟩,
      w,mem_erase.mpr ⟨hwx,mem_insert_of_mem hwW⟩,hw⟩
  have sub : ({p,y,z} : Finset Pt) ⊆ shell (active Y s) x s := by
    refine insert_subset_iff.mpr ⟨mem_shell.mpr ⟨hp,(dist_comm _ _).trans hpx⟩,?_⟩
    exact insert_subset_iff.mpr ⟨mem_shell.mpr ⟨act y hy hxy,hxy⟩,
      singleton_subset_iff.mpr (mem_shell.mpr ⟨act z hz hxz,hxz⟩)⟩
  have lim : ∀ a ∈ Y, ∀ b ∈ Y, dist a b ≤ s := by
    intro a ha b hb
    rcases mem_insert.mp (mem_erase.mp ha).2 with rfl | ha <;>
        rcases mem_insert.mp (mem_erase.mp hb).2 with rfl | hb
    · simpa using H.positive.le
    · rw [dist_comm]; exact H.trim_limit hb H.pin
    · exact H.trim_limit ha H.pin
    · exact H.trim_limit ha (trim_subset hb)
  have h := (card_le_card sub).trans (active_shell_bound H.positive le_rfl lim (notMem_erase _ _))
  simp [(mem_trim.mp hy).2.1.symm,(mem_trim.mp hz).2.1.symm,hzy.symm] at h

lemma trim_no_edge (hx : x ∈ trim X p D) (hy : y ∈ trim X p D) : dist x y ≠ s := by
  intro he
  obtain ⟨z,hz⟩ := card_pos.mp
    (show 0 < (shell (active (X.erase p) s) p s).card by rw [H.tight.1]; decide)
  obtain ⟨hz,hpz⟩ := mem_shell.mp hz
  obtain ⟨hz',u,hu,hzu⟩ := mem_active.mp hz
  have hzW : z ∈ trim X p D := mem_trim.mpr
    ⟨(mem_erase.mp hz').2,(mem_erase.mp hz').1,fun h => H.gap.ne (hpz.symm.trans h)⟩
  have hp : p ∉ trim X p D := by simp
  by_cases h : u ∈ trim X p D
  · exact H.no_trim_turn hzW hpz h hzu
  have hpu : dist p u = D := by
    by_contra hn
    exact h (mem_trim.mpr ⟨(mem_erase.mp hu).2,(mem_erase.mp hu).1,hn⟩)
  rcases (H.trim_lens hx hy he).must_hit H.pin (mem_erase.mp hu).2 hp h
      (H.gap.le.trans_eq hpu.symm) hzW hpz ((dist_comm _ _).trans hzu) with rfl | rfl
  · exact H.no_trim_turn hx hpz hy he
  · exact H.no_trim_turn hy hpz hx ((dist_comm _ _).trans he)

end Hub
end
end

-- CapMetric
section
/-- In a proper subinterval of a convex cap, the lower end can be moved
inward while strictly shortening the chord. The hypotheses use only the two
triangles from the interior point to the ends of the base. -/
lemma shorter_end {L R p q B u v : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hp : 0 < p) (hq : 0 < q) (hB : 0 < B)
    (h₀ : 0 ≤ u) (huv : v ≤ u) (hlen : B^2 ≤ p^2 + 2*p*q)
    (hl : p*u ≤ L*B) (hr : q*v ≤ R*B)
    (hstrict : p*u < L*B ∨ q*v < R*B) :
    R^2 + v^2 < (L+R)^2 + (u-v)^2 := by
  rcases le_or_gt v 0 with hv | hv
  · nlinarith only [sq_pos_of_pos hL,mul_pos hL hR,
      mul_nonpos_of_nonneg_of_nonpos h₀ hv, sq_nonneg u]
  have hu := hv.trans_le huv
  have h₁ : p^2*(u*v) ≤ (p*u)^2 := by
    nlinarith only [mul_nonneg (sq_nonneg p) (mul_nonneg hu.le (sub_nonneg.mpr huv))]
  have h₂ := mul_le_mul_of_nonneg_right hlen (mul_pos hu hv).le
  have h₃ := (sq_le_sq₀ (mul_pos hp hu).le (mul_pos hL hB).le).mpr hl
  have h₄ : (p*u)*(q*v) < (L*B)*(R*B) := by
    rcases hstrict with h | h
    · exact (mul_lt_mul_of_pos_right h (mul_pos hq hv)).trans_le
        (mul_le_mul_of_nonneg_left hr (mul_pos hL hB).le)
    exact (mul_le_mul_of_nonneg_right hl (mul_pos hq hv).le).trans_lt
      (mul_lt_mul_of_pos_left h (mul_pos hL hB))
  have h₅ : u*v < L^2 + 2*L*R := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg B)
    nlinarith only [h₁,h₂,h₃,h₄]
  nlinarith only [h₅,mul_le_mul_of_nonneg_right huv hv.le,sq_nonneg (u-v)]

/-- A point set for which each point is farthest from some center. -/
def Held (W : Finset Pt) : Prop :=
  ∀ a ∈ W, ∃ u : Pt, ∀ z ∈ W, dist z u ≤ dist a u

structure Base (W : Finset Pt) (x y : Pt) : Prop where
  held : Held W
  left : x ∈ W
  right : y ∈ W
  ne : x ≠ y
  lbound : ∀ z ∈ W, dist x z ≤ dist x y
  rbound : ∀ z ∈ W, dist y z ≤ dist x y

variable {W : Finset Pt} {x y a b c z : Pt} {e : ℝ}

namespace Base
variable (B : Base W x y)
include B

lemma flip : Base W y x :=
  ⟨B.held,B.right,B.left,B.ne.symm,fun _ hz => (B.rbound _ hz).trans_eq (dist_comm _ _),
    fun _ hz => (B.lbound _ hz).trans_eq (dist_comm _ _)⟩

lemma left_le (ha : a ∈ W) : dist x a ≤ dist x y := B.lbound _ ha
lemma right_le (ha : a ∈ W) : dist y a ≤ dist x y := B.rbound _ ha

lemma lower (ha : a ∈ W) : 0 ≤ along x y a := inside_along (B.right_le ha)
lemma upper (ha : a ∈ W) : along x y a ≤ dist x y ^ 2 := inside_along_right (B.left_le ha)

lemma lower_strict (ha : a ∈ W) (hx : a ≠ x) : 0 < along x y a :=
  strict_along (B.right_le ha) hx.symm
lemma upper_strict (ha : a ∈ W) (hy : a ≠ y) : along x y a < dist x y ^ 2 :=
  strict_along_right (B.left_le ha) hy.symm

lemma supports_above (he : e^2 = 1) (ha : a ∈ W) (hx : a ≠ x) (hy : a ≠ y)
    (h : 0 ≤ e * turn x y a) :
    ∃ u, e * turn x y u < e * turn x y a ∧
      ∀ z ∈ W, (along x y z - along x y u)^2 + (e*turn x y z - e*turn x y u)^2 ≤
        (along x y a - along x y u)^2 + (e*turn x y a - e*turn x y u)^2 := by
  obtain ⟨u,hu⟩ := B.held a ha
  have ht (z : Pt) (hz : z ∈ W) :
      (along x y z - along x y u)^2 + (e*turn x y z - e*turn x y u)^2 ≤
        (along x y a - along x y u)^2 + (e*turn x y a - e*turn x y u)^2 := by
    rw [oriented_dist he,oriented_dist he]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hu _ hz))
      (sq_nonneg _)
  refine ⟨u,?_,ht⟩
  by_contra! h'
  have h₀ := B.lower_strict ha hx
  have h₁ := B.upper_strict ha hy
  have hg : (e*turn x y a-e*turn x y u)^2 ≤ (0-e*turn x y u)^2 := by
    nlinarith only [sq_nonneg (e*turn x y a),mul_nonneg h (sub_nonneg.mpr h')]
  rcases le_total (along x y a) (along x y u) with k | k
  · have h₂ := ht _ B.left
    rw [along_first,turn_first,mul_zero] at h₂
    nlinarith only [h₂,hg,sq_pos_of_pos h₀,mul_nonneg h₀.le (sub_nonneg.mpr k)]
  · have h₂ := ht _ B.right
    rw [along_last,turn_last,mul_zero] at h₂
    nlinarith only [h₂,hg,sq_pos_of_pos (sub_pos.mpr h₁),
      mul_nonneg (sub_nonneg.mpr h₁.le) (sub_nonneg.mpr k)]

lemma concave (he : e^2 = 1) (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W)
    (hm : 0 ≤ e * turn x y b) (hab : along x y a < along x y b)
    (hbc : along x y b < along x y c) :
    0 < (along x y c-along x y b) * (e*turn x y b-e*turn x y a) +
      (along x y b-along x y a) * (e*turn x y b-e*turn x y c) := by
  have hbx : b ≠ x := fun h => (hab.trans_eq (congrArg (along x y) h |>.trans
    (along_first _ _))).not_ge (B.lower ha)
  have hby : b ≠ y := fun h => hbc.not_ge (by rw [h,along_last]; exact B.upper hc)
  obtain ⟨u,hu,ht⟩ := B.supports_above he hb hbx hby hm
  exact Arch.strict_above hab hbc hu.le (ht _ ha) (ht _ hc)

lemma off (he : e^2 = 1) (ha : a ∈ W) (hx : a ≠ x) (hy : a ≠ y) : e * turn x y a ≠ 0 := by
  intro h
  have ht := B.concave he B.left ha B.right h.ge (by rw [along_first]; exact B.lower_strict ha hx)
    (by rw [along_last]; exact B.upper_strict ha hy)
  simp [h] at ht

lemma inj_aux (he : e^2 = 1) (ha : a ∈ W) (hb : b ∈ W)
    (h : along x y a = along x y b) (h₀ : 0 ≤ e*turn x y a) :
    e*turn x y b ≤ e*turn x y a := by
  by_cases hx : a = x
  · have e' : b = x := by
      by_contra hne
      rw [hx,along_first] at h
      exact (B.lower_strict hb hne).ne h
    rw [hx,e']
  by_cases hy : a = y
  · have e' : b = y := by
      by_contra hne
      rw [hy,along_last] at h
      exact (B.upper_strict hb hne).ne h.symm
    rw [hy,e']
  obtain ⟨u,hu,ht⟩ := B.supports_above he ha hx hy h₀
  have hi := ht _ hb
  rw [h] at hi
  by_contra! hl
  have hh := (sq_lt_sq₀ (sub_nonneg.mpr hu.le)
    (sub_nonneg.mpr (hu.trans hl).le)).mpr (sub_lt_sub_right hl (e*turn x y u))
  linarith only [hi,hh]

lemma inj (he : e^2 = 1) (ha : a ∈ W) (hb : b ∈ W)
    (h : along x y a = along x y b) (ha' : 0 ≤ e*turn x y a) (hb' : 0 ≤ e*turn x y b) :
    a = b := by
  have ht := le_antisymm (B.inj_aux he hb ha h.symm hb') (B.inj_aux he ha hb h ha')
  exact coord_inj B.ne h (mul_left_cancel₀ (by rintro rfl; norm_num at he : e ≠ 0) ht)

end Base
end

section
variable {W : Finset Pt} {x y a b c : Pt} {e : ℝ}
-- Shorten
section
namespace Base
variable (B : Base W x y)
include B

lemma left_slope (he : e^2 = 1) (ha : a ∈ W) (hb : b ∈ W)
    (hga : 0 ≤ e*turn x y a) (hab : along x y a < along x y b) :
    along x y b * (e*turn x y b-e*turn x y a) ≤
      (along x y b-along x y a) * (e*turn x y b) ∧
    (a ≠ x → along x y b * (e*turn x y b-e*turn x y a) <
      (along x y b-along x y a) * (e*turn x y b)) := by
  by_cases h : a = x
  · simp [h]
  have ht := B.concave he B.left ha hb hga
    (by rw [along_first]; exact B.lower_strict ha h) hab
  rw [along_first,turn_first,mul_zero] at ht
  constructor
  · linarith only [ht]
  · intro _; linarith only [ht]

lemma right_slope (he : e^2 = 1) (hb : b ∈ W) (hc : c ∈ W)
    (hgc : 0 ≤ e*turn x y c) (hbc : along x y b < along x y c) :
    (dist x y ^ 2-along x y b) * (e*turn x y b-e*turn x y c) ≤
      (along x y c-along x y b) * (e*turn x y b) ∧
    (c ≠ y → (dist x y ^ 2-along x y b) * (e*turn x y b-e*turn x y c) <
      (along x y c-along x y b) * (e*turn x y b)) := by
  by_cases h : c = y
  · simp [h]
  have ht := B.concave he hb hc B.right hgc hbc
    (by rw [along_last]; exact B.upper_strict hc h)
  rw [along_last,turn_last,mul_zero] at ht
  constructor
  · linarith only [ht]
  · intro _; linarith only [ht]

lemma shorten_left (he : e^2 = 1) (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W)
    (hga : 0 ≤ e*turn x y a) (hgb : 0 ≤ e*turn x y b) (hgc : 0 ≤ e*turn x y c)
    (hab : along x y a < along x y b) (hbc : along x y b < along x y c)
    (hproper : a ≠ x ∨ c ≠ y) (h : e*turn x y a ≤ e*turn x y c) :
    dist b c < dist a c := by
  have h₁ := B.left_slope he ha hb hga hab
  have h₂ := B.right_slope he hb hc hgc hbc
  have hs : 0 < e*turn x y b-e*turn x y a := by
    by_contra! hg
    have hg' : e*turn x y b-e*turn x y c ≤ 0 := by linarith only [hg,h]
    have ht := B.concave he ha hb hc hgb hab hbc
    exact ht.not_ge (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbc.le) hg)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab.le) hg'))
  have hgb' : 0 < e*turn x y b := by linarith only [hs,hga]
  have hl : (e*turn x y b)^2 ≤
      along x y b ^ 2 + 2*along x y b*(dist x y ^ 2-along x y b) := by
    have hd := oriented_dist he x y b y
    rw [along_last,turn_last,mul_zero,sub_zero,dist_comm b y] at hd
    have hh := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr (B.right_le hb)) (sq_nonneg (dist x y))
    nlinarith only [hd,hh]
  have hk := shorter_end (sub_pos.mpr hab) (sub_pos.mpr hbc) ((B.lower ha).trans_lt hab)
    (sub_pos.mpr (hbc.trans_le (B.upper hc))) hgb' hs.le (sub_le_sub_left h _)
    hl h₁.1 h₂.1 (hproper.imp h₁.2 h₂.2)
  have hm : dist x y ^ 2 * dist b c ^ 2 < dist x y ^ 2 * dist a c ^ 2 := by
    rw [← oriented_dist he, ← oriented_dist he]
    nlinarith only [hk]
  exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (lt_of_mul_lt_mul_left hm (sq_nonneg _))

lemma shorten_right (he : e^2 = 1) (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W)
    (hga : 0 ≤ e*turn x y a) (hgb : 0 ≤ e*turn x y b) (hgc : 0 ≤ e*turn x y c)
    (hab : along x y a < along x y b) (hbc : along x y b < along x y c)
    (hproper : a ≠ x ∨ c ≠ y) (h : e*turn x y c ≤ e*turn x y a) :
    dist a b < dist a c := by
  have rev (p : Pt) : -e * turn y x p = e * turn x y p := by rw [turn_rev,neg_mul_neg]
  rw [dist_comm a b,dist_comm a c]
  apply B.flip.shorten_left (sign_neg he) hc hb ha _ _ _ _ _ hproper.symm
  · rwa [rev,rev]
  · rwa [rev]
  · rwa [rev]
  · rwa [rev]
  · simp only [along_rev x y]
    linarith only [hbc]
  · simp only [along_rev x y]
    linarith only [hab]

end Base
end
end

section
variable {W S : Finset Pt} {x y a b c : Pt} {e d r : ℝ} {P : Finset ℝ}
-- CapCount
section
def rankD (P : Finset ℝ) (d : ℝ) := (P.filter (fun t => t ≤ d)).card

lemma rank_step (hd : d ∈ P) (h : r < d) : rankD P r < rankD P d := by
  apply card_lt_card
  exact ⟨fun _ ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2.trans h.le⟩,
    fun hx => h.not_ge (mem_filter.mp (hx (mem_filter.mpr ⟨hd,le_rfl⟩))).2⟩

lemma rank_cap (P : Finset ℝ) (d : ℝ) : rankD P d ≤ P.card :=
  card_le_card (filter_subset _ _)

namespace Base
variable (B : Base W x y)
include B

lemma cap_count (he : e^2 = 1) (H : Spread W P) (S : Finset Pt) (hS : S ⊆ W)
    (hg : ∀ z ∈ S, 0 ≤ e * turn x y z)
    (ha : a ∈ S) (hc : c ∈ S)
    (hm : ∀ z ∈ S, along x y a ≤ along x y z) (hn : ∀ z ∈ S, along x y z ≤ along x y c)
    (hproper : a ≠ x ∨ c ≠ y) :
    S.card ≤ rankD P (dist a c) + 1 := by
  induction S using Finset.strongInductionOn generalizing a c with
  | _ S ih =>
    have inj (u v : Pt) (hu : u ∈ S) (hv : v ∈ S) (h : along x y u = along x y v) :=
      B.inj he (hS hu) (hS hv) h (hg _ hu) (hg _ hv)
    by_cases h : a = c
    · have hle : S.card ≤ 1 := by
        apply card_le_one.mpr
        intro u hu v hv
        rw [← h] at hn
        exact inj _ _ hu hv (le_antisymm ((hn _ hu).trans (hm _ hv)) ((hn _ hv).trans (hm _ hu)))
      omega
    have hd := H.cover _ (hS ha) _ (hS hc) h
    have lmin (u : Pt) (hu : u ∈ S.erase a) : along x y a < along x y u := by
      obtain ⟨h₁,h₂⟩ := mem_erase.mp hu
      exact lt_of_le_of_ne (hm _ h₂) fun h => h₁ (inj _ _ h₂ ha h.symm)
    have lmax (u : Pt) (hu : u ∈ S.erase c) : along x y u < along x y c := by
      obtain ⟨h₁,h₂⟩ := mem_erase.mp hu
      exact lt_of_le_of_ne (hn _ h₂) fun h => h₁ (inj _ _ h₂ hc h)
    rcases le_total (e*turn x y a) (e*turn x y c) with hl | hl
    · have hc' : c ∈ S.erase a := mem_erase.mpr ⟨Ne.symm h,hc⟩
      obtain ⟨b,hb,hb'⟩ := exists_min_image (S.erase a) (along x y) ⟨c,hc'⟩
      have hx := lmin _ hb
      have hbS := (mem_erase.mp hb).2
      have hp : b ≠ x := fun h => hx.not_ge (by rw [h,along_first]; exact B.lower (hS ha))
      have ht : dist b c < dist a c := by
        by_cases hbc : b = c
        · rw [hbc,dist_self]; exact dist_pos.mpr h
        exact B.shorten_left he (hS ha) (hS hbS) (hS hc) (hg _ ha) (hg _ hbS) (hg _ hc)
          hx (lmax _ (mem_erase.mpr ⟨hbc,hbS⟩)) hproper hl
      have hsmall := ih _ (erase_ssubset ha) ((erase_subset _ _).trans hS)
        (fun _ hz => hg _ (mem_erase.mp hz).2) hb hc' hb'
        (fun _ hz => hn _ (mem_erase.mp hz).2) (Or.inl hp)
      have := rank_step hd ht
      have := card_erase_add_one ha
      omega
    · have ha' : a ∈ S.erase c := mem_erase.mpr ⟨h,ha⟩
      obtain ⟨b,hb,hb'⟩ := exists_max_image (S.erase c) (along x y) ⟨a,ha'⟩
      have hx := lmax _ hb
      have hbS := (mem_erase.mp hb).2
      have hp : b ≠ y := fun h => hx.not_ge (by rw [h,along_last]; exact B.upper (hS hc))
      have ht : dist a b < dist a c := by
        by_cases hab : b = a
        · rw [hab,dist_self]; exact dist_pos.mpr h
        exact B.shorten_right he (hS ha) (hS hbS) (hS hc) (hg _ ha) (hg _ hbS) (hg _ hc)
          (lmin _ (mem_erase.mpr ⟨hab,hbS⟩)) hx hproper hl
      have hsmall := ih _ (erase_ssubset hc) ((erase_subset _ _).trans hS)
        (fun _ hz => hg _ (mem_erase.mp hz).2) ha' hb
        (fun _ hz => hm _ (mem_erase.mp hz).2) hb' (Or.inr hp)
      have := rank_step hd ht
      have := card_erase_add_one hc
      omega

lemma bank_rank (he : e^2 = 1) (H : Spread W P) :
    ∃ c ∈ chain W x y e, (bank W x y e).card ≤ rankD P (dist x c) := by
  have hsub : chain W x y e ⊆ W := insert_subset_iff.mpr ⟨B.left,bank_sub⟩
  have h₀ : x ∈ chain W x y e := mem_insert_self _ _
  obtain ⟨c,hc,hc'⟩ := exists_max_image (chain W x y e) (along x y) ⟨x,h₀⟩
  have hcy : c ≠ y := (mem_chain.mp hc).elim (fun h => h.symm ▸ B.ne) bank_ne_right
  have h := B.cap_count he H _ hsub (fun z hz => by
    rcases mem_chain.mp hz with rfl | h
    · simp
    · exact (mem_bank.mp h).2.le) h₀ hc
    (fun _ hz => by rw [along_first]; exact B.lower (hsub hz)) hc' (Or.inr hcy)
  rw [Leaf.chain_card] at h
  exact ⟨c,hc,by omega⟩

lemma bank_bound (he : e^2 = 1) (H : Spread W P) : (bank W x y e).card ≤ P.card := by
  obtain ⟨_,_,h⟩ := B.bank_rank he H
  exact h.trans (rank_cap _ _)

end Base
end
end

section
variable {X W : Finset Pt} {P : Finset ℝ} {x y a p : Pt} {e s D : ℝ}
-- Altman
section
lemma Held.base (H : Held W) (hw : 2 ≤ W.card) :
    ∃ x y, Base W x y ∧ ∀ a ∈ W, ∀ b ∈ W, dist a b ≤ dist x y := by
  obtain ⟨d,hd,hm,_⟩ := diameter_multiplicity_le_card hw
  obtain ⟨x,hx,y,hy,hxy,rfl⟩ := (mem_distSet_iff _ _).mp hd
  exact ⟨x,y,⟨H,hx,hy,hxy,hm x hx,hm y hy⟩,hm⟩

namespace Base

variable (B : Base W x y)
include B

lemma partition (he : e ^ 2 = 1) :
    (bank W x y e).card + (bank W x y (-e)).card + 2 = W.card := by
  have h : bank W x y e ∪ bank W x y (-e) = (W.erase x).erase y := by
    ext p
    simp only [mem_union,mem_bank,neg_mul,neg_pos,mem_erase]
    constructor
    · intro h
      have k : e * turn x y p ≠ 0 := h.elim (fun t => t.2.ne') (fun t => t.2.ne)
      exact ⟨fun hy => k (by simp [hy]),fun hx => k (by simp [hx]),h.elim And.left And.left⟩
    · rintro ⟨hpy,hpx,hp⟩
      exact (B.off he hp hpx hpy).lt_or_gt.elim
        (fun k => Or.inr ⟨hp,k⟩) (fun k => Or.inl ⟨hp,k⟩)
  have hd : Disjoint (bank W x y e) (bank W x y (-e)) := by
    rw [disjoint_left]
    intro p hp hp'
    have h₁ := (mem_bank.mp hp).2
    have h₂ := (mem_bank.mp hp').2
    rw [neg_mul] at h₂
    linarith
  rw [← card_union_of_disjoint hd,h]
  have := card_erase_add_one B.left
  have := card_erase_add_one (show y ∈ W.erase x from mem_erase.mpr ⟨B.ne.symm,B.right⟩)
  omega

lemma bank_strict (_he : e^2 = 1)
    (ha : a ∈ W) (h : 0 < e * turn x y a) :
    (bank W x a e).card < (bank W x y e).card := by
  apply card_lt_card
  constructor
  · intro b hb
    obtain ⟨hbW,hb'⟩ := mem_bank.mp hb
    refine mem_bank.mpr ⟨hbW,?_⟩
    have hua := B.lower ha
    have hub := B.lower hbW
    have hh := mul_pos (sq_pos_of_pos (dist_pos.mpr B.ne)) hb'
    have h' := congrArg (fun t : ℝ => e*t) (turn_transfer x y a b)
    by_contra! h₁
    nlinarith only [hh,h',mul_nonpos_of_nonneg_of_nonpos hua h₁,mul_nonneg h.le hub]
  · intro hsub
    have : a ∈ bank W x a e := hsub (mem_bank.mpr ⟨ha,h⟩)
    simp at this

lemma tight_bank (he : e^2 = 1) (H : Spread W P) (h : P.card ≤ (bank W x y e).card)
    (hglobal : ∀ a ∈ W, ∀ b ∈ W, dist a b ≤ dist x y) :
    ∃ z ∈ bank W x y e, Base W x z := by
  obtain ⟨z,hz,hr⟩ := B.bank_rank he H
  have hzne : z ≠ y := (mem_chain.mp hz).elim (fun h => h.symm ▸ B.ne) bank_ne_right
  have hzm : z ∈ W := (mem_chain.mp hz).elim (fun h => h.symm ▸ B.left) (fun h => bank_sub h)
  have heq : dist x z = dist x y := by
    by_contra hn
    have hd := H.cover _ B.left _ B.right B.ne
    have hl := rank_step hd (lt_of_le_of_ne (B.left_le hzm) hn)
    exact hl.not_ge ((rank_cap _ _).trans (h.trans hr))
  have hxz : x ≠ z := dist_pos.mp (heq.symm ▸ dist_pos.mpr B.ne)
  exact ⟨z,(mem_chain.mp hz).resolve_left hxz.symm,B.held,B.left,hzm,hxz,
    fun _ ha => (B.left_le ha).trans_eq heq.symm,
    fun _ ha => (hglobal _ hzm _ ha).trans_eq heq.symm⟩

lemma other_bank (he : e^2 = 1) (H : Spread W P) (h : P.card ≤ (bank W x y e).card)
    (hglobal : ∀ a ∈ W, ∀ b ∈ W, dist a b ≤ dist x y) :
    (bank W x y (-e)).card < P.card := by
  obtain ⟨z,hz,B'⟩ := B.tight_bank he H h hglobal
  have ht : 0 < -e*turn x z y := by
    rw [turn_swap,neg_mul_neg]
    exact (mem_bank.mp hz).2
  exact (B'.bank_strict (sign_neg he) B.right ht).trans_le (B'.bank_bound (sign_neg he) H)

end Base

/-- The distance lower bound of Altman for finite sets in strictly convex
position, proved here for the disk-supported formulation. -/
theorem Held.altman (B : Held W) (H : Spread W P) : W.card ≤ 2*P.card+1 := by
  by_cases hw : 2 ≤ W.card
  · obtain ⟨x,y,B',hglobal⟩ := B.base hw
    have he : (1:ℝ)^2 = 1 := by norm_num
    have hp := B'.partition he
    have h₁ := B'.bank_bound he H
    have h₂ := B'.bank_bound (sign_neg he) H
    by_contra! h
    have h₃ := B'.other_bank he H (by omega) hglobal
    omega
  omega

/-- No configuration with a single vertex meeting all diameters can fail H1. -/
theorem Hub.impossible (H : Hub X D s p) : False := by
  have held : Held (trim X p D) := by
    intro a ha
    obtain ⟨u,hu,he⟩ := H.reached (trim_sub ha)
    exact ⟨u,fun _ hz => (H.trim_limit hz hu).trans_eq he.symm⟩
  have sp : Spread (trim X p D) (smaller X D s) := by
    refine ⟨fun _ hd => pos_of_mem_distSet (mem_smaller.mp hd).2.2,?_⟩
    intro a ha b hb hne
    exact mem_smaller.mpr ⟨H.trim_no_edge ha hb,
      ((H.trim_limit ha (trim_subset hb)).trans_lt H.gap).ne,
      realize (trim_subset ha) (trim_subset hb) hne⟩
  have := held.altman sp
  have := H.trim_size
  have := H.palette_small
  omega
end
end

section
variable {X V W : Finset Pt} {x y p q a : Pt} {D s d : ℝ}
-- Layers
section
/-- Cross incidences with the first endpoint in V and second in W. -/
def betweenCount (V W : Finset Pt) (d : ℝ) := ∑ v ∈ V, (shell W v d).card

lemma between_comm (V W : Finset Pt) (d : ℝ) : betweenCount V W d = betweenCount W V d := by
  unfold betweenCount shell
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro v _
  rw [dist_comm]

lemma split_mult (hv : V ⊆ X) (hd : 0 < d) :
    distMult X d = distMult V d + distMult (X \ V) d + betweenCount V (X \ V) d := by
  have deg (A : Finset Pt) : 2 * distMult A d = ∑ a ∈ A, (shell A a d).card :=
    two_mul_edgeCount_eq_sum_deg A d hd
  let W := X \ V
  have hu : V ∪ W = X := union_sdiff_of_subset hv
  have hdis : Disjoint V W := disjoint_sdiff_self_right
  have part (x : Pt) : (shell X x d).card = (shell V x d).card + (shell W x d).card := by
    have hh : shell X x d = shell V x d ∪ shell W x d := by
      unfold shell
      rw [← filter_union,hu]
    rw [hh, card_union_of_disjoint (hdis.mono shell_sub shell_sub)]
  have split : (∑ z ∈ X, (shell X z d).card) = (∑ z ∈ V, (shell X z d).card) +
      ∑ z ∈ W, (shell X z d).card := by
    rw [← sum_union hdis,hu]
  have hh := deg X
  rw [split] at hh
  simp only [part,sum_add_distrib] at hh
  have he : (∑ w ∈ W, (shell V w d).card) = ∑ v ∈ V, (shell W v d).card := between_comm W V d
  change distMult X d = distMult V d + distMult W d + ∑ v ∈ V, (shell W v d).card
  rw [he,← deg V,← deg W] at hh
  omega

def rest (X : Finset Pt) (D : ℝ) := X \ active X D
def rim (X : Finset Pt) (D s : ℝ) := rest X D ∩ active X s

@[simp] lemma mem_rest : x ∈ rest X D ↔ x ∈ X ∧ x ∉ active X D := mem_sdiff
@[simp] lemma mem_rim : x ∈ rim X D s ↔ x ∈ rest X D ∧ x ∈ active X s := mem_inter

lemma rest_sub : rest X D ⊆ X := sdiff_subset
lemma rim_sub : rim X D s ⊆ rest X D := inter_subset_left
lemma rim_subset : rim X D s ⊆ X := rim_sub.trans rest_sub
lemma active_out (h : x ∈ active X D) : x ∉ rest X D := fun h' => (mem_rest.mp h').2 h
lemma active_rim_out (h : x ∈ active X D) : x ∉ rim X D s := fun h' => active_out h (rim_sub h')

lemma card_rest (X : Finset Pt) (D : ℝ) :
    (active X D).card + (rest X D).card = X.card := by
  unfold rest
  rw [card_sdiff_of_subset active_sub]
  have := card_le_card (active_sub (X := X) (d := D))
  omega

namespace Top
variable (T : Top X D s)
include T

lemma rest_limit (hx : x ∈ rest X D) (hy : y ∈ X) : dist x y ≤ s := by
  obtain ⟨hx,hx'⟩ := mem_rest.mp hx
  exact T.cap _ hx _ hy (fun h => hx' (mem_active.mpr ⟨hx,y,hy,h⟩))

lemma rim_held : Held (rim X D s) := by
  intro p hp
  obtain ⟨_,u,hu,he⟩ := mem_active.mp (mem_rim.mp hp).2
  exact ⟨u,fun _ hz => (T.rest_limit (rim_sub hz) hu).trans_eq he.symm⟩

lemma rim_lens (hx : x ∈ rest X D) (hy : y ∈ rest X D) (h : dist x y = s) :
    Lens X (rim X D s) s x y := by
  refine ⟨T.positive,rim_subset,?_,?_,h,fun _ ha _ hb => T.rest_limit (rim_sub ha) hb,?_⟩
  · exact mem_rim.mpr ⟨hx,mem_active.mpr ⟨rest_sub hx,y,rest_sub hy,h⟩⟩
  · exact mem_rim.mpr ⟨hy,mem_active.mpr ⟨rest_sub hy,x,rest_sub hx,(dist_comm _ _).trans h⟩⟩
  exact fun _ ha => (mem_active.mp (mem_rim.mp ha).2).2

lemma decomposition :
    distMult X s = distMult (active X D) s + distMult (rest X D) s +
        betweenCount (active X D) (rest X D) s := split_mult active_sub T.positive

lemma rim_altman (h : ∀ x ∈ rest X D, ∀ y ∈ rest X D, dist x y ≠ s) :
    (rim X D s).card ≤ 2 * (smaller X D s).card + 1 := by
  apply T.rim_held.altman
  refine ⟨fun _ hd => pos_of_mem_distSet (mem_smaller.mp hd).2.2,?_⟩
  intro a ha b hb hn
  exact mem_smaller.mpr ⟨h _ (rim_sub ha) _ (rim_sub hb),
    ((T.rest_limit (rim_sub ha) (rim_subset hb)).trans_lt T.gap).ne,
    realize (rim_subset ha) (rim_subset hb) hn⟩

end Top
end
end

section
variable {X W : Finset Pt} {x y a b c z : Pt} {D s : ℝ}
-- Triangle
section
lemma triangle_orientation (hab : dist a b = D) (hac : dist a c = D) (hbc : dist b c = D)
    (haz : dist a z = s) (hbz : dist b z = s) (hcz : dist c z ≤ s)
    (hp : 0 < D) : 0 < turn a b c * turn a b z := by
  have hc := along_eq a b c
  have hz := along_eq a b z
  rw [hab,hac,hbc] at hc
  rw [hab,haz,hbz] at hz
  have h₁ := coords a b c
  have h₂ := coords a b z
  have h₃ := coords_dist a b c z
  have ec : along a b c = D^2/2 := by linarith only [hc]
  have ez : along a b z = D^2/2 := by linarith only [hz]
  rw [hab,hac,ec] at h₁
  rw [hab,haz,ez] at h₂
  rw [hab,ec,ez] at h₃
  have hh := mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ dist_nonneg (dist_nonneg.trans hcz)).mpr hcz) (sq_nonneg D)
  nlinarith only [h₁,h₂,h₃,hh,sq_pos_of_pos (sq_pos_of_pos hp)]

lemma triangle_pair (hab : dist a b = D) (hac : dist a c = D) (hbc : dist b c = D)
    (hc : ∀ z ∈ W, dist c z ≤ s) (hp : 0 < D) :
    (shell W a s ∩ shell W b s).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨⟨huW,hau⟩,_,hbu⟩ := show (u ∈ W ∧ dist a u = s) ∧ u ∈ W ∧ dist b u = s by
    simpa using hu
  obtain ⟨⟨hvW,hav⟩,_,hbv⟩ := show (v ∈ W ∧ dist a v = s) ∧ v ∈ W ∧ dist b v = s by
    simpa using hv
  apply eq_of_radii_on_side (ne_of_length hab hp) (hau.trans hav.symm) (hbu.trans hbv.symm)
  have h := mul_pos (triangle_orientation hab hac hbc hau hbu (hc _ huW) hp)
    (triangle_orientation hab hac hbc hav hbv (hc _ hvW) hp)
  rw [mul_mul_mul_comm, ← sq] at h
  exact (pos_of_mul_pos_right h (sq_nonneg _)).le

lemma three_cover {α : Type*} [DecidableEq α] (A B C S : Finset α)
    (ha : A ⊆ S) (hb : B ⊆ S) (hc : C ⊆ S)
    (hab : (A ∩ B).card ≤ 1) (hac : (A ∩ C).card ≤ 1) (hbc : (B ∩ C).card ≤ 1) :
    A.card+B.card+C.card ≤ S.card + 3 := by
  have h₀ := card_le_card (union_subset (union_subset ha hb) hc)
  have h₁ := card_union_add_card_inter A B
  have h₂ := card_union_add_card_inter (A ∪ B) C
  rw [union_inter_distrib_right] at h₂
  have h₃ := card_union_le (A ∩ C) (B ∩ C)
  omega

structure Triangle (X : Finset Pt) (D s : ℝ) (a b c : Pt) : Prop extends Top X D s where
  ha : a ∈ X
  hb : b ∈ X
  hc : c ∈ X
  ab : dist a b = D
  ac : dist a c = D
  bc : dist b c = D

namespace Triangle
variable (G : Triangle X D s a b c)
include G

lemma pins : ({a,b,c} : Finset Pt) ⊆ active X D := by
  refine insert_subset_iff.mpr ⟨mem_active.mpr ⟨G.ha,b,G.hb,G.ab⟩,?_⟩
  exact insert_subset_iff.mpr ⟨mem_active.mpr ⟨G.hb,c,G.hc,G.bc⟩,
    singleton_subset_iff.mpr (mem_active.mpr ⟨G.hc,a,G.ha,(dist_comm _ _).trans G.ac⟩)⟩

lemma no_inner (hx : x ∈ rest X D) (hy : y ∈ rest X D) : dist x y ≠ s := by
  intro h
  have L := G.rim_lens hx hy h
  have ha := G.pins (mem_insert_self a _)
  have hb := G.pins (mem_insert_of_mem (mem_insert_self b _))
  have hc := G.pins (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c)))
  obtain ⟨e,he,h₁,h₂⟩ := L.choose_sign G.ha G.hb (active_rim_out ha) (active_rim_out hb)
    (G.gap.le.trans_eq G.ab.symm)
  have ne (z : Pt) (hz : z ∈ active X D) : z ≠ x ∧ z ≠ y :=
    ⟨fun h => active_out hz (h ▸ hx),fun h => active_out hz (h ▸ hy)⟩
  have h₃ := L.cut_aux he G.ha G.hc (ne _ ha).1 (ne _ ha).2 (ne _ hc).1 (ne _ hc).2
    (G.gap.le.trans_eq G.ac.symm) h₁.le
  have h₄ := L.cut_aux (sign_neg he) G.hb G.hc (ne _ hb).1 (ne _ hb).2 (ne _ hc).1 (ne _ hc).2
    (G.gap.le.trans_eq G.bc.symm) (by rw [neg_mul]; exact neg_nonneg.mpr h₂.le)
  rw [neg_mul,neg_lt_zero] at h₄
  exact h₃.not_ge h₄.le

lemma across : betweenCount {a,b,c} (rest X D) s ≤ (rest X D).card+3 := by
  have hba := (dist_comm _ _).trans G.ab
  have hca := (dist_comm _ _).trans G.ac
  have hcb := (dist_comm _ _).trans G.bc
  have lim (u : Pt) (hu : u ∈ X) (z : Pt) (hz : z ∈ rest X D) : dist u z ≤ s :=
    (dist_comm _ _).trans_le (G.rest_limit hz hu)
  have h := three_cover _ _ _ (rest X D) shell_sub shell_sub shell_sub
    (triangle_pair G.ab G.ac G.bc (lim c G.hc) G.pos)
    (triangle_pair G.ac G.ab hcb (lim b G.hb) G.pos)
    (triangle_pair G.bc hba hca (lim a G.ha) G.pos)
  have nab := ne_of_length G.ab G.pos
  have nac := ne_of_length G.ac G.pos
  have nbc := ne_of_length G.bc G.pos
  simpa [betweenCount,nab,nac,nbc,add_assoc] using h

lemma not_just_triangle (h : active X D = {a,b,c}) : False := by
  have hn : distMult (active X D) s = 0 := by
    apply empty_mult G.positive
    rw [h]
    have hba := (dist_comm _ _).trans G.ab
    have hca := (dist_comm _ _).trans G.ac
    have hcb := (dist_comm _ _).trans G.bc
    have hab := G.ab
    have hac := G.ac
    have hbc := G.bc
    simp only [mem_insert,mem_singleton]
    rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) <;>
      first | exact fun h => G.gap.ne (h.symm.trans (by assumption))
            | rw [dist_self]; exact G.positive.ne
  have he := G.decomposition
  rw [hn,empty_mult G.positive (fun _ hx _ hy => G.no_inner hx hy), h] at he
  have hcard := card_rest X D
  have nab := ne_of_length G.ab G.pos
  have nac := ne_of_length G.ac G.pos
  have nbc := ne_of_length G.bc G.pos
  rw [h] at hcard
  simp [nab,nac,nbc] at hcard
  have := G.across
  have := G.many
  omega

end Triangle
end
end

-- Disjoint
section
/-- Two diameter pairs with four different endpoints. -/
structure TwoBars (X : Finset Pt) (D : ℝ) (a b c d : Pt) : Prop where
  ha : a ∈ X
  hb : b ∈ X
  hc : c ∈ X
  hd : d ∈ X
  ab : dist a b = D
  cd : dist c d = D
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d

variable {X : Finset Pt} {D s : ℝ} {a b c d : Pt}

lemma Top.avoid (T : Top X D s) (ha : a ∈ X) :
    ∃ x ∈ X.erase a, ∃ y ∈ X.erase a, dist x y = D := by
  by_contra! h
  exact Hub.impossible (X := X) (p := a) ⟨T,ha, fun _ hx _ hy =>
    T.cap _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2 (h _ hx _ hy)⟩

theorem Bad.disjoint (B : Bad X D) : ∃ a b c d, TwoBars X D a b c d := by
  obtain ⟨s,T⟩ := B.top
  by_contra! hn
  have touch (u v x y : Pt) (hu : u ∈ X) (hv : v ∈ X) (hx : x ∈ X) (hy : y ∈ X)
      (huv : dist u v = D) (hxy : dist x y = D) : u = x ∨ u = y ∨ v = x ∨ v = y := by
    by_contra! h
    exact hn u v x y ⟨hu,hv,hx,hy,huv,hxy,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  have extend (u v : Pt) (hu : u ∈ X) (hv : v ∈ X) (huv : dist u v = D) :
      ∃ w ∈ X, u ≠ w ∧ dist v w = D := by
    obtain ⟨x,hx,y,hy,hxy⟩ := T.avoid hu
    obtain ⟨hxu,hx⟩ := mem_erase.mp hx
    obtain ⟨hyu,hy⟩ := mem_erase.mp hy
    rcases ((touch u v x y hu hv hx hy huv hxy).resolve_left hxu.symm).resolve_left hyu.symm
        with rfl | rfl
    · exact ⟨y,hy,hyu.symm,hxy⟩
    · exact ⟨x,hx,hxu.symm,(dist_comm _ _).trans hxy⟩
  obtain ⟨a,ha,b,hb,hab,hab'⟩ := (mem_distSet_iff X _).mp B.mem
  obtain ⟨c,hc,hac,hbc'⟩ := extend _ _ ha hb hab'
  obtain ⟨d,hd,hbd,had'⟩ := extend _ _ hb ha ((dist_comm _ _).trans hab')
  have hcd : c = d := by
    have := touch b c a d hb hc ha hd hbc' had'
    exact ((this.resolve_left hab.symm).resolve_left hbd).resolve_left hac.symm
  subst d
  have G : Triangle X D s a b c := ⟨T,ha,hb,hc,hab',had',hbc'⟩
  apply G.not_just_triangle
  apply Subset.antisymm _ G.pins
  intro x hx
  obtain ⟨hx,y,hy,hxy⟩ := mem_active.mp hx
  simp only [mem_insert,mem_singleton]
  by_contra! h
  have r₁ := ((touch x y a b hx hy ha hb hxy G.ab).resolve_left h.1).resolve_left h.2.1
  have r₂ := ((touch x y a c hx hy ha hc hxy G.ac).resolve_left h.1).resolve_left h.2.2
  have r₃ := ((touch x y b c hx hy hb hc hxy G.bc).resolve_left h.2.1).resolve_left h.2.2
  have hbc := ne_of_length G.bc B.pos
  rcases r₁ with rfl | rfl
  · exact r₃.elim hab hac
  · exact r₂.elim hab.symm hbc

/-- Unconditional first-question result for all configurations with pairwise
intersecting diametral pairs, stated using the original multiplicity. -/
theorem first_intersecting (hX : 5 ≤ X.card)
    (h : ∀ D, (∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D) → ∀ a b c d, ¬ TwoBars X D a b c d) :
    2 ≤ (OMA.S_erdos_132.rareDistances X).card := by
  by_contra hn
  obtain ⟨D,B⟩ := bad_of_failure hX hn
  obtain ⟨a,b,c,d,t⟩ := B.disjoint
  exact h D B.bound a b c d t
end

section
variable {W : Finset Pt} {x y z a b c d : Pt}
-- Cyclic
section
lemma Held.subset (H : Held W) {V : Finset Pt} (h : V ⊆ W) : Held V := by
  intro a ha
  obtain ⟨u,hu⟩ := H a (h ha)
  exact ⟨u,fun _ hz => hu _ (h hz)⟩

lemma Held.expose (H : Held W) (hx : x ∈ W) :
    ∃ u : Pt, ∀ a ∈ W, x ≠ a → 0 < along x u a := by
  obtain ⟨u,hu⟩ := H _ hx
  refine ⟨u, fun a ha hne => strict_along ?_ hne⟩
  rw [dist_comm u a]
  exact hu _ ha

lemma area_relation (x u a b c : Pt) :
    turn x a b * along x u c + turn x b c * along x u a =
    turn x a c * along x u b := by
  simp only [turn,det2,along,inner_pt,PiLp.sub_apply]
  ring

lemma positive_turn_ne (h : 0 < turn x y z) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨?_,?_,?_⟩ <;> intro e <;> rw [e] at h <;> simp [turn_cycle y y] at h

lemma next_turn (h : 0 < turn x y z) : 0 < turn y z x := by rwa [← turn_cycle]

lemma rev_turn (h : 0 < turn x y z) : turn y x z < 0 := by rw [turn_rev,neg_lt_zero]; exact h

lemma turn_of_neg (h : turn x y z < 0) : 0 < turn y x z := by rw [turn_rev,neg_pos]; exact h

namespace Held
variable (H : Held W)
include H

lemma trans (hx : x ∈ W) (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W)
    (h : 0 < turn x a b) (h' : 0 < turn x b c) : 0 < turn x a c := by
  obtain ⟨u,hu⟩ := H.expose hx
  have hu' := hu b hb (positive_turn_ne h).2.1
  have hv := add_pos (mul_pos h (hu c hc (positive_turn_ne h').2.1))
    (mul_pos h' (hu a ha (positive_turn_ne h).1))
  rw [area_relation] at hv
  exact pos_of_mul_pos_left hv hu'.le

lemma middle (hx : x ∈ W) (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W)
    (h : 0 < turn x a b) (h' : 0 < turn x b c) : 0 < turn a b c :=
  next_turn (next_turn (H.trans hb hc hx ha (next_turn h') (next_turn (next_turn h))))

lemma collinear (hx : x ∈ W) (ha : a ∈ W) (hb : b ∈ W)
    (hxa : x ≠ a) (hxb : x ≠ b) (hz : turn x a b = 0)
    (h : 0 < turn x a c) : 0 < turn x b c := by
  obtain ⟨u,hu⟩ := H.expose hx
  have hh := area_relation x u a b c
  rw [hz,zero_mul,zero_add] at hh
  exact pos_of_mul_pos_left (hh.symm ▸ mul_pos h (hu _ hb hxb)) (hu _ ha hxa).le

lemma general (hx : x ∈ W) (ha : a ∈ W) (hb : b ∈ W)
    (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) : turn x a b ≠ 0 := by
  intro h
  let u := mkPt (x 0 - (a 1 - x 1)) (x 1 + (a 0 - x 0))
  have ht : 0 < turn x a u := by
    have e : turn x a u = dist x a ^ 2 := by
      simp only [u,turn,det2,PiLp.sub_apply,mkPt_zero,mkPt_one,dist_sq_pt]
      ring
    rw [e]; exact sq_pos_of_pos (dist_pos.mpr hxa)
  have h' := H.collinear hx ha hb hxa hxb h ht
  have h₁ : turn a b x = 0 := by rw [← turn_cycle, h]
  have h₂ : turn b x a = 0 := by rw [← turn_cycle, h₁]
  obtain ⟨v,hv⟩ := H.expose ha
  have e₁ := area_relation a v b x u
  rw [h₁,zero_mul,zero_add] at e₁
  have n₁ := mul_neg_of_neg_of_pos (rev_turn ht) (hv _ hb hab)
  rw [e₁] at n₁
  have t₁ := neg_of_mul_neg_left n₁ (hv _ hx hxa.symm).le
  obtain ⟨w,hw⟩ := H.expose hb
  have e₂ := area_relation b w x a u
  rw [h₂,zero_mul,zero_add] at e₂
  have n₂ := mul_neg_of_neg_of_pos (rev_turn h') (hw _ ha hab.symm)
  rw [← e₂,turn_rev b a] at n₂
  exact n₂.not_ge (mul_nonneg (neg_nonneg.mpr t₁.le) (hw _ hx hxb.symm).le)

end Held

/-- Vertices of the open, oriented arc from x to y. -/
def arc (W : Finset Pt) (x y : Pt) := bank W x y (-1)

@[simp] lemma mem_arc : z ∈ arc W x y ↔ z ∈ W ∧ 0 < turn x z y := by
  simp only [arc,mem_bank,neg_one_mul,turn_swap x y z,neg_neg]

lemma arc_sub : arc W x y ⊆ W := bank_sub

def steps (W : Finset Pt) (x y : Pt) : ℕ := (arc W x y).card + 1

lemma steps_pos (W : Finset Pt) (x y : Pt) : 0 < steps W x y := Nat.succ_pos _

lemma mem_arc_ne (h : z ∈ arc W x y) : z ≠ x ∧ z ≠ y :=
  ⟨bank_ne_left h,bank_ne_right h⟩

namespace Held
variable (H : Held W)
include H

lemma complement (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y) :
    steps W x y + steps W y x = W.card := by
  have hu : arc W x y ∪ arc W y x = (W.erase x).erase y := by
    ext z
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · exact mem_erase.mpr ⟨(mem_arc_ne h).2,mem_erase.mpr ⟨(mem_arc_ne h).1,arc_sub h⟩⟩
      · exact mem_erase.mpr ⟨(mem_arc_ne h).1,mem_erase.mpr ⟨(mem_arc_ne h).2,arc_sub h⟩⟩
    · intro h
      obtain ⟨hzy,h⟩ := mem_erase.mp h
      obtain ⟨hzx,hz⟩ := mem_erase.mp h
      rcases (H.general hx hz hy hzx.symm hxy hzy).lt_or_gt with k | k
      · exact mem_union_right _ (mem_arc.mpr ⟨hz,next_turn (next_turn (turn_of_neg k))⟩)
      exact mem_union_left _ (mem_arc.mpr ⟨hz,k⟩)
  have hd : Disjoint (arc W x y) (arc W y x) := by
    rw [disjoint_left]
    intro z hz hz'
    exact (rev_turn (mem_arc.mp hz).2).not_ge (next_turn (mem_arc.mp hz').2).le
  have h := card_union_of_disjoint hd
  rw [hu] at h
  have := card_erase_add_one hx
  have := card_erase_add_one (mem_erase.mpr ⟨hxy.symm,hy⟩)
  unfold steps
  omega

end Held
end

-- Steps
section
namespace Held
variable (H : Held W)
include H

lemma split_arc (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) (h : 0 < turn x z y) :
    arc W x y = insert z (arc W x z ∪ arc W z y) := by
  ext a
  constructor
  · intro ha
    obtain ⟨ha,ht⟩ := mem_arc.mp ha
    by_cases haz : a = z
    · exact mem_insert.mpr (Or.inl haz)
    have h₁ := (positive_turn_ne ht).1
    have h₂ := (positive_turn_ne h).1
    apply mem_insert_of_mem
    rcases (H.general hx ha hz h₁ h₂ haz).lt_or_gt with l | l
    · have hza : 0 < turn x z a := by rwa [turn_swap,neg_pos]
      exact mem_union_right _ (mem_arc.mpr ⟨ha,H.middle hx hz ha hy hza ht⟩)
    · exact mem_union_left _ (mem_arc.mpr ⟨ha,l⟩)
  · intro ha
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_arc.mpr ⟨hz,h⟩
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨ha,ht⟩ := mem_arc.mp ha
      exact mem_arc.mpr ⟨ha,H.trans hx ha hz hy ht h⟩
    · obtain ⟨ha,ht⟩ := mem_arc.mp ha
      exact mem_arc.mpr ⟨ha,next_turn (next_turn (H.middle hz ha hy hx ht (next_turn h)))⟩

lemma steps_add (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) (h : 0 < turn x z y) :
    steps W x z + steps W z y = steps W x y := by
  have hd : Disjoint (arc W x z) (arc W z y) := by
    rw [disjoint_left]
    intro a ha ha'
    obtain ⟨ha,ht⟩ := mem_arc.mp ha
    have ht' := H.trans hz ha hy hx (mem_arc.mp ha').2 (next_turn h)
    exact (rev_turn (next_turn ht)).not_ge ht'.le
  have hn : z ∉ arc W x z ∪ arc W z y := by
    intro h
    exact (mem_union.mp h).elim (fun h => (mem_arc_ne h).2 rfl) (fun h => (mem_arc_ne h).1 rfl)
  unfold steps
  rw [H.split_arc hx hy hz h,card_insert_of_notMem hn,card_union_of_disjoint hd]
  omega

lemma steps_lt (hx : x ∈ W) (ha : a ∈ W) (hb : b ∈ W) (h : 0 < turn x a b) :
    steps W x a < steps W x b := by
  rw [← H.steps_add hx hb ha h]
  exact Nat.lt_add_of_pos_right (steps_pos _ _ _)

lemma turn_steps (hx : x ∈ W) (ha : a ∈ W) (hb : b ∈ W) (hxa : x ≠ a) (hxb : x ≠ b) :
    0 < turn x a b ↔ steps W x a < steps W x b := by
  refine ⟨H.steps_lt hx ha hb,fun h => ?_⟩
  have hab : a ≠ b := by intro he; rw [he] at h; exact lt_irrefl _ h
  rcases (H.general hx ha hb hxa hxb hab).lt_or_gt with l | l
  · exact (h.not_ge (H.steps_lt hx hb ha (by rwa [turn_swap, neg_pos])).le).elim
  exact l

lemma step_injective (hx : x ∈ W) (ha : a ∈ W) (hb : b ∈ W) (hxa : x ≠ a) (hxb : x ≠ b)
    (he : steps W x a = steps W x b) : a = b := by
  by_contra h
  rcases (H.general hx ha hb hxa hxb h).lt_or_gt with l | l
  · exact (H.steps_lt hx hb ha (by rwa [turn_swap,neg_pos])).ne he.symm
  exact (H.steps_lt hx ha hb l).ne he

lemma step_exists (hx : x ∈ W) {i : ℕ} (hi : 0 < i) (hw : i < W.card) :
    ∃ a ∈ W, x ≠ a ∧ steps W x a = i := by
  have hi' : i ∈ Ico 1 W.card := mem_Ico.mpr ⟨hi,hw⟩
  have hinj : Set.InjOn (steps W x) ↑(W.erase x) := by
    intro a ha b hb he
    obtain ⟨ha',ha⟩ := mem_erase.mp ha
    obtain ⟨hb',hb⟩ := mem_erase.mp hb
    exact H.step_injective hx ha hb ha'.symm hb'.symm he
  have hsub : (W.erase x).image (steps W x) ⊆ Ico 1 W.card := by
    intro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    obtain ⟨hneq,hz⟩ := mem_erase.mp hz
    have := H.complement hx hz hneq.symm
    have := steps_pos W z x
    exact mem_Ico.mpr ⟨steps_pos _ _ _,by omega⟩
  have he := eq_of_subset_of_card_le hsub (by
    rw [card_image_of_injOn hinj,card_erase_of_mem hx,Nat.card_Ico])
  obtain ⟨a,ha,ha'⟩ := mem_image.mp (he.symm ▸ hi' : i ∈ (W.erase x).image (steps W x))
  exact ⟨a,(mem_erase.mp ha).2,(mem_erase.mp ha).1.symm,ha'⟩

lemma steps_mod (hx : x ∈ W) (ha : a ∈ W) (hb : b ∈ W) (hxa : x ≠ a) (hxb : x ≠ b)
    (hab : a ≠ b) :
    steps W x a + steps W a b = steps W x b ∨
    steps W x a + steps W a b = W.card + steps W x b := by
  rcases (H.general hx ha hb hxa hxb hab).lt_or_gt with l | l
  · have := H.steps_add hx ha hb (by rwa [turn_swap, neg_pos])
    have := H.complement ha hb hab
    exact Or.inr (by omega)
  exact Or.inl (H.steps_add hx hb ha l)

end Held
end
end

section
variable {W : Finset Pt} {x y z a b c d : Pt} {t : ℝ}
-- Monge
section
lemma strict_triangle (h : turn x y z ≠ 0) : dist x y < dist x z + dist z y := by
  apply lt_of_le_of_ne (dist_triangle _ _ _)
  intro he
  have hh := along_eq x y z
  rw [dist_comm z y] at he
  rw [he] at hh
  have ha : along x y z = (dist x z+dist y z)*dist x z := by nlinarith only [hh]
  have ht := coords x y z
  rw [ha,he,mul_pow] at ht
  exact h (sq_eq_zero_iff.mp (by linarith only [ht]))

def blend (x y : Pt) (t : ℝ) : Pt :=
  mkPt ((1-t)*x 0+t*y 0) ((1-t)*x 1+t*y 1)

lemma blend_length (x y : Pt) (h : 0 ≤ t) :
    dist x (blend x y t) = t * dist x y := by
  have he : dist x (blend x y t)^2 = (t * dist x y)^2 := by
    rw [mul_pow,dist_sq_pt,dist_sq_pt,blend,mkPt_zero,mkPt_one]
    ring
  have hn := mul_nonneg h (dist_nonneg (x := x) (y := y))
  exact le_antisymm ((sq_le_sq₀ dist_nonneg hn).mp he.le) ((sq_le_sq₀ hn dist_nonneg).mp he.ge)

lemma blend_sum (x y : Pt) (h : 0 ≤ t) (h' : t ≤ 1) :
    dist x (blend x y t) + dist (blend x y t) y = dist x y := by
  have he : blend x y t = blend y x (1-t) := by
    unfold blend
    congr 1 <;> ring
  rw [blend_length x y h,he,dist_comm (blend _ _ _) y,blend_length _ _ (sub_nonneg.mpr h'),dist_comm y x]
  ring

lemma crossing_length
    (habc : 0 < turn a b c) (hbcd : 0 < turn b c d)
    (hcda : 0 < turn c d a) (hdab : 0 < turn d a b) :
    dist a b + dist c d < dist a c + dist b d := by
  let M := turn a b c + turn c d a
  have hm : 0 < M := add_pos habc hcda
  have he : M = turn b c d + turn d a b := by
    simp only [M,turn,det2,PiLp.sub_apply]
    ring
  have ht := div_pos hdab hm
  have ht' : turn d a b / M ≤ 1 := (div_le_one hm).mpr (by rw [he];linarith)
  have hu := div_pos habc hm
  have hu' : turn a b c / M ≤ 1 := (div_le_one hm).mpr (le_add_of_nonneg_right hcda.le)
  let z := blend a c (turn d a b / M)
  have h₁ : dist a z + dist z c = dist a c := blend_sum _ _ ht.le ht'
  have h₂ : dist b z + dist z d = dist b d := by
    have hz : z = blend b d (turn a b c / M) := by
      unfold z blend
      congr 1 <;> field_simp <;> simp only [M,turn,det2,PiLp.sub_apply] <;> ring
    rw [hz]
    exact blend_sum _ _ hu.le hu'
  have h₃ : turn a b z = (turn d a b / M)*turn a b c := by
    simp only [z,turn,det2,PiLp.sub_apply,blend,mkPt_zero,mkPt_one]
    ring
  have ht₁ := strict_triangle (ne_of_eq_of_ne h₃ (mul_pos ht habc).ne')
  have ht₂ := dist_triangle c z d
  rw [dist_comm z b] at ht₁
  rw [dist_comm c z] at ht₂
  linarith only [h₁,h₂,ht₁,ht₂]

lemma Held.monge (H : Held W) (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) (hd : d ∈ W)
    (h : 0 < turn a b c) (h' : 0 < turn a c d) :
    dist a b + dist c d < dist a c + dist b d ∧
    dist b c + dist d a < dist a c + dist b d := by
  have h₁ := H.middle ha hb hc hd h h'
  have h₂ := next_turn h'
  have h₃ := next_turn (next_turn (H.trans ha hb hc hd h h'))
  refine ⟨crossing_length h h₁ h₂ h₃,?_⟩
  have hh := crossing_length h₁ h₂ h₃ h
  rw [dist_comm c a, add_comm (dist b d)] at hh
  exact hh
end
end

section
variable {W : Finset Pt} {x y a b z : Pt} {P : Finset ℝ} {e : ℝ}
-- Subrank
section
lemma bank_flip (W : Finset Pt) (x y : Pt) : bank W x y 1 = arc W y x := by
  ext a
  simp only [mem_bank,mem_arc,one_mul,turn_cycle x y a]

namespace Base
variable (B : Base W x y)
include B

lemma step_bound (H : Spread W P) : steps W x y ≤ P.card+1 :=
  Nat.add_le_add_right (B.bank_bound (by norm_num : (-1:ℝ)^2=1) H) 1

lemma cut_rank (H : Spread W P) (he : e^2 = 1) (hz : z ∈ bank W x y e)
    (hsub : bank W x z e ⊆ bank W x y e) :
    (bank W x z e).card + 1 ≤ rankD P (dist x z) := by
  have hzW := bank_sub hz
  have ht := (mem_bank.mp hz).2
  let S := insert x (insert z (bank W x z e))
  have sub : S ⊆ W := insert_subset_iff.mpr ⟨B.left,insert_subset_iff.mpr ⟨hzW,bank_sub⟩⟩
  have hh (a : Pt) (ha : a ∈ S) : 0 ≤ e*turn x y a := by
    rcases mem_insert.mp ha with rfl | ha
    · simp
    rcases mem_insert.mp ha with rfl | ha
    · exact ht.le
    exact (mem_bank.mp (hsub ha)).2.le
  have hmax (a : Pt) (ha : a ∈ S) : along x y a ≤ along x y z := by
    rcases mem_insert.mp ha with rfl | ha
    · rw [along_first];exact B.lower hzW
    rcases mem_insert.mp ha with rfl | ha
    · exact le_rfl
    by_contra! h
    have h₁ := (B.left_slope he hzW (bank_sub ha) ht.le h).1
    have h₂ := mul_pos (sq_pos_of_pos (dist_pos.mpr B.ne)) (mem_bank.mp ha).2
    have h₃ := congrArg (fun v : ℝ => e*v) (turn_transfer x y z a)
    nlinarith only [h₁,h₂,h₃]
  have hc := B.cap_count he H S sub hh (mem_insert_self _ _)
    (mem_insert_of_mem (mem_insert_self z _)) (fun _ ha => by rw [along_first]; exact B.lower (sub ha))
    hmax (Or.inr (bank_ne_right hz))
  have hne := (bank_ne_left hz).symm
  have he' : S.card = (bank W x z e).card+2 := by
    unfold S
    rw [card_insert_of_notMem (by simp [hne]),card_insert_of_notMem (by simp)]
  omega

lemma head_rank (H : Spread W P) (hz : z ∈ arc W x y) :
    steps W x z ≤ rankD P (dist x z) := by
  apply B.cut_rank H (by norm_num : (-1:ℝ)^2=1) hz
  intro a ha
  exact mem_arc.mpr ⟨arc_sub ha,B.held.trans B.left (arc_sub ha) (arc_sub hz) B.right
    (mem_arc.mp ha).2 (mem_arc.mp hz).2⟩

lemma tail_rank (H : Spread W P) (hz : z ∈ arc W x y) :
    steps W z y ≤ rankD P (dist z y) := by
  have h := B.flip.cut_rank H (by norm_num : (1:ℝ)^2=1) (z := z)
  rw [bank_flip,bank_flip,dist_comm y z] at h
  exact h hz fun a ha => mem_arc.mpr ⟨arc_sub ha,
    next_turn (next_turn (B.held.middle (arc_sub hz) (arc_sub ha) B.right B.left
      (mem_arc.mp ha).2 (next_turn (mem_arc.mp hz).2)))⟩

end Base

lemma rank_mono {d t : ℝ} (P : Finset ℝ) (h : d ≤ t) : rankD P d ≤ rankD P t :=
  card_le_card fun _ hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.trans h⟩

lemma top_rank {d t : ℝ} (ht : t ∈ P) (h : d ≤ t) (hr : P.card ≤ rankD P d) :
    d = t := by
  by_contra hne
  exact (rank_step ht (lt_of_le_of_ne h hne)).not_ge ((rank_cap _ _).trans hr)
end
end

-- Walk
section
/-- A cyclic enumeration, starting at any chosen vertex. -/
structure Walk (W : Finset Pt) (p : ℕ → Pt) : Prop where
  held : Held W
  size : 2 ≤ W.card
  mem : ∀ i, p i ∈ W
  inc : ∀ i, p i ≠ p (i+1) ∧ steps W (p i) (p (i+1)) = 1

variable {W : Finset Pt} {x y a b : Pt} {p : ℕ → Pt} {i j k l : ℕ}

lemma Held.walk (H : Held W) (hw : 2 ≤ W.card) (hx : x ∈ W) :
    ∃ p, Walk W p ∧ p 0 = x := by
  have hs (a : Pt) : ∃ b, a ∈ W → b ∈ W ∧ a ≠ b ∧ steps W a b = 1 := by
    by_cases h : a ∈ W
    · obtain ⟨b,hb⟩ := H.step_exists h (by decide : 0 < 1) hw
      exact ⟨b, fun _ => hb⟩
    exact ⟨x,fun ha => (h ha).elim⟩
  let f := fun a => (hs a).choose
  let q : ℕ → Pt := Nat.rec x (fun _ prev => f prev)
  have hm (i : ℕ) : q i ∈ W := by
    induction i with
    | zero => exact hx
    | succ i ih => exact ((hs _).choose_spec ih).1
  exact ⟨q,⟨H,hw,hm,fun i => ((hs _).choose_spec (hm i)).2⟩,rfl⟩

namespace Walk
variable (A : Walk W p)
include A

lemma forward (i : ℕ) (hj : 0 < j) (h : j < W.card) :
    p i ≠ p (i+j) ∧ steps W (p i) (p (i+j)) = j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : j = 0
    · subst j
      exact A.inc i
    obtain ⟨hne,hstep⟩ := ih (by omega) (by omega)
    obtain ⟨hne',hstep'⟩ := A.inc (i+j)
    have hnx : p i ≠ p (i+j+1) := by
      intro e
      rw [← e] at hstep'
      have := A.held.complement (A.mem _) (A.mem _) hne
      omega
    refine ⟨hnx, ?_⟩
    have hh := A.held.steps_mod (A.mem _) (A.mem _) (A.mem _) hne hnx hne'
    rw [hstep,hstep'] at hh
    rw [← Nat.add_assoc]
    omega

lemma step (hij : i < j) (hw : j < i + W.card) :
    p i ≠ p j ∧ steps W (p i) (p j) = j-i := by
  have h := A.forward i (j := j-i) (by omega) (by omega)
  rwa [Nat.add_sub_of_le hij.le] at h

lemma period (i : ℕ) : p (i + W.card) = p i := by
  have h := A.size
  let j := i + W.card - 1
  have he : j+1 = i + W.card := by unfold j; omega
  obtain ⟨hn,hs⟩ := A.step (i := i) (j := j) (by unfold j; omega) (by omega)
  have hc := A.held.complement (A.mem _) (A.mem _) hn
  rw [← he]
  exact A.held.step_injective (A.mem j) (A.mem _) (A.mem _) (A.inc j).1 hn.symm
    (by rw [(A.inc j).2]; unfold j at *; omega)

lemma skip (h : j = i + W.card) : p j = p i := h.symm ▸ A.period i

lemma onto (i : ℕ) (hx : x ∈ W) : ∃ j, i ≤ j ∧ j < i + W.card ∧ p j = x := by
  by_cases h : p i = x
  · exact ⟨i,le_refl _,by have := A.size; omega,h⟩
  have hj := steps_pos W (p i) x
  have hw : steps W (p i) x < W.card := by
    have := A.held.complement (A.mem _) hx h
    have := steps_pos W x (p i)
    omega
  obtain ⟨hne,he⟩ := A.forward i hj hw
  exact ⟨_,Nat.le_add_right _ _,Nat.add_lt_add_left hw i,
    A.held.step_injective (A.mem _) (A.mem _) hx hne h he⟩

lemma order (hij : i < j) (hjk : j < k) (hw : k < i + W.card) :
    0 < turn (p i) (p j) (p k) := by
  obtain ⟨h₁,e₁⟩ := A.step hij (by omega)
  obtain ⟨h₂,e₂⟩ := A.step (i := i) (j := k) (by omega) hw
  exact (A.held.turn_steps (A.mem _) (A.mem _) (A.mem _) h₁ h₂).mpr (by omega)

lemma cross (hij : i < j) (hjk : j < k) (hkl : k < l) (hw : l < i + W.card) :
    dist (p i) (p j) + dist (p k) (p l) < dist (p i) (p k) + dist (p j) (p l) ∧
    dist (p j) (p k) + dist (p l) (p i) < dist (p i) (p k) + dist (p j) (p l) :=
  A.held.monge (A.mem _) (A.mem _) (A.mem _) (A.mem _)
    (A.order hij hjk (by omega)) (A.order (hij.trans hjk) hkl hw)

lemma head {P : Finset ℝ} (H : Spread W P) (B : Base W (p i) (p k))
    (hij : i < j) (hjk : j < k) (hw : k < i + W.card) :
    j-i ≤ rankD P (dist (p i) (p j)) := by
  rw [← (A.step hij (by omega)).2]
  exact B.head_rank H (mem_arc.mpr ⟨A.mem _,A.order hij hjk hw⟩)

lemma tail {P : Finset ℝ} (H : Spread W P) (B : Base W (p i) (p k))
    (hij : i < j) (hjk : j < k) (hw : k < i + W.card) :
    k-j ≤ rankD P (dist (p j) (p k)) := by
  rw [← (A.step hjk (by omega)).2]
  exact B.tail_rank H (mem_arc.mpr ⟨A.mem _,A.order hij hjk hw⟩)

end Walk
end

section
variable {W : Finset Pt} {x y a b c z : Pt} {P : Finset ℝ}
    {p : ℕ → Pt} {i j k l : ℕ}
-- Interior
section
namespace Base
variable (B : Base W x y)
include B

lemma increasing (ha : a ∈ arc W x y) (hb : b ∈ arc W x y)
    (hab : 0 < turn x a b) : along x y a ≤ along x y b := by
  by_contra! h
  have h₁ := (B.left_slope (by norm_num : (-1:ℝ)^2=1) (arc_sub hb)
    (arc_sub ha) (mem_bank.mp hb).2.le h).1
  have h₂ := mul_pos (sq_pos_of_pos (dist_pos.mpr B.ne)) hab
  have h₃ := turn_transfer x y a b
  nlinarith only [h₁,h₂,h₃]

lemma inside_rank (H : Spread W P) (ha : a ∈ arc W x y) (hb : b ∈ arc W x y)
    (hab : 0 < turn x a b) :
    steps W a b ≤ rankD P (dist a b) := by
  let S := insert a (insert b (arc W a b))
  have h₁ := arc_sub ha
  have h₂ := arc_sub hb
  have mid (u : Pt) (hu : u ∈ arc W a b) :
      u ∈ arc W x y ∧ 0 < turn x a u ∧ 0 < turn x u b := by
    have ht := (mem_arc.mp hu).2
    have hw := arc_sub hu
    have hg := B.held.middle h₁ hw h₂ B.left ht (next_turn hab)
    have hv := next_turn (next_turn hg)
    have hk := B.held.trans h₁ hw h₂ B.left ht (next_turn hab)
    refine ⟨mem_arc.mpr ⟨hw,B.held.trans B.left hw h₂ B.right hv (mem_arc.mp hb).2⟩,?_,hv⟩
    exact next_turn (next_turn hk)
  have hs : S ⊆ arc W x y := insert_subset_iff.mpr ⟨ha,insert_subset_iff.mpr
    ⟨hb,fun _ hu => (mid _ hu).1⟩⟩
  have hmin (z : Pt) (hz : z ∈ S) : along x y a ≤ along x y z := by
    rcases mem_insert.mp hz with rfl | hz
    · exact le_rfl
    rcases mem_insert.mp hz with rfl | hz
    · exact B.increasing ha hb hab
    exact B.increasing ha (mid _ hz).1 (mid _ hz).2.1
  have hmax (z : Pt) (hz : z ∈ S) : along x y z ≤ along x y b := by
    rcases mem_insert.mp hz with rfl | hz
    · exact B.increasing ha hb hab
    rcases mem_insert.mp hz with rfl | hz
    · exact le_rfl
    exact B.increasing (mid _ hz).1 hb (mid _ hz).2.2
  have h := B.cap_count (by norm_num : (-1:ℝ)^2=1) H S (hs.trans arc_sub)
    (fun _ hz => (mem_bank.mp (hs hz)).2.le) (mem_insert_self _ _)
    (mem_insert_of_mem (mem_insert_self b _)) hmin hmax (Or.inl (mem_arc_ne ha).1)
  have hne := (positive_turn_ne hab).2.2
  have he : S.card = steps W a b+1 := by
    unfold S steps
    rw [card_insert_of_notMem (by simp [hne,turn_cycle a a]),card_insert_of_notMem (by simp)]
  omega

end Base

lemma Walk.interior (A : Walk W p) (H : Spread W P) (B : Base W (p i) (p l))
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hw : l < i+W.card) :
    k-j ≤ rankD P (dist (p j) (p k)) := by
  rw [← (A.step hjk (by omega)).2]
  exact B.inside_rank H (mem_arc.mpr ⟨A.mem _,A.order hij (by omega) hw⟩)
    (mem_arc.mpr ⟨A.mem _,A.order (by omega) hkl hw⟩) (A.order hij hjk (by omega))
end
end

-- Tight
section
/-- A convex polygon at equality in the distinct-distance bound. -/
structure Tight (W : Finset Pt) (P : Finset ℝ) (p : ℕ → Pt) (m : ℕ) (D : ℝ) : Prop where
  walk : Walk W p
  spread : Spread W P
  palette : P.card = m
  size : 2*m ≤ W.card
  top : D ∈ P
  bound : ∀ u ∈ W, ∀ v ∈ W, dist u v ≤ D

/-- Every point has a partner for which it is farthest. -/
def Mutual (W : Finset Pt) : Prop :=
  ∀ x ∈ W, ∃ y ∈ W, x ≠ y ∧ ∀ z ∈ W, dist z y ≤ dist x y

variable {W : Finset Pt} {P : Finset ℝ} {p : ℕ → Pt} {m i j k : ℕ} {D t : ℝ}

namespace Tight
variable (H : Tight W P p m D)
include H

lemma positive : 0 < D := H.spread.positive _ H.top

lemma pos : 0 < m := H.palette ▸ card_pos.mpr ⟨D,H.top⟩

lemma range : W.card ≤ 2*m+1 := by rw [← H.palette]; exact H.walk.held.altman H.spread

lemma limit (i j : ℕ) : dist (p i) (p j) ≤ D := H.bound _ (H.walk.mem _) _ (H.walk.mem _)

lemma base (h : dist (p i) (p j) = D) : Base W (p i) (p j) := by
  have A := H.walk
  exact ⟨A.held,A.mem _,A.mem _,ne_of_length h H.positive,
    fun _ hu => (H.bound _ (A.mem _) _ hu).trans_eq h.symm,
    fun _ hu => (H.bound _ (A.mem _) _ hu).trans_eq h.symm⟩

lemma span (hij : i < j) (hw : j < i+W.card) (h : dist (p i) (p j) = D) :
    W.card ≤ (j-i)+m+1 ∧ j-i ≤ m+1 := by
  have B := H.base h
  have h₁ := B.step_bound H.spread
  have h₂ := B.flip.step_bound H.spread
  have h₃ := B.held.complement B.left B.right B.ne
  have := (H.walk.step hij hw).2
  have := H.palette
  omega

lemma full (h : dist (p i) (p j) = D) (hs : j = i+m+1) :
    dist (p i) (p (i+m)) = D ∧ dist (p (i+1)) (p j) = D := by
  have B := H.base h
  have hm := H.pos
  have hw : j < i + W.card := by
    have ht := H.size
    by_contra! hle
    have hj : j = i + W.card := by omega
    exact B.ne (H.walk.skip hj).symm
  constructor
  · have hr := H.walk.head H.spread B (j := i+m) (by omega) (by omega) hw
    exact top_rank H.top (H.limit _ _) (by rw [H.palette];omega)
  · have hr := H.walk.tail H.spread B (j := i+1) (by omega) (by omega) hw
    exact top_rank H.top (H.limit _ _) (by rw [H.palette];omega)

lemma opposite_of_active (i : ℕ) (hx : p i ∈ active W D) : dist (p i) (p (i+m)) = D := by
  obtain ⟨_,v,hv,hd⟩ := mem_active.mp hx
  obtain ⟨j,hij,hw,rfl⟩ := H.walk.onto i hv
  have hlt : i < j := lt_of_le_of_ne hij fun h =>
    ne_of_length hd H.positive (congrArg p h)
  have hs := H.span hlt hw hd
  have := H.size
  rcases lt_trichotomy j (i+m) with h | h | h
  · have hrev : dist (p j) (p (i+W.card)) = D := by rw [H.walk.period,dist_comm,hd]
    have h' := (H.full hrev (by omega)).2
    rw [H.walk.period,dist_comm] at h'
    rwa [show i+m = j+1 by omega]
  · rwa [← h]
  exact (H.full hd (by omega)).1

lemma odd (hw : W.card = 2*m+1) (h : p 0 ∈ active W D) : Mutual W := by
  have ht (i : ℕ) : dist (p i) (p (i+m)) = D := by
    induction i with
    | zero => exact H.opposite_of_active _ h
    | succ i ih =>
      apply H.opposite_of_active
      have hr : dist (p (i+m)) (p (i+W.card)) = D := by rw [H.walk.period,dist_comm,ih]
      have h' := (H.full hr (by omega)).2
      rw [H.walk.period] at h'
      have hr' : dist (p i) (p (i+m+1)) = D := (dist_comm _ _).trans h'
      have hk := (H.full hr' rfl).2
      exact mem_active.mpr ⟨H.walk.mem _, p (i+m+1), H.walk.mem _, hk⟩
  intro x hx
  obtain ⟨i,_,_,rfl⟩ := H.walk.onto 0 hx
  exact ⟨p (i+m),H.walk.mem _,(H.base (ht i)).ne,fun _ hz => (H.bound _ hz _
    (H.walk.mem _)).trans_eq (ht i).symm⟩

end Tight
end

end

end Erdos132.First
