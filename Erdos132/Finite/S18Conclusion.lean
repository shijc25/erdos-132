module

public import Erdos132.Finite.S17DryRay

@[expose] public section

/-! ## Part I. All finite sets of cardinality at least five -/
namespace Erdos132.First

open Finset Matematyka.Erdos132
open scoped Classical

noncomputable section

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- LowReserve
section
lemma lowCost_le (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowCost X D s t e a u ≤ 4 := by
  have eq := lowCost_eq X D s t e a u
  by_cases h : lowChange X D s t e a u
  case neg => have le := lowSide_small h;omega
  by_cases k : lowChange X D s t (-e) u a
  case neg => have le := lowSide_small k;rw [lowSide_rev] at le;omega
  have H := h.gift k
  have K := k.gift (by simpa using h)
  simp [flagN,H,K] at eq
  have g := lowSide_three X D s t e a u
  omega

lemma lowCost_single (h : 0 < (lowSide X D s t e u a).card) :
    lowCost X D s t e a u ≤ 2 := by
  have h₁ : ¬lowChange X D s t e a u := fun k => h.ne' k.absent
  have h₂ : ¬lowChange X D s t (-e) u a := by
    intro k
    have hh := k.absent
    rw [lowSide_rev] at hh
    exact h.ne' hh
  have le := lowSide_single h₁ h₂
  have eq := lowCost_eq X D s t e a u
  omega

def lowReserve (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :=
  4 - lowCost X D s t e a u - lowCost X D s t e u a

lemma lowReserve_rev (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowReserve X D s t e u a = lowReserve X D s t e a u := by
  unfold lowReserve
  omega

lemma lowReserve_flip (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowReserve X D s t (-e) a u = lowReserve X D s t e a u := by
  rw [lowReserve,lowCost_rev,lowCost_rev,← lowReserve_rev X D s t e,lowReserve]

lemma lowReserve_eq (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowCost X D s t e a u + lowCost X D s t e u a + lowReserve X D s t e a u = 4 := by
  have hl := lowCost_le X D s t e a u
  have hr := lowCost_le X D s t e u a
  have cl := lowCost_eq X D s t e a u
  have cr := lowCost_eq X D s t e u a
  unfold lowReserve
  by_cases l : 0 < (lowSide X D s t e a u).card
  · by_cases r : 0 < (lowSide X D s t e u a).card
    · have L := lowCost_single l
      have R := lowCost_single r
      omega
    omega
  omega
end

-- LowCoins
section
lemma bases_swap (C : Finset Pt) (g : Pt × Pt → ℕ) :
    (∑ o ∈ bases C, g o.swap) = ∑ o ∈ bases C, g o := by
  have eq : (bases C).image Prod.swap = bases C := by
    ext m
    simp only [mem_swap_image,mem_bases]
    exact ⟨fun h => h.flip,fun h => h.flip⟩
  calc
    _ = ∑ o ∈ (bases C).image Prod.swap, g o := (sum_image Prod.swap_injective.injOn).symm
    _ = _ := by rw [eq]

def lowBurn (X : Finset Pt) (D s t : ℝ) := (solos X D s).filter (lowSpent X D s t)
def lowKeep (X : Finset Pt) (D s t : ℝ) :=
  (solos X D s).filter fun z => (∃ a, LowSeat X D s t a z) ∧ ¬lowSpent X D s t z

def lowCoins (X : Finset Pt) (D s t : ℝ) := lowBurn X D s t ∪ lowKeep X D s t
def lowIdle (X : Finset Pt) (D s t : ℝ) := solos X D s \ lowCoins X D s t

@[simp] lemma mem_lowBurn : z ∈ lowBurn X D s t ↔ lowSpent X D s t z := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨e,a,u,w,P⟩ := h
  exact P.solo

@[simp] lemma mem_lowCoins : z ∈ lowCoins X D s t ↔ lowSpent X D s t z ∨
    ∃ a, LowSeat X D s t a z := by
  rw [lowCoins,mem_union,mem_lowBurn,lowKeep,mem_filter]
  by_cases h : lowSpent X D s t z
  · simp [h]
  simp only [h,false_or,not_false_eq_true,and_true]
  exact ⟨And.right,fun k => ⟨by obtain ⟨a,Z⟩ := k;exact Z.solo,k⟩⟩

lemma coins_sub : lowCoins X D s t ⊆ solos X D s :=
  union_subset (filter_subset ..) (filter_subset ..)

lemma coins_card (X : Finset Pt) (D s t : ℝ) :
    (lowCoins X D s t).card = (lowBurn X D s t).card + (lowKeep X D s t).card := by
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun _ h k => (mem_filter.mp k).2.2 (mem_lowBurn.mp h)

lemma idle_card (X : Finset Pt) (D s t : ℝ) :
    (lowIdle X D s t).card + (lowCoins X D s t).card = (solos X D s).card :=
  card_sdiff_add_card_eq_card coins_sub

lemma gift_count (X : Finset Pt) (D s t e : ℝ) :
    (∑ m ∈ bases (active X D), flagN (lowGift X D s t e m.1 m.2)) ≤
      (lowKeep X D s t).card := by
  rw [flags_card _ (fun m : Pt × Pt => lowGift X D s t e m.1 m.2)]
  apply relation_bound (fun m z => LowSeat X D s t m.1 z ∧
    Tip (active X D) e m.1 m.2)
  · intro m hm
    obtain ⟨z,w,K,Z,h⟩ := (mem_filter.mp hm).2
    exact ⟨z,mem_filter.mpr ⟨Z.solo,⟨_,Z⟩,h⟩,Z,K.seat_last Z⟩
  rintro ⟨a,u⟩ _ ⟨b,v⟩ _ z _ ⟨Z,U⟩ ⟨W,V⟩
  have h : a = b := Z.only W.xa W.za
  subst b
  exact Prod.ext rfl (U.unique V)

lemma gift_pair (X : Finset Pt) (D s t e : ℝ) :
    2 * (∑ m ∈ bases (active X D), (lowSide X D s t e m.1 m.2).card) ≤
      (∑ m ∈ bases (active X D), lowCost X D s t e m.1 m.2) +
      2 * (lowKeep X D s t).card := by
  have h := gift_count X D s t e
  have k := gift_count X D s t (-e)
  rw [← bases_swap _ (fun m => flagN (lowGift X D s t (-e) m.1 m.2))] at k
  simp only [mul_sum,lowCost_eq,sum_add_distrib]
  change (∑ m ∈ bases (active X D), flagN (lowGift X D s t (-e) m.2 m.1)) ≤ _ at k
  omega
end

-- LowFrameSum
section
def lowRemain (X : Finset Pt) (D s t e : ℝ) :=
  ∑ m ∈ bases (active X D), lowReserve X D s t e m.1 m.2

lemma LowThird.reserve_sum (G : LowThird X D s t) (e : ℝ) :
    2 * (∑ m ∈ bases (active X D), lowCost X D s t e m.1 m.2) +
      lowRemain X D s t e = 8 * distMult X D := by
  have h := sum_congr (rfl : bases (active X D) = bases (active X D))
    (fun m _ => lowReserve_eq X D s t e m.1 m.2)
  have k := bases_swap (active X D) (fun m => lowCost X D s t e m.1 m.2)
  change (∑ m ∈ bases (active X D), lowCost X D s t e m.2 m.1) = _ at k
  simp only [sum_add_distrib,k,sum_const,smul_eq_mul] at h
  have heq : (bases (active X D)).card = 2*distMult X D := by
    rw [G.pin_edges,links_twice _ G.pos,active_eq]
  unfold lowRemain
  omega

def lowInside (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :=
  (lowSide X D s t e a u).filter fun m => m.1 ∈ lastLayer X D s ∨ m.2 ∈ lastLayer X D s

lemma LowThird.frame_side (G : LowThird X D s t) (e : ℝ) (a u : Pt) :
    (lowInside X D s t e a u).card + flagN ((u,a) ∈ pinFrames X D s t e) ≤
      (lowSide X D s t e a u).card := by
  have sub : lowInside X D s t e a u ⊆ lowSide X D s t e a u := filter_subset ..
  by_cases h : (u,a) ∈ pinFrames X D s t e
  · rw [flagN_of h]
    apply Nat.succ_le_of_lt
    apply card_lt_card
    refine ⟨sub,fun k => ?_⟩
    obtain ⟨hb,hf⟩ := mem_inter.mp h
    obtain ⟨z,w,F⟩ := mem_frameBases.mp hf
    have he := (F.low_row G (mem_bases.mp hb).flip).entry F.first.left F.last.right
    have hm : (z,w) ∈ lowSide X D s t e a u := mem_lowSide.mpr he
    exact (mem_filter.mp (k hm)).2.elim (outer_disjoint_last F.first.left)
      (outer_disjoint_last F.last.right)
  rw [flagN_off h,add_zero]
  exact card_le_card sub

lemma LowThird.frame_side_sum (G : LowThird X D s t) (e : ℝ) :
    (∑ m ∈ bases (active X D), (lowInside X D s t e m.1 m.2).card) +
      (pinFrames X D s t e).card ≤
      ∑ m ∈ bases (active X D), (lowSide X D s t e m.1 m.2).card := by
  have k := bases_swap (active X D) (fun m => flagN (m ∈ pinFrames X D s t e))
  rw [flags_card _ (fun m => m ∈ pinFrames X D s t e),flag_filter (show pinFrames X D s t e ⊆ bases (active X D) from
    inter_subset_left)] at k
  rw [← k,← sum_add_distrib]
  exact sum_le_sum fun m _ => G.frame_side e m.1 m.2

lemma LowThird.frame_reserve (G : LowThird X D s t) (e : ℝ) :
    4 * ((∑ m ∈ bases (active X D), (lowInside X D s t e m.1 m.2).card) +
      (pinFrames X D s t e).card) + lowRemain X D s t e ≤
        8 * distMult X D + 4 * (lowKeep X D s t).card := by
  have := G.frame_side_sum e
  have := gift_pair X D s t e
  have := G.reserve_sum e
  omega
end

-- LowPay
section
def lowMet (X : Finset Pt) (D s t : ℝ) (z w : Pt) := ∃ e a u, LowRow X D s t e a u z w

lemma lowMet.rev (h : lowMet X D s t z w) : lowMet X D s t w z := by
  obtain ⟨e,a,u,K⟩ := h
  exact ⟨-e,u,a,K.rev⟩

lemma LowRow.met (K : LowRow X D s t e a u z w) : lowMet X D s t z w := ⟨e,a,u,K⟩

def lowPay (X : Finset Pt) (D s t : ℝ) :=
  (X ×ˢ X).filter fun m => lowMet X D s t m.1 m.2 ∧
    (m.1 ∈ lastLayer X D s ∨ m.2 ∈ lastLayer X D s)

lemma mem_lowPay : o ∈ lowPay X D s t ↔ lowMet X D s t o.1 o.2 ∧
    (o.1 ∈ lastLayer X D s ∨ o.2 ∈ lastLayer X D s) := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨⟨e,a,u,K⟩,_⟩ := h
  exact mem_product.mpr ⟨K.xz,K.xw⟩

def lowOver (X : Finset Pt) (D s t : ℝ) :=
  (X ×ˢ X).filter fun m => ∃ e a u, LowExtra X D s t e a u m.1 m.2

lemma LowExtra.over (P : LowExtra X D s t e a u z w) : (z,w) ∈ lowOver X D s t :=
  mem_filter.mpr ⟨mem_product.mpr ⟨P.xz,P.xw⟩,e,a,u,P⟩

lemma lowOver_size (X : Finset Pt) (D s t : ℝ) :
    (lowOver X D s t).card ≤ (lowBurn X D s t).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro m hm
    obtain ⟨e,a,u,P⟩ := (mem_filter.mp hm).2
    exact mem_lowBurn.mpr P.paid
  rintro ⟨z,w⟩ hm ⟨x,y⟩ hn h
  change z = x at h
  subst x
  obtain ⟨e,a,u,P⟩ := (mem_filter.mp hm).2
  obtain ⟨f,b,v,Q⟩ := (mem_filter.mp hn).2
  exact Prod.ext rfl (P.unique Q).2.2.2

lemma LowRow.parts (K : LowRow X D s t e a u z w) :
    LowEntry X D s t e a u z w ∨ (z,w) ∈ lowOver X D s t ∨ (w,z) ∈ lowOver X D s t := by
  by_cases h : dist z a = s → LowFirst X D s t e a u z
  · by_cases k : dist w u = s → LowFirst X D s t (-e) u a w
    · exact .inl ⟨K,h,k⟩
    push Not at k
    exact .inr (.inl (LowExtra.over ⟨K,k.1,k.2⟩))
  push Not at h
  exact .inr (.inr (LowExtra.over ⟨K.rev,h.1,by rw [neg_neg];exact h.2⟩))

def lowMain (X : Finset Pt) (D s t e : ℝ) :=
  (bases (active X D)).biUnion fun m => lowInside X D s t e m.1 m.2

lemma LowEntry.main (K : LowEntry X D s t e a u z w)
    (hz : z ∈ lastLayer X D s ∨ w ∈ lastLayer X D s) : (z,w) ∈ lowMain X D s t e :=
  mem_biUnion.mpr ⟨(a,u),mem_bases.mpr K.edge,mem_filter.mpr ⟨mem_lowSide.mpr K,hz⟩⟩

lemma lowPay_size (X : Finset Pt) (D s t : ℝ) (he : e^2 = 1) :
    (lowPay X D s t).card ≤ 2 * ((∑ m ∈ bases (active X D),
      (lowInside X D s t e m.1 m.2).card) + (lowBurn X D s t).card) := by
  let S := lowMain X D s t e ∪ lowOver X D s t
  have h : lowPay X D s t ⊆ S ∪ S.image Prod.swap := by
    rintro ⟨z,w⟩ hm
    obtain ⟨⟨f,a,u,K⟩,hz⟩ := mem_lowPay.mp hm
    rw [mem_union,mem_swap_image]
    rcases K.parts with F|P|Q
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (K.sign.trans he.symm) with rfl|hf
      · exact .inl (mem_union_left _ (F.main hz))
      have G : LowEntry X D s t e u a w z := by simpa [hf] using F.flip
      exact .inr (mem_union_left _ (G.main hz.symm))
    · exact .inl (mem_union_right _ P)
    exact .inr (mem_union_right _ Q)
  have k := (card_le_card h).trans (card_union_le ..)
  rw [card_image_of_injective _ Prod.swap_injective] at k
  have b : S.card ≤ (∑ m ∈ bases (active X D),
      (lowInside X D s t e m.1 m.2).card) + (lowBurn X D s t).card :=
    (card_union_le ..).trans (Nat.add_le_add card_biUnion_le (lowOver_size X D s t))
  omega

lemma LowThird.pay_sum (G : LowThird X D s t) (he : e^2 = 1) :
    2 * (lowPay X D s t).card + 4 * (pinFrames X D s t e).card + lowRemain X D s t e ≤
      8 * distMult X D + 4 * (lowCoins X D s t).card := by
  have := G.frame_reserve e
  have := lowPay_size X D s t he
  rw [coins_card]
  omega
end

-- LowUnpaid
section
def lowOut (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  (shell (outer X D s) z t).filter fun b => ¬lowMet X D s t z b

def lowRest (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  (shell (lastLayer X D s) z t).filter fun w => ¬lowMet X D s t z w

lemma mem_lowRest : w ∈ lowRest X D s t z ↔
    w ∈ lastLayer X D s ∧ dist z w = t ∧ ¬lowMet X D s t z w := by
  rw [lowRest,mem_filter,mem_shell,and_assoc]

lemma mem_lowOut : b ∈ lowOut X D s t z ↔
    b ∈ outer X D s ∧ dist z b = t ∧ ¬lowMet X D s t z b := by
  rw [lowOut,mem_filter,mem_shell,and_assoc]

lemma lowRest_sub : lowRest X D s t z ⊆ lastLayer X D s := (filter_subset ..).trans shell_sub
lemma lowOut_sub : lowOut X D s t z ⊆ outer X D s := (filter_subset ..).trans shell_sub

lemma lowRest_rev (hz : z ∈ lastLayer X D s) (h : w ∈ lowRest X D s t z) :
    z ∈ lowRest X D s t w :=
  mem_lowRest.mpr ⟨hz,(dist_comm ..).trans (mem_lowRest.mp h).2.1,
    fun k => (mem_lowRest.mp h).2.2 k.rev⟩

lemma LowThird.nonlink (G : LowThird X D s t) (hz : z ∈ lastLayer X D s)
    (h : w ∈ lowRest X D s t z) (B : Base (active X D) a u) (hza : dist z a = s) :
    dist w u ≤ t := by
  obtain ⟨hw,hzw,hh⟩ := mem_lowRest.mp h
  apply G.cap_t (last_X hw) (active_sub B.right)
  apply (G.rest_limit (last_rest hw) (active_sub B.right)).lt_of_ne
  intro hi
  obtain ⟨e,K⟩ := G.link_sign B hz hw hza hi hzw
  exact hh K.row.met

lemma LowThird.local_of (G : LowThird X D s t) (hz : z ∈ singleEnd X D s)
    (h : b ∈ lowOut X D s t z) : ∃ e a, LowLocal X D s t e a b z := by
  obtain ⟨hb,k,hn⟩ := mem_lowOut.mp h
  obtain ⟨e,a,F⟩ := G.tap hz hb k
  rcases F.select with H|⟨u,K⟩
  · exact ⟨e,a,H⟩
  exact (hn K.row.met).elim

lemma LowLocal.idle (F : LowLocal X D s t e a b z) : z ∈ lowIdle X D s t := by
  refine mem_sdiff.mpr ⟨F.solo,fun h => ?_⟩
  rcases mem_lowCoins.mp h with ⟨f,c,u,w,P⟩|⟨c,Z⟩
  · obtain rfl := F.only P.xa P.za
    exact F.lt.not_ge ((P.free.2 F.xb F.zb).symm.trans_le
      ((dist_comm ..).le.trans (F.short P.edge)))
  obtain rfl := F.only Z.xa Z.za
  obtain ⟨u,U,H⟩ := Z.both F.sign
  exact H.skew (F.near_all U)

lemma LowThird.coins_out (G : LowThird X D s t) (hz : z ∈ lowCoins X D s t) :
    lowOut X D s t z = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro b h
  obtain ⟨e,a,F⟩ := G.local_of (mem_sdiff.mp (coins_sub hz)).1 h
  exact (mem_sdiff.mp F.idle).2 hz

lemma LowThird.coins_rest (G : LowThird X D s t) (hz : z ∈ lowCoins X D s t) :
    lowRest X D s t z = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro w h
  obtain ⟨hw,k,_⟩ := mem_lowRest.mp h
  rcases mem_lowCoins.mp hz with ⟨e,a,u,x,P⟩|⟨a,Z⟩
  · exact G.lt.not_ge ((P.free.2 (last_X hw) k).symm.trans_le (G.nonlink P.hz h P.edge P.za))
  obtain ⟨u,B,l⟩ := Z.touch hw k
  exact G.lt.not_ge (l.symm.trans_le (G.nonlink Z.hz h B Z.za))
end

-- LowExtreme
section
/-- This endpoint is never strictly between two other residual neighbours. -/
def lowExtreme (X : Finset Pt) (D s t : ℝ) (x : Pt) : Prop :=
  ∀ ⦃z⦄, z ∈ lastLayer X D s → x ∈ lowRest X D s t z →
    ∀ ⦃a⦄, a ∈ lowRest X D s t z → ∀ ⦃b⦄, b ∈ lowRest X D s t z →
    ∀ ⦃e⦄, MidRay e z a x b → False

def lowShare (X : Finset Pt) (D s t : ℝ) (x : Pt) :=
  if lowExtreme X D s t x then min 2 (lowRest X D s t x).card
    else 2 * flagN (0 < (lowRest X D s t x).card)

lemma lowShare_le (X : Finset Pt) (D s t : ℝ) (x : Pt) : lowShare X D s t x ≤ 2 := by
  unfold lowShare flagN
  split_ifs <;> omega

lemma lowShare_empty (h : lowRest X D s t x = ∅) : lowShare X D s t x = 0 := by
  simp [lowShare,h,flagN]

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma single_extreme (hy : x ∈ singleEnd X D s) : lowExtreme X D s t x := by
  intro z hz hx a ha b hb e H
  have hza := (mem_lowRest.mp ha).2.1
  have hzx := (mem_lowRest.mp hx).2.1
  have hzb := (mem_lowRest.mp hb).2.1
  obtain ⟨u,hu,hxu⟩ := G.single_contact hy
  have hv := linked_sub hu
  have h₁ := G.rest_limit (last_rest (lowRest_sub ha)) (active_sub hv)
  have h₂ := G.rest_limit (last_rest (lowRest_sub hb)) (active_sub hv)
  rw [dist_comm] at h₁ h₂ hxu
  have hn := (active_ne_rest hv (last_rest hz)).symm
  have hl := G.rest_limit (last_rest hz) (active_sub hv)
  have h := H.support G.tpos hza.ge hzb.ge hzx.le hn hl hxu.ge h₁ h₂
  exact H.circle G.tpos hza hzb hzx hn hl hxu
    (G.next (active_sub hv) (last_X (lowRest_sub ha)) h₁ h.1)
    (G.next (active_sub hv) (last_X (lowRest_sub hb)) h₂ h.2)

lemma residual_extreme (h : 1 < (lowRest X D s t x).card) : lowExtreme X D s t x := by
  intro z hz hx a ha b hb e H
  obtain ⟨u,hu,hn⟩ := exists_mem_ne h z
  have ht := (dist_comm ..).trans (mem_lowRest.mp hu).2.1
  have k := H.support G.tpos (mem_lowRest.mp ha).2.1.ge (mem_lowRest.mp hb).2.1.ge
    (mem_lowRest.mp hx).2.1.le hn.symm (G.last_diam hz (lowRest_sub hu)) ht.ge
    (G.last_diam (lowRest_sub hu) (lowRest_sub ha)) (G.last_diam (lowRest_sub hu) (lowRest_sub hb))
  exact k.1.not_ge (G.last_diam (lowRest_sub hu) (lowRest_sub ha))

lemma residual_two (hz : z ∈ lastLayer X D s) :
    ((lowRest X D s t z).filter (lowExtreme X D s t)).card ≤ 2 := by
  apply rays_two G.tpos (fun _ h => (mem_lowRest.mp (mem_filter.mp h).1).2.1)
    (fun _ h _ k => by linarith only [sq_cap (G.last_diam (lowRest_sub (mem_filter.mp h).1)
      (lowRest_sub (mem_filter.mp k).1)),sq_nonneg t])
  intro a ha x hx b hb e H
  exact (mem_filter.mp hx).2 hz (mem_filter.mp hx).1 (mem_filter.mp ha).1 (mem_filter.mp hb).1 H

lemma residual_point (hz : z ∈ lastLayer X D s) :
    ((lowRest X D s t z).filter (lowExtreme X D s t)).card +
      (if lowExtreme X D s t z then 0 else (lowRest X D s t z).card) ≤ lowShare X D s t z := by
  have l := G.residual_two hz
  have k := card_le_card (filter_subset (lowExtreme X D s t) (lowRest X D s t z))
  unfold lowShare flagN
  by_cases h : lowExtreme X D s t z
  · rw [if_pos h,if_pos h]
    omega
  have hx := mt G.residual_extreme h
  rw [if_neg h,if_neg h]
  split <;> omega

end LowThird
end

-- LowBalance
section
lemma lowRest_sums (X : Finset Pt) (D s t : ℝ) :
    (∑ z ∈ lastLayer X D s, ((lowRest X D s t z).filter (lowExtreme X D s t)).card) =
      ∑ z ∈ lastLayer X D s, if lowExtreme X D s t z then (lowRest X D s t z).card else 0 := by
  let T := lastLayer X D s
  let P := lowExtreme X D s t
  have row (z : Pt) : ((lowRest X D s t z).filter P).card =
      ∑ w ∈ T, if P w then flagN (w ∈ lowRest X D s t z) else 0 := by
    rw [← sum_filter,flags_card,filter_mem_eq_inter]
    congr 1
    ext w
    simp only [mem_inter,mem_filter]
    constructor
    · exact fun h => ⟨⟨lowRest_sub h.1,h.2⟩,h.1⟩
    exact fun h => ⟨h.2,h.1.2⟩
  change (∑ z ∈ T, ((lowRest X D s t z).filter P).card) =
    ∑ z ∈ T, if P z then (lowRest X D s t z).card else 0
  simp only [row]
  rw [sum_comm]
  apply sum_congr rfl
  intro w hw
  by_cases h : P w
  · simp only [if_pos h]
    rw [← flag_filter (show lowRest X D s t w ⊆ T from lowRest_sub),← flags_card]
    apply sum_congr rfl
    intro z hz
    exact congrArg flagN (propext ⟨lowRest_rev hz,lowRest_rev hw⟩)
  simp [h]

lemma LowThird.residual_sum (G : LowThird X D s t) :
    (∑ z ∈ lastLayer X D s, (lowRest X D s t z).card) ≤
      ∑ z ∈ lastLayer X D s, lowShare X D s t z := by
  have h := sum_le_sum (s:=lastLayer X D s) fun _ hz => G.residual_point hz
  rw [sum_add_distrib,lowRest_sums,← sum_add_distrib] at h
  apply le_trans _ h
  apply sum_le_sum
  intro z hz
  by_cases hx : lowExtreme X D s t z <;> simp [hx]

def lowSheet (X : Finset Pt) (D s t : ℝ) (C : Finset Pt) :=
  (links (lastLayer X D s) C t).filter fun m => lowMet X D s t m.1 m.2

lemma mem_lowSheet : o ∈ lowSheet X D s t C ↔
    (o.1 ∈ lastLayer X D s ∧ o.2 ∈ C ∧ dist o.1 o.2 = t) ∧ lowMet X D s t o.1 o.2 := by
  rw [lowSheet,mem_filter,mem_links]

lemma sheet_sub : lowSheet X D s t C ⊆ lowPay X D s t :=
  fun _ h => mem_lowPay.mpr ⟨(mem_lowSheet.mp h).2,.inl (mem_lowSheet.mp h).1.1⟩

lemma sheet_card (X C : Finset Pt) (D s t : ℝ) :
    betweenCount (lastLayer X D s) C t = (lowSheet X D s t C).card +
      ∑ z ∈ lastLayer X D s, ((shell C z t).filter (fun w => ¬lowMet X D s t z w)).card := by
  have h : (lowSheet X D s t C).card = ∑ z ∈ lastLayer X D s,
      ((shell C z t).filter (lowMet X D s t z)).card := by
    simp only [lowSheet,links,shell,filter_filter,card_filter,sum_product]
  rw [h,← sum_add_distrib,betweenCount]
  apply sum_congr rfl
  intro z hz
  exact (card_filter_add_card_filter_not ..).symm

lemma sheet_sum (X : Finset Pt) (D s t : ℝ) :
    (lowSheet X D s t (lastLayer X D s)).card +
      2 * (lowSheet X D s t (outer X D s)).card ≤ (lowPay X D s t).card := by
  let A := lowSheet X D s t (lastLayer X D s)
  let B := lowSheet X D s t (outer X D s)
  let E := B.image Prod.swap
  have h : A ∪ (B ∪ E) ⊆ lowPay X D s t := by
    refine union_subset sheet_sub (union_subset sheet_sub ?_)
    intro o ho
    obtain ⟨h,k⟩ := mem_lowSheet.mp (mem_swap_image.mp ho)
    exact mem_lowPay.mpr ⟨k.rev,.inr h.1⟩
  have d : Disjoint B E := disjoint_left.mpr fun _ b c =>
    outer_disjoint_last (mem_lowSheet.mp b).1.2.1 (mem_lowSheet.mp (mem_swap_image.mp c)).1.1
  have g : Disjoint A (B ∪ E) := by
    apply disjoint_left.mpr
    intro m a h
    rcases mem_union.mp h with b|c
    · exact outer_disjoint_last (mem_lowSheet.mp b).1.2.1 (mem_lowSheet.mp a).1.2.1
    exact outer_disjoint_last (mem_lowSheet.mp (mem_swap_image.mp c)).1.2.1 (mem_lowSheet.mp a).1.1
  have eq : E.card = B.card := card_image_of_injective _ Prod.swap_injective
  have hh := card_le_card h
  rw [card_union_of_disjoint g,card_union_of_disjoint d,eq,← two_mul] at hh
  exact hh

lemma LowThird.unpaid (G : LowThird X D s t) :
    2*(distMult (lastLayer X D s) t + betweenCount (lastLayer X D s) (outer X D s) t) ≤
      (lowPay X D s t).card + (∑ z ∈ lastLayer X D s, lowShare X D s t z) +
        2*(∑ z ∈ lastLayer X D s, (lowOut X D s t z).card) := by
  have h := sheet_card X (lastLayer X D s) D s t
  rw [between_self _ G.tpos] at h
  have k := sheet_card X (outer X D s) D s t
  have r := G.residual_sum
  have i := sheet_sum X D s t
  unfold lowRest at r
  unfold lowOut
  omega
end

-- LowNeed
section
def lowNeed (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  lowShare X D s t z + 2 * (lowOut X D s t z).card - 2 * flagN (z ∈ lowIdle X D s t)
    - 4 * flagN (z ∈ unused X D s)

def lowTotal (X : Finset Pt) (D s t : ℝ) :=
  ∑ z ∈ lastLayer X D s, lowNeed X D s t z

lemma lowNeed_sum (X : Finset Pt) (D s t : ℝ) :
    (∑ z ∈ lastLayer X D s, lowShare X D s t z) +
    2 * (∑ z ∈ lastLayer X D s, (lowOut X D s t z).card) ≤
      lowTotal X D s t + 2 * (lowIdle X D s t).card + 4 * (unused X D s).card := by
  have h : lowIdle X D s t ⊆ lastLayer X D s := sdiff_subset.trans solo_last
  unfold lowTotal
  rw [← flag_filter h,← flag_filter (unused_last (X:=X) (D:=D) (s:=s))]
  rw [← flags_card,← flags_card,mul_sum,mul_sum,mul_sum]
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  unfold lowNeed
  omega

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma single_bound (hz : z ∈ lastLayer X D s) :
    (shell (outer X D s) z s).card + flagN (z ∈ solos X D s) ≤
      2 * flagN (z ∈ singleEnd X D s) := by
  rcases last_cases hz with h|h
  · rw [flagN_of h]
    by_cases k : z ∈ solos X D s
    · rw [flagN_of k]
      have hi : ¬1 < (shell (outer X D s) z s).card :=
        fun t => (mem_sdiff.mp k).2 (G.heavy_last h t)
      omega
    rw [flagN_off k,add_zero]
    exact (card_le_card fun _ hx => mem_shell.mpr ⟨last_pin hz (outer_X (shell_sub hx))
      (mem_shell.mp hx).2,(mem_shell.mp hx).2⟩).trans (G.rest_two (last_rest hz))
  have he : shell (outer X D s) z s = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro b hb
    exact G.lt.not_ge ((mem_shell.mp hb).2.symm.trans_le (G.unused_le h (outer_X (shell_sub hb))))
  have hh : z ∉ solos X D s := fun k => single_not_unused (mem_sdiff.mp k).1 h
  rw [he,card_empty,flagN_off hh]
  exact Nat.zero_le _

lemma single_sum : distMult X s + (solos X D s).card ≤
    distMult (outer X D s) s + 2 * (singleEnd X D s).card := by
  have h := sum_le_sum (s:=lastLayer X D s) fun _ hz => G.single_bound hz
  rw [sum_add_distrib,← mul_sum,flags_card,flags_card,flag_filter solo_last,flag_filter single_last] at h
  rw [Third.last_split (D:=D) (s:=s) G.positive,G.last_zero,add_zero,add_assoc]
  exact Nat.add_le_add_left h _

lemma accounting (he : e^2 = 1) :
    8 + lowRemain X D s t e + 4*(shortJumps (outer X D s) e t).card +
      2*(vacantFrames X D s t e).card ≤
    2*(doubleFrames X D s t e).card + 2*lowTotal X D s t := by
  have a := G.single_sum
  have b := G.unpaid
  have c := G.pay_sum he
  have d := G.outer_budget he
  have i := lowNeed_sum X D s t
  have g := idle_card X D s t
  have h := last_card X D s
  rw [outer_card,last_parts] at h
  have j : components X D + distMult X D = (active X D).card :=
    Nat.sub_add_cancel (mult_bound G.pos G.bound)
  have k := G.many
  have l := G.many_t
  rw [Third.last_split (D:=D) (s:=s) G.tpos] at l
  omega

lemma coins_zero (hz : z ∈ lowCoins X D s t) : lowNeed X D s t z = 0 := by
  rw [lowNeed,G.coins_out hz,lowShare_empty (G.coins_rest hz),card_empty]
  omega

end LowThird
end

-- LowSlot
section
structure LowSlot (X : Finset Pt) (D s t e : ℝ) (a b u v z : Pt) : Prop
    extends LowThird X D s t where
  jump : Jump (outer X D s) e a b u v
  hz : z ∈ lastLayer X D s
  va : a ∈ active X D
  za : dist z a = s
  side : Spin e a u z

lemma LowLocal.slot (F : LowLocal X D s t e a b z) :
    ∃ u v, LowSlot X D s t e a b u v z := by
  obtain ⟨u,v,J,_⟩ := F.near
  exact ⟨u,v,F.toLowThird,J,F.hz,F.va,F.za,F.near_all ((F.base_outer F.va).mp J.start.toBase)⟩

namespace LowSlot
variable (F : LowSlot X D s t e a b u v z)
include F

lemma sign : e^2=1 := F.jump.edge.sign
lemma ha : a ∈ outer X D s := F.jump.edge.left
lemma hb : b ∈ outer X D s := F.jump.edge.right
lemma hu : u ∈ outer X D s := F.jump.other.left
lemma hv : v ∈ outer X D s := F.jump.other.right
lemma xa : a ∈ X := outer_X F.ha
lemma xb : b ∈ X := outer_X F.hb
lemma xu : u ∈ X := outer_X F.hu
lemma xv : v ∈ X := outer_X F.hv
lemma xz : z ∈ X := last_X F.hz
lemma rz : z ∈ rest X D := last_rest F.hz
lemma yz : z ∈ singleEnd X D s := F.hit_single F.hz F.xa F.za
lemma az : dist a z = s := (dist_comm ..).trans F.za
lemma base : Base (active X D) a u := (F.base_outer F.va).mp F.jump.start.toBase
lemma au : dist a u = D := F.base_pin F.base
lemma face : Spin e a b z := F.outer_trans F.ha F.xb F.xu F.xz F.jump.front F.side
lemma zu : dist z u < t := F.opposite F.hz F.base F.za
lemma all (B : Base (active X D) a p) : Spin e a p z :=
  F.before_tip ((F.tip_outer F.va).mp F.jump.start) F.xz F.side B

lemma no_seat (Z : LowSeat X D s t a z) : False := by
  obtain ⟨p,B,H⟩ := Z.both F.sign
  exact H.skew (F.all B)

lemma owned (hx : x ∈ X) (hzx : dist z x = s) (hn : a ≠ x) : b = x := by
  obtain ⟨f,H⟩ := F.join_s F.rz F.va (last_pin F.hz hx hzx) hn F.za hzx
  obtain ⟨p,q,J⟩ := F.join_jump H F.hz
  have k := F.all ((F.base_outer F.va).mp J.start.toBase)
  obtain rfl := k.sign_eq (H.side J) F.sign J.edge.sign
  exact F.jump.edge.unique J.edge

lemma solo (hn : dist z b ≠ s) : z ∈ solos X D s := by
  refine mem_sdiff.mpr ⟨F.yz,fun hh => ?_⟩
  have one (x : Pt) (hx : x ∈ X) (hxz : dist z x = s) : a = x := by
    by_contra k
    exact hn (by rwa [F.owned hx hxz k])
  obtain ⟨p,q,H⟩ := F.choose_join hh F.sign
  exact H.ne ((one _ H.ha H.za).symm.trans (one _ H.hb H.zb))

lemma out_eq (h : x ∈ lowOut X D s t z) : b = x := by
  obtain ⟨f,p,H⟩ := F.local_of F.yz h
  obtain rfl := H.only F.xa F.za
  obtain rfl := F.side.sign_eq (H.near_all F.base) F.sign H.sign
  exact F.jump.edge.unique H.edge

lemma out_le : (lowOut X D s t z).card ≤ 1 :=
  card_le_one.mpr fun _ h _ k => (F.out_eq h).symm.trans (F.out_eq k)

lemma out_zero (hn : dist z b ≠ t) : lowOut X D s t z = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x h
  exact hn (by rw [F.out_eq h];exact (mem_lowOut.mp h).2.1)

lemma hub_out (h : w ∈ lowRest X D s t z) : dist w u ≤ t :=
  F.nonlink F.hz h F.base F.za

lemma residual_dir (h : w ∈ lowRest X D s t z) : Spin e a w z := by
  obtain ⟨hw,hzw,_⟩ := mem_lowRest.mp h
  exact spin_neg.mp (F.side.rev.transport (sign_neg F.sign)
    (scale_reach F.pos F.positive F.gap F.tpos F.au F.az
      ((dist_comm ..).trans_le (F.rest_limit (last_rest hw) F.xa))
      ((dist_comm ..).trans_le (F.hub_out h)) hzw.ge (hzw.le.trans F.lt.le)))

lemma blocked (H : LowSlot X D s t e u v a b w) : False :=
  F.low.not_ge ((toward_lower F.pos F.positive F.gap F.au F.az H.az
    (by rw [show turn a u w = -turn u a w from turn_rev ..,mul_neg,neg_nonpos]
        have h := mul_pos F.side H.side
        rw [mul_mul_mul_comm,← sq,F.sign,one_mul] at h
        exact h.le)).trans (F.last_diam F.hz H.hz))

end LowSlot
end

-- LowMarkedSlot
section
lemma lens_held (hav : dist a v = s) (haz : dist a z = s) (hvw : dist v w = s)
    (haw : dist a w ≤ s) (hvz : dist v z ≤ s) : Held ({a,v,w,z} : Finset Pt) := by
  have A : ∀ p ∈ ({a,v,w,z} : Finset Pt), dist p a ≤ s := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · rw [dist_self];exact dist_nonneg.trans_eq haz
    · exact (dist_comm ..).trans hav |>.le
    · exact (dist_comm ..).trans_le haw
    exact ((dist_comm ..).trans haz).le
  have V : ∀ p ∈ ({a,v,w,z} : Finset Pt), dist p v ≤ s := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact hav.le
    · rw [dist_self];exact dist_nonneg.trans_eq haz
    · exact ((dist_comm ..).trans hvw).le
    exact (dist_comm ..).trans_le hvz
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact ⟨v,by rw [hav];exact V⟩
  · exact ⟨a,by rw [dist_comm p a,hav];exact A⟩
  · exact ⟨v,by rw [dist_comm p v,hvw];exact V⟩
  exact ⟨a,by rw [dist_comm p a,haz];exact A⟩

namespace LowSlot
variable (F : LowSlot X D s t e a b u v z)
include F

lemma marked_dir (h : dist a v = s) : Spin e a z v := by
  apply spin_radius F.face F.jump.back F.sign (F.az.trans h.symm)
  rw [dist_comm b z]
  rcases mem_union.mp F.hb with hv|hr
  · rw [F.outer_D hv F.jump.finish.toBase]
    exact (F.rest_limit F.rz F.xb).trans_lt F.gap
  rw [(F.inner_mate hr F.jump.finish.toBase).2]
  exact (F.last_limit F.hz (inner_rest hr)).trans_lt F.lt

lemma marked_hit (h : dist a v = s) (hw : w ∈ lowRest X D s t z) : dist w v = s := by
  have k := F.marked_dir h
  have r := F.residual_dir hw
  have hw' := lowRest_sub hw
  have l := F.outer_trans F.ha (last_X hw') F.xz F.xv r k
  have hh := ray_order (sign_neg F.sign) k.rev r.rev l.rev (F.az.trans h.symm)
  rw [(mem_lowRest.mp hw).2.1,dist_comm v w] at hh
  exact F.next (last_X hw') F.xv (F.rest_limit (last_rest hw') F.xv) hh

lemma marked_cross (h : dist a v = s) (hw : w ∈ lowRest X D s t z) :
    Spin e v w z := by
  have H := lens_held h F.az ((dist_comm ..).trans (F.marked_hit h hw))
    ((dist_comm ..).trans_le (F.rest_limit (last_rest (lowRest_sub hw)) F.xa))
    ((dist_comm ..).trans_le (F.rest_limit F.rz F.xv))
  exact (H.mid_spin (by simp) (by simp) (by simp) (by simp)
    (F.residual_dir hw) (F.marked_dir h)).rot.rot

lemma marked_one (h : dist a v = s) : (lowRest X D s t z).card ≤ 1 := by
  apply card_le_one.mpr
  intro w hw x hx
  have r := F.marked_cross h hw
  have k := F.marked_cross h hx
  apply eq_of_radii_on_side r.ac
  · rw [dist_comm v w,dist_comm v x,F.marked_hit h hw,F.marked_hit h hx]
  · exact (mem_lowRest.mp hw).2.1.trans (mem_lowRest.mp hx).2.1.symm
  have hp := mul_pos r.rev k.rev
  rw [mul_mul_mul_comm,← sq,sign_neg F.sign,one_mul] at hp
  exact hp.le

lemma marked_short (h : dist a v = s) (hw : w ∈ lowRest X D s t z) : dist z b ≤ t := by
  have H := lowRest_sub hw
  have hv := last_pin H F.xv (F.marked_hit h hw)
  have B := (F.base_outer hv).mp F.jump.end_right.toBase
  exact F.nonlink H (lowRest_rev F.hz hw) B (F.marked_hit h hw)

lemma marked_mate (h : dist a v = s) (hw : w ∈ lowRest X D s t z) :
    LowSlot X D s t (-e) v u b a w := by
  have H := lowRest_sub hw
  have hv := last_pin H F.xv (F.marked_hit h hw)
  have hvb := F.outer_D hv F.jump.end_right.toBase
  refine ⟨F.toLowThird,F.jump.rev.swap,H,hv,F.marked_hit h hw,?_⟩
  apply spin_neg.mpr
  have r := F.marked_cross h hw
  have k := (mem_lowRest.mp hw).2.1
  have hp := scale_reach F.pos F.positive F.gap F.tpos hvb
    ((dist_comm ..).trans (F.marked_hit h hw))
    ((dist_comm ..).trans_le (F.rest_limit F.rz F.xv))
    ((dist_comm ..).trans_le (F.marked_short h hw))
    ((dist_comm ..).trans k).ge (((dist_comm ..).trans k).le.trans F.lt.le)
  exact r.transport F.sign (by rwa [mul_comm])

end LowSlot
end

-- LowPlainSlot
section
lemma ray_shrink (ht : 0 < t) (hl : t ≤ s) (ha : dist z a = s)
    (hu : dist z u ≤ t) (hua : s ≤ dist u a) :
    2*t*rayProj z u a ≤ dist z u^2 + t^2 - t^2 := by
  have h₁ := ray_below (ht.trans_le hl) (ne_of_length ha (ht.trans_le hl)) ha.le (hu.trans hl) hua
  by_cases h : rayProj z u a ≤ 0
  · linarith only [mul_nonpos_of_nonneg_of_nonpos ht.le h,sq_nonneg (dist z u)]
  linarith only [h₁,mul_le_mul_of_nonneg_right hl (le_of_not_ge h)]

lemma distinct_order (h : Spin e z a b) (k : Spin e z a w) (he : e^2=1)
    (ht : dist z b = dist z w) (hn : b ≠ w) : Spin e z b w ∨ Spin e z w b := by
  rcases lt_trichotomy (dist a b) (dist a w) with l|l|l
  · exact .inl (spin_radius h k he ht l)
  · apply False.elim
    apply hn
    apply eq_of_radii_on_side h.ab ht l
    have hp := mul_pos h k
    rw [mul_mul_mul_comm,← sq,he,one_mul] at hp
    exact hp.le
  exact .inr (spin_radius k h he ht.symm l)

namespace LowSlot
variable (F : LowSlot X D s t e a b u v z)
include F

lemma join (h : dist z b = s) : JoinS X D s e z a b :=
  ⟨F.toTop,F.rz,F.va,last_pin F.hz F.xb h,F.za,h,F.sign,F.face.rot.rot⟩

lemma diag : dist a v ≤ s :=
  F.cap _ F.xa _ F.xv fun h => F.jump.swap.not_bp
    ((F.base_outer F.va).mpr (F.pin_base F.xa F.xv h))

lemma below (h : dist z b ≠ s) : dist u b ≤ t := by
  have hn : dist u b ≠ D := fun k => F.jump.not_bp
    ((F.base_outer F.base.right).mpr (F.pin_base F.xu F.xb k))
  apply F.cap_t F.xu F.xb
  exact (F.cap _ F.xu _ F.xb hn).lt_of_ne fun k => h (F.jump_hit F.jump F.va F.rz F.az F.side k)

lemma span (hb : dist z b = t) : 0 ≤ along z a b := by
  have h := along_eq z a b
  rw [F.za,hb] at h
  have h₁ : dist a b ≤ s := F.cap _ F.xa _ F.xb fun k =>
    (F.opposite F.hz (F.pin_base F.xa F.xb k) F.za).ne hb
  linarith only [h,sq_cap h₁,sq_nonneg t]

lemma middle (hb : dist z b = t) (h : dist a v ≤ t) (hw : w ∈ lowRest X D s t z) :
    MidRay e z a w b := by
  have hh := lowRest_sub hw
  have hk := (F.residual_dir hw).rot.rot
  have hr := (mem_lowRest.mp hw).2.1
  have hs := F.face.rot.rot
  refine ⟨F.sign,hk,?_,hs,F.span hb⟩
  refine (distinct_order hs hk F.sign (hb.trans hr.symm) (outer_ne_last F.hb hh)).resolve_left ?_
  intro k
  have ha := F.rest_limit (last_rest hh) F.xa
  have H : MidRay e z a b w := ⟨F.sign,hs,k,hk,inside_along
    ((dist_comm ..).trans_le (ha.trans_eq F.za.symm))⟩
  have hp := F.jump.finish.toBase
  have hv : s ≤ dist v b := by
    rw [dist_comm]
    rcases mem_union.mp F.hb with l|l
    · rw [F.outer_D l hp];exact F.gap.le
    exact (F.inner_mate l hp).2.ge
  have hx : dist v w ≤ dist v b :=
    ((dist_comm ..).trans_le (F.rest_limit (last_rest hh) F.xv)).trans hv
  have hy : dist z v ≤ dist v b := (F.rest_limit F.rz F.xv).trans hv
  exact (H.support F.tpos (F.lt.le.trans_eq F.za.symm) hr.ge hb.le
    (outer_ne_last F.hv F.hz).symm hy le_rfl
    ((dist_comm ..).trans_le (h.trans (F.lt.le.trans hv))) hx).1.not_ge ((dist_comm ..).trans_le h)

lemma barrier (hb : dist z b = t) (h : dist a v ≤ t) (hw : w ∈ lowRest X D s t z)
    (hn : z ≠ x) (hd : dist z x ≤ t) (ha : s ≤ dist x a) (hl : t ≤ dist x b) : t < dist x w :=
  (F.middle hb h hw).tight_force F.tpos (by linarith only [hd,F.tpos])
    (ray_shrink F.tpos F.lt.le F.za hd ha) (ray_below F.tpos F.face.bc.symm hb.le hd hl)
    (mem_lowRest.mp hw).2.1.ge hn hd le_rfl

lemma plain_short (hb : dist z b = t) (h : dist a v ≤ t) (hw : w ∈ lowRest X D s t z) :
    dist u b < t := by
  by_contra! hu
  have he := F.barrier hb h hw (outer_ne_last F.hu F.hz).symm F.zu.le
    (F.gap.le.trans_eq (F.base_pin F.base.flip).symm) hu
  exact he.not_ge ((dist_comm ..).trans_le (F.hub_out hw))

lemma plain_only (hb : dist z b = t) (h : dist a v ≤ t) (hw : w ∈ lowRest X D s t z)
    (hy : y ∈ lastLayer X D s) (hya : dist y a = s) (hyb : t ≤ dist y b) : z = y := by
  by_contra hn
  exact (F.barrier hb h hw hn (F.last_diam F.hz hy) hya.ge hyb).not_ge
    (F.last_diam hy (lowRest_sub hw))

end LowSlot
end

-- LowTransfer
section
def lowDonor (X : Finset Pt) (D s t : ℝ) (w : Pt) :=
  w ∈ lowIdle X D s t ∧ lowOut X D s t w = ∅ ∧ (lowRest X D s t w).card = 1

def lowSpare (X : Finset Pt) (D s t : ℝ) :=
  (lowIdle X D s t).filter fun z => lowOut X D s t z = ∅ ∧ lowRest X D s t z = ∅

lemma lowSpare_sub : lowSpare X D s t ⊆ solos X D s :=
  (filter_subset ..).trans sdiff_subset

def lowTaker (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  0 < lowNeed X D s t z ∧ ∃ w ∈ lowRest X D s t z, lowDonor X D s t w

def lowDue (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  lowNeed X D s t z - flagN (lowTaker X D s t z)

def lowBill (X : Finset Pt) (D s t : ℝ) :=
  ∑ z ∈ lastLayer X D s, lowDue X D s t z

lemma idle_solo : lowIdle X D s t ⊆ solos X D s := sdiff_subset

lemma lowTransfer (X : Finset Pt) (D s t : ℝ) :
    (∑ z ∈ lastLayer X D s, flagN (lowTaker X D s t z)) ≤
    ∑ z ∈ lastLayer X D s, flagN (lowDonor X D s t z) := by
  rw [flags_card,flags_card]
  apply relation_bound (fun z w => z ∈ lowRest X D s t w)
  · intro z hz
    obtain ⟨hz,_,w,hw,k⟩ := mem_filter.mp hz
    exact ⟨w,mem_filter.mpr ⟨lowRest_sub hw,k⟩,lowRest_rev hz hw⟩
  intro z _ x _ w hw hz hx
  exact card_le_one.mp (mem_filter.mp hw).2.2.2.le _ hz _ hx

lemma lowDue_le (X : Finset Pt) (D s t : ℝ) (z : Pt) :
    lowDue X D s t z ≤ lowNeed X D s t z := Nat.sub_le ..

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma balance_point (z : Pt) :
    lowShare X D s t z + 2 * (lowOut X D s t z).card + flagN (lowDonor X D s t z) +
        2 * flagN (z ∈ lowSpare X D s t) ≤
    lowDue X D s t z + 2 * flagN (z ∈ lowIdle X D s t) + 4 * flagN (z ∈ unused X D s) +
      flagN (lowTaker X D s t z) := by
  by_cases k : z ∈ lowSpare X D s t
  · obtain ⟨hi,ho,hr⟩ := mem_filter.mp k
    have hy := (mem_sdiff.mp (idle_solo hi)).1
    have hd : ¬lowDonor X D s t z := by
      intro h
      have := h.2.2
      rw [hr,card_empty] at this
      omega
    rw [flagN_off hd,ho,card_empty,flagN_of hi,flagN_of k,lowShare,if_pos (G.single_extreme hy),
      hr,card_empty]
    omega
  rw [flagN_off k]
  by_cases h : lowDonor X D s t z
  · have hy := (mem_sdiff.mp (idle_solo h.1)).1
    rw [flagN_of h,h.2.1,card_empty,flagN_of h.1,lowShare,if_pos (G.single_extreme hy),h.2.2]
    omega
  rw [flagN_off h]
  unfold lowDue lowNeed
  omega

lemma balance_sum :
    (∑ z ∈ lastLayer X D s, lowShare X D s t z) +
    2 * (∑ z ∈ lastLayer X D s, (lowOut X D s t z).card) + 2*(lowSpare X D s t).card ≤
      lowBill X D s t + 2 * (lowIdle X D s t).card + 4 * (unused X D s).card := by
  have h := sum_le_sum (s:=lastLayer X D s) fun z _ => G.balance_point z
  simp only [sum_add_distrib,← mul_sum] at h
  have h₁ := lowTransfer X D s t
  rw [flags_card _ (fun z => z ∈ lowIdle X D s t),flags_card _ (fun z => z ∈ unused X D s),
    flag_filter (idle_solo.trans solo_last),flag_filter unused_last,
    flags_card _ (fun z => z ∈ lowSpare X D s t),flag_filter (lowSpare_sub.trans solo_last)] at h
  unfold lowBill
  omega

lemma invoice (he : e^2 = 1) :
    8 + 4*(lowSpare X D s t).card + lowRemain X D s t e + 4*(shortJumps (outer X D s) e t).card +
      2*(vacantFrames X D s t e).card ≤
    2*(doubleFrames X D s t e).card + 2*lowBill X D s t := by
  have a := G.single_sum
  have b := G.unpaid
  have c := G.pay_sum he
  have d := G.outer_budget he
  have i := G.balance_sum
  have g := idle_card X D s t
  have h := last_card X D s
  rw [outer_card,last_parts] at h
  have j : components X D + distMult X D = (active X D).card :=
    Nat.sub_add_cancel (mult_bound G.pos G.bound)
  have k := G.many
  have l := G.many_t
  rw [Third.last_split (D:=D) (s:=s) G.tpos] at l
  omega
end LowThird
end

-- LowSlotBill
section
lemma LowThird.residual_idle (G : LowThird X D s t)
    (hz : z ∈ solos X D s) (hw : w ∈ lowRest X D s t z) : z ∈ lowIdle X D s t := by
  refine mem_sdiff.mpr ⟨hz,fun k => ?_⟩
  rw [G.coins_rest k] at hw
  exact notMem_empty _ hw

lemma LowThird.solo_out (G : LowThird X D s t) (hz : z ∈ singleEnd X D s) :
    (lowOut X D s t z).card ≤ 1 := by
  by_cases h : (lowOut X D s t z).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨e,a,F⟩ := G.local_of hz hx
    obtain ⟨u,v,K⟩ := F.slot
    exact K.out_le
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  decide

lemma LowThird.hit_due (G : LowThird X D s t) (hz : z ∈ singleEnd X D s) :
    lowNeed X D s t z ≤ lowShare X D s t z := by
  unfold lowNeed
  by_cases h : (lowOut X D s t z).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨e,a,F⟩ := G.local_of hz hx
    rw [flagN_of F.idle]
    have := G.solo_out hz
    omega
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  omega

lemma LowThird.hit_positive (G : LowThird X D s t) (hz : z ∈ singleEnd X D s)
    (hd : 0 < lowDue X D s t z) : (lowRest X D s t z).Nonempty := by
  by_contra hn
  have h := hd.trans_le ((lowDue_le ..).trans (G.hit_due hz))
  rw [lowShare_empty (not_nonempty_iff_eq_empty.mp hn)] at h
  exact h.false

lemma LowThird.idle_positive (G : LowThird X D s t) (hz : z ∈ solos X D s)
    (hd : 0 < lowDue X D s t z) : (lowOut X D s t z).Nonempty := by
  by_contra hn
  obtain ⟨w,hw⟩ := G.hit_positive (mem_sdiff.mp hz).1 hd
  have h := hd.trans_le (lowDue_le ..)
  rw [lowNeed,not_nonempty_iff_eq_empty.mp hn,card_empty,flagN_of (G.residual_idle hz hw)] at h
  have := lowShare_le X D s t z
  omega

namespace LowSlot
variable (F : LowSlot X D s t e a b u v z)
include F

lemma share_one (h : dist a v = s) : lowShare X D s t z ≤ 1 := by
  rw [lowShare,if_pos (F.single_extreme F.yz)]
  exact (min_le_right ..).trans (F.marked_one h)

lemma mate_free (h : dist a v = s) (hb : dist z b = t) (hu : dist u b = t)
    (hw : w ∈ lowRest X D s t z) : dist w u ≠ t := by
  intro hh
  have W := F.marked_mate h hw
  have he := twin_radius (outer_ne_last F.hu F.hz).symm (outer_ne_last F.hb W.hz).symm
    (mem_lowRest.mp hw).2.1 hb ((dist_comm ..).trans hh) hu
  linarith only [he,sq_cap W.zu.le,sq_cap F.zu.le,sq_pos_of_pos F.tpos]

lemma mate_donor (h : dist a v = s) (hb : dist z b = t) (hu : dist u b = t)
    (hw : w ∈ lowRest X D s t z) : lowDonor X D s t w := by
  have W := F.marked_mate h hw
  have k := lowRest_rev F.hz hw
  have ht := F.hub_out hw
  refine ⟨F.residual_idle (W.solo (ht.trans_lt F.lt).ne) k,W.out_zero (F.mate_free h hb hu hw),
    (W.marked_one ((dist_comm ..).trans h)).antisymm ?_⟩
  exact card_pos.mpr ⟨z,k⟩

lemma positive_short (hb : dist z b = t) (hd : 0 < lowDue X D s t z) : dist u b < t := by
  obtain ⟨w,hw⟩ := F.hit_positive F.yz hd
  by_cases h : dist a v = s
  · apply (F.below (hb.trans_ne F.lt.ne)).lt_of_ne
    intro hu
    have hk : lowTaker X D s t z :=
      ⟨hd.trans_le (lowDue_le ..),w,hw,F.mate_donor h hb hu hw⟩
    rw [lowDue,flagN_of hk] at hd
    have := (F.hit_due F.yz).trans (F.share_one h)
    omega
  exact F.plain_short hb (F.cap_t F.xa F.xv (F.diag.lt_of_ne h)) hw

lemma opposite_slot (hb : dist z b = s) : LowSlot X D s t (-e) b a v u z :=
  ⟨F.toLowThird,F.jump.rev,F.hz,(F.join hb).vb,hb,(F.join hb).rev.side F.jump.rev⟩

lemma corner_bound (hb : dist z b = s) (hw : w ∈ lowRest X D s t z) : dist a v ≤ t := by
  apply F.cap_t F.xa F.xv
  exact F.diag.lt_of_ne fun h => F.lt.not_ge (hb.symm.trans_le (F.marked_short h hw))

end LowSlot
end

-- LowPool
section
structure LowPool (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) : Prop
    extends LowThird X D s t where
  hz : z ∈ unused X D s
  ha : a ∈ outer X D s
  hb : b ∈ outer X D s
  za : dist z a = t
  zb : dist z b = t
  extra : (lowRest X D s t z).Nonempty
  middle : ∀ ⦃w⦄, w ∈ lowRest X D s t z → MidRay e z a w b

lemma LowThird.unmet (G : LowThird X D s t) (hz : z ∈ unused X D s) (w : Pt) :
    ¬lowMet X D s t z w := by
  rintro ⟨e,a,u,K⟩
  exact G.lt.not_ge ((K.wing (unused_last hz)).za.symm.trans_le (G.unused_le hz K.xa))

namespace LowPool
variable (H : LowPool X D s t e a b z)
include H

lemma rev : LowPool X D s t (-e) b a z :=
  ⟨H.toLowThird,H.hz,H.hb,H.ha,H.zb,H.za,H.extra,fun _ h => (H.middle h).rev⟩

lemma mid : ∃ w, MidRay e z a w b := by
  obtain ⟨w,hw⟩ := H.extra
  exact ⟨w,H.middle hw⟩

lemma face : Spin e z a b := by obtain ⟨_,K⟩ := H.mid;exact K.span
lemma sign : e^2=1 := by obtain ⟨_,K⟩ := H.mid;exact K.sign
lemma acute : 0 ≤ along z a b := by obtain ⟨_,K⟩ := H.mid;exact K.acute
lemma xa : a ∈ X := outer_X H.ha
lemma xb : b ∈ X := outer_X H.hb
lemma tz : z ∈ lastLayer X D s := unused_last H.hz
lemma xz : z ∈ X := last_X H.tz
lemma rz : z ∈ rest X D := last_rest H.tz

lemma force (hw : w ∈ lowRest X D s t z) (hu : u ∈ X) (hn : z ≠ u)
    (hr : t ≤ r) (hua : r ≤ dist u a) (hub : r ≤ dist u b) : r < dist u w := by
  have h := H.unused_le H.hz hu
  exact (H.middle hw).barrier H.tpos H.za.le H.zb.le (mem_lowRest.mp hw).2.1.ge
    hn (h.trans hr) (by linarith only [h,H.tpos]) hr hua hub

lemma clean (hu : u ∈ outer X D s) (hua : s ≤ dist u a) (hub : s ≤ dist u b) : False := by
  obtain ⟨w,hw⟩ := H.extra
  exact (H.force hw (outer_X hu) (outer_ne_last hu H.tz).symm H.lt.le hua hub).not_ge
    ((dist_comm ..).trans_le (H.rest_limit (last_rest (lowRest_sub hw)) (outer_X hu)))

lemma step : Step (outer X D s) e a b := by
  refine ⟨H.outer_held,H.sign,H.ha,H.hb,H.face.bc,?_⟩
  intro x hx hax hbx
  apply (H.outer_held.spin_or H.sign H.ha H.hb hx H.face.bc hax hbx).resolve_right
  intro h
  have hl := H.unused_le H.hz (outer_X hx)
  have F : DiskCap z t e a b x := ⟨H.tpos,H.za,H.zb,hl,H.face,h⟩
  have G : MidRay e z a x b := ⟨H.sign,F.left,F.right,H.face,H.acute⟩
  obtain ⟨u,hu,hua,hub⟩ := H.support_long G H.tz H.xa H.xb hx H.za.ge H.zb.ge hl
  rw [dist_comm a u] at hua
  rw [dist_comm b u] at hub
  exact H.clean hu (le_of_not_gt fun h => hua.not_ge (H.cap_t (outer_X hu) H.xa h))
    (le_of_not_gt fun h => hub.not_ge (H.cap_t (outer_X hu) H.xb h))

lemma jump : ∃ p q, Jump (outer X D s) e a b p q := by
  rcases H.outer_paired.shared H.step with ⟨p,A,B⟩|h
  · exact (H.clean A.right (H.base_s A.toBase.flip) (H.base_s B.toBase.flip)).elim
  exact h

lemma unique (hy : y ∈ lastLayer X D s) (hya : t ≤ dist y a) (hyb : t ≤ dist y b) :
    z = y := by
  obtain ⟨w,hw⟩ := H.extra
  by_contra hn
  exact (H.force hw (last_X hy) hn le_rfl hya hyb).not_ge (H.last_diam hy (lowRest_sub hw))

lemma below (B : Base (outer X D s) a u) : dist u b ≤ t :=
  H.cap_t (outer_X B.right) H.xb (lt_of_not_ge (H.clean B.right (H.base_s B.flip)))

lemma above (B : Base (outer X D s) a u) (h : t ≤ dist u b)
    (hw : w ∈ lowRest X D s t z) : dist w u = s := by
  have hx := last_X (lowRest_sub hw)
  have hu := outer_X B.right
  apply H.next hx hu (H.rest_limit (last_rest (lowRest_sub hw)) hu)
  exact (H.force hw hu (outer_ne_last B.right H.tz).symm le_rfl
    (H.lt.le.trans (H.base_s B.flip)) h).trans_eq (dist_comm ..)

lemma pinned (B : Base (outer X D s) a u) (h : t ≤ dist u b) : u ∈ active X D := by
  obtain ⟨w,hw⟩ := H.extra
  exact last_pin (lowRest_sub hw) (outer_X B.right) (H.above B h hw)

lemma short (B : Base (outer X D s) a u) (ha : a ∈ innerEnds X D s) : dist u b < t := by
  by_contra! h
  exact active_out (H.pinned B h) (inner_rest (H.inner_mate ha B).1)

end LowPool
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- LowPoolLeaf
section
namespace LowPool
variable (H : LowPool X D s t e a b z)
include H

lemma pinBase (B : Base (outer X D s) a u) (h : t ≤ dist u b) :
    Base (active X D) u a := (H.base_outer (H.pinned B h)).mp B.flip

lemma free_cap (B : Base (outer X D s) a u) (h : t ≤ dist u b)
    (hw : w ∈ lowRest X D s t z) (hx : x ∈ lowRest X D s t w) : dist x a ≤ t :=
  H.nonlink (lowRest_sub hw) hx (H.pinBase B h) (H.above B h hw)

lemma leaf_dir (B : Base (outer X D s) a u) (h : t ≤ dist u b)
    (hw : w ∈ lowRest X D s t z) : Spin e z w u := by
  have H₁ := ray_pos (outer_ne_last B.right H.tz).symm ((H.below B).trans_eq H.zb.symm)
  have R := H.middle hw
  apply spin_positive H.sign R.right (by rw [along_commute];exact R.rev.small_angle.le) H₁
  have hw' := (mem_lowRest.mp hw).2.1
  have hh := (H.above B h hw)
  have hb := (H.below B).antisymm h
  have hl := along_eq z u w
  have hr := along_eq z u b
  rw [dist_comm u w,hh,hw'] at hl
  rw [hb,H.zb] at hr
  rw [rayProj,rayProj,hw',H.zb]
  apply div_le_div_of_nonneg_right _ H.tpos.le
  linarith only [hl,hr,(sq_le_sq₀ H.tpos.le H.positive.le).mpr H.lt.le]

lemma leaf (B : Base (outer X D s) a u) (h : t ≤ dist u b) :
    (lowRest X D s t z).card ≤ 1 := by
  apply card_le_one.mpr
  intro w hw x hx
  have h₁ := H.leaf_dir B h hw
  have h₂ := H.leaf_dir B h hx
  apply eq_of_radii_on_side h₁.ac
  · exact (mem_lowRest.mp hw).2.1.trans (mem_lowRest.mp hx).2.1.symm
  · rw [dist_comm u w,dist_comm u x,H.above B h hw,H.above B h hx]
  have hr := mul_pos h₁.rev h₂.rev
  rw [mul_mul_mul_comm,← sq,sign_neg H.sign,one_mul] at hr
  exact hr.le

lemma extreme (B : Base (outer X D s) a u) (h : t ≤ dist u b) :
    lowExtreme X D s t z := by
  intro w hw hzw x hx y hy f R
  have kw := lowRest_rev hw hzw
  have hwa' := H.opposite hw (H.pinBase B h) (H.above B h kw)
  have ha := H.free_cap B h kw hx
  exact (R.support H.tpos (mem_lowRest.mp hx).2.1.ge (mem_lowRest.mp hy).2.1.ge
    (mem_lowRest.mp hzw).2.1.le (outer_ne_last H.ha hw).symm hwa'.le
    ((dist_comm ..).trans H.za).ge ((dist_comm ..).trans_le ha)
    ((dist_comm ..).trans_le (H.free_cap B h kw hy))).1.not_ge ((dist_comm ..).trans_le ha)

lemma share_one (B : Base (outer X D s) a u) (h : t ≤ dist u b) :
    lowShare X D s t z ≤ 1 := by
  rw [lowShare,if_pos (H.extreme B h)]
  exact (min_le_right ..).trans (H.leaf B h)

lemma isolated (A : Base (outer X D s) a u) (B : Base (outer X D s) b v)
    (h : t ≤ dist u b) (k : t ≤ dist v a) (hw : w ∈ lowRest X D s t z)
    (hx : x ∈ lowRest X D s t w) : z = x := by
  by_contra hn
  have ha := H.free_cap A h hw hx
  have hb := H.rev.free_cap B k hw hx
  have h₁ := H.last_diam H.tz (lowRest_sub hx)
  have h₂ := (mem_lowRest.mp hw).2.1
  have h₃ := (mem_lowRest.mp hx).2.1
  exact ((H.middle hw).support H.tpos H.za.ge H.zb.ge h₂.le hn h₁
    ((dist_comm ..).trans h₃).ge ha hb).1.not_ge ha

lemma reverse_one (A : Base (outer X D s) a u) (B : Base (outer X D s) b v)
    (h : t ≤ dist u b) (k : t ≤ dist v a) (hw : w ∈ lowRest X D s t z) :
    lowShare X D s t w ≤ 1 := by
  have hy := H.hit_single (lowRest_sub hw) (outer_X A.right) (H.above A h hw)
  rw [lowShare,if_pos (H.single_extreme hy)]
  exact (min_le_right ..).trans (card_le_one.mpr fun _ hx _ hy =>
    (H.isolated A B h k hw hx).symm.trans (H.isolated A B h k hw hy))

end LowPool
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- LowLabels
section
structure LowMark (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) : Prop
    extends LowLocal X D s t e a b z where
  posDue : 0 < lowDue X D s t z

structure LowJoint (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) : Prop
    extends LowThird X D s t where
  joined : JoinS X D s e z a b
  hz : z ∈ lastLayer X D s
  posDue : 0 < lowDue X D s t z

lemma LowMark.with_jump (F : LowMark X D s t e a b z)
    (J : Jump (outer X D s) e a b u v) : LowSlot X D s t e a b u v z :=
  ⟨F.toLowThird,J,F.hz,F.va,F.za,F.near_all ((F.base_outer F.va).mp J.start.toBase)⟩

lemma LowJoint.rev (F : LowJoint X D s t e a b z) : LowJoint X D s t (-e) b a z :=
  ⟨F.toLowThird,F.joined.rev,F.hz,F.posDue⟩

lemma LowJoint.with_jump (F : LowJoint X D s t e a b z)
    (J : Jump (outer X D s) e a b u v) : LowSlot X D s t e a b u v z :=
  ⟨F.toLowThird,J,F.hz,F.joined.va,F.joined.za,F.joined.side J⟩

def lowPart (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :=
  if LowMark X D s t e a b z then lowDue X D s t z else 0

def lowJointPart (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :=
  if LowJoint X D s t e a b z then lowDue X D s t z else 0

def lowPoolPart (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :=
  if LowPool X D s t e a b z then lowShare X D s t z else 0

def lowWeight (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :=
  lowPart X D s t e a b z + lowPart X D s t (-e) b a z + lowJointPart X D s t e a b z +
    lowPoolPart X D s t e a b z

def lowL (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :=
  ∑ z ∈ lastLayer X D s, lowPart X D s t e a b z

def lowE (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :=
  ∑ z ∈ lastLayer X D s, lowJointPart X D s t e a b z

def lowP (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :=
  ∑ z ∈ lastLayer X D s, lowPoolPart X D s t e a b z

def lowCostJump (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :=
  lowL X D s t e a b + lowL X D s t (-e) b a + lowE X D s t e a b + lowP X D s t e a b

lemma lowL_cases (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    lowL X D s t e a b = 0 ∨
    ∃ z, LowMark X D s t e a b z ∧ lowL X D s t e a b = lowDue X D s t z :=
  marked_sum _ _ _ fun _ _ F K => F.unique K.toLowTap

lemma lowE_cases (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    lowE X D s t e a b = 0 ∨
    ∃ z, LowJoint X D s t e a b z ∧ lowE X D s t e a b = lowDue X D s t z :=
  marked_sum _ _ _ fun _ _ F K => F.joined.uniq K.joined

lemma lowP_cases (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    lowP X D s t e a b = 0 ∨
    ∃ z, LowPool X D s t e a b z ∧ lowP X D s t e a b = lowShare X D s t z :=
  marked_sum _ _ _ fun _ _ F K => F.unique K.tz K.za.ge K.zb.ge

lemma lowE_rev (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    lowE X D s t (-e) b a = lowE X D s t e a b := by
  have h (z : Pt) : LowJoint X D s t (-e) b a z ↔ LowJoint X D s t e a b z :=
    ⟨fun H => by simpa using H.rev,fun H => H.rev⟩
  simp only [lowE,lowJointPart,h]

lemma lowP_rev (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    lowP X D s t (-e) b a = lowP X D s t e a b := by
  have h (z : Pt) : LowPool X D s t (-e) b a z ↔ LowPool X D s t e a b z :=
    ⟨fun H => by simpa using H.rev,fun H => H.rev⟩
  simp only [lowP,lowPoolPart,h]

lemma lowCostJump_rev (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    lowCostJump X D s t (-e) b a = lowCostJump X D s t e a b := by
  simp only [lowCostJump,neg_neg,lowE_rev,lowP_rev]
  omega
end

-- LowOdd
section
lemma lowWeight_rev (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :
    lowWeight X D s t (-e) b a z = lowWeight X D s t e a b z := by
  have h₁ : LowPool X D s t (-e) b a z ↔ LowPool X D s t e a b z :=
    ⟨fun H => by simpa using H.rev,fun H => H.rev⟩
  have h₂ : LowJoint X D s t (-e) b a z ↔ LowJoint X D s t e a b z :=
    ⟨fun H => by simpa using H.rev,fun H => H.rev⟩
  simp only [lowWeight,lowPoolPart,lowJointPart,h₁,h₂,neg_neg]
  omega

def lowBandTotal (X : Finset Pt) (D s t e : ℝ) (z : Pt) :=
  ∑ m ∈ allJumps X D s e, lowWeight X D s t e m.1 m.2 z

lemma lowBandTotal_rev (X : Finset Pt) (D s t e : ℝ) (z : Pt) :
    lowBandTotal X D s t (-e) z = lowBandTotal X D s t e z := by
  have h : allJumps X D s (-e) = (allJumps X D s e).image Prod.swap := by
    ext ⟨a,b⟩
    rw [mem_swap_image]
    exact ⟨fun h => by
      obtain ⟨ha,hb,p,q,J⟩ := mem_jumps.mp h
      exact mem_jumps.mpr ⟨hb,ha,q,p,by simpa using J.rev⟩,
      fun h => by
        obtain ⟨hb,ha,q,p,J⟩ := mem_jumps.mp h
        exact mem_jumps.mpr ⟨ha,hb,p,q,J.rev⟩⟩
  rw [lowBandTotal,h,sum_image (Prod.swap_injective.injOn)]
  exact sum_congr rfl fun _ _ => lowWeight_rev _ _ _ _ _ _ _ _

lemma Jump.low_weight (J : Jump (outer X D s) e a b u v) (t : ℝ) (z : Pt)
    (hf : f^2=1) : lowWeight X D s t e a b z ≤ lowBandTotal X D s t f z := by
  have h : lowWeight X D s t e a b z ≤ lowBandTotal X D s t e z :=
    single_le_sum (f:=fun m : Pt × Pt => lowWeight X D s t e m.1 m.2 z) (fun _ _ => Nat.zero_le _)
      (J.mem J.edge.left J.edge.right)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hf.trans J.edge.sign.symm) with rfl|rfl
  · exact h
  rw [lowBandTotal_rev];exact h

lemma LowThird.single_cover (G : LowThird X D s t) (he : e^2=1) (hz : z ∈ singleEnd X D s) :
    lowDue X D s t z ≤ lowBandTotal X D s t e z := by
  by_cases h : 0 < lowDue X D s t z
  case neg => omega
  by_cases k : z ∈ cornersY X D s
  · obtain ⟨a,b,H⟩ := G.choose_join k he
    obtain ⟨u,v,J⟩ := G.join_jump H (single_last hz)
    have P : LowJoint X D s t e a b z := ⟨G,H,single_last hz,h⟩
    apply le_trans _ (J.low_weight t z he)
    rw [lowWeight,lowJointPart,if_pos P]
    omega
  obtain ⟨b,hb⟩ := G.idle_positive (mem_sdiff.mpr ⟨hz,k⟩) h
  obtain ⟨f,a,F⟩ := G.local_of hz hb
  obtain ⟨u,v,J,_⟩ := F.near
  have P : LowMark X D s t f a b z := ⟨F,h⟩
  apply le_trans _ (J.low_weight t z he)
  rw [lowWeight,lowPart,if_pos P]
  omega

def lowOdd (X : Finset Pt) (D s t : ℝ) :=
  (unused X D s).filter fun z => 0 < lowDue X D s t z ∧
    ¬ ((lowOut X D s t z).card ≤ 2 ∧ ∃ f a b, LowPool X D s t f a b z)

def lowOddBill (X : Finset Pt) (D s t : ℝ) :=
  ∑ z ∈ lowOdd X D s t, lowDue X D s t z

lemma odd_unused : lowOdd X D s t ⊆ unused X D s := filter_subset ..

lemma LowThird.point_cover (G : LowThird X D s t) (he : e^2=1) (hz : z ∈ lastLayer X D s)
    (hn : z ∉ lowOdd X D s t) : lowDue X D s t z ≤ lowBandTotal X D s t e z := by
  rcases last_cases hz with h|h
  · exact G.single_cover he h
  by_cases k : 0 < lowDue X D s t z
  case neg => omega
  obtain ⟨l,f,a,b,F⟩ := of_not_not (fun g => hn (mem_filter.mpr ⟨h,k,g⟩))
  obtain ⟨u,v,J⟩ := F.jump
  apply le_trans _ (J.low_weight t z he)
  rw [lowWeight,lowPoolPart,if_pos F,lowDue,lowNeed,flagN_of h]
  omega

def lowJumpBill (X : Finset Pt) (D s t e : ℝ) :=
  ∑ m ∈ allJumps X D s e, lowCostJump X D s t e m.1 m.2

lemma LowThird.total_cover (G : LowThird X D s t) (he : e^2=1) :
    lowBill X D s t ≤ lowJumpBill X D s t e + lowOddBill X D s t := by
  have eq : lowJumpBill X D s t e = ∑ z ∈ lastLayer X D s, lowBandTotal X D s t e z := by
    unfold lowBandTotal
    rw [sum_comm]
    simp only [lowJumpBill,lowCostJump,lowWeight,lowP,lowL,lowE,sum_add_distrib]
  rw [eq,lowBill,← sum_sdiff (odd_unused.trans unused_last)]
  apply Nat.add_le_add_right
  exact (sum_le_sum fun _ h => G.point_cover he (mem_sdiff.mp h).1 (mem_sdiff.mp h).2).trans
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _))
end

-- LowClaim
section
def lowCorner (X : Finset Pt) (D s e : ℝ) (a b : Pt) :=
  ∃ z ∈ lastLayer X D s, JoinS X D s e z a b

lemma lowCorner.rev (h : lowCorner X D s e a b) : lowCorner X D s (-e) b a := by
  obtain ⟨z,hz,H⟩ := h
  exact ⟨z,hz,H.rev⟩

lemma lowCorner.pins (h : lowCorner X D s e a b) : a ∈ active X D ∧ b ∈ active X D := by
  obtain ⟨z,hz,H⟩ := h
  exact ⟨H.va,H.vb⟩

lemma lowCorner.slot (h : lowCorner X D s e a b) (G : LowThird X D s t)
    (J : Jump (outer X D s) e a b u v) : ∃ z, LowSlot X D s t e a b u v z ∧ dist z b = s := by
  obtain ⟨z,hz,H⟩ := h
  exact ⟨z,⟨G,J,hz,H.va,H.za,H.side J⟩,H.zb⟩

lemma lowCorner.not_opposite (h : lowCorner X D s e a b) (G : LowThird X D s t)
    (J : Jump (outer X D s) e a b u v) : ¬lowCorner X D s e u v := by
  intro k
  obtain ⟨_,F,_⟩ := h.slot G J
  obtain ⟨_,H,_⟩ := k.slot G J.swap
  exact F.blocked H

def lowClaim (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :=
  ∃ b v, Jump (outer X D s) e a b u v ∧ b ∈ active X D ∧ dist a v ≤ t ∧ dist u b ≤ t ∧
    (lowCorner X D s e a b → t ≤ dist u b) ∧ (lowCorner X D s e u v → t ≤ dist a v)

lemma lowClaim.seam (h : lowClaim X D s t e a u) : Seam (outer X D s) e a u := by
  obtain ⟨_,_,J,_⟩ := h
  exact J.seam

lemma lowClaim.swap (h : lowClaim X D s t e a u) (G : LowThird X D s t) :
    lowClaim X D s t e u a := by
  obtain ⟨b,v,J,hb,hav,hub,h₁,h₂⟩ := h
  exact ⟨v,b,J.swap,G.pin_partner hb J.finish.toBase,hub,hav,h₂,h₁⟩

lemma Jump.claim_both (J : Jump (outer X D s) e a b u v) (ha : a ∈ active X D)
    (hav : dist a v ≤ t) (hub : dist u b ≤ t)
    (h : lowCorner X D s e a b → t ≤ dist a v) (k : lowCorner X D s e u v → t ≤ dist u b) :
    lowClaim X D s t (-e) b v :=
  ⟨a,u,J.rev,ha,(dist_comm ..).trans_le hub,(dist_comm ..).trans_le hav,
    fun t => (h (by simpa using t.rev)).trans_eq (dist_comm ..),
    fun t => (k (by simpa using t.rev)).trans_eq (dist_comm ..)⟩

lemma LowMark.plain (F : LowMark X D s t e a b z)
    (J : Jump (outer X D s) e a b u v) : dist u b < t :=
  (F.with_jump J).positive_short F.zb F.posDue

lemma LowMark.no_corner (F : LowMark X D s t e a b z)
    (J : Jump (outer X D s) e a b u v) : ¬lowCorner X D s e a b := by
  intro k
  obtain ⟨w,hw⟩ := F.hit_positive F.yz F.posDue
  have S := F.with_jump J
  by_cases h : dist a v = s
  · have W := S.marked_mate h hw
    obtain ⟨y,Y,_⟩ := k.rev.slot F.toLowThird J.rev
    exact W.blocked Y
  obtain ⟨y,Y,k⟩ := k.slot F.toLowThird J
  obtain rfl := S.plain_only F.zb (F.cap_t F.xa S.xv (S.diag.lt_of_ne h)) hw
    Y.hz Y.za (F.lt.le.trans_eq k.symm)
  exact F.lt.ne (F.zb.symm.trans k)

lemma LowPool.no_corner (H : LowPool X D s t e a b z) : ¬lowCorner X D s e a b := by
  rintro ⟨w,hw,W⟩
  obtain rfl := H.unique hw (H.lt.le.trans_eq W.za.symm) (H.lt.le.trans_eq W.zb.symm)
  exact H.lt.ne (H.za.symm.trans W.za)

lemma LowPool.no_mark (H : LowPool X D s t e a b z) (F : LowMark X D s t e a b w) : False := by
  obtain rfl := H.unique F.hz (H.lt.le.trans_eq F.za.symm) F.zb.ge
  exact H.lt.ne (H.za.symm.trans F.za)
end

-- LowPrices
section
lemma lowL_le (X : Finset Pt) (D s t e : ℝ) (a b : Pt) : lowL X D s t e a b ≤ 2 := by
  rcases lowL_cases X D s t e a b with h|⟨z,F,h⟩
  · simp [h]
  rw [h]
  exact (lowDue_le ..).trans ((F.hit_due F.yz).trans (lowShare_le ..))

lemma lowP_le (X : Finset Pt) (D s t e : ℝ) (a b : Pt) : lowP X D s t e a b ≤ 2 := by
  rcases lowP_cases X D s t e a b with h|⟨z,H,h⟩
  · simp [h]
  rw [h];exact lowShare_le ..

lemma lowE_le (X : Finset Pt) (D s t e : ℝ) (a b : Pt) : lowE X D s t e a b ≤ 2 := by
  rcases lowE_cases X D s t e a b with h|⟨z,F,h⟩
  · simp [h]
  rw [h]
  exact (lowDue_le ..).trans ((F.hit_due (F.hit_single F.hz F.joined.ha F.joined.za)).trans
    (lowShare_le ..))

lemma lowL_of_pos (h : 0 < lowL X D s t e a b) : ∃ z, LowMark X D s t e a b z := by
  obtain ⟨z,F,_⟩ := (lowL_cases X D s t e a b).resolve_left h.ne'
  exact ⟨z,F⟩

lemma lowP_of_pos (h : 0 < lowP X D s t e a b) : ∃ z, LowPool X D s t e a b z := by
  obtain ⟨z,F,_⟩ := (lowP_cases X D s t e a b).resolve_left h.ne'
  exact ⟨z,F⟩

lemma lowE_corner (h : 0 < lowE X D s t e a b) : lowCorner X D s e a b := by
  obtain ⟨z,F,_⟩ := (lowE_cases X D s t e a b).resolve_left h.ne'
  exact ⟨z,F.hz,F.joined⟩

lemma lowE_zero (h : ¬lowCorner X D s e a b) : lowE X D s t e a b = 0 :=
  Nat.eq_zero_of_not_pos (fun k => h (lowE_corner k))

lemma lowPL (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    lowP X D s t e a b = 0 ∨ lowL X D s t e a b = 0 := by
  by_cases h : lowP X D s t e a b = 0
  · exact .inl h
  obtain ⟨z,H⟩ := lowP_of_pos (Nat.pos_of_ne_zero h)
  refine .inr (Nat.eq_zero_of_not_pos fun k => ?_)
  obtain ⟨w,F⟩ := lowL_of_pos k
  exact H.no_mark F

namespace Jump
variable (J : Jump (outer X D s) e a b u v)
include J

lemma lowL_zero (h : t ≤ dist u b) : lowL X D s t e a b = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro k
  obtain ⟨z,F⟩ := lowL_of_pos k
  exact h.not_gt (F.plain J)

lemma lowL_marked (h : dist a v = s) : lowL X D s t e a b ≤ 1 := by
  rcases lowL_cases X D s t e a b with k|⟨z,F,k⟩
  · simp [k]
  rw [k]
  exact (lowDue_le ..).trans ((F.hit_due F.yz).trans ((F.with_jump J).share_one h))

lemma lowL_both (t : ℝ) : lowL X D s t e a b = 0 ∨ lowL X D s t e u v = 0 := by
  by_cases h : lowL X D s t e a b = 0
  · exact .inl h
  obtain ⟨z,F⟩ := lowL_of_pos (Nat.pos_of_ne_zero h)
  refine .inr (Nat.eq_zero_of_not_pos fun k => ?_)
  obtain ⟨w,K⟩ := lowL_of_pos k
  exact (F.with_jump J).blocked (K.with_jump J.swap)

lemma lowP_force (h : 0 < lowP X D s t e a b) : dist a v ≤ t ∧ dist u b ≤ t := by
  obtain ⟨z,H⟩ := lowP_of_pos h
  exact ⟨(dist_comm ..).trans_le (H.rev.below J.finish.toBase),H.below J.start.toBase⟩

lemma lowP_single (h : t ≤ dist u b) : lowP X D s t e a b ≤ 1 := by
  rcases lowP_cases X D s t e a b with k|⟨z,H,k⟩
  · simp [k]
  rw [k]
  exact H.share_one J.start.toBase h

lemma lowE_force (h : 0 < lowE X D s t e a b) : dist a v ≤ t ∧ dist u b ≤ t := by
  obtain ⟨z,F,_⟩ := (lowE_cases X D s t e a b).resolve_left h.ne'
  have S := F.with_jump J
  obtain ⟨w,hw⟩ := F.hit_positive S.yz F.posDue
  exact ⟨S.corner_bound F.joined.zb hw,(dist_comm ..).trans_le
    ((S.opposite_slot F.joined.zb).corner_bound S.za hw)⟩

end Jump
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- LowCornerPrice
section
namespace Jump
variable (J : Jump (outer X D s) e a b u v)
include J

lemma lowE_one (h : t ≤ dist a v) (k : t ≤ dist u b) (hp : 0 < lowP X D s t e u v) :
    lowE X D s t e a b ≤ 1 := by
  rcases lowE_cases X D s t e a b with l|⟨y,F,l⟩
  · simp [l]
  rw [l]
  obtain ⟨z,H⟩ := lowP_of_pos hp
  obtain ⟨w,hw⟩ := H.extra
  have hw' := lowRest_sub hw
  have g := k.trans_eq (dist_comm u b)
  have hwa := H.above J.swap.start.toBase h hw
  have hwb := H.rev.above J.swap.finish.toBase g hw
  obtain ⟨f,K⟩ := H.join_s (last_rest hw') F.joined.va F.joined.vb F.joined.ne hwa hwb
  obtain rfl := F.joined.uniq K
  exact (lowDue_le ..).trans ((F.hit_due (F.hit_single F.hz F.joined.ha F.joined.za)).trans
    (H.reverse_one J.swap.start.toBase J.swap.finish.toBase h g hw))

lemma lowL_corner (t : ℝ) (h : lowCorner X D s e a b) : lowL X D s t e a b = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro k
  obtain ⟨z,F⟩ := lowL_of_pos k
  exact F.no_corner J h

lemma lowL_across (G : LowThird X D s t) (h : lowCorner X D s e a b) :
    lowL X D s t e u v = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro k
  obtain ⟨z,F⟩ := lowL_of_pos k
  obtain ⟨w,W,_⟩ := h.slot G J
  exact W.blocked (F.with_jump J.swap)

lemma low_corner_pair (G : LowThird X D s t) (h : lowCorner X D s e a b)
    (hl : dist a v ≤ t) (hr : dist u b ≤ t) :
    lowCostJump X D s t e a b + lowCostJump X D s t e u v ≤
      2 * (flagN (dist a v < t) + flagN (dist u b < t)) +
        flagN (lowClaim X D s t e a u) + flagN (lowClaim X D s t (-e) b v) := by
  have hn := h.not_opposite G J
  have hp : lowP X D s t e a b = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro k
    obtain ⟨z,F⟩ := lowP_of_pos k
    exact F.no_corner h
  rw [lowCostJump,lowCostJump,J.lowL_corner t h,J.rev.lowL_corner t h.rev,
    J.lowL_across G h,J.rev.lowL_across G h.rev,hp,lowE_zero hn]
  have h₁ := lowE_le X D s t e a b
  have h₂ := lowP_le X D s t e u v
  have left (k : t ≤ dist u b) : lowClaim X D s t e a u :=
    ⟨b,v,J,h.pins.2,hl,hr,fun _ => k,fun h => (hn h).elim⟩
  have right (k : t ≤ dist a v) : lowClaim X D s t (-e) b v :=
    J.claim_both h.pins.1 hl hr (fun _ => k) (fun h => (hn h).elim)
  rcases hl.lt_or_eq with l|l <;> rcases hr.lt_or_eq with r|r
  · rw [flagN_of l,flagN_of r];omega
  · have k := J.swap.rev.lowP_single (r.ge.trans_eq (dist_comm ..))
    rw [lowP_rev] at k
    rw [flagN_of l,flagN_of (left r.ge)];omega
  · have k := J.swap.lowP_single l.ge
    rw [flagN_of r,flagN_of (right l.ge)];omega
  have k := J.swap.lowP_single l.ge
  rw [flagN_of (left r.ge),flagN_of (right l.ge)]
  by_cases g : 0 < lowP X D s t e u v
  · have := J.lowE_one l.ge r.ge g
    omega
  omega

end Jump
end

-- LowBasePrice
section
namespace Jump
variable (J : Jump (outer X D s) e a b u v)
include J

lemma low_no_end (G : LowThird X D s t) (ha : a ∉ active X D) :
    lowL X D s t e a b = 0 ∧ lowL X D s t e u v = 0 := by
  constructor
  · apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨z,F⟩ := lowL_of_pos h
    exact ha F.va
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨z,F⟩ := lowL_of_pos h
  exact ha (G.pin_partner F.va J.end_left.toBase)

lemma lowP_flat (G : LowThird X D s t) (h : dist a v = t)
    (hn : ¬lowCorner X D s e a b) :
    lowCostJump X D s t e a b ≤ flagN (dist u b < t) + flagN (a ∈ active X D) := by
  have k := h.ge.trans_eq (dist_comm ..)
  rw [lowCostJump,J.rev.lowL_zero k,lowE_zero hn]
  have lp := J.rev.lowP_single k
  rw [lowP_rev] at lp
  by_cases l : 0 < lowL X D s t e a b
  · obtain ⟨z,F⟩ := lowL_of_pos l
    have := (lowPL X D s t e a b).resolve_right l.ne'
    rw [flagN_of (F.plain J),flagN_of F.va]
    have := lowL_le X D s t e a b
    omega
  by_cases ha : a ∈ active X D
  · rw [flagN_of ha];omega
  by_cases r : dist u b < t
  · rw [flagN_of r];omega
  by_cases p : 0 < lowP X D s t e a b
  · obtain ⟨z,H⟩ := lowP_of_pos p
    exact (ha (G.pin_partner (H.pinned J.start.toBase (not_lt.mp r)) J.end_left.toBase)).elim
  omega

lemma low_pair_flat (G : LowThird X D s t) (h : dist a v = t)
    (hn : ¬lowCorner X D s e a b) (hk : ¬lowCorner X D s e u v) :
    lowCostJump X D s t e a b + lowCostJump X D s t e u v ≤
      2 * flagN (dist u b < t) + flagN (a ∈ active X D) + flagN (b ∈ active X D) := by
  have l := J.lowP_flat G h hn
  have r := J.swap.rev.lowP_flat G ((dist_comm ..).trans h) fun k => hk (by simpa using k.rev)
  have hv : v ∈ active X D ↔ b ∈ active X D :=
    ⟨fun k => G.pin_partner k J.end_right.toBase,fun k => G.pin_partner k J.finish.toBase⟩
  rw [lowCostJump_rev,dist_comm b u,hv] at r
  omega

lemma low_no_corner (G : LowThird X D s t)
    (hn : ¬lowCorner X D s e a b) (hk : ¬lowCorner X D s e u v) :
    lowCostJump X D s t e a b + lowCostJump X D s t e u v ≤
      4 + flagN (a ∈ active X D) + flagN (b ∈ active X D) := by
  rw [lowCostJump,lowCostJump,lowE_zero hn,lowE_zero hk]
  have a₁ := lowL_le X D s t e a b
  have a₂ := lowL_le X D s t (-e) b a
  have b₁ := lowL_le X D s t e u v
  have b₂ := lowL_le X D s t (-e) v u
  have c₁ := lowP_le X D s t e a b
  have c₂ := lowP_le X D s t e u v
  have p₁ := lowPL X D s t e a b
  have p₂ := lowPL X D s t (-e) b a
  have p₃ := lowPL X D s t e u v
  have p₄ := lowPL X D s t (-e) v u
  rw [lowP_rev] at p₂ p₄
  by_cases h : a ∈ active X D
  case neg => obtain ⟨_,_⟩ := J.low_no_end G h;omega
  by_cases k : b ∈ active X D
  case neg => obtain ⟨_,_⟩ := J.rev.low_no_end G k;omega
  rw [flagN_of h,flagN_of k]
  have r := J.lowL_both t
  have s := J.rev.lowL_both t
  omega

lemma low_plain (G : LowThird X D s t) (hl : dist a v ≤ t) (hr : dist u b ≤ t)
    (hn : ¬lowCorner X D s e a b) (hk : ¬lowCorner X D s e u v) :
    lowCostJump X D s t e a b + lowCostJump X D s t e u v ≤
      2 * (flagN (dist a v < t) + flagN (dist u b < t)) +
        flagN (lowClaim X D s t e a u) + flagN (lowClaim X D s t (-e) b v) := by
  have h₁ : flagN (b ∈ active X D) ≤ flagN (lowClaim X D s t e a u) :=
    flagN_mono fun hb => ⟨b,v,J,hb,hl,hr,fun k => (hn k).elim,fun k => (hk k).elim⟩
  have h₂ : flagN (a ∈ active X D) ≤ flagN (lowClaim X D s t (-e) b v) :=
    flagN_mono fun ha => J.claim_both ha hl hr (fun k => (hn k).elim) (fun k => (hk k).elim)
  rcases hl.lt_or_eq with l|l
  · rcases hr.lt_or_eq with r|r
    · have := J.low_no_corner G hn hk
      rw [flagN_of l,flagN_of r]
      omega
    have := J.rev.low_pair_flat G ((dist_comm ..).trans r)
      (fun k => hn (by simpa using k.rev)) (fun k => hk (by simpa using k.rev))
    rw [lowCostJump_rev,lowCostJump_rev,dist_comm v a] at this
    omega
  have := J.low_pair_flat G l hn hk
  omega

end Jump
end

-- LowJumpPrice
section
namespace Jump
variable (J : Jump (outer X D s) e a b u v)
include J

lemma low_flagged (G : LowThird X D s t) (h : dist a v = s) :
    lowCostJump X D s t e a b ≤ flagN (dist u b < t) := by
  have ht := G.lt.trans_eq h.symm
  have hp : lowP X D s t e a b = 0 :=
    Nat.eq_zero_of_not_pos fun k => ht.not_ge (J.lowP_force k).1
  have he : lowE X D s t e a b = 0 :=
    Nat.eq_zero_of_not_pos fun k => ht.not_ge (J.lowE_force k).1
  rw [lowCostJump,J.rev.lowL_zero (ht.le.trans_eq (dist_comm ..)),hp,he]
  rcases lt_or_ge (dist u b) t with k|k
  · rw [flagN_of k]
    simpa using J.lowL_marked h
  rw [J.lowL_zero k];simp

lemma low_marker (G : LowThird X D s t) (h : dist a v = s) :
    lowCostJump X D s t e a b + lowCostJump X D s t e u v ≤ 2*flagN (dist u b < t) := by
  have h₁ := J.low_flagged G h
  have h₂ := J.swap.rev.low_flagged G ((dist_comm ..).trans h)
  rw [lowCostJump_rev,dist_comm b u] at h₂
  omega

lemma low_class (G : LowThird X D s t) : dist u b = s ∨ dist u b ≤ t := by
  apply or_iff_not_imp_left.mpr
  intro hn
  apply G.cap_t (outer_X J.other.left) (outer_X J.edge.right)
  apply LE.le.lt_of_ne _ hn
  apply G.cap _ (outer_X J.other.left) _ (outer_X J.edge.right)
  intro h
  have B := G.pin_base (outer_X J.other.left) (outer_X J.edge.right) h
  exact J.not_bp ((G.base_outer B.left).mpr B)

lemma low_pair (G : LowThird X D s t) :
    lowCostJump X D s t e a b + lowCostJump X D s t e u v ≤
      2 * (flagN (dist a v < t) + flagN (dist u b < t)) +
        flagN (lowClaim X D s t e a u) + flagN (lowClaim X D s t (-e) b v) := by
  rcases J.swap.low_class G with m|hl
  · have := J.low_marker G m
    omega
  rcases J.low_class G with m|hr
  · have := J.swap.low_marker G m
    omega
  by_cases h : lowCorner X D s e a b
  · exact J.low_corner_pair G h hl hr
  by_cases k : lowCorner X D s e u v
  · have r := J.swap.low_corner_pair G k hr hl
    have eq₁ : lowClaim X D s t e u a ↔ lowClaim X D s t e a u :=
      ⟨fun h => h.swap G,fun h => h.swap G⟩
    have eq₂ : lowClaim X D s t (-e) v b ↔ lowClaim X D s t (-e) b v :=
      ⟨fun h => h.swap G,fun h => h.swap G⟩
    rw [eq₁,eq₂] at r
    omega
  exact J.low_plain G hl hr h k

end Jump
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- LowVacancy
section
lemma lowClaim.no_frame (h : lowClaim X D s t e a u) (G : LowThird X D s t)
    (H : Frame (outer X D s) e s t a u z w) : False := by
  obtain ⟨b,v,J,_,k,_⟩ := h
  obtain rfl := J.other.unique H.last
  apply G.lt.not_ge
  rw [dist_comm] at k
  exact H.right.elim (fun B => (G.base_s B).trans k) fun h => h.2.ge.trans k

lemma lowClaim.no_frames (h : lowClaim X D s t e a u) (G : LowThird X D s t) (hf : f^2=1) :
    (a,u) ∉ innerFrames X D s t f := by
  intro k
  obtain ⟨z,w,H⟩ := mem_frameBases.mp (mem_inter.mp k).2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hf.trans h.seam.sign.symm) with rfl|rfl
  · exact h.no_frame G H
  exact (h.swap G).no_frame G (by simpa using H.rev)

lemma lowClaim.vacant (h : lowClaim X D s t e a u) (G : LowThird X D s t) (hf : f^2=1)
    (ha : a ∈ innerEnds X D s) : (a,u) ∈ vacantFrames X D s t f := by
  obtain ⟨hu,hs⟩ := G.inner_mate ha h.seam.toBase
  refine mem_sdiff.mpr ⟨mem_links.mpr ⟨ha,hu,hs⟩,fun k => ?_⟩
  exact (mem_union.mp k).elim (h.no_frames G hf)
    (fun l => (h.swap G).no_frames G hf (mem_swap_image.mp l))

def lowClaims (X : Finset Pt) (D s t e : ℝ) :=
  ∑ m ∈ bases (active X D), flagN (lowClaim X D s t e m.1 m.2)

def lowCollected (X : Finset Pt) (D s t e : ℝ) :=
  ∑ m ∈ seams (outer X D s) e, flagN (lowClaim X D s t e m.1 m.2)

lemma LowThird.vacancy (G : LowThird X D s t) (e : ℝ) (hf : f^2=1) :
    lowCollected X D s t e ≤ lowClaims X D s t e + (vacantFrames X D s t f).card := by
  let P := fun m : Pt × Pt => lowClaim X D s t e m.1 m.2
  have h : (seams (outer X D s) e).filter P ⊆
      (bases (active X D)).filter P ∪ vacantFrames X D s t f := by
    rintro ⟨a,u⟩ hm
    have k : lowClaim X D s t e a u := (mem_filter.mp hm).2
    rcases mem_union.mp k.seam.left with ha|ha
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_bases.mpr
        ((G.base_outer ha).mp k.seam.toBase),k⟩)
    exact mem_union_right _ (k.vacant G hf ha)
  rw [lowCollected,lowClaims,flags_card _ P,flags_card _ P]
  exact (card_le_card h).trans (card_union_le ..)

lemma LowThird.claims_sum (G : LowThird X D s t) (e : ℝ) :
    (∑ m ∈ allJumps X D s e, flagN (lowClaim X D s t e m.1 (mates (outer X D s) e m).1)) +
    (∑ m ∈ allJumps X D s e, flagN (lowClaim X D s t (-e) m.2 (mates (outer X D s) e m).2)) =
    lowCollected X D s t e + lowCollected X D s t (-e) := by
  have h := G.edge_sum e (fun a u => flagN (lowClaim X D s t e a u))
  have k := G.edge_sum (-e) (fun b v => flagN (lowClaim X D s t (-e) b v))
  have r := rev_jump_sum X D s e (fun m => flagN (lowClaim X D s t (-e) m.1
    (facing (outer X D s) (-e) m.1)))
  exact congrArg₂ Nat.add h (r.trans k)
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- LowJumpSum
section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma jump_total (e : ℝ) :
    2*lowJumpBill X D s t e ≤ 4*(shortJumps (outer X D s) e t).card +
      lowCollected X D s t e + lowCollected X D s t (-e) := by
  let C := outer X D s
  let F := fun m : Pt × Pt => lowCostJump X D s t e m.1 m.2
  have h : ∀ m ∈ allJumps X D s e, F m + F (mates C e m) ≤
      2 * (flagN (∃ u v, Jump C e m.1 m.2 u v ∧ dist m.1 v < t) +
        flagN (∃ u v, Jump C e m.1 m.2 u v ∧ dist u m.2 < t)) +
      flagN (lowClaim X D s t e m.1 (mates C e m).1) +
      flagN (lowClaim X D s t (-e) m.2 (mates C e m).2) := by
    intro m hm
    have J := mate_jump hm
    apply (J.low_pair G).trans
    apply Nat.add_le_add _ le_rfl
    apply Nat.add_le_add _ le_rfl
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (flagN_mono fun h => ⟨_,_,J,h⟩)
      (flagN_mono fun h => ⟨_,_,J,h⟩))
  have k := sum_le_sum h
  rw [sum_add_distrib,sum_mates,sum_add_distrib,sum_add_distrib,← mul_sum,
    sum_add_distrib,flags_card,flags_card,add_assoc] at k
  rw [G.claims_sum] at k
  change lowJumpBill X D s t e + lowJumpBill X D s t e ≤
    2*((shortJumps C e t).card + (backJumps C e t).card) +
      (lowCollected X D s t e + lowCollected X D s t (-e)) at k
  have := back_le C e t
  change _ ≤ 4*(shortJumps C e t).card + _ + _
  omega

lemma after_jumps (he : e^2=1) :
    8 + 4*(lowSpare X D s t).card + lowRemain X D s t e ≤
      lowClaims X D s t e + lowClaims X D s t (-e) +
      2*(doubleFrames X D s t e).card + 2*lowOddBill X D s t := by
  have := G.invoice he
  have := G.total_cover he
  have := G.jump_total e
  have := G.vacancy e he
  have := G.vacancy (-e) he
  omega

end LowThird
end

-- LowMirror
section
lemma double_axis_value {W U V P Z M N : ℝ}
    (hw : 0 < W) (_hu : 0 ≤ U) (hu' : U ≤ W) (hv : 0 ≤ V) (hv' : V ≤ W)
    (h₁ : W*Z = U*V) (h₂ : P^2 = Z*(4*W-U-V+P))
    (hm : 4*M^2 = 4*V*(W+P)-(V+P)^2)
    (hn : 4*N^2 = 4*V*W-(V+P-Z)^2) (hp : 0 ≤ M*N) :
    4*M*N = 2*V*(W+P+W-Z)-(V+P)*(V+P-Z) := by
  let Q := 2*V*(W+P+W-Z)-(V+P)*(V+P-Z)
  have pos : 0 ≤ Q := by
    apply nonneg_of_mul_nonneg_right _ hw
    have h₃ : 0 ≤ (4*W-V)*W-U*(4*W-U) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ 3*W-U by linarith only [hw,hu']),
        mul_nonneg (sub_nonneg.mpr hv') hw.le]
    unfold Q
    linarith only [congrArg (fun u => W*u) h₂,
      congrArg (fun u => u*(4*W-U)) h₁,mul_nonneg hv h₃]
  apply (sq_eq_sq₀ (by linarith only [hp]) pos).mp
  calc
    (4*M*N)^2 = 4*M^2*(4*N^2) := by ring
    _ = _ := by
      rw [hm,hn]
      unfold Q
      linarith only [congrArg (fun v => 4*V^2*v) h₂,congrArg (fun v => 4*V*Z*v) h₁]

lemma mirror_products {a y b w : Pt}
    (hay : dist a y = D) (hab : dist a b = s)
    (hyw : dist y w = s) (hbw : dist b w = t)
    (h₂ : (D^2-s^2)^2 = (D^2+t^2-2*s^2)*(4*s^2-l-dist y b^2+(D^2-s^2)))
    (h₁ : s^2*(D^2+t^2-2*s^2) = l*dist y b^2)
    (hl : 0 ≤ l) (hl' : l ≤ s^2) (hyb : dist y b ≤ s)
    (hs : 0 < s) (hn : y ≠ b) (h : 0 ≤ turn y b a*turn y b w) :
    dist a w^2 = D^2+t^2-2*s^2 := by
  have ha : 2*along y b a = dist y b^2+(D^2-s^2) := by
    have hh := along_eq y b a
    rw [dist_comm y a,hay,dist_comm b a,hab] at hh
    linarith only [hh]
  have hw : 2*along y b w = dist y b^2+(D^2-s^2)-(D^2+t^2-2*s^2) := by
    have hh := along_eq y b w
    rw [hyw,hbw] at hh
    linarith only [hh]
  have hh := double_axis_value (M:=turn y b a) (N:=turn y b w)
    (sq_pos_of_pos hs) hl hl' (sq_nonneg _) (sq_cap hyb) h₁ h₂
  have ca := coords y b a
  have cw := coords y b w
  rw [dist_comm y a,hay] at ca
  rw [hyw] at cw
  have h₃ := hh (by linarith only [ca,congrArg (fun v : ℝ => v^2) ha])
    (by linarith only [cw,congrArg (fun v : ℝ => v^2) hw]) h
  apply mul_left_cancel₀ (sq_pos_of_pos (dist_pos.mpr hn)).ne'
  linarith only [coords_dist y b a w,ca,cw,h₃,congrArg₂ (· * ·) ha hw]
end

-- LowMirrorSide
section
namespace DoubleGap
variable (H : DoubleGap X D s t e p b a y z x) (G : LowThird X D s t)
include H G

lemma ap_le : dist a p ≤ s :=
  (dist_comm ..).trans_le (G.rest_limit (inner_rest H.hp) (active_sub H.ha))

lemma yb_le : dist y b ≤ s := (H.swap G.toTop).ap_le G

lemma mirror_side (hw : w ∈ X) (hyw : dist y w = s) (hbw : dist b w = t) :
    Spin e y b w := by
  have hp := G.rest_limit (inner_rest H.hp) hw
  have ha := along_eq y b p
  rw [H.yp,dist_comm b p,H.pb G.toTop] at ha
  have hb := along_eq y b w
  rw [hyw,hbw] at hb
  have hc := along_eq y p w
  rw [H.yp,hyw] at hc
  have hd := coord_dot y b w p
  rw [along_commute y w p] at hd
  have hv := H.J.other.ne
  apply H.J.swap.back.transport H.J.edge.sign
  have hu : 0 < dist y b^2 * (s^2+t^2-dist y b^2) :=
    mul_pos (sq_pos_of_pos (dist_pos.mpr hv))
      (by linarith only [sq_cap (H.yb_le G),sq_pos_of_pos G.tpos])
  linarith only [hd,hu,congrArg₂ (· * ·) hb ha,
    congrArg (fun z => dist y b^2*z) hc,
    mul_le_mul_of_nonneg_left (sq_cap hp) (sq_nonneg (dist y b))]

lemma mirror_dist (hw : w ∈ X) (hyw : dist y w = s) (hbw : dist b w = t) :
    dist a w^2 = D^2+t^2-2*s^2 := by
  have hh := mul_pos H.J.swap.front (H.mirror_side G hw hyw hbw)
  rw [mul_mul_mul_comm,← sq,H.J.edge.sign,one_mul] at hh
  have hm := H.metric G.toThird
  exact mirror_products (H.ay G.toTop) H.ab hyw hbw hm.2 hm.1 (sq_nonneg _)
    (sq_cap (H.ap_le G)) (H.yb_le G) G.positive H.J.other.ne hh.le

lemma whole_side : s^2*dist a z^2 = dist a p^2*(4*s^2-dist a p^2) := by
  have hu := H.reflect G.toThird
  have h₁ := along_eq p b a
  have h₂ := along_eq p b z
  rw [H.pb G.toTop,dist_comm p a,dist_comm b a,H.ab] at h₁
  rw [H.pb G.toTop,dist_comm p z,← hu,dist_comm b z,H.zb] at h₂
  have h₃ := coords_dist p b a z
  have h₄ := coords p b a
  have ht : turn p b a = -turn p b z := by
    rw [turn_rev p b a,turn_rev p b z,(H.swap G.toTop).turn_eq G.toThird]
  have he : along p b z = along p b a := by linarith only [h₁,h₂]
  rw [H.pb G.toTop,he,show turn p b z = -turn p b a by rw [ht,neg_neg]] at h₃
  rw [H.pb G.toTop,dist_comm p a] at h₄
  linarith only [h₃,h₄,congrArg (fun v : ℝ => v^2) h₁]

end DoubleGap
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- LowMirrorScale
section
lemma mirror_half {S U V A B T L : ℝ} (hS : 0 < S) (hU : U ≤ S) (hV : V ≤ S)
    (h₁ : S*A = U*(4*S-U)) (h₂ : S*B = V*(4*S-V))
    (h₃ : 2*L ≤ A+B+2*T) (ha : A ≤ T) (hb : B ≤ T) : U-V ≤ 2*T-L := by
  by_cases h : U ≤ V
  · linarith only [h,h₃,ha,hb]
  apply le_of_mul_le_mul_left _ hS
  have h₄ : A-B ≤ 2*(2*T-L) := by linarith only [ha,h₃]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₄ hS.le,
    mul_nonneg (sub_nonneg.mpr (not_le.mp h).le)
      (show 0 ≤ 2*S-U-V by linarith only [hU,hV])]

lemma mirror_length {S U V P Z A B T L : ℝ} (hS : 0 < S) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hU : U ≤ S) (hV : V ≤ S) (hl : T < S) (hp : P = L-S) (hz : Z=L+T-2*S)
    (h₀ : S*Z = U*V) (h : P^2=Z*(4*S-U-V+P))
    (h₁ : S*A = U*(4*S-U)) (h₂ : S*B = V*(4*S-V))
    (h₃ : 2*L ≤ A+B+2*T) (ha : A ≤ T) (hb : B ≤ T) :
    U+V+S ≤ 2*T := by
  have h₄ := mirror_half hS hU hV h₁ h₂ h₃ ha hb
  have h₅ := mirror_half hS hV hU h₂ h₁ (by rwa [add_comm B A] : 2*L ≤ B+A+2*T) hb ha
  have hk : (U+V-P)*(U+V+P-Z)=(U-V)^2 := by linarith only [h,h₀]
  have hg : 0 < U+V+P-Z := by linarith only [hu,hv,hp,hz,hl]
  have hm : (U-V)^2 ≤ (2*T-L)*(U+V+P-Z) := by
    rcases le_total V U with k|k
    · rw [sq]
      exact mul_le_mul h₄ (by linarith only [hv,hp,hz,hl]) (sub_nonneg.mpr k)
        ((sub_nonneg.mpr k).trans h₄)
    rw [show (U-V)^2=(V-U)*(V-U) by ring]
    exact mul_le_mul h₅ (by linarith only [hu,hp,hz,hl]) (sub_nonneg.mpr k)
      ((sub_nonneg.mpr k).trans h₅)
  linarith only [le_of_mul_le_mul_right (hk.le.trans hm) hg,hp]

lemma LowThird.mirror_conflict (G : LowThird X D s t) (ha : a ∈ X) (hw : w ∈ X)
    (hn : a ≠ w) (hd : dist a w^2=D^2+t^2-2*s^2)
    (hm : (D^2-s^2)^2 = (D^2+t^2-2*s^2)*(4*s^2-l-r+(D^2-s^2)))
    (h : l+r+s^2 ≤ 2*t^2) : False := by
  obtain ⟨d,M⟩ := G.minimal
  have hl := M.le ha hw hn
  have ht := (sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt
  have he := Real.sq_sqrt (show 0 ≤ 4*s^2-t^2 by linarith only [ht,sq_nonneg s])
  let R := Real.sqrt (4*s^2-t^2)
  have hu : D^2-s^2-dist a w^2 < R*dist a w := by
    unfold R
    linarith only [G.separation M,(sq_le_sq₀ M.pos.le dist_nonneg).mpr hl,mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (4*s^2-t^2))]
  have hv := (sq_lt_sq₀ (by linarith only [ht,hd] : 0 ≤ D^2-s^2-dist a w^2)
    (show 0 ≤ R*dist a w from mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mpr hu
  rw [mul_pow,show R^2=4*s^2-t^2 from he] at hv
  rw [← hd] at hm
  linarith only [hv,hm,mul_le_mul_of_nonneg_left h (sq_nonneg (dist a w)),
    congrArg (fun x => dist a w^2*x) hd]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- LowMirrorRoom
section
def LowRoom (X : Finset Pt) (D s : ℝ) : Prop :=
  3 ≤ components X D ∨ 3 ≤ (innerEnds X D s).card

lemma Step.over (L : Step C e a p) (K : Step C e p z)
    (hx : x ∈ C) (hax : a ≠ x) (hzx : z ≠ x) (hpx : p ≠ x) :
    Spin e a z x :=
  (L.held.mid_spin L.right K.right hx L.left (K.side hx hpx hzx) (L.side hx hax hpx).rot).rot.rot

namespace DoubleGap
variable (H : DoubleGap X D s t e p b a y z x) (G : LowThird X D s t)
include H G

lemma pins_side : Step (active X D) e a z := by
  refine ⟨G.held,H.J.edge.sign,H.ha,H.hz,H.az,?_⟩
  intro w hw haw hzw
  exact H.J.edge.over H.K.edge (pin_outer hw) haw hzw (active_ne_inner hw H.hp).symm

lemma other_inner (h : 3 ≤ (innerEnds X D s).card) :
    ∃ w ∈ innerEnds X D s, p ≠ w ∧ Spin e a w y := by
  have h₀ : ¬innerEnds X D s ⊆ ({p,b} : Finset Pt) := by
    intro k
    have hl := (card_le_card k).trans (card_insert_le ..)
    rw [card_singleton] at hl
    omega
  obtain ⟨w,hw,hn⟩ := not_subset.mp h₀
  simp only [mem_insert,mem_singleton,not_or] at hn
  obtain ⟨d,F⟩ := G.outer_paired.pair (inner_outer hw)
  have hd := (G.inner_mate hw F).1
  have hpd : p ≠ d := by
    intro he
    subst d
    exact (H.K.start.last F.flip hn.2).skew (spin_neg.mp (H.J.finish.last F.flip hn.2))
  have hy := (H.swap G.toTop).ha
  rcases G.outer_held.spin_or H.J.edge.sign H.J.edge.left F.left H.J.other.left
    (active_ne_inner H.ha hw) H.J.start.ne (active_ne_inner hy hw).symm with k|k
  · exact ⟨w,hw,Ne.symm hn.1,k⟩
  exact ⟨d,hd,hpd,spin_neg.mp (H.J.start.toBase.cross F (sign_neg H.J.edge.sign) k.rev
    (active_ne_inner H.ha hd) (active_ne_inner hy hd))⟩

lemma outer_short (h : LowRoom X D s) : dist a z ≤ t := by
  rcases h with h|h
  · exact Broad.side ⟨G.toThird,h⟩ (H.pins_side G)
  obtain ⟨w,hw,hn,k⟩ := H.other_inner G h
  have hh := (dist_comm ..).trans_le (G.rest_limit (inner_rest hw) (active_sub H.ha))
  have ha : dist a w < dist a y := hh.trans_lt (G.gap.trans_eq (H.ay G.toTop).symm)
  have r := H.J.edge.over H.K.edge (inner_outer hw) (active_ne_inner H.ha hw)
    (active_ne_inner H.hz hw) hn
  have hx := G.outer_paired.toMutual.incline_dir H.J.edge.left H.K.edge.right
    (inner_outer hw) H.J.other.left r k ⟨y,H.J.other.left,ha⟩
  exact G.cap_t (active_sub H.ha) (active_sub H.hz) ((hx.resolve_right ha.asymm).trans_le hh)

end DoubleGap
end

-- LowMirrorEnd
section
namespace DoubleGap
variable (H : DoubleGap X D s t e p b a y z x) (G : LowThird X D s t)
include H G

lemma mirror_sum (h : LowRoom X D s) :
    dist a p^2 + dist y b^2 + s^2 ≤ 2*t^2 := by
  have h₁ : 2*D^2 ≤ dist a z^2+dist y x^2+2*t^2 := by
    have hh := four_le a y z x
    rw [H.ay G.toTop,H.zx G.toTop,H.ax,H.yz] at hh
    linarith only [hh]
  have hm := H.metric G.toThird
  exact mirror_length (sq_pos_of_pos G.positive) (sq_nonneg _) (sq_nonneg _)
    (sq_cap (H.ap_le G)) (sq_cap (H.yb_le G))
    ((sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt) rfl rfl hm.1 hm.2
    (H.whole_side G) ((H.swap G.toTop).whole_side G) h₁ (sq_cap (H.outer_short G h))
      (sq_cap ((H.swap G.toTop).outer_short G h))

lemma no_mirror (h : LowRoom X D s) (hw : w ∈ X) (hyw : dist y w = s) (hbw : dist b w = t) :
    False := by
  have hn : a ≠ w := by
    intro he
    subst w
    exact G.gap.ne (hyw.symm.trans ((dist_comm ..).trans (H.ay G.toTop)))
  exact G.mirror_conflict (active_sub H.ha) hw hn (H.mirror_dist G hw hyw hbw)
    (H.metric G.toThird).2 (H.mirror_sum G h)

end DoubleGap
end

-- LowSmallRoom
section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma inner_border (hr : ¬Dry X D s) (hs : (innerEnds X D s).card ≤ 2)
    (he : e^2=1) : (borderSteps X D s e).Nonempty := by
  obtain ⟨p,hp,q,hq,h⟩ := G.has_inside hr
  have hi : p ∈ innerEnds X D s := mem_pin hp hq h
  obtain ⟨b,B⟩ := G.outer_paired.pair (inner_outer hi)
  obtain ⟨hb,_⟩ := G.inner_mate hi B
  obtain ⟨a,L⟩ := G.outer_paired.retreat he (inner_outer hi)
  have ha : a ∈ active X D := by
    rcases mem_union.mp L.left with k|k
    · exact k
    have hu := card_erase_add_one hi
    have hl : ((innerEnds X D s).erase p).card ≤ 1 := by omega
    obtain rfl : a = b := card_le_one.mp hl _ (mem_erase.mpr ⟨L.ne,k⟩)
      _ (mem_erase.mpr ⟨B.ne.symm,hb⟩)
    exact (G.outer_paired.no_side L B.flip).elim
  rcases G.outer_paired.shared L with ⟨c,U,V⟩|⟨u,v,J⟩
  · exact (active_inner_out (G.pin_partner ha U.toBase) (G.inner_mate hi V.toBase).1).elim
  exact ⟨(a,p),J.mem ha hi⟩

lemma room_of_unused (hx : (unused X D s).Nonempty) : LowRoom X D s := by
  by_contra hh
  have h₁ : ¬3 ≤ components X D := fun h => hh (.inl h)
  have h₂ : ¬3 ≤ (innerEnds X D s).card := fun h => hh (.inr h)
  have := G.two_components
  have hu := card_pos.mpr hx
  have := G.unused_lt
  have := G.isolated_bound
  have F : TightLow X D s t := ⟨G,by omega⟩
  have hn : hubs X D = ∅ := by
    by_contra! k
    have := (G.two_isolate (by omega) k).2.1
    omega
  have h₃ : solos X D s = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨a,ha,haz⟩ := solo_owner hz
    have k := F.solo_hub ha hz haz
    rw [hn] at k
    exact notMem_empty _ k
  have hv := G.bare_size hn
  have he : (1:ℝ)^2 = 1 := by norm_num
  have hp := card_pos.mpr (G.inner_border (G.four_wet (by omega)) (by omega) he)
  have := G.open_count he
  have := G.corner_limit 1
  have h := G.cornersY_count he
  rw [G.no_fixed,card_empty] at h
  have hs : (solos X D s).card + (cornersY X D s).card = (singleEnd X D s).card :=
    card_sdiff_add_card_eq_card (show cornersY X D s ⊆ singleEnd X D s from heavy_sub)
  rw [h₃,card_empty] at hs
  have := point_sum X D s
  have := G.toBad.nine
  omega

end LowThird
end

-- LowMirrorPrice
section
namespace DoubleGap
variable (H : DoubleGap X D s t e p b a y z x) (G : LowThird X D s t)
include H G

omit G in
lemma no_claim (h : lowClaim X D s t e a y) : False := by
  obtain ⟨q,v,J,hq,_⟩ := h
  obtain rfl := H.J.edge.unique J.edge
  exact active_inner_out hq H.hp

lemma fixed (F : LowLeg X D s t (-e) y a w) : p = w := by
  rcases F.kind with ⟨L,_⟩|⟨W,_⟩
  · exact H.J.edge.unique (by simpa using L.rev)
  have hw := G.jump_hit H.J.swap W.edge.left W.rz W.az (spin_neg.mp W.dir) H.ab
  exact (active_inner_out (last_pin W.hz (inner_X H.hb) hw) H.hb).elim

lemma large_leg (hr : LowRoom X D s) (F : LowRow X D s t e a y i j) :
    dist i a = D := by
  apply F.cases.resolve_right
  intro hi
  obtain rfl := H.fixed G F.other
  exact (H.swap G.toTop).no_mirror G hr F.xz ((dist_comm ..).trans hi)
    ((dist_comm ..).trans (F.small_value hi))

lemma price (hr : LowRoom X D s) :
    (lowSide X D s t e a y).card ≤ flagN (a ∈ hubs X D) := by
  have hs : (lowSide X D s t e a y).card ≤ 1 := by
    apply card_le_one.mpr
    intro m hm n hn
    have F := mem_lowSide.mp hm
    have K := mem_lowSide.mp hn
    exact Prod.ext (F.unique_left K ((H.large_leg G hr F.toLowRow).trans
      (H.large_leg G hr K.toLowRow).symm)) ((H.fixed G F.other).symm.trans (H.fixed G K.other))
  by_cases k : (lowSide X D s t e a y).Nonempty
  · obtain ⟨m,hm⟩ := k
    have F := mem_lowSide.mp hm
    have h := hub_of F.xa F.xz F.xu F.dir.bc
      ((dist_comm ..).trans (H.large_leg G hr F.toLowRow)) F.au
    rwa [flagN_of h]
  rw [not_nonempty_iff_eq_empty.mp k,card_empty]
  exact Nat.zero_le _

lemma reserve (hr : LowRoom X D s) : 2 ≤ lowReserve X D s t e a y := by
  have hl := H.price G hr
  have hu := (H.swap G.toTop).price G hr
  have k : flagN (a ∈ hubs X D) + flagN (y ∈ hubs X D) ≤ 1 := by
    by_cases ha : a ∈ hubs X D
    · have hy := (mem_sdiff.mp (G.seam_leaf ((G.seam_outer H.ha).mp H.J.seam) ha)).2
      rw [flagN_off hy,flagN_of ha]
    rw [flagN_off ha,zero_add]
    exact flagN_le _
  have := lowReserve_eq X D s t e a y
  have := lowCost_eq X D s t e a y
  have := lowCost_eq X D s t e y a
  omega

end DoubleGap
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- LowTicket
section
def lowDouble (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :=
  LowRoom X D s ∧ ∃ p b z x, DoubleGap X D s t e p b a u z x

def lowTicket (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :=
  flagN (lowClaim X D s t e a u) + flagN (lowDouble X D s t e a u)

def lowTickets (X : Finset Pt) (D s t e : ℝ) :=
  ∑ m ∈ bases (active X D), lowTicket X D s t e m.1 m.2

lemma lowTicket_le (X : Finset Pt) (D s t e : ℝ) (a u : Pt) : lowTicket X D s t e a u ≤ 1 := by
  unfold lowTicket
  by_cases h : lowDouble X D s t e a u
  · obtain ⟨_,p,b,z,x,H⟩ := h
    rw [flagN_off H.no_claim,zero_add]
    exact flagN_le _
  rw [flagN_off h,add_zero]
  exact flagN_le _

lemma lowTicket_small (h : ¬LowRoom X D s) (e : ℝ) (t : ℝ) :
    lowTickets X D s t e = lowClaims X D s t e := by
  simp [lowTickets,lowClaims,lowTicket,lowDouble,h,flagN]

lemma lowDouble.reserve (h : lowDouble X D s t e a u) (G : LowThird X D s t) :
    2 ≤ lowReserve X D s t e a u := by
  obtain ⟨hr,p,b,z,x,H⟩ := h
  exact H.reserve G hr

lemma lowTicket.swap (G : LowThird X D s t) (e : ℝ) (a u : Pt) :
    lowTicket X D s t e u a = lowTicket X D s t e a u := by
  have h : lowClaim X D s t e u a ↔ lowClaim X D s t e a u :=
    ⟨fun H => H.swap G,fun H => H.swap G⟩
  have k : lowDouble X D s t e u a ↔ lowDouble X D s t e a u := by
    constructor <;> rintro ⟨hr,p,b,z,x,H⟩ <;> exact ⟨hr,b,p,x,z,H.swap G.toTop⟩
  rw [lowTicket,lowTicket,h,k]

lemma LowThird.double_small (G : LowThird X D s t) (e : ℝ) (h : ¬LowRoom X D s) :
    (doubleFrames X D s t e).card ≤ 2 := by
  have hl : (innerEnds X D s).card ≤ 2 := by
    by_contra! k
    exact h (.inr k)
  apply le_trans _ hl
  apply card_le_card_of_injOn Prod.fst
  · intro m hm
    obtain ⟨_,_,_,_,H⟩ := G.double_of_mem hm
    exact H.hp
  intro m hm n hn hmn
  obtain ⟨_,_,_,_,H⟩ := G.double_of_mem hm
  obtain ⟨_,_,_,_,K⟩ := G.double_of_mem hn
  exact Prod.ext hmn (H.K.start.unique (hmn.symm ▸ K.K.start))

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma ticket_cost (hr : LowRoom X D s) (e : ℝ) :
    lowClaims X D s t e + (doubleFrames X D s t e).card ≤ lowTickets X D s t e ∧
    lowClaims X D s t (-e) + (doubleFrames X D s t e).card ≤ lowTickets X D s t (-e) := by
  simp only [lowTickets,lowTicket,sum_add_distrib,lowClaims]
  constructor
  · apply Nat.add_le_add_left
    rw [flags_card]
    apply relation_bound (fun m n => ∃ z x, DoubleGap X D s t e m.1 m.2 n.1 n.2 z x)
    · intro m hm
      obtain ⟨a,y,z,x,H⟩ := G.double_of_mem hm
      exact ⟨(a,y),mem_filter.mpr ⟨mem_bases.mpr ((G.base_outer H.ha).mp H.J.start.toBase),
        hr,m.1,m.2,z,x,H⟩,z,x,H⟩
    rintro m _ n _ o _ ⟨_,_,H⟩ ⟨_,_,K⟩
    exact Prod.ext (H.J.edge.unique K.J.edge) (H.J.other.unique K.J.other)
  apply Nat.add_le_add_left
  rw [flags_card]
  apply relation_bound (fun m n => ∃ z x, DoubleGap X D s t (-e) m.1 m.2 n.1 n.2 z x)
  · intro m hm
    obtain ⟨a,y,z,x,H⟩ := G.double_of_mem hm
    exact ⟨(z,x),mem_filter.mpr ⟨mem_bases.mpr ((G.base_outer H.hz).mp H.K.finish.toBase),
      hr,m.1,m.2,a,y,H.rev⟩,a,y,H.rev⟩
  rintro m _ n _ o _ ⟨_,_,H⟩ ⟨_,_,K⟩
  exact Prod.ext (H.J.edge.unique K.J.edge) (H.J.other.unique K.J.other)

lemma after_mirrors (he : e^2=1) (hr : LowRoom X D s) :
    8 + 4*(lowSpare X D s t).card + lowRemain X D s t e ≤ lowTickets X D s t e + lowTickets X D s t (-e) +
      2*lowOddBill X D s t := by
  have := G.after_jumps he
  obtain ⟨_,_⟩ := G.ticket_cost hr e
  omega

end LowThird
end

-- LowOneSide
section
lemma Jump.last_slot (J : Jump (outer X D s) e a b u v)
    (h : dist u b ≤ t) (F : LowLeg X D s t (-e) u a w) :
    LowSlot X D s t e u v a b w := by
  rcases F.kind with ⟨L,k⟩|⟨W,_⟩
  · obtain rfl := J.edge.unique (by simpa using L.rev)
    exact (F.lt.not_ge (k.trans ((dist_comm ..).trans_le h))).elim
  exact ⟨F.toLowThird,J.swap,W.hz,F.edge.left,W.za,spin_neg.mp W.dir⟩

namespace lowClaim
variable (H : lowClaim X D s t e a u)
include H

lemma last (F : LowLeg X D s t (-e) u a w) : dist w u = s := by
  obtain ⟨_,_,J,_,_,h,_⟩ := H
  exact (J.last_slot h F).za

lemma fixed : ¬lowChange X D s t (-e) u a := by
  rintro ⟨z,w,p,q,K,F,_,h⟩
  exact K.gap.ne ((H.last F.toLowLeg).symm.trans h)

lemma zero : (lowSide X D s t e a u).card = 0 ∨ (lowSide X D s t e u a).card = 0 := by
  by_contra! hn
  obtain ⟨m,hm⟩ := card_pos.mp (Nat.pos_of_ne_zero hn.1)
  obtain ⟨n,hn⟩ := card_pos.mp (Nat.pos_of_ne_zero hn.2)
  obtain ⟨_,_,J,_,k,h,_⟩ := H
  exact (J.last_slot h (mem_lowSide.mp hm).other).blocked
    (J.swap.last_slot k (mem_lowSide.mp hn).other)

lemma enough (h : ¬lowChange X D s t e a u) (k : ¬lowChange X D s t e u a)
    (G : LowThird X D s t) : 2 ≤ lowReserve X D s t e a u := by
  have := lowReserve_eq X D s t e a u
  have := lowCost_eq X D s t e a u
  have := lowCost_eq X D s t e u a
  have := lowSide_single h H.fixed
  have := lowSide_single k (H.swap G).fixed
  rcases H.zero with l|l <;> omega

lemma no_tight (G : TightLow X D s t) (ha : a ∈ active X D) : False := by
  obtain ⟨_,_,J,_,_,k,_⟩ := H
  exact G.lt.not_ge ((G.marked J ha).symm.trans_le k)

end lowClaim

lemma lowChange.hub (H : lowChange X D s t e a u) : a ∈ hubs X D := by
  obtain ⟨_,_,_,Z⟩ := H.seat
  exact Z.hub

lemma LowThird.claim_three (G : LowThird X D s t) (ha : a ∈ active X D)
    (H : lowClaim X D s t e a u) (h : a ∈ hubs X D) : 3 ≤ components X D := by
  by_contra! hn
  have := G.two_components
  exact H.no_tight (G.two_isolate (by omega) ⟨_,h⟩).2.2 ha
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- LowForceRoom
section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma tiny_claim (hj : components X D ≤ 2) (ha : a ∈ active X D)
    (H : lowClaim X D s t e a u) : ¬lowChange X D s t e a u :=
  fun k => (G.claim_three ha H k.hub).not_gt (by omega)

lemma tiny_reserve (hj : components X D ≤ 2) (B : Base (active X D) a u)
    (H : lowClaim X D s t e a u) : 2 ≤ lowReserve X D s t e a u :=
  H.enough (G.tiny_claim hj B.left H) (G.tiny_claim hj B.right (H.swap G)) G

lemma tiny_limit (hj : components X D ≤ 2) (e : ℝ) :
    lowClaims X D s t e + lowClaims X D s t (-e) ≤ lowRemain X D s t e := by
  unfold lowClaims lowRemain
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro m hm
  have B := mem_bases.mp hm
  have : flagN (lowClaim X D s t e m.1 m.2) ≤ 1 := flagN_le _
  have : flagN (lowClaim X D s t (-e) m.1 m.2) ≤ 1 := flagN_le _
  by_cases h : lowClaim X D s t e m.1 m.2
  · have := G.tiny_reserve hj B h
    omega
  by_cases k : lowClaim X D s t (-e) m.1 m.2
  · have l := G.tiny_reserve hj B k
    rw [lowReserve_flip] at l
    omega
  rw [flagN_off h,flagN_off k,zero_add]
  exact Nat.zero_le _

lemma room : LowRoom X D s := by
  by_contra hn
  have hj : components X D ≤ 2 := by
    by_contra! h
    exact hn (.inl h)
  have h : lowOddBill X D s t = 0 := by
    have k : unused X D s = ∅ :=
      not_nonempty_iff_eq_empty.mp fun hh => hn (G.room_of_unused hh)
    simp [lowOddBill,lowOdd,k]
  have := G.after_jumps (e:=1) (by norm_num)
  have := G.tiny_limit hj 1
  have := G.double_small 1 hn
  omega

end LowThird
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- LowCash
section
def lowCredit (X : Finset Pt) (D s t : ℝ) (a : Pt) :=
  a ∈ tipsD X D ∧ ∃ z ∈ lowSpare X D s t, dist z a = s

def lowCash (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :=
  lowReserve X D s t e a u + 2*flagN (lowCredit X D s t a) + 2*flagN (lowCredit X D s t u)

def lowCharge (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :=
  lowTicket X D s t e a u + lowTicket X D s t (-e) a u

def lowMargin (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :=
  lowCash X D s t e a u - lowCharge X D s t e a u

lemma lowCash_swap (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowCash X D s t e u a = lowCash X D s t e a u := by
  unfold lowCash
  rw [lowReserve_rev]
  omega

lemma lowCash_flip (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowCash X D s t (-e) a u = lowCash X D s t e a u := by
  rw [lowCash,lowReserve_flip,lowCash]

lemma lowCharge_swap (G : LowThird X D s t) (e : ℝ) (a u : Pt) :
    lowCharge X D s t e u a = lowCharge X D s t e a u := by
  rw [lowCharge,lowTicket.swap G,lowTicket.swap G (-e),lowCharge]

lemma lowCharge_flip (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowCharge X D s t (-e) a u = lowCharge X D s t e a u := by
  rw [lowCharge,neg_neg,add_comm,lowCharge]

lemma lowCharge_le (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowCharge X D s t e a u ≤ 2 :=
  Nat.add_le_add (lowTicket_le ..) (lowTicket_le ..)

lemma lowCharge_cases (h : 0 < lowCharge X D s t e a u) :
    lowClaim X D s t e a u ∨ lowClaim X D s t (-e) a u ∨
    lowDouble X D s t e a u ∨ lowDouble X D s t (-e) a u := by
  by_contra! k
  simp [lowCharge,lowTicket,flagN,k.1,k.2.1,k.2.2.1,k.2.2.2] at h

lemma lowMargin_swap (G : LowThird X D s t) (e : ℝ) (a u : Pt) :
    lowMargin X D s t e u a = lowMargin X D s t e a u := by
  rw [lowMargin,lowCash_swap,lowCharge_swap G,lowMargin]

lemma lowMargin_flip (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowMargin X D s t (-e) a u = lowMargin X D s t e a u := by
  rw [lowMargin,lowCash_flip,lowCharge_flip,lowMargin]

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma credit_sum : (∑ m ∈ bases (active X D), flagN (lowCredit X D s t m.1)) ≤
    (lowSpare X D s t).card := by
  rw [flags_card]
  apply relation_bound (fun m z => dist z m.1 = s)
  · intro m hm
    exact (mem_filter.mp hm).2.2
  rintro ⟨a,u⟩ hm ⟨b,v⟩ hn z hz h k
  have B : Base (active X D) a u := mem_bases.mp (mem_filter.mp hm).1
  have F : Base (active X D) b v := mem_bases.mp (mem_filter.mp hn).1
  have hab : a = b := simple_unique (solo_simple (lowSpare_sub hz)) (active_sub B.left)
    (active_sub F.left) h k
  subst b
  exact Prod.ext rfl (tipsD_unique (mem_filter.mp hm).2.1
    (active_sub B.right) (active_sub F.right) (G.base_pin B) (G.base_pin F))

lemma cash_sum (e : ℝ) :
    (∑ m ∈ bases (active X D), lowCash X D s t e m.1 m.2) ≤
    4*(lowSpare X D s t).card + lowRemain X D s t e := by
  have h := G.credit_sum
  have k := bases_swap (active X D) (fun m => flagN (lowCredit X D s t m.1))
  change (∑ m ∈ bases (active X D), flagN (lowCredit X D s t m.2)) = _ at k
  simp only [lowCash,sum_add_distrib,← mul_sum,lowRemain]
  omega

end LowThird
end

-- LowEnd
section
lemma lowTicket.seam (h : 0 < lowTicket X D s t e a u) :
    Seam (outer X D s) e a u := by
  by_cases k : lowClaim X D s t e a u
  · exact k.seam
  by_cases j : lowDouble X D s t e a u
  · obtain ⟨_,_,_,_,_,F⟩ := j
    exact F.J.seam
  simp [lowTicket,flagN,k,j] at h

lemma lowChange.one (h : lowChange X D s t e a u) :
    lowCharge X D s t e a u ≤ 1 := by
  obtain ⟨_,_,_,_,_,K,_,k⟩ := h
  have l : lowTicket X D s t (-e) a u = 0 :=
    Nat.eq_zero_of_not_pos fun n =>
      (K.large k).1 ((K.tip_outer K.edge.left).mp (lowTicket.seam n).toTip)
  rw [lowCharge,l,add_zero]
  exact lowTicket_le ..

lemma LowRow.extra (K : LowRow X D s t e a u z w) (Z : LowSeat X D s t a z)
    (h : lowSpent X D s t z) : ∃ x, LowExtra X D s t e a u z x := by
  obtain ⟨f,b,v,x,P⟩ := h
  obtain rfl := Z.only P.xa P.za
  obtain rfl := K.free_end Z.hz P.toLowLeg P.free
  obtain rfl := K.dir.sign_eq P.dir K.sign P.sign
  exact ⟨_,P⟩

structure LowEnd (X : Finset Pt) (D s t e : ℝ) (a b u v z w p x : Pt) : Prop
    extends LowEntry X D s t e a u z w where
  jump : Jump (outer X D s) e a b u v
  vb : b ∈ active X D
  av : dist a v ≤ t
  ub : dist u b ≤ t
  cond : lowCorner X D s e u v → t ≤ dist a v
  seat : LowSeat X D s t a z
  far : LowEntry X D s t e a u p w
  pa : dist p a = D
  more : LowExtra X D s t e a u z x

lemma lowClaim.loss (H : lowClaim X D s t e a u) (h : lowChange X D s t e a u)
    (k : lowCash X D s t e a u < 1) :
    ∃ b v z w p x, LowEnd X D s t e a b u v z w p x := by
  have hzero := h.absent
  have he : lowCost X D s t e a u = 4 := by
    have := lowReserve_eq X D s t e a u
    have := lowCost_eq X D s t e u a
    unfold lowCash at k
    omega
  have hn : ¬lowGift X D s t e a u := by
    intro hh
    have hl := lowSide_small H.fixed
    rw [lowSide_rev] at hl
    have hi := lowCost_eq X D s t e a u
    rw [flagN_of hh] at hi
    omega
  obtain ⟨z,w,p,q,K,F,hz,hp⟩ := h
  obtain rfl := K.flip.same F.flip H.fixed
  have Z := (K.by_seat hz (F.large hp).1).2
  have hs : lowSpent X D s t z := by
    by_contra hm
    exact hn ⟨z,w,K,Z,hm⟩
  obtain ⟨x,P⟩ := K.extra Z hs
  obtain ⟨b,v,J,hb,i,j,_,l⟩ := H
  exact ⟨b,v,z,w,p,x,K,J,hb,i,j,l,Z,F,hp,P⟩
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B : Finset Pt} {o : Pt × Pt}
open Real
-- LowEndOrder
section
namespace LowEnd
variable (K : LowEnd X D s t e a b u v z w p x)
include K

lemma W : LowSlot X D s t e u v a b w := K.jump.last_slot K.ub K.other
lemma E : LowSlot X D s t e u v a b x := K.jump.last_slot K.ub K.more.other
lemma claim : lowClaim X D s t e a u :=
  ⟨b,v,K.jump,K.vb,K.av,K.ub,fun h => by
    obtain ⟨y,F,_⟩ := h.slot K.toLowThird K.jump
    exact (F.blocked K.W).elim,K.cond⟩

lemma broad : Broad X D s t := ⟨K.toThird,K.claim_three K.edge.left K.claim K.seat.hub⟩
lemma hv : v ∈ active X D := K.pin_partner K.vb K.jump.finish.toBase
lemma bv : dist b v = D := K.outer_D K.vb K.jump.finish.toBase
lemma ab : dist a b ≤ t :=
  K.broad.side (K.jump.edge.restrict pin_outer K.edge.held K.edge.left K.vb)
lemma uv : dist u v ≤ t :=
  K.broad.side (K.jump.other.restrict pin_outer K.edge.held K.edge.right K.hv)

lemma wx : dist a w < dist a x := by
  have h := K.last K.W.za
  have F := K.other.small K.W.za
  have H := K.more.other.small K.E.za
  exact (h H).lt_of_ne fun hi => K.more.later (F.dist_diff H hi ▸ h)

lemma order : Spin e u w x :=
  spin_neg.mp ((K.more.other.small K.E.za).closer (K.other.small K.W.za) K.wx)

lemma closer_v : dist w v < dist x v :=
  ray_order (sign_neg K.sign) K.order.rev K.W.face.rev K.E.face.rev
    (K.W.az.trans K.E.az.symm)

lemma solo : w ∈ solos X D s :=
  K.W.solo (K.closer_v.trans_le (K.rest_limit K.E.rz K.E.xb)).ne

lemma clear : lowRest X D s t w = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have h := K.W.residual_dir hy
  have l := K.outer_trans K.W.ha (last_X (lowRest_sub hy)) K.W.xz K.E.xz h K.order
  have k := ray_order (sign_neg K.sign) K.order.rev h.rev l.rev (K.W.az.trans K.E.az.symm)
  exact k.not_ge ((K.last_diam K.E.hz (lowRest_sub hy)).trans_eq (mem_lowRest.mp hy).2.1.symm)

lemma idle : w ∈ lowIdle X D s t := by
  refine mem_sdiff.mpr ⟨K.solo,fun h => ?_⟩
  rcases mem_lowCoins.mp h with ⟨f,c,d,y,L⟩|⟨c,Z⟩
  · obtain rfl := simple_unique (solo_simple K.solo) K.xu L.xa K.W.za L.za
    obtain rfl := tipsD_unique K.more.tip_end K.xa L.xu K.ua L.au
    exact K.gap.ne ((L.free.2 K.far.xz (K.far.rev.small_value K.W.za)).symm.trans K.pa)
  obtain rfl := simple_unique (solo_simple K.solo) K.xu Z.xa K.W.za Z.za
  exact K.W.no_seat Z

lemma forced (h : ¬lowCredit X D s t u) : dist w v = t := by
  by_contra hn
  exact h ⟨K.more.tip_end,w,mem_filter.mpr ⟨K.idle,K.W.out_zero hn,K.clear⟩,K.W.za⟩

lemma last_hit (h : ¬lowCredit X D s t u) : dist x v = s :=
  K.next K.E.xz K.E.xb (K.rest_limit K.E.rz K.E.xb) ((K.forced h).symm.trans_lt K.closer_v)

lemma diagonal (h : ¬lowCredit X D s t u) : dist a v = t :=
  K.av.antisymm (K.cond ⟨x,K.E.hz,K.toTop,K.E.rz,K.edge.right,K.hv,K.E.za,K.last_hit h,
    K.sign,K.E.face.rot.rot⟩)

end LowEnd
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- LowEndSine
section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma separation_at (ha : a ∈ X) (hz : z ∈ X) (hn : a ≠ z) (k : dist a z ≤ t) :
    (D^2-s^2+dist a z^2)^2 < (4*D^2-t^2)*dist a z^2 := by
  obtain ⟨d,M⟩ := G.minimal
  have hl := M.le ha hz hn
  have ht := (sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt
  have hd := (sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap
  have he := Real.sq_sqrt (show 0 ≤ 4*s^2-t^2 by linarith only [ht,sq_nonneg s])
  let R := Real.sqrt (4*s^2-t^2)
  have h₁ : 0 < R*dist a z-(D^2-s^2-dist a z^2) := by
    unfold R
    linarith only [G.separation M,(sq_le_sq₀ M.pos.le dist_nonneg).mpr hl,
      mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (4*s^2-t^2))]
  have hr : dist a z ≤ R := by
    apply (sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
    rw [show R^2=4*s^2-t^2 from he]
    linarith only [sq_cap k,ht,sq_nonneg s]
  have h₂ : 0 < R*dist a z+(D^2-s^2-dist a z^2) := by
    linarith only [hd,mul_le_mul_of_nonneg_right hr (dist_nonneg (x:=a) (y:=z))]
  have h₃ : (R*dist a z)^2 = (4*s^2-t^2)*dist a z^2 := by
    rw [mul_pow,show R^2=4*s^2-t^2 from he]
  linarith only [h₃,mul_pos h₁ h₂]

lemma end_sine (hu : u ∈ X) (hz : z ∈ X) (he : e^2=1) (h : Spin e u a z)
    (hua : dist u a = D) (haz : dist a z = s) (k : dist u z ≤ t) :
    t*dist u z/2 < e*turn u a z := by
  have hd := along_eq u a z
  rw [hua,haz] at hd
  have hc := coords u a z
  rw [hua] at hc
  apply (sq_lt_sq₀ (div_nonneg (mul_nonneg G.tpos.le dist_nonneg) (by norm_num))
    (le_of_lt h)).mp
  rw [mul_pow e,he,one_mul]
  linarith only [hc,congrArg (fun v : ℝ => v^2) hd,G.separation_at hu hz h.ac k]

lemma low_fraction : s*(D^2-t^2) ≤ 2*D*(s^2-t^2) := by
  have h : 0 < 2*s-D-t := by linarith only [G.low]
  have l : 0 < 2*D*s+D*t+t^2 := by
    have := G.pos
    have := G.positive
    have := G.tpos
    positivity
  linarith only [mul_pos h l,mul_nonneg (sq_nonneg (D-t)) G.tpos.le]

end LowThird
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- LowEndScale
section
lemma low_end_span {c A : ℝ} (hd : 0 < D) (hc : 0 < c) (ht : 0 < t)
    (hg : t < D) (h : c ≤ t) (k : D^2-t^2 ≤ c*t) (ha : 2*A=D^2-t^2+c^2) :
    D^2 ≤ 2*t^2 ∧ 2*A^2 ≤ D^2*c^2 := by
  have hl : D^2 ≤ 2*t^2 := by linarith only [k,mul_le_mul_of_nonneg_right h ht.le]
  have hu : 2*t*A ≤ c*D^2 := by
    linarith only [congrArg (fun x => t*x) ha,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  have hpos : 0 ≤ A := by
    linarith only [ha,(sq_lt_sq₀ ht.le hd.le).mpr hg,sq_nonneg c]
  refine ⟨hl,le_of_mul_le_mul_left ?_ (sq_pos_of_pos hd)⟩
  have hn := (sq_le_sq₀ (mul_nonneg (by positivity) hpos) (by positivity)).mpr hu
  linarith only [hn,mul_le_mul_of_nonneg_right hl (sq_nonneg A)]

lemma low_end_mid {c r V : ℝ} (ht : t < s) (hg : s < D) (htp : 0 < t) (hr : 0 < r)
    (hm : (s^2-t^2+r^2)*V = r^2*(c^2+(s^2-t^2)/2))
    (hk : s*(D^2-t^2) ≤ 2*D*(s^2-t^2))
    (h : s^2-t^2+r^2 ≤ 2*r*s) :
    r*(c^2/2+(D^2-t^2)/8) ≤ D*V := by
  have hs := htp.trans ht
  have hd := hs.trans hg
  have hu := (sq_lt_sq₀ htp.le hs.le).mpr ht
  have hv : 0 < V := pos_of_mul_pos_right
    (hm.symm ▸ (show 0 < r^2*(c^2+(s^2-t^2)/2) from
      mul_pos (sq_pos_of_pos hr) (by linarith only [hu,sq_nonneg c])))
    (by linarith only [hu,sq_nonneg r] : 0 ≤ s^2-t^2+r^2)
  have hw : r*(c^2+(s^2-t^2)/2) ≤ 2*s*V := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hm,mul_le_mul_of_nonneg_right h hv.le]
  apply le_of_mul_le_mul_left _ hs
  linarith only [mul_le_mul_of_nonneg_left hw hd.le,mul_le_mul_of_nonneg_left hk hr.le,
    mul_nonneg (sub_nonneg.mpr hg.le) (mul_nonneg hr.le (sq_nonneg c))]

lemma low_end_clash {c r A Y F S V : ℝ} (hd : 0 < D) (ht : 0 < t) (hg : t < D)
    (hc : 0 < c) (hr : 0 < r) (hY : 0 < Y) (hS : t*r/2 < S)
    (hk : D^2-t^2 ≤ c*t) (h : c ≤ t) (ha : 2*A=D^2-t^2+c^2)
    (hy : A^2+Y^2=c^2*D^2) (hs : F^2+S^2=D^2*r^2)
    (hv : A*F-Y*S=D^2*V) (hm : r*(c^2/2+(D^2-t^2)/8) ≤ D*V) : False := by
  have hp := (sq_lt_sq₀ ht.le hd.le).mpr hg
  have hA : 0 < A := by linarith only [ha,hp,sq_nonneg c]
  obtain ⟨hl,hw⟩ := low_end_span hd hc ht hg h hk ha
  have h₁ : 0.7*D*c ≤ Y := by
    apply (sq_le_sq₀ (by positivity) hY.le).mp
    linarith only [hw,hy,sq_nonneg (D*c)]
  have h₂ : F ≤ 0.94*D*r := by
    by_contra! j
    have h₃ := (sq_lt_sq₀ (by positivity : 0 ≤ t*r/2) (le_trans (by positivity) hS.le)).mpr hS
    have h₄ := (sq_lt_sq₀ (by positivity : 0 ≤ 0.94*D*r) (le_trans (by positivity) j.le)).mpr j
    linarith only [h₃,h₄,hs,mul_le_mul_of_nonneg_right hl (sq_nonneg r),sq_nonneg (D*r)]
  have h₅ : 0.94*A-0.35*c*t ≤ c^2/2+(D^2-t^2)/8 := by
    linarith only [ha,hp,hk,sq_nonneg c]
  linarith only [hv,mul_le_mul_of_nonneg_left h₂ hA.le,
    mul_lt_mul_of_pos_left hS hY,mul_le_mul_of_nonneg_right h₁ (show 0 ≤ t*r/2 by positivity),
    mul_le_mul_of_nonneg_left h₅ (mul_pos hd hr).le,mul_le_mul_of_nonneg_left hm hd.le]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- LowEndProject
section
namespace LowEnd
variable (K : LowEnd X D s t e a b u v z w p x)
include K

lemma lower (h : ¬lowCredit X D s t u) :
    dist u z*(dist u v^2/2+(D^2-t^2)/8) ≤ D*along u v z := by
  have hz := K.dir.rot.rot.ac
  have h₁ := equal_projection K.order.bc hz K.W.az K.E.az (K.small_value K.seat.za)
    K.more.zw v
  have h₂ := along_eq u w v
  have h₃ := along_eq u x v
  rw [K.W.az,K.forced h] at h₂
  rw [K.E.az,K.last_hit h] at h₃
  rw [along_commute u z v,show along u w v + along u x v =
    dist u v^2+(s^2-t^2)/2 by linarith only [h₂,h₃]] at h₁
  apply low_end_mid K.lt K.gap K.tpos (dist_pos.mpr hz) h₁ K.low_fraction
  have hu := K.W.az
  have h₄ := dist_triangle u z w
  rw [hu,K.small_value K.seat.za] at h₄
  have h₅ := dist_triangle u w z
  rw [hu,dist_comm w z,K.small_value K.seat.za] at h₅
  linarith only [mul_nonneg (sub_nonneg.mpr h₄) (sub_nonneg.mpr h₅)]

lemma axis (h : ¬lowCredit X D s t u) :
    2*along u v a = D^2-t^2+dist u v^2 := by
  have := along_eq u v a
  rw [K.ua,dist_comm v a,K.diagonal h] at this
  linarith only [this]

lemma span (h : ¬lowCredit X D s t u) : D^2-t^2 ≤ dist u v*t := by
  have hb := along_eq u v b
  rw [dist_comm v b,K.bv] at hb
  have hd := coords_dist u v a b
  have hu : (along u v a-along u v b)^2 ≤ (dist u v*t)^2 := by
    linarith only [hd,sq_nonneg (turn u v a-turn u v b),
      mul_le_mul_of_nonneg_left (sq_cap K.ab) (sq_nonneg (dist u v))]
  have hn : along u v a-along u v b ≤ dist u v*t := by
    by_contra! k
    have hk := mul_nonneg (dist_nonneg (x:=u) (y:=v)) K.tpos.le
    exact hu.not_gt ((sq_lt_sq₀ hk (hk.trans k.le)).mpr k)
  linarith only [hn,K.axis h,hb,sq_cap K.ub]

lemma premium : lowCredit X D s t u := by
  by_contra h
  have hy := K.jump.other.side (pin_outer K.edge.left) K.edge.ne.symm
    (ne_of_length ((dist_comm ..).trans (K.diagonal h)) K.tpos)
  have hk : dist u z ≤ t := (dist_comm ..).trans_le (K.opposite K.seat.hz K.edge K.seat.za).le
  have hs := K.end_sine K.xu K.xz K.sign K.dir.rot.rot K.ua K.seat.az hk
  apply low_end_clash (F:=along u a z) K.pos K.tpos (K.lt.trans K.gap)
    (dist_pos.mpr K.jump.other.ne) (dist_pos.mpr K.dir.rot.rot.ac)
    hy hs (K.span h) K.uv (K.axis h) _ _ _ (K.lower h)
  · rw [mul_pow e,K.sign,one_mul,coords,K.ua]
  · rw [mul_pow e,K.sign,one_mul,coords,K.ua]
  have he := coord_dot u a v z
  rw [along_commute u a v,turn_swap u a v,K.ua] at he
  rw [mul_mul_mul_comm e _ e,← sq,K.sign,one_mul]
  linarith only [he]

end LowEnd
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- LowMargin
section
lemma lowReserve_le_cash (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowReserve X D s t e a u ≤ lowCash X D s t e a u := by
  unfold lowCash
  omega

lemma lowClaim.end_pay (H : lowClaim X D s t e a u) (h : lowChange X D s t e a u) :
    lowCharge X D s t e a u ≤ lowCash X D s t e a u := by
  apply h.one.trans
  by_contra! k
  obtain ⟨_,_,_,_,_,_,K⟩ := H.loss h k
  rw [lowCash,flagN_of K.premium] at k
  omega

lemma lowClaim.pay (H : lowClaim X D s t e a u) (G : LowThird X D s t) :
    lowCharge X D s t e a u ≤ lowCash X D s t e a u := by
  by_cases h : lowChange X D s t e a u
  · exact H.end_pay h
  by_cases k : lowChange X D s t e u a
  · rw [← lowCash_swap,← lowCharge_swap G]
    exact (H.swap G).end_pay k
  exact (lowCharge_le ..).trans ((H.enough h k G).trans (lowReserve_le_cash ..))

lemma lowDouble.pay (H : lowDouble X D s t e a u) (G : LowThird X D s t) :
    lowCharge X D s t e a u ≤ lowCash X D s t e a u :=
  (lowCharge_le ..).trans ((H.reserve G).trans (lowReserve_le_cash ..))

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma pay_ticket (e : ℝ) (a u : Pt) :
    lowCharge X D s t e a u ≤ lowCash X D s t e a u := by
  rcases Nat.eq_zero_or_pos (lowCharge X D s t e a u) with h|h
  · exact h.le.trans (Nat.zero_le _)
  rcases lowCharge_cases h with k|k|k|k
  · exact k.pay G
  · rw [← lowCharge_flip,← lowCash_flip]
    exact k.pay G
  · exact k.pay G
  rw [← lowCharge_flip,← lowCash_flip]
  exact k.pay G

lemma margin_exact (e : ℝ) (a u : Pt) :
    lowMargin X D s t e a u + lowTicket X D s t e a u + lowTicket X D s t (-e) a u =
      lowCash X D s t e a u := by
  rw [add_assoc]
  exact Nat.sub_add_cancel (G.pay_ticket e a u)

lemma after_ends (he : e^2 = 1) :
    8 + (∑ m ∈ bases (active X D), lowMargin X D s t e m.1 m.2) ≤
      2*lowOddBill X D s t := by
  have h := G.after_mirrors he G.room
  have k := G.cash_sum e
  simp only [← G.margin_exact,sum_add_distrib] at k
  unfold lowTickets at h
  omega

lemma odd_required : 4 ≤ lowOddBill X D s t := by
  have := G.after_ends (e:=1) (by norm_num)
  omega

lemma odd_exists : (lowOdd X D s t).Nonempty := by
  by_contra! h
  have := G.odd_required
  simp [lowOddBill,h] at this

lemma some_unused : (unused X D s).Nonempty :=
  G.odd_exists.mono (filter_subset ..)

lemma two_isolated : 2 ≤ isolatedD X D := by
  have := G.isolation (e:=1) (by norm_num)
  have := card_pos.mpr G.some_unused
  omega

end LowThird
end

-- LowArcWeights
section
lemma low_arc_weight {U V W K N M T : ℝ} (hU : 0 < U) (hV : 0 < V)
    (_hW : 0 < W) (ht : 0 < T) (hk : 2*K ≥ T) (hn : N < T) (hm : M < T)
    (h₁ : V*K+U*T=W*N) (h₂ : V*T+U*K=W*M) (h₃ : V*M+U*N=W*T) :
    W < V+U ∧ U*W ≤ W^2-V^2 := by
  have h : W < V+U := by
    apply lt_of_mul_lt_mul_right _ ht.le
    linarith only [h₃,mul_lt_mul_of_pos_left hm hV,mul_lt_mul_of_pos_left hn hU]
  refine ⟨h,le_of_mul_le_mul_right ?_ ht⟩
  have k : (V^2+U^2)*T+2*U*V*K = W^2*T := by
    linarith only [congrArg (fun x => U*x) h₁,congrArg (fun x => V*x) h₂,
      congrArg (fun x => W*x) h₃]
  linarith only [k,mul_le_mul_of_nonneg_left hk (mul_pos hU hV).le,
    mul_lt_mul_of_pos_left h (mul_pos hU ht)]

lemma MidRay.arc_weight (H : MidRay e z p x q) (ht : 0 < t) (hp : dist z p = t)
    (hx : dist z x = t) (hq : dist z q = t) (k : dist p q ≤ t) :
    e*turn z p q < e*turn z p x+e*turn z x q ∧
    e*turn z x q*(e*turn z p q) ≤ (e*turn z p q)^2-(e*turn z p x)^2 := by
  have h₁ := spin_dot e z p p x q
  have h₂ := spin_dot e z q p x q
  have h₃ := spin_dot e z x p x q
  rw [along_last,hp] at h₁
  rw [along_last,hq,along_commute z q p,along_commute z q x] at h₂
  rw [along_last,hx,along_commute z x p] at h₃
  apply low_arc_weight H.right H.left H.span (sq_pos_of_pos ht) _ _ _ h₁ h₂ h₃
  · have := along_eq z p q
    rw [hp,hq] at this
    linarith only [this,sq_cap k]
  · have := along_eq z p x
    rw [hp,hx] at this
    linarith only [this,sq_pos_of_pos (dist_pos.mpr H.left.bc)]
  have := along_eq z x q
  rw [hx,hq] at this
  linarith only [this,sq_pos_of_pos (dist_pos.mpr H.right.bc)]

lemma low_arc_project {U V W B A L J : ℝ} (hu : 0 < U) (hv : 0 < V)
    (hw : 0 < W) (h : W < V+U) (k : U*W ≤ W^2-V^2)
    (h₁ : V*A+U*L=W*B) (h₂ : V*B+U*J=W*A) (h₃ : B < A) (h₄ : B ≤ L) :
    J ≤ 0 := by
  have hb : B < 0 := by
    by_contra! hn
    linarith only [h₁,mul_lt_mul_of_pos_left h₃ hv,mul_le_mul_of_nonneg_left h₄ hu.le,
      mul_le_mul_of_nonneg_right h.le hn]
  apply le_of_mul_le_mul_left _ (mul_pos hv hu)
  linarith only [congrArg (fun x => W*x) h₁,congrArg (fun x => V*x) h₂,
    mul_le_mul_of_nonneg_left h₄ (mul_pos hw hu).le,mul_le_mul_of_nonpos_right k hb.le]

lemma PairedGap.equal_axis (J : PairedGap D s x q a u) (k : dist z x = dist z q) :
    dist z a = dist z u := by
  let F := ruler J.ne
  obtain ⟨_,h₁,h₂,_⟩ := J.coordinates F
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [F.metric z a,F.metric z u,F.midpoint J.ne k,h₁,h₂]
  ring
end

-- LowArcBlock
section
lemma MidRay.arc_block (H : MidRay e z p x q) (ht : 0 < t) (hp : dist z p = t)
    (hx : dist z x = t) (hq : dist z q = t) (k : dist p q ≤ t)
    (J : PairedGap D s x q a u) (hap : dist a p ≤ D) (hzu : z ≠ u) : t < dist u p := by
  have ha := J.equal_axis (hx.trans hq.symm)
  have h₁ := along_eq z a x
  have h₂ := along_eq z a q
  have h₃ := along_eq z u x
  have h₄ := along_eq z u q
  have h₅ := along_eq z a p
  rw [dist_comm a x,J.ap,hx,ha] at h₁
  rw [dist_comm a q,J.bp,hq,ha] at h₂
  rw [dist_comm u x,J.aq,hx] at h₃
  rw [dist_comm u q,J.bq,hq] at h₄
  rw [hp,ha] at h₅
  have h₆ := spin_dot e z u p x q
  rw [show along z u q = along z a x by linarith only [h₁,h₄],
    show along z u x = along z a q by linarith only [h₂,h₃]] at h₆
  obtain ⟨h,l⟩ := H.arc_weight ht hp hx hq k
  have h₇ : along z a x < along z a q := by
    linarith only [h₁,h₂,(sq_lt_sq₀ J.pos.le (J.pos.trans J.gap).le).mpr J.gap]
  have h₈ : along z a x ≤ along z a p := by linarith only [h₁,h₅,sq_cap hap]
  have h₉ := low_arc_project H.right H.left H.span h l (spin_dot e z a p x q) h₆ h₇ h₈
  have h₀ := along_eq z u p
  rw [hp] at h₀
  exact (sq_lt_sq₀ ht.le dist_nonneg).mp (by
    linarith only [h₀,h₉,sq_pos_of_pos (dist_pos.mpr hzu)])

lemma LowThird.arc_block (G : LowThird X D s t) (H : MidRay e z p x q)
    (hz : z ∈ unused X D s) (hp : p ∈ X) (hx : x ∈ X) (hq : q ∈ X)
    (ha : a ∈ X) (hu : u ∈ X)
    (hzp : dist z p = t) (hzx : dist z x = t) (hzq : dist z q = t)
    (hpq : dist p q ≤ t)
    (hax : dist a x = D) (haq : dist a q = s)
    (hux : dist u x = s) (huq : dist u q = D) : t < dist u p := by
  have h : PairedGap D s x q a u :=
    ⟨G.positive,G.gap,H.right.bc,(dist_comm ..).trans hax,(dist_comm ..).trans huq,
      (dist_comm ..).trans hux,(dist_comm ..).trans haq,
      (G.mixed ha hx hq hax haq).trans G.lt.le,G.cap _ ha _ hu (fun k =>
        G.lt.not_ge (hux.symm.trans_le (G.two_fan_short G.two_components ha hu hx k hax)))⟩
  exact H.arc_block G.tpos hzp hzx hzq hpq h (G.bound _ ha _ hp)
    (active_ne_rest (mem_pin hu hq huq) (last_rest (unused_last hz))).symm
end

-- LowArc
section
def LowTriangle (X : Finset Pt) (s : ℝ) : Prop :=
  ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, Equi a b c s

lemma Top.low_no_triangle (T : Top X D s) (hj : 4 ≤ components X D) : ¬LowTriangle X s := by
  rintro ⟨a,ha,b,hb,c,hc,E⟩
  let V := active X D
  have he : (1:ℝ)^2=1 := by norm_num
  have h : (touched V 1 a ∪ touched V 1 b ∪ touched V 1 c).card < 2*components X D := by
    have h₁ := T.pins_paired.touched_two he a
    have h₂ := T.pins_paired.touched_two he b
    have h₃ := T.pins_paired.touched_two he c
    exact (card_union_le _ _).trans_lt (lt_of_le_of_lt
      (Nat.add_le_add (card_union_le _ _) h₃) (by unfold V;omega))
  obtain ⟨p,q,F,hn⟩ := T.extra_seam he h
  have h₁ := T.not_hit F ha (fun k => hn (mem_union_left _ (mem_union_left _ (mem_touched F k))))
  have h₂ := T.not_hit F hb (fun k => hn (mem_union_left _ (mem_union_right _ (mem_touched F k))))
  have h₃ := T.not_hit F hc (fun k => hn (mem_union_right _ (mem_touched F k)))
  exact T.gap.not_ge ((T.base_pin F.toBase).symm.trans_le
    (triangle_diameter E h₁.1 h₂.1 h₃.1 h₁.2 h₂.2 h₃.2))

structure LowWide (X : Finset Pt) (D s t : ℝ) : Prop extends LowThird X D s t where
  wide : D^2 ≤ 2*t^2
  free : ¬LowTriangle X s

lemma LowThird.wide_of_four (G : LowThird X D s t) (hj : 4 ≤ components X D) :
    LowWide X D s t := ⟨G,G.four_width hj,G.low_no_triangle hj⟩

structure LowArc (X : Finset Pt) (D s t e : ℝ) (z p x q : Pt) : Prop
    extends LowThird X D s t where
  hz : z ∈ unused X D s
  hp : p ∈ X
  hx : x ∈ outer X D s
  hq : q ∈ X
  zp : dist z p = t
  zx : dist z x = t
  zq : dist z q = t
  ray : MidRay e z p x q

namespace LowArc
variable (H : LowArc X D s t e z p x q)
include H

lemma rev : LowArc X D s t (-e) z q x p :=
  ⟨H.toLowThird,H.hz,H.hq,H.hx,H.hp,H.zq,H.zx,H.zp,H.ray.rev⟩
lemma sign : e^2=1 := H.ray.sign
lemma tz : z ∈ lastLayer X D s := unused_last H.hz
lemma hz' : z ∈ X := last_X H.tz
lemma hx' : x ∈ X := outer_X H.hx
lemma vx : x ∈ active X D := (mem_union.mp H.hx).resolve_right
  (fun k => H.inner_three H.ray H.hp H.hq H.tz k H.zp H.zx H.zq)

lemma unique (hy : y ∈ unused X D s) (hyx : dist y x = t) : z = y := by
  by_contra hn
  have h := H.ray.support H.tpos H.zp.ge H.zq.ge H.zx.le hn
    (H.unused_le H.hz (last_X (unused_last hy))) hyx.ge
    (H.unused_le hy H.hp) (H.unused_le hy H.hq)
  exact h.1.not_ge (H.unused_le hy H.hp)

lemma first_long (B : Base (active X D) x a) : s ≤ dist a p := by
  have ha := active_sub B.right
  have hu := H.bound a ha
  have h := H.ray.support H.tpos H.zp.ge H.zq.ge H.zx.le
    (active_ne_rest B.right (last_rest H.tz)).symm (H.bound _ H.hz' _ ha)
    (H.base_pin B.flip).ge (hu _ H.hp) (hu _ H.hq)
  exact le_of_not_gt fun k => h.1.not_ge (H.cap_t ha H.hp k)

lemma last_long (B : Base (active X D) x a) : s ≤ dist a q := H.rev.first_long B

lemma first_class (B : Base (active X D) x a) : dist a p = D ∨ dist a p = s :=
  or_iff_not_imp_left.mpr fun h => (H.cap _ (active_sub B.right) _ H.hp h).antisymm
    (H.first_long B)

lemma alt (B : Base (active X D) x a) (h : dist a q = D) : dist a p = s :=
  (H.first_class B).resolve_left fun k =>
    H.ray.circle H.tpos H.zp H.zq H.zx (active_ne_rest B.right (last_rest H.tz)).symm
      (H.bound _ H.hz' _ (active_sub B.right)) (H.base_pin B.flip) k h

end LowArc
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- LowArcLong
section
namespace LowArc
variable (H : LowArc X D s t e z p x q)
include H

lemma short (hf : ¬LowTriangle X s) : dist p q ≤ t := by
  obtain ⟨a,B⟩ := H.pins_paired.pair H.vx
  have ha := active_sub B.right
  rcases H.first_class B with h|h
  · exact H.mixed ha H.hp H.hq h (H.rev.alt B h)
  rcases H.rev.first_class B with k|k
  · exact (dist_comm ..).trans_le (H.mixed ha H.hq H.hp k h)
  exact H.cap_t H.hp H.hq ((H.cap _ H.hp _ H.hq (fun f =>
    H.lt.not_ge (((dist_comm ..).trans k).symm.trans_le
      (H.mixed H.hp H.hq ha f ((dist_comm ..).trans h))))).lt_of_ne fun g =>
        hf ⟨a,ha,p,H.hp,q,H.hq,H.positive,h,k,g⟩)

lemma middle_s (hu : u ∈ X) (hux : dist u x = s) : dist u p = D ∨ dist u q = D := by
  have hn : z ≠ u := by
    rintro rfl
    exact H.lt.ne (H.zx.symm.trans hux)
  by_contra! k
  have hp := H.cap _ hu _ H.hp k.1
  have hq := H.cap _ hu _ H.hq k.2
  have hh := (H.unused_le H.hz hu).trans H.lt.le
  have hk := H.ray.support H.tpos H.zp.ge H.zq.ge H.zx.le hn hh hux.ge hp hq
  exact H.ray.circle H.tpos H.zp H.zq H.zx hn hh hux (H.next hu H.hp hp hk.1)
    (H.next hu H.hq hq hk.2)

lemma small_rest (hu : u ∈ rest X D) : dist u x ≤ t := by
  apply H.cap_t (rest_sub hu) H.hx'
  apply (H.rest_limit hu H.hx').lt_of_ne
  intro k
  exact (H.middle_s (rest_sub hu) k).elim
    (fun h => active_out (mem_pin (rest_sub hu) H.hp h) hu)
    (fun h => active_out (mem_pin (rest_sub hu) H.hq h) hu)

lemma no_y (hu : u ∈ X) (hux : dist u x = s) : u ∈ active X D :=
  (H.middle_s hu hux).elim (mem_pin hu H.hp) (mem_pin hu H.hq)

lemma middle_barrier (hu : u ∈ X) (hn : z ≠ u) (hup : s ≤ dist u p)
    (huq : s ≤ dist u q) : s < dist u x := by
  have h := H.unused_le H.hz hu
  exact H.ray.barrier H.tpos H.zp.le H.zq.le H.zx.ge hn (h.trans H.lt.le)
    (by linarith only [h,H.tpos]) H.lt.le hup huq

lemma other_small (hu : u ∈ X) (hux : dist u x = s) (huq : dist u q = D) :
    dist u p ≤ t := by
  by_contra! k
  have hn := (active_ne_rest (mem_pin hu H.hq huq) (last_rest H.tz)).symm
  exact hux.le.not_gt (H.middle_barrier hu hn (le_of_not_gt fun l =>
    k.not_ge (H.cap_t hu H.hp l)) (H.gap.le.trans_eq huq.symm))

lemma pulled (hs : dist p q ≤ t) (hu : u ∈ X) (hux : dist u x = s)
    (huq : dist u q = D) (B : Base (active X D) x a) : dist a q = D :=
  (H.rev.first_class B).resolve_right fun l =>
    (H.arc_block H.ray H.hz H.hp H.hx' H.hq (active_sub B.right) hu H.zp H.zx H.zq
      hs (H.base_pin B.flip) l hux huq).not_ge (H.other_small hu hux huq)

lemma visible_left (B : Base (active X D) x a) : x ∈ visible X a D :=
  mem_visible.mpr ⟨mem_shell.mpr ⟨H.hx',H.base_pin B.flip⟩,z,H.hz',
    (active_ne_rest B.right (last_rest H.tz)).symm,
    fun _ h => (H.unused_le H.hz (shell_sub h)).trans_eq H.zx.symm⟩

lemma visible_right (B : Base (active X D) x a) (h : dist a q = D) : q ∈ visible X a D :=
  mem_visible.mpr ⟨mem_shell.mpr ⟨H.hq,h⟩,z,H.hz',(active_ne_rest B.right (last_rest H.tz)).symm,
    fun _ k => (H.unused_le H.hz (shell_sub k)).trans_eq H.zq.symm⟩

lemma s_mate (B : Base (active X D) x a) : ∃ y ∈ X, dist y a = s := by
  rcases H.first_class B with h|h
  · exact ⟨q,H.hq,(dist_comm ..).trans (H.rev.alt B h)⟩
  exact ⟨p,H.hp,(dist_comm ..).trans h⟩

end LowArc
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- LowPull
section
lemma low_arc_side (h : Spin e z p x) (he : e^2=1) (hp : dist z p = t) (hx : dist z x = t)
    (k : 0 ≤ along z p x) (hu : dist z u ≤ t) (hup : t < dist u p) (hux : t < dist u x) :
    Spin e u p x := by
  have ht := dist_nonneg.trans_eq hp
  have ha := along_eq p x z
  have hb := along_eq p u z
  have hc := along_eq p x u
  have hd := along_eq z p x
  rw [dist_comm p z,dist_comm x z,hp,hx] at ha
  rw [dist_comm p u,dist_comm p z,dist_comm u z,hp] at hb
  rw [dist_comm p u,dist_comm x u] at hc
  rw [hp,hx] at hd
  have hg : along p x u < 2*along p u z := by
    linarith only [hb,hc,hd,k,sq_cap hu,(sq_lt_sq₀ ht dist_nonneg).mpr hup,
      (sq_lt_sq₀ ht dist_nonneg).mpr hux]
  have hl : 0 < turn p x u * turn p x z := by
    linarith only [coord_dot p x u z,congrArg (fun y => along p x u*y) ha,
      mul_lt_mul_of_pos_left hg (sq_pos_of_pos (dist_pos.mpr h.bc))]
  rw [Spin,turn_cycle u]
  exact pos_of_mul_pos_left (by rw [mul_mul_mul_comm,← sq,he,one_mul];exact hl) (le_of_lt h.rot)

structure LowPull (X : Finset Pt) (D s t e : ℝ) (z p x q a u : Pt) : Prop
    extends LowArc X D s t e z p x q where
  edge : Base (active X D) x a
  hu : u ∈ X
  ux : dist u x = s
  uq : dist u q = D
  short_outer : dist p q ≤ t

namespace LowPull
variable (F : LowPull X D s t e z p x q a u)
include F

lemma xa : dist x a = D := F.base_pin F.edge
lemma ax : dist a x = D := F.base_pin F.edge.flip
lemma ha : a ∈ X := active_sub F.edge.right
lemma aq : dist a q = D := F.pulled F.short_outer F.hu F.ux F.uq F.edge
lemma ap : dist a p = s := F.alt F.edge F.aq
lemma qa : dist q a = D := (dist_comm ..).trans F.aq
lemma vq : q ∈ active X D := mem_pin F.hq F.ha F.qa

lemma leaf : x ∈ tipsD X D := by
  apply mem_sdiff.mpr
  refine ⟨F.vx,fun k => ?_⟩
  obtain ⟨b,c,B,K,L⟩ := F.fan_ends k F.sign
  exact F.no_four F.hx' F.hq L.xa L.xc F.ray.right.bc L.ne L.ua L.uc
    ((dist_comm ..).trans (F.pulled F.short_outer F.hu F.ux F.uq B.toBase))
    ((dist_comm ..).trans (F.pulled F.short_outer F.hu F.ux F.uq K.toBase))

lemma fan : FanEnds X D s a x q :=
  ⟨F.toTop,hub_of F.ha F.hx' F.hq F.ray.right.bc F.ax F.aq,
    F.visible_left F.edge,F.visible_right F.edge F.aq,F.ray.right.bc⟩

lemma right : Spin e a x q := by
  have h := F.two_fan_short F.two_components F.ha F.hx' F.hq F.ax F.aq
  exact low_arc_side F.ray.right F.sign F.zx F.zq
    (ray_acute F.zx.ge F.zq.ge (by linarith only [sq_cap h,sq_nonneg t]) F.tpos)
    (F.unused_le F.hz F.ha) ((F.lt.trans F.gap).trans_eq F.ax.symm)
    ((F.lt.trans F.gap).trans_eq F.aq.symm)

lemma left : Spin e a p x := by
  have h := F.mixed F.ha F.hx' F.hp F.ax F.ap
  have h' : dist p x ≤ t := (dist_comm ..).trans_le h
  exact low_arc_side F.ray.left F.sign F.zp F.zx
    (ray_acute F.zp.ge F.zx.ge (by linarith only [sq_cap h',sq_nonneg t]) F.tpos)
    (F.unused_le F.hz F.ha) (F.lt.trans_eq F.ap.symm)
    ((F.lt.trans F.gap).trans_eq F.ax.symm)

lemma first : Tip (active X D) (-e) a x := (F.fan.orient F.right F.sign).1
lemma last : ¬Tip (active X D) e a x :=
  fun K => (mem_sdiff.mp (F.is_tipD K F.first)).2 F.fan.vu

end LowPull
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- LowPullCost
section
namespace LowPull
variable (F : LowPull X D s t e z p x q a u)
include F

lemma point (L : LowLeg X D s t f x a w) : dist w x = s :=
  L.no_short (F.tipD_both F.leaf F.edge (sign_neg L.sign))

lemma force (L : LowLeg X D s t f x a w) : dist w q = D := by
  apply (F.middle_s L.xz (F.point L)).resolve_left
  intro h
  have k := F.rev.pulled ((dist_comm ..).trans_le F.short_outer) L.xz (F.point L) h F.edge
  exact F.gap.ne (F.ap.symm.trans k)

lemma dir (L : LowLeg X D s t f x a w) : f = -e := by
  have B := F.pin_base L.xz F.hq (F.force L)
  have h := (F.edge.cross B L.sign L.dir F.ray.right.bc F.right.ac).flip
  exact neg_eq_iff_eq_neg.mp (h.sign_eq F.right (sign_neg L.sign) F.sign)

lemma absent : (lowSide X D s t e x a).card = 0 := by
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro m hm
  have h := F.dir (mem_lowSide.mp hm).toLowLeg
  exact F.last (by rw [h];exact F.first)

lemma single : (lowSide X D s t e a x).card ≤ 1 := by
  exact lowSide_single
    (fun ⟨_,_,_,_,_,K,_,h⟩ => (K.large h).1 F.first)
    (fun ⟨_,_,_,_,_,K,_,h⟩ => F.gap.ne ((F.point K.toLowLeg).symm.trans h))

lemma cash : 2 ≤ lowCash X D s t e x a := by
  apply le_trans _ (lowReserve_le_cash ..)
  have := F.single
  have := F.absent
  have := lowCost_eq X D s t e x a
  have := lowCost_eq X D s t e a x
  have := lowReserve_eq X D s t e x a
  omega

lemma no_ticket : lowTicket X D s t e x a = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h
  exact F.last ((F.tip_outer F.edge.right).mp (lowTicket.seam h).opp)

lemma no_claim (hp : p ∈ outer X D s) : ¬lowClaim X D s t (-e) x a := by
  rintro ⟨i,j,J,_,_,hai,_⟩
  have hn : i ≠ p := by
    rintro rfl
    exact F.lt.not_ge (F.ap.symm.trans_le hai)
  have h₁ := spin_neg.mp (J.edge.side hp F.ray.left.bc.symm hn)
  have h₂ := F.outer_held.mid_spin F.hx J.other.left hp J.edge.right F.left.rot.rot h₁
  have h₃ := (spin_neg.mp J.front).rot
  have hi : dist a i < dist a x := hai.trans_lt ((F.lt.trans F.gap).trans_eq F.ax.symm)
  have k := F.outer_mutual.incline_dir J.other.left hp J.edge.right F.hx h₂ h₃
    ⟨x,F.hx,hi⟩
  exact F.lt.not_ge (F.ap.symm.trans_le ((k.resolve_right hi.asymm).le.trans hai))

lemma no_double : ¬lowDouble X D s t (-e) x a := by
  rintro ⟨_,_,_,_,_,K⟩
  exact F.lt.not_ge (K.ab.symm.trans_le ((dist_comm ..).trans_le (F.small_rest (inner_rest K.hb))))

lemma margin_one : 1 ≤ lowMargin X D s t e x a := by
  rw [lowMargin,lowCharge,F.no_ticket]
  have := lowTicket_le X D s t (-e) x a
  have := F.cash
  omega

lemma margin_two (hp : p ∈ outer X D s) : 2 ≤ lowMargin X D s t e x a := by
  rw [lowMargin,lowCharge,F.no_ticket,lowTicket,flagN_off (F.no_claim hp),flagN_off F.no_double]
  simpa using F.cash

end LowPull
end

-- LowArcHub
section
namespace LowArc
variable (H : LowArc X D s t e z p x q)
include H

lemma no_twins (B : Base (active X D) x a) (L : Base (active X D) x b)
    (h : a ≠ b) (k : dist a p = s) (l : dist b p = s) : False := by
  have ha := active_sub B.right
  have hb := active_sub L.right
  have hx := H.base_pin B
  have hy := H.base_pin L
  have nk := (dist_comm ..).trans k
  have nl := (dist_comm ..).trans l
  have hxp := H.ray.left.bc.symm
  have he := corner_sq h hxp hx hy nk nl
  have ht := H.two_fan_short H.two_components H.hx' ha hb hx hy
  have hs := (sq_lt_sq₀ H.positive.le H.pos.le).mpr H.gap
  have hpx := sq_pos_of_pos (dist_pos.mpr H.ray.left.bc)
  have h₁ : 0 < D^2-s^2-dist p x^2 := by
    rw [dist_comm p x]
    by_contra! hn
    have hm : (D^2-s^2-dist x p^2)^2 ≤ (dist x p^2)^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hs.le)
        (show 0 ≤ 2*dist x p^2-(D^2-s^2) by linarith only [hn,sq_nonneg (dist x p)])]
    have hu : dist x p^2 < 4*s^2-dist a b^2 := by
      linarith only [sq_cap (H.bound _ H.hx' _ H.hp),H.strong_ratio,
        sq_cap (ht.trans H.lt.le),sq_nonneg s]
    linarith only [he,hm,mul_lt_mul_of_pos_right hu (sq_pos_of_pos (dist_pos.mpr hxp))]
  have inner (y : Pt) (hy : y ∈ X) (hn : p ≠ y) : 0 < along p y z := by
    rw [along_commute]
    exact strict_along ((H.unused_le H.hz hy).trans_eq (H.zp.symm.trans (dist_comm ..))) hn
  have h₂ := equal_projection h H.ray.left.bc nk nl hx hy z
  linarith only [h₂,mul_pos h₁ (inner x H.hx' H.ray.left.bc),
    mul_pos hpx (add_pos (inner a ha (ne_of_length nk H.positive))
      (inner b hb (ne_of_length nl H.positive)))]

lemma side_cases (B : Base (active X D) x a) (L : Base (active X D) x b)
    (n : a ≠ b) :
    (dist a p = D ∧ dist b q = D) ∨ (dist a q = D ∧ dist b p = D) := by
  have hi : ¬(dist a p = D ∧ dist b p = D) := fun h =>
    H.no_four H.hx' H.hp (active_sub B.right) (active_sub L.right)
      H.ray.left.bc.symm n (H.base_pin B) (H.base_pin L) ((dist_comm ..).trans h.1)
        ((dist_comm ..).trans h.2)
  rcases H.first_class B with h|h
  · have k := (H.first_class L).resolve_left fun k => hi ⟨h,k⟩
    exact .inl ⟨h,(H.rev.first_class L).resolve_right (H.rev.no_twins B L n (H.rev.alt B h))⟩
  have k := (H.first_class L).resolve_right (H.no_twins B L n h)
  exact .inr ⟨(H.rev.first_class B).resolve_right
    (H.rev.no_twins L B n.symm (H.rev.alt L k)),k⟩

lemma no_shared (B : Base (active X D) x a) (L : Base (active X D) x b)
    (n : a ≠ b) (h : dist a p = D) (k : dist b p = D) : False :=
  H.no_four H.hx' H.hp (active_sub B.right) (active_sub L.right)
    H.ray.left.bc.symm n (H.base_pin B) (H.base_pin L)
    ((dist_comm ..).trans h) ((dist_comm ..).trans k)

lemma partners (B : Base (active X D) x a) (L : Base (active X D) x b)
    (V : Base (active X D) x v) (n : a ≠ b) (m : a ≠ v) : b = v := by
  by_contra hv
  rcases H.side_cases B L n with ⟨i,j⟩|⟨i,j⟩ <;>
    rcases H.side_cases B V m with ⟨k,l⟩|⟨k,l⟩
  · exact H.rev.no_shared L V hv j l
  · exact H.gap.ne ((H.alt B k).symm.trans i)
  · exact H.gap.ne ((H.alt B i).symm.trans k)
  exact H.no_shared L V hv j l

lemma hub_mate (hx : x ∈ hubs X D) (B : Base (active X D) x a) : a ∈ hubs X D := by
  obtain ⟨b,c,P,Q,L⟩ := H.fan_ends hx H.sign
  have k : dist a p = D ∨ dist a q = D := by
    by_cases h : a = b
    · exact (H.side_cases B Q.toBase (h ▸ L.ne)).imp And.left And.left
    exact (H.side_cases B P.toBase h).imp And.left And.left
  exact k.elim (hub_of (active_sub B.right) H.hx' H.hp H.ray.left.bc.symm (H.base_pin B.flip))
    (hub_of (active_sub B.right) H.hx' H.hq H.ray.right.bc (H.base_pin B.flip))

end LowArc
end

-- LowArcQuiet
section
namespace LowArc
variable (H : LowArc X D s t e z p x q)
include H

lemma opposite_mate (B : Base (active X D) x a) (L : Base (active X D) x b)
    (n : a ≠ b) :
    ∃ y, FanEnds X D s a y x ∧ dist y b = s := by
  rcases H.side_cases B L n with ⟨h,k⟩|⟨h,k⟩
  · exact ⟨p,⟨H.toTop,hub_of (active_sub B.right) H.hp H.hx' H.ray.left.bc h (H.base_pin B.flip),
      H.rev.visible_right B h,H.visible_left B,H.ray.left.bc⟩,(dist_comm ..).trans (H.alt L k)⟩
  exact ⟨q,⟨H.toTop,hub_of (active_sub B.right) H.hq H.hx' H.ray.right.bc.symm h (H.base_pin B.flip),
    H.visible_right B h,H.visible_left B,H.ray.right.bc.symm⟩,(dist_comm ..).trans (H.rev.alt L k)⟩

lemma no_seated (K : LowEntry X D s t f a x y b) (Z : LowSeat X D s t a y)
    (h : dist b x = D) : False := by
  have B := K.edge.flip
  have L := H.pin_base H.hx' K.xw ((dist_comm ..).trans h)
  have kn : a ≠ b := K.other.dir.bc.symm
  obtain ⟨w,F,hwb⟩ := H.opposite_mate B L kn
  have ht := K.seat_last Z
  have hr := ht.last F.U F.ne
  have h₁ := Z.after (F.orient hr K.sign).1
  have h₂ := wide_spoke K.au F.ua (H.base_pin L)
    ((H.two_fan_short H.two_components K.xa H.hx' F.xa K.au F.ua).trans_lt
      (H.lt.trans H.gap))
    ((H.two_fan_short H.two_components H.hx' K.xa K.xw K.ua (H.base_pin L)).trans_lt
      (H.lt.trans H.gap)) hr.rev K.other.dir.rot.rot
  have h₃ := H.outer_trans (pin_outer B.right) Z.xz F.xa K.xw h₁ h₂
  have hi := scale_spoke H.pos H.gap F.ua Z.az hwb (H.minimum K.xa K.xw kn) h₁ h₂ h₃
  exact H.low.not_ge (hi.trans (Z.solo_le Z.solo Z.xa Z.az K.xw kn))

lemma changed (h : lowChange X D s t f a x) : ∃ u ∈ X, dist u x = s := by
  obtain ⟨y,u,K,Z⟩ := h.seat
  exact ⟨u,K.xw,K.other.cases.resolve_left (H.no_seated K Z)⟩

lemma quiet_single (hn : ¬∃ u ∈ X, dist u x = s) (f : ℝ) (a : Pt) :
    (lowSide X D s t f x a).card ≤ 1 := by
  apply lowSide_single _ (fun k => hn (H.changed k))
  rintro ⟨_,_,_,_,K,_,h,_⟩
  exact hn ⟨_,K.xz,h⟩

lemma quiet_zero (hn : ¬∃ u ∈ X, dist u x = s) (f : ℝ) (a : Pt) :
    (lowSide X D s t f x a).card = 0 ∨ (lowSide X D s t f a x).card = 0 := by
  by_contra! k
  obtain ⟨m,hm⟩ := card_pos.mp (Nat.pos_of_ne_zero k.1)
  obtain ⟨n,hn'⟩ := card_pos.mp (Nat.pos_of_ne_zero k.2)
  have K := mem_lowSide.mp hm
  have L := (mem_lowSide.mp hn').flip
  have h₁ := K.cases.resolve_right (fun hi => hn ⟨_,K.xz,hi⟩)
  have h₂ := L.cases.resolve_right (fun hi => hn ⟨_,L.xz,hi⟩)
  have B := K.pin_base K.xa K.xz ((dist_comm ..).trans h₁)
  have U := L.pin_base L.xa L.xz ((dist_comm ..).trans h₂)
  have heq := H.partners K.edge B U K.dir.bc.symm L.dir.bc.symm
  exact K.dir.skew (by rw [heq];exact spin_neg.mp L.dir)

lemma quiet_reserve (hn : ¬∃ u ∈ X, dist u x = s) (f : ℝ) (a : Pt) :
    2 ≤ lowReserve X D s t f x a := by
  have hl := H.quiet_single hn f a
  have hr := H.quiet_single hn (-f) a
  rw [lowSide_rev] at hr
  have := lowReserve_eq X D s t f x a
  have := lowCost_eq X D s t f x a
  have := lowCost_eq X D s t f a x
  rcases H.quiet_zero hn f a with h|h <;> omega

end LowArc
end

-- LowArcMargin
section
namespace LowArc
variable (H : LowArc X D s t e z p x q)
include H

omit H in
lemma quiet_leaf (hn : ¬∃ u ∈ X, dist u x = s) (hx : x ∈ tipsD X D) (f : ℝ) (a : Pt) :
    (lowSide X D s t f x a).card = 0 := by
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro m hm
  have K := mem_lowSide.mp hm
  exact hn ⟨_,K.xz,K.no_short (K.tipD_both hx K.edge (sign_neg K.sign))⟩

lemma no_pay_hub (hx : x ∈ hubs X D) (B : Base (active X D) x a) (f : ℝ) :
    lowTicket X D s t f x a = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro k
  have l := H.seam_leaf ((H.seam_outer H.vx).mp (lowTicket.seam k)) hx
  exact (mem_sdiff.mp l).2 (H.hub_mate hx B)

lemma quiet_margin (hn : ¬∃ u ∈ X, dist u x = s) (B : Base (active X D) x a) (f : ℝ) :
    2 ≤ lowMargin X D s t f x a := by
  have hc := lowReserve_le_cash X D s t f x a
  by_cases hx : x ∈ hubs X D
  · rw [lowMargin,lowCharge,H.no_pay_hub hx B,H.no_pay_hub hx B]
    have := H.quiet_reserve hn f a
    omega
  have hx' : x ∈ tipsD X D := mem_sdiff.mpr ⟨H.vx,hx⟩
  have hl := quiet_leaf (t:=t) hn hx' f a
  have hr := quiet_leaf (t:=t) hn hx' (-f) a
  rw [lowSide_rev] at hr
  have := lowReserve_eq X D s t f x a
  have := lowCost_eq X D s t f x a
  have := lowCost_eq X D s t f a x
  have := lowCharge_le X D s t f x a
  unfold lowMargin
  omega

lemma pull_either (hs : dist p q ≤ t) (B : Base (active X D) x a) (hu : u ∈ X)
    (h : dist u x = s) :
    LowPull X D s t e z p x q a u ∨ LowPull X D s t (-e) z q x p a u :=
  (H.middle_s hu h).symm.imp (fun k => ⟨H,B,hu,h,k,hs⟩)
    (fun k => ⟨H.rev,B,hu,h,k,(dist_comm ..).trans_le hs⟩)

lemma hub_quiet (hs : dist p q ≤ t) (h : x ∈ hubs X D) : ¬∃ u ∈ X, dist u x = s := by
  rintro ⟨u,hu,hux⟩
  obtain ⟨a,B⟩ := H.pins_paired.pair H.vx
  rcases H.pull_either hs B hu hux with F|F <;> exact (mem_sdiff.mp F.leaf).2 h

lemma margin_one (hs : dist p q ≤ t) (B : Base (active X D) x a) (hf : f^2=1) :
    1 ≤ lowMargin X D s t f x a := by
  by_cases h : ∃ u ∈ X, dist u x = s
  case neg => exact le_trans (by decide : 1 ≤ 2) (H.quiet_margin h B f)
  obtain ⟨u,hu,hux⟩ := h
  have k : 1 ≤ lowMargin X D s t e x a := by
    rcases H.pull_either hs B hu hux with F|F
    · exact F.margin_one
    rw [← lowMargin_flip]; exact F.margin_one
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hf.trans H.sign.symm) with rfl|rfl
  · exact k
  rw [lowMargin_flip];exact k

lemma margin_two (hs : dist p q ≤ t) (B : Base (active X D) x a) (hf : f^2=1)
    (hp : p ∈ outer X D s) (hq : q ∈ outer X D s) :
    2 ≤ lowMargin X D s t f x a := by
  by_cases h : ∃ u ∈ X, dist u x = s
  case neg => exact H.quiet_margin h B f
  obtain ⟨u,hu,hux⟩ := h
  have k : 2 ≤ lowMargin X D s t e x a := by
    rcases H.pull_either hs B hu hux with F|F
    · exact F.margin_two hp
    rw [← lowMargin_flip];exact F.margin_two hq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hf.trans H.sign.symm) with rfl|rfl
  · exact k
  rw [lowMargin_flip];exact k

end LowArc
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- LowInterior
section
def lowMid (X : Finset Pt) (D s t : ℝ) (z x : Pt) :=
  ∃ e p q, LowArc X D s t e z p x q

def lowBoth (X : Finset Pt) (D s t : ℝ) (z x : Pt) :=
  ∃ e p q, LowArc X D s t e z p x q ∧ p ∈ outer X D s ∧ q ∈ outer X D s

lemma LowArc.mid (H : LowArc X D s t e z p x q) : lowMid X D s t z x :=
  ⟨_,_,_,H⟩

lemma lowMid.pos (h : lowMid X D s t z x) : x ∈ active X D := by
  obtain ⟨_,_,_,H⟩ := h
  exact H.vx

lemma lowMid.hit (h : lowMid X D s t z x) : x ∈ lowOut X D s t z := by
  obtain ⟨_,_,_,H⟩ := h
  exact mem_lowOut.mpr ⟨H.hx,H.zx,H.unmet H.hz x⟩

lemma lowMid.only (h : lowMid X D s t z x) (k : lowMid X D s t y x) : z = y := by
  obtain ⟨_,_,_,H⟩ := h
  obtain ⟨_,_,_,K⟩ := k
  exact H.unique K.hz K.zx

lemma lowBoth.mid (h : lowBoth X D s t z x) : lowMid X D s t z x := by
  obtain ⟨_,_,_,H,_⟩ := h
  exact H.mid

lemma lowMid.extreme (h : lowMid X D s t z x) : lowExtreme X D s t z := by
  obtain ⟨_,_,_,H⟩ := h
  intro w hw hz a ha b hb e J
  have ht (v : Pt) (hv : v ∈ lastLayer X D s) : dist x v ≤ t :=
    (dist_comm ..).trans_le (H.small_rest (last_rest hv))
  have k := J.support H.tpos (mem_lowRest.mp ha).2.1.ge (mem_lowRest.mp hb).2.1.ge
    (mem_lowRest.mp hz).2.1.le (outer_ne_last H.hx hw).symm (H.small_rest (last_rest hw))
    ((dist_comm ..).trans H.zx).ge (ht _ (lowRest_sub ha)) (ht _ (lowRest_sub hb))
  exact k.1.not_ge (ht _ (lowRest_sub ha))

lemma lowMid.apart (hf : ¬LowTriangle X s) (B : Base (active X D) x a)
    (h : lowMid X D s t z x) (k : lowMid X D s t y a) : False := by
  obtain ⟨_,_,_,H⟩ := h
  obtain ⟨_,_,_,K⟩ := k
  obtain ⟨u,hu,hua⟩ := H.s_mate B
  obtain ⟨v,hv,hvx⟩ := K.s_mate B.flip
  have ha : a ∉ hubs X D := fun i => K.hub_quiet (K.short hf) i ⟨u,hu,hua⟩
  rcases H.pull_either (H.short hf) B hv hvx with F|F <;> exact ha F.fan.vu

lemma lowMid.one (hf : ¬LowTriangle X s) (B : Base (active X D) x a)
    (h : lowMid X D s t z x) (he : e^2=1) : 1 ≤ lowMargin X D s t e x a := by
  obtain ⟨_,_,_,H⟩ := h
  exact H.margin_one (H.short hf) B he

lemma lowBoth.two (hf : ¬LowTriangle X s) (B : Base (active X D) x a)
    (h : lowBoth X D s t z x) (he : e^2=1) : 2 ≤ lowMargin X D s t e x a := by
  obtain ⟨_,_,_,H,hp,hq⟩ := h
  exact H.margin_two (H.short hf) B he hp hq

lemma LowThird.odd_two (_G : LowThird X D s t) (hz : z ∈ lowOdd X D s t) :
    2 ≤ (lowOut X D s t z).card := by
  have h := (mem_filter.mp hz).2.1.trans_le (lowDue_le ..)
  rw [lowNeed,flagN_of (odd_unused hz)] at h
  have := lowShare_le X D s t z
  omega
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- LowArcTriad
section
namespace LowWide
variable (G : LowWide X D s t)
include G

lemma acute (ha : a ∈ X) (hb : b ∈ X) (hza : dist z a = t) (hzb : dist z b = t) :
    0 ≤ along z a b :=
  ray_acute hza.ge hzb.ge ((sq_cap (G.bound _ ha _ hb)).trans G.wide) G.tpos

lemma rays_ne (ha : a ∈ X) (hb : b ∈ X) (hza : dist z a = t) (hzb : dist z b = t)
    (hne : a ≠ b) : turn z a b ≠ 0 := by
  have h := (sq_cap (G.bound _ ha _ hb)).trans G.wide
  exact cone_ne hza hzb hne ((sq_lt_sq₀ dist_nonneg (by have := G.tpos;positivity)).mp
    (by linarith only [h,sq_pos_of_pos G.tpos]))

lemma triad (ha : a ∈ X) (hx : x ∈ X) (hb : b ∈ X)
    (hza : dist z a = t) (hzx : dist z x = t) (hzb : dist z b = t)
    (hax : a ≠ x) (hab : a ≠ b) (hxb : x ≠ b) :
    ∃ e, MidRay e z a x b ∨ MidRay e z x b a ∨ MidRay e z b a x :=
  middle_three (G.rays_ne ha hx hza hzx hax) (G.rays_ne ha hb hza hzb hab)
    (G.rays_ne hx hb hzx hzb hxb) (G.acute ha hx hza hzx) (G.acute ha hb hza hzb)
    (G.acute hx hb hzx hzb)

lemma core_size (hz : z ∈ unused X D s) :
    (lowOut X D s t z).card ≤ ((lowOut X D s t z).filter (lowBoth X D s t z)).card + 2 := by
  let R := lowOut X D s t z
  have h : (R.filter fun x => ¬lowBoth X D s t z x).card ≤ 2 := by
    apply rays_two G.tpos (fun _ k => (mem_lowOut.mp (mem_filter.mp k).1).2.1)
      (fun _ k _ l => (sq_cap (G.bound _ (outer_X (lowOut_sub (mem_filter.mp k).1)) _
        (outer_X (lowOut_sub (mem_filter.mp l).1)))).trans G.wide)
    intro a ha x hx b hb e K
    obtain ⟨ha,za,_⟩ := mem_lowOut.mp (mem_filter.mp ha).1
    obtain ⟨hb,zb,_⟩ := mem_lowOut.mp (mem_filter.mp hb).1
    obtain ⟨hx',zx,_⟩ := mem_lowOut.mp (mem_filter.mp hx).1
    exact (mem_filter.mp hx).2 ⟨e,a,b,⟨G.toLowThird,hz,outer_X ha,hx',outer_X hb,za,zx,zb,K⟩,
      ha,hb⟩
  have k := card_filter_add_card_filter_not (s:=R) (lowBoth X D s t z)
  unfold R at h k
  omega

lemma inner_clean (hz : z ∈ unused X D s) (ha : a ∈ lowOut X D s t z)
    (hb : b ∈ lowOut X D s t z) (hw : w ∈ lowRest X D s t z)
    (H : MidRay e z a w b)
    (hu : u ∈ active X D) (hua : s ≤ dist u a) (hub : s ≤ dist u b) : False := by
  have h := G.unused_le hz (active_sub hu)
  have k := H.barrier G.tpos (mem_lowOut.mp ha).2.1.le (mem_lowOut.mp hb).2.1.le
    (mem_lowRest.mp hw).2.1.ge (active_ne_rest hu (last_rest (unused_last hz))).symm
    (h.trans G.lt.le) (by linarith only [h,G.tpos]) G.lt.le hua hub
  exact k.not_ge ((dist_comm ..).trans_le (G.rest_limit (last_rest (lowRest_sub hw))
    (active_sub hu)))

lemma outer_mid (hz : z ∈ unused X D s) (ha : a ∈ lowOut X D s t z)
    (hb : b ∈ lowOut X D s t z) (hp : p ∈ X) (hzp : dist z p = t)
    (H : MidRay e z a b p) : LowArc X D s t e z a b p :=
  ⟨G.toLowThird,hz,outer_X (lowOut_sub ha),lowOut_sub hb,hp,
    (mem_lowOut.mp ha).2.1,(mem_lowOut.mp hb).2.1,hzp,H⟩

end LowWide
end

-- LowArcInner
section
namespace LowWide
variable (G : LowWide X D s t)
include G

lemma without_middle (hz : z ∈ lowOdd X D s t) (ha : a ∈ lowOut X D s t z)
    (hb : b ∈ lowOut X D s t z) (hw : w ∈ lowRest X D s t z)
    (H : MidRay e z a w b) : False := by
  have uz := odd_unused hz
  have ha' := lowOut_sub ha
  have hb' := lowOut_sub hb
  have za := (mem_lowOut.mp ha).2.1
  have zb := (mem_lowOut.mp hb).2.1
  have k := fun ⦃u : Pt⦄ => G.inner_clean uz ha hb hw H (u:=u)
  have aux (x : Pt) (hx : x ∈ X) (zx : dist z x = t) (ax : a ≠ x) (bx : b ≠ x) :
      MidRay e z a x b := by
    obtain ⟨f,F|F|F⟩ := G.triad (outer_X ha') hx (outer_X hb') za zx zb ax H.span.bc bx.symm
    · obtain rfl := H.span.sign_eq F.span H.sign F.sign
      exact F
    · have L := G.outer_mid uz ha hb hx zx F.rev
      obtain ⟨u,B⟩ := G.pins_paired.pair L.vx
      exact (k B.right (L.first_long B) (G.gap.le.trans_eq (G.base_pin B.flip).symm)).elim
    have L := G.outer_mid uz hb ha hx zx F
    obtain ⟨u,B⟩ := G.pins_paired.pair L.vx
    exact (k B.right (G.gap.le.trans_eq (G.base_pin B.flip).symm) (L.first_long B)).elim
  apply (mem_filter.mp hz).2.2
  refine ⟨?_,e,a,b,G.toLowThird,uz,ha',hb',za,zb,⟨w,hw⟩,fun x hx =>
    aux _ (last_X (lowRest_sub hx)) (mem_lowRest.mp hx).2.1
      (outer_ne_last ha' (lowRest_sub hx)) (outer_ne_last hb' (lowRest_sub hx))⟩
  have sub : lowOut X D s t z ⊆ ({a,b} : Finset Pt) := by
    intro x hx
    simp only [mem_insert,mem_singleton]
    by_contra! hn
    have hp := outer_X (lowOut_sub hx)
    have hzp := (mem_lowOut.mp hx).2.1
    have L := G.outer_mid uz ha hx (outer_X hb') zb (aux x hp hzp hn.1.symm hn.2.symm)
    obtain ⟨u,B⟩ := G.pins_paired.pair L.vx
    exact k B.right (L.first_long B) (L.last_long B)
  exact (card_le_card sub).trans card_le_two

lemma beyond (hz : z ∈ lowOdd X D s t) (ha : a ∈ lowOut X D s t z)
    (hb : b ∈ lowOut X D s t z) (hw : w ∈ lowRest X D s t z)
    (hn : a ≠ b) (h : ¬lowMid X D s t z a) :
    ∃ e, LowArc X D s t e z a b w := by
  have ya := lowOut_sub ha
  have yb := lowOut_sub hb
  have yw := lowRest_sub hw
  have zw := (mem_lowRest.mp hw).2.1
  have m := odd_unused hz
  obtain ⟨f,F|F|F⟩ := G.triad (outer_X ya) (outer_X yb) (last_X yw)
    (mem_lowOut.mp ha).2.1 (mem_lowOut.mp hb).2.1 zw hn (outer_ne_last ya yw)
      (outer_ne_last yb yw)
  · exact ⟨f,G.outer_mid m ha hb (last_X yw) zw F⟩
  · exact (G.without_middle hz hb ha hw F).elim
  exact (h (G.outer_mid m hb ha (last_X yw) zw F.rev).mid).elim

end LowWide
end

-- LowArcShare
section
namespace LowWide
variable (G : LowWide X D s t)
include G

lemma one_rest (hz : z ∈ lowOdd X D s t) (ha : a ∈ lowOut X D s t z)
    (h : ¬lowMid X D s t z a) : (lowRest X D s t z).card ≤ 1 := by
  obtain ⟨b,hb,hba⟩ := exists_mem_ne (G.odd_two hz) a
  apply card_le_one.mpr
  intro x hx y hy
  by_contra hn
  obtain ⟨e,F⟩ := G.beyond hz ha hb hx hba.symm h
  obtain ⟨f,L⟩ := G.beyond hz ha hb hy hba.symm h
  obtain rfl := F.ray.left.sign_eq L.ray.left F.sign L.sign
  obtain ⟨u,B⟩ := G.pins_paired.pair F.vx
  have hu := active_sub B.right
  have hnz := (active_ne_rest B.right (last_rest F.tz)).symm
  have hm := G.unused_le F.hz hu
  have hxu : dist u x ≤ s := (dist_comm ..).trans_le
    (G.rest_limit (last_rest (lowRest_sub hx)) hu)
  have hyu : dist u y ≤ s := (dist_comm ..).trans_le
    (G.rest_limit (last_rest (lowRest_sub hy)) hu)
  have ub := G.gap.le.trans_eq (G.base_pin B.flip).symm
  obtain ⟨g,K|K|K⟩ := G.triad F.hx' F.hq L.hq F.zx F.zq L.zq
    F.ray.right.bc L.ray.right.bc hn
  · exact (K.barrier G.tpos F.zx.le L.zq.le F.zq.ge hnz (hm.trans G.lt.le)
      (by linarith only [hm,G.tpos]) G.lt.le ub (L.last_long B)).not_ge hxu
  · exact (K.barrier G.tpos F.zq.le F.zx.le L.zq.ge hnz (hm.trans G.lt.le)
      (by linarith only [hm,G.tpos]) G.lt.le (F.last_long B) ub).not_ge hyu
  obtain rfl := F.ray.right.sign_eq K.right F.sign K.sign
  exact L.ray.right.skew K.left

lemma mid_size (hz : z ∈ lowOdd X D s t) :
    (lowOut X D s t z).card + lowShare X D s t z ≤
      ((lowOut X D s t z).filter (lowMid X D s t z)).card + 2 := by
  let R := lowOut X D s t z
  let P := lowMid X D s t z
  by_cases h : (lowRest X D s t z).Nonempty
  case neg =>
    rw [lowShare_empty (not_nonempty_iff_eq_empty.mp h),add_zero]
    exact (G.core_size (odd_unused hz)).trans
      (Nat.add_le_add_right (card_le_card (show (R.filter (lowBoth X D s t z)) ⊆ R.filter P from
          fun _ k => mem_filter.mpr ⟨(mem_filter.mp k).1,(mem_filter.mp k).2.mid⟩)) _)
  obtain ⟨w,hw⟩ := h
  have k := card_filter_add_card_filter_not (s:=R) P
  change R.card + lowShare X D s t z ≤ (R.filter P).card + 2
  by_cases hn : (R.filter fun a => ¬P a).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty] at k
    have := lowShare_le X D s t z
    omega
  obtain ⟨a,ha⟩ := hn
  obtain ⟨ha,nh⟩ := mem_filter.mp ha
  have l : (R.filter fun a => ¬P a).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra hne
    obtain ⟨hi,ni⟩ := mem_filter.mp hi
    obtain ⟨hj,nj⟩ := mem_filter.mp hj
    obtain ⟨_,J⟩ := G.beyond hz hi hj hw hne ni
    exact nj J.mid
  obtain ⟨b,hb,hba⟩ := exists_mem_ne (G.odd_two hz) a
  obtain ⟨_,J⟩ := G.beyond hz ha hb hw hba.symm nh
  have := G.one_rest hz ha nh
  rw [lowShare,if_pos J.mid.extreme]
  omega

end LowWide
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- LowGain
section
def lowValue (X : Finset Pt) (D s t : ℝ) (z x : Pt) :=
  flagN (lowMid X D s t z x) + flagN (lowBoth X D s t z x)

def lowGain (X : Finset Pt) (D s t : ℝ) (x : Pt) :=
  ∑ z ∈ lowOdd X D s t, lowValue X D s t z x

lemma lowValue_off (h : ¬lowMid X D s t z x) : lowValue X D s t z x = 0 := by
  rw [lowValue,flagN_off h,flagN_off (show ¬lowBoth X D s t z x from fun k => h k.mid),
    add_zero]

lemma lowGain_off (h : ¬∃ z ∈ lowOdd X D s t, lowMid X D s t z x) :
    lowGain X D s t x = 0 :=
  sum_eq_zero fun z hz => lowValue_off fun k => h ⟨z,hz,k⟩

lemma lowGain_on (hz : z ∈ lowOdd X D s t) (h : lowMid X D s t z x) :
    lowGain X D s t x = lowValue X D s t z x :=
  sum_eq_single_of_mem z hz fun _ _ hn => lowValue_off fun k => hn (k.only h)

lemma LowWide.value_bound (G : LowWide X D s t) (hz : z ∈ lowOdd X D s t) :
    lowDue X D s t z ≤ ∑ x ∈ active X D, lowValue X D s t z x := by
  have h₁ := G.mid_size hz
  have h₂ := G.core_size (odd_unused hz)
  have h₃ : ((lowOut X D s t z).filter (lowMid X D s t z)).card ≤
      ((active X D).filter (lowMid X D s t z)).card :=
    card_le_card fun _ k => mem_filter.mpr ⟨(mem_filter.mp k).2.pos,(mem_filter.mp k).2⟩
  have h₄ : ((lowOut X D s t z).filter (lowBoth X D s t z)).card ≤
      ((active X D).filter (lowBoth X D s t z)).card :=
    card_le_card fun _ k => mem_filter.mpr ⟨(mem_filter.mp k).2.mid.pos,(mem_filter.mp k).2⟩
  apply (lowDue_le ..).trans
  unfold lowValue
  rw [sum_add_distrib,flags_card,flags_card,lowNeed,flagN_of (odd_unused hz)]
  omega

lemma LowWide.gain_sum (G : LowWide X D s t) :
    lowOddBill X D s t ≤ ∑ x ∈ active X D, lowGain X D s t x := by
  unfold lowGain
  rw [sum_comm]
  exact sum_le_sum fun _ h => G.value_bound h

lemma LowThird.fst_sum (G : LowThird X D s t) (g : Pt → ℕ) :
    (∑ x ∈ active X D, g x) ≤ ∑ m ∈ bases (active X D), g m.1 := by
  rw [bases,sum_filter,sum_product]
  apply sum_le_sum
  intro a ha
  obtain ⟨b,B⟩ := G.pins_paired.pair ha
  exact le_trans (by rw [if_pos B]) (single_le_sum
    (f:=fun u => if Base (active X D) a u then g a else 0) (fun _ _ => Nat.zero_le _) B.right)
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- LowWideEnd
section
namespace LowWide
variable (G : LowWide X D s t)
include G

lemma gain_one (B : Base (active X D) x a) (he : e^2 = 1) :
    lowGain X D s t x ≤ lowMargin X D s t e x a := by
  by_cases h : ∃ z ∈ lowOdd X D s t, lowMid X D s t z x
  case neg =>
    rw [lowGain_off h]
    exact Nat.zero_le _
  obtain ⟨z,hz,H⟩ := h
  rw [lowGain_on hz H, lowValue, flagN_of H]
  by_cases k : lowBoth X D s t z x
  · rw [flagN_of k]
    exact k.two G.free B he
  rw [flagN_off k,add_zero]
  exact H.one G.free B he

lemma gains (B : Base (active X D) x a) (he : e^2 = 1) :
    lowGain X D s t x + lowGain X D s t a ≤ lowMargin X D s t e x a := by
  by_cases h : ∃ z ∈ lowOdd X D s t, lowMid X D s t z x
  case neg =>
    rw [lowGain_off h, zero_add, lowMargin_swap G.toLowThird e a x]
    exact G.gain_one B.flip he
  obtain ⟨z,_,H⟩ := h
  have k : ¬∃ y ∈ lowOdd X D s t, lowMid X D s t y a := by
    rintro ⟨y,_,K⟩
    exact lowMid.apart G.free B H K
  rw [lowGain_off k,add_zero]
  exact G.gain_one B he

lemma impossible : False := by
  have he : (1:ℝ)^2=1 := by norm_num
  let g := lowGain X D s t
  have k : (∑ m ∈ bases (active X D), (g m.1 + g m.2)) ≤
      ∑ m ∈ bases (active X D), lowMargin X D s t 1 m.1 m.2 :=
    sum_le_sum fun _ h => G.gains (mem_bases.mp h) he
  have u : (∑ m ∈ bases (active X D), g m.2) = ∑ m ∈ bases (active X D), g m.1 :=
    bases_swap (active X D) (fun m => g m.1)
  rw [sum_add_distrib,u] at k
  have h := G.gain_sum.trans (G.fst_sum g)
  have := G.after_ends he
  omega

end LowWide

lemma LowThird.three_or_less (G : LowThird X D s t) : components X D ≤ 3 :=
  Nat.le_of_not_gt fun h => (G.wide_of_four h).impossible
end

-- LowCircum
section
namespace PairedGap
variable (J : PairedGap D s a b p q)
include J

lemma circle_four (hza : dist z a = t) (hzp : dist z p = t)
    (hzb : dist z b ≤ t) (hzq : dist z q ≤ t) :
    dist z b = t ∧ dist z q = t := by
  let F := ruler J.ne
  obtain ⟨hp,hq,kv,_⟩ := J.coordinates F
  have k₁ := F.difference z
  have k₂ := F.metric z p
  have k₃ := F.metric z q
  rw [dist_comm a z,dist_comm b z,hza] at k₁
  rw [hq,kv] at k₃
  rw [hzp] at k₂
  have hp' := dist_pos.mpr J.ne
  have h₁ : 0 ≤ F.u z :=
    nonneg_of_mul_nonneg_right (by linarith only [k₁,sq_cap hzb] :
      0 ≤ 2*dist a b*F.u z) (by positivity)
  have k₄ : F.u z = 0 := h₁.eq_or_lt.elim Eq.symm fun h =>
    (show False by linarith only [k₂,k₃,sq_cap hzq,mul_pos h hp]).elim
  rw [k₄] at k₁ k₂ k₃
  exact ⟨(sq_eq_sq₀ dist_nonneg (dist_nonneg.trans hzb)).mp (by linarith only [k₁]),
    (sq_eq_sq₀ dist_nonneg (dist_nonneg.trans hzb)).mp (by linarith only [k₂,k₃])⟩

lemma circle_identity (hza : dist z a = t) (hzp : dist z p = t)
    (hzb : dist z b = t) :
    (4*t^2-D^2)*s^2=t^2*(dist a b-dist p q)^2 := by
  let F := ruler J.ne
  obtain ⟨_,_,_,k,h,hv,_⟩ := J.coordinates F
  have ha := F.metric z a
  have hb := F.metric z p
  have hu := F.midpoint J.ne (hza.trans hzb.symm)
  rw [hu,F.left,F.start,hza] at ha
  rw [hu,hzp] at hb
  rw [← h]
  have he : 2*F.v z*F.v p = F.v p^2+F.u p^2-(dist a b/2)^2 := by
    linarith only [ha,hb]
  have hd : D^2=(dist a b/2+F.u p)^2+F.v p^2 := by linarith only [hv,k]
  rw [hd,← hv]
  linarith only [congrArg (fun a : ℝ => a^2) he,congrArg (fun u => 4*(F.v p)^2*u) ha]

end PairedGap
end

-- LowRadius
section
lemma PairedGap.circle_large (J : PairedGap D s a b p q)
    (hza : dist z a = t) (hzp : dist z p = t) (hzb : dist z b = t)
    (h : t < s) (hab : dist a b ≤ t) (hpq : dist p q ≤ t) :
    11*t^2 < 3*D^2 := by
  have he := J.circle_identity hza hzp hzb
  have hp := sq_pos_of_pos J.pos
  have ht : 0 < t := (dist_pos.mpr J.ne).trans_le hab
  have h₁ : (dist a b-dist p q)^2 ≤ t^2 - dist a b * dist p q := by
    rcases le_total (dist a b) (dist p q) with k|k
    · linarith only [sq_cap hpq,mul_le_mul_of_nonneg_left k (dist_nonneg (x:=a) (y:=b))]
    linarith only [sq_cap hab,mul_le_mul_of_nonneg_right k (dist_nonneg (x:=p) (y:=q))]
  have h₂ : (dist a b-dist p q)^2 < s^2 := by
    linarith only [h₁,(sq_lt_sq₀ ht.le J.pos.le).mpr h,
      mul_nonneg (dist_nonneg (x:=a) (y:=b)) (dist_nonneg (x:=p) (y:=q))]
  have h₃ : 3*t^2 < D^2 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [he,mul_lt_mul_of_pos_left h₂ (sq_pos_of_pos ht)]
  have h₄ : 3*(dist a b-dist p q)^2 < s^2 := by
    linarith only [h₁,h₃,J.product,
      mul_nonneg (dist_nonneg (x:=a) (y:=b)) (dist_nonneg (x:=p) (y:=q))]
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [he,mul_lt_mul_of_pos_left h₄ (sq_pos_of_pos ht)]

lemma LowThird.circle_short (G : LowThird X D s t) (hz : z ∈ unused X D s)
    (hab : dist a b = D) (hza : dist z a = t) (hzb : dist z b = t)
    (h : 11*t^2 < 3*D^2) (hxa : dist x a ≤ t) (hxb : dist x b ≤ t)
    (hy : y ∈ X) : dist x y < s := by
  have k := four_le a b z x
  rw [hab,dist_comm a z,dist_comm b z,hza,hzb,dist_comm a x,dist_comm b x] at k
  have h₁ : 3 * dist x z^2 < t^2 := by
    rw [dist_comm x z]
    linarith only [k,sq_cap hxa,sq_cap hxb,h]
  have h₂ : dist x z + t < s := by
    apply (sq_lt_sq₀ (add_nonneg dist_nonneg G.tpos.le) G.positive.le).mp
    linarith only [sq_nonneg (2*dist x z-t),h₁,G.length,h,sq_nonneg t]
  exact (dist_triangle x z y).trans_lt
    ((add_le_add le_rfl (G.unused_le hz hy)).trans_lt h₂)
end

-- LowDisc
section
namespace LowThird
variable (G : LowThird X D s t)
include G

omit G in
lemma bare_tip (hh : hubs X D = ∅) (ha : a ∈ active X D) : a ∈ tipsD X D :=
  mem_sdiff.mpr ⟨ha,by simp [hh]⟩

lemma hits_edge (hz : z ∈ unused X D s) (B : Base (active X D) a b)
    (hza : dist z a = t) (hzb : dist z b = t) (h : 11*t^2 < 3*D^2)
    (hx : x ∈ X) (hy : y ∈ X) (hxy : s ≤ dist x y) :
    s ≤ dist x a ∨ s ≤ dist x b := by
  by_contra! k
  exact hxy.not_gt (G.circle_short hz (G.base_pin B) hza hzb h
    (G.cap_t hx (active_sub B.left) k.1) (G.cap_t hx (active_sub B.right) k.2) hy)

lemma rim_meets (hh : hubs X D = ∅) (hj : 3 ≤ components X D)
    (hz : z ∈ unused X D s) (h : 11*t^2 < 3*D^2)
    (k : ∀ x ∈ active X D, dist z x = t) (hw : w ∈ rim X D s) : False := by
  let V := active X D
  let E := shell V w s
  have sub : E ⊆ V := shell_sub
  have hE : E.card ≤ 2 := G.rest_two (rim_sub hw)
  obtain ⟨y,hy,hwy⟩ := active_support (mem_rim.mp hw).2
  have h₁ : distMult (V \ E) D = 0 := by
    apply empty_mult G.pos
    intro a ha b hb hab
    obtain ⟨ha,na⟩ := mem_sdiff.mp ha
    obtain ⟨hb,nb⟩ := mem_sdiff.mp hb
    rcases G.hits_edge hz (G.pin_base (active_sub ha) (active_sub hb) hab) (k _ ha) (k _ hb)
        h (rim_subset hw) (active_sub hy) hwy.ge with l|l
    · exact na (mem_shell.mpr ⟨ha,(G.rest_limit (rim_sub hw) (active_sub ha)).antisymm l⟩)
    exact nb (mem_shell.mpr ⟨hb,(G.rest_limit (rim_sub hw) (active_sub hb)).antisymm l⟩)
  have h₂ : betweenCount E V D = E.card := by
    calc
      _ = ∑ _ ∈ E, 1 := sum_congr rfl fun _ ha => by
        unfold V
        rw [shell_active (active_sub (sub ha)),tipsD_one (bare_tip hh (sub ha))]
      _ = E.card := by simp
  have h₃ := between_sum V E E D sub
  rw [between_comm V E,between_comm (V \ E) E,between_self _ G.pos] at h₃
  have h₄ := split_mult sub G.pos
  unfold V at h₁ h₂ h₃ h₄
  rw [active_eq] at h₄
  have := G.bare_size hh
  have := G.component_edges
  omega

end LowThird
end

-- LowDiameter
section
structure LowDiameter (X : Finset Pt) (D s t : ℝ) (z a b : Pt) : Prop
    extends LowThird X D s t where
  hz : z ∈ unused X D s
  A : Base (active X D) a b
  za : dist z a = t
  zb : dist z b = t

namespace LowDiameter
variable (F : LowDiameter X D s t z a b)
include F

lemma rev : LowDiameter X D s t z b a := ⟨F.toLowThird,F.hz,F.A.flip,F.zb,F.za⟩
lemma ha : a ∈ X := active_sub F.A.left
lemma hb : b ∈ X := active_sub F.A.right
lemma ab : dist a b = D := F.base_pin F.A
lemma ba : dist b a = D := F.base_pin F.A.flip

lemma gap_pair (B : Base (active X D) p q) (haq : dist a q = s)
    (hbp : dist b p = s) : PairedGap D s a p b q := by
  have hp := active_sub B.left
  have hq := active_sub B.right
  exact ⟨F.positive,F.gap,fun k => F.gap.ne (hbp.symm.trans (k ▸ F.ba)),F.ab,
    F.base_pin B,haq,(dist_comm ..).trans hbp,
    (F.mixed F.hb F.ha hp F.ba hbp).trans F.lt.le,
    (F.mixed F.ha F.hb hq F.ab haq).trans F.lt.le⟩

lemma sync (B : Base (active X D) p q) (haq : dist a q = s)
    (hbp : dist b p = s) : LowDiameter X D s t z p q := by
  obtain ⟨h,k⟩ := (F.gap_pair B haq hbp).circle_four F.za F.zb
    (F.unused_le F.hz (active_sub B.left)) (F.unused_le F.hz (active_sub B.right))
  exact ⟨F.toLowThird,F.hz,B,h,k⟩

lemma wide_circle (B : Base (active X D) p q) (haq : dist a q = s)
    (hbp : dist b p = s) : 11*t^2 < 3*D^2 :=
  (F.gap_pair B haq hbp).circle_large F.za F.zb (F.sync B haq hbp).za F.lt
    (F.mixed F.hb F.ha (active_sub B.left) F.ba hbp)
    (F.mixed F.ha F.hb (active_sub B.right) F.ab haq)

lemma access (h : 11*t^2 < 3*D^2) (hx : x ∈ outer X D s) :
    s ≤ dist a x ∨ s ≤ dist b x := by
  rw [dist_comm a x,dist_comm b x]
  rcases mem_union.mp hx with k|k
  · obtain ⟨y,hy,hxy⟩ := active_support k
    exact F.hits_edge F.hz F.A F.za F.zb h (active_sub k) (active_sub hy)
      (F.gap.le.trans_eq hxy.symm)
  obtain ⟨y,hy,hxy⟩ := active_support k
  exact F.hits_edge F.hz F.A F.za F.zb h (inner_X k) (inner_X hy) hxy.ge

end LowDiameter
end

-- LowDiameterCount
section
namespace LowDiameter
variable (F : LowDiameter X D s t z a b)
include F

lemma sides (h : 11*t^2 < 3*D^2) (ha : a ∈ tipsD X D) (hb : b ∈ tipsD X D)
    (hx : x ∈ outer X D s) (ka : x ≠ a) (kb : x ≠ b) :
    dist a x = s ∨ dist b x = s :=
  (F.access h hx).imp
    (fun k => (F.cap _ F.ha _ (outer_X hx)
      (fun g => kb (tipsD_unique ha (outer_X hx) F.hb g F.ab))).antisymm k)
    (fun k => (F.cap _ F.hb _ (outer_X hx)
      (fun g => ka (tipsD_unique hb (outer_X hx) F.ha g F.ba))).antisymm k)

lemma six (h : 11*t^2 < 3*D^2) (ha : a ∈ tipsD X D) (hb : b ∈ tipsD X D) :
    (outer X D s).card ≤ 6 := by
  let C := outer X D s
  have sub : C ⊆ {a,b} ∪ shell C a s ∪ shell C b s := by
    intro x hx
    simp only [mem_union,mem_insert,mem_singleton,mem_shell]
    by_cases ka : x = a
    · exact .inl (.inl (.inl ka))
    by_cases kb : x = b
    · exact .inl (.inl (.inr kb))
    exact (F.sides h ha hb hx ka kb).elim (fun k => .inl (.inr ⟨hx,k⟩))
      (fun k => .inr ⟨hx,k⟩)
  apply (card_le_card sub).trans
  exact (card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add card_le_two (F.outer_s F.A.left)))
    (F.outer_s F.A.right))

lemma all_pin (h : 11*t^2 < 3*D^2) (ha : a ∈ tipsD X D) (hb : b ∈ tipsD X D)
    (hx : x ∈ active X D) : dist z x = t := by
  obtain ⟨y,B⟩ := F.pins_paired.pair hx
  by_cases ka : x = a
  · rw [ka,F.za]
  by_cases kb : x = b
  · rw [kb,F.zb]
  have ia : y ≠ a := by
    rintro rfl
    exact kb (tipsD_unique ha (active_sub hx) F.hb (F.base_pin B.flip) F.ab)
  have ib : y ≠ b := by
    rintro rfl
    exact ka (tipsD_unique hb (active_sub hx) F.ha (F.base_pin B.flip) F.ba)
  have h₁ := F.sides h ha hb (pin_outer hx) ka kb
  have h₂ := F.sides h ha hb (pin_outer B.right) ia ib
  have aux {w : Pt} (hw : w ∈ X) (p : dist w x = s) (q : dist w y = s) : False :=
    F.lt.not_ge (((dist_comm ..).trans q).symm.trans_le
      (F.mixed (active_sub hx) (active_sub B.right) hw (F.base_pin B) ((dist_comm ..).trans p)))
  rcases h₁ with k|k
  · exact (F.sync B.flip k (h₂.resolve_left (aux F.ha k))).zb
  exact (F.sync B (h₂.resolve_right (aux F.hb k)) k).za

end LowDiameter
end

-- LowDiameterGap
section
namespace LowDiameter
variable (F : LowDiameter X D s t z a b)
include F

lemma narrow_impossible (h : 11*t^2 < 3*D^2) (ha : a ∈ tipsD X D) (hb : b ∈ tipsD X D) :
    False := by
  have h₁ := F.six h ha hb
  rw [outer_card] at h₁
  have h₂ := F.hub_bound
  have h₃ := F.two_components
  have h₄ : 3 ≤ components X D := F.room.resolve_right (by omega)
  have hh : hubs X D = ∅ := card_eq_zero.mp (by omega)
  have hr : rim X D s = ∅ := eq_empty_iff_forall_notMem.mpr
    fun _ hw => F.rim_meets hh h₄ F.hz h (fun _ hx => F.all_pin h ha hb hx) hw
  have h₅ := card_le_card (show singleEnd X D s ⊆ rim X D s from single_sub)
  rw [hr,card_empty] at h₅
  have := F.unused_lt
  have := point_sum X D s
  have := F.toBad.nine
  omega

lemma no_gap (ha : a ∈ tipsD X D) (hb : b ∈ tipsD X D)
    (B : Base (active X D) p q) (haq : dist a q = s) (hbp : dist b p = s) : False :=
  F.narrow_impossible (F.wide_circle B haq hbp) ha hb

lemma no_next (hp : p ∈ tipsD X D) (hq : q ∈ tipsD X D)
    (B : Base (active X D) p q) (haq : dist a q = s) (hbp : dist b p = s) : False :=
  (F.sync B haq hbp).no_gap hp hq F.A ((dist_comm ..).trans hbp) ((dist_comm ..).trans haq)

lemma no_step (G : TightLow X D s t) (J : Jump (outer X D s) e a p b q)
    (hp : p ∈ tipsD X D) (hq : q ∈ tipsD X D) : False :=
  F.no_next hp hq ((F.base_outer (tipsD_sub hp)).mp J.finish.toBase)
    (G.marked J.swap F.A.right) (G.marked J F.A.left)

end LowDiameter
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- LowIsle
section
structure LowIsle (X : Finset Pt) (D : ℝ) (p q : Pt) : Prop
    extends Base (active X D) p q where
  hp : p ∈ tipsD X D
  hq : q ∈ tipsD X D

def lowApart (a b p q : Pt) := a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q

lemma lowApart.swap (h : lowApart a b p q) : lowApart b a p q :=
  ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩
lemma lowApart.flip (h : lowApart a b p q) : lowApart a b q p :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩
lemma lowApart.rev (h : lowApart a b p q) : lowApart p q a b :=
  ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩

lemma LowIsle.rev (F : LowIsle X D p q) : LowIsle X D q p :=
  ⟨F.toBase.flip,F.hq,F.hp⟩

lemma LowThird.other_isle (G : LowThird X D s t) (B : Base (active X D) a b) :
    ∃ p q, LowIsle X D p q ∧ lowApart a b p q := by
  let E := links (tipsD X D) (tipsD X D) D
  have h : ¬ E ⊆ {(a,b),(b,a)} := by
    intro sub
    have k : E.card ≤ 2 := (card_le_card sub).trans card_le_two
    unfold E at k
    rw [links_twice _ G.pos] at k
    have := G.two_isolated
    unfold isolatedD at this
    omega
  obtain ⟨⟨p,q⟩,hm,hn⟩ := not_subset.mp h
  obtain ⟨hp,hq,hpq⟩ := mem_links.mp hm
  change p ∈ tipsD X D at hp
  change q ∈ tipsD X D at hq
  change dist p q = D at hpq
  have hx := active_sub (tipsD_sub hp)
  have hy := active_sub (tipsD_sub hq)
  have hqp := (dist_comm q p).trans hpq
  refine ⟨p,q,⟨G.pin_base hx hy hpq,hp,hq⟩,?_,?_,?_,?_⟩
  · intro e
    subst p
    exact hn (mem_insert.mpr (.inl (Prod.ext rfl (tipsD_unique hp hy (active_sub B.right)
      hpq (G.base_pin B)))))
  · intro e
    subst q
    exact hn (mem_insert.mpr (.inr (mem_singleton.mpr (Prod.ext
      (tipsD_unique hq hx (active_sub B.right) hqp (G.base_pin B)) rfl))))
  · intro e
    subst p
    exact hn (mem_insert.mpr (.inr (mem_singleton.mpr (Prod.ext rfl
      (tipsD_unique hp hy (active_sub B.left) hpq (G.base_pin B.flip))))))
  intro e
  subst q
  exact hn (mem_insert.mpr (.inl (Prod.ext (tipsD_unique hq hx (active_sub B.left)
    hqp (G.base_pin B.flip)) rfl)))

lemma LowThird.tight_or_bare (G : LowThird X D s t) :
    TightLow X D s t ∨ (hubs X D = ∅ ∧ components X D = 3 ∧ (unused X D s).card = 1) := by
  by_cases h : isolatedD X D ≤ (unused X D s).card + 1
  · exact .inl ⟨G,h⟩
  have := G.isolated_bound
  have := G.three_or_less
  have := card_pos.mpr G.some_unused
  exact .inr ⟨not_nonempty_iff_eq_empty.mp fun k => by have := G.isolated_lt k;omega,
    by omega,by omega⟩
end

-- LowFront
section
def lowFront (X : Finset Pt) (D s : ℝ) (a c p q : Pt) : Prop :=
  ∃ e, Jump (outer X D s) e a p c q ∨ Jump (outer X D s) e a q c p

lemma lowFront.swap (H : lowFront X D s a c p q) : lowFront X D s c a p q := by
  obtain ⟨e,J⟩ := H
  exact ⟨e,J.symm.imp Jump.swap Jump.swap⟩

lemma lowFront.flip (H : lowFront X D s a c p q) : lowFront X D s a c q p := by
  obtain ⟨e,J⟩ := H
  exact ⟨e,J.symm⟩

lemma lowFront.edge (H : lowFront X D s a c p q) (G : Top X D s)
    (ha : a ∈ active X D) : Base (active X D) a c := by
  obtain ⟨_,J|J⟩ := H <;> exact (G.base_outer ha).mp J.start.toBase

lemma lowFront.leaf (H : lowFront X D s a c p q) (G : Top X D s)
    (ha : a ∈ hubs X D) : c ∈ tipsD X D := by
  obtain ⟨_,J|J⟩ := H <;> exact G.seam_leaf ((G.seam_outer (hubs_pin ha)).mp J.seam) ha

lemma lowFront.unique (H : lowFront X D s a c p q) (K : lowFront X D s a c x y)
    (G : Top X D s) (ha : a ∈ hubs X D) (h : lowApart p q x y) : False := by
  obtain ⟨_,J|J⟩ := H <;> obtain ⟨_,L|L⟩ := K
  · exact h.1 (G.matched_jump L ha J).1
  · exact h.2.1 (G.matched_jump L ha J).1
  · exact h.2.2.1 (G.matched_jump L ha J).1
  exact h.2.2.2 (G.matched_jump L ha J).1

lemma LowDiameter.no_front (F : LowDiameter X D s t z a b) (G : TightLow X D s t)
    (L : LowIsle X D p q) (H : lowFront X D s a b p q) : False := by
  obtain ⟨_,J|J⟩ := H
  · exact F.no_step G J L.hp L.hq
  exact F.no_step G J L.hq L.hp

lemma Top.isle_jump (G : Top X D s) (K : LowIsle X D p q)
    (ha : a ∈ active X D) (hap : dist a p = s) :
    ∃ c, lowFront X D s a c p q := by
  rcases G.outer_cover K.left (pin_outer ha) ((dist_comm ..).trans hap) with
    ⟨u,v,F⟩|⟨e,b,c,J⟩
  · have hb := tipsD_unique K.hp F.ha (active_sub K.right) ((dist_comm ..).trans F.ax)
      (G.base_pin K.toBase)
    subst u
    exact (F.xb (tipsD_unique K.hq F.hx F.hb F.ax F.ab)).elim
  have kb : b = q := tipsD_unique K.hp (outer_X J.edge.left) (active_sub K.right)
    (G.outer_D K.left J.start.toBase.flip) (G.base_pin K.toBase)
  subst b
  exact ⟨c,-e,.inr J.rev⟩
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- LowNarrow
section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma to_isle (L : LowIsle X D p q) (ha : a ∈ active X D) (_h₁ : a ≠ p) (h₂ : a ≠ q)
    (hn : ¬∃ c, lowFront X D s a c p q) : dist a p ≤ t := by
  apply G.cap_t (active_sub ha) (active_sub L.left)
  apply lt_of_le_of_ne
  · exact G.cap _ (active_sub ha) _ (active_sub L.left) fun k =>
      h₂ (tipsD_unique L.hp (active_sub ha) (active_sub L.right)
        ((dist_comm ..).trans k) (G.base_pin L.toBase))
  exact fun h => hn (G.isle_jump L ha h)

lemma thin_front (h : 2*t^2 < D^2) (B : Base (active X D) a b)
    (L : LowIsle X D p q) (k : lowApart a b p q) :
    (∃ c, lowFront X D s a c p q) ∨ (∃ c, lowFront X D s b c p q) := by
  by_contra! hn
  have hl : ¬∃ c, lowFront X D s a c p q := fun ⟨c,F⟩ => hn.1 c F
  have hr : ¬∃ c, lowFront X D s b c p q := fun ⟨c,F⟩ => hn.2 c F
  have h₁ := G.to_isle L B.left k.1 k.2.1 hl
  have h₂ := G.to_isle L.rev B.left k.2.1 k.1 (fun ⟨c,F⟩ => hl ⟨c,F.flip⟩)
  have h₃ := G.to_isle L B.right k.2.2.1 k.2.2.2 hr
  have h₄ := G.to_isle L.rev B.right k.2.2.2 k.2.2.1 (fun ⟨c,F⟩ => hr ⟨c,F.flip⟩)
  have k₁ := four_le a b p q
  rw [G.base_pin B,G.base_pin L.toBase] at k₁
  linarith only [h,k₁,sq_cap h₁,sq_cap h₂,sq_cap h₃,sq_cap h₄]

lemma front_leaf (h : 2*t^2 < D^2) (B : Base (active X D) a b) (hb : b ∈ tipsD X D)
    (L : LowIsle X D p q) (k : lowApart a b p q) :
    ∃ c, lowFront X D s a c p q := by
  rcases G.thin_front h B L k with g|⟨c,g⟩
  · exact g
  have E := g.edge G.toTop B.right
  have hc := tipsD_unique hb (active_sub E.right) (active_sub B.left)
    (G.base_pin E) (G.base_pin B.flip)
  subst c
  exact ⟨b,g.swap⟩

end LowThird
end

-- LowNarrowHub
section
namespace LowDiameter
variable (F : LowDiameter X D s t z a b)
include F

lemma hub_away (ha : a ∈ hubs X D) (K : LowIsle X D p q) :
    lowApart a b p q := by
  have hl : a ≠ p := fun h => (mem_sdiff.mp K.hp).2 (h ▸ ha)
  have hr : a ≠ q := fun h => (mem_sdiff.mp K.hq).2 (h ▸ ha)
  refine ⟨hl,hr,?_,?_⟩
  · intro h
    subst p
    exact hr (tipsD_unique K.hp F.ha (active_sub K.right) F.ba (F.base_pin K.toBase))
  intro h
  subst q
  exact hl (tipsD_unique K.hq F.ha (active_sub K.left) F.ba (F.base_pin K.toBase.flip))

lemma no_hub_front (h : 2*t^2 < D^2) (G : TightLow X D s t) (L : LowIsle X D p q)
    (H : lowFront X D s a c p q) : False := by
  have hn : b ≠ c := fun k => F.no_front G L (k ▸ H)
  have B := H.edge F.toTop F.A.left
  have ha := hub_of F.ha F.hb (active_sub B.right) hn F.ab (F.base_pin B)
  have hc := H.leaf F.toTop ha
  obtain ⟨x,y,K,l⟩ := F.other_isle L.toBase
  have k₁ := F.hub_away ha K
  have k₂ : lowApart a c x y := by
    refine ⟨k₁.1,k₁.2.1,?_,?_⟩
    · intro he
      subst x
      exact k₁.2.1 (tipsD_unique K.hp F.ha (active_sub K.right)
        (F.base_pin B.flip) (F.base_pin K.toBase))
    intro he
    subst y
    exact k₁.1 (tipsD_unique K.hq F.ha (active_sub K.left)
      (F.base_pin B.flip) (F.base_pin K.toBase.flip))
  obtain ⟨d,P⟩ := F.front_leaf h B hc K k₂
  have E := P.edge F.toTop F.A.left
  have hcd : c ≠ d := fun k => H.unique (k.symm ▸ P) F.toTop ha l
  have hbd : b ≠ d := fun k => F.no_front G K (k ▸ P)
  have h₁ : b ∈ shell X a D := mem_shell.mpr ⟨F.hb,F.ab⟩
  have h₂ : c ∈ shell X a D := mem_shell.mpr ⟨active_sub B.right,F.base_pin B⟩
  have h₃ : d ∈ shell X a D := mem_shell.mpr ⟨active_sub E.right,F.base_pin E⟩
  have := card_erase_add_one h₁
  have hl := G.degree F.ha
  exact hcd (card_le_one.mp (show ((shell X a D).erase b).card ≤ 1 by omega)
    _ (mem_erase.mpr ⟨hn.symm,h₂⟩) _ (mem_erase.mpr ⟨hbd.symm,h₃⟩))

lemma no_tight (h : 2*t^2 < D^2) (G : TightLow X D s t) : False := by
  obtain ⟨p,q,K,k⟩ := F.other_isle F.A
  rcases F.thin_front h F.A K k with ⟨c,H⟩|⟨c,H⟩
  · exact F.no_hub_front h G K H
  exact F.rev.no_hub_front h G K H

end LowDiameter
end

-- LowMissing
section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma miss_le (he : e^2=1) : missVV X D s e + missVR X D s e ≤ 1 := by
  have := G.isolation he
  have := G.isolated_bound
  have := G.three_or_less
  have := card_pos.mpr G.some_unused
  omega

lemma unmarked (he : e^2=1) (hB : B = active X D ∨ B = innerEnds X D s) :
    (jumps (outer X D s) e (active X D) B \
      markedSteps (outer X D s) e s (active X D) B).card ≤ 1 := by
  have h := G.miss_le he
  unfold missVV missVR at h
  rw [card_sdiff_of_subset markedSteps_sub]
  have l := G.cross_bound e B
  rcases hB with rfl|rfl
  · have := G.vv_count he
    unfold openSteps at h
    omega
  have k := (card_le_card (G.vr_cover he)).trans (card_union_le _ _)
  rw [links_card] at k
  have hh : (crosses X D s (-e) (innerEnds X D s)).card ≤ (borderSteps X D s e).card := by
    rw [G.border_rev he]
    exact (G.cross_bound _ _).trans (card_le_card markedSteps_sub)
  unfold borderSteps at h hh
  omega

lemma mark_pair (J : Jump (outer X D s) e a p b q) (K : Jump (outer X D s) e x u y v)
    (ha : a ∈ active X D) (hx : x ∈ active X D) (hp : p ∈ B) (hu : u ∈ B)
    (hB : B = active X D ∨ B = innerEnds X D s) (hn : a ≠ x) :
    dist b p = s ∨ dist y u = s := by
  by_contra! h
  have aux {a b p q : Pt} (L : Jump (outer X D s) e a p b q)
      (h₁ : a ∈ active X D) (h₂ : p ∈ B) (h : dist b p ≠ s) :
      (a,p) ∈ jumps (outer X D s) e (active X D) B \
        markedSteps (outer X D s) e s (active X D) B := by
    refine mem_sdiff.mpr ⟨L.mem h₁ h₂,fun k => ?_⟩
    obtain ⟨m,n,H,hm⟩ := (mem_filter.mp k).2
    exact h (by rw [(L.unique H).1];exact hm)
  exact hn (congrArg Prod.fst (card_le_one.mp (G.unmarked J.edge.sign hB)
    _ (aux J ha hp h.1) _ (aux K hx hu h.2)))

lemma has_mark (J : Jump (outer X D s) e a p b q) (ha : a ∈ active X D) :
    dist b p = s ∨ dist a q = s := by
  have hb := G.pin_partner ha J.start.toBase
  rcases mem_union.mp J.edge.right with hp|hp
  · exact G.mark_pair J J.swap ha hb hp (G.pin_partner hp J.finish.toBase)
      (.inl rfl) J.start.ne
  exact G.mark_pair J J.swap ha hb hp (G.inner_mate hp J.finish.toBase).1
    (.inr rfl) J.start.ne

end LowThird
end

-- LowTwoFlights
section
namespace LowDiameter
variable (F : LowDiameter X D s t z a b)
include F

lemma two_steps (J : Jump (outer X D s) e a p b q) (K : Jump (outer X D s) f a x b y)
    (L : LowIsle X D p q) (M : LowIsle X D x y)
    (h : lowApart a b x y) (k : lowApart p q x y) : False := by
  have hf : f = -e := (eq_or_eq_neg_of_sq_eq_sq _ _
    (K.edge.sign.trans J.edge.sign.symm)).resolve_left fun g =>
      k.1 (J.edge.unique (by rw [← g];exact K.edge))
  have R : Jump (outer X D s) e x a y b := by
    subst f
    simpa using K.rev
  have r₁ := F.mark_pair J R F.A.left M.left L.left F.A.left (.inl rfl) h.1
  have r₂ := F.mark_pair J R.swap F.A.left M.right L.left F.A.right (.inl rfl) h.2.1
  have r₃ := F.mark_pair J.swap R F.A.right M.left L.right F.A.left (.inl rfl) h.2.2.1
  have r₄ := F.mark_pair J.swap R.swap F.A.right M.right L.right F.A.right (.inl rfl) h.2.2.2
  have aux (h₁ : dist y a = s) (h₂ : dist x b = s) : False :=
    F.no_next M.hp M.hq M.toBase ((dist_comm ..).trans h₁) ((dist_comm ..).trans h₂)
  exact F.no_next L.hp L.hq L.toBase
    (Classical.byContradiction fun g => aux (r₃.resolve_left g) (r₄.resolve_left g))
    (Classical.byContradiction fun g => aux (r₁.resolve_left g) (r₂.resolve_left g))

lemma two_fronts (H : lowFront X D s a b p q) (U : lowFront X D s a b x y)
    (L : LowIsle X D p q) (M : LowIsle X D x y)
    (h : lowApart a b x y) (k : lowApart p q x y) : False := by
  obtain ⟨_,J|J⟩ := H <;> obtain ⟨_,K|K⟩ := U
  · exact F.two_steps J K L M h k
  · exact F.two_steps J K L M.rev h.flip k.flip
  · exact F.two_steps J K L.rev M h k.swap
  exact F.two_steps J K L.rev M.rev h.flip k.swap.flip

lemma bare_front (h : 2*t^2 < D^2) (hh : hubs X D = ∅)
    (L : LowIsle X D p q) (k : lowApart a b p q) :
    lowFront X D s a b p q := by
  obtain ⟨c,H⟩ := F.front_leaf h F.A (LowThird.bare_tip hh F.A.right) L k
  have B := H.edge F.toTop F.A.left
  obtain rfl := tipsD_unique (LowThird.bare_tip hh F.A.left) F.hb (active_sub B.right)
    F.ab (F.base_pin B)
  exact H

end LowDiameter
end

-- LowNoDiameter
section
namespace LowDiameter
variable (F : LowDiameter X D s t z a b)
include F

lemma no_narrow (h : 2*t^2 < D^2) : False := by
  rcases F.tight_or_bare with G|⟨hh,hj,_⟩
  · exact F.no_tight h G
  obtain ⟨p,q,L,k⟩ := F.other_isle F.A
  obtain ⟨x,y,S,k₁,k₂⟩ := F.untouched hj.ge a p (by norm_num : (1:ℝ)^2=1)
  have M : LowIsle X D x y :=
    ⟨S.toBase,LowThird.bare_tip hh S.left,LowThird.bare_tip hh S.right⟩
  have l : lowApart a b x y := F.A.no_hit S k₁
  exact F.two_fronts (F.bare_front h hh L k) (F.bare_front h hh M l) L M l
    (L.toBase.no_hit S k₂)

lemma impossible : False := by
  have k : dist a b^2 ≤ 2*t^2 := by rw [F.ab];exact le_of_not_gt F.no_narrow
  have hl := ray_acute F.za.ge F.zb.ge k F.tpos
  have ht : dist a b < 2*t :=
    (sq_lt_sq₀ dist_nonneg (by have := F.tpos;positivity)).mp
      (by linarith only [k,sq_pos_of_pos F.tpos])
  obtain ⟨e,he,hs⟩ := dir_of_ne (cone_ne F.za F.zb F.A.ne ht)
  obtain ⟨x,y,H,h⟩ := F.free_side F.two_components F.A he
  have hz := unused_last F.hz
  obtain ⟨h₁,h₂⟩ := F.arc_split (pin_outer F.A.left) (pin_outer F.A.right) (last_X hz) H.hc hs h
  obtain ⟨u,hu,ku,kv⟩ := F.support_long (show MidRay e z a x b from ⟨he,h₁,h₂,hs,hl⟩)
    hz F.ha F.hb (pin_outer H.cV) F.za.ge F.zb.ge (F.unused_le F.hz H.hc)
  exact (F.pair_short F.ha F.hb (outer_X hu) F.ab).elim ku.not_ge kv.not_ge

end LowDiameter

lemma LowThird.neighbors_le (G : LowThird X D s t) (hz : z ∈ unused X D s)
    (ha : a ∈ X) (hb : b ∈ X) (hza : dist z a = t) (hzb : dist z b = t) :
    dist a b ≤ s :=
  G.cap _ ha _ hb fun k => (show LowDiameter X D s t z a b from
    ⟨G,hz,G.pin_base ha hb k,hza,hzb⟩).impossible
end

-- LowChord
section
lemma spoke_turn (ht : 0 < t) (hza : dist z a = t) (hzb : dist z b = t) (hn : a ≠ b)
    (hab : dist a b ≤ t) : turn z a b ≠ 0 :=
  cone_ne hza hzb hn (by linarith only [hab,ht])

lemma spoke_along (ht : 0 < t) (hza : dist z a = t) (hzb : dist z b = t)
    (hab : dist a b ≤ t) : 0 < along z a b :=
  long_along hza hzb (by linarith only [sq_cap hab,sq_pos_of_pos ht])

lemma spoke_chain (ht : 0 < t) (hza : dist z a = t) (hzx : dist z x = t) (hzb : dist z b = t)
    (hax : dist a x ≤ t) (hxb : dist x b ≤ t) (l : Spin e z a x) (r : Spin e z x b) :
    Spin e z a b := by
  have k := spin_dot e z x a x b
  rw [along_last,along_commute z x a] at k
  exact pos_of_mul_pos_left (k ▸ add_pos (mul_pos l (spoke_along ht hzx hzb hxb))
    (mul_pos r (spoke_along ht hza hzx hax))) (sq_nonneg _)

lemma spoke_short (ht : 0 < t) (hza : dist z a = t) (hzx : dist z x = t) (hzb : dist z b = t)
    (hxa : dist x a ≤ t) (hxb : dist x b ≤ t)
    (he : e^2=1) (l : Spin e z x a) (r : Spin e z x b) : dist a b ≤ t := by
  by_contra! k
  have c : turn z a b ≠ 0 := by
    intro h
    have k₂ := along_eq z a b
    have k₃ := coord_dot z a x b
    rw [h,mul_zero,hza,along_commute z a x] at k₃
    have ni : 0 < along z a b := pos_of_mul_pos_right
      (by linarith only [k₃,mul_pos (sq_pos_of_pos ht) (spoke_along ht hzx hzb hxb)] :
        0 < along z x a*along z a b) (spoke_along ht hzx hza hxa).le
    exact cone_ne hza hzb (dist_pos.mp (ht.trans k)) (by
      apply (sq_lt_sq₀ dist_nonneg (by positivity)).mp
      rw [hza,hzb] at k₂
      linarith only [k₂,ni,sq_pos_of_pos ht]) h
  rcases spin_cases he c with i|i
  · exact k.not_ge ((ray_order he l i r (hza.trans hzx.symm)).le.trans hxb)
  exact k.not_ge (((dist_comm ..).trans_lt
    (ray_order he r i l (hzb.trans hzx.symm))).le.trans hxa)
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- LowChordCycle
section
lemma spoke_next (ht : 0 < t) (hza : dist z a = t) (hzx : dist z x = t) (hzb : dist z b = t)
    (hax : dist a x ≤ t) (hxb : dist x b ≤ t) (hnb : x ≠ b) (hab : t < dist a b)
    (he : e^2=1) (l : Spin e z a x) : Spin e z x b :=
  (spin_cases he (spoke_turn ht hzx hzb hnb hxb)).resolve_right fun r =>
    hab.not_ge (spoke_short ht hza hzx hzb ((dist_comm ..).trans_le hax) hxb
      (sign_neg he) l.rev r.rev)

lemma spoke_four (ht : 0 < t) (hza : dist z a = t) (hzx : dist z x = t)
    (hzb : dist z b = t) (hzy : dist z y = t)
    (hax : dist a x ≤ t) (hxb : dist x b ≤ t)
    (hby : dist b y ≤ t) (hya : dist y a ≤ t)
    (k₁ : a ≠ x) (k₂ : x ≠ b) (k₃ : b ≠ y) (k₄ : y ≠ a) (hab : t < dist a b) :
    dist x y ≤ t := by
  by_contra! h
  obtain ⟨e,he,l⟩ := dir_of_ne (spoke_turn ht hza hzx k₁ hax)
  have m := spoke_next ht hza hzx hzb hax hxb k₂ hab he l
  have n := spoke_next ht hzx hzb hzy hxb hby k₃ h he m
  have r := spoke_next ht hzb hzy hza hby hya k₄ (hab.trans_eq (dist_comm ..)) he n
  exact (spoke_chain ht hza hzx hzb hax hxb l m).skew
    (spoke_chain ht hzb hzy hza hby hya n r)

lemma spoke_three (ht : 0 < t) (hzx : dist z x = t) (hza : dist z a = t)
    (hzb : dist z b = t) (hzc : dist z c = t)
    (hxa : dist x a ≤ t) (hxb : dist x b ≤ t) (hxc : dist x c ≤ t)
    (k₁ : x ≠ a) (k₂ : x ≠ b) (k₃ : x ≠ c) :
    dist a b ≤ t ∨ dist a c ≤ t ∨ dist b c ≤ t := by
  by_contra! h
  obtain ⟨e,he,l⟩ := dir_of_ne (spoke_turn ht hzx hza k₁ hxa)
  have g := (dist_comm a x).trans_le hxa
  have r := spoke_next ht hza hzx hzb g hxb k₂ h.1 (sign_neg he) (Spin.rev l)
  have u := spoke_next ht hza hzx hzc g hxc k₃ h.2.1 (sign_neg he) (Spin.rev l)
  exact h.2.2.not_ge (spoke_short ht hzb hzx hzc hxb hxc (sign_neg he) r u)
end

-- LowChordPath
section
lemma spoke_path (ht : 0 < t) (hzx : dist z x = t) (hza : dist z a = t)
    (hzb : dist z b = t) (hzy : dist z y = t)
    (hxa : dist x a = s) (hxb : dist x b = s) (hay : dist a y = s)
    (hab : a ≠ b) (hxy : x ≠ y) (k : dist x y ≤ t)
    (hby : dist b y ≤ s) :
    t < dist b y ∧ dist b y < s := by
  have h₁ := equal_projection hab (ne_of_length hzx ht).symm hxa hxb hza hzb y
  have h₂ := along_eq x z y
  have h₃ := along_eq x a y
  have h₄ := along_eq x b y
  rw [dist_comm x z,hzx] at h₁ h₂
  rw [hzy] at h₂
  rw [hxa,hay] at h₃
  rw [hxb] at h₄
  have he : (s^2-2*t^2)*dist x y^2 = t^2*(s^2-dist b y^2) := by
    linarith only [h₁,congrArg (fun c => s^2*c) h₂,congrArg (fun c => t^2*c) h₃,
      congrArg (fun c => t^2*c) h₄]
  have hp := sq_pos_of_pos (dist_pos.mpr hxy)
  have hh : 0 ≤ s^2-2*t^2 := nonneg_of_mul_nonneg_left
    (he.symm ▸ mul_nonneg (sq_nonneg t) (sub_nonneg.mpr (sq_cap hby))) hp
  have hu := sq_pos_of_pos ht
  constructor
  · by_contra! h
    linarith only [he,mul_le_mul_of_nonneg_left (sq_cap k) hh,
      mul_le_mul_of_nonneg_left (sq_cap h) hu.le,mul_pos hu hu]
  apply hby.lt_of_ne
  intro h
  rw [h,sub_self,mul_zero] at he
  have hq := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hp.ne')
  have h₅ := corner_sq hxy (ne_of_length hza ht).symm ((dist_comm ..).trans hxa)
    hay hzx hzy
  rw [dist_comm a z,hza,hq] at h₅
  linarith only [h₅,mul_le_mul_of_nonneg_right (sq_cap k) hu.le,mul_pos hu hu]
end

-- LowSparse
section
structure LowSparse (X : Finset Pt) (D s t : ℝ) (z : Pt) (C : Finset Pt) : Prop
    extends LowThird X D s t where
  hz : z ∈ unused X D s
  sub : C ⊆ X
  touch : ∀ ⦃x⦄, x ∈ C → dist z x = t
  few : ∀ ⦃a x b⦄, a ∈ C → x ∈ C → b ∈ C → a ≠ x → a ≠ b → x ≠ b →
    dist a x ≤ t → dist a b ≤ t → dist x b ≤ t → False

namespace LowSparse
variable (P : LowSparse X D s t z C)
include P

lemma pair (hx : x ∈ C) (hy : y ∈ C) : dist x y = s ∨ dist x y ≤ t := by
  rcases (P.neighbors_le P.hz (P.sub hx) (P.sub hy) (P.touch hx) (P.touch hy)).eq_or_lt with h|h
  · exact .inl h
  exact .inr (P.cap_t (P.sub hx) (P.sub hy) h)

lemma no_triple (hx : x ∈ C) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : dist x a = s) (hxb : dist x b = s) (hxc : dist x c = s) : False := by
  have h : (shell C x s).card ≤ 2 :=
    circles_bound (ne_of_length (P.touch hx) P.tpos)
      (fun _ k => P.touch (shell_sub k)) (fun _ k => (mem_shell.mp k).2)
  have hu := mem_shell.mpr (show a ∈ C ∧ dist x a = s from ⟨ha,hxa⟩)
  have := card_erase_add_one hu
  exact hbc (card_le_one.mp (show ((shell C x s).erase a).card ≤ 1 by omega)
    _ (mem_erase.mpr ⟨hab.symm,mem_shell.mpr ⟨hb,hxb⟩⟩)
    _ (mem_erase.mpr ⟨hac.symm,mem_shell.mpr ⟨hc,hxc⟩⟩))

lemma far_short (hx : x ∈ C) (ha : a ∈ C) (hb : b ∈ C) (hy : y ∈ C)
    (hab : a ≠ b) (hxy : x ≠ y) (hxa : dist x a = s) (hxb : dist x b = s)
    (k : dist x y ≤ t) : dist y a ≤ t := by
  apply (P.pair hy ha).resolve_left
  intro g
  have h := spoke_path P.tpos (P.touch hx) (P.touch ha) (P.touch hb) (P.touch hy)
    hxa hxb ((dist_comm ..).trans g) hab hxy k
    (P.neighbors_le P.hz (P.sub hb) (P.sub hy) (P.touch hb) (P.touch hy))
  exact h.1.not_ge (P.cap_t (P.sub hb) (P.sub hy) h.2)

lemma short_three (hx : x ∈ C) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (k₁ : x ≠ a) (k₂ : x ≠ b) (k₃ : x ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : dist x a ≤ t) (hxb : dist x b ≤ t) (hxc : dist x c ≤ t) : False := by
  rcases spoke_three P.tpos (P.touch hx) (P.touch ha) (P.touch hb) (P.touch hc)
      hxa hxb hxc k₁ k₂ k₃ with k|k|k
  · exact P.few hx ha hb k₁ k₂ hab hxa hxb k
  · exact P.few hx ha hc k₁ k₃ hac hxa hxc k
  exact P.few hx hb hc k₂ k₃ hbc hxb hxc k

end LowSparse
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- LowSparseFour
section
namespace LowSparse
variable (P : LowSparse X D s t z C)
include P

omit P in
lemma fourth (h : 3 < C.card) (a b c : Pt) : ∃ x ∈ C, x ≠ a ∧ x ≠ b ∧ x ≠ c := by
  have hn : ¬C ⊆ ({a,b,c} : Finset Pt) := fun k =>
    h.not_ge ((card_le_card k).trans ((card_insert_le ..).trans (Nat.succ_le_succ card_le_two)))
  obtain ⟨x,hx,k⟩ := not_subset.mp hn
  simp only [mem_insert,mem_singleton,not_or] at k
  exact ⟨_,hx,k⟩

lemma alone (h : 3 < C.card) (hx : x ∈ C) (ha : a ∈ C) (hb : b ∈ C)
    (hab : a ≠ b) (hxa : dist x a = s) : dist x b ≤ t := by
  apply (P.pair hx hb).resolve_left
  intro hxb
  obtain ⟨y,hy,k₁,k₂,k₃⟩ := fourth h x a b
  have k := (P.pair hx hy).resolve_left
    (P.no_triple hx ha hb hy hab k₂.symm k₃.symm hxa hxb)
  exact P.short_three hy hx ha hb k₁ k₂ k₃ (ne_of_length hxa P.positive)
    (ne_of_length hxb P.positive) hab ((dist_comm ..).trans_le k)
    (P.far_short hx ha hb hy hab k₁.symm hxa hxb k)
    (P.far_short hx hb ha hy hab.symm k₁.symm hxb hxa k)

lemma no_long (h : 3 < C.card) (hx : x ∈ C) (hy : y ∈ C) : dist x y ≤ t := by
  apply (P.pair hx hy).resolve_left
  intro l
  obtain ⟨a,ha,ax,ay,_⟩ := fourth h x y x
  obtain ⟨b,hb,bx,by',ba⟩ := fourth h x y a
  have hxa := P.alone h hx hy ha ay.symm l
  have hxb := P.alone h hx hy hb by'.symm l
  have hya := P.alone h hy hx ha ax.symm ((dist_comm ..).trans l)
  have hyb := P.alone h hy hx hb bx.symm ((dist_comm ..).trans l)
  have k := spoke_four P.tpos (P.touch hx) (P.touch ha) (P.touch hy) (P.touch hb)
    hxa ((dist_comm ..).trans_le hya) hyb ((dist_comm ..).trans_le hxb)
    ax.symm ay by'.symm bx (P.lt.trans_eq l.symm)
  exact P.few hx ha hb ax.symm bx.symm ba.symm hxa hxb k

lemma limit : C.card ≤ 3 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := choose_three (show 2 < C.card by omega)
  exact P.few ha hb hc ab ac bc (P.no_long h ha hb) (P.no_long h ha hc) (P.no_long h hb hc)

end LowSparse
end

-- LowOnlyUnused
section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma residual_slot (hy : y ∈ singleEnd X D s) (hz : z ∈ unused X D s)
    (h : z ∈ lowRest X D s t y) :
    ∃ e a b u v, LowSlot X D s t e a b u v y := by
  obtain ⟨a,ha,hya⟩ := G.single_contact hy
  have va := linked_sub ha
  have yr := last_rest (single_last hy)
  have hay := (dist_comm a y).trans hya
  have hn : ¬LowSeat X D s t a y := by
    intro Z
    obtain ⟨u,U,l⟩ := Z.touch (unused_last hz) (mem_lowRest.mp h).2.1
    exact G.lt.not_ge (l.symm.trans_le (G.unused_le hz (active_sub U.right)))
  obtain ⟨p,P⟩ := G.pins_paired.pair va
  obtain ⟨e,he,k⟩ := dir_of_ne (G.nonzero P yr hay)
  obtain ⟨u,B⟩ := G.pins_paired.tip he va
  have r := (spin_cases he (G.nonzero B.toBase yr hay)).resolve_right
    fun g => hn (G.seat (single_last hy) hya B.toBase P he g k)
  have S : Seam (outer X D s) e a u := (G.seam_outer va).mpr ⟨B,G.tip_at he B.toBase yr hay r⟩
  obtain ⟨b,L⟩ := G.outer_paired.advance he S.left
  obtain ⟨v,J⟩ := S.next_jump G.outer_paired L
  exact ⟨e,a,b,u,v,G,J,single_last hy,va,hya,r⟩

lemma unused_residual (hz : z ∈ unused X D s) (hy : y ∈ lowRest X D s t z) :
    y ∈ unused X D s := by
  apply (last_cases (lowRest_sub hy)).resolve_left
  intro h
  have l := lowRest_rev (unused_last hz) hy
  obtain ⟨e,a,b,u,v,F⟩ := G.residual_slot h hz l
  rcases G.has_mark F.jump F.va with k|k
  · have hv := G.jump_hit F.jump F.va F.rz F.az F.side k
    have hu := (F.opposite_slot hv).marked_hit ((dist_comm ..).trans k) l
    exact G.lt.not_ge (hu.symm.trans_le (G.unused_le hz F.xu))
  exact G.lt.not_ge ((F.marked_hit k l).symm.trans_le (G.unused_le hz F.xv))

lemma residual_size (hz : z ∈ unused X D s) :
    (lowRest X D s t z).card + 1 ≤ (unused X D s).card := by
  have h : lowRest X D s t z ⊆ (unused X D s).erase z := fun _ hy =>
    mem_erase.mpr ⟨(ne_of_length (mem_lowRest.mp hy).2.1 G.tpos).symm,G.unused_residual hz hy⟩
  have := card_le_card h
  have := card_erase_add_one hz
  omega

lemma share_residual (hz : z ∈ unused X D s) :
    lowShare X D s t z + 1 ≤ (unused X D s).card := by
  have h : lowExtreme X D s t z := by
    intro x hx h a ha b hb e M
    have k := G.residual_size (G.unused_residual hz (lowRest_rev hx h))
    have := G.unused_lt
    have := G.three_or_less
    exact M.left.bc (card_le_one.mp (show (lowRest X D s t x).card ≤ 1 by omega)
      _ ha _ h)
  rw [lowShare,if_pos h]
  exact le_trans (Nat.succ_le_succ (min_le_right ..)) (G.residual_size hz)

end LowThird
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- LowFund
section
def lowFund (X : Finset Pt) (D s t : ℝ) (z x : Pt) : Prop :=
  ∃ e p q, LowArc X D s t e z p x q ∧ p ∈ outer X D s ∧ q ∈ outer X D s ∧ dist p q ≤ t

def lowLeft (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  (lowOut X D s t z).filter fun x => ¬lowFund X D s t z x

def lowCovered (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  ((active X D).filter (lowFund X D s t z)).card

lemma lowFund.mid (h : lowFund X D s t z x) : lowMid X D s t z x := by
  obtain ⟨_,_,_,H,_⟩ := h
  exact H.mid

lemma lowFund.cost (h : lowFund X D s t z x) (B : Base (active X D) x a) (he : e^2=1) :
    2 ≤ lowMargin X D s t e x a := by
  obtain ⟨_,_,_,H,hp,hq,k⟩ := h
  exact H.margin_two k B he hp hq

lemma lowFund.apart (B : Base (active X D) x a) (h : lowFund X D s t z x)
    (k : lowFund X D s t y a) : False := by
  obtain ⟨_,_,_,H,_,_,hh⟩ := h
  obtain ⟨_,_,_,K,_,_,hk⟩ := k
  obtain ⟨u,hu,hua⟩ := H.s_mate B
  obtain ⟨v,hv,hvx⟩ := K.s_mate B.flip
  have ha : a ∉ hubs X D := fun i => K.hub_quiet hk i ⟨u,hu,hua⟩
  rcases H.pull_either hh B hv hvx with F|F <;> exact ha F.fan.vu

lemma lowLeft_out : lowLeft X D s t z ⊆ lowOut X D s t z := filter_subset ..

lemma LowThird.on_left (G : LowThird X D s t) (hz : z ∈ unused X D s)
    (ha : a ∈ lowLeft X D s t z) (hx : x ∈ lowLeft X D s t z)
    (hb : b ∈ lowLeft X D s t z) (M : MidRay e z a x b) (hab : dist a b ≤ t) : False := by
  obtain ⟨ha,za,_⟩ := mem_lowOut.mp (lowLeft_out ha)
  obtain ⟨hb,zb,_⟩ := mem_lowOut.mp (lowLeft_out hb)
  obtain ⟨hx',zx,_⟩ := mem_lowOut.mp (lowLeft_out hx)
  exact (mem_filter.mp hx).2 ⟨e,a,b,⟨G,hz,outer_X ha,hx',outer_X hb,za,zx,zb,M⟩,ha,hb,hab⟩

lemma LowThird.left_sparse (G : LowThird X D s t) (hz : z ∈ unused X D s) :
    LowSparse X D s t z (lowLeft X D s t z) := by
  have h {x : Pt} (hx : x ∈ lowLeft X D s t z) : dist z x = t :=
    (mem_lowOut.mp (lowLeft_out hx)).2.1
  refine ⟨G,hz,lowLeft_out.trans (lowOut_sub.trans outer_X),fun _ hx => h hx,?_⟩
  intro a x b ha hx hb ax ab xb k l m
  have sep {a b} (ha : a ∈ lowLeft X D s t z) (hb : b ∈ lowLeft X D s t z)
      (k : dist a b ≤ t) := (spoke_along G.tpos (h ha) (h hb) k).le
  obtain ⟨e,H|H|H⟩ := middle_three (spoke_turn G.tpos (h ha) (h hx) ax k)
    (spoke_turn G.tpos (h ha) (h hb) ab l) (spoke_turn G.tpos (h hx) (h hb) xb m)
    (sep ha hx k) (sep ha hb l) (sep hx hb m)
  · exact G.on_left hz ha hx hb H l
  · exact G.on_left hz hx hb ha H ((dist_comm ..).trans_le k)
  exact G.on_left hz hb ha hx H ((dist_comm ..).trans_le m)

lemma low_uncovered (X : Finset Pt) (D s t : ℝ) (z : Pt) :
    (lowOut X D s t z).card ≤ lowCovered X D s t z + (lowLeft X D s t z).card := by
  have k := card_filter_add_card_filter_not (s:=lowOut X D s t z) (lowFund X D s t z)
  exact k.ge.trans (Nat.add_le_add_right (card_le_card fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).2.mid.pos,(mem_filter.mp h).2⟩) _)
end

-- LowFundSum
section
def lowService (X : Finset Pt) (D s t : ℝ) (x : Pt) :=
  ∑ z ∈ lowOdd X D s t, 2*flagN (lowFund X D s t z x)

lemma lowService_off (h : ¬∃ z ∈ lowOdd X D s t, lowFund X D s t z x) :
    lowService X D s t x = 0 := by
  apply sum_eq_zero
  intro z hz
  rw [flagN_off (show ¬lowFund X D s t z x from fun k => h ⟨_,hz,k⟩),mul_zero]

lemma lowService_bound (B : Base (active X D) x a) (he : e^2=1) :
    lowService X D s t x ≤ lowMargin X D s t e x a := by
  by_cases h : ∃ z ∈ lowOdd X D s t, lowFund X D s t z x
  case neg =>
    rw [lowService_off h]
    exact Nat.zero_le _
  obtain ⟨z,hz,H⟩ := h
  unfold lowService
  rw [sum_eq_single_of_mem z hz,flagN_of H,mul_one]
  · exact H.cost B he
  intro y _ hn
  rw [flagN_off (show ¬lowFund X D s t y x from fun k => hn (k.mid.only H.mid)),mul_zero]

lemma lowServices (G : LowThird X D s t) (B : Base (active X D) x a) (he : e^2=1) :
    lowService X D s t x + lowService X D s t a ≤ lowMargin X D s t e x a := by
  by_cases h : ∃ z ∈ lowOdd X D s t, lowFund X D s t z x
  case neg =>
    rw [lowService_off h,zero_add,lowMargin_swap G e a x]
    exact lowService_bound B.flip he
  obtain ⟨_,_,H⟩ := h
  have k : ¬∃ z ∈ lowOdd X D s t, lowFund X D s t z a := by
    rintro ⟨_,_,K⟩
    exact lowFund.apart B H K
  rw [lowService_off k,add_zero]
  exact lowService_bound B he

lemma lowService_sum (X : Finset Pt) (D s t : ℝ) :
    (∑ x ∈ active X D, lowService X D s t x) =
      ∑ z ∈ lowOdd X D s t, 2*lowCovered X D s t z := by
  unfold lowService
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [← mul_sum,flags_card,lowCovered]

lemma LowThird.short_bill (G : LowThird X D s t) :
    4 + (∑ z ∈ lowOdd X D s t, 2*lowCovered X D s t z) ≤ lowOddBill X D s t := by
  have he : (1:ℝ)^2=1 := by norm_num
  let g := lowService X D s t
  have k : (∑ m ∈ bases (active X D), (g m.1 + g m.2)) ≤
      ∑ m ∈ bases (active X D), lowMargin X D s t 1 m.1 m.2 :=
    sum_le_sum fun _ h => lowServices G (mem_bases.mp h) he
  have u : (∑ m ∈ bases (active X D), g m.2) = ∑ m ∈ bases (active X D), g m.1 :=
    bases_swap (active X D) (fun m => g m.1)
  rw [sum_add_distrib,u] at k
  have h := G.fst_sum g
  rw [← lowService_sum]
  unfold g at h k
  have := G.after_ends he
  omega
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- LowLastCount
section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma at_most_two : (unused X D s).card ≤ 2 := by
  have := G.three_or_less
  have := G.unused_lt
  omega

lemma odd_cap (hz : z ∈ lowOdd X D s t) :
    lowDue X D s t z ≤ 2*lowCovered X D s t z + 3 := by
  have h := G.share_residual (odd_unused hz)
  have k := (G.left_sparse (odd_unused hz)).limit
  have := G.at_most_two
  have := low_uncovered X D s t z
  apply (lowDue_le ..).trans
  rw [lowNeed,flagN_of (odd_unused hz)]
  omega

lemma odd_sum {c : ℕ} (h : ∀ z ∈ lowOdd X D s t,
    lowDue X D s t z ≤ 2*lowCovered X D s t z + c) :
    4 ≤ (lowOdd X D s t).card*c := by
  have k := sum_le_sum h
  rw [sum_add_distrib,sum_const,smul_eq_mul] at k
  have h₁ := G.short_bill
  unfold lowOddBill at h₁
  omega

lemma unused_two : (unused X D s).card = 2 := by
  have := G.odd_sum (c:=3) (fun _ hz => G.odd_cap hz)
  have := card_le_card (show lowOdd X D s t ⊆ unused X D s from odd_unused)
  have := G.at_most_two
  omega

lemma left_three : ∃ z ∈ unused X D s, 3 ≤ (lowLeft X D s t z).card := by
  by_contra! hn
  have h := G.odd_sum (c:=1) (by
    intro z hz
    have := hn z (odd_unused hz)
    have := G.share_residual (odd_unused hz)
    have := G.at_most_two
    have := low_uncovered X D s t z
    apply (lowDue_le ..).trans
    rw [lowNeed,flagN_of (odd_unused hz)]
    omega)
  have := card_le_card (show lowOdd X D s t ⊆ unused X D s from odd_unused)
  have := G.at_most_two
  omega

lemma exactly_three : components X D = 3 := by
  have := G.unused_two
  have := G.unused_lt
  have := G.three_or_less
  omega

lemma no_hubs : hubs X D = ∅ := by
  by_contra! h
  have := G.unused_two
  have := G.isolation (e:=1) (by norm_num)
  have := G.isolated_lt h
  have := G.exactly_three
  omega

lemma saturated : TightLow X D s t :=
  ⟨G,by rw [G.unused_two];exact G.isolated_bound.trans G.three_or_less⟩

lemma six_pins : (active X D).card = 6 := by
  rw [G.bare_size G.no_hubs,G.exactly_three]

end LowThird
end

-- LowTouch
section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma isle_of (B : Base (active X D) a b) : LowIsle X D a b :=
  ⟨B,bare_tip G.no_hubs B.left,bare_tip G.no_hubs B.right⟩

lemma off_isle (B : Base (active X D) a b) (hx : x ∈ X) (h : x ≠ b) :
    dist x a ≤ s :=
  G.cap _ hx _ (active_sub B.left) fun k =>
    h (tipsD_unique (G.isle_of B).hp hx (active_sub B.right)
      ((dist_comm ..).trans k) (G.base_pin B))

lemma triangle_touch (B : Base (active X D) a b)
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (E : Equi x y z s) :
    (x = a ∨ x = b) ∨ (y = a ∨ y = b) ∨ (z = a ∨ z = b) := by
  by_contra! hn
  have h := triangle_diameter E (G.off_isle B hx hn.1.2)
    (G.off_isle B hy hn.2.1.2) (G.off_isle B hz hn.2.2.2)
    (G.off_isle B.flip hx hn.1.1) (G.off_isle B.flip hy hn.2.1.1)
    (G.off_isle B.flip hz hn.2.2.1)
  exact G.gap.not_ge ((G.base_pin B).symm.trans_le h)

lemma missing_front (B : Base (active X D) a b) (hn : ¬lowFront X D s a b p q) :
    ¬∃ c, lowFront X D s a c p q := by
  rintro ⟨c,F⟩
  have K := F.edge G.toTop B.left
  obtain rfl : c = b := tipsD_unique (G.isle_of B).hp (active_sub K.right)
    (active_sub B.right) (G.base_pin K) (G.base_pin B)
  exact hn F

end LowThird
end

-- LowComplete
section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma full_jump (B : Base (active X D) a b) (L : LowIsle X D p q)
    (k : lowApart a b p q) : lowFront X D s a b p q := by
  by_contra hn
  have hl := G.missing_front B hn
  have hr := G.missing_front B.flip (p:=p) (q:=q) fun F => hn F.swap
  have hw : D^2 ≤ 2*t^2 :=
    le_of_not_gt fun h => hl (G.front_leaf h B (G.isle_of B).hq L k)
  have ht : LowTriangle X s := by
    by_contra h
    exact (show LowWide X D s t from ⟨G,hw,h⟩).impossible
  obtain ⟨x,hx,y,hy,z,hz,E⟩ := ht
  have sep : ∀ {u v : Pt}, (u = a ∨ u = b) → (v = p ∨ v = q) → u ≠ v ∧ dist u v ≠ s := by
    rintro u v (rfl|rfl) (rfl|rfl)
    · exact ⟨k.1,fun h => hl (G.isle_jump L B.left h)⟩
    · exact ⟨k.2.1,fun h => let ⟨c,F⟩ := G.isle_jump L.rev B.left h; hl ⟨c,F.flip⟩⟩
    · exact ⟨k.2.2.1,fun h => hr (G.isle_jump L B.right h)⟩
    exact ⟨k.2.2.2,fun h => let ⟨c,F⟩ := G.isle_jump L.rev B.right h; hr ⟨c,F.flip⟩⟩
  rcases G.triangle_touch B hx hy hz E with h|h|h <;>
    rcases G.triangle_touch L.toBase hx hy hz E with g|g|g
  · exact (sep h g).1 rfl
  · exact (sep h g).2 E.ab
  · exact (sep h g).2 E.ac
  · exact (sep h g).2 ((dist_comm ..).trans E.ab)
  · exact (sep h g).1 rfl
  · exact (sep h g).2 E.bc
  · exact (sep h g).2 ((dist_comm ..).trans E.ac)
  · exact (sep h g).2 ((dist_comm ..).trans E.bc)
  exact (sep h g).1 rfl

end LowThird
end

-- LowOuterSix
section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma other_mark (B : Base (active X D) a b) (L : LowIsle X D x y)
    (k : lowApart a b x y) :
    ∃ w ∈ shell (outer X D s) b s, w ∈ active X D ∧ (w = x ∨ w = y) := by
  obtain ⟨_,J|J⟩ := G.full_jump B L k
  · exact ⟨x,mem_shell.mpr ⟨J.edge.right,G.saturated.marked J B.left⟩,L.left,.inl rfl⟩
  exact ⟨y,mem_shell.mpr ⟨J.edge.right,G.saturated.marked J B.left⟩,L.right,.inr rfl⟩

lemma no_inner : Dry X D s := by
  by_contra hr
  obtain ⟨a,p,b,q,J,ha,hp⟩ := G.wet_jump hr
  have B := (G.base_outer ha).mp J.start.toBase
  obtain ⟨x,y,L,k⟩ := G.other_isle B
  obtain ⟨u,v,S,k₁,k₂⟩ := G.untouched G.exactly_three.ge a x (by norm_num : (1:ℝ)^2=1)
  have h : lowApart x y u v := L.toBase.no_hit S k₂
  obtain ⟨c,hc,hc',hc''⟩ := G.other_mark B L k
  obtain ⟨d,hd,hd',hd''⟩ := G.other_mark B (G.isle_of S.toBase) (B.no_hit S k₁)
  have h₁ := G.outer_s B.right
  have h₂ := card_erase_add_one (show p ∈ shell (outer X D s) b s from
    mem_shell.mpr ⟨J.edge.right,G.saturated.marked J ha⟩)
  have he : c = d := card_le_one.mp
    (show ((shell (outer X D s) b s).erase p).card ≤ 1 by omega)
    _ (mem_erase.mpr ⟨active_ne_inner hc' hp,hc⟩)
    _ (mem_erase.mpr ⟨active_ne_inner hd' hp,hd⟩)
  rcases hc'' with rfl|rfl <;> rcases hd'' with rfl|rfl
  · exact h.1 he
  · exact h.2.1 he
  · exact h.2.2.1 he
  exact h.2.2.2 he

lemma outer_pins : outer X D s = active X D := by
  rw [outer,G.no_inner.empty_inner,union_empty]

end LowThird
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

variable {g : ℝ}
-- LowSixOrder
section
lemma Jump.no_three (J : Jump C e x y a b) (K : Jump C f x w a c)
    (L : Jump C g y w b c) : False := by
  have h := J.edge.side K.edge.right K.edge.ne L.edge.ne
  have h₂ := K.edge.side J.edge.right J.edge.ne L.edge.ne.symm
  have h₃ := L.edge.side J.edge.left J.edge.ne.symm K.edge.ne.symm
  obtain rfl := h.rot.sign_eq h₃ J.edge.sign L.edge.sign
  obtain rfl := h.rev.sign_eq h₂ (sign_neg J.edge.sign) K.edge.sign
  exact (J.edge.over L.edge J.start.right J.start.ne K.front.bc J.front.bc).skew
    (spin_neg.mp K.front)

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma separate (B : Base (active X D) x a) (K : Base (active X D) y b)
    (h : x ≠ y) (hxy : dist x y ≤ s) : lowApart x a y b := by
  refine ⟨h,?_,?_,?_⟩
  · rintro rfl
    exact G.gap.not_ge ((G.base_pin K.flip).symm.trans_le hxy)
  · rintro rfl
    exact G.gap.not_ge ((G.base_pin B).symm.trans_le hxy)
  rintro rfl
  exact h (tipsD_unique (G.isle_of B).hq (active_sub B.left) (active_sub K.left)
    (G.base_pin B.flip) (G.base_pin K.flip))

lemma parallel_marks (B : Base (active X D) x a) (K : Base (active X D) y b)
    (J : Jump (outer X D s) e x y a b) : PairedGap D s x y a b :=
  ⟨G.positive,G.gap,J.edge.ne,G.base_pin B,G.base_pin K,
    G.saturated.marked J.swap B.right,(dist_comm ..).trans (G.saturated.marked J B.left),
    G.off_isle K (active_sub B.left) J.back.ac,
    G.off_isle K.flip (active_sub B.right) J.front.bc.symm⟩

end LowThird
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- LowSixMetric
section
lemma Equi.low_sum (E : Equi a b c s) (z : Pt) :
    s^2 ≤ dist z a^2 + dist z b^2 + dist z c^2 := by
  have h := E.coordinates z
  rw [dist_comm a z,dist_comm b z,dist_comm c z] at h
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos E.pos)
  rw [← h]
  unfold quad
  linarith only [sq_nonneg (dist z a^2-dist z b^2),sq_nonneg (dist z b^2-dist z c^2),
    sq_nonneg (dist z c^2-dist z a^2)]

lemma Equi.low_radius (E : Equi x y w s)
    (hx : dist z x = t) (hy : dist z y = t) (hw : dist z w = t) : 3*t^2 = s^2 := by
  have h := E.coordinates z
  rw [dist_comm x z,dist_comm y z,dist_comm w z,hx,hy,hw] at h
  apply mul_left_cancel₀ (sq_pos_of_pos E.pos).ne'
  unfold quad at h
  linarith only [h]

lemma Equi.low_mirror (E : Equi x y c s) (F : Equi a b w s)
    (hx : dist z x = t) (hy : dist z y = t) (hw : dist z w = t)
    (ha : dist z a = dist z c) (hb : dist z b = dist z c) : dist z a ^ 2 = t^2 := by
  have h := E.coordinates z
  have k := F.coordinates z
  rw [dist_comm x z,dist_comm y z,dist_comm c z,hx,hy] at h
  rw [dist_comm a z,dist_comm b z,dist_comm w z,ha,hb,hw] at k
  rw [ha]
  apply mul_left_cancel₀ (sq_pos_of_pos E.pos).ne'
  unfold quad at h k
  linarith only [h,k]

lemma LowThird.mate_strict (G : LowThird X D s t) (hz : z ∈ unused X D s)
    (B : Base (active X D) x a) (hx : dist z x = t) : dist z a ^ 2 < t^2 := by
  apply (sq_lt_sq₀ dist_nonneg G.tpos.le).mpr
  apply lt_of_le_of_ne (G.unused_le hz (active_sub B.right))
  exact fun h => G.gap.not_ge ((G.base_pin B).symm.trans_le
    (G.neighbors_le hz (active_sub B.left) (active_sub B.right) hx h))
end

-- LowSixMarks
section
namespace LowThird
variable (G : LowThird X D s t)
include G

variable {g : ℝ}

lemma equal_three (hz : z ∈ unused X D s)
    (B : Base (active X D) x a) (K : Base (active X D) y b) (L : Base (active X D) w c)
    (hx : dist z x = t) (hy : dist z y = t) (hw : dist z w = t)
    (J : Jump (outer X D s) e x b a y) (M : Jump (outer X D s) f x c a w)
    (N : Jump (outer X D s) g y c b w) : False := by
  have T := G.saturated
  have E : Equi x y w s :=
    ⟨G.positive,T.marked J.swap B.right,T.marked M.swap B.right,T.marked N.swap K.right⟩
  have F : Equi a b c s :=
    ⟨G.positive,T.marked J B.left,T.marked M B.left,T.marked N K.left⟩
  linarith only [E.low_radius hx hy hw,F.low_sum z,G.mate_strict hz B hx,
    G.mate_strict hz K hy,G.mate_strict hz L hw]

lemma equal_one (hz : z ∈ unused X D s)
    (B : Base (active X D) x a) (K : Base (active X D) y b) (L : Base (active X D) w c)
    (hx : dist z x = t) (hy : dist z y = t) (hw : dist z w = t)
    (J : Jump (outer X D s) e x b a y) (M : Jump (outer X D s) f x w a c)
    (N : Jump (outer X D s) g y w b c) : False := by
  have T := G.saturated
  have E : Equi x y c s :=
    ⟨G.positive,T.marked J.swap B.right,T.marked M.swap B.right,T.marked N.swap K.right⟩
  have F : Equi a b w s :=
    ⟨G.positive,T.marked J B.left,T.marked M B.left,T.marked N K.left⟩
  have ha := (G.parallel_marks B L M).equal_axis (hx.trans hw.symm)
  have hb := (G.parallel_marks K L N).equal_axis (hy.trans hw.symm)
  exact (G.mate_strict hz B hx).ne (E.low_mirror F hx hy hw ha hb)

end LowThird
end

-- LowSixEnd
section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma left_base (h : x ∈ lowLeft X D s t z) :
    dist z x = t ∧ ∃ a, Base (active X D) x a := by
  obtain ⟨hx,hzx,_⟩ := mem_lowOut.mp (lowLeft_out h)
  rw [G.outer_pins] at hx
  exact ⟨hzx,G.pins_paired.pair hx⟩

lemma impossible : False := by
  obtain ⟨z,hz,hs⟩ := G.left_three
  obtain ⟨x,hx,y,hy,w,hw,hxy,hxw,hyw⟩ := choose_three hs
  obtain ⟨rx,a,B⟩ := G.left_base hx
  obtain ⟨ry,b,K⟩ := G.left_base hy
  obtain ⟨rw',c,L⟩ := G.left_base hw
  have xx := active_sub B.left
  have yy := active_sub K.left
  have ww := active_sub L.left
  have H := G.full_jump B (G.isle_of K)
    (G.separate B K hxy (G.neighbors_le hz xx yy rx ry))
  have P := G.full_jump B (G.isle_of L)
    (G.separate B L hxw (G.neighbors_le hz xx ww rx rw'))
  have Q := G.full_jump K (G.isle_of L)
    (G.separate K L hyw (G.neighbors_le hz yy ww ry rw'))
  rcases H with ⟨e,J|J⟩ <;> rcases P with ⟨f,M|M⟩ <;> rcases Q with ⟨g,N|N⟩
  · exact J.no_three M N
  · exact G.equal_one hz K L B ry rw' rx N J.rev M.rev
  · exact G.equal_one hz B L K rx rw' ry M J N.rev
  · exact J.no_three M N
  · exact G.equal_one hz B K L rx ry rw' J M N
  · exact J.no_three M N.swap
  · exact J.no_three M N.swap
  exact G.equal_three hz B K L rx ry rw' J M N

end LowThird
end
end

-- Conclusion
section
/-- The first question of Erdős problem 132. Every finite set of at least five
    points in the Euclidean plane determines at least two different distances,
    each attained by at least one and at most as many unordered pairs as there
    are points. -/
theorem erdos132_first :
    ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ A.card →
      2 ≤ (OMA.S_erdos_132.rareDistances A).card :=
  first_of_no_low fun _ _ _ _ G => G.impossible
end

end

end Erdos132.First
