module

public import Erdos132.Finite.S07ArcForest

@[expose] public section

/-! ## Part I. All finite sets of cardinality at least five -/
namespace Erdos132.First

open Finset Matematyka.Erdos132
open scoped Classical

noncomputable section

-- Hepta
section
structure Hepta (X C : Finset Pt) (D s : ℝ) (f : ℕ → Pt) : Prop extends Wheel X C D s where
  seven_eq : C.card = 7
  vertex : ∀ i, f i ∈ C
  edge : ∀ i, dist (f i) (f (i+1)) = D
  left : ∀ i, 0 < turn (f i) (f (i+1)) (f (i+2))
  period : ∀ i, f (i+7) = f i
  inj : ∀ i j, i < j → j < i+7 → f i ≠ f j

variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℕ → Pt} {α β γ η : ℝ} {i j k : ℕ}
open Real

lemma Wheel.hepta (G : Wheel X C D s) (hm : C.card = 7) (ha : a ∈ C) :
    ∃ f, Hepta X C D s f ∧ f 0 = a := by
  obtain ⟨p,W,hp⟩ := G.held_core.walk G.two_vertices ha
  have h (i) : p (i+7) = p i := by rw [← hm];exact W.period i
  refine ⟨fun i => p (i*3),⟨G,hm,fun _ => W.mem _,?_,?_,?_,?_⟩,hp⟩
  · intro i
    have ht := G.step_D W (i*3)
    rwa [show (i+1)*3=i*3+C.card/2 by omega]
  · intro i
    exact W.order (by omega) (by omega) (by omega)
  · intro i
    rw [show (i+7)*3=i*3+7+7+7 by omega,h,h,h]
  intro i j hij hj
  by_cases h₁ : j*3 < i*3+7
  · exact (W.step (by omega) (by omega)).1
  by_cases h₂ : j*3 < i*3+14
  · rw [← h (i*3)]
    exact (W.step (by omega) (by omega)).1
  rw [← h (i*3),← h (i*3+7)]
  exact (W.step (by omega) (by omega)).1

namespace Hepta
variable (A : Hepta X C D s f)
include A

lemma shift (n : ℕ) : Hepta X C D s (fun i => f (n+i)) := by
  refine ⟨A.toWheel,A.seven_eq,fun _ => A.vertex _,?_,?_,?_,?_⟩
  · intro i;rw [← add_assoc];exact A.edge _
  · intro i;rw [← add_assoc,← add_assoc];exact A.left _
  · intro i;rw [← add_assoc];exact A.period _
  intro i j hi hj;exact A.inj _ _ (by omega) (by omega)

lemma spoke (i : ℕ) : Spoke X C D s (f (i+1)) (f (i+2)) (f i) :=
  ⟨A.toWheel,A.vertex _,A.vertex _,A.vertex _,(A.inj i (i+2) (by omega) (by omega)).symm,
    A.edge (i+1),(dist_comm _ _).trans (A.edge i)⟩

lemma injOn : Set.InjOn f ↑(range 7) := by
  intro i hi j hj h
  have := mem_range.mp hi
  have := mem_range.mp hj
  rcases lt_trichotomy i j with h'|h'|h'
  · exact (A.inj _ _ h' (by omega) h).elim
  · exact h'
  exact (A.inj _ _ h' (by omega) h.symm).elim

lemma image : (range 7).image f = C := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨_,_,rfl⟩ := mem_image.mp hx
    exact A.vertex _
  rw [card_image_of_injOn A.injOn,card_range,A.seven_eq]

lemma sum :
    opening C D (f 0)+opening C D (f 1)+opening C D (f 2)+opening C D (f 3)+
    opening C D (f 4)+opening C D (f 5)+opening C D (f 6) = π := by
  have hh := A.angle_sum
  have he := sum_image (f:=opening C D) A.injOn
  rw [A.image,hh] at he
  simpa [sum_range_succ] using he.symm

end Hepta
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℕ → Pt} {α β γ η : ℝ} {i j k : ℕ}
open Real
-- SevenPair
section
namespace Hepta
variable (A : Hepta X C D s f)
include A

lemma couple {S : Finset Pt} (h : f 0 ∈ S) (hh : f j ∈ S) (hj : 1 ≤ j) (he : j ≤ 6) :
    ∃ g, Hepta X C D s g ∧ g 2 ∈ S ∧ (g 3 ∈ S ∨ g 4 ∈ S ∨ g 5 ∈ S) := by
  by_cases h' : j ≤ 3
  · refine ⟨_,A.shift 5,by change f (0+7) ∈ S; rwa [A.period],?_⟩
    change f (1+7) ∈ S ∨ f (2+7) ∈ S ∨ f (3+7) ∈ S
    rw [A.period,A.period,A.period]
    interval_cases j <;> tauto
  refine ⟨_,A.shift (j-2),?_,?_⟩
  · rwa [show j-2+2=j by omega]
  have hm : f (0+7) ∈ S := by rwa [A.period]
  change f (j-2+3) ∈ S ∨ f (j-2+4) ∈ S ∨ f (j-2+5) ∈ S
  rcases (show j-2+3=0+7 ∨ j-2+4=0+7 ∨ j-2+5=0+7 by omega) with e|e|e
  · exact Or.inl (e.symm ▸ hm)
  · exact Or.inr (Or.inl (e.symm ▸ hm))
  exact Or.inr (Or.inr (e.symm ▸ hm))

lemma consecutives (i : ℕ) :
    ∃ r, 0 ≤ r ∧ r ≤ s ∧
      D^2*deficit (opening C D (f (i+1))) (opening C D (f (i+2))) = D^2-r^2 ∧
      (∀ t, Third X D s t → r < s → r ≤ t) := by
  have F := A.spoke i
  have J := (A.spoke (i+1)).rev
  exact ⟨_,dist_nonneg,F.diagonal J,F.deficit_eq J,fun _ H => H.cap_t F.xc J.xc⟩

end Hepta
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℕ → Pt} {α β γ η : ℝ} {i j k : ℕ}
open Real

namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma couple : ∃ f, Hepta X C D s f ∧ f 2 ∈ fullArcs X C D s t ∧
    (f 3 ∈ fullArcs X C D s t ∨ f 4 ∈ fullArcs X C D s t ∨ f 5 ∈ fullArcs X C D s t) := by
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp (P.full_two P.H)
  obtain ⟨f,A,rfl⟩ := P.hepta P.seven_eq (full_sub ha)
  have he : b ∈ (range 7).image f := by rw [A.image];exact full_sub hb
  obtain ⟨j,hj,rfl⟩ := mem_image.mp he
  have hj' := mem_range.mp hj
  exact A.couple ha hb (by by_contra! hh;rw [show j=0 by omega] at hn;exact hn rfl) (by omega)

lemma at_full (A : Hepta X C D s f) (hh : f (i+1) ∈ fullArcs X C D s t) :
    opening C D (f i) = α ∧ opening C D (f (i+1)) = β ∧ opening C D (f (i+2)) = α :=
  ⟨P.endAngle _ ((A.spoke i).rev.end_mem hh),P.centerAngle _ hh,P.endAngle _ ((A.spoke i).end_mem hh)⟩

lemma no_six (A : Hepta X C D s f)
    (h₁ : opening C D (f 1) = α) (h₂ : opening C D (f 2) = α) (h₃ : opening C D (f 3) = α)
    (h₄ : opening C D (f 4) = α) (h₅ : opening C D (f 5) = α) (h₆ : opening C D (f 6) = α) :
    False := by
  have he (x) (hx : x ∈ C) (hn : x ≠ f 0) : opening C D x = α := by
    rw [← A.image] at hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := mem_range.mp hi
    interval_cases i
    · exact (hn rfl).elim
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
    exact h₆
  exact P.not_regular (fun x hx => by
    by_cases hn : x = f 0
    · subst x;exact P.last_angle (A.vertex _) P.left.1 P.left.2 he
    exact he x hx hn)

end Pattern
end

-- EdgeRow
section
def edgeDot (f : ℕ → Pt) (p q : Pt) (i : ℕ) :=
  along p q (f (i+1)) - along p q (f i)

def edgeTurn (f : ℕ → Pt) (p q : Pt) (i : ℕ) :=
  turn p q (f (i+1)) - turn p q (f i)

lemma edgeDot_comm (f : ℕ → Pt) (i j : ℕ) :
    edgeDot f (f i) (f (i+1)) j = edgeDot f (f j) (f (j+1)) i := by
  rw [edgeDot,edgeDot,← dot_difference,← dot_difference,real_inner_comm]

lemma edgeDot_self (f : ℕ → Pt) (i : ℕ) :
    edgeDot f (f i) (f (i+1)) i = dist (f i) (f (i+1))^2 := by
  rw [edgeDot,← dot_difference,real_inner_self_eq_norm_sq,← dist_eq_norm,dist_comm]

lemma edgeTurn_self (f : ℕ → Pt) (i : ℕ) :
    edgeTurn f (f i) (f (i+1)) i = 0 := by
  simp only [edgeTurn,turn,det2,PiLp.sub_apply]
  ring

lemma Spoke.turn_error (F : Spoke X C D s a b c)
    (h : 0 < turn a b c) (ha : opening C D a = α) (p q : Pt) :
    turn p q c-turn p q a = cos α*(turn p q b-turn p q a)+sin α*(along p q b-along p q a) := by
  have h₁ := bend_cos a b c
  have h₂ := bend_sin h.le
  rw [← F.angle,ha,F.ab,F.ac,← pow_two] at h₁ h₂
  have he : dist a b^2*(turn p q c-turn p q a) =
      along a b c*(turn p q b-turn p q a)+turn a b c*(along p q b-along p q a) := by
    simp only [dist_sq_pt,along,inner_pt,turn,det2,PiLp.sub_apply]
    ring
  rw [F.ab,← h₁,← h₂] at he
  apply mul_left_cancel₀ (sq_pos_of_pos F.pos).ne'
  linarith only [he]

namespace Hepta
variable (A : Hepta X C D s f)
include A

lemma rotate (i : ℕ) (h : opening C D (f (i+1)) = α) (p q : Pt) :
    edgeDot f p q i = -cos α*edgeDot f p q (i+1)+sin α*edgeTurn f p q (i+1) ∧
    edgeTurn f p q i = -sin α*edgeDot f p q (i+1)-cos α*edgeTurn f p q (i+1) := by
  have h₁ := (A.spoke i).angle_error (next_turn (A.left i)) h p q
  have h₂ := (A.spoke i).turn_error (next_turn (A.left i)) h p q
  unfold angleError at h₁
  unfold edgeDot edgeTurn
  constructor <;> linarith only [h₁,h₂]

lemma double_turn (i : ℕ) (h : opening C D (f (i+1)) = α)
    (hh : opening C D (f (i+2)) = β) (p q : Pt) :
    edgeDot f p q i = cos (α+β)*edgeDot f p q (i+2)-sin (α+β)*edgeTurn f p q (i+2) ∧
    edgeTurn f p q i = sin (α+β)*edgeDot f p q (i+2)+cos (α+β)*edgeTurn f p q (i+2) := by
  obtain ⟨h₁,h₂⟩ := A.rotate i h p q
  obtain ⟨h₃,h₄⟩ := A.rotate (i+1) hh p q
  rw [h₁,h₂,h₃,h₄,sin_add,cos_add]
  constructor <;> ring

lemma advance_two (i : ℕ) (h : opening C D (f (i+1)) = α)
    (hh : opening C D (f (i+2)) = β) (p q : Pt) :
    edgeDot f p q (i+2) = cos (α+β)*edgeDot f p q i+sin (α+β)*edgeTurn f p q i := by
  obtain ⟨h₁,h₂⟩ := A.double_turn i h hh p q
  rw [h₁,h₂]
  linarith only [congrArg (fun z => z*edgeDot f p q (i+2)) (sin_sq_add_cos_sq (α+β))]

end Hepta
end

-- Alternating
section
lemma proportional_length (hg : 0 ≤ γ)
    (h : ∀ p q, along p q b-along p q a = γ*(along p q d-along p q c)) :
    dist a b = γ*dist c d := by
  have he := h a b
  have hf := h c d
  rw [← dot_difference,← dot_difference,real_inner_self_eq_norm_sq,
    ← dist_eq_norm,dist_comm b a] at he
  rw [← dot_difference,← dot_difference,real_inner_self_eq_norm_sq,
    ← dist_eq_norm,dist_comm d c,real_inner_comm] at hf
  rw [hf] at he
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg hg dist_nonneg)).mp (by
    rw [mul_pow];linarith only [he])

namespace Hepta
variable (A : Hepta X C D s f)
include A

lemma opposite_sum (i : ℕ) (p q : Pt) (h₁ : opening C D (f (i+1)) = α)
    (h₂ : opening C D (f (i+2)) = β) (h₃ : opening C D (f (i+3)) = α)
    (h₄ : opening C D (f (i+4)) = β) :
    edgeDot f p q i + edgeDot f p q (i+4) = 2*cos (α+β)*edgeDot f p q (i+2) := by
  have he := (A.double_turn i h₁ h₂ p q).1
  have hf := A.advance_two (i+2) h₃ h₄ p q
  linarith only [he,hf]

lemma alternating (h₁ : opening C D (f 1) = α) (h₂ : opening C D (f 2) = β)
    (h₃ : opening C D (f 3) = α) (h₄ : opening C D (f 4) = β)
    (h₅ : opening C D (f 5) = α) (hs : α+β < π/2) :
    2*sin (α/2)*(1+2*cos (α+β)) = 1 := by
  have hx := (A.spoke 0).angle_pos
  have hy := (A.spoke 1).angle_pos
  have hp : 0 < cos (α+β) :=
    cos_pos_of_mem_Ioo ⟨by linarith only [hx.trans_eq h₁,hy.trans_eq h₂,pi_pos],hs⟩
  have h : dist (f 0) (f 6) = (1+2*cos (α+β))*dist (f 2) (f 4) := by
    refine proportional_length (by positivity) fun p q => ?_
    have he := A.opposite_sum 0 p q h₁ h₂ h₃ h₄
    have hf := A.opposite_sum 1 p q h₂ h₃ h₄ h₅
    rw [add_comm β α] at hf
    unfold edgeDot at he hf
    linarith only [he,hf]
  have he := A.edge 6
  rw [dist_comm] at he
  change dist (f (0+7)) (f 6) = D at he
  rw [A.period] at he
  have hf := (A.spoke 2).chord_eq
  change dist (f 4) (f 2) = fanChord D (opening C D (f 3)) at hf
  rw [h₃,fanChord] at hf
  rw [he,dist_comm (f 2) (f 4),hf] at h
  apply mul_left_cancel₀ A.pos.ne'
  linarith only [h]

end Hepta
end

-- SevenClosure
section
namespace Hepta
variable (A : Hepta X C D s f)
include A

lemma dot₁ (i : ℕ) (ha : opening C D (f (i+1)) = α) :
    edgeDot f (f (i+1)) (f (i+2)) i = -cos α*D^2 := by
  rw [(A.rotate i ha _ _).1,edgeDot_self,A.edge,edgeTurn_self,mul_zero,add_zero]

lemma dot₂ (i : ℕ) (ha : opening C D (f (i+1)) = α) (hb : opening C D (f (i+2)) = β) :
    edgeDot f (f (i+2)) (f (i+3)) i = cos (α+β)*D^2 := by
  rw [(A.double_turn i ha hb _ _).1,edgeDot_self,A.edge,edgeTurn_self,mul_zero,sub_zero]

lemma dot₃ (i : ℕ) (ha : opening C D (f (i+1)) = α) (hb : opening C D (f (i+2)) = β)
    (hc : opening C D (f (i+3)) = γ) :
    edgeDot f (f (i+3)) (f (i+4)) i = -cos (α+β+γ)*D^2 := by
  obtain ⟨h₁,h₂⟩ := A.rotate (i+2) hc (f (i+3)) (f (i+4))
  rw [(A.double_turn i ha hb _ _).1,h₁,h₂,edgeDot_self,A.edge,edgeTurn_self]
  rw [cos_add (α+β) γ]
  ring

lemma symmetric (h₁ : opening C D (f 1) = α) (h₂ : opening C D (f 2) = β)
    (h₃ : opening C D (f 3) = α) (h₄ : opening C D (f 4) = α)
    (h₅ : opening C D (f 5) = β) (h₆ : opening C D (f 6) = α) :
    2*cos (2*α+β)-2*cos (α+β)+2*cos α-1 = 0 := by
  have e₀ := A.dot₃ 0 h₁ h₂ h₃
  have e₁ := A.dot₂ 1 h₂ h₃
  have e₂ := A.dot₁ 2 h₃
  have e₃ := edgeDot_self f 3
  rw [A.edge] at e₃
  have e₄ := (edgeDot_comm f 3 4).trans (A.dot₁ 3 h₄)
  have e₅ := (edgeDot_comm f 3 5).trans (A.dot₂ 3 h₄ h₅)
  have e₆ := (edgeDot_comm f 3 6).trans (A.dot₃ 3 h₄ h₅ h₆)
  unfold edgeDot at e₀ e₁ e₂ e₃ e₄ e₅ e₆
  have hf : f 7 = f 0 := A.period 0
  rw [hf] at e₆
  rw [add_comm β α] at e₁
  rw [show 2*α+β=α+β+α by ring]
  apply mul_right_cancel₀ (sq_pos_of_pos A.pos).ne'
  linarith only [e₀,e₁,e₂,e₃,e₄,e₅,e₆]

lemma four_equal (h₁ : opening C D (f 1) = α) (h₂ : opening C D (f 2) = α)
    (h₃ : opening C D (f 3) = α) (h₄ : opening C D (f 4) = α) :
    1-2*cos α+2*cos (α+α) ≤ opening C D (f 6) := by
  have e₀ := A.dot₂ 0 h₁ h₂
  have e₁ := A.dot₁ 1 h₂
  have e₂ := edgeDot_self f 2
  rw [A.edge] at e₂
  have e₃ := (edgeDot_comm f 2 3).trans (A.dot₁ 2 h₃)
  have e₄ := (edgeDot_comm f 2 4).trans (A.dot₂ 2 h₃ h₄)
  unfold edgeDot at e₀ e₁ e₂ e₃ e₄
  have h := dot_bound (f 3-f 2) (f 0) (f 5)
  rw [dot_difference,← dist_eq_norm,dist_comm (f 3),A.edge] at h
  have hf := (A.spoke 5).chord_eq
  change dist (f 7) (f 5) = fanChord D (opening C D (f 6)) at hf
  rw [show f 7 = f 0 from A.period 0,fanChord] at hf
  rw [hf] at h
  have hl := sin_le (show 0 ≤ opening C D (f 6)/2 by linarith only [(A.angle_bound (A.vertex 6)).1])
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos A.pos)
  linarith only [e₀,e₁,e₂,e₃,e₄,h,mul_le_mul_of_nonneg_left hl (sq_nonneg D)]

end Hepta
end

-- SevenGap
section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma angle_test (ha : a ∈ C) (hb : b ∈ C) (hab : dist a b = D)
    (he : opening C D a = α) : β ≤ opening C D b ∧
      (opening C D b ≠ β → D^2-t^2 ≤ D^2*deficit α (opening C D b)) := by
  obtain ⟨_,F⟩ := P.other ha hb hab
  obtain ⟨_,J⟩ := F.advance
  have hh := F.deficit_eq J
  rw [he] at hh
  constructor
  · by_contra! hl
    have hm := deficit_strict P.left.1 P.left.2.le J.angle_pos.le P.right.2.le hl
    linarith only [hh,sq_cap (F.diagonal J),P.relation,mul_lt_mul_of_pos_left hm (sq_pos_of_pos P.pos)]
  intro h
  have hn : dist _ _ < s := lt_of_le_of_ne (F.diagonal J) (by
    intro h₁
    rw [h₁,← P.relation] at hh
    have hd := mul_left_cancel₀ (sq_pos_of_pos P.pos).ne' hh
    rcases lt_or_gt_of_ne h with hl|hl
    · exact (deficit_strict P.left.1 P.left.2.le J.angle_pos.le P.right.2.le hl).ne hd
    exact (deficit_strict P.left.1 P.left.2.le P.right.1.le J.narrow.le hl).ne hd.symm)
  rw [hh]
  exact sub_le_sub_left (sq_cap (P.H.cap_t F.xc J.xc hn)) _

lemma no_five (A : Hepta X C D s f) (he : α = β)
    (h₁ : opening C D (f 1) = α) (h₂ : opening C D (f 2) = α)
    (h₃ : opening C D (f 3) = α) (h₄ : opening C D (f 4) = α)
    (h₅ : opening C D (f 5) = α) : False := by
  have hs := P.acute
  rw [← he] at hs
  have hh := A.alternating h₁ h₂ h₃ h₄ h₅ hs
  have ht : sin (3*α) = cos (α/2) := by
    have h₁ := two_mul_sin_mul_cos α (α+α)
    rw [show α+(α+α)=3*α by ring,show α-(α+α)=-α by ring,sin_neg] at h₁
    have h₂ : sin α = 2*sin (α/2)*cos (α/2) := by rw [← sin_two_mul,show 2*(α/2)=α by ring]
    rw [h₂] at h₁
    linarith only [h₁,congrArg (fun a => a*cos (α/2)) hh]
  have hm := P.equal_le he
  rw [P.seven_eq] at hm
  push_cast at hm
  have hi : π/2-3*α=α/2 := by
    apply injOn_cos ⟨by linarith only [hm,pi_pos],by linarith only [P.left.1,pi_pos]⟩
      ⟨by linarith only [P.left.1],by linarith only [P.left.2,pi_pos]⟩
    rwa [cos_pi_div_two_sub]
  have hx : π ≤ C.card*α := by rw [P.seven_eq];push_cast;linarith only [hi]
  exact P.not_regular (P.at_equality he hx)

end Pattern
end

-- SevenEqual
section
lemma deficit_concave (hl : 0 < α) (hu : α < π/3) (h : α ≤ γ) (hg : γ < π/3) :
    α*deficit α γ ≤ γ*deficit α α := by
  have hp := hl.trans_le h
  have ht := strictConcaveOn_sin_Icc.concaveOn.2
    (show α/2 ∈ Set.Icc (0:ℝ) π from
      ⟨by linarith only [hl],by linarith only [hu,pi_pos]⟩)
    (show α/2+γ ∈ Set.Icc (0:ℝ) π from
      ⟨by linarith only [hl,hp],by linarith only [hu,hg,pi_pos]⟩)
    (div_nonneg (sub_nonneg.mpr h) hp.le) (div_nonneg hl.le hp.le)
    (show (γ-α)/γ+α/γ=1 by rw [← add_div,sub_add_cancel,div_self hp.ne'])
  simp only [smul_eq_mul] at ht
  rw [show (γ-α)/γ*(α/2)+α/γ*(α/2+γ)=α/2+α by field_simp;ring] at ht
  have hh : (γ-α)*sin (α/2)+α*sin (α/2+γ) ≤ γ*sin (α/2+α) := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div] at ht
    rw [mul_comm γ]
    exact (div_le_iff₀ hp).mp ht
  have h₁ := sin_pos_of_pos_of_lt_pi (show 0 < α/2 by linarith only [hl])
    (by linarith only [hu,pi_pos])
  have h₂ : cos α = 1-2*sin (α/2)^2 := by
    have hk := cos_two_mul' (α/2)
    rw [show 2*(α/2)=α by ring] at hk
    linarith only [hk,sin_sq_add_cos_sq (α/2)]
  rw [deficit_sin,deficit_sin,h₂]
  linarith only [mul_le_mul_of_nonneg_left hh h₁.le]

lemma Pattern.equal_pair {α β : ℝ} (P : Pattern X C D s t l α β) (he : α = β) :
    0.349 ≤ α ∧ α ≤ 0.449 := by
  have hh := P.equal_le he
  rw [P.seven_eq] at hh
  push_cast at hh
  constructor
  · linarith only [P.low_equal P.low he,pi_gt_d20]
  linarith only [hh,pi_lt_d20]

lemma Pattern.equal_gap {α β : ℝ} (P : Pattern X C D s t l α β) (he : α = β) :
    1.58*(D^2-s^2) < D^2-t^2 := by
  obtain ⟨hf,p,q,_,R,_⟩ := P.profile
  have hu := (P.equal_pair he).2
  have hh := P.simple_chord hu
  have h₁ := (sq_le_sq₀ hf.le (hf.le.trans hh)).mpr hh
  have hx := P.pos
  have hp : 0.974*D ≤ p := by
    apply (sq_le_sq₀ (by positivity) R.hp).mp
    linarith only [R.outer,h₁,sq_nonneg D]
  have hq : 0.767*D ≤ q := by
    apply (sq_le_sq₀ (by positivity) R.hq).mp
    linarith only [R.inner,h₁,sq_nonneg D,(sq_lt_sq₀ (by positivity) P.positive.le).mpr
      (show 0.8*D < s by linarith only [P.four_fifths])]
  have hs : sin (α+β) ≤ 0.80 := by
    have hc : 0.61 ≤ cos (α+β) := le_trans (by norm_num)
      (cos_lower (by linarith only [P.left.1,he]) (show α+β ≤ 0.898 by linarith only [he,hu])
        (by norm_num))
    nlinarith only [hc,sin_sq_add_cos_sq (α+β)]
  have ht : 2*fanChord D α*sin (α+β) < 0.42*(p+q) := by
    linarith only [mul_le_mul_of_nonneg_left hs hf.le,hp,hq,hh,hx]
  linarith only [P.formula R,mul_lt_mul_of_pos_left ht R.diff,R.outer,R.inner]
end

-- EqualRun
section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma apart_equal (he : α = β) (ha : a ∈ C) (hb : b ∈ C) (hab : dist a b = D)
    (h : opening C D a = α) (hn : opening C D b ≠ α) : 1.58*α < opening C D b := by
  obtain ⟨hg,ht⟩ := P.angle_test ha hb hab h
  rw [← he] at hg ht
  have hm := deficit_concave P.left.1 P.left.2 hg (P.angle_bound hb).2
  have hu := P.relation
  rw [← he] at hu
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr ((sq_le_sq₀ P.positive.le P.pos.le).mpr P.gap.le))
  linarith only [mul_lt_mul_of_pos_left (P.equal_gap he) P.left.1,
    mul_le_mul_of_nonneg_left (ht hn) P.left.1.le,
    mul_le_mul_of_nonneg_left hm (sq_nonneg D),congrArg (fun w => opening C D b*w) hu]

lemma small_sum (he : α = β) : π < 7.16*α+(1-2*cos α+2*cos (α+α)) := by
  obtain ⟨hl,hu⟩ := P.equal_pair he
  have h₁ := (sq_le_sq₀ (show 0 ≤ 0.34*D by have := P.pos;positivity) P.profile.1.le).mpr
    (P.broad P.low).le
  have h₂ := (sq_le_sq₀ P.profile.1.le (mul_pos P.left.1 P.pos).le).mpr (P.simple_chord le_rfl)
  rw [fanChord_sq] at h₁ h₂
  have ha : 0.34^2 ≤ 2*(1-cos α) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos P.pos)
    linarith only [h₁]
  have hb : 2*(1-cos α) ≤ α^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos P.pos)
    linarith only [h₂]
  have hc := (sq_le_sq₀ (sq_nonneg _) ((sq_nonneg _).trans ha)).mpr ha
  have ht : 0 ≤ (α-0.349)*(7.16-3*(α+0.349)) :=
    mul_nonneg (sub_nonneg.mpr hl) (by linarith only [hu])
  rw [← two_mul α,cos_two_mul]
  linarith only [pi_lt_d20,ht,hb,hc]

lemma no_run (A : Hepta X C D s f) (he : α = β)
    (h₁ : opening C D (f 1) = α) (h₂ : opening C D (f 2) = α)
    (h₃ : opening C D (f 3) = α) (h₄ : opening C D (f 4) = α) : False := by
  have hn : opening C D (f 0) ≠ α := by
    intro hh
    have h (i) : f (6+(i+1)) = f i := by rw [show 6+(i+1)=i+7 by omega,A.period]
    exact P.no_five (A.shift 6) he ((congrArg (opening C D) (h 0)).trans hh)
      ((congrArg (opening C D) (h 1)).trans h₁) ((congrArg (opening C D) (h 2)).trans h₂)
      ((congrArg (opening C D) (h 3)).trans h₃) ((congrArg (opening C D) (h 4)).trans h₄)
  have hx := P.apart_equal he (A.vertex 1) (A.vertex 0) ((dist_comm _ _).trans (A.edge 0)) h₁ hn
  have hy := P.apart_equal he (A.vertex 4) (A.vertex 5) (A.edge 4) h₄ (P.no_five A he h₁ h₂ h₃ h₄)
  linarith only [P.small_sum he,A.four_equal h₁ h₂ h₃ h₄,h₁,h₂,h₃,h₄,hx,hy,A.sum]

end Pattern
end

-- SevenMiddle
section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma alternating_small (hk : 4*(α+β)-α ≤ π)
    (he : 2*sin (α/2)*(1+2*cos (α+β)) = 1) :
    5*α ≤ π ∧ 27*(D^2-s^2) < 50*(s^2-t^2) := by
  have hh : fanChord D α*(1+2*cos (α+β)) = D := by
    unfold fanChord
    linarith only [congrArg (fun u => D*u) he]
  have hs : 1/2 ≤ cos (α+β) := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith only [P.left.1,P.right.1])
      (by linarith only [pi_pos]) (by linarith only [hk,P.left.2])
  have hD := P.pos
  have h₁ : fanChord D α ≤ D/2 := by
    linarith only [hh,mul_le_mul_of_nonneg_left hs P.profile.1.le]
  have h₂ : α ≤ π/6 := by
    by_contra! hn
    have ht := cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (show α ≤ π by linarith only [P.left.2,pi_pos]) hn
    rw [cos_pi_div_six] at ht
    have h' : cos α < 0.875 := by
      have hu : Real.sqrt 3 < 1.75 := by
        nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      linarith only [hu,ht]
    have hx := (sq_le_sq₀ P.profile.1.le (by positivity)).mpr h₁
    rw [fanChord_sq] at hx
    linarith only [hx,mul_lt_mul_of_pos_left h' (sq_pos_of_pos P.pos)]
  have ha : 5*α ≤ π := by linarith only [h₂,pi_pos]
  have h₃ : 0.60 ≤ cos (α+β) := le_trans (by norm_num)
    (cos_lower (by linarith only [P.left.1,P.right.1])
      (show α+β ≤ 0.917 by linarith only [hk,h₂,pi_lt_d20]) (by norm_num))
  have ht : sin (α+β) ≤ 0.80 := by
    nlinarith only [h₃,sin_sq_add_cos_sq (α+β)]
  have hc : fanChord D α ≤ 0.46*D := by
    linarith only [hh,hD,mul_le_mul_of_nonneg_left h₃ P.profile.1.le]
  obtain ⟨hf,p,q,_,R,_⟩ := P.profile
  have hq : 0.76*D ≤ q := by
    apply (sq_le_sq₀ (by positivity) R.hq).mp
    linarith only [R.inner,(sq_le_sq₀ hf.le (by positivity)).mpr hc,
      (sq_lt_sq₀ (by positivity) P.positive.le).mpr (show 0.8*D < s by linarith only [P.four_fifths]),
      sq_nonneg D]
  have hu : 100*fanChord D α*sin (α+β) < 23*(p+q) := by
    linarith only [P.midpoint_radius R ha,hq,hD,hc,mul_le_mul_of_nonneg_left ht hf.le]
  exact ⟨ha,by linarith only [P.formula R,R.outer,R.inner,mul_lt_mul_of_pos_right hu R.diff]⟩

end Pattern
end

-- NoAlternating
section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma no_bisector (ha : 5*α ≤ π) (hh : 27*(D^2-s^2) < 50*(s^2-t^2))
    (Q : Spoke X C D s a b c) (F : Spoke X C D s b a d) (J : Spoke X C D s c a u)
    (he : opening C D a = α) (hcd : dist c d = s) (hbu : dist b u = s)
    (hu : dist a u = dist a d) (haz : dist a z = s) (hzd : dist z d = t) (hzu : dist z u = t) :
    False := by
  obtain ⟨_,p,q,_,R,_,_⟩ := P.profile
  have hn : d ≠ u := by rintro rfl;exact P.gap.ne (hcd.symm.trans J.ac)
  have hw : dist b c = fanChord D α := by rw [Q.chord_eq,he]
  have hf := Q.opposite F
  rw [hcd] at hf
  have hi := P.product hf
  rw [hw] at hi
  have ho := R.outer
  rw [← hw] at ho
  have ht := midpoint_equation P.positive P.H.tpos P.H.lt R.hp haz rfl hu hn hzd hzu Q.ab Q.ac
    Q.ne F.ac hbu hcd J.ac ho
  exact hh.not_ge (midpoint_upper P.pos P.positive P.gap
    (P.midpoint_radius R ha) R.outer hi dist_nonneg P.profile.1.le
    (ht.resolve_right ((sq_lt_sq₀ P.positive.le P.pos.le).mpr P.gap).not_ge))

lemma doubled_loss (hn : α ≠ β) (ha : 5*α ≤ π) (hh : 27*(D^2-s^2) < 50*(s^2-t^2))
    (Q : Spoke X C D s a b c) (hb : b ∈ fullArcs X C D s t) (hc : c ∈ fullArcs X C D s t) :
    a ∈ lostArcs X C D s t := by
  refine mem_filter.mpr ⟨Q.ha,?_⟩
  by_contra! h
  obtain ⟨w,hw⟩ := card_pos.mp ((Nat.zero_le _).trans_lt h)
  obtain ⟨hw,⟨v,y⟩,hv⟩ := mem_filter.mp hw
  have hp : 0 < (shell (solo X C D s) a s).card := by
    refine card_pos.mpr ⟨v,mem_shell.mpr ⟨?_,(mem_slot.mp hv).1.2⟩⟩
    rcases Q.cases (shell_sub hw) (mem_shell.mp hw).2 with rfl|rfl
    · obtain ⟨_,F⟩ := Q.advance
      exact (P.side_solo hn Q F hb hc hv).1
    obtain ⟨_,F⟩ := Q.rev.advance
    exact (P.side_solo hn Q.rev F hc hb hv).1
  have hl := P.filled_le Q.ha t
  have he : filled X C D s t a = shell C a D :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [Q.count Q.ha];omega)
  obtain ⟨d,F⟩ := Q.advance
  obtain ⟨u,J⟩ := Q.rev.advance
  obtain ⟨⟨z,k⟩,hz⟩ := (mem_filter.mp
    (show b ∈ filled X C D s t a by rw [he,Q.list];simp)).2
  obtain ⟨⟨x,j⟩,hx⟩ := (mem_filter.mp
    (show c ∈ filled X C D s t a by rw [he,Q.list];simp)).2
  obtain ⟨hs,rfl⟩ := P.side_solo hn Q F hb hc hz
  obtain ⟨ht,rfl⟩ := P.side_solo hn Q.rev J hc hb hx
  have hj : z = x := card_le_one.mp (show (shell (solo X C D s) a s).card ≤ 1 by omega)
    _ (mem_shell.mpr ⟨hs,(mem_slot.mp hz).1.2⟩) _ (mem_shell.mpr ⟨ht,(mem_slot.mp hx).1.2⟩)
  subst x
  exact P.no_bisector ha hh Q F J (P.endAngle a (F.end_mem hb))
    (P.side_s Q F hb) (P.side_s Q.rev J hc) (P.full_chord_eq F J hb hc).symm
    (mem_slot.mp hz).1.2 (mem_slot.mp hz).2.2 (mem_slot.mp hx).2.2

lemma different : α ≠ β := by
  intro he
  obtain ⟨f,A,h,h'⟩ := P.couple
  obtain ⟨h₁,h₂,h₃⟩ := P.at_full A (i:=1) h
  rw [← he] at h₂
  rcases h' with h'|h'|h'
  · obtain ⟨_,_,h₄⟩ := P.at_full A (i:=2) h'
    exact P.no_run A he h₁ h₂ h₃ h₄
  · obtain ⟨_,h₄,_⟩ := P.at_full A (i:=3) h'
    exact P.no_run A he h₁ h₂ h₃ (h₄.trans he.symm)
  obtain ⟨h₄,h₅,h₆⟩ := P.at_full A (i:=4) h'
  exact P.no_six A h₁ h₂ h₃ h₄ (h₅.trans he.symm) h₆

lemma no_alternating (A : Hepta X C D s f) (hx : f 2 ∈ fullArcs X C D s t)
    (hy : f 4 ∈ fullArcs X C D s t) : False := by
  obtain ⟨h₁,h₂,h₃⟩ := P.at_full A (i:=1) hx
  obtain ⟨_,h₄,h₅⟩ := P.at_full A (i:=3) hy
  have he := A.alternating h₁ h₂ h₃ h₄ h₅ P.acute
  have h₀ := (P.angle_test (A.vertex 1) (A.vertex 0) ((dist_comm _ _).trans (A.edge 0)) h₁).1
  have h₆ := (P.angle_test (A.vertex 5) (A.vertex 6) (A.edge 5) h₅).1
  have hk : 4*(α+β)-α ≤ π := by linarith only [A.sum,h₀,h₁,h₂,h₃,h₄,h₅,h₆]
  obtain ⟨ha,hb⟩ := P.alternating_small hk he
  have hl : 0 < (lostArcs X C D s t).card := card_pos.mpr
    ⟨_,P.doubled_loss P.different ha hb (A.spoke 2) hy hx⟩
  have hg := P.crowded (full_sub (X:=X) (C:=C) (D:=D) (s:=s) (t:=t)) lost_sub
    (fun _ _ _ => P.doubled_loss P.different ha hb)
  have := P.joint_budget P.H P.M
  have := P.distinct_size P.different
  have := P.seven_eq
  unfold arcEnds at *
  omega

end Pattern
end

-- SevenSymmetric
section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma symmetric : 3*α/2+β < π/2 ∧
    2*cos (2*α+β)-2*cos (α+β)+2*cos α-1 = 0 ∧ D*(2*cos α-1) ≤ t := by
  obtain ⟨f,A,h,h'⟩ := P.couple
  obtain ⟨h₁,h₂,h₃⟩ := P.at_full A (i:=1) h
  rcases h' with h'|h'|h'
  · obtain ⟨_,hh,_⟩ := P.at_full A (i:=2) h'
    exact (P.different (h₃.symm.trans hh)).elim
  · exact (P.no_alternating A h h').elim
  obtain ⟨h₄,h₅,h₆⟩ := P.at_full A (i:=4) h'
  refine ⟨by linarith only [A.sum,h₁,h₂,h₃,h₄,h₅,h₆,P.left.1,(A.angle_bound (A.vertex 0)).1],
    A.symmetric h₁ h₂ h₃ h₄ h₅ h₆,?_⟩
  have ht := (P.angle_test (A.vertex 3) (A.vertex 4) (A.edge 3) h₃).2
    (fun e => P.different (h₄.symm.trans e))
  change opening C D (f 4) = α at h₄
  rw [h₄,deficit,← two_mul α,cos_two_mul] at ht
  apply le_of_sq_le_sq _ P.H.tpos.le
  linarith only [ht]

lemma symmetric_equation :
    1-(2*sin (α/2))^2 = 2*(2*sin (α/2))*sin (3*α/2+β) := by
  have he := two_mul_sin_mul_sin (α/2) (3*α/2+β)
  rw [show α/2-(3*α/2+β) = -(α+β) by ring,cos_neg,show α/2+(3*α/2+β)=2*α+β by ring] at he
  have hc := cos_two_mul' (α/2)
  rw [show 2*(α/2) = α by ring] at hc
  linarith only [he,hc,P.symmetric.2.1,sin_sq_add_cos_sq (α/2)]

lemma radius_lb : D*(1-(2*sin (α/2))^2) ≤ t := by
  have hc := cos_two_mul' (α/2)
  rw [show 2*(α/2) = α by ring] at hc
  rw [show 1-(2*sin (α/2))^2=2*cos α-1 by
    linarith only [hc,sin_sq_add_cos_sq (α/2)]]
  exact P.symmetric.2.2

lemma sym_deficit : deficit α β = (1-(2*sin (α/2))^2)*cos α -
    2*(2*sin (α/2))*cos (3*α/2+β)*sin α-(2*sin (α/2))^2 := by
  have hc := cos_two_mul' (α/2)
  rw [show 2*(α/2) = α by ring] at hc
  rw [P.symmetric_equation,deficit_sin,show α/2+β=3*α/2+β-α by ring,sin_sub]
  linarith only [hc,sin_sq_add_cos_sq (α/2)]

end Pattern
end

-- NoPattern
section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma cos_shift (hk : 0.47 ≤ 2*sin (α/2)) : 0.558 ≤ cos (3*α/2+β) := by
  have h₁ : 0 < 3*α/2+β := by linarith only [P.left.1,P.right.1]
  have h₂ := cos_pos_of_mem_Ioo (show 3*α/2+β ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [h₁,pi_pos],P.symmetric.1⟩)
  have h₃ := sin_pos_of_pos_of_lt_pi h₁ (by linarith only [P.symmetric.1,pi_pos])
  have ht : sin (3*α/2+β) ≤ 0.829 := by
    linarith only [P.symmetric_equation,mul_le_mul_of_nonneg_right hk h₃.le,
      (sq_le_sq₀ (by norm_num) ((by norm_num : (0:ℝ) ≤ 0.47).trans hk)).mpr hk]
  nlinarith only [h₂,h₃,ht,sin_sq_add_cos_sq (3*α/2+β)]

lemma second_lower {k : ℝ} (hk : 0.47 ≤ k) (hu : k ≤ 2*sin (α/2)) :
    deficit α β ≤ (1-k^2)*(1-k^2/2)-1.966*k^2 := by
  let w := 2*sin (α/2)
  have hp : 0 ≤ k := by linarith only [hk]
  have hw : 0 ≤ w := hp.trans hu
  have hc := cos_two_mul' (α/2)
  rw [show 2*(α/2)=α by ring] at hc
  have hf : cos α = 1-w^2/2 := by
    unfold w;linarith only [hc,sin_sq_add_cos_sq (α/2)]
  have h₁ : 0 ≤ 1-w^2 := by
    unfold w;rw [P.symmetric_equation]
    exact mul_nonneg (mul_nonneg (by norm_num) hw)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith only [P.left.1,P.right.1])
        (by linarith only [P.symmetric.1,pi_pos]))
  have h₂ := (sq_le_sq₀ hp hw).mpr hu
  have h₃ : (1-w^2)*cos α ≤ (1-k^2)*(1-k^2/2) := by
    rw [hf]
    exact mul_le_mul (by linarith only [h₂]) (by linarith only [h₂])
      (by linarith only [h₁]) (by linarith only [h₁,h₂])
  have h₄ : 0.866 ≤ cos (α/2) := by
    have hh := cos_le_cos_of_nonneg_of_le_pi
      (show 0 ≤ α/2 by linarith only [P.left.1])
      (show π/6 ≤ π by linarith only [pi_pos]) (by linarith only [P.left.2])
    rw [cos_pi_div_six] at hh
    have hs : 1.732 ≤ Real.sqrt 3 := by
      nlinarith only [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [hh,hs]
  have h₅ := P.cos_shift (hk.trans hu)
  have h₆ := mul_le_mul h₄ h₅ (by norm_num) (by linarith only [h₄])
  have h₇ : sin α = w*cos (α/2) := by unfold w;rw [← sin_two_mul,show 2*(α/2)=α by ring]
  rw [P.sym_deficit,h₇]
  change (1-w^2)*cos α-2*w*_*(w*_)-w^2 ≤ _
  linarith only [h₃,mul_le_mul_of_nonneg_right h₆ (sq_nonneg w),h₂,sq_nonneg k]

theorem impossible : False := by
  apply P.low_unequal P.low P.different
  have hp : 0 < 2*sin (α/2) := by
    have := sin_pos_of_pos_of_lt_pi (show 0 < α/2 by linarith only [P.left.1])
      (by linarith only [P.left.2,pi_pos])
    positivity
  have hD := P.pos
  have ht {k : ℝ} (hh : 2*sin (α/2) ≤ k) : (1-k^2)*D ≤ t := by
    linarith only [P.radius_lb,mul_le_mul_of_nonneg_right ((sq_le_sq₀ hp.le (hp.le.trans hh)).mpr hh) hD.le]
  rcases le_total (2*sin (α/2)) 0.47 with h|h
  · have hh : 0.779*D ≤ t := by linarith only [ht h,hD]
    have hl : l ≤ 0.234*D := by linarith only [(P.thin P.M).fraction,P.four_fifths,hD]
    have hi : 1.32*D ≤ 2*t-l := by linarith only [hl,hh,hD]
    linarith only [mul_le_mul hh hi (by positivity) P.H.tpos.le,sq_pos_of_pos hD]
  have hs : 0.86*D ≤ s := by
    apply (sq_le_sq₀ (by positivity) P.positive.le).mp
    linarith only [mul_le_mul_of_nonneg_left (P.second_lower le_rfl h) (sq_nonneg D),
      P.relation,sq_nonneg D]
  apply P.good_scale P.H P.M (by linarith only [hs])
  rcases le_total (2*sin (α/2)) 0.5 with hh|hh
  · linarith only [ht hh]
  have hs' : 0.9*D ≤ s := by
    apply (sq_le_sq₀ (by positivity) P.positive.le).mp
    linarith only [mul_le_mul_of_nonneg_left (P.second_lower (by norm_num) hh) (sq_nonneg D),
      P.relation,sq_nonneg D]
  linarith only [P.third_lower P.H,hs',hD]

end Pattern
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
-- NoWheel
section
theorem Wheel.impossible (G : Wheel X C D s) : False := by
  obtain ⟨t,H⟩ := G.third_top
  obtain ⟨l,M⟩ := G.minimal
  obtain ⟨_,_,P⟩ := G.pattern H M
  exact P.impossible

theorem Bad.bipartite (B : Bad X D) : ¬ Nonbip X D := by
  intro h
  obtain ⟨s,T⟩ := B.top
  obtain ⟨_,G⟩ := h.wheel T
  exact G.impossible

theorem Bad.coloring (B : Bad X D) :
    ∃ f : Pt → Bool, ∀ x ∈ X, ∀ y ∈ X, dist x y = D → f x ≠ f y := by
  have h := B.bipartite
  unfold Nonbip at h
  push Not at h
  exact h

theorem first_nonbipartite (hX : 5 ≤ X.card)
    (h : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D) (hn : Nonbip X D) :
    2 ≤ (OMA.S_erdos_132.rareDistances X).card := by
  by_contra h'
  obtain ⟨E,B⟩ := bad_of_failure hX h'
  obtain ⟨p,hp,q,hq,_,hpq⟩ := (mem_distSet_iff _ _).mp B.mem
  obtain ⟨u,hu,v,hv,e,_⟩ := hn (fun _ => false)
  have heq : E = D := (hpq.symm.trans_le (h _ hp _ hq)).antisymm
    (e.symm.trans_le (B.bound _ hu _ hv))
  rw [heq] at B
  exact B.bipartite hn
end

-- DiameterForest
section
def Forest (X : Finset Pt) (D : ℝ) : Prop :=
  ∀ C ⊆ X, C.Nonempty → ∃ x ∈ C, (shell C x D).card ≤ 1

lemma degree_lower {A : Finset Pt} (h : A ⊆ C) (hh : ∀ a ∈ C, 1 < (shell C a D).card) :
    2*A.card ≤ betweenCount A C D := by
  have he := sum_le_sum (s:=A) (fun _ hx => show 2 ≤ (shell C _ D).card from hh _ (h hx))
  rw [sum_const,smul_eq_mul,mul_comm] at he
  exact he

namespace Bad
variable (G : Bad X D)
include G

lemma sub_bound (hc : C ⊆ X) : distMult C D ≤ C.card :=
  (mult_bound G.pos (fun _ ha _ hb => G.bound _ (hc ha) _ (hc hb))).trans (card_le_card active_sub)

lemma card_half {C : Finset Pt} (hc : C ⊆ X)
    (hh : ∀ a ∈ C, 1 < (shell C a D).card) (ha : a ∈ C) (hb : b ∈ C) (h : dist a b = D) :
    2*steps C a b ≤ C.card+1 := by
  let A := arc C a b
  have he : distMult A D = 0 := by
    apply empty_mult G.pos
    intro x hx y hy hxy
    have h' := (G.lens (hc ha) (hc hb) h).cut_aux (by norm_num : (-1:ℝ)^2=1)
      (hc (arc_sub hx)) (hc (arc_sub hy)) (mem_arc_ne hx).1 (mem_arc_ne hx).2
      (mem_arc_ne hy).1 (mem_arc_ne hy).2 hxy.ge (mem_bank.mp hx).2.le
    exact h'.asymm (mem_bank.mp hy).2
  have hu : 0 < distMult (C \ A) D := by
    have ha' : a ∈ C \ A := mem_sdiff.mpr ⟨ha,fun h => (mem_arc_ne h).1 rfl⟩
    have hb' : b ∈ C \ A := mem_sdiff.mpr ⟨hb,fun h => (mem_arc_ne h).2 rfl⟩
    exact distMult_pos_of_mem_distSet (h ▸ realize ha' hb' (ne_of_length h G.pos))
  have sub : A ⊆ C := arc_sub
  have hm := degree_lower sub hh
  have := G.sub_bound hc
  have := split_mult sub G.pos
  rw [between_comm,between_sum _ _ _ _ sub,between_self _ G.pos,between_comm] at hm
  change 2*(A.card+1) ≤ C.card+1
  omega

lemma parity_coloring (hc : C ⊆ X) (hh : ∀ a ∈ C, 1 < (shell C a D).card) :
    C.card = 2*(C.card/2) := by
  obtain ⟨f,hf⟩ := G.coloring
  let A := C.filter (fun x => f x = true)
  have ha : A ⊆ C := filter_subset _ _
  have he : distMult A D = 0 := empty_mult G.pos (fun _ hx _ hy h =>
    hf _ (hc (ha hx)) _ (hc (ha hy)) h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
  have ht (x) (hx : x ∈ C \ A) : f x = false := by
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    cases h : f x
    · rfl
    exact (hn (mem_filter.mpr ⟨hx,h⟩)).elim
  have hb : C \ A ⊆ C := sdiff_subset
  have hu : distMult (C \ A) D = 0 := empty_mult G.pos (fun _ hx _ hy h =>
    hf _ (hc (hb hx)) _ (hc (hb hy)) h ((ht _ hx).trans (ht _ hy).symm))
  have h₁ := degree_lower ha hh
  rw [between_comm,between_sum _ _ _ _ ha,between_self _ G.pos,between_comm] at h₁
  have h₂ := degree_lower hb hh
  rw [between_comm,between_sum _ _ _ _ ha,between_self _ G.pos] at h₂
  have := split_mult ha G.pos
  have := G.sub_bound hc
  have := card_sdiff_add_card_eq_card ha
  omega

theorem forest : Forest X D := by
  intro C hc h
  by_contra! hh
  have hp : C ⊆ active X D := by
    intro x hx
    obtain ⟨y,hy,_⟩ := one_lt_card.mp (hh _ hx)
    exact mem_pin (hc hx) (hc (shell_sub hy)) (mem_shell.mp hy).2
  have H := G.held.subset hp
  obtain ⟨a,ha⟩ := h
  have he := G.parity_coloring hc hh
  have hi (b) (hb : b ∈ shell C a D) : steps C a b = C.card/2 := by
    obtain ⟨hb,e⟩ := mem_shell.mp hb
    have := G.card_half hc hh ha hb e
    have := G.card_half hc hh hb ha ((dist_comm _ _).trans e)
    have := H.complement ha hb (ne_of_length e G.pos)
    omega
  obtain ⟨b,hb,c,hc',hn⟩ := one_lt_card.mp (hh _ ha)
  exact hn (H.step_injective ha (shell_sub hb) (shell_sub hc')
    (ne_of_length (mem_shell.mp hb).2 G.pos) (ne_of_length (mem_shell.mp hc').2 G.pos)
    ((hi _ hb).trans (hi _ hc').symm))

end Bad
end

-- Acyclic
section
lemma Forest.subset (F : Forest X D) (hc : C ⊆ X) : Forest C D :=
  fun _ hs h => F _ (hs.trans hc) h

lemma Forest.strict (F : Forest X D) (hd : 0 < D) (hc : C ⊆ X) (hne : C.Nonempty) :
    distMult C D < C.card := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    obtain ⟨x,hx,hs⟩ := F _ hc hne
    rw [mult_add hx hd]
    have hsz := card_erase_add_one hx
    by_cases hn : (C.erase x).Nonempty
    · have he := ih _ (erase_ssubset hx) ((erase_subset _ _).trans hc) hn
      have hsub : shell (C.erase x) x D ⊆ shell C x D :=
        fun y hy => mem_shell.mpr ⟨(mem_erase.mp (shell_sub hy)).2,(mem_shell.mp hy).2⟩
      have := card_le_card hsub
      omega
    rw [not_nonempty_iff_eq_empty.mp hn] at hsz ⊢
    rw [empty_mult hd (by simp)]
    simp [shell] at hsz ⊢
    omega

theorem first_cycle (hX : 5 ≤ X.card)
    (h : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D) (hn : ¬ Forest X D) :
    2 ≤ (OMA.S_erdos_132.rareDistances X).card := by
  by_contra h'
  obtain ⟨E,B⟩ := bad_of_failure hX h'
  obtain ⟨p,hp,q,hq,_,hpq⟩ := (mem_distSet_iff _ _).mp B.mem
  have hD : D ≤ E := by
    by_contra! hde
    apply hn
    intro C hc hh
    obtain ⟨a,ha⟩ := hh
    refine ⟨a,ha,?_⟩
    have he : shell C a D = ∅ := eq_empty_iff_forall_notMem.mpr fun b hb =>
      (B.bound _ (hc ha) _ (hc (shell_sub hb))).not_gt (by rw [(mem_shell.mp hb).2];exact hde)
    simp [he]
  have heq := hD.antisymm (hpq.symm.trans_le (h _ hp _ hq))
  exact hn (heq.symm ▸ B.forest)
end

-- OuterOrder
section
lemma Top.outer_mutual (T : Top X D s) : Mutual (outer X D s) := by
  intro x hx
  rcases mem_union.mp hx with hv|hr
  · obtain ⟨a,ha,h⟩ := active_support hv
    exact ⟨a,pin_outer ha,ne_of_length h T.pos,
      fun _ hz => (T.bound _ (outer_X hz) _ (active_sub ha)).trans_eq h.symm⟩
  obtain ⟨a,ha,h⟩ := active_support hr
  exact ⟨a,inner_outer ha,ne_of_length h T.positive,
    fun _ hz => (dist_comm _ _).trans_le ((T.rest_limit (inner_rest ha) (outer_X hz)).trans_eq h.symm)⟩

namespace Mutual
variable (M : Mutual C)
include M

lemma held : Held C := by
  intro x hx
  obtain ⟨y,_,_,h⟩ := M x hx
  exact ⟨y,h⟩

lemma incline (hx : x ∈ C) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (h : 0 < turn x a b) (h' : 0 < turn x b c)
    (hn : ∃ y ∈ C, dist x b < dist x y) :
    dist x a < dist x b ∨ dist x c < dist x b := by
  obtain ⟨p,hp,hbp,hs⟩ := M b hb
  have hxp : x ≠ p := by
    rintro rfl
    obtain ⟨y,hy,hy'⟩ := hn
    exact hy'.not_ge (by rw [dist_comm,dist_comm x];exact hs y hy)
  rcases (M.held.general hx hb hp (positive_turn_ne h).2.1 hxp hbp).lt_or_gt with h₁|h₁
  · have h₂ := (M.held.monge hx hp hb hc (by rwa [turn_swap,neg_pos]) h').2
    rw [dist_comm c x,dist_comm p b,dist_comm p c] at h₂
    exact Or.inr (by linarith only [h₂,hs c hc])
  have h₂ := (M.held.monge hx ha hb hp h h₁).1
  exact Or.inl (by linarith only [h₂,hs a ha])

lemma incline_dir (hx : x ∈ C) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (h : 0 < e*turn x a b) (h' : 0 < e*turn x b c)
    (hn : ∃ y ∈ C, dist x b < dist x y) :
    dist x a < dist x b ∨ dist x c < dist x b := by
  rcases mul_pos_iff.mp h with he|he
  · exact M.incline hx ha hb hc he.2 (pos_of_mul_pos_right h' he.1.le) hn
  apply Or.symm
  exact M.incline hx hc hb ha (by rw [turn_swap,neg_pos];exact neg_of_mul_pos_right h' he.1.le)
    (by rw [turn_swap,neg_pos];exact he.2) hn

lemma two (hx : x ∈ C) (hr : 0 < r) (hn : ∃ y ∈ C, r < dist x y) :
    (shell C x r).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := choose_three h
  have h₁ (p q : Pt) (hp : p ∈ shell C x r) (hq : q ∈ shell C x r) (hpq : p ≠ q) :
      0 < turn x p q ∨ 0 < turn x q p := by
    rw [turn_swap x q,neg_pos]
    exact (M.held.general hx (shell_sub hp) (shell_sub hq) (ne_of_length (mem_shell.mp hp).2 hr)
      (ne_of_length (mem_shell.mp hq).2 hr) hpq).lt_or_gt.symm
  have no (p q u : Pt) (hp : p ∈ shell C x r) (hq : q ∈ shell C x r) (hu : u ∈ shell C x r)
      (h : 0 < turn x p q) (h' : 0 < turn x q u) : False := by
    have hh := M.incline hx (shell_sub hp) (shell_sub hq) (shell_sub hu) h h'
      (by rw [(mem_shell.mp hq).2];exact hn)
    simp [(mem_shell.mp hp).2,(mem_shell.mp hq).2,(mem_shell.mp hu).2] at hh
  rcases h₁ _ _ ha hb hab with k|k
  · rcases h₁ _ _ hb hc hbc with l|l
    · exact no a b c ha hb hc k l
    rcases h₁ _ _ ha hc hac with f|f
    · exact no a c b ha hc hb f l
    exact no c a b hc ha hb f k
  rcases h₁ _ _ ha hc hac with l|l
  · exact no b a c hb ha hc k l
  rcases h₁ _ _ hb hc hbc with f|f
  · exact no b c a hb hc ha f l
  exact no c b a hc hb ha f k

end Mutual

lemma Top.outer_s (T : Top X D s) (ha : a ∈ active X D) :
    (shell (outer X D s) a s).card ≤ 2 := by
  obtain ⟨b,hb,h⟩ := active_support ha
  exact T.outer_mutual.two (pin_outer ha) T.positive ⟨b,pin_outer hb,h ▸ T.gap⟩

lemma Top.outer_two (T : Top X D s) (ha : a ∈ outer X D s) (hr : 0 < r) (h : r < s) :
    (shell (outer X D s) a r).card ≤ 2 := by
  apply T.outer_mutual.two ha hr
  rcases mem_union.mp ha with hv|hw
  · obtain ⟨b,hb,he⟩ := active_support hv
    exact ⟨b,pin_outer hb,by rw [he];exact h.trans T.gap⟩
  obtain ⟨b,hb,he⟩ := active_support hw
  exact ⟨b,inner_outer hb,by rwa [he]⟩

lemma Top.outer_limit (T : Top X D s) (hr : 0 < r) (h : r < s) :
    distMult (outer X D s) r ≤ (outer X D s).card := by
  have := cap_mult hr (fun _ ha => T.outer_two ha hr h)
  omega
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
-- Spin
section
/-- Positive orientation relative to one of the two senses. -/
def Spin (e : ℝ) (a b c : Pt) := 0 < e*turn a b c

namespace Spin
variable (h : Spin e a b c)
include h

lemma rot : Spin e b c a := by rwa [Spin,← turn_cycle]
lemma rev : Spin (-e) a c b := by rwa [Spin,turn_swap,neg_mul_neg]
lemma flip : Spin (-e) b a c := h.rev.rot.rot
lemma skew : ¬ Spin e a c b := by
  simp only [Spin,turn_swap a c b,mul_neg,neg_pos] at *
  exact not_lt_of_ge h.le
lemma ab : a ≠ b := by rintro rfl;simp [Spin,turn_cycle a a] at h
lemma ac : a ≠ c := h.rot.rot.ab.symm
lemma bc : b ≠ c := h.rot.ab

end Spin

@[simp] lemma spin_neg : Spin (-e) a b c ↔ Spin e a c b := by
  rw [Spin,Spin,turn_swap a c b,neg_mul,mul_neg]

lemma Held.spin_or (H : Held C) (he : e^2=1) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Spin e a b c ∨ Spin e a c b := by
  have h := mul_ne_zero (show e ≠ 0 by rintro rfl; norm_num at he)
    (H.general ha hb hc hab hac hbc)
  rw [Spin,Spin,turn_swap a c b,mul_neg,neg_pos]
  exact h.lt_or_gt.symm

lemma Held.spin (H : Held C) (hx : x ∈ C) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (h : Spin e x a b) (h' : Spin e x b c) : Spin e x a c := by
  unfold Spin at *
  rcases mul_pos_iff.mp h with he|he
  · exact mul_pos he.1 (H.trans hx ha hb hc he.2 (pos_of_mul_pos_right h' he.1.le))
  have ht := H.trans hx hc hb ha (by rw [turn_swap,neg_pos];exact neg_of_mul_pos_right h' he.1.le)
    (by rw [turn_swap,neg_pos];exact he.2)
  rw [turn_swap, mul_neg,neg_pos]
  exact mul_neg_of_neg_of_pos he.1 ht

lemma Held.mid_spin (H : Held C) (hx : x ∈ C) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (h : Spin e x a b) (h' : Spin e x b c) : Spin e a b c :=
  (H.spin hb hc hx ha h'.rot h.rot.rot).rot.rot

/-- One step in the circular order. -/
structure Step (C : Finset Pt) (e : ℝ) (a b : Pt) : Prop where
  held : Held C
  sign : e^2=1
  left : a ∈ C
  right : b ∈ C
  ne : a ≠ b
  side : ∀ ⦃x⦄, x ∈ C → a ≠ x → b ≠ x → Spin e a b x

namespace Step
variable (L : Step C e a b)
include L

lemma rev : Step C (-e) b a := ⟨L.held,sign_neg L.sign,L.right,L.left,L.ne.symm,
  fun _ hx hbx hax => (L.side hx hax hbx).flip⟩

lemma unique (K : Step C e a c) : b = c := by
  by_contra h
  exact (L.side K.right K.ne h).skew (K.side L.right L.ne (Ne.symm h))

lemma skip (hx : x ∈ C) (h : Spin e a x b) : False :=
  h.skew (L.side hx h.ab h.bc.symm)

lemma one (he : e = 1) : steps C a b = 1 := by
  subst e
  have h : arc C a b = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx =>
    L.skip (arc_sub hx) (by simpa [Spin] using (mem_arc.mp hx).2))
  simp [steps,h]

end Step

lemma Held.succ_step (H : Held C) (he : e^2=1) (hw : 2 ≤ C.card) (ha : a ∈ C) :
    ∃ b, Step C e a b := by
  rcases sq_eq_one_iff.mp he with rfl|rfl
  · obtain ⟨b,hb,hn,h⟩ := H.step_exists ha (i:=1) (by decide) hw
    refine ⟨b,H,by norm_num,ha,hb,hn,fun x hx hax hbx => ?_⟩
    apply (H.spin_or (by norm_num) ha hb hx hn hax hbx).resolve_right
    intro ht
    have := H.steps_lt ha hx hb (by simpa [Spin] using ht)
    have := steps_pos C a x
    omega
  obtain ⟨b,hb,hn,h⟩ := H.step_exists ha (i:=C.card-1) (by omega) (by omega)
  refine ⟨b,H,by norm_num,ha,hb,hn,fun x hx hax hbx => ?_⟩
  apply (H.spin_or (by norm_num) ha hb hx hn hax hbx).resolve_right
  intro ht
  have := H.steps_lt ha hb hx (by simpa [Spin,turn_swap a x] using ht)
  have := H.complement ha hx hax
  have := steps_pos C x a
  omega
end

-- Peers
section
/-- Every vertex belongs to a mutually farthest pair. No such pair is a side. -/
structure Paired (C : Finset Pt) : Prop where
  held : Held C
  size : 2 ≤ C.card
  pair : ∀ ⦃a⦄, a ∈ C → ∃ b, Base C a b
  apart : ∀ ⦃a b⦄, Base C a b → ∃ x y, Base C x y ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y

def peers (C : Finset Pt) (a : Pt) := C.filter (fun b => Base C a b)

@[simp] lemma mem_peers : b ∈ peers C a ↔ Base C a b :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.right,h⟩⟩

structure Tip (C : Finset Pt) (e : ℝ) (a b : Pt) : Prop extends Base C a b where
  sign : e^2=1
  last : ∀ ⦃c⦄, Base C a c → c ≠ b → Spin e a c b

lemma Held.outer_cost (H : Held C) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C)
    (h : Spin e a b c) (h' : Spin e a c d) :
    dist a d + dist b c < dist a c + dist b d := by
  have ht := H.monge_dir hb hc hd ha (H.mid_spin ha hb hc hd h h') (H.spin ha hb hc hd h h').rot
  rwa [dist_comm d a,dist_comm c a,add_comm (dist b c),add_comm (dist b d)] at ht

lemma Base.cross (B : Base C a b) (F : Base C p q) (he : e^2=1)
    (h : Spin e a p b) (haq : a ≠ q) (hbq : b ≠ q) :
    Spin e a b q := by
  apply (B.held.spin_or he B.left B.right F.right B.ne haq hbq).resolve_right
  intro h'
  rcases B.held.spin_or he B.left F.left F.right h.ab haq F.ne with k|k
  · have h₁ := B.held.outer_cost B.left F.left F.right B.right k h'
    linarith only [h₁,B.left_le F.right,F.left_le B.right]
  have h₁ := B.held.outer_cost B.left F.right F.left B.right k h
  rw [dist_comm q p] at h₁
  linarith only [h₁,B.left_le F.left,F.right_le B.right]

namespace Paired
variable (G : Paired C)
include G

lemma toMutual : Mutual C := by
  intro a ha
  obtain ⟨b,B⟩ := G.pair ha
  exact ⟨b,B.right,B.ne,fun z hz => (dist_comm z b).trans_le (B.right_le hz)⟩

lemma no_side (L : Step C e a b) (B : Base C a b) : False := by
  obtain ⟨x,y,F,hax,hay,hbx,hby⟩ := G.apart B
  exact (L.side F.right hay hby).skew
    (spin_neg.mp (B.cross F (sign_neg L.sign) (spin_neg.mpr (L.side F.left hax hbx)) hay hby))

lemma tip (he : e^2=1) (ha : a ∈ C) : ∃ b, Tip C e a b := by
  obtain ⟨z,F⟩ := G.pair ha
  have hn : (peers C a).Nonempty := ⟨z,mem_peers.mpr F⟩
  rcases sq_eq_one_iff.mp he with rfl|rfl
  · obtain ⟨b,hb,hmax⟩ := exists_max_image (peers C a) (steps C a) hn
    have B := mem_peers.mp hb
    refine ⟨b,B,by norm_num,fun c H h => ?_⟩
    apply (G.held.spin_or (by norm_num) ha H.right B.right H.ne B.ne h).resolve_right
    intro k
    exact (G.held.steps_lt ha B.right H.right (by simpa [Spin] using k)).not_ge
      (hmax c (mem_peers.mpr H))
  obtain ⟨b,hb,hmin⟩ := exists_min_image (peers C a) (steps C a) hn
  have B := mem_peers.mp hb
  refine ⟨b,B,by norm_num,fun c H h => ?_⟩
  apply (G.held.spin_or (by norm_num) ha H.right B.right H.ne B.ne h).resolve_right
  intro k
  exact (G.held.steps_lt ha H.right B.right (by simpa [Spin,turn_swap a b] using k)).not_ge
    (hmin c (mem_peers.mpr H))

lemma advance (he : e^2=1) (ha : a ∈ C) : ∃ b, Step C e a b := G.held.succ_step he G.size ha

end Paired

lemma Tip.unique (B : Tip C e a b) (F : Tip C e a c) : b = c := by
  by_contra hn
  exact (F.last B.toBase hn).skew (B.last F.toBase (Ne.symm hn))
end

-- OuterPeers
section
namespace Top
variable (T : Top X D s)
include T

lemma bar_outside (h : dist a b = D) :
    ∃ x ∈ X, ∃ y ∈ X, dist x y = D ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y := by
  obtain ⟨p,q,u,v,F⟩ := T.loose
  have hh {x y : Pt} (h₁ : x = p ∨ x = q) (h₂ : y = u ∨ y = v) : dist x y ≠ D := by
    rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl
    · exact (F.ac_le.trans_lt T.gap).ne
    · exact (F.ad_le.trans_lt T.gap).ne
    · exact (F.bc_le.trans_lt T.gap).ne
    exact (F.bd_le.trans_lt T.gap).ne
  by_cases hn : a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q
  · exact ⟨p,F.ha,q,F.hb,F.ab,hn⟩
  refine ⟨u,F.hc,v,F.hd,F.cd,?_⟩
  by_cases h₁ : a = p ∨ a = q
  · have ha : a ≠ u ∧ a ≠ v := by
      rcases h₁ with rfl|rfl
      · exact ⟨F.ac,F.ad⟩
      exact ⟨F.bc,F.bd⟩
    exact ⟨ha.1,ha.2,fun e => hh h₁ (.inl e) h,fun e => hh h₁ (.inr e) h⟩
  have h₂ : b = p ∨ b = q := by tauto
  have hb : b ≠ u ∧ b ≠ v := by
    rcases h₂ with rfl|rfl
    · exact ⟨F.ac,F.ad⟩
    exact ⟨F.bc,F.bd⟩
  rw [dist_comm] at h
  exact ⟨fun e => hh h₂ (.inl e) h,fun e => hh h₂ (.inr e) h,hb⟩

lemma bar_base (H : Held C) (I : C ⊆ X) (ha : a ∈ C) (hb : b ∈ C)
    (h : dist a b = D) : Base C a b :=
  ⟨H,ha,hb,ne_of_length h T.pos,
    fun _ hx => (T.bound _ (I ha) _ (I hx)).trans_eq h.symm,
    fun _ hx => (T.bound _ (I hb) _ (I hx)).trans_eq h.symm⟩

lemma at_pin (I : active X D ⊆ C) (J : C ⊆ X) (B : Base C a b) (h : a ∈ active X D) :
    dist a b = D := by
  obtain ⟨c,hc,hac⟩ := active_support h
  exact (T.bound _ (J B.left) _ (J B.right)).antisymm (hac.symm.trans_le (B.left_le (I hc)))

lemma paired_of (H : Held C) (I : active X D ⊆ C) (J : C ⊆ X)
    (F : ∀ ⦃x⦄, x ∈ C → ∃ y, Base C x y) : Paired C := by
  refine ⟨H,le_trans (by decide : 2 ≤ 4) (T.endpoints.trans (card_le_card I)),F,?_⟩
  intro a b B
  have aux (h : dist a b = D) : ∃ x y, Base C x y ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y := by
    obtain ⟨x,hx,y,hy,he,hn⟩ := T.bar_outside h
    exact ⟨x,y,T.bar_base H J (I (mem_pin hx hy he)) (I (mem_pin' hx hy he)) he,hn⟩
  by_cases he : dist a b = D
  · exact aux he
  have haa : a ∉ active X D := fun ha => he (T.at_pin I J B ha)
  have hbb : b ∉ active X D := fun hb => he ((dist_comm a b).trans (T.at_pin I J B.flip hb))
  obtain ⟨x,hx,y,hy,_,h⟩ := (mem_distSet_iff _ _).mp T.mem
  have k := mem_pin hx hy h
  have l := mem_pin' hx hy h
  exact ⟨x,y,T.bar_base H J (I k) (I l) h,fun e => haa (e ▸ k),fun e => haa (e ▸ l),
    fun e => hbb (e ▸ k),fun e => hbb (e ▸ l)⟩

lemma pins_paired : Paired (active X D) := by
  apply T.paired_of T.held (Subset.refl _) active_sub
  intro a ha
  obtain ⟨b,hb,h⟩ := active_support ha
  exact ⟨b,T.bar_base T.held active_sub ha hb h⟩

lemma outer_paired : Paired (outer X D s) := by
  apply T.paired_of T.outer_held pin_outer outer_X
  intro a ha
  rcases mem_union.mp ha with hv|hw
  · obtain ⟨b,hb,h⟩ := active_support hv
    exact ⟨b,T.bar_base T.outer_held outer_X ha (pin_outer hb) h⟩
  obtain ⟨b,hb,h⟩ := active_support hw
  exact ⟨b,T.outer_held,ha,inner_outer hb,ne_of_length h T.positive,
    fun _ hx => (T.rest_limit (inner_rest hw) (outer_X hx)).trans_eq h.symm,
    fun _ hx => (T.rest_limit (inner_rest hb) (outer_X hx)).trans_eq h.symm⟩

lemma pin_peers (ha : a ∈ active X D) (H : Held C) (I : active X D ⊆ C) (J : C ⊆ X) :
    peers C a = shell X a D := by
  ext b
  rw [mem_peers,mem_shell]
  exact ⟨fun B => ⟨J B.right,T.at_pin I J B ha⟩,fun h =>
    T.bar_base H J (I ha) (I (mem_pin' (active_sub ha) h.1 h.2)) h.2⟩

end Top
end

-- Jump
section
/-- Two successive bases with distinct endpoints on both sides. -/
structure Jump (C : Finset Pt) (e : ℝ) (a p b q : Pt) : Prop where
  frame : Paired C
  edge : Step C e a p
  start : Tip C e a b
  finish : Tip C (-e) p q
  diff : b ≠ q

lemma Paired.skip_base (P : Paired C) (L : Step C e a p) (B : Base C a b) : Spin e a p b :=
  L.side B.right B.ne (fun h => P.no_side L (h ▸ B))

namespace Jump
variable (J : Jump C e a p b q)
include J

lemma rev : Jump C (-e) p a q b :=
  ⟨J.frame,J.edge.rev,J.finish,by simpa using J.start,J.diff.symm⟩

lemma front : Spin e a p b := J.frame.skip_base J.edge J.start.toBase
lemma back : Spin e a p q := by simpa using J.rev.front.flip

lemma across : Spin e a b q := J.start.toBase.cross J.finish.toBase J.edge.sign J.front
  J.back.ac J.diff
lemma diagonal : Spin e p b q := J.frame.held.mid_spin J.edge.left J.edge.right J.start.right
  J.finish.right J.front J.across

lemma not_bp : ¬ Base C b p := fun B => J.diagonal.skew (spin_neg.mp (J.finish.last B.flip J.diff))

lemma end_left : Tip C e b a := by
  refine ⟨J.start.toBase.flip,J.edge.sign,?_⟩
  intro x F hn
  have hx : p ≠ x := fun h => J.not_bp (h ▸ F)
  apply (J.frame.held.spin_or J.edge.sign J.start.right F.right J.start.left F.ne
    J.start.ne.symm hn).resolve_right
  intro h
  have h₁ := J.edge.side F.right hn.symm hx
  have h₂ := J.frame.held.mid_spin J.edge.left J.edge.right F.right J.start.right h₁ h.rot
  have h₃ : q ≠ x := by
    rintro rfl
    exact J.diagonal.skew h₂
  exact h₂.skew (J.frame.held.spin J.edge.right J.start.right J.finish.right F.right
    J.diagonal (J.finish.toBase.cross F J.edge.sign J.diagonal hx h₃))

lemma end_right : Tip C (-e) q p := J.rev.end_left

lemma other : Step C e b q := by
  refine ⟨J.frame.held,J.edge.sign,J.start.right,J.finish.right,J.diff,?_⟩
  intro x hx hbx hqx
  apply (J.frame.held.spin_or J.edge.sign J.start.right J.finish.right hx J.diff
    hbx hqx).resolve_right
  intro h
  have H := J.frame.held
  have ha := J.start.left
  have hb := J.start.right
  have hp := J.finish.left
  have hq := J.finish.right
  have h₁ := H.spin hb hx hq ha h J.across.rot
  have h₂ := H.mid_spin hb hx hq hp h J.diagonal.rot
  obtain ⟨y,F⟩ := J.frame.pair hx
  have hay : a ≠ y := by
    rintro rfl
    exact (J.start.last F.flip hbx.symm).skew h₁.rot.rot
  have hpy : p ≠ y := by
    rintro rfl
    exact (spin_neg.mp (J.finish.last F.flip hqx.symm)).skew h₂.rot.rot
  have hby : b ≠ y := by
    rintro rfl
    exact J.diagonal.skew (J.finish.toBase.cross F J.edge.sign h₂.rot.rot J.front.bc J.diff.symm)
  have h₃ := J.start.toBase.flip.cross F J.edge.sign h₁ hby hay
  have hqy : q ≠ y := by rintro rfl;exact J.across.skew h₃.rot
  have h₄ := J.finish.toBase.cross F J.edge.sign h₂.rot.rot hpy hqy
  have h₅ := H.mid_spin ha hp F.right hb (J.edge.side F.right hay hpy) h₃.rot
  exact h₄.skew (H.spin hp F.right hb hq h₅ J.diagonal)

lemma swap : Jump C e b q a p := ⟨J.frame,J.other,J.end_left,J.end_right,J.edge.ne⟩

end Jump
end

-- Seam
section
lemma Base.peer_tips (B : Base C a b) (he : e^2=1) :
    Tip C e a b ∨ Tip C e b a := by
  by_cases h : Tip C e a b
  · exact Or.inl h
  right
  have h₁ : ∃ z, Base C a z ∧ Spin e a b z := by
    by_contra! hn
    exact h ⟨B,he,fun _ F nz => (B.held.spin_or he B.left F.right B.right F.ne B.ne nz).resolve_right
      (hn _ F)⟩
  obtain ⟨z,F,hz⟩ := h₁
  refine ⟨B.flip,he,fun x G nx => ?_⟩
  apply (B.held.spin_or he B.right G.right B.left G.ne B.ne.symm nx).resolve_right
  intro ht
  have h' := B.held.spin B.left G.right B.right F.right ht.rot hz
  exact h'.skew (F.cross G he hz nx.symm h'.bc.symm)

lemma Base.common_tip (L : Step C e a p) (B : Base C a b) (F : Base C p b) :
    Tip C e a b := by
  rcases B.peer_tips L.sign with h|h
  · exact h
  exact ((L.side B.right B.ne F.ne).rot.rot.skew (h.last F.flip L.ne.symm)).elim

structure Seam (C : Finset Pt) (e : ℝ) (a b : Pt) : Prop extends Tip C e a b where
  opp : Tip C e b a

lemma Seam.swap (S : Seam C e a b) : Seam C e b a := ⟨S.opp,S.toTip⟩
lemma Jump.seam (J : Jump C e a p b q) : Seam C e a b := ⟨J.start,J.end_left⟩

lemma Tip.next_case (B : Tip C e a b) (P : Paired C) (L : Step C e a p) :
    Tip C (-e) p b ∨ ∃ q, Jump C e a p b q := by
  obtain ⟨q,F⟩ := P.tip (sign_neg L.sign) L.right
  by_cases h : b = q
  · rw [h];exact Or.inl F
  exact Or.inr ⟨q,P,L,B,F,h⟩

lemma Seam.next_jump (S : Seam C e a b) (P : Paired C) (L : Step C e a p) :
    ∃ q, Jump C e a p b q := by
  rcases S.toTip.next_case P L with F|h
  · exact ((P.skip_base L S.toBase).rot.rot.skew (S.opp.last F.toBase.flip L.ne.symm)).elim
  exact h

lemma Paired.shared (P : Paired C) (L : Step C e a p) :
    (∃ b, Tip C e a b ∧ Tip C (-e) p b) ∨ ∃ b q, Jump C e a p b q := by
  obtain ⟨b,B⟩ := P.tip L.sign L.left
  exact (B.next_case P L).imp (fun F => ⟨b,B,F⟩) (fun h => ⟨b,h⟩)

lemma Base.after (B : Base C b a) (P : Paired C) (L : Step C e a p) (h : ¬ Tip C e b a) :
    Base C b p := by
  have F := (B.peer_tips L.sign).resolve_left h
  rcases F.next_case P L with G|⟨q,J⟩
  · exact G.toBase.flip
  exact (h J.end_left).elim

lemma Paired.share_unique (P : Paired C) (L : Step C e a p) (B : Base C a b) :
    Base C p b ↔ ¬ Tip C e b a := by
  refine ⟨fun F h => ?_,fun h => (B.flip.after P L h).flip⟩
  exact (P.skip_base L B).rot.rot.skew (h.last F.flip L.ne.symm)
end

-- SeamCount
section
def bases (C : Finset Pt) := (C ×ˢ C).filter (fun p => Base C p.1 p.2)
def tips (C : Finset Pt) (e : ℝ) := (C ×ˢ C).filter (fun p => Tip C e p.1 p.2)
def seams (C : Finset Pt) (e : ℝ) := (C ×ˢ C).filter (fun p => Seam C e p.1 p.2)
def exposedSides (C : Finset Pt) (e : ℝ) := (seams C e).image Prod.fst

variable {m : Pt × Pt}
@[simp] lemma mem_bases : m ∈ bases C ↔ Base C m.1 m.2 :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_product.mpr ⟨h.left,h.right⟩,h⟩⟩
@[simp] lemma mem_tips : m ∈ tips C e ↔ Tip C e m.1 m.2 :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_product.mpr ⟨h.left,h.right⟩,h⟩⟩
@[simp] lemma mem_seams : m ∈ seams C e ↔ Seam C e m.1 m.2 :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_product.mpr ⟨h.left,h.right⟩,h⟩⟩

lemma mem_exposed : a ∈ exposedSides C e ↔ ∃ b, Seam C e a b := by
  simp [exposedSides]

lemma tips_inj : Set.InjOn (Prod.fst : Pt × Pt → Pt) ↑(tips C e) := by
  rintro ⟨a,b⟩ ha ⟨p,q⟩ hp h
  change a = p at h
  subst p
  exact Prod.ext rfl ((mem_tips.mp ha).unique (mem_tips.mp hp))

lemma exposed_size (C : Finset Pt) (e : ℝ) : (exposedSides C e).card = (seams C e).card :=
  card_image_of_injOn (tips_inj.mono (show ↑(seams C e) ⊆ (↑(tips C e) : Set (Pt × Pt))
    from fun _ h => mem_tips.mpr (mem_seams.mp h).toTip))

lemma Paired.tips (P : Paired C) (he : e^2=1) : (Erdos132.First.tips C e).card = C.card := by
  have h : (Erdos132.First.tips C e).image Prod.fst = C := by
    ext a
    simp only [mem_image,mem_tips]
    constructor
    · rintro ⟨p,F,rfl⟩
      exact F.left
    intro ha
    obtain ⟨b,F⟩ := P.tip he ha
    exact ⟨(a,b),F,rfl⟩
  exact (card_image_of_injOn tips_inj).symm.trans (congrArg card h)

lemma Paired.count (P : Paired C) (he : e^2=1) :
    (bases C).card + (seams C e).card = 2*C.card := by
  let A := Erdos132.First.tips C e
  let B := A.image Prod.swap
  have hB (p) : p ∈ B ↔ Tip C e p.2 p.1 := by
    cases p
    simp [B,A]
  have hu : A ∪ B = bases C := by
    ext p
    rw [mem_union,mem_bases,hB,show A = Erdos132.First.tips C e from rfl,mem_tips]
    exact ⟨fun h => h.elim Tip.toBase (fun F => F.toBase.flip),fun h => h.peer_tips he⟩
  have hi : A ∩ B = seams C e := by
    ext p
    rw [mem_inter,mem_seams,hB,show A = Erdos132.First.tips C e from rfl,mem_tips]
    exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.toTip,h.opp⟩⟩
  have ha : A.card = C.card := P.tips he
  have hb : B.card = A.card := card_image_of_injective _ Prod.swap_injective
  have h := card_union_add_card_inter A B
  rw [hu,hi, hb,ha] at h
  omega

lemma Top.pin_edges (T : Top X D s) :
    bases (active X D) = links (active X D) (active X D) D := by
  ext p
  rw [mem_bases,mem_links]
  exact ⟨fun B => ⟨B.left,B.right,T.at_pin (Subset.refl _) active_sub B B.left⟩,
    fun h => T.bar_base T.held active_sub h.1 h.2.1 h.2.2⟩

def components (X : Finset Pt) (D : ℝ) := (active X D).card - distMult X D

lemma Top.component_count (T : Top X D s) (he : e^2=1) :
    (seams (active X D) e).card = 2*components X D := by
  have h := T.pins_paired.count he
  rw [T.pin_edges,links_twice _ T.pos,active_eq] at h
  unfold components
  omega
end

-- SeamBars
section
lemma Seam.unique (S : Seam C e a b) (F : Seam C e a p) : b = p :=
  S.toTip.unique F.toTip

lemma Seam.free (S : Seam C e a b) (F : Seam C e p q) (hn : a ≠ p) (hm : b ≠ p) :
    ¬ Base C a p := by
  intro B
  have ht : a ≠ q := by
    rintro rfl
    exact hm (S.unique F.swap)
  have ht' : b ≠ q := by
    rintro rfl
    exact hn (S.swap.unique F.swap)
  have h := S.last B hm.symm
  have h' := S.toBase.cross F.toBase S.sign h ht ht'
  exact (S.held.spin S.left F.left S.right F.right h h').rot.skew (F.last B.flip ht)

lemma Top.pin_base (T : Top X D s) (ha : a ∈ X) (hb : b ∈ X) (h : dist a b = D) :
    Base (active X D) a b :=
  T.bar_base T.held active_sub (mem_pin ha hb h) (mem_pin' ha hb h) h

lemma Top.base_pin (T : Top X D s) (B : Base (active X D) a b) : dist a b = D :=
  T.at_pin (Subset.refl _) active_sub B B.left

lemma Top.seam_loose (T : Top X D s) (S : Seam (active X D) e a b)
    (F : Seam (active X D) e p q) (hn : a ≠ p) (hm : b ≠ p) :
    Loose X D s a b p q := by
  have ht : a ≠ q := by
    rintro rfl
    exact hm (S.unique F.swap)
  have ht' : b ≠ q := by
    rintro rfl
    exact hn (S.swap.unique F.swap)
  have ha := active_sub S.left
  have hb := active_sub S.right
  have hp := active_sub F.left
  have hq := active_sub F.right
  exact ⟨T,⟨ha,hb,hp,hq,T.base_pin S.toBase,T.base_pin F.toBase,hn,ht,hm,ht'⟩,
    T.cap _ ha _ hp (fun h => S.free F hn hm (T.pin_base ha hp h)),
    T.cap _ ha _ hq (fun h => S.free F.swap ht ht' (T.pin_base ha hq h)),
    T.cap _ hb _ hp (fun h => S.swap.free F hm hn (T.pin_base hb hp h)),
    T.cap _ hb _ hq (fun h => S.swap.free F.swap ht' ht (T.pin_base hb hq h))⟩

lemma Top.extra_seam (T : Top X D s) (he : e^2=1) (h : C.card < 2*components X D) :
    ∃ a b, Seam (active X D) e a b ∧ a ∉ C := by
  have h' : ¬exposedSides (active X D) e ⊆ C := by
    intro hs
    have := card_le_card hs
    rw [exposed_size,T.component_count he] at this
    omega
  obtain ⟨a,ha,hc⟩ := not_subset.mp h'
  obtain ⟨b,F⟩ := mem_exposed.mp ha
  exact ⟨a,b,F,hc⟩

lemma Top.three_seams (T : Top X D s) (he : e^2=1) (h : 3 ≤ components X D) :
    ∃ a b p q x y, Seam (active X D) e a b ∧ Seam (active X D) e p q ∧
      Seam (active X D) e x y ∧ Loose X D s a b p q ∧ Loose X D s a b x y ∧ Loose X D s p q x y := by
  obtain ⟨a,b,B,_⟩ := T.extra_seam (C:=∅) he (by simp;omega)
  obtain ⟨p,q,F,hp⟩ := T.extra_seam (C:={a,b}) he
    (lt_of_le_of_lt (show ({a,b}:Finset Pt).card ≤ 2 from by have := card_insert_le a ({b}:Finset Pt);simp at this;exact this) (by omega))
  simp only [mem_insert,mem_singleton,not_or] at hp
  obtain ⟨x,y,G,hx⟩ := T.extra_seam (C:={a,b,p,q}) he (by
    have : ({a,b,p,q}:Finset Pt).card ≤ 4 := by
      have := card_insert_le a ({b,p,q}:Finset Pt)
      have := card_insert_le b ({p,q}:Finset Pt)
      have : ({p,q}:Finset Pt).card ≤ 2 := by simpa using card_insert_le p ({q}:Finset Pt)
      omega
    omega)
  simp only [mem_insert,mem_singleton,not_or] at hx
  exact ⟨a,b,p,q,x,y,B,F,G,T.seam_loose B F (Ne.symm hp.1) (Ne.symm hp.2),
    T.seam_loose B G (Ne.symm hx.1) (Ne.symm hx.2.1),T.seam_loose F G (Ne.symm hx.2.2.1) (Ne.symm hx.2.2.2)⟩
end

-- ThreeBars
section
lemma loose_dot (a b p q : Pt) (hab : dist a b = D) (hpq : dist p q = D)
    (hap : dist a p ≤ s) (hbq : dist b q ≤ s) :
    D^2 - 2*s^2 ≤ inner ℝ (a-b) (p-q) := by
  have h : 2*inner ℝ (a-b) (p-q) = dist a q^2 + dist b p^2 - dist a p^2 - dist b q^2 := by
    simp only [inner_pt,PiLp.sub_apply,dist_sq_pt]
    ring
  linarith only [h, four_le a b p q,sq_cap hap,sq_cap hbq,
    congrArg (fun z => z^2) hab,congrArg (fun z => z^2) hpq]

lemma Loose.dot (F : Loose X D s a b p q) : |inner ℝ (a-b) (p-q)| ≤ 2*s^2-D^2 := by
  have hh := loose_dot a b q p F.ab ((dist_comm _ _).trans F.cd) F.ad_le F.bc_le
  rw [← neg_sub p q,inner_neg_right] at hh
  exact abs_le.mpr ⟨by linarith only [loose_dot a b p q F.ab F.cd F.ac_le F.bd_le],by linarith only [hh]⟩

lemma three_vectors (hd : 0 < D) (hx : ‖x‖ = D) (hy : ‖y‖ = D) (hz : ‖z‖ = D)
    (hxy : |inner ℝ x y| ≤ r) (hxz : |inner ℝ x z| ≤ r) (hyz : |inner ℝ y z| ≤ r) :
    D^2 ≤ 2*r := by
  have he := plane_gram x y z
  rw [hx,hy,hz] at he
  by_contra! h
  have hp := sq_pos_of_pos hd
  have hr : 0 ≤ r := (abs_nonneg _).trans hxy
  have aux {v : ℝ} (h' : |v| ≤ r) : 4*v^2 < D^2*D^2 := by
    have hh := (sq_lt_sq₀ (by positivity) hp.le).mpr
      (show 2*|v| < D^2 by linarith only [h,h'])
    rw [mul_pow,sq_abs] at hh
    linarith only [hh]
  have hu := mul_le_mul (mul_le_mul hxy hxz (abs_nonneg _) hr) hyz (abs_nonneg _) (mul_nonneg hr hr)
  rw [← abs_mul,← abs_mul] at hu
  have hk := mul_le_mul (mul_le_mul h.le h.le (by positivity) hp.le) h.le (by positivity)
    (mul_nonneg hp.le hp.le)
  linarith only [he,mul_lt_mul_of_pos_left (aux hxy) hp,mul_lt_mul_of_pos_left (aux hxz) hp,
    mul_lt_mul_of_pos_left (aux hyz) hp,(abs_le.mp hu).1,hk]

lemma Top.component_ratio (T : Top X D s) (h : 3 ≤ components X D) : 3*D^2 ≤ 4*s^2 := by
  obtain ⟨a,b,p,q,x,y,_,_,_,L,M,N⟩ := T.three_seams (e:=1) (by norm_num) h
  have h₁ := L.ab
  have h₂ := L.cd
  have h₃ := N.cd
  rw [dist_eq_norm] at h₁ h₂ h₃
  linarith only [three_vectors T.pos h₁ h₂ h₃ L.dot M.dot N.dot]

lemma Top.component_lower (T : Top X D s) (h : 3 ≤ components X D) : 0.866*D ≤ s := by
  refine le_of_sq_le_sq ?_ T.positive.le
  linarith only [T.component_ratio h,sq_nonneg D]

lemma Third.component_t (H : Third X D s t) (h : 3 ≤ components X D) (he : 2*s-D ≤ t) :
    D^2 < 2*t^2 := by
  have hl : 0.732*D ≤ t := by linarith only [H.component_lower h,he]
  linarith only [(sq_le_sq₀ (by have := H.pos;positivity) H.tpos.le).mpr hl,sq_pos_of_pos H.pos]
end

-- DiskCap
section
/-- A point in the part of a disk cut off by a chord, opposite the center. -/
structure DiskCap (z : Pt) (r e : ℝ) (a b x : Pt) : Prop where
  radius : 0 < r
  za : dist z a = r
  zb : dist z b = r
  zx : dist z x ≤ r
  front : Spin e z a b
  across : Spin e a x b

lemma spin_areas (e : ℝ) (z a x b : Pt) :
    e*turn z a x + e*turn z x b = e*turn z a b + e*turn a x b := by
  simp only [turn,det2,PiLp.sub_apply]
  ring

lemma spin_dot (e : ℝ) (z u a x b : Pt) :
    e*turn z a x*along z u b + e*turn z x b*along z u a =
      e*turn z a b*along z u x := by
  simpa only [← mul_assoc,mul_add] using congrArg (fun v => e*v) (area_relation z u a x b)

namespace DiskCap
variable (G : DiskCap z r e a b x)
include G

lemma rev : DiskCap z r (-e) b a x :=
  ⟨G.radius,G.zb,G.za,G.zx,G.front.rev,G.across.rev.rot⟩

lemma total : e*turn z a b < e*turn z a x + e*turn z x b := by
  rw [spin_areas]
  exact lt_add_of_pos_right _ G.across

lemma left : Spin e z a x := by
  have hp : 0 < e*turn z a b := G.front
  have ha := along_upper z a b
  have hx := along_upper z a x
  rw [G.za,G.zb] at ha
  rw [G.za] at hx
  have he := spin_dot e z a a x b
  rw [along_last,G.za] at he
  unfold Spin
  by_contra! h
  linarith only [he,mul_le_mul_of_nonpos_left ha h,mul_lt_mul_of_pos_right G.total
    (sq_pos_of_pos G.radius),mul_le_mul_of_nonneg_left (hx.trans
    (mul_le_mul_of_nonneg_left G.zx G.radius.le)) hp.le]

lemma right : Spin e z x b := spin_neg.mp G.rev.left

lemma below (hu : z ≠ u) (ha : dist u a ≤ r) (hb : dist u b ≤ r) :
    dist u x < r := by
  have h₁ := along_eq z u a
  have h₂ := along_eq z u b
  rw [G.za] at h₁
  rw [G.zb] at h₂
  have la : dist z u ^ 2 ≤ 2*along z u a := by linarith only [h₁,sq_cap ha]
  have lb : dist z u ^ 2 ≤ 2*along z u b := by linarith only [h₂,sq_cap hb]
  have hh : dist z u ^ 2 < 2*along z u x := by
    apply lt_of_mul_lt_mul_left _ (le_of_lt G.front)
    linarith only [spin_dot e z u a x b,
      mul_lt_mul_of_pos_right G.total (sq_pos_of_pos (dist_pos.mpr hu)),
      mul_le_mul_of_nonneg_left la (le_of_lt G.right),mul_le_mul_of_nonneg_left lb (le_of_lt G.left)]
  apply (sq_lt_sq₀ dist_nonneg G.radius.le).mp
  linarith only [hh,along_eq z u x,sq_cap G.zx]

end DiskCap

lemma cone_ne (ha : dist z a = r) (hb : dist z b = r) (hab : a ≠ b)
    (h : dist a b < 2*r) : turn z a b ≠ 0 := by
  intro he
  have hm := coords z a b
  have hu := along_eq z a b
  rw [he,ha,hb] at hm
  rw [ha,hb] at hu
  have hp := (sq_lt_sq₀ dist_nonneg (dist_nonneg.trans h.le)).mpr h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show along z a b ^2 = (r^2)^2 by linarith only [hm]) with k|k
  · linarith only [k,hu,sq_pos_of_pos (dist_pos.mpr hab)]
  linarith only [k,hu,hp]
end

-- Probe
section
structure Probe (X : Finset Pt) (D s r : ℝ) (a b c z : Pt) : Prop extends Top X D s where
  xa : a ∈ X
  xb : b ∈ X
  xc : c ∈ X
  ab : dist a b = D
  ac : dist a c = D
  zone : CloseGap D s r
  zb : dist z b = r
  zc : dist z c = r
  short : 12*dist a z < 5*D
  projection : ∃ k : ℝ, dist a z ≤ k*D ∧ k ≤ 1 ∧
    ∀ y, 2*along a z y = k*(along a b y + along a c y)

lemma Top.probe (T : Top X D s) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : dist a b = D) (hac : dist a c = D) (H : CloseGap D s r) :
    ∃ z, Probe X D s r a b c z := by
  have hbc := T.cap _ hb _ hc (T.no_triangle ha hb hc hab hac)
  let p := dist a (blend b c (1/2))
  let q := Real.sqrt (r^2-dist b c^2/4)
  have he : p^2 = D^2-dist b c^2/4 := midpoint_sq hab hac
  have hh := H.sq T
  have hi := (sq_lt_sq₀ T.positive.le T.pos.le).mpr T.gap
  have hf : q^2 = r^2-dist b c^2/4 := Real.sq_sqrt (by linarith only [hh,hi,sq_cap hbc,sq_nonneg D])
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  obtain ⟨hp,hl,ht,hu⟩ := inset_lengths H T (sq_cap hbc) dist_nonneg hq he hf
  let k := 1-q/p
  have hk : 0 ≤ k := sub_nonneg.mpr ((div_le_one hp).mpr ht.le)
  have hu' : k ≤ 1 := sub_le_self _ (div_nonneg hq hp.le)
  have h₁ : (1-k)*p = q := by unfold k;rw [sub_sub_cancel,div_mul_cancel₀ _ (show p ≠ 0 from hp.ne')]
  have h₂ : (1-k)^2*p^2+dist b c^2/4 = r^2 := by
    rw [← mul_pow,h₁,hf];ring
  let z := blend a (blend b c (1/2)) k
  have hz : dist a z = k*p := blend_length _ _ hk
  refine ⟨z,T,ha,hb,hc,hab,hac,H,(sq_eq_sq₀ dist_nonneg H.pos.le).mp ((inset_metric hab hac k).trans h₂),
    (sq_eq_sq₀ dist_nonneg H.pos.le).mp ?_,by linarith only [hu,h₁,hz],k,?_,hu',?_⟩
  · have ht := inset_metric hac hab k
    have e : blend c b (1/2) = blend b c (1/2) := by unfold blend; congr 1 <;> ring
    rw [e,dist_comm c b] at ht
    exact ht.trans h₂
  · exact hz.trans_le (mul_le_mul_of_nonneg_left hl hk)
  intro y
  simp only [z,along,inner_pt,PiLp.sub_apply,blend,mkPt_zero,mkPt_one]
  ring

namespace Probe
variable (F : Probe X D s r a b c z)
include F

lemma far : D-s ≤ dist a z := by
  linarith only [dist_triangle a z b,F.ab,F.zb,F.zone.le]

lemma clear (hn : b ≠ c) (hy : y ∈ active X D) (hay : dist a y ≤ s) :
    s^2*(D^2-s^2) < 2*D^2*(s^2-dist z y^2) := by
  have hp := F.pos
  by_cases h : a = y
  · rw [← h,dist_comm]
    have hu : 4*dist a z^2 < s^2*2 := by
      linarith only [(sq_lt_sq₀ (by positivity) (by positivity)).mpr F.short,
        F.strong_ratio,sq_pos_of_pos hp]
    linarith only [mul_lt_mul_of_pos_left hu (sq_pos_of_pos hp),sq_nonneg (s^2)]
  obtain ⟨k,hk,hk',he⟩ := F.projection
  have hh := along_eq a z y
  refine offset_deficit F.toTop F.far F.short hk hk' (sq_cap hay)
    (U:=along a b y+along a c y) (by linarith only [hh,he y]) ?_
  have h₁ := along_eq a b y
  have h₂ := along_eq a c y
  rw [F.ab] at h₁
  rw [F.ac] at h₂
  by_cases hby : dist b y = D
  · have hcy : dist c y ≠ D := fun e =>
      F.no_four F.xa (active_sub hy) F.xb F.xc h hn F.ab F.ac
        ((dist_comm _ _).trans hby) ((dist_comm _ _).trans e)
    rw [hby] at h₁
    linarith only [h₁,h₂,sq_cap (F.cap _ F.xc _ (active_sub hy) hcy)]
  linarith only [h₁,h₂,sq_cap (F.cap _ F.xb _ (active_sub hy) hby),
    sq_cap (F.bound _ F.xc _ (active_sub hy))]

lemma below (hn : b ≠ c) (hy : y ∈ active X D) (hay : dist a y ≤ s) : dist z y < r := by
  have hh := F.clear hn hy hay
  have ht := (sq_le_sq₀ F.zone.pos.le F.positive.le).mpr F.zone.le
  apply (sq_lt_sq₀ dist_nonneg F.zone.pos.le).mp
  apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
  linarith only [hh,F.zone.close,mul_le_mul_of_nonneg_left ht (sq_nonneg D)]

lemma one (he : r = s) (hy : y ∈ X) (hay : dist a y ≤ s) : dist z y < s := by
  subst r
  obtain ⟨k,hk,hk',hf⟩ := F.projection
  have hp := F.pos
  have hs := F.positive
  have h₁ := along_eq a b y
  have h₂ := along_eq a c y
  rw [F.ab] at h₁
  rw [F.ac] at h₂
  have ht : dist a y ^2 ≤ along a b y + along a c y := by
    linarith only [h₁,h₂,sq_cap (F.bound _ F.xb _ hy),sq_cap (F.bound _ F.xc _ hy)]
  have hk₀ : 0 < k := pos_of_mul_pos_left ((sub_pos.mpr F.gap).trans_le (F.far.trans hk)) hp.le
  have hn : dist z y^2 ≤ dist a z^2+(1-k)*s^2 := by
    linarith only [along_eq a z y,hf y,mul_le_mul_of_nonneg_left ht hk₀.le,
      mul_le_mul_of_nonneg_left (sq_cap hay) (sub_nonneg.mpr hk')]
  have lt : dist a z*D < s^2 := by
    linarith only [mul_lt_mul_of_pos_left F.short hp,F.strong_ratio,sq_pos_of_pos hp]
  apply (sq_lt_sq₀ dist_nonneg hs.le).mp
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [mul_le_mul_of_nonneg_right hn hp.le,mul_le_mul_of_nonneg_right hk (sq_nonneg s),
    mul_lt_mul_of_pos_left lt ((sub_pos.mpr F.gap).trans_le F.far)]

end Probe
end

-- CapSupport
section
lemma DiskCap.of_circle (hr : 0 < r) (ha : dist z a = r) (hb : dist z b = r)
    (hx : dist z x = r) (h : Spin e z a x) (h' : Spin e z x b) (ht : Spin e z a b) :
    DiskCap z r e a b x := by
  have ha' := strict_along_right (ha.trans hx.symm).le h.bc.symm
  have hb' := strict_along_right (hb.trans hx.symm).le h'.bc
  have he := spin_dot e z x a x b
  rw [along_last] at he
  refine ⟨hr,ha,hb,hx.le,ht,?_⟩
  unfold Spin
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (dist z x))
  have hs := congrArg (fun v => v*dist z x^2) (spin_areas e z a x b)
  linarith only [he,hs,mul_lt_mul_of_pos_left ha' (show 0 < e*turn z x b from h'),
    mul_lt_mul_of_pos_left hb' (show 0 < e*turn z a x from h)]

namespace Top
variable (T : Top X D s)
include T

lemma touch_cap (F : DiskCap z s e a b x)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hu : u ∈ X)
    (hu' : dist u x = D) : dist u a = D := by
  by_contra hn
  have hh (c) (hc : c ∈ X) (he : dist u c = D) (hg : b = c ∨ dist u b ≤ s) : False := by
    obtain ⟨y,H⟩ := T.probe hu hx hc hu' he T.close
    have hya := H.one rfl ha (T.cap _ hu _ ha hn)
    have hy : z ≠ y := by rintro rfl;exact hya.ne F.za
    have hyb : dist y b ≤ s := by
      rcases hg with rfl|h
      · exact H.zc.le
      exact (H.one rfl hb h).le
    exact H.zb.not_lt (F.below hy hya.le hyb)
  by_cases h : dist u b = D
  · exact hh b hb h (.inl rfl)
  exact hh x hx hu' (.inr (T.cap _ hu _ hb h))

lemma cap_both (F : DiskCap z s e a b x)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ active X D) :
    ∃ u ∈ active X D, dist u x = D ∧ dist u a = D ∧ dist u b = D := by
  obtain ⟨u,hu,he⟩ := active_support hx
  have hux := (dist_comm _ _).trans he
  exact ⟨u,hu,hux,T.touch_cap F ha hb (active_sub hx) (active_sub hu) hux,
    T.touch_cap F.rev hb ha (active_sub hx) (active_sub hu) hux⟩

lemma cap_misses (F : DiskCap z s e a b x) (hz : z ∈ rest X D)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ active X D) : dist z x < s := by
  obtain ⟨u,hu,h₁,h₂,h₃⟩ := T.cap_both F ha hb hx
  refine F.zx.lt_of_ne ?_
  intro h
  have he : ({a,x,b} : Finset Pt).card ≤ 2 := by
    apply circles_bound (r:=D) (s:=s) (active_ne_rest hu hz)
    · intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl <;> assumption
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact F.za
    · exact h
    exact F.zb
  simp [F.across.ab,F.across.bc,F.front.bc] at he

end Top
end

-- OuterContacts
section
lemma long_along (ha : dist z a = r) (hb : dist z b = r)
    (h : dist a b^2 < 2*r^2) : 0 < along z a b := by
  have := along_eq z a b
  rw [ha,hb] at this
  linarith only [h,this]

lemma three_on_circle (hr : 0 < r) (h : 2 < C.card)
    (h₁ : ∀ a ∈ C, dist z a = r) (h₂ : ∀ a ∈ C, ∀ b ∈ C, dist a b^2 < 2*r^2) :
    ∃ a ∈ C, ∃ b ∈ C, ∃ x ∈ C, DiskCap z r 1 a b x := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := choose_three h
  have dir (u v : Pt) (hu : u ∈ C) (hv : v ∈ C) (hne : u ≠ v) :
      Spin 1 z u v ∨ Spin 1 z v u := by
    have hn := cone_ne (h₁ _ hu) (h₁ _ hv) hne
      ((sq_lt_sq₀ dist_nonneg (by positivity)).mp (by linarith only [h₂ _ hu _ hv,sq_pos_of_pos hr]))
    simp only [Spin,one_mul,turn_swap z v,neg_pos]
    exact hn.lt_or_gt.symm
  have pick (u v w : Pt) (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C)
      (h : Spin 1 z u v) (h' : Spin 1 z v w) : ∃ a ∈ C, ∃ b ∈ C, ∃ x ∈ C, DiskCap z r 1 a b x := by
    refine ⟨u,hu,w,hw,v,hv,DiskCap.of_circle hr (h₁ _ hu) (h₁ _ hw) (h₁ _ hv) h h' ?_⟩
    have hp := add_pos
      (mul_pos (show 0 < 1*turn z u v from h) (long_along (h₁ _ hv) (h₁ _ hw) (h₂ _ hv _ hw)))
      (mul_pos (show 0 < 1*turn z v w from h') (long_along (h₁ _ hv) (h₁ _ hu) (h₂ _ hv _ hu)))
    rw [spin_dot,along_last] at hp
    exact pos_of_mul_pos_left hp (sq_nonneg _)
  rcases dir _ _ ha hb hab with k|k
  · rcases dir _ _ hb hc hbc with l|l
    · exact pick a b c ha hb hc k l
    rcases dir _ _ ha hc hac with f|f
    · exact pick a c b ha hc hb f l
    exact pick c a b hc ha hb f k
  rcases dir _ _ ha hc hac with l|l
  · exact pick b a c hb ha hc k l
  rcases dir _ _ hb hc hbc with f|f
  · exact pick b c a hb hc ha f l
  exact pick c b a hc hb ha f k

namespace Top
variable (T : Top X D s)
include T

lemma rest_two (hz : z ∈ rest X D) : (shell (active X D) z s).card ≤ 2 := by
  by_contra! hh
  obtain ⟨a,ha,b,hb,x,hx,F⟩ := three_on_circle T.positive hh
    (fun _ h => (mem_shell.mp h).2) (fun _ h _ k =>
      (sq_cap (T.bound _ (active_sub (shell_sub h)) _ (active_sub (shell_sub k)))).trans_lt T.strong_ratio)
  exact (T.cap_misses F hz (active_sub (shell_sub ha)) (active_sub (shell_sub hb))
    (shell_sub hx)).ne (mem_shell.mp hx).2

lemma center_cap (_hz : z ∈ rest X D) (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b)
    (hza : dist z a = s) (hzb : dist z b = s) :
    ∃ e, e^2=1 ∧ Spin e z a b :=
  dir_of_ne (cone_ne hza hzb hab ((T.bound _ ha _ hb).trans_lt
    (by linarith only [T.high,T.positive])))

lemma no_cap (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ innerEnds X D s)
    (hz : z ∈ singleEnd X D s) (F : DiskCap z s e a b x) : False := by
  obtain ⟨y,hy,h⟩ := active_support hx
  have hn : z ≠ y := fun e => (mem_sdiff.mp hz).2 (e ▸ hy)
  exact ((dist_comm _ _).trans h).not_lt
    (F.below hn (T.rest_limit (inner_rest hy) ha) (T.rest_limit (inner_rest hy) hb))

end Top
end

-- CornerPins
section
lemma twin_radius (hab : a ≠ b) (hcd : c ≠ d) (hac : dist a c = D) (had : dist a d = D)
    (hbc : dist b c = D) (hbd : dist b d = D) : dist a b^2 + dist c d^2 = 4*D^2 := by
  have ht : turn a b c * turn a b d < 0 :=
    lt_of_not_ge fun h => hcd (eq_of_radii_on_side hab (hac.trans had.symm)
      (hbc.trans hbd.symm) h)
  have hi : along a b c = along a b d := by
    have h₁ := along_eq a b c
    have h₂ := along_eq a b d
    rw [hac,hbc] at h₁
    rw [had,hbd] at h₂
    linarith only [h₁,h₂]
  have hx : along a b c = dist a b^2/2 := by
    have h₁ := along_eq a b c
    rw [hac,hbc] at h₁
    linarith only [h₁]
  have hu := coords a b c
  have hv := coords a b d
  have hw := coords_dist a b c d
  rw [hac,hx] at hu
  rw [had,← hi,hx] at hv
  rw [← hi,hx] at hw
  have he : turn a b c = -turn a b d := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show turn a b c ^ 2 = turn a b d ^ 2 by
      linarith only [hu,hv]) with e|e
    · rw [e] at ht
      exact (ht.not_ge (mul_self_nonneg _)).elim
    exact e
  rw [he] at hw
  have eq : dist a b^2 + dist c d^2 = 4*D^2 := by
    apply mul_left_cancel₀ (sq_pos_of_pos (dist_pos.mpr hab)).ne'
    linarith only [hw,hv]
  exact eq

lemma Bad.long_unique (T : Bad X D) (h : D^2 < 2*r^2) (ha : a ∈ X) (hb : b ∈ X)
    (hx : x ∈ X) (hy : y ∈ X) (hab : a ≠ b)
    (hxa : dist x a = r) (hxb : dist x b = r)
    (hya : dist y a = r) (hyb : dist y b = r) : x = y := by
  by_contra hn
  linarith only [twin_radius hn hab hxa hxb hya hyb,h,sq_cap (T.bound _ ha _ hb),
    sq_cap (T.bound _ hx _ hy)]

structure JoinS (X : Finset Pt) (D s e : ℝ) (z a b : Pt) : Prop extends Top X D s where
  hz : z ∈ rest X D
  va : a ∈ active X D
  vb : b ∈ active X D
  za : dist z a = s
  zb : dist z b = s
  sign : e^2=1
  front : Spin e z a b

namespace JoinS
variable (J : JoinS X D s e z a b)
include J

lemma rev : JoinS X D s (-e) z b a := ⟨J.toTop,J.hz,J.vb,J.va,J.zb,J.za,sign_neg J.sign,J.front.rev⟩
lemma ha : a ∈ X := active_sub J.va
lemma hb : b ∈ X := active_sub J.vb
lemma xz : z ∈ X := rest_sub J.hz
lemma ne : a ≠ b := J.front.bc

lemma uniq (K : JoinS X D s f w a b) : z = w :=
  J.long_unique J.strong_ratio J.ha J.hb J.xz K.xz J.ne J.za J.zb K.za K.zb

lemma fan_or_step :
    (∃ p, Base (active X D) p a ∧ Base (active X D) p b) ∨ Step (active X D) e a b := by
  by_cases h : ∃ p, Base (active X D) p a ∧ Base (active X D) p b
  · exact Or.inl h
  refine Or.inr ⟨J.held,J.sign,J.va,J.vb,J.ne,?_⟩
  intro x hx hax hbx
  apply (J.held.spin_or J.sign J.va J.vb hx J.ne hax hbx).resolve_right
  intro ht
  obtain ⟨u,hu,_,hua,hub⟩ := J.cap_both
    ⟨J.positive,J.za,J.zb,J.rest_limit J.hz (active_sub hx),J.front,ht⟩ J.ha J.hb hx
  exact h ⟨u,J.pin_base (active_sub hu) J.ha hua,J.pin_base (active_sub hu) J.hb hub⟩

lemma limit : dist a b ≤ s := by
  apply J.cap _ J.ha _ J.hb
  intro h
  rcases J.fan_or_step with ⟨p,F,G⟩|L
  · exact J.no_triangle (active_sub F.left) J.ha J.hb (J.base_pin F) (J.base_pin G) h
  exact J.pins_paired.no_side L (J.pin_base J.ha J.hb h)

lemma outer_or_fan (hy : z ∈ singleEnd X D s) :
    (∃ p, Base (active X D) p a ∧ Base (active X D) p b) ∨ Step (outer X D s) e a b := by
  rcases J.fan_or_step with h|L
  · exact Or.inl h
  refine Or.inr ⟨J.outer_held,J.sign,pin_outer J.va,pin_outer J.vb,J.ne,?_⟩
  intro x hx hax hbx
  rcases mem_union.mp hx with hv|hr
  · exact L.side hv hax hbx
  apply (J.outer_held.spin_or J.sign (pin_outer J.va) (pin_outer J.vb) hx J.ne hax hbx).resolve_right
  exact fun ht => J.no_cap J.ha J.hb hr hy
    ⟨J.positive,J.za,J.zb,J.rest_limit J.hz (outer_X hx),J.front,ht⟩

end JoinS

lemma Top.join_s (T : Top X D s) (hz : z ∈ rest X D) (ha : a ∈ active X D)
    (hb : b ∈ active X D) (hab : a ≠ b) (hza : dist z a = s) (hzb : dist z b = s) :
    ∃ e, JoinS X D s e z a b := by
  obtain ⟨e,he,h⟩ := T.center_cap hz (active_sub ha) (active_sub hb) hab hza hzb
  exact ⟨e,T,hz,ha,hb,hza,hzb,he,h⟩

lemma Top.no_both (T : Top X D s) (hz : z ∈ rest X D) (ha : a ∈ X) (hb : b ∈ X)
    (hab : dist a b = D) (hza : dist z a = s) (hzb : dist z b = s) : False := by
  obtain ⟨_,J⟩ := T.join_s hz (mem_pin ha hb hab) (mem_pin' ha hb hab)
    (ne_of_length hab T.pos) hza hzb
  exact T.gap.not_ge (hab.symm.trans_le J.limit)
end

-- BarCover
section
def hit (C : Finset Pt) (x a b : Pt) := x = a ∨ x = b ∨ Base C x a ∨ Base C x b

lemma Seam.hit_tip (S : Seam C e a b) (H : Tip C e x y) (h : hit C x a b) : y = a ∨ y = b := by
  have aux {p q : Pt} (F : Seam C e p q) (B : Base C x p) : y = p ∨ y = q := by
    rcases B.peer_tips H.sign with J|J
    · exact Or.inl (H.unique J)
    have he := J.unique F.toTip
    subst x
    exact Or.inl (H.unique F.opp)
  rcases h with rfl|rfl|h|h
  · exact Or.inr (H.unique S.toTip)
  · exact Or.inl (H.unique S.opp)
  · exact aux S h
  exact (aux S.swap h).symm

def touched (C : Finset Pt) (e : ℝ) (x : Pt) :=
  (exposedSides C e).filter (fun a => ∃ b, Seam C e a b ∧ hit C x a b)

lemma mem_touched (S : Seam C e a b) (h : hit C x a b) : a ∈ touched C e x :=
  mem_filter.mpr ⟨mem_exposed.mpr ⟨b,S⟩,b,S,h⟩

lemma Paired.touched_two (P : Paired C) (he : e^2=1) (x : Pt) : (touched C e x).card ≤ 2 := by
  by_cases hh : (touched C e x).Nonempty
  · obtain ⟨a,ha⟩ := hh
    obtain ⟨b,S,hx⟩ := (mem_filter.mp ha).2
    have hx' : x ∈ C := by
      rcases hx with rfl|rfl|h|h
      · exact S.left
      · exact S.right
      · exact h.left
      exact h.left
    obtain ⟨y,Y⟩ := P.tip he hx'
    have sub : touched C e x ⊆ {a,b} := by
      intro p hp
      obtain ⟨q,F,hp⟩ := (mem_filter.mp hp).2
      simp only [mem_insert,mem_singleton]
      rcases S.hit_tip Y hx with rfl|rfl <;> rcases F.hit_tip Y hp with h|h <;> subst_vars
      · exact .inl rfl
      · exact .inr (F.swap.unique S)
      · exact .inr rfl
      exact .inl (F.swap.unique S.swap)
    exact (card_le_card sub).trans card_le_two
  simp [not_nonempty_iff_eq_empty.mp hh]

lemma Top.untouched (T : Top X D s) (h : 3 ≤ components X D) (x y : Pt) (he : e^2=1) :
    ∃ a b, Seam (active X D) e a b ∧ ¬hit (active X D) x a b ∧ ¬hit (active X D) y a b := by
  have hh : (touched (active X D) e x ∪ touched (active X D) e y).card < 2*components X D := by
    have := T.pins_paired.touched_two he x
    have := T.pins_paired.touched_two he y
    exact (card_union_le _ _).trans_lt (by omega)
  obtain ⟨a,b,S,hn⟩ := T.extra_seam he hh
  exact ⟨a,b,S,fun u => hn (mem_union_left _ (mem_touched S u)),
    fun u => hn (mem_union_right _ (mem_touched S u))⟩

lemma Base.no_hit (B : Base C a b) (_S : Seam C e p q) (h : ¬hit C a p q) :
    a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q :=
  ⟨fun e => h (.inl e),fun e => h (.inr (.inl e)),fun e => h (.inr (.inr (.inl (e ▸ B)))),
    fun e => h (.inr (.inr (.inr (e ▸ B))))⟩

lemma Top.not_hit (T : Top X D s) (S : Seam (active X D) e p q)
    (hx : x ∈ X) (h : ¬hit (active X D) x p q) : dist x p ≤ s ∧ dist x q ≤ s :=
  ⟨T.cap _ hx _ (active_sub S.left) (fun e => h (.inr (.inr (.inl
    (T.pin_base hx (active_sub S.left) e))))),
   T.cap _ hx _ (active_sub S.right) (fun e => h (.inr (.inr (.inr
    (T.pin_base hx (active_sub S.right) e)))))⟩
end

-- Broad
section
/-- At least three nontrivial diameter components. -/
structure Broad (X : Finset Pt) (D s t : ℝ) : Prop extends Third X D s t where
  width : 3 ≤ components X D

lemma Top.no_iso (T : Top X D s) (h : 3 ≤ components X D)
    (ha : a ∈ X) (hb : b ∈ X) (hz : z ∈ X)
    (hab : dist a b = D) (hza : dist z a = s) (hzb : dist z b = s) : False := by
  obtain ⟨e,he,hf⟩ := dir_of_ne (cone_ne hza hzb (ne_of_length hab T.pos)
    (by linarith only [hab,T.high,T.positive]))
  obtain ⟨p,q,S,h₁,h₂⟩ := T.untouched h a z he
  obtain ⟨wap,waq,wbp,wbq⟩ := (T.pin_base ha hb hab).no_hit S h₁
  have kill (x : Pt) (hx : x ∈ active X D) (hz' : dist z x ≤ s) (ht : e*turn a b x < 0) : False := by
    have F : DiskCap z s e a b x := ⟨T.positive,hza,hzb,hz',hf,
      by rwa [Spin,turn_swap,mul_neg,neg_pos]⟩
    obtain ⟨u,hu,_,hua,hub⟩ := T.cap_both F ha hb hx
    exact T.no_triangle (active_sub hu) ha hb hua hub hab
  have h' := T.not_hit S hz h₂
  rcases (T.lens ha hb hab).cut he (active_sub S.left) (active_sub S.right)
      wap.symm wbp.symm waq.symm wbq.symm (T.base_pin S.toBase).ge with hl|hl
  · exact kill q S.right h'.2 hl.2
  exact kill p S.left h'.1 hl.1

lemma Top.far_strip (T : Top X D s) (h : 3 ≤ components X D)
    (B : Base (active X D) a b) (x : Pt) (he : e^2=1) :
    ∃ p q, Seam (active X D) e p q ∧ Spin e a p b ∧ ¬hit (active X D) a p q ∧
      ¬hit (active X D) x p q := by
  obtain ⟨p,q,S,h₁,h₂⟩ := T.untouched h a x he
  obtain ⟨wap,waq,wbp,wbq⟩ := B.no_hit S h₁
  rcases (T.lens (active_sub B.left) (active_sub B.right) (T.base_pin B)).cut he
      (active_sub S.left) (active_sub S.right) wap.symm wbp.symm waq.symm wbq.symm
      (T.base_pin S.toBase).ge with hl|hl
  · have aux (y) (hh : ¬hit (active X D) y p q) : ¬hit (active X D) y q p := by
      unfold hit at *;tauto
    exact ⟨q,p,S.swap,by rw [Spin,turn_swap,mul_neg,neg_pos];exact hl.2,aux a h₁,aux x h₂⟩
  exact ⟨p,q,S,by rw [Spin,turn_swap,mul_neg,neg_pos];exact hl.1,h₁,h₂⟩

namespace Broad
variable (G : Broad X D s t)
include G

lemma side_lt (L : Step (active X D) e a x) : dist a x < s := by
  obtain ⟨b,B⟩ := G.pins_paired.pair L.left
  obtain ⟨p,q,S,hk,h₁,h₂⟩ := G.far_strip G.width B x L.sign
  have hh := G.not_hit S (active_sub B.left) h₁
  have h₃ := L.side S.left hk.ab (fun h => h₂ (.inl h))
  have hb : dist a p < dist a b := by rw [G.base_pin B];exact hh.1.trans_lt G.gap
  exact ((G.pins_paired.toMutual.incline_dir B.left L.right S.left B.right h₃ hk
    ⟨b,B.right,hb⟩).resolve_right hb.asymm).trans_le hh.1

lemma side (L : Step (active X D) e a x) : dist a x ≤ t :=
  G.cap_t (active_sub L.left) (active_sub L.right) (G.side_lt L)

lemma shared (ha : a ∈ X) (hb : b ∈ X) (hu : u ∈ X)
    (hua : dist u a = D) (hub : dist u b = D) : dist a b ≤ t := by
  by_cases hab : a = b
  · rw [hab,dist_self];exact G.tpos.le
  have A := G.pin_base hu ha hua
  have B := G.pin_base hu hb hub
  obtain ⟨e,he,h⟩ := dir_of_ne (G.held.general A.right B.right A.left hab A.ne.symm B.ne.symm)
  obtain ⟨p,q,S,hk,h₁,h₂⟩ := G.far_strip G.width A.flip u he
  have hp := (G.not_hit S ha h₁).1
  have hu' := (G.not_hit S hu h₂).1
  have hup := hu'.trans_lt G.gap
  have hbp : b ≠ p := by rintro rfl;exact hup.ne hub
  have h₃ : Spin e a b p := by
    apply (G.held.spin_or he A.right B.right S.left hab hk.ab hbp).resolve_right
    intro h'
    have h₄ := G.held.mid_spin A.right S.left B.right A.left h' h
    rcases G.pins_paired.toMutual.incline_dir A.left A.right S.left B.right hk.rot.rot h₄.rot.rot
      ⟨a,A.right,hup.trans_eq hua.symm⟩ with k|k
    · exact hup.not_ge (hua.symm.trans_le k.le)
    exact hup.not_ge (hub.symm.trans_le k.le)
  have ht := (hp.trans_lt G.gap).trans_eq ((dist_comm a u).trans hua).symm
  exact G.cap_t ha hb (((G.pins_paired.toMutual.incline_dir A.right B.right S.left A.left
    h₃ hk ⟨u,A.left,ht⟩).resolve_right ht.asymm).trans_le hp)

lemma mixed (ha : a ∈ X) (hb : b ∈ X) (hz : z ∈ X) (hab : dist a b = D)
    (haz : dist a z = s) : dist b z ≤ t := by
  have hn : dist b z ≠ s := fun h => G.no_iso G.width ha hb hz hab
    ((dist_comm _ _).trans haz) ((dist_comm _ _).trans h)
  have hm : dist b z ≠ D := fun h => G.lt.not_ge
    (haz.symm.trans_le (G.shared ha hz hb ((dist_comm _ _).trans hab) h))
  exact G.cap_t hb hz ((G.cap _ hb _ hz hm).lt_of_ne hn)

lemma joined (J : JoinS X D s e z a b) : dist a b ≤ t := by
  rcases J.fan_or_step with ⟨u,A,B⟩|L
  · exact G.shared J.ha J.hb (active_sub A.left) (G.base_pin A) (G.base_pin B)
  exact G.side L

end Broad
end

-- Rack
section
/-- An induced diameter matching on a subset of the points. -/
structure Rack (X C : Finset Pt) (D : ℝ) : Prop extends Bad X D where
  sub : C ⊆ X
  alone : ∀ ⦃x⦄, x ∈ C → ∃! y, y ∈ C ∧ dist x y = D

lemma Top.rack (T : Top X D s) (_he : e^2=1) : Rack X (exposedSides (active X D) e) D := by
  constructor
  · exact T.toBad
  · intro a ha
    obtain ⟨_,S⟩ := mem_exposed.mp ha
    exact active_sub S.left
  intro a ha
  obtain ⟨b,S⟩ := mem_exposed.mp ha
  refine ⟨b,⟨mem_exposed.mpr ⟨a,S.swap⟩,T.base_pin S.toBase⟩,?_⟩
  intro c hc
  obtain ⟨d,F⟩ := mem_exposed.mp hc.1
  by_contra hn
  exact S.free F (ne_of_length hc.2 T.pos) (Ne.symm hn)
    (T.pin_base (active_sub S.left) (active_sub F.left) hc.2)

namespace Rack
variable (G : Rack X C D)
include G
lemma pin : C ⊆ active X D := by
  intro a ha
  obtain ⟨b,⟨hb,h⟩,_⟩ := G.alone ha
  exact mem_pin (G.sub ha) (G.sub hb) h

lemma held_core : Held C := G.held.subset G.pin

lemma count (ha : a ∈ C) : (shell C a D).card = 1 := by
  obtain ⟨b,hb,h⟩ := G.alone ha
  apply card_eq_one.mpr
  exact ⟨b,eq_singleton_iff_unique_mem.mpr ⟨mem_shell.mpr hb,fun y hy => h y (mem_shell.mp hy)⟩⟩

lemma circuit : 2*distMult C D = C.card := by
  have he : ∑ a ∈ C, (shell C a D).card = ∑ _a ∈ C, 1 :=
    sum_congr rfl fun _ ha => G.count ha
  unfold shell at he
  rw [sum_const,smul_eq_mul,mul_one,← two_mul_edgeCount_eq_sum_deg C D G.pos] at he
  exact he

lemma half_bound (ha : a ∈ C) (hb : b ∈ C) (h : dist a b = D) :
    2*steps C a b ≤ C.card := by
  let A := arc C a b
  have he : distMult A D = 0 := by
    apply empty_mult G.pos
    intro x hx y hy hxy
    have h' := (G.lens (G.sub ha) (G.sub hb) h).cut_aux (by norm_num : (-1:ℝ)^2=1)
      (G.sub (arc_sub hx)) (G.sub (arc_sub hy)) (mem_arc_ne hx).1 (mem_arc_ne hx).2
      (mem_arc_ne hy).1 (mem_arc_ne hy).2 hxy.ge (mem_bank.mp hx).2.le
    exact h'.asymm (mem_bank.mp hy).2
  have hu : 0 < distMult (C \ A) D := by
    have ha' : a ∈ C \ A := mem_sdiff.mpr ⟨ha,fun h => (mem_arc_ne h).1 rfl⟩
    have hb' : b ∈ C \ A := mem_sdiff.mpr ⟨hb,fun h => (mem_arc_ne h).2 rfl⟩
    exact distMult_pos_of_mem_distSet (h ▸ realize ha' hb' (ne_of_length h G.pos))
  have hm : betweenCount A C D = A.card := by
    rw [betweenCount,sum_congr rfl (fun _ hx => G.count (arc_sub hx)),sum_const,smul_eq_mul,mul_one]
  have sub : A ⊆ C := arc_sub
  have hh := split_mult sub G.pos
  have hh' := G.circuit
  rw [between_comm,between_sum _ _ _ _ sub,between_self _ G.pos,between_comm] at hm
  change 2*(A.card+1) ≤ C.card
  omega

lemma half (ha : a ∈ C) (hb : b ∈ C) (h : dist a b = D) :
    2*steps C a b = C.card := by
  have := G.half_bound ha hb h
  have := G.half_bound hb ha ((dist_comm _ _).trans h)
  have := G.held_core.complement ha hb (ne_of_length h G.pos)
  omega

lemma leaf (ha : a ∈ C) (hb : b ∈ C) (h : dist a b = D) : Leaf X C D a b := by
  have hc (x) (hx : x ∈ C) : ∃ y ∈ X, dist x y = D := (mem_active.mp (G.pin hx)).2
  refine ⟨⟨G.pos,G.sub,ha,hb,h,fun _ hx => G.bound _ (G.sub hx),hc⟩,?_⟩
  exact fun _ hz he => (G.alone ha).unique ⟨hz,he⟩ ⟨hb,h⟩

lemma step_D {p : ℕ → Pt} {m : ℕ} (A : Walk C p) (h : C.card = 2*m) (i : ℕ) :
    dist (p i) (p (i+m)) = D := by
  have := A.size
  obtain ⟨b,⟨hb,he⟩,_⟩ := G.alone (A.mem i)
  have hk := G.half (A.mem i) hb he
  have hi := A.forward (j:=m) i (by omega) (by omega)
  rw [A.held.step_injective (A.mem i) (A.mem _) hb hi.1 (ne_of_length he G.pos) (by omega),he]

end Rack
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

variable {i j k m : ℕ} {p : ℕ → Pt}
-- RackWidth
section
namespace Rack
variable (G : Rack X C D)
include G

lemma near_cap (T : Third X D s t) (A : Walk C p) (h : C.card = 2*m)
    (hi : i < j) (hj : j+1 < i+m) : dist (p i) (p j) ≤ t := by
  have he := G.step_D A h i
  have hl := G.leaf (A.mem _) (A.mem _) he
  have hn : dist (p i) (p (j+1)) < D := by
    apply lt_of_le_of_ne (G.bound _ (G.sub (A.mem _)) _ (G.sub (A.mem _)))
    intro hh
    exact (A.step hj (by omega)).1 (hl.unique _ (A.mem _) hh)
  have hs := T.cap _ (G.sub (A.mem _)) _ (G.sub (A.mem _)) hn.ne
  have h' : Mutual C := by
    intro a ha
    obtain ⟨b,⟨hb,e⟩,_⟩ := G.alone ha
    exact ⟨b,hb,ne_of_length e G.pos,fun _ hz => (G.bound _ (G.sub hz) _ (G.sub hb)).trans_eq e.symm⟩
  have hk := h'.incline (A.mem i) (A.mem j) (A.mem (j+1)) (A.mem (i+m))
    (A.order hi (by omega) (by omega)) (A.order (by omega) hj (by omega))
    ⟨_,A.mem (i+m),hn.trans_eq he.symm⟩
  exact T.cap_t (G.sub (A.mem _)) (G.sub (A.mem _))
    ((hk.resolve_right (hn.trans_eq he.symm).asymm).trans_le hs)

lemma four_sides (T : Third X D s t) (A : Walk C p) (h : C.card = 2*m)
    (hi : i+1 < j) (hj : j+1 < i+m) :
    dist (p i) (p j) ≤ t ∧ dist (p i) (p (j+m)) ≤ t ∧
    dist (p (i+m)) (p j) ≤ t ∧ dist (p (i+m)) (p (j+m)) ≤ t := by
  refine ⟨G.near_cap T A h (by omega) hj,?_,?_,G.near_cap T A h (by omega) (by omega)⟩
  · rw [dist_comm,← A.period i]
    exact G.near_cap T A h (by omega) (by omega)
  rw [dist_comm]
  exact G.near_cap T A h (by omega) (by omega)

lemma large (T : Third X D s t) (h : C.card = 2*m) (hh : 4 ≤ m) : D^2 ≤ 2*t^2 := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨p,A,_⟩ := G.held_core.walk (by omega) ha
  obtain ⟨h₁,h₂,h₃,h₄⟩ := G.four_sides T A h (i:=0) (j:=2) (by omega) (by omega)
  have ht := four_le (p 0) (p (0+m)) (p 2) (p (2+m))
  rw [G.step_D A h 0,G.step_D A h 2] at ht
  linarith only [ht,sq_cap h₁,sq_cap h₂,sq_cap h₃,sq_cap h₄]

end Rack

lemma Third.four_width (G : Third X D s t) (h : 4 ≤ components X D) : D^2 ≤ 2*t^2 :=
  (G.rack (e:=1) (by norm_num)).large G
    ((exposed_size _ _).trans (G.component_count (by norm_num))) h
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
-- OuterCount
section
lemma pin_disjoint (X : Finset Pt) (D s : ℝ) : Disjoint (active X D) (innerEnds X D s) :=
  disjoint_left.mpr (fun _ hv hr => active_inner_out hv hr)

lemma outer_card (X : Finset Pt) (D s : ℝ) :
    (outer X D s).card = (active X D).card + (innerEnds X D s).card :=
  card_union_of_disjoint (pin_disjoint X D s)

namespace Top
variable (T : Top X D s)
include T

lemma base_outer (ha : a ∈ active X D) :
    Base (outer X D s) a b ↔ Base (active X D) a b := by
  rw [← mem_peers,← mem_peers,T.pin_peers ha T.outer_held pin_outer outer_X,
    T.pin_peers ha T.held (Subset.refl _) active_sub]

lemma tip_outer (ha : a ∈ active X D) :
    Tip (outer X D s) e a b ↔ Tip (active X D) e a b :=
  ⟨fun B => ⟨(T.base_outer ha).mp B.toBase,B.sign,
    fun _ F => B.last ((T.base_outer ha).mpr F)⟩,
   fun B => ⟨(T.base_outer ha).mpr B.toBase,B.sign,
    fun _ F => B.last ((T.base_outer ha).mp F)⟩⟩

lemma seam_outer (ha : a ∈ active X D) :
    Seam (outer X D s) e a b ↔ Seam (active X D) e a b := by
  constructor
  · intro S
    have B := (T.tip_outer ha).mp S.toTip
    exact ⟨B,(T.tip_outer B.right).mp S.opp⟩
  intro S
  exact ⟨(T.tip_outer ha).mpr S.toTip,(T.tip_outer S.right).mpr S.opp⟩

lemma inner_mate (ha : a ∈ innerEnds X D s) (B : Base (outer X D s) a b) :
    b ∈ innerEnds X D s ∧ dist a b = s := by
  have h : b ∈ innerEnds X D s := (mem_union.mp B.right).resolve_left
    (fun hv => active_inner_out ((T.base_outer hv).mp B.flip).right ha)
  obtain ⟨c,hc,hac⟩ := active_support ha
  exact ⟨h,(T.rest_limit (inner_rest ha) (inner_X h)).antisymm
    (hac.symm.trans_le (B.left_le (inner_outer hc)))⟩

lemma outer_bases :
    bases (outer X D s) =
      bases (active X D) ∪ links (innerEnds X D s) (innerEnds X D s) s := by
  ext m
  rw [mem_bases,mem_union,mem_bases,mem_links]
  constructor
  · intro B
    rcases mem_union.mp B.left with ha|ha
    · exact .inl ((T.base_outer ha).mp B)
    exact .inr ⟨ha,T.inner_mate ha B⟩
  rintro (B|⟨ha,hb,h⟩)
  · exact (T.base_outer B.left).mpr B
  exact ⟨T.outer_held,inner_outer ha,inner_outer hb,ne_of_length h T.positive,
    fun _ hx => (T.rest_limit (inner_rest ha) (outer_X hx)).trans_eq h.symm,
    fun _ hx => (T.rest_limit (inner_rest hb) (outer_X hx)).trans_eq h.symm⟩

lemma outer_count (he : e^2=1) :
    (seams (outer X D s) e).card + 2*distMult (rest X D) s =
      (seams (active X D) e).card + 2*(innerEnds X D s).card := by
  have hd : Disjoint (bases (active X D)) (links (innerEnds X D s) (innerEnds X D s) s) :=
    disjoint_left.mpr (fun _ h k => active_inner_out (mem_bases.mp h).left (mem_links.mp k).1)
  have h := T.outer_paired.count he
  have h' := T.pins_paired.count he
  rw [T.outer_bases,card_union_of_disjoint hd,outer_card,links_twice _ T.positive,
    show distMult (innerEnds X D s) s = distMult (rest X D) s from active_eq _ _] at h
  omega

end Top
end
end

end

end Erdos132.First
