module

public import Erdos132.Finite.S01Counterexample

@[expose] public section

/-! ## Part I. All finite sets of cardinality at least five -/
namespace Erdos132.First

open Finset Matematyka.Erdos132
open scoped Classical

noncomputable section

-- Even
section
structure EvenTight (W : Finset Pt) (P : Finset ℝ) (p : ℕ → Pt) (m : ℕ) (D t : ℝ) : Prop
    extends Tight W P p m D where
  two : 2 ≤ m
  even : W.card = 2*m
  second : t ∈ P
  lt : t < D
  cap : ∀ d ∈ P, d ≠ D → d ≤ t

variable {W : Finset Pt} {P : Finset ℝ} {p : ℕ → Pt} {m i j k : ℕ} {D t d : ℝ}

namespace EvenTight
variable (H : EvenTight W P p m D t)
include H

lemma near (h : m-1 ≤ rankD P d) : t ≤ d := by
  by_contra! hlt
  have := rank_step H.second hlt
  have := rank_step H.top H.lt
  have := rank_cap P D
  have := H.palette
  omega

lemma opp_symm (i : ℕ) : dist (p (i+m)) (p (i+m+m)) = dist (p i) (p (i+m)) := by
  rw [H.walk.skip (show i+m+m = i+W.card by rw [H.even]; omega),dist_comm]

lemma smaller_base (i : ℕ) (h : dist (p i) (p (i+m)) = t) :
    Base W (p i) (p (i+m)) := by
  have hm := H.two
  have hw := H.even
  have hn := (H.walk.forward i (j := m) (by omega) (by omega)).1
  have aux (j : ℕ) (h' : dist (p j) (p (j+m)) = t) (z : Pt) (hz : z ∈ W) :
      dist (p j) z ≤ t := by
    by_cases he : p j = z
    · rw [he,dist_self]; exact (H.spread.positive _ H.second).le
    apply H.cap _ (H.spread.cover _ (H.walk.mem _) _ hz he)
    intro hD
    have hd := H.opposite_of_active j (mem_active.mpr ⟨H.walk.mem _,z,hz,hD⟩)
    exact H.lt.ne (h'.symm.trans hd)
  refine ⟨H.walk.held,H.walk.mem _,H.walk.mem _,hn,?_,?_⟩
  · rw [h]; exact aux i h
  · rw [h]; exact aux (i+m) ((H.opp_symm i).trans h)

lemma near_side (B : Base W (p i) (p (i+m))) : t ≤ dist (p (i+1)) (p (i+m)) := by
  have hm := H.two
  have hw := H.even
  have hr := H.walk.tail H.spread B (j := i+1) (by omega) (by omega) (by omega)
  exact H.near (by omega)

lemma advance (B : Base W (p i) (p (i+m))) :
    2*t < dist (p i) (p (i+m)) + dist (p (i+1)) (p (i+1+m)) := by
  have hm := H.two
  have hw := H.even
  have hl := H.near_side B
  have hb : Base W (p (i+m)) (p (i+m+m)) := by
    rw [H.walk.skip (show i+m+m = i+W.card by omega)]
    exact B.flip
  have hr := H.near_side hb
  rw [H.walk.skip (show i+m+m = i+W.card by omega),show i+m+1 = i+1+m by omega] at hr
  have hh := (H.walk.cross (i := i) (j := i+1) (k := i+m) (l := i+1+m)
    (by omega) (by omega) (by omega) (by omega)).2
  linarith only [hl,hr,hh]

lemma after_missing (h : dist (p i) (p (i+m)) = t) :
    dist (p (i+1)) (p (i+1+m)) = D := by
  have hl := H.advance (H.smaller_base i h)
  have hm := H.two
  have hw := H.even
  have hn := (H.walk.forward (i+1) (j := m) (by omega) (by omega)).1
  by_contra he
  have h' := H.cap _ (H.spread.cover _ (H.walk.mem _) _ (H.walk.mem _) hn) he
  linarith only [hl,h,h']

lemma before_gap (h : dist (p i) (p (i+m)) = D)
    (hl : dist (p (i+1)) (p (i+1+m)) < t) :
    dist (p i) (p (i+m-1)) = D := by
  have hm := H.two
  have hw := H.even
  have hs := H.palette
  have A := H.walk
  have hn := (A.forward (i+1) (j := m) (by omega) (by omega)).1
  have hr := H.spread.cover _ (A.mem _) _ (A.mem _) hn
  have hm' : 3 ≤ m := by
    have hb : 0 < rankD P (dist (p (i+1)) (p (i+1+m))) :=
      card_pos.mpr ⟨_,mem_filter.mpr ⟨hr,le_refl _⟩⟩
    have := rank_step H.second hl
    have := rank_step H.top H.lt
    have := rank_cap P D
    omega
  by_contra h₁
  have h₂ : dist (p (i+1)) (p (i+m)) ≠ D := by
    intro h'
    have he := H.opposite_of_active (i+1)
      (mem_active.mpr ⟨A.mem _,_,A.mem _,h'⟩)
    exact hl.not_ge (H.lt.le.trans_eq he.symm)
  have hh₁ := H.cap _ (H.spread.cover _ (A.mem _) _ (A.mem _)
    (A.step (i := i) (j := i+m-1) (by omega) (by omega)).1) h₁
  have hh₂ := H.cap _ (H.spread.cover _ (A.mem _) _ (A.mem _)
    (A.step (i := i+1) (j := i+m) (by omega) (by omega)).1) h₂
  have cross := (A.cross (i := i) (j := i+1) (k := i+m-1) (l := i+m)
    (by omega) (by omega) (by omega) (by omega)).2
  rw [dist_comm (p (i+m)) (p i)] at cross
  have hd := H.advance (H.base h)
  have ht := A.interior H.spread (H.base h) (j := i+1) (k := i+m-1)
    (by omega) (by omega) (by omega) (by omega)
  have hlt : dist (p (i+1)) (p (i+m-1)) < dist (p (i+1)) (p (i+1+m)) := by
    linarith only [hh₁,hh₂,cross,hd]
  exact hl.not_ge (H.near (by have := rank_step hr hlt; omega))

end EvenTight
end

section
variable {W : Finset Pt} {P : Finset ℝ} {p : ℕ → Pt} {m i j k : ℕ}
    {D t r : ℝ} {v : Pt}
-- Mutual
section
namespace EvenTight
variable (H : EvenTight W P p m D t)
include H

lemma after_top (h : dist (p i) (p (i+m)) = D) :
    t ≤ dist (p (i+1)) (p (i+1+m)) := by
  by_contra! hl
  have hm := H.two
  have hw := H.even
  have h₁ := H.before_gap h hl
  have hl' : dist (p (i+m+1)) (p (i+m+1+m)) < t := by
    rw [show i+m+1=i+1+m by omega,H.opp_symm]
    exact hl
  have h₂ := H.before_gap ((H.opp_symm i).trans h) hl'
  have h₃ := (H.walk.cross (i := i) (j := i+m-1) (k := i+m) (l := i+m+m-1)
    (by omega) (by omega) (by omega) (by omega)).1
  linarith only [h₁,h₂,h₃,h,H.limit (i+m-1) (i+m+m-1)]

lemma either_length (h : p 0 ∈ active W D) (i : ℕ) :
    dist (p i) (p (i+m)) = D ∨ dist (p i) (p (i+m)) = t := by
  induction i with
  | zero => exact Or.inl (H.opposite_of_active _ h)
  | succ i ih =>
    rcases ih with hd | ht
    · by_cases h' : dist (p (i+1)) (p (i+1+m)) = D
      · exact Or.inl h'
      have hm := H.two
      have hw := H.even
      have hn := (H.walk.forward (i+1) (j := m) (by omega) (by omega)).1
      exact Or.inr (le_antisymm (H.cap _ (H.spread.cover _ (H.walk.mem _) _
        (H.walk.mem _) hn) h') (H.after_top hd))
    · exact Or.inl (H.after_missing ht)

lemma all_paired (h : p 0 ∈ active W D) : Mutual W := by
  intro x hx
  obtain ⟨i,_,_,rfl⟩ := H.walk.onto 0 hx
  have B : Base W (p i) (p (i+m)) := (H.either_length h i).elim H.base (H.smaller_base _)
  refine ⟨p (i+m),B.right,B.ne,?_⟩
  intro z hz
  rw [dist_comm z]
  exact B.right_le hz

end EvenTight

lemma Held.mutual (H : Held W) (hW : 2 ≤ W.card) (S : Spread W P)
    (h : 2 * P.card ≤ W.card) : Mutual W := by
  obtain ⟨x,y,B,hmax⟩ := H.base hW
  obtain ⟨p,A,hp⟩ := H.walk hW B.left
  let D := dist x y
  have hD : D ∈ P := S.cover _ B.left _ B.right B.ne
  have T : Tight W P p P.card D := ⟨A,S,rfl,h,hD,hmax⟩
  have ht : p 0 ∈ active W D := by
    rw [hp]
    exact mem_active.mpr ⟨B.left,y,B.right,rfl⟩
  have hw := T.range
  rcases h.eq_or_lt with h | h
  · by_cases hm : 2 ≤ P.card
    · have hne : (P.erase D).Nonempty := by rw [← card_pos,card_erase_of_mem hD]; omega
      let t := (P.erase D).max' hne
      obtain ⟨htD,htP⟩ := mem_erase.mp (show t ∈ P.erase D from max'_mem _ _)
      by_cases hlt : t < D
      · have E : EvenTight W P p P.card D t :=
          ⟨T,hm,h.symm,htP,hlt,fun _ hd hne => le_max' _ _ (mem_erase.mpr ⟨hne,hd⟩)⟩
        exact E.all_paired ht
      have hlt' : D < t := lt_of_le_of_ne (le_of_not_gt hlt) htD.symm
      have hw' : W.card ≤ 2 * (P.erase t).card + 1 := by
        apply H.altman
        refine ⟨fun _ hd => S.positive _ (mem_erase.mp hd).2,?_⟩
        exact fun _ ha _ hb hn => mem_erase.mpr
          ⟨((hmax _ ha _ hb).trans_lt hlt').ne,S.cover _ ha _ hb hn⟩
      rw [card_erase_of_mem htP] at hw'
      omega
    have hc : W.card = 2 := by omega
    have he : W = {x,y} := (eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨B.left,singleton_subset_iff.mpr B.right⟩)
      (by rw [hc,card_pair B.ne])).symm
    intro a ha
    rw [he] at ha
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨y,B.right,B.ne,fun _ hz => hmax _ hz _ B.right⟩
    have hh := mem_singleton.mp ha
    rw [hh]
    exact ⟨x,B.left,B.ne.symm,fun _ hz => (hmax _ hz _ B.left).trans_eq (dist_comm _ _)⟩
  · exact T.odd (by omega) ht

lemma Mutual.arc_limit (M : Mutual W) (hr : 0 < r)
    (h : ∀ x ∈ W, ∀ y ∈ W, dist x y ≤ r) (hv : v ∉ W) : (shell W v r).card ≤ 2 := by
  apply arc_bound hr v
  · exact fun _ ha _ hb => h _ (shell_sub ha) _ (shell_sub hb)
  · exact fun _ hz => (mem_shell.mp hz).2
  intro z hz
  obtain ⟨u,hu,_,ht⟩ := M _ (shell_sub hz)
  refine ⟨u,fun e => hv (e ▸ hu),h _ hu _ (shell_sub hz),?_⟩
  intro x hx
  rw [dist_comm u x,dist_comm u z]
  exact ht _ (shell_sub hx)
end
end

section
variable {V W : Finset Pt} {x u a b c : Pt} {r : ℝ}
-- LongArc
section
/-- A contact point with a second center supporting it. -/
def supported (W : Finset Pt) (x : Pt) (r : ℝ) (a : Pt) : Prop :=
  dist x a = r ∧ ∃ u : Pt, u ≠ x ∧ dist u a = r ∧ ∀ z ∈ W, dist u z ≤ r

lemma supported_turn (hr : 0 < r) (ha : supported W x r a) (hb : b ∈ W)
    (hxb : dist x b = r) (hab : a ≠ b) : turn x a b ≠ 0 := by
  obtain ⟨hxa,u,hne,hua,hu⟩ := ha
  intro ht
  have h := coords x a b
  rw [hxa,hxb,ht] at h
  have hh : along x a b ^ 2 = (r^2)^2 := by nlinarith only [h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h' | h'
  · apply hab
    apply coord_inj (ne_of_length hxa hr)
    · rw [along_last,hxa,h']
    rw [turn_last,ht]
  · have hh := along_eq x a b
    rw [h',hxa,hxb] at hh
    have he := antipodal_eq hxa hxb (by linarith only [hh])
    have e : dist u a ^ 2 + dist u b ^ 2 = 2*dist u x ^ 2 + 2*dist x a ^ 2 := by
      rw [he]
      simp only [dist_sq_pt,PiLp.add_apply,PiLp.sub_apply]
      ring
    rw [hua,hxa] at e
    nlinarith only [e,(sq_le_sq₀ dist_nonneg hr.le).mpr (hu _ hb),
      sq_pos_of_pos (dist_pos.mpr hne)]

lemma middle_contact (hr : 0 < r)
    (ha : a ∈ W) (hc : c ∈ W) (hxa : dist x a = r) (hxc : dist x c = r)
    (hb : supported W x r b) (hab : 0 < turn x a b) (hbc : 0 < turn x b c) : False := by
  obtain ⟨hxb,u,hne,hub,hu⟩ := hb
  have hb₁ := along_eq x b a
  have hb₂ := along_eq x b c
  rw [hxa,hxb] at hb₁
  rw [hxc,hxb] at hb₂
  have hp₁ : along x b a < r^2 := by
    linarith only [hb₁,sq_pos_of_pos (dist_pos.mpr (positive_turn_ne hab).2.2.symm)]
  have hp₂ : along x b c < r^2 := by
    linarith only [hb₂,sq_pos_of_pos (dist_pos.mpr (positive_turn_ne hbc).2.2)]
  have hm := area_relation x b a b c
  rw [along_last,hxb] at hm
  have hi : turn x a c < turn x a b + turn x b c := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg r)
    nlinarith only [hm,mul_lt_mul_of_pos_left hp₁ hbc,mul_lt_mul_of_pos_left hp₂ hab]
  have hl := along_eq x u b
  rw [hub,hxb] at hl
  have hpos : 0 < along x u b := by
    linarith only [hl,sq_pos_of_pos (dist_pos.mpr hne.symm)]
  have hall (z : Pt) (hz : z ∈ W) (hxz : dist x z = r) : along x u b ≤ along x u z := by
    have hz' := along_eq x u z
    rw [hxz] at hz'
    linarith only [hz',hl,(sq_le_sq₀ dist_nonneg hr.le).mpr (hu z hz)]
  nlinarith only [area_relation x u a b c, mul_lt_mul_of_pos_right hi hpos,
    mul_le_mul_of_nonneg_left (hall a ha hxa) hbc.le,
    mul_le_mul_of_nonneg_left (hall c hc hxc) hab.le]

lemma supported_bound (hr : 0 < r) (hh : ∀ a ∈ W, supported W x r a) :
    W.card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := choose_three h
  have dir (u v : Pt) (hu : u ∈ W) (hv : v ∈ W) (hne : u ≠ v) :
      0 < turn x u v ∨ 0 < turn x v u := by
    rw [turn_swap x v u,neg_pos]
    exact (supported_turn hr (hh _ hu) hv (hh _ hv).1 hne).lt_or_gt.symm
  have no (u v w : Pt) (hu : u ∈ W) (hv : v ∈ W) (hw : w ∈ W)
      (huv : 0 < turn x u v) (hvw : 0 < turn x v w) : False :=
    middle_contact hr hu hw (hh _ hu).1 (hh _ hw).1 (hh _ hv) huv hvw
  rcases dir a b ha hb hab with h | h
  · rcases dir b c hb hc hbc with k | k
    · exact no a b c ha hb hc h k
    rcases dir a c ha hc hac with l | l
    · exact no a c b ha hc hb l k
    exact no c a b hc ha hb l h
  · rcases dir a c ha hc hac with k | k
    · exact no b a c hb ha hc h k
    rcases dir b c hb hc hbc with l | l
    · exact no b c a hb hc ha l k
    exact no c b a hc hb ha l h
end
end

section
variable {X A B C V W : Finset Pt} {x y a b : Pt} {d s D : ℝ}
-- Bicolor
section
def heavy (A B : Finset Pt) (d : ℝ) : Finset Pt :=
  A.filter fun a => 2 ≤ (shell B a d).card

def linked (A B : Finset Pt) (d : ℝ) : Finset Pt :=
  A.filter fun a => ∃ b ∈ B, dist a b = d

lemma heavy_sub : heavy A B d ⊆ A := filter_subset _ _
lemma linked_sub : linked A B d ⊆ A := filter_subset _ _
@[simp] lemma mem_heavy : a ∈ heavy A B d ↔ a ∈ A ∧ 2 ≤ (shell B a d).card := mem_filter
@[simp] lemma mem_linked : a ∈ linked A B d ↔ a ∈ A ∧ ∃ b ∈ B, dist a b = d := mem_filter

lemma between_sum (A B C : Finset Pt) (d : ℝ) (h : C ⊆ A) :
    betweenCount A B d = betweenCount (A \ C) B d + betweenCount C B d := by
  exact (sum_sdiff h).symm

lemma between_restrict (A B : Finset Pt) (d : ℝ) :
    betweenCount A B d = betweenCount (linked A B d) B d := by
  symm
  unfold betweenCount
  refine sum_subset linked_sub ?_
  intro x hx h
  apply card_eq_zero.mpr
  ext z
  simp only [notMem_empty,iff_false]
  intro hz
  exact h (mem_linked.mpr ⟨hx,z,(mem_shell.mp hz)⟩)

lemma bound_between {k : ℕ} (h : ∀ a ∈ A, (shell B a d).card ≤ k) :
    betweenCount A B d ≤ A.card * k := by
  have h' := sum_le_sum (s := A) (g := fun _ => k) h
  simpa only [betweenCount,sum_const,smul_eq_mul] using h'

lemma heavy_cap (hd : 0 < d) (h : ∀ a ∈ A, ∀ b ∈ B, dist a b ≤ d)
    (_ha : a ∈ A) : (shell (heavy B A d) a d).card ≤ 2 := by
  apply supported_bound hd
  intro z hz
  obtain ⟨hz,haz⟩ := mem_shell.mp hz
  obtain ⟨hzB,hdz⟩ := mem_heavy.mp hz
  have hpos : 0 < ((shell A z d).erase a).card := by rw [card_erase_eq_ite];split <;> omega
  obtain ⟨u,hu⟩ := card_pos.mp hpos
  obtain ⟨hne,hu⟩ := mem_erase.mp hu
  obtain ⟨hu,hu'⟩ := mem_shell.mp hu
  exact ⟨haz,u,hne,(dist_comm _ _).trans hu',
    fun _ hv => h _ hu _ (heavy_sub (shell_sub hv))⟩

lemma light_cap (A B : Finset Pt) (d : ℝ) (h : C ⊆ B) :
    betweenCount (A \ heavy A B d) C d ≤ A.card - (heavy A B d).card := by
  have hh (a : Pt) (ha : a ∈ A \ heavy A B d) : (shell C a d).card ≤ 1 := by
    obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
    have hh : ¬2 ≤ (shell B a d).card := fun he => hn (mem_heavy.mpr ⟨ha,he⟩)
    exact (card_le_card (filter_subset_filter _ h)).trans (Nat.le_of_lt_succ (lt_of_not_ge hh))
  have h' := bound_between hh
  rwa [Nat.mul_one,card_sdiff_of_subset heavy_sub] at h'

/-- Cross pairs achieving the maximum cross distance. No assumption about
distances within either color class is needed. -/
theorem bicolor (hd : 0 < d) (h : ∀ a ∈ A, ∀ b ∈ B, dist a b ≤ d) :
    betweenCount A B d ≤ A.card + B.card := by
  let U := heavy A B d
  let V := heavy B A d
  have hU : U ⊆ A := heavy_sub
  have hV : V ⊆ B := heavy_sub
  have h' : ∀ b ∈ B, ∀ a ∈ A, dist b a ≤ d :=
    fun _ hb _ ha => (dist_comm _ _).trans_le (h _ ha _ hb)
  have h₁ : betweenCount U V d ≤ U.card*2 :=
    bound_between fun _ ha => heavy_cap hd h (hU ha)
  have h₂ : betweenCount V U d ≤ V.card*2 :=
    bound_between fun _ hb => heavy_cap hd h' (hV hb)
  have hl : betweenCount (A \ U) B d ≤ A.card - U.card := light_cap _ _ _ Subset.rfl
  have hk : betweenCount (B \ V) U d ≤ B.card - V.card := light_cap _ _ _ hU
  rw [between_sum _ _ U _ hU,between_comm U B,between_sum _ _ V _ hV]
  rw [between_comm U V] at h₁
  have := card_le_card hU
  have := card_le_card hV
  omega

def centers (X : Finset Pt) (D s : ℝ) :=
  linked (active X D) (rim X D s) s

lemma centers_sub : centers X D s ⊆ active X D := linked_sub

namespace Top
variable (T : Top X D s)
include T

lemma split_s :
    distMult X s = distMult (active X D) s + distMult (rest X D) s +
      betweenCount (centers X D s) (rim X D s) s := by
  rw [T.decomposition]
  have h : betweenCount (active X D) (rest X D) s =
      betweenCount (active X D) (rim X D s) s := by
    apply sum_congr rfl
    intro v hv
    congr 1
    ext z
    simp only [mem_shell,mem_rim]
    exact ⟨fun h => ⟨⟨h.1,mem_active.mpr
      ⟨rest_sub h.1,v,active_sub hv,(dist_comm _ _).trans h.2⟩⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [h,between_restrict]
  rfl

lemma no_inner_budget (h : ∀ x ∈ rest X D, ∀ y ∈ rest X D, dist x y ≠ s) :
    X.card + 1 ≤ distMult (active X D) s + (centers X D s).card + (rim X D s).card := by
  have hm := T.many
  rw [T.split_s,empty_mult T.positive h] at hm
  have hc : betweenCount (centers X D s) (rim X D s) s ≤
      (centers X D s).card + (rim X D s).card := bicolor T.positive
    fun _ hv _ hw => (dist_comm _ _).trans_le (T.rest_limit (rim_sub hw) (active_sub (centers_sub hv)))
  omega

lemma rim_surplus {B' : Finset ℝ} (hh : distMult (active X D) s + 2 * (centers X D s).card ≤ X.card)
    (h : ∀ x ∈ rest X D, ∀ y ∈ rest X D, dist x y ≠ s)
    (sp : Spread (rim X D s) B') : (rim X D s).card < 2 * B'.card := by
  by_contra! hle
  have hm : ∀ v ∈ centers X D s, (shell (rim X D s) v s).card ≤ 2 := by
    intro v hv
    have h' : (shell (rim X D s) v s).card ≤ (rim X D s).card := card_le_card shell_sub
    by_cases hw : 2 ≤ (rim X D s).card
    · exact (T.rim_held.mutual hw sp hle).arc_limit T.positive (fun _ ha _ hb =>
        T.rest_limit (rim_sub ha) (rim_subset hb)) (active_rim_out (centers_sub hv))
    omega
  have he := T.many
  rw [T.split_s,empty_mult T.positive h] at he
  have hcap := bound_between hm
  omega

end Top
end
end

section
variable {X V W : Finset Pt} {D s d : ℝ} {a b c x y z : Pt}
-- Endpoints
section
lemma mem_pin (ha : a ∈ X) (hb : b ∈ X) (h : dist a b = D) : a ∈ active X D :=
  mem_active.mpr ⟨ha,b,hb,h⟩

lemma mem_pin' (ha : a ∈ X) (hb : b ∈ X) (h : dist a b = D) : b ∈ active X D :=
  mem_pin hb ha ((dist_comm _ _).trans h)

lemma cap_mult {k : ℕ} (hp : 0 < d) (h : ∀ a ∈ V, (shell V a d).card ≤ k) :
    2 * distMult V d ≤ V.card*k := by
  have hl : 2 * distMult V d = betweenCount V V d := two_mul_edgeCount_eq_sum_deg V d hp
  rw [hl]
  exact bound_between h

lemma Bad.endpoints (H : Bad X D) : 4 ≤ (active X D).card := by
  obtain ⟨a,b,c,d,B⟩ := H.disjoint
  have h : ({a,b,c,d} : Finset Pt) ⊆ active X D := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_pin B.ha B.hb B.ab,mem_pin' B.ha B.hb B.ab,
      mem_pin B.hc B.hd B.cd,mem_pin' B.hc B.hd B.cd⟩
  have := card_le_card h
  simpa [B.ac,B.ad,B.bc,B.bd,ne_of_length B.ab H.pos,ne_of_length B.cd H.pos] using this

lemma Bad.lens (H : Bad X D) (ha : a ∈ X) (hb : b ∈ X) (h : dist a b = D) :
    Lens X (active X D) D a b :=
  ⟨H.pos,active_sub,mem_pin ha hb h,mem_pin' ha hb h,h,fun _ hu => H.bound _ (active_sub hu),
    fun _ hu => (mem_active.mp hu).2⟩

lemma Bad.held (H : Bad X D) : Held (active X D) := by
  intro a ha
  obtain ⟨_,b,hb,h⟩ := mem_active.mp ha
  exact ⟨b,fun _ hz => (H.bound _ (active_sub hz) _ hb).trans_eq h.symm⟩

lemma Bad.two (H : Bad X D) (hd : 0 < d) (hlt : d < D) (ha : a ∈ active X D) :
    (shell (active X D) a d).card ≤ 2 := by
  obtain ⟨ha,b,hb,h⟩ := mem_active.mp ha
  exact (H.lens ha hb h).two_small hd hlt

lemma Bad.limit (H : Bad X D) (hd : 0 < d) (hlt : d < D) :
    distMult (active X D) d ≤ (active X D).card := by
  have := cap_mult hd (fun _ ha => H.two hd hlt ha)
  omega

lemma Bad.off (H : Bad X D) (hd : d ∈ distSet X) (hne : d ≠ D) :
    ∃ x ∈ rest X D, ∃ y ∈ X, dist x y = d := by
  by_contra! hn
  have hm := H.frequent _ hd hne
  have hp := pos_of_mem_distSet hd
  have hl := H.limit hp (lt_of_le_of_ne (H.le hd) hne)
  have he : betweenCount (active X D) (rest X D) d = 0 := by
    rw [between_comm]
    apply sum_eq_zero
    intro x hx
    apply card_eq_zero.mpr
    ext u
    simp only [mem_shell,notMem_empty,iff_false]
    exact fun h => hn _ hx _ (active_sub h.1) h.2
  have he' := empty_mult hp (X := rest X D) (fun _ hx _ hy => hn _ hx _ (rest_sub hy))
  have hf : distMult X d = distMult (active X D) d + distMult (rest X D) d +
      betweenCount (active X D) (rest X D) d := split_mult active_sub hp
  have := card_rest X D
  omega

lemma Top.rim_nonempty (T : Top X D s) : (rim X D s).Nonempty := by
  obtain ⟨x,hx,y,hy,h⟩ := T.off T.runner T.gap.ne
  exact ⟨x,mem_rim.mpr ⟨hx,mem_pin (rest_sub hx) hy h⟩⟩
end
end

section
variable {X : Finset Pt} {a b c d z : Pt} {D s : ℝ}
-- TwoDistance
section
lemma twin_hex (hs : 0 < s) (h : s < D)
    (ha : dist z a = s) (hb : dist z b = s) (hc : dist z c = s) (hd : dist z d = s)
    (hab : dist a b = s) (hac : dist a c = s) (had : dist a d = D)
    (hbc : b ≠ c) (hu : dist b c ≤ D)
    (hdb : dist d b = s ∨ dist d b = D) (hdc : dist d c = s ∨ dist d c = D) : False := by
  have e := circles_unique_pair (ne_of_length ha hs) hs hbc hb hc hab hac ha
  have arc := arc_formula hbc ((dist_comm _ _).trans hab) hac
    ((dist_comm _ _).trans hb) ((dist_comm _ _).trans ha) ((dist_comm _ _).trans hc)
  have ht := mul_left_cancel₀ (sq_pos_of_pos hs).ne'
    (show s^2 * (4*s^2 - dist b c^2) = s^2 * s^2 by rw [arc,sq (s^2)])
  have e' : dist d b ^ 2 + dist d c ^ 2 + dist z a ^ 2 =
      dist d a ^ 2 + dist d z ^ 2 + dist z b ^ 2 + dist a b ^ 2 := by
    rw [e]
    simp only [dist_sq_pt,PiLp.sub_apply,PiLp.add_apply]
    ring
  rw [ha,dist_comm d a,had,dist_comm d z,hd,hb,hab] at e'
  have hlo := (sq_le_sq₀ dist_nonneg (hs.trans h).le).mpr hu
  have hgap := (sq_lt_sq₀ hs.le (hs.trans h).le).mpr h
  rcases hdb with hdb|hdb <;> rcases hdc with hdc|hdc <;>
    rw [hdb,hdc] at e' <;> linarith only [hlo,hgap,ht,e',sq_pos_of_pos hs]

lemma Top.smaller_nonempty (T : Top X D s) : (smaller X D s).Nonempty := by
  by_contra hn
  have cover (a : Pt) (ha : a ∈ X) (b : Pt) (hb : b ∈ X) (hne : a ≠ b) :
      dist a b = s ∨ dist a b = D := by
    by_contra! hd
    exact hn ⟨_,mem_smaller.mpr ⟨hd.1,hd.2,realize ha hb hne⟩⟩
  have rad (z : Pt) (hz : z ∈ rest X D) (a : Pt) (ha : a ∈ X) (hza : z ≠ a) :
      dist z a = s := (cover z (rest_sub hz) a ha hza).resolve_right
        ((T.rest_limit hz ha).trans_lt T.gap).ne
  obtain ⟨z,hz⟩ := T.rim_nonempty
  have hzr := rim_sub hz
  have hzX := rest_sub hzr
  let V := X.erase z
  have hV : V ⊆ X := erase_subset _ _
  have hs := T.size
  have hv : 4 ≤ V.card := by unfold V; rw [card_erase_of_mem hzX];omega
  have hit (a : Pt) (ha : a ∈ V) := rad z hzr a (hV ha) (mem_erase.mp ha).1.symm
  have hall : V ⊆ active X D := by
    intro a ha
    by_contra ha'
    have hr := mem_rest.mpr ⟨hV ha,ha'⟩
    have hh := circles_bound (mem_erase.mp ha).1
      (fun x (hx : x ∈ V.erase a) => rad a hr x (hV (mem_erase.mp hx).2) (mem_erase.mp hx).1.symm)
      (fun x hx => hit x (mem_erase.mp hx).2)
    rw [card_erase_of_mem ha] at hh
    omega
  have uniquely (a : Pt) (ha : a ∈ V) (b : Pt) (hb : b ∈ V) (hab : dist a b = s)
      (c : Pt) (hc : c ∈ V) (hbc : b ≠ c) (hca : a ≠ c) : dist a c = D := by
    apply (cover a (hV ha) c (hV hc) hca).resolve_left
    intro hac
    obtain ⟨d,hd,had⟩ := active_support (hall ha)
    have hd' : d ∈ V := mem_erase.mpr ⟨fun e => active_out hd (e.symm ▸ hzr),active_sub hd⟩
    exact twin_hex T.positive T.gap (hit _ ha) (hit _ hb) (hit _ hc) (hit _ hd')
      hab hac had hbc (T.bound _ (hV hb) _ (hV hc))
      (cover _ (hV hd') _ (hV hb) (fun e => T.gap.ne (hab.symm.trans (e ▸ had))))
      (cover _ (hV hd') _ (hV hc) (fun e => T.gap.ne (hac.symm.trans (e ▸ had))))
  have ep : ∃ a ∈ V, ∃ b ∈ V, dist a b = s := by
    by_contra! h
    have he := empty_mult T.positive h
    have eq : distMult X s = distMult V s + (shell V z s).card := mult_add hzX T.positive
    have hc : (shell V z s).card ≤ X.card := card_le_card (shell_sub.trans hV)
    have := T.many
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := ep
  have hab' := ne_of_length hab T.positive
  have hsub : (V.erase a).erase b ⊆ shell X a D ∩ shell X b D := by
    intro c hc
    obtain ⟨hcb,hc⟩ := mem_erase.mp hc
    obtain ⟨hca,hc⟩ := mem_erase.mp hc
    exact mem_inter.mpr ⟨mem_shell.mpr ⟨hV hc,uniquely a ha b hb hab c hc hcb.symm hca.symm⟩,
      mem_shell.mpr ⟨hV hc,uniquely b hb a ha ((dist_comm _ _).trans hab) c hc hca.symm hcb.symm⟩⟩
  have hi := (card_le_card hsub).trans (triangle_pair hab ((dist_comm _ _).trans (hit _ ha))
    ((dist_comm _ _).trans (hit _ hb)) (fun _ hy => T.bound _ hzX _ hy) T.positive)
  rw [card_erase_of_mem (mem_erase.mpr ⟨hab'.symm,hb⟩),card_erase_of_mem ha] at hi
  omega

theorem Bad.seven (B : Bad X D) : 7 ≤ X.card := by
  obtain ⟨s,T⟩ := B.top
  have := card_pos.mpr T.smaller_nonempty
  have := T.smaller_card
  have := B.palette
  omega

theorem first_six (hlo : 5 ≤ X.card) (hhi : X.card ≤ 6) :
    2 ≤ (OMA.S_erdos_132.rareDistances X).card := by
  by_contra h
  obtain ⟨_,B⟩ := bad_of_failure hlo h
  exact (Nat.not_le_of_gt B.seven) hhi
end
end

-- Zig
section
/-- A three-edge path making turns of opposite sign, possibly straight. -/
structure Zig (X : Finset Pt) (r : ℝ) (x a b y : Pt) : Prop where
  hx : x ∈ X
  ha : a ∈ X
  hb : b ∈ X
  hy : y ∈ X
  ax : dist a x = r
  ab : dist a b = r
  by' : dist b y = r
  xb : x ≠ b
  ay : a ≠ y
  side : turn a b x * turn a b y ≤ 0

variable {X : Finset Pt} {r : ℝ} {x a b y : Pt}

lemma angular_choice (a b c d : Pt) :
    turn a b c * turn a b d ≤ 0 ∨ turn a c b * turn a c d ≤ 0 ∨
    turn a d b * turn a d c ≤ 0 := by
  rw [turn_swap a c b,turn_swap a d b,turn_swap a d c]
  by_contra! h
  rcases mul_pos_iff.mp h.1 with h₁ | h₁
  · rcases mul_pos_iff.mp h.2.1 with h₂ | h₂
    · linarith [h₁.1,h₂.1]
    rcases mul_pos_iff.mp h.2.2 with h₃ | h₃
    · linarith [h₁.2,h₃.1]
    linarith [h₂.2,h₃.2]
  rcases mul_pos_iff.mp h.2.1 with h₂ | h₂
  · rcases mul_pos_iff.mp h.2.2 with h₃ | h₃
    · linarith [h₂.2,h₃.2]
    linarith [h₁.2,h₃.1]
  linarith [h₁.1,h₂.1]

lemma make_zig (hp : 0 < r) (hm : X.card < distMult X r)
    (hc : ∀ p ∈ X, 1 < (shell X p r).card) : ∃ x a b y, Zig X r x a b y := by
  obtain ⟨a,ha,h⟩ := deg_three hp hm
  obtain ⟨b,hb,c,hc',d,hd,hbc,hbd,hcd⟩ := choose_three h
  have make (u v w : Pt) (hu : u ∈ shell X a r) (hv : v ∈ shell X a r)
      (hw : w ∈ shell X a r) (huv : u ≠ v) (huw : u ≠ w)
      (hside : turn a u v * turn a u w ≤ 0) : ∃ x a b y, Zig X r x a b y := by
    obtain ⟨hu,hau⟩ := mem_shell.mp hu
    have hpos : 0 < ((shell X u r).erase a).card := by
      have := hc _ hu
      rw [card_erase_eq_ite]
      split <;> omega
    obtain ⟨y,hy⟩ := card_pos.mp hpos
    obtain ⟨hya,hy⟩ := mem_erase.mp hy
    obtain ⟨hy,huy⟩ := mem_shell.mp hy
    by_cases he : turn a u v * turn a u y ≤ 0
    · exact ⟨v,a,u,y,shell_sub hv,ha,hu,hy,(mem_shell.mp hv).2,hau,huy,huv.symm,hya.symm,he⟩
    have he' : turn a u w * turn a u y ≤ 0 := by
      by_contra! ht
      have hh := mul_pos (lt_of_not_ge he) ht
      rw [mul_mul_mul_comm, ← sq] at hh
      exact hh.not_ge (mul_nonpos_of_nonpos_of_nonneg hside (sq_nonneg _))
    exact ⟨w,a,u,y,shell_sub hw,ha,hu,hy,(mem_shell.mp hw).2,hau,huy,huw.symm,hya.symm,he'⟩
  rcases angular_choice a b c d with h | h | h
  · exact make b c d hb hc' hd hbc hbd h
  · exact make c b d hc' hb hd hbc.symm hcd h
  exact make d b c hd hb hc' hbd.symm hcd.symm h

theorem frequent_zig (hp : 0 < r) (hm : X.card < distMult X r) :
    ∃ x a b y, Zig X r x a b y := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases hc : ∀ p ∈ X, 1 < (shell X p r).card
    · exact make_zig hp hm hc
    push Not at hc
    obtain ⟨p,hpX,hc⟩ := hc
    rw [mult_add hpX hp,shell_erase hp] at hm
    have he := card_erase_add_one hpX
    obtain ⟨x,a,b,y,Z⟩ := ih (X.erase p) (erase_ssubset hpX) (by omega)
    exact ⟨x,a,b,y,erase_subset _ _ Z.hx,erase_subset _ _ Z.ha,erase_subset _ _ Z.hb,
      erase_subset _ _ Z.hy,Z.ax,Z.ab,Z.by',Z.xb,Z.ay,Z.side⟩
end

section
variable {X : Finset Pt} {r D s δ : ℝ} {x a b y : Pt}
-- ZigGap
section
lemma zig_algebra {R A B T u v : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hB : 0 < B) (hu : u^2 = A*(4*R-A))
    (hv : v^2 = B*(4*R-B)) (ht : 2*R*(T-R) = A*B-u*v) (hs : u*v ≤ 0)
    (hle : A ≤ B) : R + 2 * A ≤ T := by
  have h' : 0 ≤ 4*R-B := nonneg_of_mul_nonneg_right ((sq_nonneg v).trans_eq hv) hB
  have h : (A*(4*R-B))^2 ≤ (u*v)^2 := by
    rw [mul_pow u v,hu,hv]
    have hh : A*(4*R-B) ≤ B*(4*R-A) := by nlinarith only [mul_le_mul_of_nonneg_left hle hR.le]
    nlinarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hA.le h')]
  have h₁ : A*(4*R-B) ≤ -(u*v) := by
    apply (sq_le_sq₀ (mul_nonneg hA.le h') (neg_nonneg.mpr hs)).mp
    rwa [neg_sq]
  apply le_of_mul_le_mul_left _ hR
  linarith only [ht,h₁]

lemma Zig.symm (Z : Zig X r x a b y) : Zig X r y b a x := by
  refine ⟨Z.hy,Z.hb,Z.ha,Z.hx,Z.by',(dist_comm _ _).trans Z.ab,Z.ax,Z.ay.symm,Z.xb.symm,?_⟩
  rw [turn_rev b a y,turn_rev b a x,neg_mul_neg,mul_comm]
  exact Z.side

lemma Zig.gap_aux (Z : Zig X r x a b y) (hp : 0 < r) (hle : dist b x ≤ dist a y) :
    r^2 + 2 * dist b x ^ 2 ≤ dist x y ^ 2 := by
  have e₁ := along_eq a b x
  have e₂ := along_eq a b y
  rw [Z.ab,Z.ax] at e₁
  rw [Z.ab,Z.by'] at e₂
  have h₁ : along a b x = r^2 - dist b x^2/2 := by linarith only [e₁]
  have h₂ : along a b y = dist a y^2/2 := by linarith only [e₂]
  have f₁ := coords a b x
  have f₂ := coords a b y
  have f₃ := coords_dist a b x y
  rw [Z.ab,Z.ax,h₁] at f₁
  rw [Z.ab,h₂] at f₂
  rw [Z.ab,h₁,h₂] at f₃
  apply zig_algebra (u := 2*turn a b x) (v := 2*turn a b y) (sq_pos_of_pos hp)
    (sq_pos_of_pos (dist_pos.mpr Z.xb.symm)) (sq_pos_of_pos (dist_pos.mpr Z.ay)) _ _ _ _
    ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr hle)
  · linarith only [f₁]
  · linarith only [f₂]
  · linarith only [f₁,f₂,f₃]
  linarith only [Z.side]

lemma Zig.gap (Z : Zig X r x a b y) (hp : 0 < r) (hδ : 0 < δ)
    (h : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → δ ≤ dist a b) : r^2 + 2 * δ^2 ≤ dist x y ^ 2 := by
  rcases le_total (dist b x) (dist a y) with hl | hl
  · linarith only [Z.gap_aux hp hl,(sq_le_sq₀ hδ.le dist_nonneg).mpr (h _ Z.hb _ Z.hx Z.xb.symm)]
  have hl' := Z.symm.gap_aux hp hl
  rw [dist_comm y x] at hl'
  linarith only [hl',(sq_le_sq₀ hδ.le dist_nonneg).mpr (h _ Z.ha _ Z.hy Z.ay)]

lemma Top.step_gap (T : Top X D s) (hδ : 0 < δ)
    (h : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → δ ≤ dist a b) : s^2 + 2*δ^2 ≤ D^2 := by
  obtain ⟨_,_,_,_,Z⟩ := frequent_zig T.positive T.many
  exact (Z.gap T.positive hδ h).trans ((sq_le_sq₀ dist_nonneg T.pos.le).mpr
    (T.bound _ Z.hx _ Z.hy))
end
end

section
variable {X : Finset Pt} {D s : ℝ} {a b c d x y z : Pt}
-- Four
section
lemma four_sq (a b c d : Pt) :
    dist a b ^ 2 + dist c d ^ 2 + dist (a+b) (c+d) ^ 2 =
      dist a c ^ 2 + dist a d ^ 2 + dist b c ^ 2 + dist b d ^ 2 := by
  simp only [dist_sq_pt, PiLp.add_apply]
  ring

lemma four_le (a b c d : Pt) :
    dist a b ^ 2 + dist c d ^ 2 ≤
      dist a c ^ 2 + dist a d ^ 2 + dist b c ^ 2 + dist b d ^ 2 := by
  linarith only [four_sq a b c d, sq_nonneg (dist (a+b) (c+d))]

lemma diagonals_eq (h : a+b = c+d) : dist a c = dist b d := by
  have he : a-c = d-b := sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm d c,h])
  rw [dist_eq_norm,he,← dist_eq_norm,dist_comm]

lemma sq_cap (h : dist a b ≤ s) : dist a b ^ 2 ≤ s ^ 2 :=
  (sq_le_sq₀ dist_nonneg (dist_nonneg.trans h)).mpr h

lemma Top.push_three (T : Top X D s) (h : 3*s^2 ≤ D^2)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : dist a b = D) (hcd : dist c d = D)
    (had : dist a d ≤ s) (hbc : dist b c ≤ s) (hbd : dist b d ≤ s) : False := by
  have he := four_sq a b c d
  rw [hab,hcd] at he
  have hu := sq_cap (T.bound _ ha _ hc)
  have hz : dist (a+b) (c+d) ^ 2 = 0 := by
    linarith only [he,hu,h,sq_cap had,sq_cap hbc,sq_cap hbd,sq_nonneg (dist (a+b) (c+d))]
  have hd' := diagonals_eq (dist_eq_zero.mp (sq_eq_zero_iff.mp hz))
  rw [hd'] at he
  linarith only [he,h,sq_cap had,sq_cap hbc,sq_cap hbd,hz,sq_pos_of_pos T.positive]

lemma Top.force_pair (T : Top X D s) (h : 3*s^2 ≤ D^2)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : dist a b = D) (hcd : dist c d = D)
    (hbc : dist b c ≤ s) (hbd : dist b d ≤ s) : dist a c = D ∧ dist a d = D := by
  constructor
  · by_contra hn
    exact T.push_three h ha hb hd hc hab ((dist_comm _ _).trans hcd)
      (T.cap _ ha _ hc hn) hbd hbc
  by_contra hn
  exact T.push_three h ha hb hc hd hab hcd (T.cap _ ha _ hd hn) hbc hbd

lemma common_max (h : ∀ z ∈ X, dist c z ≤ D) (hp : 0 < D)
    (hab : dist a b = D) (hac : dist a c = D) (hbc : dist b c = D) (hc : c ∈ X)
    (hx : x ∈ X) (hax : dist a x = D) (hbx : dist b x = D) : x = c := by
  apply card_le_one.mp (triangle_pair hab hac hbc h hp)
  · exact mem_inter.mpr ⟨mem_shell.mpr ⟨hx,hax⟩,mem_shell.mpr ⟨hx,hbx⟩⟩
  exact mem_inter.mpr ⟨mem_shell.mpr ⟨hc,hac⟩,mem_shell.mpr ⟨hc,hbc⟩⟩

lemma Bad.no_four (H : Bad X D) (ha : a ∈ X) (hb : b ∈ X)
    (hc : c ∈ X) (hd : d ∈ X) (hab : a ≠ b) (hcd : c ≠ d)
    (hac : dist a c = D) (had : dist a d = D) (hbc : dist b c = D)
    (hbd : dist b d = D) : False := by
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
  linarith only [eq,sq_cap (H.bound _ ha _ hb),sq_cap (H.bound _ hc _ hd),sq_pos_of_pos H.pos]

lemma Top.find_triangle (T : Top X D s) (h : 3*s^2 ≤ D^2) :
    ∃ a b c, Triangle X D s a b c := by
  obtain ⟨a,b,c,d,F⟩ := T.disjoint
  by_cases hbc : dist b c = D
  · by_cases hac : dist a c = D
    · exact ⟨a,b,c,T,F.ha,F.hb,F.hc,F.ab,hac,hbc⟩
    by_cases hbd : dist b d = D
    · exact ⟨b,c,d,T,F.hb,F.hc,F.hd,hbc,hbd,F.cd⟩
    by_cases had : dist a d = D
    · exact (T.no_four F.ha F.hc F.hb F.hd F.ac F.bd F.ab had ((dist_comm _ _).trans hbc) F.cd).elim
    exact (T.push_three h F.hb F.ha F.hc F.hd ((dist_comm _ _).trans F.ab) F.cd
      (T.cap _ F.hb _ F.hd hbd) (T.cap _ F.ha _ F.hc hac) (T.cap _ F.ha _ F.hd had)).elim
  by_cases hbd : dist b d = D
  · by_cases had : dist a d = D
    · exact ⟨a,b,d,T,F.ha,F.hb,F.hd,F.ab,had,hbd⟩
    by_cases hac : dist a c = D
    · exact (T.no_four F.ha F.hd F.hb F.hc F.ad F.bc F.ab hac ((dist_comm _ _).trans hbd) ((dist_comm _ _).trans F.cd)).elim
    exact (T.push_three h F.hb F.ha F.hd F.hc ((dist_comm _ _).trans F.ab)
      ((dist_comm _ _).trans F.cd) (T.cap _ F.hb _ F.hc hbc)
      (T.cap _ F.ha _ F.hd had) (T.cap _ F.ha _ F.hc hac)).elim
  have H := T.force_pair h F.ha F.hb F.hc F.hd F.ab F.cd
    (T.cap _ F.hb _ F.hc hbc) (T.cap _ F.hb _ F.hd hbd)
  exact ⟨a,c,d,T,F.ha,F.hc,F.hd,H.1,H.2,F.cd⟩
end
end

section
variable {X W : Finset Pt} {D s e : ℝ} {a b c x y z u v : Pt}
-- Fan
section
lemma Held.monge_dir (H : Held W) (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) (hz : z ∈ W)
    (h : 0 < e * turn a b c) (h' : 0 < e * turn a c z) :
    dist a b + dist c z < dist a c + dist b z := by
  rcases mul_pos_iff.mp h with he|he
  · exact (H.monge ha hb hc hz he.2 (pos_of_mul_pos_right h' he.1.le)).1
  have hv : turn a c z < 0 := neg_of_mul_pos_right h' he.1.le
  have hh := (H.monge ha hz hc hb (by rw [turn_swap,neg_pos];exact hv)
    (by rw [turn_swap,neg_pos];exact he.2)).2
  rwa [dist_comm z b,dist_comm z c,dist_comm b a,add_comm (dist c z)] at hh

/-- Edges in the two opposite diameter fans. -/
structure FanEdge (X : Finset Pt) (D s : ℝ) (a b x y : Pt) : Prop where
  ha : a ∈ X
  hb : b ∈ X
  hx : x ∈ X
  hy : y ∈ X
  ab : dist a b = D
  ax : dist a x = D
  by' : dist b y = D
  xy : dist x y = s
  xb : x ≠ b
  ya : y ≠ a

namespace FanEdge

lemma swap (F : FanEdge X D s a b x y) : FanEdge X D s b a y x :=
  ⟨F.hb,F.ha,F.hy,F.hx,(dist_comm _ _).trans F.ab,F.by',F.ax,
    (dist_comm _ _).trans F.xy,F.ya,F.xb⟩

variable (T : Top X D s) (F : FanEdge X D s a b x y)
include T F

lemma next (he : e^2 = 1) (ht : 0 < e * turn a b x) : 0 < e * turn a x y := by
  have h := (T.lens F.ha F.hx F.ax).cut_aux (sign_neg he) F.hb F.hy
    (ne_of_length F.ab T.pos).symm F.xb.symm F.ya (ne_of_length F.xy T.positive).symm
    F.by'.ge (by rw [turn_swap,neg_mul,mul_neg,neg_neg];exact ht.le)
  rwa [neg_mul,neg_lt_zero] at h

lemma first (he : e^2 = 1) (ht : 0 < e * turn a b x) (hz : z ∈ X)
    (haz : dist a z = D) (hzb : z ≠ b) (hxz : x ≠ z) : 0 < e * turn a x z := by
  have hi := T.held.general (mem_pin F.ha F.hx F.ax) (mem_pin' F.ha F.hx F.ax)
    (mem_pin' F.ha hz haz) (ne_of_length F.ax T.pos) (ne_of_length haz T.pos) hxz
  rcases (mul_ne_zero (show e ≠ 0 by rintro rfl;norm_num at he) hi).lt_or_gt with h|h
  · have h' : 0 < e * turn a z x := by rwa [turn_swap,mul_neg,neg_pos]
    have hm := T.held.monge_dir (mem_pin F.ha F.hx F.ax) (mem_pin' F.ha hz haz)
      (mem_pin' F.ha F.hx F.ax) (mem_pin' F.hb F.hy F.by') h' (F.next T he ht)
    have hl := T.cap _ hz _ F.hy (fun hd =>
      T.no_four F.ha F.hy F.hb hz F.ya.symm hzb.symm F.ab haz
        ((dist_comm _ _).trans F.by') ((dist_comm _ _).trans hd))
    rw [F.ax,haz,F.xy] at hm
    linarith only [hl,hm]
  exact h

lemma unique_left (G : FanEdge X D s a b u v) : x = u := by
  have L := T.lens F.ha F.hx F.ax
  have hi := T.held.general L.left (mem_pin' F.ha F.hb F.ab) L.right
    (ne_of_length F.ab T.pos) L.ne F.xb.symm
  obtain ⟨e,he,h⟩ : ∃ e : ℝ, e^2 = 1 ∧ 0 < e*turn a b x := by
    rcases hi.lt_or_gt with h|h
    · exact ⟨-1,by norm_num,by linarith⟩
    exact ⟨1,by norm_num,by linarith⟩
  by_contra hn
  have h₁ := F.first T he h G.hx G.ax G.xb hn
  have h₂ : 0 < e * turn a b u := by
    rcases mul_pos_iff.mp h with h | h
    · exact mul_pos h.1 (T.held.trans L.left (mem_pin' F.ha F.hb F.ab) L.right
        (mem_pin' G.ha G.hx G.ax) h.2 (pos_of_mul_pos_right h₁ h.1.le))
    have hh : 0 < turn a u x := by
      rw [turn_swap,neg_pos]
      exact neg_of_mul_pos_right h₁ h.1.le
    have ht := T.held.trans L.left (mem_pin' G.ha G.hx G.ax) L.right
      (mem_pin' F.ha F.hb F.ab) hh (by rw [turn_swap,neg_pos];exact h.2)
    exact mul_pos_of_neg_of_neg h.1 (by rw [turn_swap,neg_lt_zero];exact ht)
  have h₃ := G.first T he h₂ F.hx F.ax F.xb (Ne.symm hn)
  rw [turn_swap a u x,mul_neg] at h₃
  linarith only [h₁,h₃]

lemma unique (G : FanEdge X D s a b u v) : x = u ∧ y = v :=
  ⟨F.unique_left T G,F.swap.unique_left T G.swap⟩

end FanEdge
end
end

section
variable {X A B V W : Finset Pt} {D s d : ℝ} {a b c x y z : Pt}
-- Links
section
def links (V W : Finset Pt) (d : ℝ) : Finset (Pt × Pt) :=
  (V ×ˢ W).filter fun e => dist e.1 e.2 = d

@[simp] lemma mem_links {p : Pt × Pt} : p ∈ links V W d ↔
    p.1 ∈ V ∧ p.2 ∈ W ∧ dist p.1 p.2 = d := by simp [links,and_assoc]

lemma links_card (V W : Finset Pt) (d : ℝ) : (links V W d).card = betweenCount V W d := by
  simp only [links,betweenCount,shell,card_filter,sum_product]

lemma links_twice (V : Finset Pt) (hp : 0 < d) :
    (links V V d).card = 2*distMult V d := by
  rw [links_card]
  exact (two_mul_edgeCount_eq_sum_deg V d hp).symm

lemma relation_bound {α β : Type*} {S : Finset α} {T : Finset β} (R : α → β → Prop)
    (h : ∀ x ∈ S, ∃ y ∈ T, R x y)
    (hu : ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ T, R x y → R z y → x = z) : S.card ≤ T.card := by
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx⟩ := hs
    obtain ⟨y,_,_⟩ := h _ hx
    have he (x : α) : ∃ z, x ∈ S → z ∈ T ∧ R x z := by
      by_cases hi : x ∈ S
      · obtain ⟨z,hz,h⟩ := h _ hi
        exact ⟨z,fun _ => ⟨hz,h⟩⟩
      exact ⟨y,fun hn => (hi hn).elim⟩
    choose f hf using he
    refine card_le_card_of_injOn f (fun a ha => (hf a ha).1) ?_
    intro a ha b hb hab
    exact hu _ ha _ hb _ (hf b hb).1 (hab ▸ (hf a ha).2) (hf b hb).2
  simp [not_nonempty_iff_eq_empty.mp hs]

lemma Top.fan_bound (T : Top X D s)
    (h : ∀ x ∈ V, ∀ y ∈ W, dist x y = s → ∃ a ∈ A, ∃ b ∈ B, FanEdge X D s a b x y) :
    betweenCount V W s ≤ betweenCount A B D := by
  rw [← links_card,← links_card]
  apply relation_bound (fun p q : Pt × Pt => FanEdge X D s q.1 q.2 p.1 p.2)
  · intro p hp
    obtain ⟨hx,hy,hxy⟩ := mem_links.mp hp
    obtain ⟨a,ha,b,hb,F⟩ := h _ hx _ hy hxy
    exact ⟨(a,b),mem_links.mpr ⟨ha,hb,F.ab⟩,F⟩
  intro p _ q _ r _ F G
  exact Prod.ext (F.unique T G).1 (F.unique T G).2

lemma Top.fan_mult (T : Top X D s)
    (h : ∀ x ∈ V, ∀ y ∈ V, dist x y = s → ∃ a ∈ A, ∃ b ∈ A, FanEdge X D s a b x y) :
    distMult V s ≤ distMult A D := by
  have hh := T.fan_bound h
  rw [← links_card,← links_card,links_twice _ T.positive,links_twice _ T.pos] at hh
  omega

def visible (X : Finset Pt) (a : Pt) (D : ℝ) : Finset Pt :=
  (shell X a D).filter fun x => ∃ u ∈ X, u ≠ a ∧ ∀ z ∈ shell X a D, dist u z ≤ dist u x

@[simp] lemma mem_visible : x ∈ visible X a D ↔ x ∈ shell X a D ∧
    ∃ u ∈ X, u ≠ a ∧ ∀ z ∈ shell X a D, dist u z ≤ dist u x := mem_filter

lemma visible_sub : visible X a D ⊆ shell X a D := filter_subset _ _

lemma Bad.fan_limit (H : Bad X D) (a : Pt) : (visible X a D).card ≤ 2 := by
  apply arc_bound H.pos a
  · exact fun _ hx _ hy => H.bound _ (shell_sub (visible_sub hx)) _ (shell_sub (visible_sub hy))
  · exact fun _ hx => (mem_shell.mp (visible_sub hx)).2
  intro z hz
  obtain ⟨hz,u,hu,hne,h⟩ := mem_visible.mp hz
  exact ⟨u,hne,H.bound _ hu _ (shell_sub hz),fun _ hv => h _ (visible_sub hv)⟩

lemma Bad.visible_other (H : Bad X D) (hx : x ∈ X) (hax : dist a x = D)
    (hy : y ∈ X) (hya : y ≠ a) (hxy : dist x y = D) : x ∈ visible X a D :=
  mem_visible.mpr ⟨mem_shell.mpr ⟨hx,hax⟩,y,hy,hya,fun _ hz =>
    (H.bound _ hy _ (shell_sub hz)).trans_eq (hxy.symm.trans (dist_comm _ _))⟩

lemma Top.visible_contact (T : Top X D s) (ha : a ∈ X) (hx : x ∈ centers X D s)
    (hax : dist a x = D) : x ∈ visible X a D := by
  obtain ⟨hx,y,hy,hxy⟩ := mem_linked.mp hx
  have hne : y ≠ a := fun he => active_rim_out (mem_pin ha (active_sub hx) hax) (he ▸ hy)
  exact mem_visible.mpr ⟨mem_shell.mpr ⟨active_sub hx,hax⟩,y,rim_subset hy,hne,fun _ hz =>
    (T.rest_limit (rim_sub hy) (shell_sub hz)).trans_eq (hxy.symm.trans (dist_comm _ _))⟩
end
end

section
variable {X W : Finset Pt} {D s : ℝ} {a b c p q r x y : Pt}
-- TriangleFans
section
lemma Lens.cuts_triangle (L : Lens X W s x y)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : s ≤ dist a b) (hac : s ≤ dist a c) (hbc : s ≤ dist b c)
    (hx : x ∉ ({a,b,c} : Finset Pt)) (hy : y ∉ ({a,b,c} : Finset Pt)) : False := by
  have ne (u : Pt) (hu : u ∈ ({a,b,c} : Finset Pt)) : u ≠ x ∧ u ≠ y :=
    ⟨fun h => hx (h ▸ hu),fun h => hy (h ▸ hu)⟩
  obtain ⟨hax,hay⟩ := ne a (by simp)
  obtain ⟨hbx,hby⟩ := ne b (by simp)
  obtain ⟨hcx,hcy⟩ := ne c (by simp)
  obtain ⟨e,he,h₁,h₂⟩ : ∃ e : ℝ, e^2 = 1 ∧ 0 < e*turn x y a ∧ e*turn x y b < 0 := by
    rcases L.cut (by norm_num : (1:ℝ)^2=1) ha hb hax hay hbx hby hab with h|h
    · exact ⟨1,by norm_num,h⟩
    exact ⟨-1,by norm_num,by linarith [h.1],by linarith [h.2]⟩
  have h₃ := L.cut_aux he ha hc hax hay hcx hcy hac h₁.le
  have h₄ := L.cut_aux (sign_neg he) hb hc hbx hby hcx hcy hbc
    (by rw [neg_mul,neg_nonneg];exact h₂.le)
  rw [neg_mul,neg_lt_zero] at h₄
  exact h₃.not_ge h₄.le

namespace Triangle

variable (G : Triangle X D s a b c)
include G

lemma size_three : ({a,b,c} : Finset Pt).card = 3 := by
  simp [ne_of_length G.ab G.pos,ne_of_length G.ac G.pos,ne_of_length G.bc G.pos]

lemma cover (hx : x ∈ X) (hy : y ∈ X) (hxy : dist x y = D)
    (hn : x ∉ ({a,b,c} : Finset Pt)) : y ∈ ({a,b,c} : Finset Pt) := by
  by_contra h
  exact (G.lens hx hy hxy).cuts_triangle G.ha G.hb G.hc G.ab.ge G.ac.ge G.bc.ge hn h

lemma apart (hp : p ∈ ({a,b,c} : Finset Pt)) (hq : q ∈ ({a,b,c} : Finset Pt))
    (hne : p ≠ q) : dist p q = D := by
  have hba := (dist_comm _ _).trans G.ab
  have hca := (dist_comm _ _).trans G.ac
  have hcb := (dist_comm _ _).trans G.bc
  have hab := G.ab
  have hac := G.ac
  have hbc := G.bc
  simp only [mem_insert,mem_singleton] at hp hq
  rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;> first | assumption | contradiction

lemma other (hp : p ∈ ({a,b,c} : Finset Pt)) (q : Pt) :
    ∃ r ∈ ({a,b,c} : Finset Pt), dist r p = D ∧ r ≠ q := by
  have hh : 0 < ((({a,b,c} : Finset Pt).erase p).erase q).card := by
    rw [card_erase_eq_ite,card_erase_of_mem hp,G.size_three]
    split <;> omega
  obtain ⟨r,hr⟩ := card_pos.mp hh
  obtain ⟨hrq,hr⟩ := mem_erase.mp hr
  obtain ⟨hrp,hr⟩ := mem_erase.mp hr
  exact ⟨r,hr,G.apart hr hp hrp,hrq⟩

lemma pick (hx : x ∈ active X D) : ∃ p ∈ ({a,b,c} : Finset Pt), dist p x = D := by
  by_cases hn : x ∈ ({a,b,c} : Finset Pt)
  · obtain ⟨p,hp,h,_⟩ := G.other hn a
    exact ⟨p,hp,h⟩
  obtain ⟨hx,y,hy,hxy⟩ := mem_active.mp hx
  exact ⟨y,G.cover hx hy hxy hn,(dist_comm _ _).trans hxy⟩

lemma visible_in (hp : p ∈ ({a,b,c} : Finset Pt)) (hx : x ∈ visible X p D) :
    x ∈ ({a,b,c} : Finset Pt) := by
  have hs : ({a,b,c} : Finset Pt).erase p ⊆ visible X p D := by
    intro q hq
    obtain ⟨hqp,hq⟩ := mem_erase.mp hq
    obtain ⟨r,hr,hrq,hrp⟩ := G.other hq p
    exact G.visible_other (active_sub (G.pins hq)) (G.apart hp hq hqp.symm)
      (active_sub (G.pins hr)) hrp ((dist_comm _ _).trans hrq)
  have he := eq_of_subset_of_card_le hs
    (by rw [card_erase_of_mem hp,G.size_three];exact G.fan_limit p)
  rw [← he] at hx
  exact (mem_erase.mp hx).2

lemma centers_limit : (centers X D s).card ≤ 3 := by
  rw [← G.size_three]
  apply card_le_card
  intro x hx
  obtain ⟨p,hp,hpx⟩ := G.pick (centers_sub hx)
  exact G.visible_in hp (G.visible_contact (active_sub (G.pins hp)) hx hpx)

lemma pair (hx : x ∈ active X D) (hy : y ∈ active X D) (hxy : dist x y = s) :
    ∃ p ∈ ({a,b,c} : Finset Pt), ∃ q ∈ ({a,b,c} : Finset Pt), FanEdge X D s p q x y := by
  let C : Finset Pt := {a,b,c}
  have build (p : Pt) (hp : p ∈ C) (q : Pt) (hq : q ∈ C)
      (hpx : dist p x = D) (hqy : dist q y = D) (hpq : p ≠ q) :
      FanEdge X D s p q x y := by
    have xn : x ≠ q := fun e => G.gap.ne (hxy.symm.trans (e.symm ▸ hqy))
    have yn : y ≠ p := fun e => G.gap.ne (hxy.symm.trans
      ((dist_comm _ _).trans (e.symm ▸ hpx)))
    exact ⟨active_sub (G.pins hp),active_sub (G.pins hq),active_sub hx,active_sub hy,
      G.apart hp hq hpq,hpx,hqy,hxy,xn,yn⟩
  obtain ⟨p,hp,hpx⟩ := G.pick hx
  obtain ⟨q,hq,hqy⟩ := G.pick hy
  by_cases hne : p = q
  · subst q
    by_cases h : ∃ r ∈ C, dist r y = D ∧ r ≠ p
    · obtain ⟨r,hr,hry,hrp⟩ := h
      exact ⟨p,hp,r,hr,build p hp r hr hpx hry hrp.symm⟩
    have hy' : y ∉ C := fun hy => h (G.other hy p)
    have hv : x ∈ visible X p D := by
      refine mem_visible.mpr ⟨mem_shell.mpr ⟨active_sub hx,hpx⟩,y,active_sub hy,
        (ne_of_length hqy G.pos).symm,?_⟩
      intro z hz
      rw [dist_comm y x,hxy]
      obtain ⟨hz,hz'⟩ := mem_shell.mp hz
      apply G.cap y (active_sub hy) z hz
      exact fun he => h ⟨z,G.cover (active_sub hy) hz he hy',
        (dist_comm _ _).trans he,(ne_of_length hz' G.pos).symm⟩
    obtain ⟨r,hr,hrx,hrp⟩ := G.other (G.visible_in hp hv) p
    exact ⟨r,hr,p,hp,build r hr p hp hrx hqy hrp⟩
  exact ⟨p,hp,q,hq,build p hp q hq hpx hqy hne⟩

lemma internals : distMult (active X D) s ≤ 3 := by
  apply (G.fan_mult (A := {a,b,c}) (fun _ hx _ hy he => G.pair hx hy he)).trans
  have h := hopf_pannwitz_aux _ _ rfl D G.pos (fun _ hx _ hy =>
    G.bound _ (active_sub (G.pins hx)) _ (active_sub (G.pins hy)))
  rwa [G.size_three] at h

end Triangle
end
end

section
variable {X A B : Finset Pt} {D s d : ℝ} {a b c x y : Pt}
-- NoTriangle
section
lemma Top.inner_spread (T : Top X D s)
    (h : ∀ a ∈ rest X D, ∀ b ∈ rest X D, dist a b ≠ s) :
    Spread (rim X D s) (smaller X D s) := by
  refine ⟨fun _ hd => pos_of_mem_distSet (mem_smaller.mp hd).2.2,?_⟩
  intro a ha b hb hn
  exact mem_smaller.mpr ⟨h _ (rim_sub ha) _ (rim_sub hb),
    ((T.rest_limit (rim_sub ha) (rim_subset hb)).trans_lt T.gap).ne,realize (rim_subset ha) (rim_subset hb) hn⟩

lemma Top.inner_six (T : Top X D s)
    (h : ∀ a ∈ rest X D, ∀ b ∈ rest X D, dist a b ≠ s)
    (hn : distMult (active X D) s + 2 * (centers X D s).card ≤ X.card) :
    (rim X D s).card + 6 ≤ X.card := by
  have h₁ := T.rim_surplus hn h (T.inner_spread h)
  have h₂ := T.palette_small
  omega

lemma two_sources (hA : A.card ≤ 2) (h : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
    (shell B a d ∩ shell B b d).card ≤ 1) : betweenCount A B d ≤ B.card+1 := by
  by_cases hc : A.card = 2
  · obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
    have hi := h a (by simp) b (by simp) hab
    have hu := card_le_card (union_subset (shell_sub (X := B) (a := a) (d := d))
      (shell_sub (X := B) (a := b) (d := d)))
    have he := card_union_add_card_inter (shell B a d) (shell B b d)
    simp only [betweenCount,sum_insert (show a ∉ ({b} : Finset Pt) by simp [hab]),sum_singleton]
    omega
  have hl : betweenCount A B d ≤ A.card * B.card := bound_between fun _ _ => card_le_card shell_sub
  have hh := Nat.mul_le_mul_right B.card (show A.card ≤ 1 by omega)
  omega

lemma Top.small_rim (T : Top X D s)
    (h : ∀ a ∈ rest X D, ∀ b ∈ rest X D, dist a b ≠ s)
    (hc : (centers X D s).card < (active X D).card) (hn : X.card ≤ 8) :
    (rim X D s).card ≤ 2 := by
  have hp := T.palette_small
  have hδ := card_pos.mpr T.smaller_nonempty
  obtain ⟨δ,he⟩ := card_eq_one.mp (show (smaller X D s).card = 1 by omega)
  obtain ⟨p,hp,hp'⟩ := not_subset.mp (fun h => hc.not_ge (card_le_card h))
  have uni (z : Pt) (hz : z ∈ rim X D s) : dist p z = δ := by
    have hne : p ≠ z := fun e => active_rim_out hp (e.symm ▸ hz)
    have hd : dist p z ∈ smaller X D s := mem_smaller.mpr
      ⟨fun e => hp' (mem_linked.mpr ⟨hp,z,hz,e⟩),
        ((dist_comm _ _).trans_lt ((T.rest_limit (rim_sub hz) (active_sub hp)).trans_lt T.gap)).ne,
        realize (active_sub hp) (rim_subset hz) hne⟩
    rwa [he,mem_singleton] at hd
  have all (z : Pt) (hz : z ∈ rim X D s) (u : Pt) (hu : u ∈ rim X D s) (hne : z ≠ u) :
      dist z u = δ := by
    have hd := (T.inner_spread h).cover _ hz _ hu hne
    rwa [he,mem_singleton] at hd
  by_contra! hgt
  obtain ⟨u,hu,v,hv,w,hw,huv,huw,hvw⟩ := choose_three hgt
  have hpos : 0 < δ := (T.inner_spread h).positive _ (by simp [he])
  have eq := arc_formula huv (all _ hu _ hw huw) (all _ hw _ hv hvw.symm)
    ((dist_comm _ _).trans (uni _ hu)) ((dist_comm _ _).trans (uni _ hw))
    ((dist_comm _ _).trans (uni _ hv))
  rw [all _ hu _ hv huv] at eq
  nlinarith only [eq,sq_pos_of_pos (sq_pos_of_pos hpos)]

namespace Triangle
variable (G : Triangle X D s a b c)
include G

lemma center_in (hx : x ∈ centers X D s) : x ∈ ({a,b,c} : Finset Pt) := by
  obtain ⟨p,hp,hpx⟩ := G.pick (centers_sub hx)
  exact G.visible_in hp (G.visible_contact (active_sub (G.pins hp)) hx hpx)

lemma no_box (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (hxy : x ≠ y) :
    (shell (centers X D s) x s ∩ shell (centers X D s) y s).card ≤ 1 := by
  by_contra! h
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp h
  simp only [mem_inter,mem_shell] at hp hq
  have hpC := G.center_in hp.1.1
  have hqC := G.center_in hq.1.1
  have hh : 0 < ((({a,b,c} : Finset Pt).erase p).erase q).card := by
    rw [card_erase_eq_ite,card_erase_of_mem hpC,G.size_three]
    split <;> omega
  obtain ⟨r,hr⟩ := card_pos.mp hh
  obtain ⟨hrq,hr⟩ := mem_erase.mp hr
  obtain ⟨hrp,hr⟩ := mem_erase.mp hr
  have ht := triangle_pair (G.apart hpC hqC hpq) (G.apart hpC hr hrp.symm)
    (G.apart hqC hr hrq.symm) (fun z (hz : z ∈ rim X D s) =>
      (dist_comm _ _).trans_le (G.rest_limit (rim_sub hz) (active_sub (G.pins hr)))) G.pos
  exact hxy (card_le_one.mp ht x
    (mem_inter.mpr ⟨mem_shell.mpr ⟨hx,(dist_comm _ _).trans hp.1.2⟩,
      mem_shell.mpr ⟨hx,(dist_comm _ _).trans hq.1.2⟩⟩) y
    (mem_inter.mpr ⟨mem_shell.mpr ⟨hy,(dist_comm _ _).trans hp.2.2⟩,
      mem_shell.mpr ⟨hy,(dist_comm _ _).trans hq.2.2⟩⟩))

theorem impossible : False := by
  have h : ∀ x ∈ rest X D, ∀ y ∈ rest X D, dist x y ≠ s :=
    fun _ hx _ hy => G.no_inner hx hy
  have hi := G.internals
  have hj := G.centers_limit
  have hlo := G.seven
  by_cases hn : 9 ≤ X.card
  · have hu := G.inner_six h (by omega)
    have hb := G.no_inner_budget h
    omega
  have hv := G.endpoints
  have hs := G.small_rim h (by omega) (by omega)
  have hh := two_sources hs (fun _ hx _ hy hne => G.no_box hx hy hne)
  have hm := G.many
  rw [G.split_s,empty_mult G.positive h,between_comm] at hm
  omega

end Triangle

lemma Bad.no_triangle (H : Bad X D) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : dist a b = D) (hac : dist a c = D) (hbc : dist b c = D) : False := by
  obtain ⟨s,T⟩ := H.top
  exact Triangle.impossible (a := a) (b := b) (c := c) ⟨T,ha,hb,hc,hab,hac,hbc⟩

theorem Top.ratio (T : Top X D s) : D^2 < 3*s^2 := by
  by_contra! h
  obtain ⟨a,b,c,G⟩ := T.find_triangle h
  exact G.impossible
end
end

-- Equilateral
section
structure Equi (a b c : Pt) (s : ℝ) : Prop where
  pos : 0 < s
  ab : dist a b = s
  ac : dist a c = s
  bc : dist b c = s

def quad (p q r : ℝ) : ℝ := p^2+q^2+r^2-p*q-q*r-r*p

variable {a b c x y : Pt} {s : ℝ}

namespace Equi

variable (E : Equi a b c s)
include E

lemma ab_ne : a ≠ b := ne_of_length E.ab E.pos
lemma ac_ne : a ≠ c := ne_of_length E.ac E.pos
lemma bc_ne : b ≠ c := ne_of_length E.bc E.pos

lemma area : 4 * turn a b c ^ 2 = 3*(s^2)^2 := by
  have ht := along_eq a b c
  rw [E.ab,E.ac,E.bc] at ht
  have ha : along a b c = s^2/2 := by linarith only [ht]
  have hh := coords a b c
  rw [ha,E.ab,E.ac] at hh
  linarith only [hh]

lemma grid (x : Pt) :
    2*along a b x = s^2 + dist a x^2 - dist b x^2 ∧
    4*turn a b c * turn a b x = s^2 * (s^2 + dist a x^2 + dist b x^2 - 2*dist c x^2) := by
  have ht := along_eq a b c
  rw [E.ab,E.ac,E.bc] at ht
  have ha : along a b c = s^2/2 := by linarith only [ht]
  have h₁ := coords a b c
  have h₂ := coords a b x
  have h₃ := coords_dist a b c x
  have h₄ := along_eq a b x
  rw [ha,E.ab] at h₁ h₃
  rw [E.ac] at h₁
  rw [E.ab] at h₂ h₄
  refine ⟨h₄,?_⟩
  linear_combination 2*h₁ + 2*h₂ - 2*h₃ - s^2*h₄

lemma metric (x y : Pt) :
    quad (dist a x^2 - dist a y^2) (dist b x^2 - dist b y^2)
      (dist c x^2 - dist c y^2) = 3*s^2*dist x y^2 := by
  have hl := (E.grid x).1
  have hr := (E.grid y).1
  have hn := (E.grid x).2
  have hm := (E.grid y).2
  have ht : (dist a x^2 - dist a y^2 + (dist b x^2 - dist b y^2) -
      2*(dist c x^2 - dist c y^2))^2 = 12*(turn a b x - turn a b y)^2 := by
    have he := congrArg (fun u : ℝ => u^2) (show 4 * turn a b c * (turn a b x - turn a b y)
        = s^2 * (dist a x^2 - dist a y^2 + (dist b x^2 - dist b y^2) -
      2*(dist c x^2 - dist c y^2)) by linarith only [hn,hm])
    apply mul_left_cancel₀ (sq_pos_of_pos (sq_pos_of_pos E.pos)).ne'
    linear_combination -he + 4*(turn a b x - turn a b y)^2*E.area
  have hu : (dist a x^2 - dist a y^2 - (dist b x^2 - dist b y^2))^2 =
      (2*(along a b x - along a b y))^2 := by congr 1; linarith only [hl,hr]
  have hc := coords_dist a b x y
  rw [E.ab] at hc
  unfold quad
  linarith only [ht,hu,hc]

lemma coordinates (x : Pt) :
    quad (dist a x^2) (dist b x^2) (dist c x^2) =
      s^2 * (dist a x^2 + dist b x^2 + dist c x^2 - s^2) := by
  have h := E.metric x a
  rw [dist_self,dist_comm b a,dist_comm c a,E.ab,E.ac,dist_comm x a] at h
  unfold quad at h ⊢
  linarith only [h]

lemma injective (hp : dist a x ^ 2 = dist a y ^ 2) (hq : dist b x ^ 2 = dist b y ^ 2)
    (hr : dist c x ^ 2 = dist c y ^ 2) : x = y := by
  have hm := E.metric x y
  rw [hp,hq,hr,sub_self,sub_self,sub_self] at hm
  norm_num [quad] at hm
  exact hm.resolve_left E.pos.ne'

lemma rotate (hp : dist a x ^ 2 = dist b y ^ 2) (hq : dist b x ^ 2 = dist c y ^ 2)
    (hr : dist c x ^ 2 = dist a y ^ 2) :
    dist x y ^ 2 = dist a x^2 + dist b x^2 + dist c x^2 - s^2 := by
  have hm := E.metric x y
  rw [← hp,← hq,← hr] at hm
  have he := E.coordinates x
  apply mul_left_cancel₀ (sq_pos_of_pos E.pos).ne'
  unfold quad at hm he
  linarith only [hm,he]

end Equi
end

-- ThreeRange
section
/-- Cyclic permutations of three numbers. -/
def Rot3 (p q r u v w : ℝ) : Prop :=
  (p=u ∧ q=v ∧ r=w) ∨ (p=v ∧ q=w ∧ r=u) ∨ (p=w ∧ q=u ∧ r=v)

def tone (d S Y r : ℝ) : Prop := r=d ∨ r=S ∨ r=Y

def short_tag (d S : ℝ) := if S^2 - 4*d*S + d^2 = 0 then S else S - 2*d

def long_tag (d S Y : ℝ) :=
  if quad d Y Y = S * (d+Y+Y-S) then Y else S

structure ThreeRange (d S Y : ℝ) : Prop where
  pos : 0 < d
  lt : d < S
  gap : S + 2*d ≤ Y
  hi : Y < 3*S

variable {d S Y p q r : ℝ}

namespace ThreeRange

variable (H : ThreeRange d S Y)
include H

lemma middle : 0 < S := H.pos.trans H.lt
lemma above : S < Y := by linarith only [H.pos,H.gap]
lemma big : 0 < Y := H.middle.trans H.above

lemma low_forbidden : ¬tone d S Y (d+d+short_tag d S-S) := by
  unfold short_tag
  split
  · rename_i he
    have hne : S ≠ 2*d := by
      intro ht
      rw [ht] at he
      nlinarith only [he,sq_pos_of_pos H.pos]
    rintro (h|h|h)
    · linarith only [h,H.pos]
    · exact hne (by linarith only [h])
    linarith only [h,H.gap,H.middle]
  rintro (h|h|h) <;> linarith only [h,H.lt,H.above,H.pos]

lemma high_forbidden : ¬tone d S Y (d+long_tag d S Y+Y-S) := by
  have ha : S ≤ long_tag d S Y := by unfold long_tag; split; exact H.above.le; exact le_rfl
  rintro (h|h|h) <;> linarith only [h,H.lt,H.above,H.pos,ha]

lemma other_forbidden : ¬tone d S Y (d+Y+S-S) := by
  rintro (h|h|h) <;> linarith only [h,H.lt,H.above,H.pos]

lemma short_self (he : quad d d d = S * (d+d+d-S)) : short_tag d S = d := by
  unfold quad at he
  have h : S = 3*d := by
    apply mul_left_cancel₀ H.middle.ne'
    linarith only [he]
  unfold short_tag
  split
  · rename_i hn
    rw [h] at hn
    nlinarith only [hn,sq_pos_of_pos H.pos]
  linarith only [h]

lemma short_pair (he : quad d d S = S * (d+d+S-S)) : short_tag d S = S := by
  unfold quad at he
  exact if_pos (by linarith only [he])

lemma long_pair (he : quad d S Y = S * (d+S+Y-S)) : long_tag d S Y = S := by
  unfold long_tag
  split
  · rename_i hh
    unfold quad at he hh
    linarith only [he,hh,mul_lt_mul_of_pos_left H.above H.pos]
  rfl

lemma classify (hp : tone d S Y p) (hq : tone d S Y q) (hr : tone d S Y r)
    (he : quad p q r = S*(p+q+r-S)) :
    Rot3 p q r d d (short_tag d S) ∨ Rot3 p q r d (long_tag d S Y) Y ∨ Rot3 p q r d Y S := by
  have h₁ := mul_nonneg (sub_nonneg.mpr H.gap) H.big.le
  have h₂ := mul_pos H.pos (sub_pos.mpr H.lt)
  have h₃ := mul_pos H.big (sub_pos.mpr H.hi)
  have h₄ := mul_pos H.middle (sub_pos.mpr H.above)
  have h₅ := mul_pos H.pos H.middle
  have h₆ := mul_pos H.middle H.middle
  unfold quad at he
  rcases hp with hp|hp|hp <;> rcases hq with hq|hq|hq <;> rcases hr with hr|hr|hr <;>
    subst p q r
  · rw [H.short_self (by unfold quad;linarith only [he])]
    exact Or.inl (Or.inl ⟨rfl,rfl,rfl⟩)
  · rw [H.short_pair (by unfold quad;linarith only [he])]
    exact Or.inl (Or.inl ⟨rfl,rfl,rfl⟩)
  · linarith only [he,h₁,sq_pos_of_pos (sub_pos.mpr H.lt)]
  · rw [H.short_pair (by unfold quad;linarith only [he])]
    exact Or.inl (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
  · linarith only [he,h₂,h₅]
  · rw [H.long_pair (by unfold quad;linarith only [he])]
    exact Or.inr (Or.inl (Or.inl ⟨rfl,rfl,rfl⟩))
  · linarith only [he,h₁,sq_pos_of_pos (sub_pos.mpr H.lt)]
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
  · have hh : long_tag d S Y = Y := if_pos (by unfold quad;linarith only [he])
    rw [hh]
    exact Or.inr (Or.inl (Or.inl ⟨rfl,rfl,rfl⟩))
  · rw [H.short_pair (by unfold quad;linarith only [he])]
    exact Or.inl (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))
  · linarith only [he,h₂,h₅]
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)))
  · linarith only [he,h₂,h₅]
  · linarith only [he,h₆]
  · linarith only [he,h₃]
  · rw [H.long_pair (by unfold quad;linarith only [he])]
    exact Or.inr (Or.inl (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))
  · linarith only [he,h₃]
  · linarith only [he,h₃,h₄]
  · linarith only [he,h₁,sq_pos_of_pos (sub_pos.mpr H.lt)]
  · rw [H.long_pair (by unfold quad;linarith only [he])]
    exact Or.inr (Or.inl (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)))
  · have hh : long_tag d S Y = Y := if_pos (by unfold quad;linarith only [he])
    rw [hh]
    exact Or.inr (Or.inl (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))
  · linarith only [he,h₃]
  · linarith only [he,h₃,h₄]
  · have hh : long_tag d S Y = Y := if_pos (by unfold quad;linarith only [he])
    rw [hh]
    exact Or.inr (Or.inl (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))
  · linarith only [he,h₃,h₄]
  · linarith only [he,h₄,h₆]

end ThreeRange
end

section
variable {X : Finset Pt} {a b c x y : Pt} {d p q r s D : ℝ}
-- Orbit
section
lemma Equi.orbit (E : Equi a b c s)
    (h : Rot3 (dist a x ^ 2) (dist b x ^ 2) (dist c x ^ 2) p q r)
    (k : Rot3 (dist a y ^ 2) (dist b y ^ 2) (dist c y ^ 2) p q r)
    (hne : x ≠ y) : dist x y ^ 2 = p+q+r-s^2 := by
  have u := E.rotate (x := x) (y := y)
  have v := E.rotate (x := y) (y := x)
  rw [dist_comm y x] at v
  have hi := E.injective (x := x) (y := y)
  rcases h with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;>
    rcases k with ⟨k₁,k₂,k₃⟩|⟨k₁,k₂,k₃⟩|⟨k₁,k₂,k₃⟩ <;>
    simp only [h₁,h₂,h₃,k₁,k₂,k₃,true_implies] at u v hi <;>
    first | exact (hne hi).elim
          | linarith only [u]
          | linarith only [v]

structure Three (X : Finset Pt) (D s d : ℝ) : Prop extends Top X D s where
  range : ThreeRange (d^2) (s^2) (D^2)
  minpos : 0 < d
  palette3 : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → dist a b = d ∨ dist a b = s ∨ dist a b = D

lemma Top.three (T : Top X D s) (h : (distSet X).card ≤ 3) : ∃ d, Three X D s d := by
  have hδ := card_pos.mpr T.smaller_nonempty
  have hs := T.smaller_card
  obtain ⟨d,he⟩ := card_eq_one.mp (show (smaller X D s).card = 1 by omega)
  have hd : d ∈ smaller X D s := by simp [he]
  have hp := pos_of_mem_distSet (mem_smaller.mp hd).2.2
  have hl := T.below hd
  have H (a : Pt) (ha : a ∈ X) (b : Pt) (hb : b ∈ X) (hne : a ≠ b) :
      dist a b = d ∨ dist a b = s ∨ dist a b = D := by
    by_contra! hn
    have hm := mem_smaller.mpr ⟨hn.2.1,hn.2.2,realize ha hb hne⟩
    rw [he,mem_singleton] at hm
    exact hn.1 hm
  refine ⟨d,T,⟨sq_pos_of_pos hp,(sq_lt_sq₀ hp.le T.positive.le).mpr hl,
    T.step_gap hp ?_,T.ratio⟩,hp,H⟩
  intro a ha b hb hne
  rcases H _ ha _ hb hne with h|h|h <;> rw [h] <;> linarith only [hl,T.gap]

namespace Three
variable (H : Three X D s d)
include H

lemma color (hx : x ∈ X) (hy : y ∈ X) (hn : x ≠ y) : tone (d^2) (s^2) (D^2) (dist x y ^ 2) := by
  rcases H.palette3 _ hx _ hy hn with he|he|he <;> simp [tone,he]

lemma no_equi (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (E : Equi a b c s) : False := by
  let A : Finset Pt := {a,b,c}
  let V := X \ A
  let U (i j k : ℝ) := V.filter fun x => Rot3 (dist a x ^ 2) (dist b x ^ 2) (dist c x ^ 2) i j k
  have lim (i j k : ℝ) (hf : ¬tone (d^2) (s^2) (D^2) (i+j+k-s^2)) : (U i j k).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    by_contra hne
    have h := H.color (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 hne
    rw [E.orbit hx' hy' hne] at h
    exact hf h
  let L := U (d^2) (d^2) (short_tag (d^2) (s^2))
  let M := U (d^2) (long_tag (d^2) (s^2) (D^2)) (D^2)
  let N := U (d^2) (D^2) (s^2)
  have hL : L.card ≤ 1 := lim _ _ _ H.range.low_forbidden
  have hM : M.card ≤ 1 := lim _ _ _ H.range.high_forbidden
  have hN : N.card ≤ 1 := lim _ _ _ H.range.other_forbidden
  have hs : V ⊆ L ∪ (M ∪ N) := by
    intro x hx
    obtain ⟨hxX,hx'⟩ := mem_sdiff.mp hx
    have he (z : Pt) (hz : z ∈ A) : z ≠ x := fun e => hx' (e ▸ hz)
    have h := H.range.classify (H.color ha hxX (he a (by simp [A])))
      (H.color hb hxX (he b (by simp [A]))) (H.color hc hxX (he c (by simp [A]))) (E.coordinates x)
    simp only [L,M,N,U,mem_union,mem_filter,hx,true_and]
    exact h
  have hl := (card_le_card hs).trans (card_union_le _ _)
  have hm := card_union_le M N
  have ha' : A ⊆ X := by simp [A,insert_subset_iff,ha,hb,hc]
  have he : V.card = X.card - 3 := by
    unfold V
    rw [card_sdiff_of_subset ha']
    simp [A,E.ab_ne,E.ac_ne,E.bc_ne]
  have := H.seven
  omega

end Three
end
end

section
variable {X : Finset Pt} {a b c x y : Pt} {d s D t : ℝ}
-- ThreeDistance
section
namespace Three
variable (H : Three X D s d)
include H

lemma chord (ha : a ∈ shell X x s) (hb : b ∈ shell X x s) (hx : x ∈ X) (hab : a ≠ b) :
    dist a b = d ∨ dist a b = D := by
  obtain ⟨ha,hxa⟩ := mem_shell.mp ha
  obtain ⟨hb,hxb⟩ := mem_shell.mp hb
  rcases H.palette3 _ ha _ hb hab with h|h|h
  · exact Or.inl h
  · exact (H.no_equi hx ha hb ⟨H.positive,hxa,hxb,h⟩).elim
  exact Or.inr h

lemma chord_repeat (ha : a ∈ shell X x s) (hb : b ∈ shell X x s) (hc : c ∈ shell X x s)
    (hx : x ∈ X) (hab : a ≠ b) (hac : a ≠ c) (h : dist a b = dist b c) : False := by
  have e := arc_formula hac rfl h.symm ((dist_comm _ _).trans (mem_shell.mp ha).2)
    ((dist_comm _ _).trans (mem_shell.mp hb).2) ((dist_comm _ _).trans (mem_shell.mp hc).2)
  have H' := H.range
  rcases H.chord ha hb hx hab with hd|hd
  · rw [hd] at e
    rcases H.chord ha hc hx hac with he|he
    · rw [he] at e
      nlinarith only [e,mul_lt_mul_of_pos_left H'.lt H'.pos,sq_pos_of_pos H'.pos]
    rw [he] at e
    nlinarith only [e,sq_pos_of_pos (sub_pos.mpr H'.lt),mul_le_mul_of_nonneg_left H'.gap H'.middle.le]
  rw [hd] at e
  have hu := sq_cap (H.bound _ (shell_sub ha) _ (shell_sub hc))
  nlinarith only [e,mul_lt_mul_of_pos_left H'.hi H'.big,mul_le_mul_of_nonneg_left hu H'.middle.le]

theorem impossible : False := by
  obtain ⟨x,hx,he⟩ := deg_three H.positive H.many
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := choose_three he
  by_cases hu : dist a b = dist b c
  · exact H.chord_repeat ha hb hc hx hab hac hu
  by_cases hv : dist a c = dist b c
  · exact H.chord_repeat ha hc hb hx hac hab (hv.trans (dist_comm _ _))
  apply H.chord_repeat hb ha hc hx hab.symm hbc
  rw [dist_comm b a]
  rcases H.chord ha hb hx hab with h₁|h₁ <;>
    rcases H.chord ha hc hx hac with h₂|h₂ <;>
    rcases H.chord hb hc hx hbc with h₃|h₃ <;> grind

end Three

lemma Bad.four_colors (H : Bad X D) : 4 ≤ (distSet X).card := by
  by_contra! h
  obtain ⟨s,T⟩ := H.top
  obtain ⟨_,H'⟩ := T.three (by omega)
  exact H'.impossible

lemma Bad.nine (H : Bad X D) : 9 ≤ X.card := by
  have := H.four_colors
  have := H.palette
  omega

theorem first_eight (hlo : 5 ≤ X.card) (hhi : X.card ≤ 8) :
    2 ≤ (OMA.S_erdos_132.rareDistances X).card := by
  by_contra h
  obtain ⟨_,H⟩ := bad_of_failure hlo h
  have := H.nine
  omega

theorem first_triangular (hlo : 5 ≤ X.card)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : dist a b = D) (hac : dist a c = D) (hbc : dist b c = D)
    (hD : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D) :
    2 ≤ (OMA.S_erdos_132.rareDistances X).card := by
  by_contra h
  obtain ⟨d,H⟩ := bad_of_failure hlo h
  have hd : d = D := by
    apply le_antisymm
    · obtain ⟨x,hx,y,hy,_,he⟩ := (mem_distSet_iff _ _).mp H.mem
      exact he.symm.trans_le (hD x hx y hy)
    exact hab.symm.trans_le (H.bound _ ha _ hb)
  subst d
  exact H.no_triangle ha hb hc hab hac hbc
end
end

-- Third
section
structure Third (X : Finset Pt) (D s t : ℝ) : Prop extends Top X D s where
  third : t ∈ smaller X D s
  largest : ∀ u ∈ smaller X D s, u ≤ t

def lower (X : Finset Pt) (D s t : ℝ) := (smaller X D s).erase t

variable {X : Finset Pt} {D s t d : ℝ} {x y : Pt}

lemma Top.third_top (T : Top X D s) : ∃ t, Third X D s t :=
  ⟨_,T,max'_mem _ T.smaller_nonempty,fun _ hd => le_max' _ _ hd⟩

namespace Third

variable (H : Third X D s t)
include H

lemma realized : t ∈ distSet X := (mem_smaller.mp H.third).2.2
lemma tpos : 0 < t := pos_of_mem_distSet H.realized
lemma lt : t < s := H.below H.third
lemma many_t : X.card + 1 ≤ distMult X t := H.frequent _ H.realized (H.lt.trans H.gap).ne

lemma low_card : (lower X D s t).card + 3 = (distSet X).card := by
  have := H.smaller_card
  have := card_erase_add_one H.third
  unfold lower
  omega

lemma low (h : d ∈ lower X D s t) : d < t :=
  lt_of_le_of_ne (H.largest _ (mem_erase.mp h).2) (mem_erase.mp h).1

lemma cap_t (hx : x ∈ X) (hy : y ∈ X) (h : dist x y < s) : dist x y ≤ t := by
  by_cases he : x = y
  · rw [he,dist_self]
    exact H.tpos.le
  exact H.largest _ (mem_smaller.mpr ⟨h.ne,(h.trans H.gap).ne,realize hx hy he⟩)

lemma next (hx : x ∈ X) (hy : y ∈ X) (h : dist x y ≤ s) (ht : t < dist x y) :
    dist x y = s := h.eq_or_lt.resolve_right (fun h => ht.not_ge (H.cap_t hx hy h))

lemma low_spread (hx : ∀ x ∈ rim X D s, ∀ y ∈ rim X D s, dist x y < t) :
    Spread (rim X D s) (lower X D s t) := by
  refine ⟨fun _ hd => pos_of_mem_distSet (mem_smaller.mp (mem_erase.mp hd).2).2.2,?_⟩
  intro a ha b hb hn
  have hl := hx _ ha _ hb
  exact mem_erase.mpr ⟨hl.ne,mem_smaller.mpr ⟨(hl.trans H.lt).ne,
    ((hl.trans H.lt).trans H.gap).ne,realize (rim_subset ha) (rim_subset hb) hn⟩⟩

lemma inner_eight (h : ∀ a ∈ rest X D, ∀ b ∈ rest X D, dist a b ≠ s)
    (hn : distMult (active X D) s + 2 * (centers X D s).card ≤ X.card)
    (hx : ∀ x ∈ rim X D s, ∀ y ∈ rim X D s, dist x y < t) :
    (rim X D s).card + 8 ≤ X.card := by
  have := H.rim_surplus hn h (H.low_spread hx)
  have := H.palette
  have := H.low_card
  omega

end Third
end

section
variable {W Y X : Finset Pt} {P : Finset ℝ} {p : ℕ → Pt} {m : ℕ} {D s t : ℝ}
-- OddMax
section
lemma Tight.odd_active (H : Tight W P p m D) (hw : W.card = 2*m+1)
    (h : p 0 ∈ active W D) : ∀ x ∈ W, ∃ y ∈ W, dist x y = D := by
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
  exact ⟨p (i+m),H.walk.mem _,ht i⟩

lemma Held.odd_uniform (H : Held W) (S : Spread W P) (hw : 2 ≤ W.card)
    (h : 2 * P.card < W.card) : Uniform W P := by
  obtain ⟨x,y,B,hmax⟩ := H.base hw
  obtain ⟨p,A,hp⟩ := H.walk hw B.left
  let D := dist x y
  have hD : D ∈ P := S.cover _ B.left _ B.right B.ne
  have T : Tight W P p P.card D := ⟨A,S,rfl,h.le,hD,hmax⟩
  have ht : p 0 ∈ active W D := by
    rw [hp]
    exact mem_active.mpr ⟨B.left,y,B.right,rfl⟩
  have hc := T.range
  have he : W.card = 2*P.card+1 := by omega
  have hl (d) (hd : d ∈ P) : d ≤ D := by
    by_contra! hlt
    have hw' : W.card ≤ 2 * (P.erase d).card + 1 := by
      apply H.altman
      refine ⟨fun _ hd => S.positive _ (mem_erase.mp hd).2,?_⟩
      exact fun _ ha _ hb hn => mem_erase.mpr
        ⟨((hmax _ ha _ hb).trans_lt hlt).ne,S.cover _ ha _ hb hn⟩
    have := card_erase_add_one hd
    omega
  exact (force_uniform S hD hl hmax (T.odd_active he ht) h).2

theorem Held.extra (H : Held W) (S : Spread Y P) (h : W ⊆ Y) (hY : W.card < Y.card) :
    W.card ≤ 2 * P.card := by
  by_contra! hh
  obtain ⟨z,hz,hout⟩ := exists_mem_notMem_of_card_lt_card hY
  have hw : 2 ≤ W.card := by
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < W.card by omega)
    have := card_pos.mpr (show P.Nonempty from
      ⟨dist z u,S.cover _ hz _ (h hu) (fun e => hout (e ▸ hu))⟩)
    omega
  have S' : Spread W P := ⟨S.positive,fun _ ha _ hb hn => S.cover _ (h ha) _ (h hb) hn⟩
  apply (H.odd_uniform S' hw hh).cannot_add (z := z) hh
  exact fun _ hu => S.cover _ hz _ (h hu) (fun e => hout (e ▸ hu))

lemma Third.rest_low (H : Third X D s t)
    (hx : ∀ x ∈ rest X D, ∀ y ∈ rest X D, dist x y < t) :
    Spread (rest X D) (lower X D s t) := by
  refine ⟨fun _ hd => pos_of_mem_distSet (mem_smaller.mp (mem_erase.mp hd).2).2.2,?_⟩
  intro a ha b hb hn
  have hl := hx _ ha _ hb
  exact mem_erase.mpr ⟨hl.ne,mem_smaller.mpr ⟨(hl.trans H.lt).ne,
    ((hl.trans H.lt).trans H.gap).ne,realize (rest_sub ha) (rest_sub hb) hn⟩⟩

lemma Third.extra_low (H : Third X D s t)
    (hv : (active X D).card ≤ 5)
    (hx : ∀ x ∈ rest X D, ∀ y ∈ rest X D, dist x y < t) :
    (rim X D s).card + 7 ≤ X.card := by
  have hy := card_rest X D
  have hw := H.rim_held.altman (H.low_spread (fun _ h _ k => hx _ (rim_sub h) _ (rim_sub k)))
  have hp := H.palette
  have hl := H.low_card
  have := H.rim_held.extra (H.rest_low hx) rim_sub (by omega)
  omega
end
end

-- CycleWidth
section
/-- An odd obstruction to two-colouring the diameter graph. -/
def Nonbip (X : Finset Pt) (D : ℝ) : Prop :=
  ∀ f : Pt → Bool, ∃ a ∈ X, ∃ b ∈ X, dist a b = D ∧ f a = f b

variable {X : Finset Pt} {D s t : ℝ} {x y : Pt}

lemma stretch (hp : 0 < dist x y) (h : dist x y ≤ D) :
    ∃ a b : Pt, dist a b = D ∧ dist a x = (D-dist x y)/2 ∧ dist b y = (D-dist x y)/2 := by
  let r := (D-dist x y) / (2*dist x y)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr h) (by positivity)
  have he : r * dist x y = (D-dist x y)/2 := by unfold r;field_simp
  let a := blend x y (-r)
  let b := blend y x (-r)
  have ee : dist a b ^ 2 = ((1+2*r)*dist x y) ^ 2 := by
    rw [mul_pow,dist_sq_pt,dist_sq_pt]
    simp only [a,b,blend,mkPt_zero,mkPt_one]
    ring
  have ab : dist a b = (1+2*r)*dist x y :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp ee).resolve_right
      (by have := dist_nonneg (x := a) (y := b); nlinarith)
  have small (u v : Pt) : dist (blend u v (-r)) u = r*dist u v := by
    have hsq : dist (blend u v (-r)) u ^ 2 = (r*dist u v)^2 := by
      rw [mul_pow,dist_sq_pt,dist_sq_pt]
      simp only [blend,mkPt_zero,mkPt_one]
      ring
    have hn := mul_nonneg hr (dist_nonneg (x := u) (y := v))
    exact le_antisymm ((sq_le_sq₀ dist_nonneg hn).mp hsq.le) ((sq_le_sq₀ hn dist_nonneg).mp hsq.ge)
  exact ⟨a,b,by linarith only [ab,he],(small x y).trans he,by unfold b;rw [small,dist_comm y x,he]⟩

lemma Nonbip.obstruct (N : Nonbip X D) (hp : 0 < D) (h : dist x y = D)
    (hl : ∀ a ∈ X, dist x a < D) (hr : ∀ a ∈ X, dist y a < D) : False := by
  obtain ⟨a,ha,b,hb,he,hs⟩ := N (fun z => decide (0 ≤ turn x y z))
  have ht : (0 ≤ turn x y a) ↔ 0 ≤ turn x y b := by simpa using hs
  have hx : x ≠ y := ne_of_length h hp
  have cut (e : ℝ) (he' : e^2 = 1) (ha' : 0 ≤ e * turn x y a) (hb' : 0 ≤ e * turn x y b) :
      False := by
    have ne (u : Pt) (hu : u ∈ X) : u ≠ x ∧ u ≠ y := by
      constructor
      · rintro rfl
        exact (hr _ hu).ne ((dist_comm _ _).trans h)
      · rintro rfl
        exact (hl _ hu).ne h
    rw [← h] at hl hr he
    rcases side_opposite he' hx (hl _ ha).le (hr _ ha).le (hl _ hb).le (hr _ hb).le
        ha' hb' he.ge with h'|h'|h'|h'
    · exact (ne _ ha).1 h'
    · exact (ne _ ha).2 h'
    · exact (ne _ hb).1 h'
    · exact (ne _ hb).2 h'
  by_cases h' : 0 ≤ turn x y a
  · exact cut 1 (by norm_num) (by simpa) (by simpa using ht.mp h')
  have hh := mt ht.mpr h'
  exact cut (-1) (by norm_num) (by linarith) (by linarith)

lemma Nonbip.width (N : Nonbip X D) (T : Top X D s) (hx : x ∈ rest X D)
    (hy : y ∈ rest X D) : dist x y ≤ 2*s-D := by
  have hd := T.ratio
  have hh : D < 2*s := by nlinarith only [hd,T.pos,T.positive]
  by_contra! hl
  have hp : 0 < dist x y := by linarith
  obtain ⟨a,b,hab,hax,hby⟩ := stretch hp (T.bound _ (rest_sub hx) _ (rest_sub hy))
  apply N.obstruct T.pos hab
  · intro z hz
    linarith only [dist_triangle a x z,T.rest_limit hx hz,hax,hl]
  · intro z hz
    linarith only [dist_triangle b y z,T.rest_limit hy hz,hby,hl]

lemma Nonbip.inside (N : Nonbip X D) (T : Top X D s) (hx : x ∈ rest X D)
    (hy : y ∈ rest X D) : dist x y < s := by
  linarith only [N.width T hx hy,T.gap]

lemma Top.rest_far (T : Top X D s) (hx : x ∈ rest X D) (hy : y ∈ active X D) :
    D-s ≤ dist x y := by
  obtain ⟨z,hz,he⟩ := active_support hy
  linarith only [dist_triangle y x z,T.rest_limit hx (active_sub hz),dist_comm y x,he]

lemma Top.rest_diam (T : Top X D s) (hc : 2 ≤ (rest X D).card) :
    ∃ x ∈ rest X D, ∃ y ∈ rest X D, D-s ≤ dist x y := by
  obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp hc
  have hp : (distSet (rest X D)).Nonempty := ⟨_,realize hu hv hn⟩
  let d := (distSet (rest X D)).max' hp
  obtain ⟨x,hx,y,hy,hne,hxy⟩ := (mem_distSet_iff _ d).mp (max'_mem _ hp)
  refine ⟨x,hx,y,hy,?_⟩
  rw [hxy]
  by_contra! hs
  have hd : d ∈ distSet X := hxy ▸ realize (rest_sub hx) (rest_sub hy) hne
  have hlt : d < D := by linarith only [T.positive,hs]
  have hpos := pos_of_mem_distSet hd
  have hv' := T.limit hpos hlt
  have hw' : distMult (rest X D) d ≤ (rest X D).card := by
    apply hopf_pannwitz_aux _ _ rfl _ hpos
    intro a ha b hb
    by_cases h : a = b
    · simpa [h] using hpos.le
    exact le_max' _ _ (realize ha hb h)
  have hz : betweenCount (rest X D) (active X D) d = 0 := by
    apply sum_eq_zero
    intro a ha
    apply card_eq_zero.mpr
    ext b
    simp only [mem_shell,notMem_empty,iff_false]
    exact fun h => (hs.trans_le (T.rest_far ha h.1)).ne h.2.symm
  have hf : distMult X d = distMult (active X D) d + distMult (rest X D) d +
      betweenCount (active X D) (rest X D) d := split_mult active_sub hpos
  rw [between_comm,hz] at hf
  have := T.frequent _ hd hlt.ne
  have := card_rest X D
  omega

theorem Nonbip.ratio (N : Nonbip X D) (T : Top X D s) (hc : 2 ≤ (rest X D).card) :
    2*D ≤ 3*s := by
  obtain ⟨x,hx,y,hy,h⟩ := T.rest_diam hc
  linarith only [h,N.width T hx hy]
end

-- Chart
section
/-- Squared length in units of r. -/
def scaled (r d : ℝ) := d^2 / r^2

structure Chart (r : ℝ) where
  pos : 0 < r
  u : Pt → ℝ
  v : Pt → ℝ
  metric : ∀ x y, scaled r (dist x y) = (u x - u y)^2 + (v x - v y)^2

variable {a b c x y : Pt} {r d s : ℝ}

lemma scaled_le (hr : 0 < r) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    scaled r d ≤ scaled r s ↔ d ≤ s :=
  (div_le_div_iff_of_pos_right (sq_pos_of_pos hr)).trans (sq_le_sq₀ hd hs)

lemma scaled_lt (hr : 0 < r) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    scaled r d < scaled r s ↔ d < s :=
  (div_lt_div_iff_of_pos_right (sq_pos_of_pos hr)).trans (sq_lt_sq₀ hd hs)

lemma scaled_eq (hr : 0 < r) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    scaled r d = scaled r s ↔ d = s :=
  ⟨fun he => le_antisymm ((scaled_le hr hd hs).mp he.le) ((scaled_le hr hs hd).mp he.ge),
    fun h => congrArg _ h⟩

lemma scaled_twice (hr : 0 < r) : scaled (r/2) r = 4 := by
  unfold scaled
  field_simp
  <;> ring

namespace Chart

def mirror (C : Chart r) : Chart r where
  pos := C.pos
  u x := -C.u x
  v := C.v
  metric x y := by rw [C.metric];ring

def swap (C : Chart r) : Chart r where
  pos := C.pos
  u := C.v
  v := C.u
  metric x y := by rw [C.metric,add_comm]

def flip (C : Chart r) : Chart r := C.swap.mirror.swap

lemma inj (C : Chart r) (hu : C.u x = C.u y) (hv : C.v x = C.v y) : x = y := by
  have hh := C.metric x y
  rw [hu,hv] at hh
  have hr := C.pos.ne'
  simpa [scaled,hr] using hh

lemma axis (hr : 0 < r) (he : dist a b = 2*r) :
    ∃ C : Chart r, C.u a = -1 ∧ C.v a = 0 ∧ C.u b = 1 ∧ C.v b = 0 := by
  let u (z : Pt) := along a b z / (2*r^2) - 1
  let v (z : Pt) := turn a b z / (2*r^2)
  have h (x y : Pt) : scaled r (dist x y) = (u x - u y)^2 + (v x - v y)^2 := by
    have hh := coords_dist a b x y
    rw [he] at hh
    unfold u v scaled
    field_simp
    <;> linarith only [hh]
  refine ⟨⟨hr,u,v,h⟩,?_,?_,?_,?_⟩ <;> dsimp [u,v] <;> simp only [along_first,along_last,
    turn_first,turn_last,zero_div,he] <;> first | norm_num | skip
  field_simp
  <;> ring

end Chart

/-- Diameters with no additional diameter joining their endpoints. -/
structure Loose (X : Finset Pt) (D s : ℝ) (a b c p : Pt) : Prop extends
    Top X D s, TwoBars X D a b c p where
  ac_le : dist a c ≤ s
  ad_le : dist a p ≤ s
  bc_le : dist b c ≤ s
  bd_le : dist b p ≤ s

variable {X : Finset Pt} {D : ℝ} {p : Pt}

namespace Loose

variable (L : Loose X D s a b c p)
include L

lemma short_ratio : D^2 ≤ 2*s^2 := by
  have he := four_le a b c p
  rw [L.ab,L.cd] at he
  linarith only [he,sq_cap L.ac_le,sq_cap L.ad_le,sq_cap L.bc_le,sq_cap L.bd_le]

lemma square (h : 2*s^2 ≤ D^2) :
    D^2 = 2*s^2 ∧ dist a c = s ∧ dist a p = s ∧ dist b c = s ∧ dist b p = s := by
  have he := four_le a b c p
  rw [L.ab,L.cd] at he
  have f (x y : Pt) (hxy : dist x y ^ 2 = s^2) : dist x y = s :=
    le_antisymm ((sq_le_sq₀ dist_nonneg L.positive.le).mp hxy.le)
      ((sq_le_sq₀ L.positive.le dist_nonneg).mp hxy.ge)
  refine ⟨le_antisymm L.short_ratio h,f _ _ ?_,f _ _ ?_,f _ _ ?_,f _ _ ?_⟩ <;>
    linarith only [he,h,sq_cap L.ac_le,sq_cap L.ad_le,sq_cap L.bc_le,sq_cap L.bd_le]

end Loose
end

-- Square
section
def box (a b c p : Pt) : Finset Pt := {a,b,c,p}

def sqR (u v : ℝ) := u^2 + v^2
def arm (u v : ℝ) := 1 + sqR u v + 2*u
def toe (u v : ℝ) := 1 + sqR u v - 2*u

structure Square (X : Finset Pt) (D s : ℝ) (a b c p : Pt) (C : Chart (D/2)) : Prop
    extends Loose X D s a b c p where
  norm : scaled (D/2) s = 2
  ua : C.u a = -1
  va : C.v a = 0
  ub : C.u b = 1
  vb : C.v b = 0
  uc : C.u c = 0
  vc : C.v c = -1
  up : C.u p = 0
  vp : C.v p = 1

variable {X : Finset Pt} {D s r : ℝ} {a b c p x y : Pt} {C : Chart (D/2)}

lemma Loose.frame (L : Loose X D s a b c p) (h : 2*s^2 ≤ D^2) :
    ∃ C : Chart (D/2), Square X D s a b c p C := by
  have h₀ := L.pos
  obtain ⟨C,ha,h₁,hb,h₂⟩ := Chart.axis (half_pos h₀) (a := a) (b := b) (by rw [L.ab];ring)
  obtain ⟨he,hac,hap,hbc,hbp⟩ := L.square h
  have hs : scaled (D/2) s = 2 := by
    unfold scaled
    rw [div_pow,he]
    have hp := L.positive
    field_simp
    <;> ring
  have aux (x : Pt) (hx : dist a x = s) (hx' : dist b x = s) :
      C.u x = 0 ∧ (C.v x)^2 = 1 := by
    have f := C.metric a x
    have g := C.metric b x
    rw [ha,h₁,hx,hs] at f
    rw [hb,h₂,hx',hs] at g
    have hi : C.u x = 0 := by linarith only [f,g]
    rw [hi] at f
    exact ⟨hi,by linarith only [f]⟩
  obtain ⟨huc,hvc⟩ := aux c hac hbc
  obtain ⟨hup,hvp⟩ := aux p hap hbp
  have hh : C.v c = -C.v p :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (hvc.trans hvp.symm)).resolve_left
      (fun e => ne_of_length L.cd L.pos (C.inj (huc.trans hup.symm) e))
  rcases sq_eq_one_iff.mp hvc with hv | hv
  · exact ⟨C.flip,L,hs,ha,by change -C.v a = 0;linarith,hb,by change -C.v b = 0;linarith,
      huc,by change -C.v c = -1;linarith,hup,by change -C.v p = 1;linarith⟩
  exact ⟨C,L,hs,ha,h₁,hb,h₂,huc,hv,hup,by linarith⟩

namespace Square

variable (Q : Square X D s a b c p C)
include Q

lemma mirror : Square X D s b a c p C.mirror := by
  refine ⟨⟨Q.toTop,⟨Q.hb,Q.ha,Q.hc,Q.hd,(dist_comm _ _).trans Q.ab,Q.cd,
    Q.bc,Q.bd,Q.ac,Q.ad⟩,Q.bc_le,Q.bd_le,Q.ac_le,Q.ad_le⟩,
    Q.norm,?_,Q.vb,?_,Q.va,?_,Q.vc,?_,Q.vp⟩ <;> simp [Chart.mirror,Q.ua,Q.ub,Q.uc,Q.up]

lemma flip : Square X D s a b p c C.flip := by
  refine ⟨⟨Q.toTop,⟨Q.ha,Q.hb,Q.hd,Q.hc,Q.ab,(dist_comm _ _).trans Q.cd,
    Q.ad,Q.ac,Q.bd,Q.bc⟩,Q.ad_le,Q.ac_le,Q.bd_le,Q.bc_le⟩,
    Q.norm,Q.ua,?_,Q.ub,?_,Q.up,?_,Q.uc,?_⟩ <;> simp [Chart.flip,Chart.mirror,Chart.swap,Q.va,Q.vb,Q.vc,Q.vp]

lemma ab_ne : a ≠ b := ne_of_length Q.ab Q.pos
lemma cp_ne : c ≠ p := ne_of_length Q.cd Q.pos

lemma sub : box a b c p ⊆ active X D :=
  insert_subset_iff.mpr ⟨mem_pin Q.ha Q.hb Q.ab,insert_subset_iff.mpr
    ⟨mem_pin' Q.ha Q.hb Q.ab,insert_subset_iff.mpr
    ⟨mem_pin Q.hc Q.hd Q.cd,singleton_subset_iff.mpr (mem_pin' Q.hc Q.hd Q.cd)⟩⟩⟩

lemma card : (box a b c p).card = 4 := by
  simp [box,Q.ab_ne,Q.ac,Q.ad,Q.bc,Q.bd,Q.cp_ne]

lemma left (x : Pt) : scaled (D/2) (dist x a) = arm (C.u x) (C.v x) := by
  rw [C.metric,Q.ua,Q.va]; unfold arm sqR;ring

lemma right (x : Pt) : scaled (D/2) (dist x b) = toe (C.u x) (C.v x) := by
  rw [C.metric,Q.ub,Q.vb]; unfold toe sqR;ring

lemma bottom (x : Pt) : scaled (D/2) (dist x c) = arm (C.v x) (C.u x) := by
  rw [C.metric,Q.uc,Q.vc]; unfold arm sqR;ring

lemma upper (x : Pt) : scaled (D/2) (dist x p) = toe (C.v x) (C.u x) := by
  rw [C.metric,Q.up,Q.vp]; unfold toe sqR;ring

lemma scaled_pair : D^2 = 2*s^2 := by
  have h := Q.norm
  unfold scaled at h
  rw [div_eq_iff (sq_pos_of_pos C.pos).ne'] at h
  linarith only [h]

lemma sides : dist a c = s ∧ dist a p = s ∧ dist b c = s ∧ dist b p = s :=
  (Q.square Q.scaled_pair.ge).2

end Square
end

-- BoxBounds
section
def summits (k u v : ℝ) : Prop := sqR u v + 2*|u| ≤ k ∧ sqR u v + 2*|v| ≤ k
def InBox (u v : ℝ) := summits 1 u v
def corner : ℝ := (Real.sqrt 3 - 1)/2
def apex : ℝ := (Real.sqrt 7 - 1)/2
def bottomSq : ℝ := 8*corner^2

variable {k r u v x y t : ℝ}

lemma corner_prop : 2*corner^2 + 2*corner = 1 := by
  unfold corner
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma apex_prop : 2*apex^2 + 2*apex = 3 := by
  unfold apex
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]

lemma corner_range : 0.366 < corner ∧ corner < 0.367 := by
  have h : 0 ≤ corner + 1/2 := by unfold corner;linarith [Real.sqrt_nonneg 3]
  constructor <;> nlinarith only [h,corner_prop]

lemma apex_range : 0.8228 < apex ∧ apex < 0.8229 := by
  have h : 0 ≤ apex + 1/2 := by unfold apex;linarith [Real.sqrt_nonneg 7]
  constructor <;> nlinarith only [h,apex_prop]

lemma bottom_range : 1 < bottomSq ∧ bottomSq < 1.1 := by
  unfold bottomSq
  constructor <;> nlinarith only [corner_range.1,corner_range.2]

lemma sqR_swap (u v : ℝ) : sqR u v = sqR v u := add_comm _ _
lemma sqR_nonneg (u v : ℝ) : 0 ≤ sqR u v := add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma summits_of_bounds (ha : arm u v ≤ 1+k) (hb : toe u v ≤ 1+k)
    (hc : arm v u ≤ 1+k) (hp : toe v u ≤ 1+k) : summits k u v := by
  unfold arm at ha hc
  unfold toe at hb hp
  rw [sqR_swap v] at hc hp
  constructor <;> rw [abs_eq_max_neg,max_def] <;> split <;> linarith

lemma summits.limit (H : summits k u v) (ht : 0 ≤ t) (he : 2*t^2+2*t=k) :
    sqR u v ≤ 2*t^2 ∧ (sqR u v = 2*t^2 → |u| = t ∧ |v| = t) := by
  have hh : ∀ w z : ℝ, sqR w z ≤ 2*t^2 ∨ t < |w| ∨ t < |z| := by
    intro w z
    by_contra! h
    have h₁ := (sq_le_sq₀ (abs_nonneg _) ht).mpr h.2.1
    have h₂ := (sq_le_sq₀ (abs_nonneg _) ht).mpr h.2.2
    rw [sq_abs] at h₁ h₂
    unfold sqR at h
    linarith [h.1]
  constructor
  · rcases hh u v with h|h|h
    · exact h
    · linarith only [he,h,H.1]
    linarith only [he,h,H.2]
  intro h
  have h₁ : |u| ≤ t := by linarith only [he,h,H.1]
  have h₂ : |v| ≤ t := by linarith only [he,h,H.2]
  have hu := (sq_le_sq₀ (abs_nonneg _) ht).mpr h₁
  have hv := (sq_le_sq₀ (abs_nonneg _) ht).mpr h₂
  unfold sqR at h
  rw [← sq_abs u,← sq_abs v] at h
  constructor
  · exact le_antisymm h₁ ((sq_le_sq₀ ht (abs_nonneg _)).mp (by linarith only [hv,h]))
  exact le_antisymm h₂ ((sq_le_sq₀ ht (abs_nonneg _)).mp (by linarith only [hu,h]))

lemma InBox.bound (H : InBox u v) : sqR u v ≤ 2*corner^2 :=
  (summits.limit H (by linarith [corner_range.1] : 0 ≤ corner) corner_prop).1

lemma InBox.equality (H : InBox u v) (h : sqR u v = 2*corner^2) :
    |u| = corner ∧ |v| = corner :=
  (summits.limit H (by linarith [corner_range.1] : 0 ≤ corner) corner_prop).2 h

lemma InBox.small (H : InBox u v) : sqR u v < 0.27 := by
  linarith only [H.bound,corner_prop,corner_range.1]

lemma norm_flip (u v x y : ℝ) :
    sqR (u-x) (v-y) + sqR (u+x) (v+y) = 2*sqR u v + 2*sqR x y := by
  unfold sqR
  ring

lemma InBox.dual (H : InBox u v) (h : summits 3 x y) : sqR (u-x) (v-y) < 4 := by
  have hl := (h.limit (by linarith [apex_range.1] : 0 ≤ apex) apex_prop).1
  linarith only [H.small,hl,apex_prop,apex_range.1,norm_flip u v x y,sqR_nonneg (u+x) (v+y)]

lemma InBox.pair (H : InBox u v) (h : InBox x y) : sqR (u-x) (v-y) ≤ bottomSq := by
  unfold bottomSq
  linarith only [H.bound,h.bound,norm_flip u v x y,sqR_nonneg (u+x) (v+y)]

lemma InBox.far (H : InBox u v) (h : InBox x y) (hf : bottomSq ≤ sqR (u-x) (v-y)) :
    |u| = corner ∧ |v| = corner ∧ x = -u ∧ y = -v := by
  unfold bottomSq at hf
  have hi := norm_flip u v x y
  have hh : sqR (u+x) (v+y) ≤ 0 := by linarith only [hf,H.bound,h.bound,hi]
  have hm : sqR u v = 2*corner^2 := by
    linarith only [hf,H.bound,h.bound,hi,sqR_nonneg (u+x) (v+y)]
  obtain ⟨hu,hv⟩ := H.equality hm
  unfold sqR at hh
  have h₁ : u+x = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (u+x),sq_nonneg (v+y)])
  have h₂ : v+y = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (u+x),sq_nonneg (v+y)])
  exact ⟨hu,hv,by linarith,by linarith⟩
end

section
variable {X : Finset Pt} {D s r : ℝ} {a b c p x y : Pt} {C : Chart (D/2)}
-- SquareLayer
section
lemma summit_out {u v : ℝ}
    (hu : sqR u v + 2*|u| ≤ 1 ∨ sqR u v + 2*|u| = 3)
    (hv : sqR u v + 2*|v| ≤ 1 ∨ sqR u v + 2*|v| = 3)
    (hne : ¬InBox u v) :
    (|u| = 1 ∧ v = 0) ∨ (u = 0 ∧ |v| = 1) ∨ (|u| = apex ∧ |v| = apex) := by
  have aux (z w : ℝ) (h : sqR z w + 2*|z| = 3) (hl : sqR z w + 2*|w| ≤ 1) :
      |z| = 1 ∧ w = 0 := by
    have hz : 1 ≤ |z| := by linarith [abs_nonneg w]
    have hn : sqR z w ≤ 1 := by linarith [abs_nonneg w]
    unfold sqR at hn
    rw [← sq_abs z] at hn
    have hw : w = 0 := sq_eq_zero_iff.mp (by nlinarith only [hn,hz,sq_nonneg w])
    exact ⟨by nlinarith only [hn,hz,sq_nonneg w],hw⟩
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact (hne ⟨hu,hv⟩).elim
  · rw [sqR_swap] at hu hv
    exact Or.inr (Or.inl (aux v u hv hu).symm)
  · exact Or.inl (aux _ _ hu hv)
  have he : |u| = |v| := by linarith only [hu,hv]
  have h₁ : 0 < |v|+apex+1 := by linarith only [apex_range.1,abs_nonneg v]
  unfold sqR at hu
  rw [← sq_abs u,← sq_abs v,he] at hu
  have hi : |v| = apex := by
    apply mul_right_cancel₀ h₁.ne'
    linarith only [hu,apex_prop]
  exact Or.inr (Or.inr ⟨he.trans hi,hi⟩)

namespace Square
variable (Q : Square X D s a b c p C)
include Q

lemma xy (hx : x ∈ X) : summits 3 (C.u x) (C.v x) := by
  have lim (z : Pt) (hz : z ∈ X) : scaled (D/2) (dist x z) ≤ 1+3 := by
    have hh := (scaled_le C.pos dist_nonneg Q.pos.le).mpr (Q.bound _ hx _ hz)
    rw [scaled_twice Q.pos] at hh
    linarith only [hh]
  apply summits_of_bounds
  · rw [← Q.left];exact lim a Q.ha
  · rw [← Q.right];exact lim b Q.hb
  · rw [← Q.bottom];exact lim c Q.hc
  rw [← Q.upper];exact lim p Q.hd

lemma inner (hx : x ∈ rest X D) : InBox (C.u x) (C.v x) := by
  have lim (z : Pt) (hz : z ∈ X) : scaled (D/2) (dist x z) ≤ 1+1 := by
    have hh := (scaled_le C.pos dist_nonneg Q.positive.le).mpr (Q.rest_limit hx hz)
    rw [Q.norm] at hh
    linarith only [hh]
  apply summits_of_bounds
  · rw [← Q.left];exact lim a Q.ha
  · rw [← Q.right];exact lim b Q.hb
  · rw [← Q.bottom];exact lim c Q.hc
  rw [← Q.upper];exact lim p Q.hd

lemma near (hx : x ∈ rest X D) (hy : y ∈ rest X D) : scaled (D/2) (dist x y) ≤ bottomSq := by
  rw [C.metric]
  exact (Q.inner hx).pair (Q.inner hy)

lemma no_inner (hx : x ∈ rest X D) (hy : y ∈ rest X D) : dist x y ≠ s := by
  intro h
  have hh := Q.near hx hy
  rw [h,Q.norm] at hh
  linarith only [hh,bottom_range.2]

lemma outside (hx : x ∈ active X D) (hn : x ∉ box a b c p) :
    |C.u x| = apex ∧ |C.v x| = apex := by
  obtain ⟨hx,y,hy,hxy⟩ := mem_active.mp hx
  have lim (z : Pt) (hz : z ∈ X) :
      scaled (D/2) (dist x z) ≤ 2 ∨ scaled (D/2) (dist x z) = 4 := by
    by_cases h : dist x z = D
    · right;rw [h,scaled_twice Q.pos]
    left
    exact ((scaled_le C.pos dist_nonneg Q.positive.le).mpr (Q.cap _ hx _ hz h)).trans_eq Q.norm
  have u (k l : ℝ) (ha : arm k l ≤ 2 ∨ arm k l = 4) (hb : toe k l ≤ 2 ∨ toe k l = 4) :
      sqR k l + 2*|k| ≤ 1 ∨ sqR k l + 2*|k| = 3 := by
    unfold arm at ha
    unfold toe at hb
    rcases le_total 0 k with h|h
    · rw [abs_of_nonneg h]
      exact ha.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])
    rw [abs_of_nonpos h]
    exact hb.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])
  have h₁ := lim a Q.ha
  have h₂ := lim b Q.hb
  have h₃ := lim c Q.hc
  have h₄ := lim p Q.hd
  rw [Q.left] at h₁
  rw [Q.right] at h₂
  rw [Q.bottom] at h₃
  rw [Q.upper] at h₄
  have hv := u _ _ h₃ h₄
  rw [sqR_swap] at hv
  have h' : ¬InBox (C.u x) (C.v x) := by
    intro h
    have hi := h.dual (Q.xy hy)
    change (C.u x-C.u y)^2+(C.v x-C.v y)^2 < 4 at hi
    rw [← C.metric,hxy,scaled_twice Q.pos] at hi
    exact hi.false
  rcases summit_out (u _ _ h₁ h₂) hv h' with h|h|h
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h.1 with h₀|h₀
    · exact (hn ((C.inj (h₀.trans Q.ub.symm) (h.2.trans Q.vb.symm)).symm ▸
        (show b ∈ box a b c p by simp [box]))).elim
    exact (hn ((C.inj (h₀.trans Q.ua.symm) (h.2.trans Q.va.symm)).symm ▸
        (show a ∈ box a b c p by simp [box]))).elim
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h.2 with h₀|h₀
    · exact (hn ((C.inj (h.1.trans Q.up.symm) (h₀.trans Q.vp.symm)).symm ▸
        (show p ∈ box a b c p by simp [box]))).elim
    exact (hn ((C.inj (h.1.trans Q.uc.symm) (h₀.trans Q.vc.symm)).symm ▸
        (show c ∈ box a b c p by simp [box]))).elim
  exact h

end Square
end
end

-- Fifth
section
structure Fifth (X : Finset Pt) (D s : ℝ) (a b c p z : Pt) (C : Chart (D/2)) : Prop
    extends Square X D s a b c p C where
  hz : z ∈ active X D
  extra : z ∉ box a b c p
  uz : C.u z = apex
  vz : C.v z = apex

def offset (u v : ℝ) := sqR (u - apex) (v - apex)

variable {X : Finset Pt} {D s r : ℝ} {a b c p x y z : Pt} {C : Chart (D/2)}

lemma Square.fifth (Q : Square X D s a b c p C) (hn : active X D ≠ box a b c p) :
    ∃ a b c p z C, Fifth X D s a b c p z C := by
  obtain ⟨z,hz,hz'⟩ := not_subset.mp (fun h => hn (Subset.antisymm h Q.sub))
  have hm : z ∉ box b a c p := by simpa [box,or_comm,or_assoc,or_left_comm] using hz'
  have hf : z ∉ box a b p c := by simpa [box,or_comm,or_assoc,or_left_comm] using hz'
  have hb : z ∉ box b a p c := by simpa [box,or_comm,or_assoc,or_left_comm] using hz'
  obtain ⟨hu,hv⟩ := Q.outside hz hz'
  have h₀ : 0 ≤ apex := by linarith only [apex_range.1]
  rcases (abs_eq h₀).mp hu with h₁|h₁ <;> rcases (abs_eq h₀).mp hv with h₂|h₂
  · exact ⟨a,b,c,p,z,C,Q,hz,hz',h₁,h₂⟩
  · exact ⟨a,b,p,c,z,C.flip,Q.flip,hz,hf,h₁,by change -C.v z = apex;linarith only [h₂]⟩
  · exact ⟨b,a,c,p,z,C.mirror,Q.mirror,hz,hm,by change -C.u z = apex;linarith only [h₁],h₂⟩
  exact ⟨b,a,p,c,z,C.mirror.flip,Q.mirror.flip,hz,hb,by change -C.u z = apex;linarith only [h₁],
    by change -C.v z = apex;linarith only [h₂]⟩

lemma offset_eq (u v : ℝ) :
    offset u v = 3 - 2*apex + sqR u v - 2*apex*(u+v) := by
  unfold offset sqR
  linarith only [apex_prop]

namespace Fifth

variable (F : Fifth X D s a b c p z C)
include F

lemma eq_dist (x : Pt) : scaled (D/2) (dist x z) = offset (C.u x) (C.v x) := by
  rw [C.metric,F.uz,F.vz]
  rfl

lemma limit_offset (hx : x ∈ rest X D) : offset (C.u x) (C.v x) ≤ 2 := by
  rw [← F.eq_dist]
  exact ((scaled_le C.pos dist_nonneg F.positive.le).mpr
    (F.rest_limit hx (active_sub F.hz))).trans_eq F.norm

lemma same (hx : x ∈ active X D) (hn : x ∉ box a b c p) : x = z := by
  obtain ⟨hu,hv⟩ := F.outside hx hn
  have hi : offset (C.u x) (C.v x) ≤ 2 ∨ offset (C.u x) (C.v x) = 4 := by
    rw [← F.eq_dist]
    by_cases h : dist x z = D
    · right;rw [h,scaled_twice F.pos]
    exact Or.inl (((scaled_le C.pos dist_nonneg F.positive.le).mpr
      (F.cap _ (active_sub hx) _ (active_sub F.hz) h)).trans_eq F.norm)
  have h₀ : 0 ≤ apex := by linarith only [apex_range.1]
  have hr : 2 < 4*apex^2 ∧ 4*apex^2 < 4 := by
    constructor <;> linarith only [apex_prop,apex_range.1,apex_range.2]
  unfold offset sqR at hi
  rcases (abs_eq h₀).mp hu with h₁|h₁ <;> rcases (abs_eq h₀).mp hv with h₂|h₂
  · exact C.inj (h₁.trans F.uz.symm) (h₂.trans F.vz.symm)
  all_goals rw [h₁,h₂] at hi;rcases hi with h|h <;> linarith only [hr.1,hr.2,h]

lemma act : active X D = insert z (box a b c p) := by
  refine Subset.antisymm ?_ (insert_subset_iff.mpr ⟨F.hz,F.sub⟩)
  intro u hu
  by_cases h : u ∈ box a b c p
  · exact mem_insert_of_mem h
  exact mem_insert.mpr (Or.inl (F.same hu h))

lemma size_five : (active X D).card = 5 := by
  rw [F.act,card_insert_of_notMem F.extra,F.card]

lemma outside_range (hx : x ∈ box a b c p) :
    scaled (D/2) (dist z x) < 1 ∨ scaled (D/2) (dist z x) = 4 := by
  simp only [box,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · right
    rw [F.left,F.uz,F.vz]
    unfold arm sqR
    linarith only [apex_prop]
  · left
    rw [F.right,F.uz,F.vz]
    unfold toe sqR
    linarith only [apex_prop,apex_range.1]
  · right
    rw [F.bottom,F.uz,F.vz]
    unfold arm sqR
    linarith only [apex_prop]
  left
  rw [F.upper,F.uz,F.vz]
  unfold toe sqR
  linarith only [apex_prop,apex_range.1]

lemma mult_restrict (hp : 0 < r) (h : 1 ≤ scaled (D/2) r) (h' : scaled (D/2) r < 4) :
    distMult (active X D) r = distMult (box a b c p) r := by
  have he : shell (box a b c p) z r = ∅ := by
    ext x
    simp only [mem_shell,notMem_empty,iff_false]
    rintro ⟨hx,he⟩
    have ht := F.outside_range hx
    rw [he] at ht
    exact ht.elim h.not_gt h'.ne
  rw [mult_add F.hz hp,F.act,erase_insert F.extra,he,card_empty,add_zero]

end Fifth
end

-- Profiles
section
def tick (p : Prop) : ℕ := if p then 1 else 0

def profile (r : ℝ) (P : ℝ → Prop) (V : Finset Pt) (x : Pt) : ℕ :=
  ∑ z ∈ V, tick (P (scaled r (dist x z)))

def pick2 (t y : ℝ) : Prop := y = 2 ∨ y = t

def vecHits (P : ℝ → Prop) (u v : ℝ) := tick (P (arm u v)) + tick (P (toe u v))

def peak (u v : ℝ) := 1 + sqR u v + 2*|u|

variable {X V W : Finset Pt} {D d s r t : ℝ} {a b c p x y z : Pt} {C : Chart (D/2)}
    {P : ℝ → Prop} {u v : ℝ}

@[simp] lemma tick_yes {P : Prop} (h : P) : tick P = 1 := if_pos h
@[simp] lemma tick_no {P : Prop} (h : ¬ P) : tick P = 0 := if_neg h
lemma tick_le (p : Prop) : tick p ≤ 1 := by unfold tick;split <;> omega

lemma excess {α : Type*} {S : Finset α} {f : α → ℕ} {k m : ℕ}
    (he : (S.filter (fun x => k < f x)).card ≤ m) (h : ∀ x ∈ S, f x ≤ k+1) :
    ∑ x ∈ S, f x ≤ S.card*k+m := by
  have hl : ∑ x ∈ S, f x ≤ ∑ x ∈ S, (k + if k < f x then 1 else 0) := by
    apply sum_le_sum
    intro x hx
    have := h _ hx
    split <;> omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at hl
  omega

lemma one_profile (hr : 0 < r) (hs : 0 < s) (he : scaled r s = 2) (V : Finset Pt) (x : Pt) :
    profile r (fun y => y = 2) V x = (shell V x s).card := by
  simp only [profile,tick,shell,card_filter]
  apply sum_congr rfl
  intro y _
  have hm : scaled r (dist x y) = 2 ↔ dist x y = s := by
    rw [← he,scaled_eq hr dist_nonneg hs.le]
  simp only [hm]

lemma two_profile (hr : 0 < r) (hs : 0 < s) (hd : 0 < d)
    (he : scaled r s = 2) (hne : d < s) (V : Finset Pt) (x : Pt) :
    profile r (pick2 (scaled r d)) V x = (shell V x s).card + (shell V x d).card := by
  simp only [profile,shell,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have hm : scaled r (dist x y) = 2 ↔ dist x y = s := by
    rw [← he,scaled_eq hr dist_nonneg hs.le]
  unfold tick pick2
  simp only [hm,scaled_eq hr dist_nonneg hd.le]
  split_ifs <;> first | omega | grind

lemma one_sum (hr : 0 < r) (hs : 0 < s) (he : scaled r s = 2) (W V : Finset Pt) :
    ∑ x ∈ W, profile r (fun y => y = 2) V x = betweenCount V W s := by
  rw [between_comm]
  exact sum_congr rfl fun x _ => one_profile hr hs he V x

lemma two_sum (hr : 0 < r) (hs : 0 < s) (hd : 0 < d)
    (he : scaled r s = 2) (hne : d < s) (W V : Finset Pt) :
    ∑ x ∈ W, profile r (pick2 (scaled r d)) V x = betweenCount V W s + betweenCount V W d := by
  rw [between_comm V W s,between_comm V W d]
  unfold betweenCount
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => two_profile hr hs hd he hne V x

lemma Square.box_profile (Q : Square X D s a b c p C) (P : ℝ → Prop) (x : Pt) :
    profile (D/2) P (box a b c p) x =
      vecHits P (C.u x) (C.v x) + vecHits P (C.v x) (C.u x) := by
  simp [profile,box,vecHits,Q.left,Q.right,Q.bottom,Q.upper,
    Q.ab_ne,Q.ac,Q.ad,Q.bc,Q.bd,Q.cp_ne,add_assoc]

lemma Fifth.profiles (F : Fifth X D s a b c p z C) (P : ℝ → Prop) (x : Pt) :
    profile (D/2) P (active X D) x = tick (P (offset (C.u x) (C.v x))) +
      (vecHits P (C.u x) (C.v x) + vecHits P (C.v x) (C.u x)) := by
  rw [F.act,← F.box_profile]
  unfold profile
  rw [sum_insert F.extra,F.eq_dist]

lemma InBox.flip (H : InBox u v) : InBox v u := by
  unfold InBox summits
  rw [sqR_swap]
  exact ⟨H.2,H.1⟩

lemma InBox.peak_le (H : InBox u v) : peak u v ≤ 2 := by unfold peak;linarith only [H.1]

lemma vecHits_large (H : InBox u v) (h : ∀ a, P a → 1.4 < a) :
    vecHits P u v = tick (P (peak u v)) := by
  unfold vecHits peak
  rcases le_total 0 u with hu|hu
  · rw [abs_of_nonneg hu,tick_no (show ¬P (toe u v) from fun he =>
      (h _ he).not_ge (by unfold toe; linarith only [hu,H.small])),add_zero]
    rfl
  rw [abs_of_nonpos hu,tick_no (show ¬P (arm u v) from fun he =>
    (h _ he).not_ge (by unfold arm;linarith only [hu,H.small])),zero_add,mul_neg,← sub_eq_add_neg]
  rfl

lemma Fifth.high_counts (F : Fifth X D s a b c p z C) (h : ∀ a, P a → 1.4 < a)
    (hx : x ∈ rest X D) :
    profile (D/2) P (active X D) x =
      tick (P (offset (C.u x) (C.v x))) + (tick (P (peak (C.u x) (C.v x))) +
        tick (P (peak (C.v x) (C.u x)))) := by
  rw [F.profiles,vecHits_large (F.inner hx) h,vecHits_large (F.inner hx).flip h]

lemma tick_triple {a b c : Prop} (h : 2 < tick a + (tick b + tick c)) : a ∧ b ∧ c := by
  unfold tick at h
  split_ifs at h <;> first | omega | tauto

lemma tick_pair {a b c : Prop} (h : 1 < tick a + (tick b + tick c)) :
    (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c) := by
  unfold tick at h
  split_ifs at h <;> first | omega | tauto
end

section
variable {u v x y r : ℝ}
-- Peaks
section
lemma peak_abs (u v : ℝ) : peak u v = 1 + |u|^2 + |v|^2 + 2*|u| := by
  unfold peak sqR
  rw [sq_abs,sq_abs]
  ring

lemma offset_swap (u v : ℝ) : offset u v = offset v u := sqR_swap _ _

lemma peaks_equal (h : peak u v = peak v u) : |u| = |v| := by
  rw [peak_abs,peak_abs v] at h
  linarith only [h]

lemma peaks_unique (h : peak u v = peak x y) (h' : peak v u = peak y x) :
    |u| = |x| ∧ |v| = |y| := by
  rw [peak_abs,peak_abs x] at h
  rw [peak_abs,peak_abs y] at h'
  have hv : |v| = |y| + (|u|-|x|) := by linarith only [h,h']
  have hp : 0 < |u|+|x|+|v|+|y|+2 := by linarith [abs_nonneg u,abs_nonneg v,abs_nonneg x,abs_nonneg y]
  have hu : |u| = |x| := by
    apply mul_right_cancel₀ hp.ne'
    rw [hv] at h ⊢
    linarith only [h]
  exact ⟨hu,by linarith only [hu,hv]⟩

lemma corner_peaks : peak corner corner = 2 := by
  unfold peak sqR
  rw [abs_of_pos (by linarith [corner_range.1] : 0 < corner)]
  linarith only [corner_prop]

lemma InBox.peak_range (H : InBox u v) (h : peak u v = 2) :
    0.366 < |u| ∧ |u| < 0.415 := by
  unfold peak at h
  have hh : |u|^2 ≤ sqR u v := by rw [sq_abs];exact le_add_of_nonneg_right (sq_nonneg v)
  constructor
  · linarith only [H.bound,corner_prop,corner_range.1,h]
  nlinarith only [hh,h]

lemma InBox.positive_small (H : InBox u v) (h : peak u v = 2) (hu : 0 ≤ u) :
    offset u v < peak v u := by
  have h₁ := (H.peak_range h).1
  rw [abs_of_nonneg hu] at h₁
  have hlo : 0 < apex := by linarith only [apex_range.1]
  have hhi : 0 < 1-apex := by linarith only [apex_range.2]
  rw [offset_eq,peak,sqR_swap v]
  nlinarith only [apex_range.1,h₁,mul_nonneg hlo.le (show 0 ≤ v+|v| by linarith [neg_le_abs v]),
    mul_nonneg hhi.le (abs_nonneg v)]

lemma InBox.mixed (H : InBox u v) (h : peak u v = 2) (ho : offset u v ≤ 2)
    (hm : peak v u ≤ offset u v) : u < 0 ∧ 0 < v := by
  have hu : u < 0 := lt_of_not_ge fun he => hm.not_gt (H.positive_small h he)
  refine ⟨hu,?_⟩
  by_contra! hv
  have ht := (H.peak_range h).2
  unfold peak at h
  rw [abs_of_neg hu] at h ht
  rw [offset_eq] at ho
  nlinarith only [ho,h,apex_range.1,apex_range.2,ht,hv]

lemma InBox.apex_corner (H : InBox u v) (h : peak u v = 2) (ho : offset u v = 2) :
    1.42 < peak v u ∧ peak v u < 2 := by
  obtain ⟨hu,hv⟩ := H.mixed h ho.le (H.flip.peak_le.trans_eq ho.symm)
  have ht := H.peak_range h
  unfold peak at h
  rw [abs_of_neg hu] at h ht
  rw [offset_eq] at ho
  have e : apex*v = (1-apex)*(1+u) := by linarith only [ho,h]
  have hl : 0.125 < v := by
    by_contra! hn
    nlinarith only [e,hn,ht.2,apex_range.1,apex_range.2]
  have hh : v < 0.3 := by
    by_contra! hn
    nlinarith only [e,hn,hu,apex_range.1,apex_range.2]
  unfold peak
  rw [abs_of_pos hv,sqR_swap v]
  constructor <;> linarith only [h,ht.1,ht.2,hl,hh]

lemma high_diagonal (h : peak u v = peak v u) (hr : 1.42 ≤ peak u v) (ho : offset u v ≤ 2) :
    offset u v < peak u v := by
  have he := peaks_equal h
  have hlo : 0.178 < |u| := by
    by_contra! hn
    rw [peak_abs,← he] at hr
    nlinarith only [hr,hn,abs_nonneg u]
  have hs : 0 ≤ u+v := by
    by_contra! hsum
    have hv : u = v := (abs_eq_abs.mp he).resolve_right (by intro hh;linarith only [hh,hsum])
    have h₁ : u = -|u| := by
      rw [abs_of_neg (show u < 0 by linarith only [hv,hsum])]
      ring
    have h₂ : v = -|u| := by
      rw [he,abs_of_neg (show v < 0 by linarith only [hv,hsum])]
      ring
    have h₃ : 1 < |u|+apex := by linarith only [hlo,apex_range.1]
    unfold offset sqR at ho
    nth_rw 1 [h₁] at ho
    rw [h₂] at ho
    nlinarith only [ho,h₃]
  rw [offset_eq,peak]
  nlinarith only [apex_range.1,hlo,hs]

lemma double_square (ha : peak u v = 2) (hb : peak v u = 2)
    (ho : offset u v ≤ 2) :
    |u| = corner ∧ |v| = corner ∧
      ((u = corner ∧ v = corner) ∨ (1.42 < offset u v ∧ offset u v < 2)) := by
  have hs := peaks_unique (ha.trans corner_peaks.symm) (hb.trans corner_peaks.symm)
  have hp : 0 < corner := by linarith only [corner_range.1]
  rw [abs_of_pos hp] at hs
  refine ⟨hs.1,hs.2,?_⟩
  rcases (abs_eq hp.le).mp hs.1 with h₁|h₁ <;> rcases (abs_eq hp.le).mp hs.2 with h₂|h₂
  · exact Or.inl ⟨h₁,h₂⟩
  all_goals
    right
    rw [h₁,h₂,offset_eq] at ho ⊢
    unfold sqR at ho ⊢
    constructor <;> nlinarith only [ho,apex_range.1,apex_range.2,corner_range.1,corner_range.2,
      corner_prop,apex_prop]
end
end

section
variable {X V : Finset Pt} {D d s r t : ℝ} {a b c p x y z : Pt} {C : Chart (D/2)}
-- SquareCount
section
lemma in_scaled_gap (H : Third X D s t) (hr : 0 < r)
    (hx : x ∈ X) (hy : y ∈ X) (h : scaled r t < scaled r (dist x y))
    (h' : scaled r (dist x y) < scaled r s) : False :=
  ((scaled_lt hr H.tpos.le dist_nonneg).mp h).not_ge
    (H.cap_t hx hy ((scaled_lt hr dist_nonneg H.positive.le).mp h'))

lemma one_double_lower (T : Top X D s) (hr : 0 < r) (he : scaled r s = 2)
    (hf : distMult (active X D) s ≤ 4) (hn : distMult (rest X D) s = 0) :
    X.card ≤ (∑ x ∈ rest X D, profile r (fun y => y = 2) (active X D) x) + 3 := by
  rw [one_sum hr T.positive he]
  have := T.decomposition
  have := T.many
  omega

lemma two_double_lower (H : Third X D s t) (hr : 0 < r) (he : scaled r s = 2)
    (hf : distMult (active X D) s ≤ 4) (hn : distMult (rest X D) s = 0)
    (hf' : distMult (active X D) t = 0) :
    2*X.card ≤ (∑ x ∈ rest X D, profile r (pick2 (scaled r t)) (active X D) x) +
      distMult (rest X D) t + 2 := by
  rw [two_sum hr H.positive H.tpos he H.lt]
  have hh : distMult X t = distMult (active X D) t + distMult (rest X D) t +
      betweenCount (active X D) (rest X D) t := split_mult active_sub H.tpos
  have := H.decomposition
  have := H.many
  have := H.many_t
  omega

namespace Square

variable (Q : Square X D s a b c p C)
include Q

lemma rest_zero : distMult (rest X D) s = 0 :=
  empty_mult Q.positive (fun _ hx _ hy => Q.no_inner hx hy)

lemma rest_third_zero (H : Third X D s t) (h : bottomSq < scaled (D/2) t) :
    distMult (rest X D) t = 0 := by
  apply empty_mult H.tpos
  intro x hx y hy he
  have hh := Q.near hx hy
  rw [he] at hh
  exact h.not_ge hh

lemma box_four : distMult (box a b c p) s ≤ 4 := by
  have hl (u : Pt) (hu : u ∈ box a b c p) : (shell (box a b c p) u s).card ≤ 2 :=
    (card_le_card (filter_subset_filter _ Q.sub)).trans (Q.two Q.positive Q.gap (Q.sub hu))
  have := cap_mult Q.positive hl
  rw [Q.card] at this
  omega

lemma box_zero (H : Third X D s t) : distMult (box a b c p) t = 0 := by
  apply empty_mult H.tpos
  have hh (u v : Pt) (huv : dist u v = s) : dist u v ≠ t ∧ dist v u ≠ t :=
    ⟨fun h => H.lt.ne (h.symm.trans huv),fun h => H.lt.ne (h.symm.trans ((dist_comm _ _).trans huv))⟩
  have hd (u v : Pt) (huv : dist u v = D) : dist u v ≠ t ∧ dist v u ≠ t :=
    ⟨fun h => (H.lt.trans H.gap).ne (h.symm.trans huv),
      fun h => (H.lt.trans H.gap).ne (h.symm.trans ((dist_comm _ _).trans huv))⟩
  obtain ⟨hac,hap,hbc,hbp⟩ := Q.sides
  obtain ⟨h₁,h₂⟩ := hd a b Q.ab
  obtain ⟨h₃,h₄⟩ := hd c p Q.cd
  obtain ⟨h₅,h₆⟩ := hh a c hac
  obtain ⟨h₇,h₈⟩ := hh a p hap
  obtain ⟨h₉,h₁₀⟩ := hh b c hbc
  obtain ⟨h₁₁,h₁₂⟩ := hh b p hbp
  simp only [box,mem_insert,mem_singleton]
  rintro u (rfl|rfl|rfl|rfl) v (rfl|rfl|rfl|rfl) <;>
    first | assumption | rw [dist_self];exact H.tpos.ne

lemma horizontal (x : Pt) : ∃ z ∈ X, scaled (D/2) (dist x z) = peak (C.u x) (C.v x) := by
  rcases le_total 0 (C.u x) with h|h
  · exact ⟨a,Q.ha,by rw [Q.left,peak,abs_of_nonneg h];rfl⟩
  exact ⟨b,Q.hb,by rw [Q.right,peak,abs_of_nonpos h,mul_neg,← sub_eq_add_neg];rfl⟩

lemma vertical (x : Pt) : ∃ z ∈ X, scaled (D/2) (dist x z) = peak (C.v x) (C.u x) := by
  rcases le_total 0 (C.v x) with h|h
  · exact ⟨c,Q.hc,by rw [Q.bottom,peak,abs_of_nonneg h];rfl⟩
  exact ⟨p,Q.hd,by rw [Q.upper,peak,abs_of_nonpos h,mul_neg,← sub_eq_add_neg];rfl⟩

end Square

namespace Fifth

variable (F : Fifth X D s a b c p z C)
include F

lemma five_four : distMult (active X D) s ≤ 4 := by
  rw [F.mult_restrict F.positive (by rw [F.norm];norm_num) (by rw [F.norm];norm_num)]
  exact F.box_four

lemma five_zero (H : Third X D s t) (ht : 1.42 < scaled (D/2) t) :
    distMult (active X D) t = 0 := by
  have hh := (scaled_lt C.pos H.tpos.le F.positive.le).mpr H.lt
  rw [F.norm] at hh
  rw [F.mult_restrict H.tpos (by linarith only [ht]) (by linarith only [hh])]
  exact F.box_zero H

end Fifth
end
end

section
variable {W : Finset Pt} {u v x y r k l : ℝ} {C : Chart r}
-- BoxTags
section
lemma Chart.embed (C : Chart r) (A B : Finset ℝ)
    (h : ∀ x ∈ W, C.u x ∈ A ∧ C.v x ∈ B) : W.card ≤ A.card*B.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (C.u x,C.v x))
  · exact fun _ hx => mem_product.mpr (h _ hx)
  intro a _ b _ hh
  exact C.inj (congrArg Prod.fst hh) (congrArg Prod.snd hh)

lemma abspair (h : |u| = k) : u ∈ ({k,-k} : Finset ℝ) := by
  rw [mem_insert,mem_singleton]
  exact (abs_eq (by rw [← h];exact abs_nonneg _)).mp h

lemma pair_card (k : ℝ) : ({k,-k} : Finset ℝ).card ≤ 2 := by
  have := card_insert_le k ({-k} : Finset ℝ)
  simpa using this

lemma Chart.four (C : Chart r) (h : ∀ x ∈ W, |C.u x| = k ∧ |C.v x| = l) :
    W.card ≤ 4 := (C.embed {k,-k} {l,-l}
      (fun _ hx => ⟨abspair (h _ hx).1,abspair (h _ hx).2⟩)).trans
        (Nat.mul_le_mul (pair_card k) (pair_card l))

lemma Chart.two (C : Chart r) (h : ∀ x ∈ W, |C.u x| = k ∧ C.v x = 0) :
    W.card ≤ 2 := by
  have hi := (C.embed {k,-k} {0} (fun _ hx =>
    ⟨abspair (h _ hx).1,mem_singleton.mpr (h _ hx).2⟩))
  rw [card_singleton,mul_one] at hi
  exact hi.trans (pair_card k)

lemma Chart.three_classes (C : Chart r) (A B : ℝ → ℝ → Prop)
    (hA : ∀ u v x y, A u v → A x y → u=x ∧ v=y)
    (hB : ∀ u v x y, B u v → B x y → u=x ∧ v=y)
    (h : ∀ x ∈ W, (|C.u x| = corner ∧ |C.v x| = corner) ∨
      A (C.u x) (C.v x) ∨ B (C.u x) (C.v x)) : W.card ≤ 6 := by
  let K := W.filter fun x => |C.u x| = corner ∧ |C.v x| = corner
  let L := W.filter fun x => A (C.u x) (C.v x)
  let M := W.filter fun x => B (C.u x) (C.v x)
  have hK : K.card ≤ 4 := C.four (k := corner) (l := corner) (fun _ hx => (mem_filter.mp hx).2)
  have hL : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hu,hv⟩ := hA _ _ _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
    exact C.inj hu hv
  have hM : M.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hu,hv⟩ := hB _ _ _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
    exact C.inj hu hv
  have hs : W ⊆ K ∪ (L ∪ M) := by
    intro x hx
    simp only [K,L,M,mem_union,mem_filter,hx,true_and]
    exact h _ hx
  have := (card_le_card hs).trans (card_union_le _ _)
  have := card_union_le L M
  omega

def signedPeaks (k u v : ℝ) : Prop := u < 0 ∧ 0 < v ∧ peak u v = 2 ∧ peak v u = k

lemma signed_unique (h : signedPeaks k u v) (h' : signedPeaks k x y) : u=x ∧ v=y := by
  have hh := peaks_unique (h.2.2.1.trans h'.2.2.1.symm) (h.2.2.2.trans h'.2.2.2.symm)
  simpa [abs_of_neg h.1,abs_of_neg h'.1,abs_of_pos h.2.1,abs_of_pos h'.2.1] using hh

lemma InBox.all_three (H : InBox u v) (ho : offset u v ≤ 2) (hk : 1.42 < k)
    (h : pick2 k (offset u v)) (ha : pick2 k (peak u v)) (hb : pick2 k (peak v u)) :
    (|u| = corner ∧ |v| = corner) ∨ signedPeaks k u v ∨ signedPeaks k v u := by
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · obtain ⟨hu,hv,_⟩ := double_square ha hb ho
    exact Or.inl ⟨hu,hv⟩
  · have he : peak v u ≤ offset u v := by rcases h with h|h <;> linarith only [ho,h,hb,H.flip.peak_le]
    obtain ⟨hu,hv⟩ := H.mixed ha ho he
    exact Or.inr (Or.inl ⟨hu,hv,ha,hb⟩)
  · rw [offset_swap] at ho h
    have he : peak u v ≤ offset v u := by rcases h with h|h <;> linarith only [ho,h,ha,H.peak_le]
    obtain ⟨hv,hu⟩ := H.flip.mixed hb ho he
    exact Or.inr (Or.inr ⟨hv,hu,hb,ha⟩)
  have ht := high_diagonal (ha.trans hb.symm) (hk.le.trans_eq ha.symm) ho
  rcases h with h|h <;> linarith only [ht,h,ha,H.peak_le]
end
end

section
variable {X : Finset Pt} {D s t : ℝ} {a b c p x y z : Pt} {C : Chart (D/2)}
-- NoFifth
section
namespace Fifth
variable (F : Fifth X D s a b c p z C)
include F

lemma double (H : Third X D s t) (ht : scaled (D/2) t ≤ 1.42) (hx : x ∈ rest X D)
    (hh : 1 < profile (D/2) (fun i => i = 2) (active X D) x) :
    C.u x = corner ∧ C.v x = corner ∧
      profile (D/2) (fun i => i = 2) (active X D) x ≤ 2 := by
  have avoid (i : ℝ) (h : ∃ u ∈ X, scaled (D/2) (dist x u) = i)
      (hl : 1.42 < i) (hr : i < 2) : False := by
    obtain ⟨u,hu,he⟩ := h
    exact in_scaled_gap H C.pos (rest_sub hx) hu ((ht.trans_lt hl).trans_eq he.symm)
      (he.trans_lt (hr.trans_eq F.norm.symm))
  have hb := F.inner hx
  have eq := F.high_counts (P := fun i => i = 2) (by intro i hi;linarith) hx
  rw [eq] at hh ⊢
  have ht₁ (h : offset (C.u x) (C.v x) = 2) (hk : peak (C.u x) (C.v x) = 2) : False :=
    (hb.apex_corner hk h).elim (avoid _ (F.vertical x))
  have ht₂ (h : offset (C.u x) (C.v x) = 2) (hk : peak (C.v x) (C.u x) = 2) : False :=
    (hb.flip.apex_corner hk ((offset_swap _ _).trans h)).elim (avoid _ (F.horizontal x))
  rcases tick_pair hh with h|h|h
  · exact (ht₁ h.1 h.2).elim
  · exact (ht₂ h.1 h.2).elim
  obtain ⟨_,_,ht⟩ := double_square h.1 h.2 (F.limit_offset hx)
  have hm := ht.resolve_right (fun q =>
    avoid _ ⟨z,active_sub F.hz,F.eq_dist _⟩ q.1 q.2)
  refine ⟨hm.1,hm.2,?_⟩
  rw [tick_no (fun e => ht₁ e h.1),tick_yes h.1,tick_yes h.2]

lemma high (H : Third X D s t) : 1.42 < scaled (D/2) t := by
  by_contra! ht
  let f := profile (D/2) (fun i => i = 2) (active X D)
  have h : ((rest X D).filter (fun x => 1 < f x)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    have u := F.double H ht hx hx'
    have v := F.double H ht hy hy'
    exact C.inj (u.1.trans v.1.symm) (u.2.1.trans v.2.1.symm)
  have hh := excess h (by
    intro x hx
    by_cases h' : 1 < f x
    · exact (F.double H ht hx h').2.2
    omega)
  have hl := one_double_lower F.toTop C.pos F.norm F.five_four F.rest_zero
  change X.card ≤ (∑ x ∈ rest X D, f x) + 3 at hl
  have := F.size_five
  have := card_rest X D
  omega

theorem impossible : False := by
  obtain ⟨t,H⟩ := F.third_top
  let k := scaled (D/2) t
  let f := profile (D/2) (pick2 k) (active X D)
  have hk : 1.42 < k := F.high H
  have eq (x : Pt) (hx : x ∈ rest X D) := F.high_counts (P := pick2 k) (by
    intro i hi
    rcases hi with h|h <;> linarith only [h,hk]) hx
  have h : ((rest X D).filter (fun x => 2 < f x)).card ≤ 6 := by
    apply C.three_classes (signedPeaks k) (fun u v => signedPeaks k v u)
      (fun _ _ _ _ h h' => signed_unique h h') (fun _ _ _ _ h h' => (signed_unique h h').symm)
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    have hh := tick_triple (hx'.trans_eq (eq x hx))
    exact (F.inner hx).all_three (F.limit_offset hx) hk hh.1 hh.2.1 hh.2.2
  have hh := excess h (by
    intro x hx
    change profile _ _ _ _ ≤ _
    rw [eq x hx]
    unfold tick
    split_ifs <;> omega)
  have hl := two_double_lower H C.pos F.norm F.five_four F.rest_zero (F.five_zero H hk)
  rw [F.rest_third_zero H (bottom_range.2.trans (by linarith only [hk] : 1.1 < k))] at hl
  change 2*X.card ≤ (∑ x ∈ rest X D, f x) + 0 + 2 at hl
  have := F.size_five
  have := card_rest X D
  omega

end Fifth
end
end

section
variable {X V : Finset Pt} {D s r t u v : ℝ} {a b c p x y : Pt} {C : Chart (D/2)}
-- BoxDiameter
section
lemma InBox.second_high (H : InBox u v) (h : peak u v = 2) : 1.1 < peak v u := by
  have he := (H.peak_range h).2
  unfold peak at h ⊢
  rw [sqR_swap v]
  linarith only [he,h,abs_nonneg v]

lemma corner_opposites {r : ℝ} (A : Chart r)
    (h : ∀ x ∈ V, |A.u x| = corner ∧ |A.v x| = corner)
    (hh : ∀ x ∈ V, ∀ y ∈ V, scaled r (dist x y) < bottomSq) : V.card ≤ 2 := by
  let f (x : Pt) : Bool := decide (A.u x = A.v x)
  have hi : Set.InjOn f (V : Set Pt) := by
    intro x hx y hy e
    obtain ⟨hx₀,hx₁⟩ := h _ hx
    obtain ⟨hy₀,hy₁⟩ := h _ hy
    have he : A.u x = A.v x ↔ A.u y = A.v y := by simpa [f] using e
    have hv := abs_eq_abs.mp (hx₀.trans hx₁.symm)
    have hw := abs_eq_abs.mp (hy₀.trans hy₁.symm)
    have hl := abs_eq_abs.mp (hx₀.trans hy₀.symm)
    by_cases h₀ : A.u x = A.u y
    · exact A.inj h₀ (by grind)
    have h₁ := hl.resolve_left h₀
    have h₂ : A.v x = -A.v y := by grind
    have hd := hh _ hx _ hy
    rw [A.metric,h₁,h₂] at hd
    unfold bottomSq at hd
    have h₃ : (A.u y)^2 = corner^2 := by rw [← sq_abs,hy₀]
    have h₄ : (A.v y)^2 = corner^2 := by rw [← sq_abs,hy₁]
    linarith only [hd,h₃,h₄]
  have hn := card_le_univ (V.image f)
  rw [card_image_of_injOn hi] at hn
  simpa using hn

namespace Square
variable (Q : Square X D s a b c p C)
include Q

lemma double_rim (H : Third X D s t) (he : active X D = box a b c p)
    (ht : scaled (D/2) t < bottomSq) (hx : x ∈ rim X D s) :
    |C.u x| = corner ∧ |C.v x| = corner := by
  have hi := Q.inner (rim_sub hx)
  have hq : peak (C.u x) (C.v x) = 2 ∨ peak (C.v x) (C.u x) = 2 := by
    obtain ⟨_,y,hy,hxy⟩ := mem_active.mp (mem_rim.mp hx).2
    have hV : y ∈ active X D := by
      by_contra hn
      exact Q.no_inner (rim_sub hx) (mem_rest.mpr ⟨hy,hn⟩) hxy
    have hp := card_pos.mpr (show (shell (box a b c p) x s).Nonempty from
      ⟨y,mem_shell.mpr ⟨he ▸ hV,hxy⟩⟩)
    have hl : ∀ i : ℝ, i=2 → 1.4 < i := by intro i h;linarith
    rw [← one_profile C.pos Q.positive Q.norm,Q.box_profile,vecHits_large hi hl,
      vecHits_large hi.flip hl] at hp
    by_contra! hn
    rw [tick_no hn.1,tick_no hn.2] at hp
    omega
  have h₂ (i : ℝ) (h : ∃ u ∈ X, scaled (D/2) (dist x u) = i)
      (hl : 1.1 < i) (hr : i ≤ 2) : i = 2 := by
    obtain ⟨u,hu,hu'⟩ := h
    apply hr.eq_or_lt.resolve_right
    intro hn
    exact in_scaled_gap H C.pos (rim_subset hx) hu
      (((ht.trans bottom_range.2).trans hl).trans_eq hu'.symm) (hu'.trans_lt (hn.trans_eq Q.norm.symm))
  have ht' : peak (C.u x) (C.v x) = 2 ∧ peak (C.v x) (C.u x) = 2 := by
    rcases hq with hq|hq
    · exact ⟨hq,h₂ _ (Q.vertical x) (hi.second_high hq) hi.flip.peak_le⟩
    exact ⟨h₂ _ (Q.horizontal x) (hi.flip.second_high hq) hi.peak_le,hq⟩
  have h := peaks_unique (ht'.1.trans corner_peaks.symm) (ht'.2.trans corner_peaks.symm)
  rwa [abs_of_pos (show 0 < corner by linarith [corner_range.1])] at h

lemma third_high (H : Third X D s t) (he : active X D = box a b c p) :
    bottomSq ≤ scaled (D/2) t := by
  by_contra! ht
  have h : (rim X D s).card ≤ 2 := by
    apply corner_opposites C (fun _ hx => Q.double_rim H he ht hx)
    intro x hx y hy
    have hl := lt_of_le_of_ne (Q.rest_limit (rim_sub hx) (rim_subset hy))
      (Q.no_inner (rim_sub hx) (rim_sub hy))
    exact ((scaled_le C.pos dist_nonneg H.tpos.le).mpr
      (H.cap_t (rim_subset hx) (rim_subset hy) hl)).trans_lt ht
  have hs (x : Pt) (hx : x ∈ rest X D) : (shell (box a b c p) x s).card ≤ 2 := by
    have hi := Q.inner hx
    have hl : ∀ i : ℝ, i=2 → 1.4 < i := by intro i h;linarith
    rw [← one_profile C.pos Q.positive Q.norm,Q.box_profile,vecHits_large hi hl,
      vecHits_large hi.flip hl]
    exact Nat.add_le_add (tick_le _) (tick_le _)
  have hb : betweenCount (centers X D s) (rim X D s) s ≤ (rim X D s).card*2 := by
    rw [between_comm]
    apply bound_between
    intro x hx
    have hh : centers X D s ⊆ box a b c p := he ▸ centers_sub
    exact (card_le_card (filter_subset_filter _ hh)).trans (hs x (rim_sub hx))
  have hh := Q.many
  rw [Q.split_s,Q.rest_zero,he] at hh
  have := Q.box_four
  have := Q.nine
  omega

end Square
end
end

section
variable {X : Finset Pt} {D s t k u v : ℝ} {a b c p x y : Pt} {C : Chart (D/2)}
-- BoxAxis
section
lemma hit_pair (h : 1 < vecHits (pick2 k) u v) : pick2 k (arm u v) ∧ pick2 k (toe u v) := by
  unfold vecHits tick at h
  split_ifs at h <;> first | omega | tauto

lemma hit_one (h : 0 < vecHits (pick2 k) u v) : pick2 k (arm u v) ∨ pick2 k (toe u v) := by
  unfold vecHits tick at h
  split_ifs at h <;> first | omega | tauto

lemma vec_two (k u v : ℝ) : vecHits (pick2 k) u v ≤ 2 :=
  Nat.add_le_add (tick_le _) (tick_le _)

lemma InBox.doubled (H : InBox u v) (hk : 1 < k) (h : 1 < vecHits (pick2 k) u v) :
    u = 0 ∧ 1+sqR u v = k := by
  obtain ⟨ha,hb⟩ := hit_pair h
  unfold pick2 arm at ha
  unfold pick2 toe at hb
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> constructor <;>
    linarith only [ha,hb,hk,H.small]

lemma InBox.axis (H : InBox u v) (hk : 1 < k)
    (ha : 1 < vecHits (pick2 k) u v) (hb : 0 < vecHits (pick2 k) v u) :
    u = 0 ∧ |v| = (2-k)/2 ∧ 1.1 < k := by
  obtain ⟨hu,he⟩ := H.doubled hk ha
  have hv : v ≠ 0 := by
    intro hv
    rw [hu,hv,sqR] at he
    linarith only [he,hk]
  have h₁ : peak v u = 2 := by
    have he' := hit_one hb
    unfold pick2 arm toe at he'
    rw [sqR_swap v] at he'
    unfold peak
    rw [sqR_swap v]
    rcases he' with (h|h)|(h|h)
    · rw [abs_of_nonneg (show 0 ≤ v by linarith only [he,h,H.small])]
      linarith only [h]
    · exact (hv (by linarith only [he,h])).elim
    · rw [abs_of_nonpos (show v ≤ 0 by linarith only [he,h,H.small])]
      linarith only [h]
    exact (hv (by linarith only [he,h])).elim
  have ht := H.flip.second_high h₁
  unfold peak at ht h₁
  rw [hu,abs_zero] at ht
  rw [hu] at he h₁
  rw [sqR_swap v] at h₁
  exact ⟨hu,by linarith only [h₁,he],by linarith only [he,ht]⟩

lemma InBox.axis_count (H : InBox u v) (hk : 1 < k) :
    vecHits (pick2 k) u v + vecHits (pick2 k) v u ≤ 3 := by
  by_contra! h
  have h₁ := vec_two k u v
  have h₂ := vec_two k v u
  obtain ⟨hu,he⟩ := H.doubled hk (by omega)
  have hv := (H.flip.doubled hk (by omega)).1
  rw [hu,hv,sqR] at he
  linarith only [he,hk]

lemma InBox.axis_class (H : InBox u v) (hk : 1 < k)
    (h : 2 < vecHits (pick2 k) u v + vecHits (pick2 k) v u) :
    (u=0 ∧ |v|=(2-k)/2 ∨ |u|=(2-k)/2 ∧ v=0) ∧ 1.1 < k := by
  have h₁ := vec_two k u v
  have h₂ := vec_two k v u
  by_cases hh : 1 < vecHits (pick2 k) u v
  · obtain ⟨hu,hv,ht⟩ := H.axis hk hh (by omega)
    exact ⟨Or.inl ⟨hu,hv⟩,ht⟩
  obtain ⟨hv,hu,ht⟩ := H.flip.axis hk (by omega) (by omega)
  exact ⟨Or.inr ⟨hu,hv⟩,ht⟩

lemma axes_card {W : Finset Pt} {r : ℝ} (A : Chart r)
    (h : ∀ x ∈ W, (A.u x = 0 ∧ |A.v x| = k) ∨ (|A.u x| = k ∧ A.v x = 0)) :
    W.card ≤ 4 := by
  let U := W.filter fun x => A.u x = 0 ∧ |A.v x| = k
  let V := W.filter fun x => |A.u x| = k ∧ A.v x = 0
  have hU : U.card ≤ 2 := A.swap.two (k := k) fun _ hx => (mem_filter.mp hx).2.symm
  have hV : V.card ≤ 2 := A.two (k := k) fun _ hx => (mem_filter.mp hx).2
  have hs : W ⊆ U ∪ V := by
    intro x hx
    simp only [U,V,mem_union,mem_filter,hx,true_and]
    exact h _ hx
  exact ((card_le_card hs).trans (card_union_le _ _)).trans (Nat.add_le_add hU hV)
end
end

section
variable {X : Finset Pt} {D s t k : ℝ} {a b c p x y : Pt} {C : Chart (D/2)}
-- NoSquare
section
namespace Square
variable (Q : Square X D s a b c p C)
include Q

lemma rest_third_two (H : Third X D s t) (ht : bottomSq ≤ scaled (D/2) t) :
    distMult (rest X D) t ≤ 2 := by
  let A := active (rest X D) t
  have hh (x y : Pt) (hx : x ∈ rest X D) (hy : y ∈ rest X D) (he : dist x y = t) :
      |C.u x| = corner ∧ |C.v x| = corner ∧ C.u y = -C.u x ∧ C.v y = -C.v x := by
    apply (Q.inner hx).far (Q.inner hy)
    change bottomSq ≤ (C.u x-C.u y)^2 + (C.v x-C.v y)^2
    rw [← C.metric,he]
    exact ht
  have ha : A.card ≤ 4 := by
    apply C.four (k := corner) (l := corner)
    intro x hx
    obtain ⟨hx,y,hy,hxy⟩ := mem_active.mp hx
    have h := hh _ _ hx hy hxy
    exact ⟨h.1,h.2.1⟩
  have hd (x : Pt) (hx : x ∈ A) : (shell A x t).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨hy,hxy⟩ := mem_shell.mp hy
    obtain ⟨hz,hxz⟩ := mem_shell.mp hz
    have h₁ := (hh _ _ (active_sub hx) (active_sub hy) hxy).2.2
    have h₂ := (hh _ _ (active_sub hx) (active_sub hz) hxz).2.2
    exact C.inj (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm)
  have hl := cap_mult H.tpos hd
  rw [← active_eq]
  change distMult A t ≤ 2
  omega

lemma only_four (he : active X D = box a b c p) : False := by
  obtain ⟨t,H⟩ := Q.third_top
  let k := scaled (D/2) t
  let f := profile (D/2) (pick2 k) (box a b c p)
  have hk : bottomSq ≤ k := Q.third_high H he
  have hk' := bottom_range.1.trans_le hk
  let A := (rest X D).filter fun x => 2 < f x
  have cls (x : Pt) (hx : x ∈ A) :
      (C.u x = 0 ∧ |C.v x|=(2-k)/2 ∨ |C.u x|=(2-k)/2 ∧ C.v x=0) ∧ 1.1 < k := by
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    apply (Q.inner hx).axis_class hk'
    rwa [← Q.box_profile]
  have ha : A.card ≤ 4 := axes_card C (k := (2-k)/2) (fun _ hx => (cls _ hx).1)
  have hf (x : Pt) (hx : x ∈ rest X D) : f x ≤ 2+1 := by
    unfold f
    rw [Q.box_profile]
    exact (Q.inner hx).axis_count hk'
  have hl := two_double_lower H C.pos Q.norm (by rw [he]; exact Q.box_four)
    Q.rest_zero (by rw [he];exact Q.box_zero H)
  have hl' : 2*X.card ≤ (∑ x ∈ rest X D, f x) + distMult (rest X D) t + 2 := by
    rw [he] at hl
    exact hl
  have hs := card_rest X D
  rw [he,Q.card] at hs
  by_cases hn : A.Nonempty
  · obtain ⟨x,hx⟩ := hn
    have hi := Q.rest_third_zero H (bottom_range.2.trans (cls x hx).2)
    have hu := excess (f := f) (S := rest X D) (k := 2) ha hf
    omega
  have hi := Q.rest_third_two H hk
  have h₀ : A.card ≤ 0 := (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)).le
  have hu := excess (f := f) (S := rest X D) (k := 2) h₀ hf
  omega

theorem impossible : False := by
  by_cases he : active X D = box a b c p
  · exact Q.only_four he
  obtain ⟨_,_,_,_,_,_,F⟩ := Q.fifth he
  exact F.impossible

end Square

theorem Loose.ratio (L : Loose X D s a b c p) : D^2 < 2*s^2 := by
  by_contra! h
  obtain ⟨_,Q⟩ := L.frame h
  exact Q.impossible
end
end

-- Straddle
section
/-- Coordinates in units of half the diameter. -/
structure Across (X : Finset Pt) (D s : ℝ) (a b : Pt) (C : Chart (D/2)) : Prop extends Top X D s where
  ha : a ∈ X
  hb : b ∈ X
  ab : dist a b = D
  ua : C.u a = -1
  va : C.v a = 0
  ub : C.u b = 1
  vb : C.v b = 0

variable {X : Finset Pt} {D s : ℝ} {a b x y z : Pt} {C : Chart (D/2)}

lemma Top.across (T : Top X D s) (ha : a ∈ X) (hb : b ∈ X) (he : dist a b = D) :
    ∃ C : Chart (D/2), Across X D s a b C := by
  obtain ⟨C,u,v,w,k⟩ := Chart.axis (half_pos T.pos)
    (show dist a b = 2*(D/2) by linarith only [he])
  exact ⟨C,T,ha,hb,he,u,v,w,k⟩

namespace Across
variable (A : Across X D s a b C)
include A

lemma flip : Across X D s a b C.flip := ⟨A.toTop,A.ha,A.hb,A.ab,A.ua,
  by change -C.v a = 0;rw [A.va,neg_zero],A.ub,by change -C.v b = 0;rw [A.vb,neg_zero]⟩

lemma reverse : Across X D s b a C.mirror := ⟨A.toTop,A.hb,A.ha,(dist_comm _ _).trans A.ab,
  by change -C.u b = -1;rw [A.ub],A.vb,by change -C.u a = 1;rw [A.ua,neg_neg],A.va⟩

lemma left (x : Pt) : scaled (D/2) (dist a x) = (1+C.u x)^2 + (C.v x)^2 := by
  rw [C.metric,A.ua,A.va]
  ring

lemma right (x : Pt) : scaled (D/2) (dist b x) = (1-C.u x)^2 + (C.v x)^2 := by
  rw [C.metric,A.ub,A.vb]
  ring

lemma bound_sq (hx : x ∈ X) (hy : y ∈ X) : scaled (D/2) (dist x y) ≤ 4 := by
  rw [← scaled_twice A.pos]
  exact (scaled_le C.pos dist_nonneg A.pos.le).mpr (A.bound _ hx _ hy)

lemma edge (hx : x ∈ X) : (1+|C.u x|)^2 + (C.v x)^2 ≤ 4 := by
  rcases le_total 0 (C.u x) with h | h
  · rw [abs_of_nonneg h,← A.left]
    exact A.bound_sq A.ha hx
  rw [abs_of_nonpos h,← sub_eq_add_neg,← A.right]
  exact A.bound_sq A.hb hx

lemma strict (hx : x ∈ X) (ha : a ≠ x) (hb : b ≠ x) : |C.u x| < 1 := by
  have h := A.edge hx
  have h' := abs_nonneg (C.u x)
  by_contra! hge
  have hu : |C.u x| = 1 := by nlinarith only [h,hge,sq_nonneg (C.v x)]
  have hv : C.v x = 0 := by rw [hu] at h;nlinarith
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hu with k|k
  · exact hb (C.inj (A.ub.trans k.symm) (A.vb.trans hv.symm))
  exact ha (C.inj (A.ua.trans k.symm) (A.va.trans hv.symm))

lemma same (B : TwoBars X D a b x y) (hl : 0 ≤ C.v x) (hr : C.v x ≤ C.v y) : False := by
  have hx := A.strict B.hc B.ac B.bc
  have hy := A.edge B.hd
  have he := C.metric x y
  rw [B.cd,scaled_twice A.pos] at he
  have ha : |C.u x-C.u y| < 1+|C.u y| := (abs_sub _ _).trans_lt (by linarith)
  have hh := (sq_lt_sq₀ (abs_nonneg _) (by have := abs_nonneg (C.u y);linarith)).mpr ha
  rw [sq_abs] at hh
  nlinarith only [he,hh,hy,mul_nonneg hl (sub_nonneg.mpr hr),sq_nonneg (C.v x)]

lemma either (B : TwoBars X D a b x y) (hl : 0 ≤ C.v x) (hr : 0 ≤ C.v y) : False := by
  rcases le_total (C.v x) (C.v y) with h|h
  · exact A.same B hl h
  exact A.same (x := y) (y := x)
    ⟨B.ha,B.hb,B.hd,B.hc,B.ab,(dist_comm _ _).trans B.cd,B.ad,B.ac,B.bd,B.bc⟩ hr h

lemma signs (B : TwoBars X D a b x y) :
    0 < C.v x ∧ C.v y < 0 ∨ 0 < C.v y ∧ C.v x < 0 := by
  have h := A.either B
  have k : -C.v x ≥ 0 → -C.v y ≥ 0 → False := A.flip.either B
  rcases le_total 0 (C.v x) with hx|hx
  · have hy := lt_of_not_ge (h hx)
    exact Or.inl ⟨lt_of_not_ge (fun h' => k (by linarith) (by linarith)),hy⟩
  have hy : 0 < C.v y := lt_of_not_ge fun h' => k (by linarith) (by linarith)
  exact Or.inr ⟨hy,lt_of_not_ge (fun h' => h h' hy.le)⟩

lemma bisector (ha : dist a z = s) (hb : dist b z = s) :
    C.u z = 0 ∧ 1 + (C.v z)^2 = scaled (D/2) s := by
  have h := A.left z
  have k := A.right z
  rw [ha] at h
  rw [hb] at k
  have hu : C.u z = 0 := by linarith only [h,k]
  rw [hu] at h
  exact ⟨hu,by linarith only [h]⟩

lemma s_lt : scaled (D/2) s < 4 := by
  rw [← scaled_twice A.pos]
  exact (scaled_lt C.pos A.positive.le A.pos.le).mpr A.gap

lemma s_min (h : 2*D ≤ 3*s) : 16 ≤ 9 * scaled (D/2) s := by
  have h0 := A.pos
  unfold scaled
  field_simp
  nlinarith only [(sq_le_sq₀ (by positivity) (by have := A.positive; positivity)).mpr h]

end Across
end

-- NoBoth
section
lemma disk_slope {S h u v : ℝ} (hh : 0 ≤ h) (he : 1+h^2 = S)
    (hmin : 16 ≤ 9*S) (hmax : S < 4) (hu : 0 ≤ u)
    (hcap : (1+u)^2 + v^2 ≤ 4)
    (halt : (1+u)^2 + v^2 ≤ S ∨ ((1+u)^2 + v^2 = 4 ∧ (1-u)^2 + v^2 ≤ S)) :
    v ≤ (1+u)*h := by
  rcases halt with hl | ⟨ha,hb⟩
  · have hv : v ≤ h := by nlinarith only [hl,he,hu,hh,sq_nonneg u]
    nlinarith only [hv,mul_nonneg hu hh]
  have hk : 4-S ≤ 4*u := by linarith only [ha,hb]
  have hq : S^2-12*S+16 ≤ 0 := by
    nlinarith only [hmin,mul_nonneg (show 0 ≤ 9*S-16 by linarith) (sub_nonneg.mpr hmax.le)]
  have hw : 4 ≤ S*(2-S/4)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hmax.le) (neg_nonneg.mpr hq)]
  have hi : (2-S/4)^2 ≤ (1+u)^2 :=
    (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  have hsq : v^2 ≤ ((1+u)*h)^2 := by
    rw [mul_pow]
    nlinarith only [hcap,hw,mul_le_mul_of_nonneg_left hi (show 0 ≤ S by linarith),
      congrArg (fun r => (1+u)^2*r) he]
  exact le_trans (le_abs_self _) ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    (by rw [sq_abs];exact hsq))

lemma tilted {u v e p h : ℝ} (hp : 0 < p) (hh : h^2 < 3) (hv : 0 < v)
    (hcap : (1+|u|)^2+v^2 ≤ 4) (hnear : e^2+(h+p)^2 ≤ 1+h^2)
    (hslope : v ≤ (1+|u|)*h) : (u-e)^2+(v+p)^2 < 4 := by
  have ht : e^2+2*h*p < 1 := by nlinarith only [hnear,sq_pos_of_pos hp]
  have he : |e|+h*p < 1 := by
    nlinarith only [ht,sq_abs e,sq_nonneg (|e|-1)]
  have huv : -(u*e) ≤ |u| * |e| := by rw [← abs_mul];exact neg_le_abs _
  have hx : |u| * |e|+v*p ≤ |u|+h*p := by
    nlinarith only [mul_le_mul_of_nonneg_left he.le (abs_nonneg u),mul_le_mul_of_nonneg_right hslope hp.le]
  have hc : (u-e)^2+(v+p)^2 ≤ 4 := by
    nlinarith only [hcap,hnear,sq_abs u,huv,hx]
  apply lt_of_le_of_ne hc
  intro heq
  by_cases hu : u = 0
  · rw [hu,abs_zero] at hslope
    rw [hu] at heq
    simp only [add_zero,one_mul] at hslope
    nlinarith only [heq,hnear,hh,(sq_le_sq₀ hv.le (hv.le.trans hslope)).mpr hslope,
      mul_le_mul_of_nonneg_right hslope hp.le]
  have hh' := mul_lt_mul_of_pos_left he (abs_pos.mpr hu)
  nlinarith only [hcap,hnear,sq_abs u,huv,hh',mul_le_mul_of_nonneg_right hslope hp.le,heq]

variable {X : Finset Pt} {D s : ℝ} {a b x y z : Pt} {C : Chart (D/2)}

namespace Across
variable (A : Across X D s a b C)
include A

lemma smaller_side (hx : x ∈ X) :
    (1+C.u x)^2+(C.v x)^2 ≤ scaled (D/2) s ∨
    ((1+C.u x)^2+(C.v x)^2 = 4 ∧ (1-C.u x)^2+(C.v x)^2 ≤ scaled (D/2) s) := by
  rw [← A.left,← A.right]
  by_cases h : dist a x = D
  · exact Or.inr ⟨by rw [h,scaled_twice A.pos], (scaled_le C.pos dist_nonneg A.positive.le).mpr
      (A.cap _ A.hb _ hx (A.no_triangle A.ha A.hb hx A.ab h))⟩
  exact Or.inl ((scaled_le C.pos dist_nonneg A.positive.le).mpr (A.cap _ A.ha _ hx h))

lemma slope (hx : x ∈ X) (h : 2*D ≤ 3*s) (hh : 0 ≤ C.v z)
    (he : 1+(C.v z)^2 = scaled (D/2) s) : C.v x ≤ (1+|C.u x|)*C.v z := by
  apply disk_slope hh he (A.s_min h) A.s_lt (abs_nonneg _) (A.edge hx)
  rcases le_total 0 (C.u x) with k|k
  · rw [abs_of_nonneg k]
    exact A.smaller_side hx
  rw [abs_of_nonpos k]
  exact A.reverse.smaller_side hx

lemma below_far (hx : x ∈ X) (hxy : dist x y = D) (h : 2*D ≤ 3*s) (hx' : 0 < C.v x) (hy : C.v y < 0)
    (hh : 0 ≤ C.v z) (hu : C.u z = 0) (he : 1+(C.v z)^2 = scaled (D/2) s)
    (hz : dist z y ≤ s) : False := by
  have ht := (scaled_le C.pos dist_nonneg A.positive.le).mpr hz
  rw [C.metric,hu,← he,zero_sub,neg_sq,sub_eq_add_neg] at ht
  have H := tilted (neg_pos.mpr hy) (show (C.v z)^2 < 3 by linarith only [he,A.s_lt]) hx' (A.edge hx) ht (A.slope hx h hh he)
  rw [← sub_eq_add_neg,← C.metric,hxy,scaled_twice A.pos] at H
  exact lt_irrefl _ H

lemma cannot_both (B : TwoBars X D a b x y) (h : 2*D ≤ 3*s) (hz : z ∈ rest X D)
    (ha : dist a z = s) (hb : dist b z = s) (hh : 0 ≤ C.v z) : False := by
  obtain ⟨hu,he⟩ := A.bisector ha hb
  rcases A.signs B with hs|hs
  · exact A.below_far B.hc B.cd h hs.1 hs.2 hh hu he (A.rest_limit hz B.hd)
  exact A.below_far B.hd ((dist_comm _ _).trans B.cd) h hs.1 hs.2 hh hu he (A.rest_limit hz B.hc)

end Across

theorem Top.not_both (T : Top X D s) (B : TwoBars X D a b x y) (h : 2*D ≤ 3*s) (hz : z ∈ rest X D)
    (ha : dist a z = s) (hb : dist b z = s) : False := by
  obtain ⟨C,A⟩ := T.across B.ha B.hb B.ab
  rcases le_total 0 (C.v z) with k|k
  · exact A.cannot_both B h hz ha hb k
  exact A.flip.cannot_both B h hz ha hb (neg_nonneg.mpr k)
end

-- FiveAngle
section
lemma five_angle {h u v r : ℝ} (hmin : 2 ≤ 3*r) (hmax : r < 1)
    (hh : 1+h^2 = 4*r^2) (hu : 0 ≤ u) (hx : (1+u)^2+v^2 = 4)
    (hy : u^2+(h-v)^2 = 4) : r < u := by
  by_contra! hs
  have hr : 0 ≤ r := by linarith
  have hpos : 0 < r^2+r-1 := by nlinarith only [hmin,sq_nonneg (3*r-2)]
  have hk : (r+2*r^2)^2 < h^2*(4-r^2) := by
    rw [show h^2 = 4*r^2-1 by linarith]
    nlinarith only [mul_pos (mul_pos (sub_pos.mpr hmax) (show 0 < 2*r+1 by linarith)) hpos]
  have he : h*(h-v) = u+2*r^2 := by nlinarith only [hh,hx,hy]
  have ht : (h*(h-v))^2 ≤ (r+2*r^2)^2 := by
    rw [he]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mpr (by linarith)
  have hl : 4-r^2 ≤ (h-v)^2 := by linarith only [hy,(sq_le_sq₀ hu hr).mpr hs]
  rw [mul_pow] at ht
  linarith only [ht,hk,mul_le_mul_of_nonneg_left hl (sq_nonneg h)]

variable {X : Finset Pt} {D s : ℝ} {a b x y z : Pt} {C : Chart (D/2)}

lemma scaled_ratio (h : 0 < D) (s : ℝ) : scaled (D/2) s = 4*(s/D)^2 := by
  unfold scaled
  field_simp
  <;> ring

lemma Across.outward (A : Across X D s a b C) (h : 2*D ≤ 3*s)
    (hx : x ∈ X) (hax : dist a x = D) (haz : dist a z = s)
    (hbz : dist b z = s) (hzx : dist z x = D) : s/D < C.u x := by
  have hh := A.left x
  rw [hax,scaled_twice A.pos] at hh
  have hk := A.bound_sq A.hb hx
  rw [A.right] at hk
  obtain ⟨hu,he⟩ := A.bisector haz hbz
  rw [scaled_ratio A.pos] at he
  have ht := C.metric z x
  rw [hzx,scaled_twice A.pos,hu,zero_sub,neg_sq] at ht
  have hD := A.pos
  apply five_angle _ ((div_lt_one hD).mpr A.gap) he _ hh.symm ht.symm
  · field_simp
    linarith only [h]
  · linarith only [hh,hk]

theorem Top.five_angle (T : Top X D s) (h : 2*D ≤ 3*s)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hab : dist a b = D) (hax : dist a x = D) (hby : dist b y = D)
    (hzx : dist z x = D) (hzy : dist z y = D) (haz : dist a z = s)
    (hbz : dist b z = s) : False := by
  obtain ⟨C,A⟩ := T.across ha hb hab
  have h₁ := A.outward h hx hax haz hbz hzx
  have h₂ : s/D < -C.u y := A.reverse.outward h hy hby hbz haz hzy
  have h₃ := T.cap _ hx _ hy (T.no_triangle hz hx hy hzx hzy)
  have ht := (scaled_le C.pos dist_nonneg T.positive.le).mpr h₃
  rw [C.metric,scaled_ratio T.pos] at ht
  have hp : 0 < 2*(s/D) := mul_pos (by norm_num) (div_pos T.positive T.pos)
  have hl : 2*(s/D) < C.u x-C.u y := by linarith
  linarith only [ht,(sq_lt_sq₀ hp.le (hp.le.trans hl.le)).mpr hl,sq_nonneg (C.v x-C.v y)]
end

section
variable {a b c d x y : Pt} {D s : ℝ}
-- Biscircle
section
/-- A rhombus with side length r and two distinct diagonals. -/
lemma rhombus (hab : a ≠ b) (hcd : c ≠ d)
    (hac : dist a c = D) (had : dist a d = D) (hbc : dist b c = D)
    (hbd : dist b d = D) : dist a b^2 + dist c d^2 = 4*D^2 := by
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

lemma coord_dot (a x b y : Pt) :
    along a x b * along a x y + turn a x b * turn a x y = dist a x ^ 2 * along a b y := by
  simp only [along,inner_pt,turn,det2,PiLp.sub_apply,dist_sq_pt]
  ring

lemma symmetric_chord (hbc : b ≠ c) (hax : a ≠ x)
    (hab : dist a b = D) (hac : dist a c = D) (hxb : dist x b = s)
    (hxc : dist x c = s) :
    4 * turn a x b ^ 2 = dist a x ^ 2 * dist b c ^ 2 := by
  have hh := along_eq a x b
  have hk := along_eq a x c
  rw [hab,hxb] at hh
  rw [hac,hxc] at hk
  have he : along a x b = along a x c := by linarith only [hh,hk]
  have t := coords a x b
  have u := coords a x c
  rw [hab,he] at t
  rw [hac] at u
  have ht := (sq_eq_sq_iff_eq_or_eq_neg.mp
    (show turn a x b ^ 2 = turn a x c ^ 2 by linarith only [t,u])).resolve_left
    (fun h => hbc (coord_inj hax he h))
  have hd := coords_dist a x b c
  rw [he,← neg_eq_iff_eq_neg.mpr ht] at hd
  linarith only [hd]

lemma wedge {U K P L : ℝ} (hD : 0 < D) (hs : 0 < s) (hlt : s < D)
    (hu : 0 ≤ U) (he : U^2+K^2 = D^2) (hf : P^2+L^2 = s^2) (hg : 2*(U*P+K*L) = s^2)
    (hk : 4*K^2 ≤ D^2) : D*P < s*U := by
  by_contra! h
  have hsq := (sq_le_sq₀ (mul_nonneg hs.le hu) ((mul_nonneg hs.le hu).trans h)).mpr h
  have hk' : (D*L)^2 ≤ (s*K)^2 := by
    nlinarith only [hsq,congrArg (fun w => D^2*w) hf,congrArg (fun w => s^2*w) he]
  have hb : |D*L| ≤ s*|K| := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow s,sq_abs,← mul_pow]
    exact hk'
  have hlo : -(K*(D*L)) ≤ s*K^2 := by
    have hh := mul_le_mul_of_nonneg_left hb (abs_nonneg K)
    rw [← abs_mul] at hh
    apply (neg_le_abs _).trans
    apply hh.trans
    rw [mul_left_comm,← sq,sq_abs]
  have hnot : s*D^2 ≤ D*s^2 := by
    nlinarith only [hlo,mul_le_mul_of_nonneg_left h hu, congrArg (fun w => D*w) hg,
      congrArg (fun w => s*w) he,mul_le_mul_of_nonneg_left hk hs.le]
  nlinarith only [hnot,mul_pos (mul_pos hs hD) (sub_pos.mpr hlt)]

lemma wedge_finish {l U P : ℝ} (hD : 0 < D) (hlt : s < D)
    (hl : D-s ≤ l) (he : 2*l*U = l^2+D^2-s^2) (hp : D*P < s*U) :
    (2*s-D)^2 < l^2+s^2-2*l*P := by
  have hl' : 0 < l := by linarith
  have hsq := (sq_le_sq₀ (sub_nonneg.mpr hlt.le) hl'.le).mpr hl
  apply lt_of_mul_lt_mul_left _ hD.le
  nlinarith only [mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hlt.le),
    mul_lt_mul_of_pos_left hp hl',congrArg (fun w => s*w) he]

/-- The second circle meets the bisector outside the inner width seen by y. -/
lemma corner_width (hD : 0 < D) (hs : 0 < s) (hlt : s < D)
    (hbc : b ≠ c) (hbc' : dist b c ≤ D)
    (hab : dist a b = D) (hac : dist a c = D) (hxb : dist x b = s) (hxc : dist x c = s)
    (hay : dist a y = s) (hby : dist b y = D) :
    2*s-D < dist x y := by
  have hl : D-s ≤ dist a x := by linarith only [hab,hxb,dist_triangle a x b]
  have hp : 0 < dist a x := by linarith
  let l := dist a x
  let U := along a x b / l
  let K := turn a x b / l
  let P := along a x y / l
  let L := turn a x y / l
  have hn : 0 < l := hp
  have coord (z : Pt) : (along a x z / l)^2 + (turn a x z / l)^2 = dist a z ^ 2 := by
    rw [div_pow,div_pow,← add_div,coords]
    change l^2 * _ / l^2 = _
    field_simp
  have he : U^2+K^2 = D^2 := by unfold U K; rw [coord,hab]
  have hf : P^2+L^2 = s^2 := by unfold P L; rw [coord,hay]
  have hg : 2*(U*P+K*L) = s^2 := by
    have h := along_eq a b y
    rw [hab,hay,hby] at h
    simp only [U,P,K,L,div_mul_div_comm,← add_div,coord_dot]
    change 2*(l^2*along a b y / (l*l)) = _
    rw [← sq,mul_div_cancel_left₀ _ (pow_ne_zero _ hn.ne')]
    linarith only [h]
  have hk : 4*K^2 ≤ D^2 := by
    have he' := symmetric_chord hbc (dist_pos.mp hp) hab hac hxb hxc
    unfold K
    rw [div_pow,← mul_div_assoc,he']
    change l^2 * _ / l^2 ≤ _
    rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hn.ne')]
    exact sq_cap hbc'
  have hm : 2*l*U = l^2+D^2-s^2 := by
    have h := along_eq a x b
    rw [hab,hxb] at h
    unfold U
    rw [mul_assoc,mul_div_cancel₀ _ hn.ne']
    exact h
  have hu : 0 ≤ U := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2*l by positivity)
    nlinarith only [hm,sq_nonneg l,(sq_lt_sq₀ hs.le hD.le).mpr hlt]
  have hw := wedge_finish hD hlt hl hm (wedge hD hs hlt hu he hf hg hk)
  have hf' : 2*l*P = l^2+s^2-dist x y^2 := by
    unfold P
    rw [mul_assoc,mul_div_cancel₀ _ hn.ne']
    simpa only [l,hay] using along_eq a x y
  exact lt_of_not_ge fun h => (sq_cap h).not_gt (by linarith only [hw,hf'])
end
end

-- Pentagon
section
structure Pentagon (X : Finset Pt) (D s : ℝ) (a b c d e : Pt) : Prop extends Top X D s where
  ha : a ∈ X
  hb : b ∈ X
  hc : c ∈ X
  hd : d ∈ X
  he : e ∈ X
  ab : dist a b = D
  bc : dist b c = D
  cd : dist c d = D
  de : dist d e = D
  ea : dist e a = D
  cover : ∀ x ∈ active X D, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e

variable {X : Finset Pt} {D s : ℝ} {a b c d e x y z : Pt}

namespace Pentagon
variable (P : Pentagon X D s a b c d e)
include P

lemma rot : Pentagon X D s b c d e a := by
  refine ⟨P.toTop,P.hb,P.hc,P.hd,P.he,P.ha,P.bc,P.cd,P.de,P.ea,P.ab,?_⟩
  intro x hx
  have := P.cover _ hx
  tauto

lemma rev : Pentagon X D s a e d c b := by
  refine ⟨P.toTop,P.ha,P.he,P.hd,P.hc,P.hb,(dist_comm _ _).trans P.ea,(dist_comm _ _).trans P.de,
    (dist_comm _ _).trans P.cd,(dist_comm _ _).trans P.bc,(dist_comm _ _).trans P.ab,?_⟩
  intro x hx
  have := P.cover _ hx
  tauto

lemma around (hx : x ∈ active X D) : ∃ p q u v, Pentagon X D s x p q u v := by
  rcases P.cover _ hx with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,_,P⟩
  · exact ⟨_,_,_,_,P.rot⟩
  · exact ⟨_,_,_,_,P.rot.rot⟩
  · exact ⟨_,_,_,_,P.rot.rot.rot⟩
  · exact ⟨_,_,_,_,P.rot.rot.rot.rot⟩

lemma ac : dist a c ≤ s :=
  P.cap _ P.ha _ P.hc (P.no_triangle P.hb P.ha P.hc ((dist_comm _ _).trans P.ab) P.bc)

lemma ac_ne : a ≠ c := by
  intro h
  have he : dist c e = D := (dist_comm _ _).trans (h ▸ P.ea)
  exact P.no_triangle P.hc P.hd P.he P.cd he P.de

lemma ab_ne : a ≠ b := ne_of_length P.ab P.pos

lemma count : (active X D).card = 5 := by
  have he : active X D = {a,b,c,d,e} := by
    apply Subset.antisymm
    · intro x hx
      simpa using P.cover _ hx
    exact insert_subset_iff.mpr ⟨mem_pin P.ha P.hb P.ab,insert_subset_iff.mpr
      ⟨mem_pin P.hb P.hc P.bc,insert_subset_iff.mpr ⟨mem_pin P.hc P.hd P.cd,
      insert_subset_iff.mpr ⟨mem_pin P.hd P.he P.de,singleton_subset_iff.mpr (mem_pin P.he P.ha P.ea)⟩⟩⟩⟩
  simp [he,P.ab_ne,P.ac_ne,P.rev.ac_ne,P.rev.ab_ne,P.rot.ab_ne,P.rot.ac_ne,
    P.rot.rev.ac_ne,P.rot.rot.ab_ne,P.rot.rot.ac_ne,P.rot.rot.rot.ab_ne]

lemma odd : Nonbip X D := by
  intro f
  by_contra! h
  have h₁ := h _ P.ha _ P.hb P.ab
  have h₂ := h _ P.hb _ P.hc P.bc
  have h₃ := h _ P.hc _ P.hd P.cd
  have h₄ := h _ P.hd _ P.he P.de
  have h₅ := h _ P.he _ P.ha P.ea
  have same {i j k : Bool} (hi : i ≠ j) (hj : j ≠ k) : i = k := by
    cases i <;> cases j <;> cases k <;> simp_all
  exact h₅ ((same h₃ h₄).symm.trans (same h₁ h₂).symm)

lemma min_ratio : 2*D ≤ 3*s := by
  apply P.odd.ratio P.toTop
  have := P.count
  have := P.nine
  have := card_rest X D
  omega

lemma diameter_pair (hx : x ∈ active X D) (hax : dist a x = D) : x = b ∨ x = e := by
  rcases P.cover _ hx with rfl|rfl|rfl|rfl|rfl
  · exact (ne_of_length hax P.pos rfl).elim
  · exact Or.inl rfl
  · exact ((P.ac.trans_lt P.gap).ne hax).elim
  · exact ((P.rev.ac.trans_lt P.gap).ne hax).elim
  · exact Or.inr rfl

lemma short_pair (hx : x ∈ active X D) (hax : dist a x ≠ D) (hne : a ≠ x) : x = c ∨ x = d := by
  rcases P.cover _ hx with rfl|rfl|rfl|rfl|rfl
  · exact (hne rfl).elim
  · exact (hax P.ab).elim
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (hax ((dist_comm _ _).trans P.ea)).elim

lemma no_turn (h : dist a c = s) (k : dist a d = s) : False :=
  P.five_angle P.min_ratio P.hc P.hd P.hb P.he P.ha P.cd ((dist_comm _ _).trans P.bc)
    P.de P.ab ((dist_comm _ _).trans P.ea) ((dist_comm _ _).trans h) ((dist_comm _ _).trans k)

lemma one (hx : x ∈ active X D) : (shell (active X D) x s).card ≤ 1 := by
  obtain ⟨p,q,u,v,Q⟩ := P.around hx
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hy,hxy⟩ := mem_shell.mp hy
  obtain ⟨hz,hxz⟩ := mem_shell.mp hz
  rcases Q.short_pair hy (hxy.trans_lt Q.gap).ne (ne_of_length hxy Q.positive) with rfl|rfl <;>
    rcases Q.short_pair hz (hxz.trans_lt Q.gap).ne (ne_of_length hxz Q.positive) with rfl|rfl
  · rfl
  · exact (Q.no_turn hxy hxz).elim
  · exact (Q.no_turn hxz hxy).elim
  · rfl

lemma no_double (hz : z ∈ rest X D) (haz : dist z a = s) (hbz : dist z b = s) : False := by
  have B : TwoBars X D a b c d := ⟨P.ha,P.hb,P.hc,P.hd,P.ab,P.cd,P.ac_ne,P.rev.ac_ne,
    P.rot.ab_ne,P.rot.ac_ne⟩
  exact P.not_both B P.min_ratio hz ((dist_comm _ _).trans haz) ((dist_comm _ _).trans hbz)

lemma contacts (hz : z ∈ rest X D) (hx : x ∈ shell (active X D) z s)
    (hy : y ∈ shell (active X D) z s) (hn : x ≠ y) : dist x y ≠ D := by
  obtain ⟨hx,hzx⟩ := mem_shell.mp hx
  obtain ⟨hy,hzy⟩ := mem_shell.mp hy
  obtain ⟨p,q,u,v,Q⟩ := P.around hx
  intro h
  rcases Q.diameter_pair hy h with rfl|rfl
  · exact Q.no_double hz hzx hzy
  · exact Q.rev.no_double hz hzx hzy

end Pentagon
end

section
variable {X V W : Finset Pt} {D s t : ℝ} {a b c d e x y z u : Pt}
-- FiveCorners
section
lemma two_between (h : ∀ z ∈ W, (shell V z s).card ≤ 2) :
    betweenCount W V s ≤ W.card + (heavy W V s).card := by
  have hh : (W.filter (fun z => 1 < (shell V z s).card)).card ≤ (heavy W V s).card := le_rfl
  simpa only [betweenCount,Nat.mul_one] using excess (f := fun z => (shell V z s).card) hh h

lemma active_matching (hp : 0 < s) (h : ∀ x ∈ V, (shell V x s).card ≤ 1) :
    2*distMult V s ≤ (active V s).card := by
  rw [← active_eq]
  have he (x) (hx : x ∈ active V s) : (shell (active V s) x s).card ≤ 1 := by
    apply le_trans _ (h _ (active_sub hx))
    exact card_le_card fun _ hu => mem_shell.mpr ⟨active_sub (shell_sub hu),(mem_shell.mp hu).2⟩
  simpa only [Nat.mul_one] using cap_mult hp he

/-- All diameter neighbours of a are second-distance neighbours of z. -/
def AtFan (X : Finset Pt) (D s : ℝ) (z a : Pt) : Prop :=
  ∀ b ∈ active X D, dist a b = D → dist z b = s

namespace Pentagon
variable (P : Pentagon X D s a b c d e)
include P

lemma two_centers (hz : z ∈ rest X D) : (shell (active X D) z s).card ≤ 2 := by
  by_contra! h
  obtain ⟨x,hx,y,hy,u,hu,hxy,hxu,hyu⟩ := choose_three h
  obtain ⟨p,q,r,v,Q⟩ := P.around (shell_sub hx)
  have h₁ := Q.short_pair (shell_sub hy) (P.contacts hz hx hy hxy) hxy
  have h₂ := Q.short_pair (shell_sub hu) (P.contacts hz hx hu hxu) hxu
  have h₃ := P.contacts hz hy hu hyu
  rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl
  · exact hyu rfl
  · exact h₃ Q.cd
  · exact h₃ ((dist_comm _ _).trans Q.cd)
  · exact hyu rfl

lemma at_fan (hzb : dist z b = s) (hze : dist z e = s) : AtFan X D s z a := by
  intro v hv he
  rcases P.diameter_pair hv he with rfl|rfl
  · exact hzb
  · exact hze

lemma point_fan (hz : z ∈ heavy (rest X D) (active X D) s) :
    ∃ w ∈ active X D, AtFan X D s z w := by
  obtain ⟨hz,hc⟩ := mem_heavy.mp hz
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hc
  obtain ⟨p,q,r,v,Q⟩ := P.around (shell_sub hx)
  rcases Q.short_pair (shell_sub hy) (P.contacts hz hx hy hxy) hxy with rfl|rfl
  · exact ⟨p,mem_pin' Q.ha Q.hb Q.ab,Q.rot.at_fan (mem_shell.mp hy).2 (mem_shell.mp hx).2⟩
  · exact ⟨v,mem_pin Q.he Q.ha Q.ea,Q.rev.rot.at_fan (mem_shell.mp hy).2 (mem_shell.mp hx).2⟩

lemma fan_pair (h : AtFan X D s z a) : dist z b = s ∧ dist z e = s :=
  ⟨h _ (mem_pin' P.ha P.hb P.ab) P.ab,h _ (mem_pin P.he P.ha P.ea) ((dist_comm _ _).trans P.ea)⟩

lemma fan_unique (hx : x ∈ rest X D) (hy : y ∈ rest X D)
    (h : AtFan X D s x a) (k : AtFan X D s y a) : x = y := by
  by_contra hn
  have H := rhombus hn P.rot.rev.ac_ne (P.fan_pair h).1 (P.fan_pair h).2
    (P.fan_pair k).1 (P.fan_pair k).2
  linarith only [H,sq_cap (P.rest_limit hx (rest_sub hy)),sq_cap P.rot.rev.ac,sq_pos_of_pos P.positive]

lemma wide_third (H : Third X D s t) (hz : z ∈ rest X D)
    (h : AtFan X D s z a) (hc : dist a c = s) : 2*s-D < t := by
  obtain ⟨hzb,hze⟩ := P.fan_pair h
  have hh := corner_width P.pos P.positive P.gap P.rot.rev.ac_ne (P.bound _ P.hb _ P.he)
    P.ab ((dist_comm _ _).trans P.ea) hzb hze hc P.bc
  exact hh.trans_le (H.cap_t (rest_sub hz) P.hc
    (lt_of_le_of_ne (P.rest_limit hz P.hc) (P.rot.no_double hz hzb)))

lemma unavailable (H : Third X D s t) (ht : t ≤ 2*s-D) (hz : z ∈ rest X D)
    (h : AtFan X D s z a) : a ∉ active (active X D) s := by
  intro ha
  obtain ⟨_,x,hx,he⟩ := mem_active.mp ha
  rcases P.short_pair hx (he.trans_lt P.gap).ne (ne_of_length he P.positive) with rfl|rfl
  · exact ht.not_gt (P.wide_third H hz h he)
  · exact ht.not_gt (P.rev.wide_third H hz h he)

theorem third_lower (H : Third X D s t) : 2*s-D < t := by
  by_contra! ht
  let V := active X D
  let B := rest X D
  have h : (heavy B V s).card ≤ (V \ active V s).card := by
    apply relation_bound (AtFan X D s)
    · intro z hz
      obtain ⟨w,hw,h⟩ := P.point_fan hz
      obtain ⟨p,q,r,v,Q⟩ := P.around hw
      exact ⟨w,mem_sdiff.mpr ⟨hw,Q.unavailable H ht (heavy_sub hz) h⟩,h⟩
    intro x hx y hy w hw h k
    obtain ⟨p,q,r,v,Q⟩ := P.around (mem_sdiff.mp hw).1
    exact Q.fan_unique (heavy_sub hx) (heavy_sub hy) h k
  have hi := active_matching P.positive (fun _ hx => P.one hx)
  have hc := two_between (W := rest X D) (fun _ hz => P.two_centers hz)
  have he := P.many
  rw [P.decomposition,empty_mult P.positive (fun _ hx _ hy => (P.odd.inside P.toTop hx hy).ne),
    between_comm] at he
  rw [card_sdiff_of_subset active_sub] at h
  have := card_rest X D
  unfold B V at h
  have hk : (active (active X D) s).card ≤ (active X D).card := card_le_card active_sub
  omega

theorem impossible : False := by
  obtain ⟨t,H⟩ := P.third_top
  have ht := P.third_lower H
  have hw := H.extra_low P.count.le (fun _ hx _ hy => (P.odd.width P.toTop hx hy).trans_lt ht)
  have hV := P.count
  have hf := active_matching P.positive (fun _ hx => P.one hx)
  have hj : (centers X D s).card ≤ (active X D).card := card_le_card centers_sub
  have hk : (active (active X D) s).card ≤ (active X D).card := card_le_card active_sub
  have hb := P.no_inner_budget (fun _ hx _ hy => (P.odd.inside P.toTop hx hy).ne)
  omega

end Pentagon
end
end

-- NoLoose
section
/-- Every two diameter edges have a diameter between their endpoints. -/
structure Near (X : Finset Pt) (D s : ℝ) : Prop extends Top X D s where
  connect : ∀ a ∈ X, ∀ b ∈ X, ∀ x ∈ X, ∀ y ∈ X, dist a b = D → dist x y = D →
    dist a x = D ∨ dist a y = D ∨ dist b x = D ∨ dist b y = D

variable {X : Finset Pt} {D s : ℝ} {a b c d e x y z : Pt}

theorem Top.loose_or_near (T : Top X D s) : (∃ a b c d, Loose X D s a b c d) ∨ Near X D s := by
  by_cases hn : Near X D s
  · exact Or.inr hn
  left
  by_contra! h
  apply hn
  refine ⟨T,?_⟩
  intro a ha b hb c hc d hd hab hcd
  by_contra! ht
  obtain ⟨u,v,w,k⟩ := ht
  have ac : a ≠ c := fun e => v (e.symm ▸ hcd)
  have ad : a ≠ d := fun e => u ((dist_comm _ _).trans (e.symm ▸ hcd))
  have bc : b ≠ c := fun e => k (e.symm ▸ hcd)
  have bd : b ≠ d := fun e => w ((dist_comm _ _).trans (e.symm ▸ hcd))
  exact h a b c d ⟨T,⟨ha,hb,hc,hd,hab,hcd,ac,ad,bc,bd⟩,T.cap _ ha _ hc u,
    T.cap _ ha _ hd v,T.cap _ hb _ hc w,T.cap _ hb _ hd k⟩

lemma Bad.common (B : Bad X D) (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (hab : a ≠ b) (hax : dist a x = D) (hay : dist a y = D)
    (hbx : dist b x = D) (hby : dist b y = D) : x = y :=
  Classical.byContradiction fun hn => B.no_four ha hb hx hy hab hn hax hay hbx hby

namespace Near
variable (N : Near X D s)
include N

lemma five_neighbor (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X) (he : e ∈ X)
    (hab : dist a b = D) (hbc : dist b c = D) (hcd : dist c d = D) (hde : dist d e = D)
    (hea : dist e a = D) (hx : x ∈ X) (hax : dist a x = D) : x = b ∨ x = e := by
  have ac : a ≠ c := by
    intro h
    exact N.no_triangle hc hd he hcd ((dist_comm _ _).trans (h ▸ hea)) hde
  have ad : a ≠ d := by
    intro h
    exact N.no_triangle hb hc hd hbc ((dist_comm _ _).trans (h ▸ hab)) hcd
  rcases N.connect _ ha _ hx _ hc _ hd hax hcd with h|h|h|h
  · exact (N.no_triangle hb ha hc ((dist_comm _ _).trans hab) hbc h).elim
  · exact (N.no_triangle he ha hd hea ((dist_comm _ _).trans hde) h).elim
  · exact Or.inl (N.common ha hc hx hb ac hax hab ((dist_comm _ _).trans h) ((dist_comm _ _).trans hbc))
  · exact Or.inr (N.common ha hd hx he ad hax ((dist_comm _ _).trans hea)
      ((dist_comm _ _).trans h) hde)

lemma no_five (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X) (he : e ∈ X)
    (hab : dist a b = D) (hbc : dist b c = D) (hcd : dist c d = D) (hde : dist d e = D)
    (hea : dist e a = D) : False := by
  let C := ({a,b,c,d,e} : Finset Pt)
  have all (u) (hu : u ∈ C) (x) (hx : x ∈ X) (hux : dist u x = D) : x ∈ C := by
    simp only [C,mem_insert,mem_singleton] at hu ⊢
    rcases hu with rfl|rfl|rfl|rfl|rfl
    · have := N.five_neighbor ha hb hc hd he hab hbc hcd hde hea hx hux
      tauto
    · have := N.five_neighbor hb hc hd he ha hbc hcd hde hea hab hx hux
      tauto
    · have := N.five_neighbor hc hd he ha hb hcd hde hea hab hbc hx hux
      tauto
    · have := N.five_neighbor hd he ha hb hc hde hea hab hbc hcd hx hux
      tauto
    · have := N.five_neighbor he ha hb hc hd hea hab hbc hcd hde hx hux
      tauto
  apply Pentagon.impossible (a := a) (b := b) (c := c) (d := d) (e := e)
    (X := X) (s := s) (D := D)
  refine ⟨N.toTop,ha,hb,hc,hd,he,hab,hbc,hcd,hde,hea,?_⟩
  intro x hx
  obtain ⟨hx,y,hy,hxy⟩ := mem_active.mp hx
  have h : x ∈ C := by
    have k (h : y ∈ C) := all _ h _ hx ((dist_comm _ _).trans hxy)
    rcases N.connect _ ha _ hb _ hx _ hy hab hxy with h|h|h|h
    · exact all a (by simp [C]) _ hx h
    · exact k (all a (by simp [C]) _ hy h)
    · exact all b (by simp [C]) _ hx h
    · exact k (all b (by simp [C]) _ hy h)
  simpa [C] using h

lemma path (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X) (he : e ∈ X)
    (hab : dist a b = D) (hbc : dist b c = D) (hcd : dist c d = D) (hde : dist d e = D)
    (hac : a ≠ c) (hbd : b ≠ d) (hce : c ≠ e) : False := by
  rcases N.connect _ ha _ hb _ hd _ he hab hde with h|h|h|h
  · exact hac (N.common hb hd ha hc hbd ((dist_comm _ _).trans hab) hbc
      ((dist_comm _ _).trans h) ((dist_comm _ _).trans hcd))
  · exact N.no_five ha hb hc hd he hab hbc hcd hde ((dist_comm _ _).trans h)
  · exact N.no_triangle hc hb hd ((dist_comm _ _).trans hbc) hcd h
  · exact hce (N.common hb hd hc he hbd hbc h ((dist_comm _ _).trans hcd) hde)

end Near
end

end

end Erdos132.First
