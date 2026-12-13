module

public import Erdos132.Finite.S08Hepta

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
-- JumpCount
section
def jumps (C : Finset Pt) (e : ℝ) (A B : Finset Pt) :=
  (A ×ˢ B).filter fun z => ∃ b q, Jump C e z.1 z.2 b q

@[simp] lemma mem_jumps : o ∈ jumps C e A B ↔
    o.1 ∈ A ∧ o.2 ∈ B ∧ ∃ b q, Jump C e o.1 o.2 b q := by simp [jumps,and_assoc]

lemma Jump.mem (J : Jump C e a p b q) (ha : a ∈ A) (hp : p ∈ B) :
    (a,p) ∈ jumps C e A B := mem_jumps.mpr ⟨ha,hp,b,q,J⟩

lemma jumps_fst : Set.InjOn (Prod.fst : Pt × Pt → Pt) ↑(jumps C e A B) := by
  rintro ⟨a,p⟩ ha ⟨x,y⟩ hx h
  change a=x at h
  subst x
  obtain ⟨_,_,_,_,J⟩ := mem_jumps.mp ha
  obtain ⟨_,_,_,_,F⟩ := mem_jumps.mp hx
  exact Prod.ext rfl (J.edge.unique F.edge)

lemma jumps_rev (C : Finset Pt) (e : ℝ) (A B : Finset Pt) :
    (jumps C e A B).card = (jumps C (-e) B A).card := by
  have h : (jumps C e A B).image Prod.swap = jumps C (-e) B A := by
    ext ⟨a,p⟩
    simp only [mem_image,mem_jumps]
    constructor
    · rintro ⟨⟨x,y⟩,⟨hx,hy,b,q,J⟩,h⟩
      change (y,x) = (a,p) at h
      cases h
      exact ⟨hy,hx,q,b,J.rev⟩
    rintro ⟨ha,hp,b,q,J⟩
    exact ⟨(p,a),⟨hp,ha,q,b,by simpa using J.rev⟩,rfl⟩
  rw [← h,card_image_of_injective _ Prod.swap_injective]

lemma jumps_split (C : Finset Pt) (e : ℝ) (A : Finset Pt) (h : Disjoint B E) :
    (jumps C e A (B ∪ E)).card = (jumps C e A B).card + (jumps C e A E).card := by
  have hu : jumps C e A (B ∪ E) = jumps C e A B ∪ jumps C e A E := by
    ext o
    simp only [mem_union,mem_jumps]
    rw [or_and_right, and_or_left]
  rw [hu,card_union_of_disjoint (disjoint_left.mpr (fun _ h₁ h₂ =>
    disjoint_left.mp h (mem_jumps.mp h₁).2.1 (mem_jumps.mp h₂).2.1))]

lemma jumps_starts (P : Paired C) (e : ℝ) (A : Finset Pt) :
    (jumps C e A C).image Prod.fst = A ∩ exposedSides C e := by
  ext a
  simp only [mem_image,mem_inter,mem_exposed]
  constructor
  · rintro ⟨o,ho,rfl⟩
    obtain ⟨ha,_,b,q,J⟩ := mem_jumps.mp ho
    exact ⟨ha,b,J.seam⟩
  rintro ⟨ha,b,S⟩
  obtain ⟨p,L⟩ := P.advance S.sign S.left
  obtain ⟨q,J⟩ := S.next_jump P L
  exact ⟨(a,p),J.mem ha L.right,rfl⟩

lemma jumps_count (P : Paired C) (e : ℝ) (A : Finset Pt) :
    (jumps C e A C).card = (A ∩ exposedSides C e).card := by
  rw [← jumps_starts P,card_image_of_injOn jumps_fst]

lemma jumps_total (P : Paired C) (e : ℝ) (h : Disjoint A B) (hu : A ∪ B = C) :
    (jumps C e A C).card + (jumps C e B C).card = (seams C e).card := by
  have hh : C ∩ exposedSides C e = exposedSides C e := by
    apply inter_eq_right.mpr
    intro x hx
    obtain ⟨b,S⟩ := mem_exposed.mp hx
    exact S.left
  rw [jumps_count P,jumps_count P,← card_union_of_disjoint (h.mono
    inter_subset_left inter_subset_left),← union_inter_distrib_right,hu,hh,exposed_size]
end

-- StepCount
section
def openSteps (X : Finset Pt) (D s e : ℝ) :=
  jumps (outer X D s) e (active X D) (active X D)

def borderSteps (X : Finset Pt) (D s e : ℝ) :=
  jumps (outer X D s) e (active X D) (innerEnds X D s)

def insideSteps (X : Finset Pt) (D s e : ℝ) :=
  jumps (outer X D s) e (innerEnds X D s) (innerEnds X D s)

lemma open_rev (X : Finset Pt) (D s e : ℝ) :
    (openSteps X D s e).card = (openSteps X D s (-e)).card := jumps_rev _ _ _ _

namespace Top
variable (T : Top X D s)
include T

lemma open_count (he : e^2 = 1) :
    (openSteps X D s e).card + (borderSteps X D s e).card = 2*components X D := by
  have h : active X D ∩ exposedSides (outer X D s) e = exposedSides (active X D) e := by
    ext a
    rw [mem_inter,mem_exposed,mem_exposed]
    constructor
    · rintro ⟨ha,b,S⟩
      exact ⟨b,(T.seam_outer ha).mp S⟩
    rintro ⟨b,S⟩
    exact ⟨S.left,b,(T.seam_outer S.left).mpr S⟩
  unfold openSteps borderSteps
  rw [← jumps_split _ _ _ (pin_disjoint X D s)]
  change (jumps (outer X D s) e (active X D) (outer X D s)).card = _
  rw [jumps_count T.outer_paired,h,exposed_size,T.component_count he]

lemma border_rev (he : e^2 = 1) :
    (borderSteps X D s e).card = (borderSteps X D s (-e)).card := by
  have k := T.open_count he
  rw [open_rev] at k
  have := T.open_count (sign_neg he)
  omega

lemma all_steps (he : e^2 = 1) :
    (insideSteps X D s e).card + (borderSteps X D s e).card +
      2*distMult (rest X D) s = 2*(innerEnds X D s).card := by
  have k := jumps_total T.outer_paired e (pin_disjoint X D s) rfl
  have h (A : Finset Pt) : (jumps (outer X D s) e A (outer X D s)).card =
      (jumps (outer X D s) e A (active X D)).card +
      (jumps (outer X D s) e A (innerEnds X D s)).card := jumps_split _ _ _ (pin_disjoint X D s)
  rw [h,h,jumps_rev _ e (innerEnds X D s) (active X D)] at k
  have l := T.open_count he
  have b := T.border_rev he
  have m := T.outer_count he
  rw [T.component_count he] at m
  unfold insideSteps borderSteps openSteps at *
  omega

lemma pin_partner (ha : a ∈ active X D) (B : Base (outer X D s) a b) :
    b ∈ active X D := ((T.base_outer ha).mp B).right

lemma outer_D (ha : a ∈ active X D) (B : Base (outer X D s) a b) :
    dist a b = D := T.base_pin ((T.base_outer ha).mp B)

lemma jump_cap (J : Jump (outer X D s) e a p b q) :
    dist b p ≤ s := T.cap _ (outer_X J.start.right) _ (outer_X J.finish.left) (fun h =>
  J.not_bp (T.bar_base T.outer_held outer_X J.start.right J.finish.left h))

end Top
end

-- Follow
section
namespace Top
variable (T : Top X D s)
include T

lemma follow_tip (ha : a ∈ active X D) (hx : x ∈ outer X D s) (h : dist a x = s)
    (B : Tip (outer X D s) e a b) (ht : Spin e a b x) :
    Step (outer X D s) e b x := by
  refine ⟨T.outer_held,B.sign,B.right,hx,ht.bc,?_⟩
  intro y hy hby hxy
  apply (T.outer_held.spin_or B.sign B.right hx hy ht.bc hby hxy).resolve_right
  intro hs
  have h₁ := (T.outer_held.spin B.right hy hx B.left hs ht.rot).rot.rot
  have h₂ := (T.outer_held.mid_spin B.right hy hx B.left hs ht.rot).rot.rot
  have hk := T.outer_D ha B.toBase
  have hl := T.cap _ (active_sub ha) _ (outer_X hy) (fun he =>
    h₁.skew (B.last (T.bar_base T.outer_held outer_X B.left hy he) hby.symm))
  have hd := hl.trans_lt T.gap
  rcases T.outer_mutual.incline_dir B.left B.right hy hx h₁ h₂
      ⟨b,B.right,hd.trans_eq hk.symm⟩ with hh|hh
  · exact hd.not_ge (hk.symm.trans_lt hh).le
  exact hl.not_gt (h.symm.trans_lt hh)

lemma follow_dir (ha : a ∈ active X D) (hx : x ∈ outer X D s) (h : dist a x = s)
    (F : Base (outer X D s) a u) (he : e^2=1) (ht : Spin e a u x) :
    ∃ b, Tip (outer X D s) e a b ∧ Step (outer X D s) e b x := by
  obtain ⟨b,B⟩ := T.outer_paired.tip he F.left
  have hb := T.outer_D ha B.toBase
  have hu := T.outer_D ha F
  have k : b ≠ x := fun h' => T.gap.ne (h.symm.trans (h' ▸ hb))
  refine ⟨b,B,T.follow_tip ha hx h B ((T.outer_held.spin_or he F.left B.right hx B.ne ht.ac k).resolve_right ?_)⟩
  intro hs
  have hd := h.trans_lt (T.gap.trans_eq hb.symm)
  rcases T.outer_mutual.incline_dir F.left F.right hx B.right ht hs ⟨b,B.right,hd⟩ with hk|hk
  · exact (h.trans_lt (T.gap.trans_eq hu.symm)).not_ge hk.le
  exact hd.not_ge hk.le

lemma follow (ha : a ∈ active X D) (hx : x ∈ outer X D s) (h : dist a x = s) :
    ∃ e b, Tip (outer X D s) e a b ∧ Step (outer X D s) e b x := by
  obtain ⟨u,F⟩ := T.outer_paired.pair (pin_outer ha)
  have hu := T.outer_D ha F
  have k : u ≠ x := fun h' => T.gap.ne (h.symm.trans (h' ▸ hu))
  rcases T.outer_held.spin_or (by norm_num : (1:ℝ)^2=1) F.left F.right hx F.ne
      (ne_of_length h T.positive) k with hs|hs
  · exact ⟨1,T.follow_dir ha hx h F (by norm_num) hs⟩
  exact ⟨-1,T.follow_dir ha hx h F (by norm_num) hs.rev⟩

end Top
end

-- FollowFan
section
lemma Paired.opposite (P : Paired C) (B : Base C a b) (L : Step C e b x)
    (K : Step C e a p) (F : Base C x q) (haq : a ≠ q) (hpq : p ≠ q) :
    Spin e x a p ∧ Spin e x p q := by
  have h := P.skip_base L B.flip
  have hbq : b ≠ q := by
    rintro rfl
    exact P.no_side L F.flip
  have h₁ := (B.flip.cross F L.sign h hbq haq).rot
  have h₂ := K.side F.right haq hpq
  have h₃ := P.held.spin B.left F.right B.right F.left h₁ h.rot.rot
  have h₄ := P.held.spin B.left K.right F.right F.left h₂ h₃
  exact ⟨h₄.rot.rot,(P.held.mid_spin B.left K.right F.right F.left h₂ h₃).rot.rot⟩

namespace Top
variable (T : Top X D s)
include T

lemma follow_fan (ha : a ∈ active X D) (h : dist a x = s)
    (B : Base (outer X D s) a b) (L : Step (outer X D s) e b x)
    (K : Step (outer X D s) e a p) (G : Base (outer X D s) b p) :
    FanEdge X D s b p a x := by
  have hb := T.pin_partner ha B
  have hp := T.pin_partner hb G
  have hab := T.outer_D ha B
  have hbp := T.outer_D hb G
  have hx := outer_X L.right
  refine ⟨active_sub hb,active_sub hp,active_sub ha,hx,hbp,(dist_comm _ _).trans hab,
    ?_,h,K.ne,L.ne.symm⟩
  by_contra hn
  have hl := T.cap _ (active_sub hp) _ hx hn
  obtain ⟨q,F⟩ := T.outer_paired.pair L.right
  have haq : a ≠ q := by
    rintro rfl
    exact T.gap.ne (h.symm.trans (T.outer_D ha F.flip))
  have hpq : p ≠ q := by
    rintro rfl
    exact hn (T.outer_D hp F.flip)
  obtain ⟨h₁,h₂⟩ := T.outer_paired.opposite B L K F haq hpq
  rw [dist_comm p x] at hl
  have h₃ : dist x q ≤ dist x p := by
    by_contra! ht
    rcases T.outer_mutual.incline_dir F.left B.left K.right F.right h₁ h₂
        ⟨q,F.right,ht⟩ with hh|hh
    · exact hl.not_gt (((dist_comm _ _).trans h).symm.trans_lt hh)
    exact ht.not_ge hh.le
  rcases mem_union.mp F.left with hv|hr
  · exact T.gap.not_ge ((T.outer_D hv F).symm.trans_le (h₃.trans hl))
  have hpx := (dist_comm p x).trans (hl.antisymm ((T.inner_mate hr F).2.symm.trans_le h₃))
  exact T.no_inner_fan (active_sub ha) (active_sub hb) (active_sub hp) K.ne hab hbp hr h hpx

lemma outer_cover (ha : a ∈ active X D) (hx : x ∈ outer X D s) (h : dist a x = s) :
    (∃ b p, FanEdge X D s b p a x) ∨
    ∃ e b q, Jump (outer X D s) e b x a q := by
  obtain ⟨e,b,B,L⟩ := T.follow ha hx h
  by_cases F : Tip (outer X D s) e b a
  · exact .inr ⟨e,b,Seam.next_jump ⟨F,B⟩ T.outer_paired L⟩
  obtain ⟨p,K⟩ := T.outer_paired.advance B.sign B.left
  exact .inl ⟨b,p,T.follow_fan ha h B.toBase L K (B.toBase.flip.after T.outer_paired K F)⟩

end Top
end

-- CrossCount
section
def crosses (X : Finset Pt) (D s e : ℝ) (B : Finset Pt) :=
  (links (active X D) B s).filter fun o => ∃ a q, Jump (outer X D s) e a o.2 o.1 q

@[simp] lemma mem_crosses : o ∈ crosses X D s e B ↔
    o.1 ∈ active X D ∧ o.2 ∈ B ∧ dist o.1 o.2 = s ∧ ∃ a q, Jump (outer X D s) e a o.2 o.1 q := by
  simp [crosses,and_assoc]

def markedSteps (C : Finset Pt) (e s : ℝ) (A B : Finset Pt) :=
  (jumps C e A B).filter fun o => ∃ b q, Jump C e o.1 o.2 b q ∧ dist b o.2 = s

lemma markedSteps_sub : markedSteps C e s A B ⊆ jumps C e A B := filter_subset _ _

lemma Top.cross_bound (T : Top X D s) (e : ℝ) (B : Finset Pt) :
    (crosses X D s e B).card ≤ (markedSteps (outer X D s) e s (active X D) B).card := by
  apply relation_bound (fun m n => m.2 = n.2 ∧ Tip (outer X D s) e n.1 m.1)
  · intro m hm
    obtain ⟨hb,hp,h,a,q,J⟩ := mem_crosses.mp hm
    exact ⟨(a,m.2),mem_filter.mpr ⟨J.mem (T.pin_partner hb J.start.toBase.flip) hp,
      m.1,q,J,h⟩,rfl,J.start⟩
  rintro m _ n _ k _ ⟨h,F⟩ ⟨l,G⟩
  exact Prod.ext (F.unique G) (h.trans l.symm)

lemma Top.cross_rev (_T : Top X D s) (h : o ∈ crosses X D s e (active X D)) :
    o.swap ∈ crosses X D s (-e) (active X D) := by
  obtain ⟨hb,hp,k,a,q,J⟩ := mem_crosses.mp h
  exact mem_crosses.mpr ⟨hp,hb,(dist_comm _ _).trans k,q,a,J.swap.rev⟩

lemma Top.cross_equal (T : Top X D s) (e : ℝ) :
    (crosses X D s e (active X D)).card = (crosses X D s (-e) (active X D)).card := by
  have hh (f : ℝ) : (crosses X D s f (active X D)).card ≤
      (crosses X D s (-f) (active X D)).card :=
    card_le_card_of_injOn Prod.swap (fun _ h => T.cross_rev h) Prod.swap_injective.injOn
  exact (hh e).antisymm (by simpa using hh (-e))

lemma Top.vr_cover (T : Top X D s) (he : e^2=1) :
    links (active X D) (innerEnds X D s) s ⊆
      crosses X D s e (innerEnds X D s) ∪ crosses X D s (-e) (innerEnds X D s) := by
  intro m hm
  obtain ⟨ha,hx,h⟩ := mem_links.mp hm
  rcases T.outer_cover ha (inner_outer hx) h with ⟨b,p,F⟩|⟨f,b,q,J⟩
  · exact (active_inner_out (mem_pin' F.hb F.hy F.by') hx).elim
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (J.edge.sign.trans he.symm) with rfl|rfl
  · exact mem_union_left _ (mem_crosses.mpr ⟨ha,hx,h,b,q,J⟩)
  exact mem_union_right _ (mem_crosses.mpr ⟨ha,hx,h,b,q,J⟩)

lemma Top.vr_count (T : Top X D s) (he : e^2=1) :
    betweenCount (active X D) (innerEnds X D s) s ≤ 2*(borderSteps X D s e).card := by
  rw [← links_card]
  have k := (card_le_card (T.vr_cover he)).trans (card_union_le _ _)
  have hh (f : ℝ) : (crosses X D s f (innerEnds X D s)).card ≤ (borderSteps X D s f).card :=
    (T.cross_bound _ _).trans (card_le_card markedSteps_sub)
  have h := hh (-e)
  rw [← T.border_rev he] at h
  have := hh e
  omega
end

-- HubCount
section
def hubs (X : Finset Pt) (D : ℝ) := heavy (active X D) X D

lemma hubs_pin : hubs X D ⊆ active X D := heavy_sub
lemma hubs_X : hubs X D ⊆ X := hubs_pin.trans active_sub

lemma hub_of (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hn : b ≠ c)
    (hab : dist a b = D) (hac : dist a c = D) : a ∈ hubs X D :=
  mem_heavy.mpr ⟨mem_pin ha hb hab,one_lt_card.mpr
    ⟨b,mem_shell.mpr ⟨hb,hab⟩,c,mem_shell.mpr ⟨hc,hac⟩,hn⟩⟩

lemma hub_pair (ha : a ∈ hubs X D) : ∃ b ∈ X, ∃ c ∈ X, b ≠ c ∧ dist a b = D ∧ dist a c = D := by
  obtain ⟨b,hb,c,hc,h⟩ := one_lt_card.mp (show 1 < (shell X a D).card from (mem_heavy.mp ha).2)
  exact ⟨b,shell_sub hb,c,shell_sub hc,h,(mem_shell.mp hb).2,(mem_shell.mp hc).2⟩

lemma FanEdge.hub (F : FanEdge X D s a b x y) : a ∈ hubs X D :=
  hub_of F.ha F.hb F.hx F.xb.symm F.ab F.ax

def fanLinks (X : Finset Pt) (D s : ℝ) :=
  (links (active X D) (active X D) s).filter fun m => ∃ a b, FanEdge X D s a b m.1 m.2

lemma Top.fanLinks_bound (T : Top X D s) :
    (fanLinks X D s).card ≤ 2*distMult (hubs X D) D := by
  rw [← links_twice _ T.pos]
  apply relation_bound (fun m n => FanEdge X D s n.1 n.2 m.1 m.2)
  · intro m hm
    obtain ⟨a,b,F⟩ := (mem_filter.mp hm).2
    exact ⟨(a,b),mem_links.mpr ⟨F.hub,F.swap.hub,F.ab⟩,F⟩
  intro m _ n _ z _ F G
  exact Prod.ext (F.unique T G).1 (F.unique T G).2

lemma Top.vv_cover (T : Top X D s) (he : e^2=1) :
    links (active X D) (active X D) s ⊆
      fanLinks X D s ∪ (crosses X D s e (active X D) ∪ crosses X D s (-e) (active X D)) := by
  intro m hm
  obtain ⟨ha,hx,h⟩ := mem_links.mp hm
  rcases T.outer_cover ha (pin_outer hx) h with k|⟨f,b,q,J⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨hm,k⟩)
  apply mem_union_right
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (J.edge.sign.trans he.symm) with rfl|rfl
  · exact mem_union_left _ (mem_crosses.mpr ⟨ha,hx,h,b,q,J⟩)
  exact mem_union_right _ (mem_crosses.mpr ⟨ha,hx,h,b,q,J⟩)

lemma Top.vv_count (T : Top X D s) (he : e^2=1) :
    distMult (active X D) s ≤ distMult (hubs X D) D + (crosses X D s e (active X D)).card := by
  have h := (card_le_card (T.vv_cover he)).trans (card_union_le _ _)
  rw [links_twice _ T.positive] at h
  have := card_union_le (crosses X D s e (active X D)) (crosses X D s (-e) (active X D))
  have := T.cross_equal e
  have := T.fanLinks_bound
  omega

lemma Top.vv_limit (T : Top X D s) (he : e^2=1) :
    distMult (active X D) s ≤ distMult (hubs X D) D + (openSteps X D s e).card :=
  (T.vv_count he).trans (Nat.add_le_add_left
    ((T.cross_bound _ _).trans (card_le_card markedSteps_sub)) _)
end

-- EndCount
section
def tipsD (X : Finset Pt) (D : ℝ) := active X D \ hubs X D

def isolatedD (X : Finset Pt) (D : ℝ) := distMult (tipsD X D) D

lemma tipsD_sub : tipsD X D ⊆ active X D := sdiff_subset

lemma shell_active (ha : a ∈ X) : shell (active X D) a D = shell X a D := by
  ext b
  rw [mem_shell,mem_shell]
  exact ⟨fun h => ⟨active_sub h.1,h.2⟩,fun h => ⟨mem_pin' ha h.1 h.2,h.2⟩⟩

lemma tipsD_one (ha : a ∈ tipsD X D) : (shell X a D).card = 1 := by
  obtain ⟨hv,hh⟩ := mem_sdiff.mp ha
  obtain ⟨_,b,hb,h⟩ := mem_active.mp hv
  have hp := card_pos.mpr (show (shell X a D).Nonempty from ⟨b,mem_shell.mpr ⟨hb,h⟩⟩)
  have hl : ¬ 2 ≤ (shell X a D).card := fun h => hh (mem_heavy.mpr ⟨hv,h⟩)
  omega

lemma tipsD_unique (ha : a ∈ tipsD X D) (hb : b ∈ X) (hc : c ∈ X)
    (hab : dist a b = D) (hac : dist a c = D) : b = c := by
  by_contra h
  exact (mem_sdiff.mp ha).2 (hub_of (active_sub (tipsD_sub ha)) hb hc h hab hac)

lemma tipsD_count (X : Finset Pt) (D : ℝ) :
    betweenCount (tipsD X D) (active X D) D = (tipsD X D).card := by
  calc
    _ = ∑ _ ∈ tipsD X D, 1 := sum_congr rfl (fun a ha => by
      rw [shell_active (active_sub (tipsD_sub ha)),tipsD_one ha])
    _ = _ := by simp

lemma Bad.positive_components (G : Bad X D) : 0 < components X D := by
  have h := G.forest.strict G.pos active_sub (card_pos.mp (lt_of_lt_of_le (by decide) G.endpoints))
  rw [active_eq] at h
  exact Nat.sub_pos_of_lt h

lemma Bad.component_edges (G : Bad X D) : components X D + distMult X D = (active X D).card := by
  have h := G.positive_components
  unfold components at *
  omega

lemma Bad.ends_count (G : Bad X D) :
    2*isolatedD X D + betweenCount (hubs X D) (tipsD X D) D = (tipsD X D).card := by
  have h := between_sum (active X D) (tipsD X D) (hubs X D) D hubs_pin
  rw [between_comm (active X D),tipsD_count] at h
  exact (congrArg (· + betweenCount (hubs X D) (tipsD X D) D)
    (between_self (tipsD X D) G.pos).symm).trans h.symm

lemma Bad.hub_edges (G : Bad X D) :
    distMult (hubs X D) D + components X D = (hubs X D).card + isolatedD X D := by
  have h := split_mult (V:=hubs X D) hubs_pin G.pos
  rw [active_eq] at h
  have k := G.ends_count
  have l : (tipsD X D).card + (hubs X D).card = (active X D).card :=
    card_sdiff_add_card_eq_card hubs_pin
  have := G.component_edges
  unfold isolatedD tipsD at *
  omega

lemma Bad.hub_bound (G : Bad X D) : 2*components X D + (hubs X D).card ≤ (active X D).card := by
  have h : 2*(hubs X D).card ≤ betweenCount (hubs X D) (active X D) D := by
    have hh : (∑ _ ∈ hubs X D, 2) ≤ betweenCount (hubs X D) (active X D) D :=
      sum_le_sum (fun a ha => by rw [shell_active (hubs_X ha)];exact (mem_heavy.mp ha).2)
    simpa [mul_comm] using hh
  have k := between_sum (active X D) (active X D) (hubs X D) D hubs_pin
  rw [between_self _ G.pos,active_eq] at k
  have l : (tipsD X D).card + (hubs X D).card = (active X D).card :=
    card_sdiff_add_card_eq_card hubs_pin
  have m := tipsD_count X D
  have := G.component_edges
  unfold tipsD at *
  omega

lemma Bad.isolated_bound (G : Bad X D) : isolatedD X D ≤ components X D := by
  have h := G.hub_edges
  have k := mult_bound G.pos (X:=hubs X D)
    (fun _ ha _ hb => G.bound _ (hubs_X ha) _ (hubs_X hb))
  have := card_le_card (show active (hubs X D) D ⊆ hubs X D from active_sub)
  omega

lemma Bad.isolated_lt (G : Bad X D) (h : (hubs X D).Nonempty) : isolatedD X D < components X D := by
  have := G.forest.strict G.pos hubs_X h
  have := G.hub_edges
  omega
end

-- FixedCorner
section
/-- A common contact of two distinct diameter partners of a. -/
structure FixedCorner (X : Finset Pt) (D s : ℝ) (a b c z : Pt) : Prop extends Top X D s where
  xa : a ∈ X
  xb : b ∈ X
  xc : c ∈ X
  ne : b ≠ c
  ab : dist a b = D
  ac : dist a c = D
  hz : z ∈ rest X D
  zb : dist z b = s
  zc : dist z c = s

def fixedHubs (X : Finset Pt) (D s : ℝ) :=
  (hubs X D).filter fun a => ∃ b c z, FixedCorner X D s a b c z

lemma fixed_sub : fixedHubs X D s ⊆ hubs X D := filter_subset _ _

namespace FixedCorner
variable (F : FixedCorner X D s a b c z)
include F

lemma swap : FixedCorner X D s a c b z := ⟨F.toTop,F.xa,F.xc,F.xb,F.ne.symm,F.ac,F.ab,F.hz,F.zc,F.zb⟩
lemma hub : a ∈ hubs X D := hub_of F.xa F.xb F.xc F.ne F.ab F.ac
lemma marked : a ∈ fixedHubs X D s := mem_filter.mpr ⟨F.hub,b,c,z,F⟩
lemma va : a ∈ active X D := hubs_pin F.hub
lemma vb : b ∈ active X D := mem_pin' F.xa F.xb F.ab
lemma vc : c ∈ active X D := F.swap.vb
lemma xz : z ∈ X := rest_sub F.hz
lemma az : a ≠ z := active_ne_rest F.va F.hz
lemma wz : z ∈ rim X D s := mem_rim.mpr ⟨F.hz,mem_pin F.xz F.xb F.zb⟩
lemma yz : z ∈ singleEnd X D s := mem_sdiff.mpr ⟨F.wz,fun h =>
  F.no_inner_fan F.xb F.xa F.xc F.ne ((dist_comm _ _).trans F.ab) F.ac h
    ((dist_comm _ _).trans F.zb) ((dist_comm _ _).trans F.zc)⟩
lemma cap_bc : dist b c ≤ s := F.cap _ F.xb _ F.xc (F.no_triangle F.xa F.xb F.xc F.ab F.ac)
lemma thin : Thin D s (dist a z) :=
  ⟨F.positive,F.gap,dist_pos.mpr F.az,corner_gap F.positive F.gap F.ne F.az F.ab F.ac F.zb F.zc
    F.cap_bc ((dist_comm _ _).trans_le (F.rest_limit F.hz F.xa))⟩

lemma center : b ∈ centers X D s := mem_linked.mpr ⟨F.vb,z,F.wz,(dist_comm _ _).trans F.zb⟩
lemma visible_b : b ∈ visible X a D := F.visible_contact F.xa F.center F.ab
lemma both : visible X a D = {b,c} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset_iff.mpr ⟨F.visible_b,singleton_subset_iff.mpr F.swap.visible_b⟩
  rw [card_pair F.ne]
  exact F.fan_limit _

lemma full : fullFan X D s z a := by
  have h : ({b,c} : Finset Pt) ⊆ shell (centers X D s) z s :=
    insert_subset_iff.mpr ⟨mem_shell.mpr ⟨F.center,F.zb⟩,
      singleton_subset_iff.mpr (mem_shell.mpr ⟨F.swap.center,F.zc⟩)⟩
  have hh := eq_of_subset_of_card_le h
    ((erase_shell_le centers_sub _).trans ((F.rest_two F.hz).trans_eq (card_pair F.ne).symm))
  exact ⟨hh ▸ card_pair F.ne,hh.symm.trans F.both.symm⟩

lemma unique (K : FixedCorner X D s a p q w) : z = w := F.full_unique F.hz K.hz F.full K.full

lemma away (hy : y ∈ X) (hay : dist a y ≤ s) : dist z y < s := by
  apply lt_of_le_of_ne (F.rest_limit F.hz hy)
  intro he
  have hh : y ∈ active X D := by
    by_contra hn
    exact (mem_sdiff.mp F.yz).2 (mem_pin F.hz (mem_rest.mpr ⟨hy,hn⟩) he)
  have hc : y ∈ centers X D s := mem_linked.mpr ⟨hh,z,F.wz,(dist_comm _ _).trans he⟩
  have hi : y ∈ shell (centers X D s) z s := mem_shell.mpr ⟨hc,he⟩
  rw [F.full.2] at hi
  exact F.gap.not_ge (((mem_shell.mp (visible_sub hi)).2).symm.trans_le hay)

end FixedCorner
end

-- CornerCount
section
def openCorners (X : Finset Pt) (D s e : ℝ) :=
  (openSteps X D s e).filter fun m => ∃ z ∈ singleEnd X D s, JoinS X D s e z m.1 m.2

lemma openCorners_sub : openCorners X D s e ⊆ openSteps X D s e := filter_subset _ _

def cornersY (X : Finset Pt) (D s : ℝ) := heavy (singleEnd X D s) (active X D) s

def fixedY (X : Finset Pt) (D s : ℝ) :=
  (cornersY X D s).filter fun z => ∃ a b c, FixedCorner X D s a b c z

lemma fixedY_sub : fixedY X D s ⊆ cornersY X D s := filter_subset _ _

lemma fixedY_bound (X : Finset Pt) (D s : ℝ) :
    (fixedY X D s).card ≤ (fixedHubs X D s).card := by
  apply relation_bound (fun z a => ∃ b c, FixedCorner X D s a b c z)
  · intro z hz
    obtain ⟨a,b,c,F⟩ := (mem_filter.mp hz).2
    exact ⟨a,F.marked,b,c,F⟩
  rintro _ _ _ _ _ _ ⟨_,_,F⟩ ⟨_,_,K⟩
  exact F.unique K

lemma JoinS.corners (J : JoinS X D s e z a b) (hz : z ∈ singleEnd X D s) : z ∈ cornersY X D s :=
  mem_heavy.mpr ⟨hz,one_lt_card.mpr ⟨a,mem_shell.mpr ⟨J.va,J.za⟩,b,mem_shell.mpr ⟨J.vb,J.zb⟩,J.ne⟩⟩

lemma JoinS.fixed (J : JoinS X D s e z a b) (P : Base (active X D) p a)
    (Q : Base (active X D) p b) : FixedCorner X D s p a b z :=
  ⟨J.toTop,active_sub P.left,J.ha,J.hb,J.ne,J.base_pin P,J.base_pin Q,J.hz,J.za,J.zb⟩

lemma JoinS.open_corner (J : JoinS X D s e z a b) (hz : z ∈ singleEnd X D s)
    (hn : z ∉ fixedY X D s) : (a,b) ∈ openCorners X D s e := by
  have h : ¬ ∃ p, Base (active X D) p a ∧ Base (active X D) p b := by
    rintro ⟨p,P,Q⟩
    exact hn (mem_filter.mpr ⟨J.corners hz,p,a,b,J.fixed P Q⟩)
  have L := (J.outer_or_fan hz).resolve_left h
  rcases J.outer_paired.shared L with ⟨p,P,Q⟩|⟨p,q,F⟩
  · exact (h ⟨p,((J.base_outer J.va).mp P.toBase).flip,
      ((J.base_outer J.vb).mp Q.toBase).flip⟩).elim
  exact mem_filter.mpr ⟨F.mem J.va J.vb,z,hz,J⟩

lemma Top.choose_join (T : Top X D s) (hz : z ∈ cornersY X D s) (he : e^2=1) :
    ∃ a b, JoinS X D s e z a b := by
  obtain ⟨hz,h⟩ := mem_heavy.mp hz
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp
    (show 1 < (shell (active X D) z s).card from h)
  obtain ⟨f,J⟩ := T.join_s (rim_sub (single_sub hz)) (shell_sub ha) (shell_sub hb)
    hn (mem_shell.mp ha).2 (mem_shell.mp hb).2
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (he.trans J.sign.symm) with rfl|rfl
  · exact ⟨a,b,J⟩
  exact ⟨b,a,J.rev⟩

lemma Top.cornersY_count (T : Top X D s) (he : e^2=1) :
    (cornersY X D s).card ≤ (fixedHubs X D s).card + (openCorners X D s e).card := by
  have h : (cornersY X D s \ fixedY X D s).card ≤ (openCorners X D s e).card := by
    apply relation_bound (fun z m => JoinS X D s e z m.1 m.2)
    · intro z hz
      obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
      obtain ⟨a,b,J⟩ := T.choose_join hz he
      exact ⟨(a,b),J.open_corner (heavy_sub hz) hn,J⟩
    intro a _ b _ o _ J K
    exact J.uniq K
  have k : (cornersY X D s \ fixedY X D s).card + (fixedY X D s).card =
      (cornersY X D s).card := card_sdiff_add_card_eq_card fixedY_sub
  have := fixedY_bound X D s
  omega
end

-- ForestCount
section
def missVV (X : Finset Pt) (D s e : ℝ) :=
  distMult (hubs X D) D + (openSteps X D s e).card - distMult (active X D) s

def missVR (X : Finset Pt) (D s e : ℝ) :=
  2*(borderSteps X D s e).card - betweenCount (active X D) (innerEnds X D s) s

def missV (X : Finset Pt) (D s : ℝ) :=
  2*(active X D).card - betweenCount (active X D) (outer X D s) s

def extrasD (X : Finset Pt) (D : ℝ) :=
  (active X D).card - (2*components X D + (hubs X D).card)

lemma point_sum (X : Finset Pt) (D s : ℝ) :
    X.card = (active X D).card + (innerEnds X D s).card + (singleEnd X D s).card +
      (unused X D s).card := by
  have := card_rest X D
  have := card_le_card (show rim X D s ⊆ rest X D from rim_sub)
  have := card_le_card (show innerEnds X D s ⊆ rim X D s from inner_sub)
  unfold singleEnd unused
  rw [card_sdiff_of_subset inner_sub,card_sdiff_of_subset rim_sub]
  omega

lemma outer_between (X : Finset Pt) (D s r : ℝ) :
    betweenCount (active X D) (outer X D s) r = betweenCount (active X D) (active X D) r +
      betweenCount (active X D) (innerEnds X D s) r := by
  unfold betweenCount
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  unfold shell outer
  rw [filter_union,card_union_of_disjoint ((pin_disjoint X D s).mono
    (filter_subset _ _) (filter_subset _ _))]

namespace Top
variable (T : Top X D s)
include T

lemma outer_sum :
    2*distMult (active X D) s + betweenCount (active X D) (innerEnds X D s) s +
      missV X D s = 2*(active X D).card := by
  have h := bound_between (fun _ ha => T.outer_s ha)
  unfold missV
  rw [← between_self _ T.positive,← outer_between]
  omega

lemma split_outer :
    distMult X s = distMult (active X D) s + distMult (rest X D) s +
      (betweenCount (singleEnd X D s) (active X D) s + betweenCount (active X D) (innerEnds X D s) s) := by
  have h := between_restrict (active X D) (rim X D s) s
  rw [T.split_s,show centers X D s = linked (active X D) (rim X D s) s from rfl,← h,
    between_comm,between_sum _ _ _ s inner_sub,between_comm (innerEnds X D s)]
  rfl

lemma count_outer (he : e^2=1) :
    distMult X s ≤ distMult (active X D) s + distMult (rest X D) s +
      betweenCount (active X D) (innerEnds X D s) s + (singleEnd X D s).card +
        (fixedHubs X D s).card + (openCorners X D s e).card := by
  have h : betweenCount (singleEnd X D s) (active X D) s ≤
      (singleEnd X D s).card + (cornersY X D s).card :=
    two_between (fun _ hz => T.rest_two (rim_sub (single_sub hz)))
  have := T.cornersY_count he
  rw [T.split_outer]
  omega

lemma raw_s (he : e^2=1) :
    2*distMult X s + 2*(unused X D s).card + missV X D s + missVR X D s e +
      (insideSteps X D s e).card + (openSteps X D s e).card ≤
      2*X.card + 2*components X D + 2*(fixedHubs X D s).card + 2*(openCorners X D s e).card := by
  have := T.outer_sum
  have := T.count_outer he
  have := T.all_steps he
  have := T.open_count he
  have := point_sum X D s
  have := T.vr_count he
  unfold missVR
  omega

lemma refined_s (he : e^2=1) :
    2*distMult X s + 2*(unused X D s).card + 2*extrasD X D + 2*missVV X D s e +
      2*missVR X D s e + (insideSteps X D s e).card + (openSteps X D s e).card ≤
      2*X.card + 2*isolatedD X D + 2*(fixedHubs X D s).card + 2*(openCorners X D s e).card := by
  have := T.count_outer he
  have := T.all_steps he
  have := T.open_count he
  have := point_sum X D s
  have := T.vr_count he
  have := T.vv_limit he
  have := T.hub_edges
  have := T.hub_bound
  unfold missVR missVV extrasD
  omega

end Top
end

-- CornerVacant
section
namespace FixedCorner
variable (F : FixedCorner X D s a b c z)
include F

lemma same (hy : y ∈ outer X D s) (hay : dist a y = s) :
    0 < turn a b y * turn a c y := by
  have hv : a ∈ outer X D s := pin_outer F.va
  have hb : b ∈ outer X D s := pin_outer F.vb
  have hc : c ∈ outer X D s := pin_outer F.vc
  have hy' := ne_of_length hay F.positive
  have hi := F.outer_held.general hv hb hy (ne_of_length F.ab F.pos) hy'
    (by rintro rfl; exact F.gap.ne (hay.symm.trans F.ab))
  obtain ⟨e,he,h⟩ := dir_of_ne hi
  have k : Spin e a c y := by
    apply (F.outer_held.spin_or he hv hc hy (ne_of_length F.ac F.pos) hy'
      (by rintro rfl;exact F.gap.ne (hay.symm.trans F.ac))).resolve_right
    intro hh
    have j := F.outer_mutual.incline_dir hv hb hy hc h hh
      ⟨b,hb,hay.trans_lt (F.gap.trans_eq F.ab.symm)⟩
    rw [F.ab,F.ac,hay] at j
    exact F.gap.not_ge (j.elim le_of_lt le_of_lt)
  have hh := mul_pos h (show 0 < e*turn a c y from k)
  rwa [mul_mul_mul_comm,← sq,he,one_mul] at hh

lemma dot_bound (hy : y ∈ outer X D s) (hay : dist a y = s) :
    D*along a z y < s*along a z b := by
  have hp := F.same hy hay
  have hza := F.az
  obtain ⟨hu,hv⟩ := diam_side F.ne hza F.ab F.ac F.zb F.zc
  have hd := coord_cross a z b y
  have hd' := coord_cross a z c y
  rw [← hu,← neg_eq_iff_eq_neg.mpr hv] at hd'
  have h₃ : (turn a z b*along a z y)^2 < (along a z b*turn a z y)^2 := by
    have hk := mul_pos (mul_pos (sq_pos_of_pos (dist_pos.mpr hza))
      (sq_pos_of_pos (dist_pos.mpr hza))) hp
    rw [mul_mul_mul_comm,← hd,← hd'] at hk
    linarith only [hk]
  have hx := coords a z b
  have ht := coords a z y
  rw [F.ab] at hx
  rw [hay] at ht
  have hk : (D*along a z y)^2 < (s*along a z b)^2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (dist a z))
    linarith only [h₃,congrArg (fun w => along a z y^2*w) hx,
      congrArg (fun w => along a z b^2*w) ht]
  have hh := along_eq a z b
  rw [F.ab,F.zb] at hh
  have hl : 0 ≤ along a z b := by
    linarith only [hh,sq_nonneg (dist a z),(sq_lt_sq₀ F.positive.le F.pos.le).mpr F.gap]
  exact lt_of_not_ge fun h =>
    hk.not_ge ((sq_le_sq₀ (mul_nonneg F.positive.le hl) ((mul_nonneg F.positive.le hl).trans h)).mpr h)

lemma wide (hy : y ∈ outer X D s) (hay : dist a y = s) :
    2*s-D < dist z y := by
  have hx := along_eq a z b
  have ht := along_eq a z y
  rw [F.ab,F.zb] at hx
  rw [hay] at ht
  have hp := (sq_le_sq₀ (sub_nonneg.mpr F.gap.le) dist_nonneg).mpr (show D-s ≤ dist a z by linarith only [F.ab,F.zb,dist_triangle a z b])
  by_contra! hh
  linarith only [congrArg (fun u => s*u) hx,congrArg (fun u => D*u) ht,F.dot_bound hy hay,
    mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr F.gap.le),
    mul_le_mul_of_nonneg_left (sq_cap hh) F.pos.le]

lemma top_third (H : Third X D s t) (hy : y ∈ outer X D s) (hay : dist a y = s) :
    2*s-D < t := (F.wide hy hay).trans_le (H.cap_t F.xz (outer_X hy) (F.away (outer_X hy) hay.le))

end FixedCorner

structure LowThird (X : Finset Pt) (D s t : ℝ) : Prop extends Third X D s t where
  low : t < 2*s-D

lemma LowThird.vacant (G : LowThird X D s t) (ha : a ∈ fixedHubs X D s) :
    shell (outer X D s) a s = ∅ := by
  obtain ⟨b,c,z,F⟩ := (mem_filter.mp ha).2
  exact eq_empty_iff_forall_notMem.mpr (fun _ hy =>
    G.low.asymm (F.top_third G.toThird (shell_sub hy) (mem_shell.mp hy).2))

lemma LowThird.fixed_loss (G : LowThird X D s t) :
    2*(fixedHubs X D s).card ≤ missV X D s := by
  have h : fixedHubs X D s ⊆ active X D := fixed_sub.trans hubs_pin
  have k : betweenCount (fixedHubs X D s) (outer X D s) s = 0 :=
    sum_eq_zero (fun _ ha => by rw [G.vacant ha,card_empty])
  have hh := between_sum _ (outer X D s) _ s h
  rw [k] at hh
  have hl := bound_between (A:=active X D \ fixedHubs X D s)
    (fun _ ha => G.outer_s (mem_sdiff.mp ha).1)
  rw [card_sdiff_of_subset h] at hl
  have := card_le_card h
  unfold missV
  omega
end

-- CornerTurn
section
lemma spin_closer (hb : Spin e a p b) (hz : Spin e a p z)
    (h : 0 ≤ along a p z)
    (hl : dist a b * along a p z < dist a z * along a p b) :
    Spin e a b z := by
  have h₀ : 0 ≤ dist a b * along a p z := mul_nonneg dist_nonneg h
  have h₁ := (sq_lt_sq₀ h₀ (h₀.trans hl.le)).mpr hl
  have hh : (turn a p b*along a p z)^2 < (turn a p z*along a p b)^2 := by
    linarith only [mul_lt_mul_of_pos_left h₁ (sq_pos_of_pos (dist_pos.mpr hz.ab)),
      congrArg (fun u => along a p z^2*u) (coords a p b),congrArg (fun u =>
        along a p b^2*u) (coords a p z)]
  have hp : 0 ≤ e*turn a p b*along a p z := mul_nonneg (le_of_lt hb) h
  have hp' : 0 ≤ e*turn a p z*along a p b := mul_nonneg (le_of_lt hz)
    (pos_of_mul_pos_right (h₀.trans_lt hl) dist_nonneg).le
  have hu : e*turn a p b*along a p z < e*turn a p z*along a p b := by
    apply (sq_lt_sq₀ hp hp').mp
    rw [mul_assoc,mul_assoc e,mul_pow,mul_pow e]
    exact mul_lt_mul_of_pos_left hh (sq_pos_of_ne_zero (left_ne_zero_of_mul (show 0 < e*turn a p z from hz).ne'))
  unfold Spin
  apply pos_of_mul_pos_right _ (sq_nonneg (dist a p))
  linarith only [hu,congrArg (fun w => e*w) (coord_cross a p b z)]

lemma cross_slope (hs : 0 < s) (h : s < D) (ha : dist a p ≤ s) (hb : dist p b ≤ s)
    (hd : dist a b = D) (hza : dist z a = s) (hzp : dist z p = s) :
    0 ≤ along a p z ∧ dist a b * along a p z < dist a z * along a p b := by
  have hz := along_eq a p z
  have hk := along_eq a p b
  rw [dist_comm a z,dist_comm p z,hza,hzp] at hz
  rw [hd] at hk
  rw [dist_comm a z,hza,hd]
  constructor
  · linarith only [hz,sq_nonneg (dist a p)]
  linarith only [mul_le_mul_of_nonneg_left (sq_cap ha) (sub_nonneg.mpr h.le),
    mul_le_mul_of_nonneg_left (sq_cap hb) hs.le,congrArg (fun w => s*w) hk,
    congrArg (fun w => D*w) hz,mul_pos (mul_pos hs (hs.trans h)) (sub_pos.mpr h)]

lemma JoinS.side (H : JoinS X D s e z a p) (J : Jump (outer X D s) e a p b q) :
    Spin e a b z := by
  have h := cross_slope H.positive H.gap H.limit ((dist_comm p b).trans_le (H.jump_cap J))
    (H.outer_D H.va J.start.toBase) H.za H.zb
  exact spin_closer J.front H.front.rot h.1 h.2

lemma backward_coords (a b w : Pt) :
    along a b w + along b a w = dist a b^2 := by
  simp only [along,inner_pt,dist_sq_pt,PiLp.sub_apply]
  ring

lemma toward_lower (hd : 0 < D) (_hs : 0 < s) (h : s < D)
    (hab : dist a b = D) (haz : dist a z = s) (hbw : dist b w = s)
    (ht : turn a b z*turn a b w ≤ 0) : 2*s-D ≤ dist z w := by
  have ha := along_upper a b z
  have hb := along_upper b a w
  rw [hab,haz] at ha
  rw [dist_comm b a,hab,hbw] at hb
  have h₁ := coord_dot a b z w
  have h₂ := along_eq a z w
  have h₃ := along_eq b a w
  have h₄ := backward_coords a b w
  rw [hab] at h₁ h₄
  rw [haz] at h₂
  rw [dist_comm b a,hab,hbw] at h₃
  have hh : (2*s-D)^2 ≤ dist z w^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
    linarith only [congrArg (fun u => D^2*u) h₂,congrArg (fun u => D^2*u) h₃,h₁,ht,
      congrArg (fun u => along a b z*u) h₄,
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
      mul_nonneg (mul_pos hd (sub_pos.mpr h)).le (sub_nonneg.mpr ha),
      mul_nonneg (mul_pos hd (sub_pos.mpr h)).le (sub_nonneg.mpr hb)]
  exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp (by rwa [sq_abs]))
end

-- LowCount
section
lemma Third.single_le (H : Third X D s t) (hz : z ∈ singleEnd X D s) (hw : w ∈ rest X D) :
    dist z w ≤ t := H.cap_t (rim_subset (single_sub hz)) (rest_sub hw)
  (lt_of_le_of_ne (H.rest_limit (rim_sub (single_sub hz)) (rest_sub hw))
    (fun h => (mem_sdiff.mp hz).2 (mem_pin (rim_sub (single_sub hz)) hw h)))

lemma Jump.unique (J : Jump C e a p b q) (K : Jump C e a p c d) : b = c ∧ q = d :=
  ⟨J.start.unique K.start,J.finish.unique K.finish⟩

lemma Jump.opposite (J : Jump (outer X D s) e a p b q) (Z : JoinS X D s e z a p)
    (W : JoinS X D s e w b q) : 2*s-D ≤ dist z w := by
  have h : 0 < e*turn a b z := Z.side J
  have k : 0 < e*turn b a w := W.side J.swap
  have hh := mul_pos h k
  rw [mul_mul_mul_comm,← sq,J.edge.sign,one_mul,turn_rev b a,mul_neg,neg_pos] at hh
  exact toward_lower Z.pos Z.positive Z.gap (Z.outer_D Z.va J.start.toBase)
    ((dist_comm _ _).trans Z.za) ((dist_comm _ _).trans W.za) hh.le

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma one_corner (J : Jump (outer X D s) e a p b q) (h : (a,p) ∈ openCorners X D s e) :
    (b,q) ∉ openCorners X D s e := by
  intro k
  obtain ⟨z,hz,Z⟩ := (mem_filter.mp h).2
  obtain ⟨w,_,W⟩ := (mem_filter.mp k).2
  exact G.low.not_ge ((J.opposite Z W).trans (G.single_le hz W.hz))

lemma corner_limit (e : ℝ) :
    2*(openCorners X D s e).card ≤ (openSteps X D s e).card := by
  have h : (openCorners X D s e).card ≤ (openSteps X D s e \ openCorners X D s e).card := by
    apply relation_bound (fun m n => Jump (outer X D s) e m.1 m.2 n.1 n.2)
    · rintro ⟨a,p⟩ hm
      obtain ⟨ha,hp,b,q,J⟩ := mem_jumps.mp (openCorners_sub hm)
      exact ⟨(b,q),mem_sdiff.mpr ⟨J.swap.mem (G.pin_partner ha J.start.toBase)
        (G.pin_partner hp J.finish.toBase),G.one_corner J hm⟩,J⟩
    intro m _ n _ o _ J K
    exact Prod.ext (J.swap.unique K.swap).1 (J.swap.unique K.swap).2
  have k : (openSteps X D s e \ openCorners X D s e).card + (openCorners X D s e).card =
      (openSteps X D s e).card := card_sdiff_add_card_eq_card openCorners_sub
  omega

lemma loss :
    2*distMult X s + 2*(unused X D s).card + missV X D s ≤
      2*X.card + 2*components X D + 2*(fixedHubs X D s).card := by
  have := G.raw_s (by norm_num : (1:ℝ)^2=1)
  have := G.corner_limit 1
  omega

lemma unused_lt : (unused X D s).card < components X D := by
  have := G.loss
  have := G.fixed_loss
  have := G.many
  omega

lemma savings (he : e^2=1) :
    distMult X s + (unused X D s).card + extrasD X D + missVV X D s e + missVR X D s e ≤
      X.card + isolatedD X D + (fixedHubs X D s).card := by
  have := G.refined_s he
  have := G.corner_limit e
  omega

end LowThird
end

-- LowSmall
section
structure LowSmall (X : Finset Pt) (D s t l : ℝ) : Prop extends LowThird X D s t where
  M : Minimal X l
  L : Thin D s l

namespace LowSmall
variable (G : LowSmall X D s t l)
include G

lemma smallGap : SmallGap X D s l := ⟨G.toTop,G.M,G.L.small⟩

lemma third_gap : t+l < D := by linarith only [G.low,G.L.fraction,G.gap]
lemma short : 2*l < s := by
  have h : 7*D < 10*s := by nlinarith only [G.pos,G.positive,G.strong_ratio]
  linarith only [G.L.fraction,h]

lemma shift : (3*s-D)*(D-s) < s^2-t^2 := by
  have := G.tpos
  linarith only [(sq_lt_sq₀ this.le (this.trans G.low).le).mpr G.low]

lemma strict_q : Real.sqrt 3*s*l < s^2-t^2+l^2 := by
  rcases le_total l (D-s) with h|h
  · have ht : Real.sqrt 3 < 1.74 := by
      nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    have hs : 70*D < 100*s := by nlinarith only [G.pos,G.positive,G.strong_ratio]
    have hn := mul_pos G.positive (sub_pos.mpr G.gap)
    have hi := mul_lt_mul_of_pos_right ht hn
    have hu : 0 ≤ (D-s-l)*(Real.sqrt 3*s-(D-s)-l) := by
      have hr : 1.7 < Real.sqrt 3 := by
        nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
      exact mul_nonneg (sub_nonneg.mpr h)
        (by linarith only [mul_lt_mul_of_pos_right hr G.positive,h,hs,G.pos])
    linarith only [hu,G.shift,hi,hn]
  linarith only [G.L.small,G.shift,(sq_le_sq₀ (sub_nonneg.mpr G.gap.le) G.M.pos.le).mpr h]

lemma wide : l*D < s^2-t^2 := by
  have h : 707*D < 1000*s := by nlinarith only [G.pos,G.positive,G.strong_ratio]
  have hp := sub_pos.mpr G.gap
  rcases le_total (73*D) (100*s) with k|k
  · linarith only [G.shift,mul_lt_mul_of_pos_right G.L.fraction G.pos,
      mul_le_mul_of_nonneg_right k hp.le,mul_pos G.pos hp]
  have ht : l < 1.12*(D-s) := by
    by_contra! hh
    linarith only [G.L.linear,(sq_le_sq₀ (by positivity) G.M.pos.le).mpr hh,
      mul_le_mul_of_nonneg_left hh G.positive.le,mul_le_mul_of_nonneg_right k hp.le,mul_pos G.pos hp]
  linarith only [G.shift,mul_lt_mul_of_pos_right ht G.pos,mul_lt_mul_of_pos_right h hp,mul_pos G.pos hp]

lemma rest_forced (_ha : a ∈ X) (hb : b ∈ X) (hw : w ∈ rest X D) (hab : dist a b = D)
    (haw : dist a w = l) : dist w b = s :=
  G.next (rest_sub hw) hb (G.rest_limit hw hb)
    (by linarith only [G.third_gap,hab,haw,dist_triangle a w b])

lemma hub_fixed (ha : a ∈ hubs X D) (hw : w ∈ rest X D) (haw : dist a w = l) :
    a ∈ fixedHubs X D s := by
  obtain ⟨b,hb,c,hc,hn,hab,hac⟩ := hub_pair ha
  exact mem_filter.mpr ⟨ha,b,c,w,G.toTop,hubs_X ha,hb,hc,hn,hab,hac,hw,
    G.rest_forced (hubs_X ha) hb hw hab haw,G.rest_forced (hubs_X ha) hc hw hac haw⟩

end LowSmall
end

-- SameFan
section
namespace Top
variable (T : Top X D s)
include T

lemma partners_side (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : dist a b = D) (hac : dist a c = D) (hy : y ∈ outer X D s)
    (hn : a ≠ y) (hay : dist a y ≤ s) : 0 < turn a b y * turn a c y := by
  have hv : a ∈ outer X D s := pin_outer (mem_pin ha hb hab)
  have hvb : b ∈ outer X D s := pin_outer (mem_pin' ha hb hab)
  have hvc : c ∈ outer X D s := pin_outer (mem_pin' ha hc hac)
  have hl := hay.trans_lt T.gap
  have hi := T.outer_held.general hv hvb hy (ne_of_length hab T.pos) hn
    (by rintro rfl;exact hl.ne hab)
  obtain ⟨e,he,h⟩ := dir_of_ne hi
  have k : Spin e a c y := by
    apply (T.outer_held.spin_or he hv hvc hy (ne_of_length hac T.pos) hn
      (by rintro rfl;exact hl.ne hac)).resolve_right
    intro hh
    have j := T.outer_mutual.incline_dir hv hvb hy hvc h hh ⟨b,hvb,hl.trans_eq hab.symm⟩
    rw [hab,hac] at j
    exact hl.not_ge (j.elim le_of_lt le_of_lt)
  exact signed_product he h k

lemma unequal_partners (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hn : b ≠ c)
    (hab : dist a b = D) (hac : dist a c = D) (hy : y ∈ outer X D s)
    (hne : a ≠ y) (hay : dist a y ≤ s) : dist y b ≠ dist y c := by
  intro h
  have hp := T.partners_side ha hb hc hab hac hy hne hay
  have ht := (diam_side hn hne hab hac rfl h.symm).2
  rw [turn_swap a b,turn_swap a c,neg_mul_neg,ht] at hp
  linarith only [hp,sq_nonneg (turn a y c)]

lemma tip_side (ha : a ∈ tipsD X D) (hb : b ∈ X) (hab : dist a b = D)
    (hy : y ∈ outer X D s) (hay : dist a y = s) : ∃ e, Step (outer X D s) e b y := by
  obtain ⟨e,c,B,L⟩ := T.follow (tipsD_sub ha) hy hay
  have he := tipsD_unique ha hb (outer_X B.right) hab (T.outer_D (tipsD_sub ha) B.toBase)
  exact ⟨e,he ▸ L⟩

lemma tip_limit (ha : a ∈ tipsD X D) (hb : b ∈ X) (hab : dist a b = D)
    (hy : y ∈ outer X D s) (hay : dist a y = s) : dist b y ≤ s := by
  obtain ⟨_,L⟩ := T.tip_side ha hb hab hy hay
  exact T.cap _ hb _ (outer_X hy) fun h =>
    T.outer_paired.no_side L (T.bar_base T.outer_held outer_X L.left hy h)

end Top

namespace LowSmall
variable (G : LowSmall X D s t l)
include G

lemma same (ha : a ∈ active X D) (hx : x ∈ active X D) (hax : dist a x = l)
    (hb : b ∈ X) (hab : dist a b = D) : dist x b = D := by
  obtain ⟨c,hc,hxc⟩ := active_support hx
  by_contra hn
  have hac := (G.smallGap.shared hb (active_sub hc) (active_sub ha) (active_sub hx)
    hab hxc hax).resolve_right hn
  exact G.L.two_contacts G.high hac hax ((dist_comm _ _).trans hxc) hab
    (G.cap _ (active_sub hc) _ hb (G.no_triangle (active_sub ha) (active_sub hc) hb hac hab))
    (G.cap _ (active_sub hx) _ hb hn)

lemma tip (ha : a ∈ active X D) (hx : x ∈ active X D) (hax : dist a x = l) : a ∈ tipsD X D := by
  refine mem_sdiff.mpr ⟨ha,fun h => ?_⟩
  obtain ⟨b,hb,c,hc,hn,hab,hac⟩ := hub_pair h
  exact G.no_four (active_sub ha) (active_sub hx) hb hc (ne_of_length hax G.M.pos) hn hab hac
    (G.same ha hx hax hb hab) (G.same ha hx hax hc hac)

end LowSmall
end

-- RimGap
section
lemma cross_product_lower (hxy : dist x y = l) (hxa : dist x a = s) (hyb : dist y b = s)
    (hxb : dist x b ≤ t) (hya : dist y a ≤ t) : s^2-t^2 ≤ l*dist a b := by
  have ha := along_eq x y a
  have hb := along_eq x y b
  have he := coords_dist x y a b
  rw [hxy,hxa] at ha
  rw [hxy,hyb] at hb
  have hp := dist_nonneg.trans_eq hxy
  by_contra! h
  have ht : l*dist a b < along x y a - along x y b := by
    linarith only [ha,hb,h,sq_cap hxb,sq_cap hya]
  have hn := mul_nonneg hp (dist_nonneg (x := a) (y := b))
  rw [hxy,← mul_pow] at he
  linarith only [he,(sq_lt_sq₀ hn (hn.trans ht.le)).mpr ht,sq_nonneg (turn x y a-turn x y b)]

structure RimGap (X : Finset Pt) (D s t l : ℝ) : Prop extends Third X D s t where
  M : Minimal X l
  strict_q : Real.sqrt 3*s*l < s^2-t^2+l^2
  wide : l*D < s^2-t^2

lemma LowSmall.rimGap (G : LowSmall X D s t l) : RimGap X D s t l :=
  ⟨G.toThird,G.M,G.strict_q,G.wide⟩

namespace RimGap
variable (K : RimGap X D s t l)
include K

lemma projection (hxy : dist x y = l) (hxa : dist x a = s) (hya : dist y a ≤ t) :
    Real.sqrt 3*s*l < 2*along x y a ∧ 2*|turn x y a| < l*s := by
  have h := along_eq x y a
  have hh := coords x y a
  rw [hxy,hxa] at h hh
  have h₁ : Real.sqrt 3*s*l < 2*along x y a := by linarith only [K.strict_q,sq_cap hya,h]
  have hl := K.M.pos
  have hs := K.positive
  have he := (sq_lt_sq₀ (by positivity) ((by positivity : 0 ≤ Real.sqrt 3*s*l).trans h₁.le)).mpr h₁
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at he
  refine ⟨h₁,(sq_lt_sq₀ (by positivity) (by positivity)).mp ?_⟩
  rw [mul_pow,sq_abs]
  linarith only [he,hh]

lemma sharp (hxy : dist x y = l) (hxa : dist x a = s) (hya : dist y a ≤ t)
    (hxb : dist x b = s) (hyb : dist y b = s) (hab : dist a b ≤ t) : False := by
  have h₁ := (K.projection hxy hxa hya).2
  have hh := along_eq x y b
  rw [hxy,hxb,hyb] at hh
  have hh' := along_upper x y a
  rw [hxy,hxa] at hh'
  have ht : |turn x y b| ≤ l*s := by
    have h := coords x y b
    rw [hxy,hxb] at h
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg K.M.pos.le K.positive.le)).mp
    rw [sq_abs,mul_pow]
    linarith only [h,sq_nonneg (along x y b)]
  have h₂ := mul_le_mul h₁.le ht (abs_nonneg _) (mul_nonneg K.M.pos.le K.positive.le)
  rw [mul_assoc,← abs_mul] at h₂
  have hc := coord_dot x y a b
  rw [hxy] at hc
  have h₃ : 2*along x a b ≤ l*s + s^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos K.M.pos)
    linarith only [hc,h₂,le_abs_self (turn x y a*turn x y b),
      mul_le_mul_of_nonneg_left hh' (sq_nonneg l),congrArg (fun w => along x y a*w) hh]
  have h₄ := along_eq x a b
  rw [hxa,hxb] at h₄
  linarith only [h₃,h₄,sq_cap hab,K.wide,mul_lt_mul_of_pos_left K.gap K.M.pos]

lemma rim_one (hx : x ∈ rim X D s) :
    (shell (unused X D s) x l).card ≤ 1 := by
  obtain ⟨_,a,ha,hxa⟩ := mem_active.mp (mem_rim.mp hx).2
  apply card_le_one.mpr
  intro y hy z hz
  by_contra hn
  obtain ⟨hy,hxy⟩ := mem_shell.mp hy
  obtain ⟨hz,hxz⟩ := mem_shell.mp hz
  have h₁ := (K.projection hxy hxa (K.unused_le hy ha)).1
  have h₂ := (K.projection hxz hxa (K.unused_le hz ha)).1
  rw [along_commute] at h₁ h₂
  have hl := K.M.pos
  have hs := K.positive
  have he : Real.sqrt 3*s*l < along x a y+along x a z := by linarith only [h₁,h₂]
  have he' := (sq_lt_sq₀ (by positivity) ((by positivity : 0 ≤ Real.sqrt 3*s*l).trans he.le)).mpr he
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at he'
  have hh := (sq_le_sq₀ hl.le dist_nonneg).mpr (K.M.le (rest_sub (unused_sub hy))
    (rest_sub (unused_sub hz)) hn)
  linarith only [he',cone_sq hxa hxy hxz,mul_le_mul_of_nonneg_left hh (sq_nonneg s)]

lemma rim_common (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (hxy : dist x y = l) :
    ∃ a ∈ X, dist x a = s ∧ dist y a = s := by
  obtain ⟨_,a,ha,hxa⟩ := mem_active.mp (mem_rim.mp hx).2
  obtain ⟨_,b,hb,hyb⟩ := mem_active.mp (mem_rim.mp hy).2
  by_cases h : dist y a = s
  · exact ⟨a,ha,hxa,h⟩
  by_cases k : dist x b = s
  · exact ⟨b,hb,k,hyb⟩
  exact ((K.wide.trans_le' (mul_le_mul_of_nonneg_left
    (K.bound _ ha _ hb) K.M.pos.le)).not_ge (cross_product_lower hxy hxa hyb
    (K.cap_t (rim_subset hx) hb (lt_of_le_of_ne (K.rest_limit (rim_sub hx) hb) k))
    (K.cap_t (rim_subset hy) ha (lt_of_le_of_ne (K.rest_limit (rim_sub hy) ha) h)))).elim

end RimGap
end

-- TipGap
section
lemma rim_projection_sum {P K : ℝ} (hl : 0 < l) (hs : 0 < s)
    (h : Real.sqrt 3*s*l < 2*P) (he : P^2+K^2=l^2*s^2) :
    2*P + 2*|K| ≤ (Real.sqrt 3+1)*s*l := by
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h₁ : 1 < Real.sqrt 3 := by nlinarith only [hr,Real.sqrt_nonneg 3]
  apply le_of_mul_le_mul_left _ (mul_pos hs hl)
  linarith only [he,sq_nonneg (2*P-Real.sqrt 3*s*l),sq_nonneg (2*|K|-s*l),
    congrArg (fun w => s^2*l^2*w) hr,sq_abs K,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h₁.le) (mul_pos hs hl).le) (sub_nonneg.mpr h.le)]

namespace LowSmall
variable (G : LowSmall X D s t l)
include G

lemma gap_between (hab : dist a b = D) (hax : dist a x = l) (hxb : dist x b = D)
    (hay : dist a y = s) (hby : dist b y ≤ s) (hxy : dist x y ≤ t) : False := by
  have h := along_eq a x b
  have h' := along_eq a b y
  have k := coords a x b
  have hk := coords a x y
  have hd := coord_dot a x b y
  rw [hax,hab,hxb] at h
  rw [hab,hay] at h'
  rw [hax,hab] at k
  rw [hax,hay] at hk
  rw [hax] at hd
  obtain ⟨h₁,h₂⟩ := G.rimGap.projection hax hay hxy
  have hl := G.M.pos
  have hp := G.pos
  have hm : |turn a x b| ≤ l*D := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow]
    linarith only [k,sq_nonneg (along a x b)]
  have hn : turn a x b * turn a x y ≤ l*D*|turn a x y| :=
    (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_right hm (abs_nonneg _))
  have hi := rim_projection_sum hl G.positive h₁ hk
  have hu : 0 < 2*D-l := by linarith only [G.short,G.gap,hl]
  have ha : D^2 ≤ 2*along a b y := by linarith only [h',sq_cap hby]
  linarith only [hd,hn,congrArg (fun u => along a x y*u) h,
    mul_le_mul_of_nonneg_left ha (sq_nonneg l),mul_le_mul_of_nonneg_left hi (sq_nonneg l),
    mul_lt_mul_of_pos_left h₂ (mul_pos hl hu),mul_le_mul_of_nonneg_right G.L.radical
      (mul_pos G.positive (sq_pos_of_pos hl)).le,mul_pos (sq_pos_of_pos hl) (sq_pos_of_pos (sub_pos.mpr G.gap))]

lemma same_empty (ha : a ∈ active X D) (hx : x ∈ active X D) (hax : dist a x = l) :
    shell (outer X D s) a s = ∅ := by
  obtain ⟨b,hb,hab⟩ := active_support ha
  have hxb := G.same ha hx hax (active_sub hb) hab
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hy,hay⟩ := mem_shell.mp hy
  have hby := G.tip_limit (G.tip ha hx hax) (active_sub hb) hab hy hay
  have hxy := G.cap _ (active_sub hx) _ (outer_X hy) (fun h =>
    G.gap.ne (hay.symm.trans (by
      have he := tipsD_unique (G.tip hx ha ((dist_comm _ _).trans hax))
        (active_sub hb) (outer_X hy) hxb h
      rw [← he,hab])))
  have hh := G.unequal_partners (active_sub hb) (active_sub ha) (active_sub hx)
    (ne_of_length hax G.M.pos) ((dist_comm _ _).trans hab) ((dist_comm _ _).trans hxb)
    hy (by rintro rfl;exact G.gap.ne (hay.symm.trans hab)) hby
  rw [dist_comm y a,dist_comm y x,hay] at hh
  exact G.gap_between hab hax hxb hay hby
    (G.cap_t (active_sub hx) (outer_X hy) (lt_of_le_of_ne hxy (Ne.symm hh)))

end LowSmall
end

-- RimSide
section
lemma turn_bound (hxa : dist x a = l) (hxb : dist x b = s) :
    |turn x a b| ≤ l*s := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (dist_nonneg.trans_eq hxa)
    (dist_nonneg.trans_eq hxb))).mp
  have h := coords x a b
  rw [hxa,hxb] at h
  rw [sq_abs,mul_pow]
  linarith only [h,sq_nonneg (along x a b)]

lemma Thin.no_common (L : Thin D s l) (hab : dist a b = D) (haw : dist a w = l)
    (hwb : dist w b = s) (hay : dist a y = s) (hby : dist b y ≤ s)
    (hwy : dist w y = s) : False := by
  have hwa := (dist_comm _ _).trans haw
  have h := along_eq w a b
  have h' := along_eq w b y
  have k := coords w a b
  have hk := along_eq w a y
  have hd := coord_dot w a b y
  rw [hwa,hwb,hab] at h
  rw [hwb,hwy] at h'
  rw [hwa,hwb] at k
  rw [hwa,hwy,hay] at hk
  rw [hwa] at hd
  have hl := L.short
  have hs := L.positive
  have hp : 0 < Real.sqrt 3*s*l := by positivity
  have he : Real.sqrt 3*s*l ≤ -(2*along w a b) := by linarith only [L.small,h]
  have hi := (sq_le_sq₀ hp.le (hp.le.trans he)).mpr he
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hi
  have hm : 2*|turn w a b| ≤ l*s := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_abs,mul_pow]
    linarith only [hi,k]
  have hj := mul_le_mul hm (turn_bound hwa hwy) (abs_nonneg _) (mul_pos hl hs).le
  rw [mul_assoc,← abs_mul] at hj
  have hh : s^2 ≤ 2*along w b y := by linarith only [h',sq_cap hby]
  linarith only [hd,congrArg (fun u => along w a b*u) hk,hj,le_abs_self (turn w a b*turn w a y),
    mul_le_mul_of_nonneg_left hh (sq_nonneg l),mul_pos (hp.trans_le he) (sq_pos_of_pos hl)]

namespace LowSmall
variable (G : LowSmall X D s t l)
include G

lemma side (ha : a ∈ tipsD X D) (hb : b ∈ X) (hab : dist a b = D)
    (hw : w ∈ rest X D) (haw : dist a w = l)
    (hy : y ∈ outer X D s) (hay : dist a y = s) :
    0 < turn a b y * turn a b w := by
  have hwb := G.rest_forced (active_sub (tipsD_sub ha)) hb hw hab haw
  apply lt_of_not_ge
  intro ht
  have hh : 2*s-D ≤ dist w y :=
    (toward_lower G.pos G.positive G.gap hab hay ((dist_comm b w).trans hwb) ht).trans_eq (dist_comm _ _)
  exact G.L.no_common hab haw hwb hay (G.tip_limit ha hb hab hy hay)
    (G.next (rest_sub hw) (outer_X hy) (G.rest_limit hw (outer_X hy)) (G.low.trans_le hh))

lemma tip_one (ha : a ∈ tipsD X D) (hw : w ∈ rest X D) (haw : dist a w = l) :
    (shell (outer X D s) a s).card ≤ 1 := by
  obtain ⟨b,hb,hab⟩ := active_support (tipsD_sub ha)
  have hv : a ∈ outer X D s := pin_outer (tipsD_sub ha)
  have ht : b ∈ outer X D s := pin_outer hb
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hy,hay⟩ := mem_shell.mp hy
  obtain ⟨hz,haz⟩ := mem_shell.mp hz
  obtain ⟨e,L⟩ := G.tip_side ha (active_sub hb) hab hy hay
  obtain ⟨f,K⟩ := G.tip_side ha (active_sub hb) hab hz haz
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (K.sign.trans L.sign.symm) with rfl|rfl
  · exact L.unique K
  have h₁ := (L.side hv (ne_of_length hab G.pos).symm (ne_of_length hay G.positive).symm).rot.rot
  have h₂ := (K.side hv (ne_of_length hab G.pos).symm (ne_of_length haz G.positive).symm).rot.rot
  have hh := transfer_sign L.sign h₁ (G.side ha (active_sub hb) hab hw haw hy hay)
  have hj := transfer_sign K.sign h₂ (G.side ha (active_sub hb) hab hw haw hz haz)
  rw [neg_mul,neg_pos] at hj
  exact (hh.asymm hj).elim

end LowSmall
end

-- PinSpend
section
namespace LowSmall
variable (G : LowSmall X D s t l)
include G

lemma pin_two (ha : a ∈ active X D) : (shell (active X D) a l).card ≤ 2 := by
  obtain ⟨b,hb,hab⟩ := active_support ha
  exact circles_bound (ne_of_length hab G.pos)
    (fun _ hx => (mem_shell.mp hx).2) (fun _ hx =>
      (dist_comm _ _).trans (G.same ha (shell_sub hx) (mem_shell.mp hx).2 (active_sub hb) hab))

lemma pin_spend (ha : a ∈ active X D) :
    (shell (active X D) a l).card + 2*(shell (rest X D) a l).card +
    2*(shell (outer X D s) a s).card + 2*(if a ∈ fixedHubs X D s then 1 else 0) ≤ 4 := by
  have h := G.smallGap.one ha
  by_cases he : (shell (active X D) a l).Nonempty
  · obtain ⟨x,hx⟩ := he
    obtain ⟨hx,hax⟩ := mem_shell.mp hx
    have hn : a ∉ fixedHubs X D s := fun k => (mem_sdiff.mp (G.tip ha hx hax)).2 (fixed_sub k)
    rw [G.same_empty ha hx hax,card_empty,if_neg hn]
    have := G.pin_two ha
    omega
  rw [not_nonempty_iff_eq_empty.mp he,card_empty]
  by_cases hn : a ∈ fixedHubs X D s
  · rw [G.vacant hn,card_empty,if_pos hn]
    omega
  rw [if_neg hn]
  by_cases hk : (shell (rest X D) a l).Nonempty
  · obtain ⟨w,hw⟩ := hk
    obtain ⟨hw,haw⟩ := mem_shell.mp hw
    have hv : a ∈ tipsD X D := mem_sdiff.mpr ⟨ha,fun k => hn (G.hub_fixed k hw haw)⟩
    have := G.tip_one hv hw haw
    omega
  rw [not_nonempty_iff_eq_empty.mp hk,card_empty]
  have := G.outer_s ha
  omega

lemma pin_cost :
    distMult (active X D) l + betweenCount (active X D) (rest X D) l +
      (fixedHubs X D s).card ≤ missV X D s := by
  have h := sum_le_sum (s:=active X D) (fun _ ha => G.pin_spend ha)
  have hh : fixedHubs X D s ⊆ active X D := fixed_sub.trans hubs_pin
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    ← card_filter,filter_mem_eq_inter,inter_eq_right.mpr hh,sum_const,smul_eq_mul] at h
  have k := between_self (active X D) G.M.pos
  unfold missV betweenCount at *
  omega

lemma pin_saving :
    distMult (active X D) l + betweenCount (active X D) (rest X D) l +
      2*(unused X D s).card + 2 + (hubs X D).card ≤
      (active X D).card + (fixedHubs X D s).card := by
  have := G.pin_cost
  have := G.loss
  have := G.many
  have := G.hub_bound
  omega

lemma rest_min :
    (rim X D s).card + 3*(unused X D s).card + 3 ≤ distMult (rest X D) l := by
  have hh := split_mult (X:=X) (V:=active X D) active_sub G.M.pos
  have he := card_rest X D
  have hi : (unused X D s).card + (rim X D s).card = (rest X D).card :=
    card_sdiff_add_card_eq_card rim_sub
  have hl := card_le_card (show fixedHubs X D s ⊆ hubs X D from fixed_sub)
  have hk := G.pin_saving
  have hn := G.M.many G.toTop
  unfold rest at *
  omega

end LowSmall
end

-- ContactRim
section
lemma short_chord_side (hl : 0 < l) (hxy : dist x y = l)
    (hxa : dist x a = s) (hya : dist y a = s) (hza : dist z a ≤ s)
    (hn : x ≠ z) (hyz : l ≤ dist y z) : 0 < turn x y a*turn x y z := by
  have h := along_eq x y a
  have k := along_eq x y z
  have hh := along_eq x a z
  have hv := coord_dot x y a z
  rw [hxy,hxa,hya] at h
  rw [hxy] at k hv
  rw [hxa,dist_comm a z] at hh
  have h₁ : 2*along x y z ≤ dist x z^2 := by linarith only [k,(sq_le_sq₀ hl.le dist_nonneg).mpr hyz]
  have h₂ : dist x z^2 ≤ 2*along x a z := by linarith only [hh,sq_cap hza]
  linarith only [hv,congrArg (fun u => u*along x y z) h,
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg l),mul_le_mul_of_nonneg_left h₂ (sq_nonneg l),
    mul_pos (sq_pos_of_pos hl) (sq_pos_of_pos (dist_pos.mpr hn))]

namespace RimGap
variable (K : RimGap X D s t l)
include K

lemma rim_side (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (hxy : dist x y = l) :
    ∃ e, Step (rim X D s) e x y := by
  obtain ⟨a,ha,hxa,hya⟩ := K.rim_common hx hy hxy
  have h (z) (hz : z ∈ rim X D s) (hxz : x ≠ z) (hyz : y ≠ z) :=
    short_chord_side K.M.pos hxy hxa hya (K.rest_limit (rim_sub hz) ha) hxz
      (K.M.le (rim_subset hy) (rim_subset hz) hyz)
  rcases le_total 0 (turn x y a) with he|he
  · exact ⟨1,K.rim_held,by norm_num,hx,hy,ne_of_length hxy K.M.pos,
      fun z hz hxz hyz => by simpa [Spin] using pos_of_mul_pos_right (h _ hz hxz hyz) he⟩
  exact ⟨-1,K.rim_held,by norm_num,hx,hy,ne_of_length hxy K.M.pos,
    fun z hz hxz hyz => by simpa [Spin] using neg_of_mul_pos_right (h _ hz hxz hyz) he⟩

lemma rim_two (hx : x ∈ rim X D s) : (shell (rim X D s) x l).card ≤ 2 := by
  have h : (shell (rim X D s) x l).card ≤ (({1,-1} : Finset ℝ)).card := by
    apply relation_bound (fun y e => Step (rim X D s) e x y)
    · intro y hy
      obtain ⟨e,F⟩ := K.rim_side hx (shell_sub hy) (mem_shell.mp hy).2
      exact ⟨e,by simpa only [mem_insert,mem_singleton] using sq_eq_one_iff.mp F.sign,F⟩
    intro _ _ _ _ _ _ F G
    exact F.unique G
  exact h.trans (by rw [card_pair (by norm_num : (1:ℝ) ≠ -1)])

lemma rim_min : distMult (rim X D s) l ≤ (rim X D s).card := by
  have := cap_mult K.M.pos (fun _ hx => K.rim_two hx)
  omega

lemma close_unique (hy : y ∈ X) (hz : z ∈ X) (hxa : dist x a = s)
    (hxy : dist x y = l) (hxz : dist x z = l) (hya : dist y a ≤ t) (hza : dist z a ≤ t) :
    y = z := by
  by_contra hn
  have h₁ := (K.projection hxy hxa hya).1
  have h₂ := (K.projection hxz hxa hza).1
  rw [along_commute] at h₁ h₂
  have hl := K.M.pos
  have hs := K.positive
  have he : Real.sqrt 3*s*l < along x a y+along x a z := by linarith only [h₁,h₂]
  have he' := (sq_lt_sq₀ (by positivity) ((by positivity : 0 ≤ Real.sqrt 3*s*l).trans he.le)).mpr he
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at he'
  have hh := (sq_le_sq₀ hl.le dist_nonneg).mpr (K.M.le hy hz hn)
  linarith only [he',cone_sq hxa hxy hxz,mul_le_mul_of_nonneg_left hh (sq_nonneg s)]

end RimGap
end

-- NoRimHex
section
namespace RimGap
variable (K : RimGap X D s t l)
include K

lemma inherit_support (hx : x ∈ unused X D s) (_hy : y ∈ rim X D s)
    (ha : a ∈ X) (hya : dist y a = s) (hxy : dist x y = l)
    (hz : z ∈ rim X D s) (hyz : dist y z = l) : dist z a = s := by
  apply K.next (rim_subset hz) ha (K.rest_limit (rim_sub hz) ha)
  exact lt_of_not_ge (fun h => (mem_sdiff.mp hx).2
    ((K.close_unique (unused_subset hx) (rim_subset hz) hya ((dist_comm _ _).trans hxy) hyz
      (K.unused_le hx ha) h).symm ▸ hz))

lemma rim_five (hx : x ∈ unused X D s) : (shell (rim X D s) x l).card ≤ 5 := by
  by_contra! h
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (shell (rim X D s) x l).card by omega)
  have hv := shell_sub hy
  obtain ⟨_,a,ha,hya⟩ := mem_active.mp (mem_rim.mp hv).2
  have hxy := (mem_shell.mp hy).2
  have he := K.M.degree (show rim X D s ⊆ X from rim_subset) x
  have hh := K.M.hexagon rim_subset hy (by omega)
  let C := shell (rim X D s) y l ∩ shell (rim X D s) x l
  have hn : x ≠ a := by
    rintro rfl
    have hl := (K.M.first _ K.realized).trans_lt K.lt
    exact hl.ne (hxy.symm.trans ((dist_comm _ _).trans hya))
  have hi : (insert y C).card ≤ 2 := by
    apply circles_bound hn (r:=l) (s:=s)
    · intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact hxy
      exact (mem_shell.mp (mem_inter.mp hz).2).2
    intro z hz
    rw [dist_comm]
    rcases mem_insert.mp hz with rfl|hz
    · exact hya
    obtain ⟨hz,hyz⟩ := mem_shell.mp (mem_inter.mp hz).1
    exact K.inherit_support hx hv ha hya hxy hz hyz
  rw [card_insert_of_notMem (fun hz =>
    (ne_of_length (mem_shell.mp (mem_inter.mp hz).1).2 K.M.pos) rfl)] at hi
  omega

end RimGap

lemma split_rest (X : Finset Pt) (D s : ℝ) (hl : 0 < l) :
    distMult (rest X D) l = distMult (rim X D s) l + distMult (unused X D s) l +
      betweenCount (unused X D s) (rim X D s) l := by
  rw [between_comm]
  exact split_mult rim_sub hl

lemma LowSmall.two_unused (G : LowSmall X D s t l) : 2 ≤ (unused X D s).card := by
  by_contra! hh
  have hm := G.rest_min
  have h := bound_between (fun _ hx => G.rimGap.rim_five hx)
  have hv := G.rimGap.rim_min
  have he : distMult (unused X D s) l = 0 := empty_mult G.M.pos
    (fun _ hx _ hy h => ne_of_length h G.M.pos (card_le_one.mp (show (unused X D s).card ≤ 1 by omega) _ hx _ hy))
  rw [split_rest X D s G.M.pos,he] at hm
  omega

lemma LowSmall.broad (G : LowSmall X D s t l) : Broad X D s t :=
  ⟨G.toThird,lt_of_le_of_lt G.two_unused G.unused_lt⟩

lemma LowThird.no_fixed_two (G : LowThird X D s t) (h : components X D ≤ 2) :
    fixedHubs X D s = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨b,c,z,F⟩ := (mem_filter.mp ha).2
  obtain ⟨l,M⟩ := G.minimal
  have K : LowSmall X D s t l := ⟨G,M,F.thin.smaller M.pos (M.le F.xa F.xz F.az)⟩
  exact (Nat.not_succ_le_self 2) (K.broad.width.trans h)
end

-- RimCenters
section
lemma equi_side (hs : 0 < s) (hab : dist a b = s) (hac : dist a c = s)
    (h : Spin e a b c) (hxa : dist a x ≤ s) (hyb : dist b y ≤ s) (hyc : dist c y ≤ s)
    (hxy : s < dist x y) : 0 ≤ e*turn x b c := by
  by_contra! he
  have F : DiskCap a s e b c x := ⟨hs,hab,hac,hxa,h,by
    rw [Spin,turn_rev,mul_neg,neg_pos];exact he⟩
  have hn : a ≠ y := by rintro rfl; exact hxy.not_ge ((dist_comm _ _).trans_le hxa)
  have hk := F.below hn ((dist_comm _ _).trans_le hyb) ((dist_comm _ _).trans_le hyc)
  exact hxy.not_ge ((dist_comm _ _).trans_lt hk).le

lemma triangle_diameter (E : Equi a b c s)
    (hxa : dist a x ≤ s) (hxb : dist b x ≤ s) (hxc : dist c x ≤ s)
    (hya : dist a y ≤ s) (hyb : dist b y ≤ s) (hyc : dist c y ≤ s) : dist x y ≤ s := by
  by_contra! h
  obtain ⟨e,_,hh⟩ := dir_of_ne (cone_ne E.ab E.ac E.bc_ne (by linarith only [E.pos,E.bc]))
  have ht : Spin e a b c := hh
  have ha := equi_side E.pos E.ab E.ac ht hxa hyb hyc h
  have hb := equi_side E.pos E.bc ((dist_comm _ _).trans E.ab) ht.rot hxb hyc hya h
  have hc := equi_side E.pos ((dist_comm _ _).trans E.ac) ((dist_comm _ _).trans E.bc)
    ht.rot.rot hxc hya hyb h
  have hd := spin_dot e x y a b c
  have he := spin_areas e x a b c
  rw [turn_swap x a c,mul_neg] at hd he
  have hk : 0 < e*turn x a b + e*turn x b c + e*turn x c a := by linarith only [he,hh]
  have bound (z : Pt) (hz : dist z y ≤ s) :
      dist x y^2-s^2 ≤ 2*along x y z := by
    rw [dist_comm] at hz
    linarith only [along_eq x y z,sq_cap hz,sq_nonneg (dist x z)]
  linarith only [hd,mul_le_mul_of_nonneg_left (bound _ hya) ha,
    mul_le_mul_of_nonneg_left (bound _ hyb) hb,mul_le_mul_of_nonneg_left (bound _ hyc) hc,
    mul_pos hk (sub_pos.mpr ((sq_lt_sq₀ E.pos.le dist_nonneg).mpr h))]

lemma Broad.centers_le (G : Broad X D s t) (hz : z ∈ rest X D) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = s) (hzb : dist z b = s) : dist a b ≤ t := by
  apply G.cap_t ha hb
  apply lt_of_le_of_ne (G.cap _ ha _ hb (fun h => G.no_both hz ha hb h hza hzb))
  intro he
  obtain ⟨p,q,S,hp,hq⟩ := G.untouched G.width a b (by norm_num : (1:ℝ)^2=1)
  have h₁ := G.not_hit S ha hp
  have h₂ := G.not_hit S hb hq
  exact G.gap.not_ge ((G.base_pin S.toBase).symm.trans_le
    (triangle_diameter ⟨G.positive,hza,hzb,he⟩ (G.rest_limit hz (active_sub S.left))
      h₁.1 h₂.1 (G.rest_limit hz (active_sub S.right)) h₁.2 h₂.2))

lemma RimGap.short_one (K : RimGap X D s t l) (G : Broad X D s t)
    (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (hxy : dist x y = l) :
    (shell X x s).card ≤ 1 := by
  obtain ⟨b,hb,hxb,hyb⟩ := K.rim_common hx hy hxy
  have h (a) (ha : a ∈ shell X x s) : a = b := by
    obtain ⟨ha,hxa⟩ := mem_shell.mp ha
    by_contra hn
    have e := K.next (rim_subset hy) ha (K.rest_limit (rim_sub hy) ha)
      (lt_of_not_ge (fun h => K.sharp hxy hxa h hxb hyb (G.centers_le (rim_sub hx) ha hb hxa hxb)))
    exact hn (K.long_unique K.strong_ratio (rim_subset hx) (rim_subset hy) ha hb
      (ne_of_length hxy K.M.pos) ((dist_comm _ _).trans hxa) ((dist_comm _ _).trans e)
        ((dist_comm _ _).trans hxb) ((dist_comm _ _).trans hyb))
  exact card_le_one.mpr (fun a ha c hc => (h a ha).trans (h c hc).symm)
end

-- RimScale
section
structure NarrowRim (X : Finset Pt) (D s t l : ℝ) : Prop extends LowSmall X D s t l where
  margin : Real.sqrt 3*t*l+l^2 < s^2-t^2

lemma LowSmall.extra (G : LowSmall X D s t l) :
    Real.sqrt 3*t*(D-s)+(D-s)^2 < s^2-t^2 := by
  have hd : Real.sqrt 3 < 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith only [G.shift,mul_lt_mul_of_pos_right hd (mul_pos G.tpos (sub_pos.mpr G.gap)),
    mul_lt_mul_of_pos_right G.low (sub_pos.mpr G.gap)]

lemma LowSmall.mark_margin (G : LowSmall X D s t l) (F : FixedCorner X D s a b c z) :
    NarrowRim X D s t l := by
  have he := corner_sq F.ne F.az F.ab F.ac F.zb F.zc
  have hb := G.broad.shared F.xb F.xc F.xa F.ab F.ac
  have h₁ : (Real.sqrt 3*t+2*(D-s))^2 < 4*s^2-dist b c^2 := by
    linarith only [G.extra,sq_cap hb,congrArg (fun u => u*t^2)
      (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
  have h₂ : (Real.sqrt 3*t+2*(D-s))*dist a z < D^2-s^2-dist a z^2 := by
    have hp := G.tpos
    have hk := sub_pos.mpr G.gap
    have hl := dist_pos.mpr F.az
    have hu : 0 ≤ D^2-s^2-dist a z^2 := by
      linarith only [F.thin.linear,mul_pos G.positive hl]
    apply (sq_lt_sq₀ (by positivity) hu).mp
    rw [mul_pow,he]
    exact mul_lt_mul_of_pos_right h₁ (sq_pos_of_pos hl)
  have h₃ : D-s ≤ dist a z := by linarith only [F.ab,F.zb,dist_triangle a z b]
  have h₄ := G.M.le F.xa F.xz F.az
  exact ⟨G,by linarith only [G.shift,h₂,mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr G.gap.le),
    mul_le_mul_of_nonneg_left h₄ (mul_nonneg (Real.sqrt_nonneg 3) G.tpos.le),
    (sq_le_sq₀ G.M.pos.le dist_nonneg).mpr h₄]⟩

namespace NarrowRim
variable (N : NarrowRim X D s t l)
include N

lemma separation : t+0.866*l < s := by
  have ht : 1.732 ≤ Real.sqrt 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have hl := N.M.pos
  have hp := N.tpos
  apply (sq_lt_sq₀ (by positivity) N.positive.le).mp
  linarith only [N.margin,mul_le_mul_of_nonneg_right ht (mul_pos hp hl).le,sq_nonneg l]

lemma length : 0.709*D < s-l ∧ l < 0.221*(s-l) := by
  have := N.component_lower N.broad.width
  constructor <;> linarith only [this,N.L.fraction,N.pos]

lemma large : 0.97*t ≤ s-l := by linarith only [N.separation,N.length.2,N.tpos]

lemma distinct (hx : x ∈ unused X D s) (hy : y ∈ X) (hz : z ∈ X) (hp : p ∈ X)
    (hxy : dist x y = l) (hxz : dist x z = l) (hyp : dist y p = s) (hzp : dist z p = s) :
    y = z := by
  by_contra hn
  have hh := along_eq x p y
  have hk := along_eq x p z
  rw [hxy,dist_comm p y,hyp] at hh
  rw [hxz,dist_comm p z,hzp] at hk
  have h := N.unused_le hx hp
  have he : Real.sqrt 3*t*l < -(along x p y+along x p z) := by
    linarith only [hh,hk,N.margin,sq_cap h]
  have hl := N.M.pos
  have ht := N.tpos
  have hi := (sq_lt_sq₀ (by positivity) (le_trans (by positivity) he.le)).mpr he
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),neg_sq] at hi
  have hu := (sq_le_sq₀ hl.le dist_nonneg).mpr (N.M.le hy hz hn)
  linarith only [hi,cone_sq (b:=p) rfl hxy hxz,mul_le_mul_of_nonneg_left hu (sq_nonneg (dist x p)),
    mul_le_mul_of_nonneg_right (sq_cap h) (sq_nonneg l)]

end NarrowRim
end

-- RimDirections
section
lemma turn_far (h : |along x p q| ≤ 0.65*dist x p*dist x q) :
    0.755*dist x p*dist x q ≤ |turn x p q| := by
  have hp : 0 ≤ dist x p := dist_nonneg
  have hq : 0 ≤ dist x q := dist_nonneg
  apply (sq_le_sq₀ (by positivity) (abs_nonneg _)).mp
  have ht := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h
  rw [sq_abs] at ht ⊢
  linarith only [coords x p q,ht,sq_nonneg (dist x p*dist x q)]

lemma large_angles (hp : x ≠ p) (hq : x ≠ q) (hy : x ≠ y)
    (hpq : |along x p q| ≤ 0.65*dist x p*dist x q)
    (hpy : |along x p y| ≤ 0.65*dist x p*dist x y)
    (hqy : -(0.14*dist x q*dist x y) ≤ along x q y) :
    0 < turn x p q*turn x p y := by
  by_contra! hn
  have h₁ := mul_le_mul (turn_far hpq) (turn_far hpy)
    (by have := dist_pos.mpr hp;have := dist_pos.mpr hy;positivity) (abs_nonneg _)
  rw [← abs_mul,abs_of_nonpos hn] at h₁
  have h₂ := mul_le_mul hpq hpy (abs_nonneg _) ((abs_nonneg _).trans hpq)
  rw [← abs_mul] at h₂
  linarith only [coord_dot x p q y,h₁,h₂,le_abs_self (along x p q*along x p y),
    mul_le_mul_of_nonneg_left hqy (sq_nonneg (dist x p)),
    mul_pos (sq_pos_of_pos (dist_pos.mpr hp)) (mul_pos (dist_pos.mpr hq) (dist_pos.mpr hy))]

namespace NarrowRim
variable (N : NarrowRim X D s t l)
include N

lemma lower_cos (hxp : s-l ≤ dist x p) (hyp : dist y p ≤ t)
    (hxy : l ≤ dist x y) : -(0.14*dist x p*dist x y) ≤ along x p y := by
  have ht := N.tpos
  have ha := N.large.trans hxp
  have hb : t-dist x p ≤ 0.134*dist x y := by linarith only [hxp,N.separation,hxy]
  have hh := along_eq x p y
  rw [dist_comm p y] at hh
  linarith only [hh,sq_cap hyp,sq_nonneg (dist x p-t),sq_nonneg (dist x y),
    mul_le_mul_of_nonneg_left hb ht.le,mul_le_mul_of_nonneg_right ha (N.M.pos.le.trans hxy),
    mul_pos ht (N.M.pos.trans_le hxy)]

lemma near_cos (hxp : s-l ≤ dist x p) (hxp' : dist x p ≤ t)
    (hyp : s-l ≤ dist y p) (hyp' : dist y p ≤ t)
    (hxy : l ≤ dist x y) (hxy' : dist x y ≤ t) :
    |along x p y| ≤ 0.65*dist x p*dist x y := by
  have ha := N.large.trans hxp
  have hb : dist x p-dist y p ≤ 0.134*dist x y := by linarith only [hxp',hyp,N.separation,hxy]
  have hh := along_eq x p y
  rw [dist_comm p y] at hh
  have hp : 0 ≤ dist x p := dist_nonneg
  have hy : 0 ≤ dist x y := dist_nonneg
  apply abs_le.mpr
  constructor
  · linarith only [N.lower_cos hxp hyp' hxy,mul_nonneg hp hy]
  linarith only [hh,sq_nonneg (dist x p-dist y p),mul_le_mul_of_nonneg_left hb hp,
    mul_le_mul_of_nonneg_right ha hy,mul_le_mul_of_nonneg_right hxy' hy,
    mul_nonneg hp hy]

lemma far_cos (hxp : s-l ≤ dist x p) (hxp' : dist x p ≤ t)
    (hxq : s-l ≤ dist x q) (hxq' : dist x q ≤ t)
    (hpq : 0.866*t ≤ dist p q) (hpq' : dist p q ≤ D) :
    |along x p q| ≤ 0.65*dist x p*dist x q := by
  have ha := N.large.trans hxp
  have hb := N.large.trans hxq
  have ht := N.tpos
  have hx := N.length.1.trans_le hxp
  have hy := N.length.1.trans_le hxq
  have hd := N.pos
  have he : 0 ≤ along x p q := by
    linarith only [along_eq x p q,sq_cap hpq',
      (sq_lt_sq₀ (by positivity) dist_nonneg).mpr hx,(sq_lt_sq₀ (by positivity) dist_nonneg).mpr hy,
      sq_nonneg D]
  have h₁ : |dist x p-dist x q| ≤ 0.03*t :=
    abs_le.mpr ⟨by linarith only [ha,hxq'],by linarith only [hb,hxp']⟩
  have h₂ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h₁
  rw [sq_abs] at h₂
  rw [abs_of_nonneg he]
  linarith only [along_eq x p q,h₂,mul_le_mul hxp' hxq' dist_nonneg ht.le,
    (sq_le_sq₀ (by positivity) dist_nonneg).mpr hpq,sq_nonneg t]

end NarrowRim
end

-- SimpleRim
section
def simpleRim (X : Finset Pt) (D s : ℝ) :=
  (rim X D s).filter fun w => (shell X w s).card ≤ 1

def rimOwners (X : Finset Pt) (D s : ℝ) := linked X (simpleRim X D s) s

def multiU (X : Finset Pt) (D s l : ℝ) := heavy (unused X D s) (simpleRim X D s) l

lemma simple_sub : simpleRim X D s ⊆ rim X D s := filter_subset _ _
lemma simple_X : simpleRim X D s ⊆ X := simple_sub.trans rim_subset
lemma multi_sub : multiU X D s l ⊆ unused X D s := heavy_sub
lemma multi_X : multiU X D s l ⊆ X := multi_sub.trans unused_subset

lemma simple_owner (hw : w ∈ simpleRim X D s) : ∃ p ∈ X, dist w p = s :=
  (mem_active.mp (mem_rim.mp (simple_sub hw)).2).2

lemma simple_unique (hw : w ∈ simpleRim X D s) (hp : p ∈ X) (hq : q ∈ X)
    (hwp : dist w p = s) (hwq : dist w q = s) : p = q :=
  card_le_one.mp (mem_filter.mp hw).2 _ (mem_shell.mpr ⟨hp,hwp⟩) _ (mem_shell.mpr ⟨hq,hwq⟩)

lemma LowSmall.simple_bound (G : LowSmall X D s t l) :
    distMult (rim X D s) l + (rimOwners X D s).card ≤ (simpleRim X D s).card := by
  have hh : links (rim X D s) (rim X D s) l ⊆ links (simpleRim X D s) (simpleRim X D s) l := by
    intro m hm
    obtain ⟨ha,hb,h⟩ := mem_links.mp hm
    exact mem_links.mpr ⟨mem_filter.mpr ⟨ha,G.rimGap.short_one G.broad ha hb h⟩,
      mem_filter.mpr ⟨hb,G.rimGap.short_one G.broad hb ha ((dist_comm _ _).trans h)⟩,h⟩
  have he := card_le_card hh
  rw [links_twice _ G.M.pos,links_twice _ G.M.pos] at he
  have h : distMult (simpleRim X D s) l + (rimOwners X D s).card ≤
      betweenCount X (simpleRim X D s) s := by
    apply partition_arcs G.positive G.M.pos
    · exact fun _ hx _ hy => G.rest_limit (rim_sub (simple_sub hx)) (simple_X hy)
    intro x hx y hy hxy
    obtain ⟨a,ha,hxa,hya⟩ := G.rimGap.rim_common (simple_sub hx) (simple_sub hy) hxy
    exact ⟨a,ha,(dist_comm _ _).trans hxa,(dist_comm _ _).trans hya⟩
  rw [between_comm] at h
  have hi : betweenCount (simpleRim X D s) X s ≤ (simpleRim X D s).card * 1 :=
    bound_between (fun _ hx => (mem_filter.mp hx).2)
  omega

lemma LowSmall.multi_required (G : LowSmall X D s t l) :
    2*(rimOwners X D s).card + 6 ≤ betweenCount (multiU X D s l) (simpleRim X D s) l := by
  have hh (x) (hx : x ∈ unused X D s) :
      (shell (unused X D s) x l).card + 2*(shell (simpleRim X D s) x l).card ≤
        6 + (if x ∈ multiU X D s l then (shell (simpleRim X D s) x l).card else 0) := by
    split
    · have h : Disjoint (unused X D s) (simpleRim X D s) :=
        disjoint_left.mpr (fun _ hu hw => (mem_sdiff.mp hu).2 (simple_sub hw))
      have he := G.M.degree (union_subset (show unused X D s ⊆ X from unused_subset)
        (show simpleRim X D s ⊆ X from simple_X)) x
      unfold shell at *
      rw [filter_union,card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))] at he
      omega
    rename_i hn
    have hv : (shell (simpleRim X D s) x l).card < 2 :=
      lt_of_not_ge (fun h => hn (mem_heavy.mpr ⟨hx,h⟩))
    by_cases he : (shell (simpleRim X D s) x l).Nonempty
    · obtain ⟨w,hw⟩ := he
      obtain ⟨hw,e⟩ := mem_shell.mp hw
      have := G.M.outer_four unused_subset (simple_X hw)
        (fun hu => (mem_sdiff.mp hu).2 (simple_sub hw)) ((dist_comm _ _).trans e)
        (G.rimGap.rim_one (simple_sub hw))
      omega
    rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    have := G.M.degree (show unused X D s ⊆ X from unused_subset) x
    omega
  have h := sum_le_sum (s:=unused X D s) hh
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr multi_sub] at h
  have hm := G.rest_min
  rw [split_rest X D s G.M.pos,between_comm,between_sum _ _ (simpleRim X D s) _ simple_sub,
    between_comm (simpleRim X D s)] at hm
  have k := bound_between (A:=rim X D s \ simpleRim X D s)
    (fun _ hw => G.rimGap.rim_one (mem_sdiff.mp hw).1)
  have hl : (rim X D s \ simpleRim X D s).card + (simpleRim X D s).card =
      (rim X D s).card := card_sdiff_add_card_eq_card simple_sub
  have he := between_self (unused X D s) G.M.pos
  have hi := G.simple_bound
  unfold betweenCount at *
  omega
end

-- SupportPath
section
structure SupportPath (X : Finset Pt) (D s l : ℝ) (x w p : Pt) : Prop where
  hx : x ∈ multiU X D s l
  hw : w ∈ simpleRim X D s
  hp : p ∈ X
  xw : dist x w = l
  wp : dist w p = s

namespace SupportPath
variable (P : SupportPath X D s l x w p)
include P

lemma xu : x ∈ unused X D s := multi_sub P.hx
lemma xx : x ∈ X := multi_X P.hx
lemma wx : w ∈ X := simple_X P.hw
lemma owner : p ∈ rimOwners X D s := mem_linked.mpr ⟨P.hp,w,P.hw,(dist_comm _ _).trans P.wp⟩

lemma lower : s-l ≤ dist x p := by
  linarith only [P.xw,P.wp,dist_triangle w x p,dist_comm w x]

lemma upper (H : Third X D s t) : dist x p ≤ t := H.unused_le P.xu P.hp

lemma other : ∃ z q, SupportPath X D s l x z q ∧ w ≠ z := by
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp
    (show 1 < (shell (simpleRim X D s) x l).card from (mem_heavy.mp P.hx).2)
  obtain ⟨z,hz,hn⟩ : ∃ z ∈ shell (simpleRim X D s) x l, w ≠ z := by
    by_cases h : w = a
    · exact ⟨b,hb,h ▸ hn⟩
    exact ⟨a,ha,h⟩
  obtain ⟨q,hq,hzq⟩ := simple_owner (shell_sub hz)
  exact ⟨z,q,⟨P.hx,shell_sub hz,hq,(mem_shell.mp hz).2,hzq⟩,hn⟩

lemma length (N : NarrowRim X D s t l) (Q : SupportPath X D s l x z q) (hn : w ≠ z) :
    0.866*t ≤ dist p q := by
  have hpq : p ≠ q := by
    rintro rfl
    exact hn (N.distinct P.xu P.wx Q.wx P.hp P.xw Q.xw P.wp Q.wp)
  have hwq := N.cap_t P.wx Q.hp
    ((N.rest_limit (rim_sub (simple_sub P.hw)) Q.hp).lt_of_ne
      (fun he => hpq (simple_unique P.hw P.hp Q.hp P.wp he)))
  have hzp := N.cap_t Q.wx P.hp
    ((N.rest_limit (rim_sub (simple_sub Q.hw)) P.hp).lt_of_ne
      (fun he => hpq (simple_unique Q.hw P.hp Q.hp he Q.wp)))
  have h := cross_product_lower rfl P.wp Q.wp hwq hzp
  have hh : dist w z ≤ 2*l := by linarith only [P.xw,Q.xw,dist_triangle w x z,dist_comm w x]
  have ht : 1.732 ≤ Real.sqrt 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  apply le_of_mul_le_mul_right _ N.M.pos
  linarith only [h,N.margin,mul_le_mul_of_nonneg_right hh (dist_nonneg (x:=p) (y:=q)),
    mul_le_mul_of_nonneg_right ht (mul_pos N.tpos N.M.pos).le,sq_nonneg l]

lemma orientation (N : NarrowRim X D s t l) :
    ∃ e : ℝ, e^2 = 1 ∧ ∀ y v, SupportPath X D s l y v p → x ≠ y → Spin e x p y := by
  obtain ⟨z,q,Q,hn⟩ := P.other
  have hp : 0 < dist x p := lt_of_lt_of_le (by have := N.tpos;positivity) (N.large.trans P.lower)
  have hq : 0 < dist x q := lt_of_lt_of_le (by have := N.tpos;positivity) (N.large.trans Q.lower)
  have hh := N.far_cos P.lower (P.upper N.toThird) Q.lower (Q.upper N.toThird)
    (P.length N Q hn) (N.bound _ P.hp _ Q.hp)
  have ht := turn_far hh
  obtain ⟨e,he,h⟩ := dir_of_ne (abs_pos.mp (lt_of_lt_of_le (by positivity) ht))
  refine ⟨e,he,?_⟩
  intro y v R hxy
  have h₁ := N.M.le P.xx R.xx hxy
  have h₂ := N.unused_le P.xu R.xx
  have h₃ := N.near_cos P.lower (P.upper N.toThird) R.lower (R.upper N.toThird) h₁ h₂
  have h₄ := N.lower_cos Q.lower (N.unused_le R.xu Q.hp) h₁
  exact transfer_sign he h (large_angles (dist_pos.mp hp) (dist_pos.mp hq) hxy hh h₃ h₄)

end SupportPath

def supportLinks (X : Finset Pt) (D s l : ℝ) (p : Pt) :=
  (links (multiU X D s l) (simpleRim X D s) l).filter fun m => SupportPath X D s l m.1 m.2 p

lemma NarrowRim.support_two (N : NarrowRim X D s t l) (p : Pt) :
    (supportLinks X D s l p).card ≤ 2 := by
  have h : (supportLinks X D s l p).card ≤ ({1,-1} : Finset ℝ).card := by
    apply relation_bound (fun m e => ∀ y v, SupportPath X D s l y v p → m.1 ≠ y → Spin e m.1 p y)
    · intro m hm
      obtain ⟨e,he,h⟩ := (show SupportPath X D s l m.1 m.2 p from (mem_filter.mp hm).2).orientation N
      exact ⟨e,by simpa using sq_eq_one_iff.mp he,h⟩
    intro m hm n hn e _ h k
    have P : SupportPath X D s l m.1 m.2 p := (mem_filter.mp hm).2
    have Q : SupportPath X D s l n.1 n.2 p := (mem_filter.mp hn).2
    have hh : m.1 = n.1 := by
      by_contra hne
      exact (h _ _ Q hne).skew (k _ _ P (Ne.symm hne)).rot.rot
    exact Prod.ext hh (N.distinct P.xu P.wx Q.wx P.hp P.xw (hh ▸ Q.xw) P.wp Q.wp)
  exact h.trans card_le_two
end

-- LowMinimum
section
theorem NarrowRim.impossible (N : NarrowRim X D s t l) : False := by
  have hs : links (multiU X D s l) (simpleRim X D s) l ⊆
      (rimOwners X D s).biUnion (supportLinks X D s l) := by
    intro m hm
    obtain ⟨hx,hw,h⟩ := mem_links.mp hm
    obtain ⟨p,hp,hwp⟩ := simple_owner hw
    have P : SupportPath X D s l m.1 m.2 p := ⟨hx,hw,hp,h,hwp⟩
    exact mem_biUnion.mpr ⟨p,P.owner,mem_filter.mpr ⟨hm,P⟩⟩
  have hh := ((card_le_card hs).trans card_biUnion_le).trans
    (sum_le_sum (fun p _ => N.support_two p))
  rw [links_card,sum_const,smul_eq_mul] at hh
  have := N.multi_required
  omega

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma no_fixed : fixedHubs X D s = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨b,c,z,F⟩ := (mem_filter.mp ha).2
  obtain ⟨l,M⟩ := G.minimal
  have K : LowSmall X D s t l := ⟨G,M,F.thin.smaller M.pos (M.le F.xa F.xz F.az)⟩
  exact (K.mark_margin F).impossible

lemma no_corner (F : FixedCorner X D s a b c z) : False := by
  have := F.marked
  rw [G.no_fixed] at this
  exact notMem_empty _ this

lemma largest_gap (M : Minimal X l) (L : Thin D s l) :
    s^2-t^2 ≤ Real.sqrt 3*t*l+l^2 := by
  exact le_of_not_gt fun hm => NarrowRim.impossible ⟨⟨G,M,L⟩,hm⟩

lemma min_gt (M : Minimal X l) : D-s < l := by
  by_contra! h
  have ht : Real.sqrt 3 ≤ 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hm := (sq_le_sq₀ M.pos.le (sub_nonneg.mpr G.gap.le)).mpr h
  have L : Thin D s l := ⟨G.positive,G.gap,M.pos,by
    linarith only [hm,mul_le_mul_of_nonneg_left h G.positive.le,
      mul_le_mul_of_nonneg_right ht (mul_pos G.positive M.pos).le]⟩
  have K : LowSmall X D s t l := ⟨G,M,L⟩
  linarith only [G.largest_gap M L,K.extra,hm,mul_le_mul_of_nonneg_left h
    (mul_nonneg (Real.sqrt_nonneg 3) G.tpos.le)]

lemma isolation (he : e^2=1) :
    (unused X D s).card + extrasD X D + missVV X D s e + missVR X D s e < isolatedD X D := by
  have h := G.savings he
  rw [G.no_fixed,card_empty] at h
  have := G.many
  omega

lemma has_isolated : 1 ≤ isolatedD X D := by
  have := G.isolation (by norm_num : (1:ℝ)^2=1)
  omega

lemma two_components : 2 ≤ components X D := by
  by_cases h : (hubs X D).Nonempty
  · exact lt_of_le_of_lt G.has_isolated (G.isolated_lt h)
  have hn : tipsD X D = active X D := by simp [tipsD,not_nonempty_iff_eq_empty.mp h]
  have he := G.ends_count
  rw [not_nonempty_iff_eq_empty.mp h,hn,show betweenCount ∅ (active X D) D = 0 by
    simp [betweenCount]] at he
  have := G.isolated_bound
  have := G.endpoints
  omega

end LowThird
end

-- LowSeparation
section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma thin_bound (M : Minimal X l) (L : Thin D s l) :
    D^2-s^2 < l^2+(Real.sqrt 3*t+2*(D-s))*l := by
  have K : LowSmall X D s t l := ⟨G,M,L⟩
  linarith only [G.largest_gap M L,K.shift,
    mul_lt_mul_of_pos_left (G.min_gt M) (sub_pos.mpr G.gap)]

lemma separation (M : Minimal X l) :
    D^2-s^2 < l^2+Real.sqrt (4*s^2-t^2)*l := by
  have ht := G.tpos
  have hg := sub_pos.mpr G.gap
  have hs := G.positive
  have hr := (sq_lt_sq₀ ht.le hs.le).mpr G.lt
  have he := Real.sq_sqrt (show 0 ≤ 4*s^2-t^2 by linarith only [hr,sq_nonneg s])
  by_cases h : l^2+Real.sqrt 3*s*l ≤ D^2-s^2
  · have L : Thin D s l := ⟨hs,G.gap,M.pos,h⟩
    have K : LowSmall X D s t l := ⟨G,M,L⟩
    have hb : Real.sqrt 3*t+2*(D-s) < Real.sqrt (4*s^2-t^2) := by
      apply (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      linarith only [he,K.extra,congrArg (fun u => u*t^2)
        (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
    exact (G.thin_bound M L).trans (by gcongr; exact M.pos)
  have hb : Real.sqrt 3*s < Real.sqrt (4*s^2-t^2) := by
    apply (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [he,hr]
  linarith only [lt_of_not_ge h,mul_lt_mul_of_pos_right hb M.pos]

end LowThird
end

-- OuterWindow
section
/-- The arc past a partner of the first point. -/
structure Past (C : Finset Pt) (e : ℝ) (a x : Pt) : Prop where
  sign : e^2=1
  right : x ∈ C
  no : ¬ Base C a x
  witness : ∃ u, Base C a u ∧ Spin e a u x

namespace Past
variable (F : Past C e a x)
include F

lemma left : a ∈ C := F.witness.choose_spec.1.left
lemma ne : a ≠ x := F.witness.choose_spec.2.ac

lemma across (B : Base C x q) : Spin e x a q := by
  obtain ⟨u,H,h⟩ := F.witness
  by_cases hu : u = q
  · subst u; exact h.rot.rot
  have hh := spin_neg.mp (H.cross B (sign_neg F.sign) h.rev (by rintro rfl;exact F.no B.flip) hu)
  exact (H.held.spin H.left B.right H.right F.right hh h).rot.rot

lemma rev (P : Paired C) : Past C (-e) x a := by
  obtain ⟨q,B⟩ := P.pair F.right
  exact ⟨sign_neg F.sign,F.left,fun h => F.no h.flip,q,B,(F.across B).rev⟩

lemma before (K : Step C e b x) : Spin e a b x := by
  apply (K.side F.left _ F.ne.symm).rot.rot
  rintro rfl
  obtain ⟨u,B,h⟩ := F.witness
  exact K.skip B.right h

lemma rank (P : Paired C) (K : Step C e b x) :
    Base C a b ∨ (Past C e a b ∧ dist a x < dist a b) ∨
      ∃ u, Base C a u ∧ dist a u = dist a b := by
  by_cases h : Base C a b
  · exact .inl h
  obtain ⟨u,B,h₁⟩ := F.witness
  have h₂ := F.before K
  have hu : u ≠ b := by rintro rfl; exact h B
  have h₃ := (P.held.spin_or F.sign F.left B.right K.left B.ne h₂.ab hu).resolve_right
    (fun hh => K.skip B.right (P.held.mid_spin F.left K.left B.right K.right hh h₁))
  rcases (B.left_le K.left).eq_or_lt with he|hl
  · exact .inr (.inr ⟨u,B,he.symm⟩)
  exact .inr (.inl ⟨⟨F.sign,K.left,h,u,B,h₃⟩,
    (P.toMutual.incline_dir F.left B.right K.left F.right h₃ h₂ ⟨u,B.right,hl⟩).resolve_left
      hl.not_gt⟩)

lemma earlier (K : Step C e b x) (h : ¬ Base C a b) : Past C e a b := by
  obtain ⟨u,B,h₁⟩ := F.witness
  have h₂ := F.before K
  have hu : u ≠ b := by rintro rfl; exact h B
  exact ⟨F.sign,K.left,h,u,B,(K.held.spin_or F.sign F.left B.right K.left B.ne h₂.ab hu).resolve_right
    (fun hh => K.skip B.right (K.held.mid_spin F.left K.left B.right K.right hh h₁))⟩

end Past

lemma Paired.orient (P : Paired C) (ha : a ∈ C) (hx : x ∈ C) (hn : a ≠ x)
    (h : ¬ Base C a x) (he : e^2=1) : Past C e a x ∨ Past C e x a := by
  obtain ⟨u,B⟩ := P.pair ha
  have hu : u ≠ x := by rintro rfl; exact h B
  rcases P.held.spin_or he ha B.right hx B.ne hn hu with h₁|h₁
  · exact .inl ⟨he,hx,h,u,B,h₁⟩
  have F : Past C (-e) a x := ⟨sign_neg he,hx,h,u,B,h₁.rev⟩
  exact .inr (by simpa using F.rev P)

lemma Paired.retreat (P : Paired C) (he : e^2=1) (hx : x ∈ C) : ∃ b, Step C e b x := by
  obtain ⟨b,K⟩ := P.advance (sign_neg he) hx
  exact ⟨b,by simpa using K.rev⟩
end

-- OuterNext
section
namespace Top
variable (T : Top X D s)
include T

lemma outer_inner_base (ha : a ∈ innerEnds X D s) (hb : b ∈ innerEnds X D s)
    (h : dist a b = s) : Base (outer X D s) a b :=
  ⟨T.outer_held,inner_outer ha,inner_outer hb,ne_of_length h T.positive,
    fun _ hx => (T.rest_limit (inner_rest ha) (outer_X hx)).trans_eq h.symm,
    fun _ hx => (T.rest_limit (inner_rest hb) (outer_X hx)).trans_eq h.symm⟩

lemma nonbase_s (F : Past (outer X D s) e a x) (h : dist a x = s) :
    a ∈ active X D ∨ x ∈ active X D := by
  rcases mem_union.mp F.left with ha|ha
  · exact .inl ha
  exact .inr ((mem_union.mp F.right).resolve_right fun hx => F.no (T.outer_inner_base ha hx h))

lemma pin_window (ha : a ∈ active X D) (F : Past (outer X D s) e a x)
    (L : Step (outer X D s) e a p) (K : Step (outer X D s) e b x) (h : dist a x = s) :
    Base (outer X D s) a b ∧ Base (outer X D s) p x := by
  obtain ⟨u,B,ht⟩ := F.witness
  obtain ⟨c,G,Q⟩ := T.follow_dir ha F.right h B F.sign ht
  have hc := Q.rev.unique K.rev
  subst c
  refine ⟨G.toBase,?_⟩
  by_cases H : Tip (outer X D s) e b a
  · obtain ⟨q,J⟩ := Seam.next_jump ⟨G,H⟩ T.outer_paired L
    have hq := J.other.unique K
    subst q;exact J.finish.toBase
  have A := T.follow_fan ha h G.toBase K L (G.toBase.flip.after T.outer_paired L H)
  exact T.bar_base T.outer_held outer_X L.right K.right A.by'

lemma window_s (F : Past (outer X D s) e a x)
    (L : Step (outer X D s) e a p) (K : Step (outer X D s) e b x) (h : dist a x = s) :
    Base (outer X D s) a b ∧ Base (outer X D s) p x := by
  rcases T.nonbase_s F h with ha|hx
  · exact T.pin_window ha F L K h
  obtain ⟨B,H⟩ := T.pin_window hx (F.rev T.outer_paired) K.rev L.rev ((dist_comm _ _).trans h)
  exact ⟨H.flip,B.flip⟩

end Top

namespace Third
variable (G : Third X D s t)
include G

lemma toward_base (F : Past (outer X D s) e a x) (K : Step (outer X D s) e b x)
    (h : t ≤ dist a x) (hn : ¬ Base (outer X D s) a b) : dist a b = s := by
  have hu := G.cap _ (outer_X F.left) _ (outer_X K.left) fun hd =>
    hn (G.bar_base G.outer_held outer_X F.left K.left hd)
  apply G.next (outer_X F.left) (outer_X K.left) hu
  rcases (F.rank G.outer_paired K).resolve_left hn with ⟨_,hh⟩|⟨u,B,hu⟩
  · exact h.trans_lt hh
  rw [← hu]
  rcases mem_union.mp F.left with ha|ha
  · exact G.lt.trans (G.gap.trans_eq (G.outer_D ha B).symm)
  exact G.lt.trans_eq (G.inner_mate ha B).2.symm

lemma toward_edge (F : Past (outer X D s) e a x) (L : Step (outer X D s) e a p)
    (K : Step (outer X D s) e b x) (h : t ≤ dist a x) (hn : ¬ Base (outer X D s) a b) :
    Base (outer X D s) p b := by
  obtain ⟨u,Q⟩ := G.outer_paired.retreat F.sign K.left
  exact (G.window_s (F.earlier K hn) L Q (G.toward_base F K h hn)).2

end Third
end

-- Frame
section
lemma Paired.cross_next (P : Paired C) (L : Step C e a p) (K : Step C e b x)
    (B : Base C a b) (h₁ : ¬ Base C a x) (h₂ : ¬ Base C p b) : Jump C e a p b x := by
  have F : Tip C e a b := by
    by_contra h
    exact h₁ (B.after P K h)
  rcases F.next_case P L with F'|⟨q,J⟩
  · exact (h₂ F'.toBase).elim
  have hq := J.other.unique K
  exact hq ▸ J

/-- An edge reaching beyond a base, seen from the first vertex. -/
def FrameWing (C : Finset Pt) (e s : ℝ) (a b : Pt) :=
  Base C a b ∨ Past C e a b ∧ dist a b = s

/-- A long edge joining the predecessor of p and successor of b. -/
structure Frame (C : Finset Pt) (e s t : ℝ) (p b a x : Pt) : Prop where
  base : Base C p b
  first : Step C e a p
  last : Step C e b x
  left : FrameWing C e s a b
  right : FrameWing C (-e) s x p
  long : dist a x = s ∨ dist a x = t

lemma Frame.rev (H : Frame C e s t p b a x) : Frame C (-e) s t b p x a :=
  ⟨H.base.flip,H.last.rev,H.first.rev,H.right,by simpa using H.left,by rw [dist_comm];exact H.long⟩

lemma Frame.unique (H : Frame C e s t p b a x) (F : Frame C e s t p b u v) :
    a=u ∧ x=v := ⟨H.first.rev.unique F.first.rev,H.last.unique F.last⟩

namespace Third
variable (G : Third X D s t)
include G

lemma wing (F : Past (outer X D s) e a x) (K : Step (outer X D s) e b x) (h : t ≤ dist a x) :
    FrameWing (outer X D s) e s a b := by
  by_cases H : Base (outer X D s) a b
  · exact .inl H
  exact .inr ⟨F.earlier K H,G.toward_base F K h H⟩

lemma frame (F : Past (outer X D s) e a x) (h : dist a x = s ∨ dist a x = t) :
    (∃ p b, Jump (outer X D s) e a p b x) ∨
    ∃ p b, Frame (outer X D s) e s t p b a x := by
  obtain ⟨p,L⟩ := G.outer_paired.advance F.sign F.left
  obtain ⟨b,K⟩ := G.outer_paired.retreat F.sign F.right
  have ht : t ≤ dist a x := h.elim (fun h => G.lt.le.trans_eq h.symm) (fun h => h.ge)
  by_cases B : Base (outer X D s) p b
  · exact .inr ⟨p,b,B,L,K,G.wing F K ht,G.wing (F.rev G.outer_paired) L.rev
      (by rw [dist_comm];exact ht),h⟩
  have H : Base (outer X D s) a b := by
    by_contra hn
    exact B (G.toward_edge F L K ht hn)
  exact .inl ⟨p,b,G.outer_paired.cross_next L K H F.no B⟩

end Third
end

-- LongPairs
section
def longPairs (C : Finset Pt) (s t : ℝ) := links C C s ∪ links C C t

@[simp] lemma mem_longPairs : o ∈ longPairs C s t ↔
    o.1 ∈ C ∧ o.2 ∈ C ∧ (dist o.1 o.2 = s ∨ dist o.1 o.2 = t) := by
  simp only [longPairs,mem_union,mem_links];tauto

lemma long_count (C : Finset Pt) (hs : 0 < s) (ht : 0 < t) (hl : t < s) :
    (longPairs C s t).card = 2*distMult C s+2*distMult C t := by
  have h : Disjoint (links C C s) (links C C t) := disjoint_left.mpr fun _ h k =>
    hl.ne ((mem_links.mp k).2.2.symm.trans (mem_links.mp h).2.2)
  rw [longPairs,card_union_of_disjoint h,links_twice C hs,links_twice C ht]

def framePairs (C : Finset Pt) (e s t : ℝ) :=
  (longPairs C s t).filter fun o => ∃ p b, Frame C e s t p b o.1 o.2

def frameBases (C : Finset Pt) (e s t : ℝ) :=
  (bases C).filter fun o => ∃ a x, Frame C e s t o.1 o.2 a x

@[simp] lemma mem_frameBases : o ∈ frameBases C e s t ↔ ∃ a x, Frame C e s t o.1 o.2 a x :=
  ⟨fun h => (mem_filter.mp h).2,by rintro ⟨a,x,F⟩;exact mem_filter.mpr ⟨mem_bases.mpr F.base,a,x,F⟩⟩

lemma frame_count (C : Finset Pt) (e s t : ℝ) :
    (framePairs C e s t).card ≤ (frameBases C e s t).card := by
  apply relation_bound (fun m n => Frame C e s t n.1 n.2 m.1 m.2)
  · intro m hm
    obtain ⟨p,b,F⟩ := (mem_filter.mp hm).2
    exact ⟨(p,b),mem_frameBases.mpr ⟨m.1,m.2,F⟩,F⟩
  intro m _ n _ k _ H F
  exact Prod.ext (H.unique F).1 (H.unique F).2

def jumpPairs (C : Finset Pt) (e s t : ℝ) :=
  (longPairs C s t).filter fun o => ∃ p b, Jump C e o.1 p b o.2

def shortJumps (C : Finset Pt) (e t : ℝ) :=
  (jumps C e C C).filter fun o => ∃ b x, Jump C e o.1 o.2 b x ∧ dist o.1 x < t

lemma jump_count (C : Finset Pt) (e : ℝ) (hl : t < s) :
    (jumpPairs C e s t).card + (shortJumps C e t).card ≤ (jumps C e C C).card := by
  have hs : shortJumps C e t ⊆ jumps C e C C := filter_subset _ _
  rw [← Nat.le_sub_iff_add_le (card_le_card hs),← card_sdiff_of_subset hs]
  apply relation_bound (fun m n => m.1=n.1 ∧ ∃ b, Jump C e m.1 n.2 b m.2)
  · intro m hm
    obtain ⟨hu,p,b,J⟩ := mem_filter.mp hm
    refine ⟨(m.1,p),mem_sdiff.mpr ⟨J.mem J.edge.left J.edge.right,?_⟩,rfl,b,J⟩
    intro h
    obtain ⟨v,x,G,h⟩ := (mem_filter.mp h).2
    have hx := (J.unique G).2
    change dist m.1 x < t at h
    rw [← hx] at h
    rcases (mem_longPairs.mp hu).2.2 with h'|h' <;> linarith only [h,h',hl]
  rintro m _ n _ k _ ⟨h,b,J⟩ ⟨g,v,K⟩
  have h₁ := h.trans g.symm
  rw [h₁] at J
  exact Prod.ext h₁ (J.unique K).2
end

-- FrameCount
section
namespace Third
variable (G : Third X D s t)
include G

lemma outer_cases (ha : a ∈ outer X D s) (hx : x ∈ outer X D s)
    (h : dist a x = s ∨ dist a x = t) (he : e^2=1) :
    (a,x) ∈ links (innerEnds X D s) (innerEnds X D s) s ∨
    (a,x) ∈ framePairs (outer X D s) e s t ∪ jumpPairs (outer X D s) e s t ∨
    (x,a) ∈ framePairs (outer X D s) e s t ∪ jumpPairs (outer X D s) e s t := by
  by_cases B : Base (outer X D s) a x
  · rcases mem_union.mp ha with hv|hr
    · have hh := G.outer_D hv B
      rcases h with k|k <;> linarith only [hh,k,G.gap,G.lt]
    exact .inl (mem_links.mpr ⟨hr,G.inner_mate hr B⟩)
  have hh {a x : Pt} (F : Past (outer X D s) e a x) (h : dist a x = s ∨ dist a x = t) :
      (a,x) ∈ framePairs (outer X D s) e s t ∪ jumpPairs (outer X D s) e s t := by
    have hm : (a,x) ∈ longPairs (outer X D s) s t := mem_longPairs.mpr ⟨F.left,F.right,h⟩
    rcases G.frame F h with j|f
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,j⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hm,f⟩)
  have hn : a ≠ x := h.elim (fun k => ne_of_length k G.positive) (fun k => ne_of_length k G.tpos)
  exact .inr ((G.outer_paired.orient ha hx hn B he).imp (fun F => hh F h)
    (fun F => hh F (by rw [dist_comm];exact h)))

lemma long_outer (he : e^2=1) :
    distMult (outer X D s) s + distMult (outer X D s) t +
      (shortJumps (outer X D s) e t).card + distMult (rest X D) s ≤
    2*components X D + 2*(innerEnds X D s).card +
      (frameBases (outer X D s) e s t).card := by
  let C := outer X D s
  let A := framePairs C e s t ∪ jumpPairs C e s t
  have hs : longPairs C s t ⊆ links (innerEnds X D s) (innerEnds X D s) s ∪ (A ∪ A.image Prod.swap) := by
    rintro ⟨a,x⟩ h
    obtain ⟨ha,hx,h⟩ := mem_longPairs.mp h
    rcases G.outer_cases ha hx h he with b|u|v
    · exact mem_union_left _ b
    · exact mem_union_right _ (mem_union_left _ u)
    exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(x,a),v,rfl⟩))
  have k := (card_le_card hs).trans (card_union_le _ _)
  rw [long_count C G.positive G.tpos G.lt,links_twice _ G.positive,
    show distMult (innerEnds X D s) s = distMult (rest X D) s from active_eq _ _] at k
  have hu := (card_union_le A (A.image Prod.swap)).trans (Nat.add_le_add_left card_image_le A.card)
  have hs' : C ∩ exposedSides C e = exposedSides C e := inter_eq_right.mpr fun x hx =>
    (mem_exposed.mp hx).choose_spec.left
  have hh := jump_count C e G.lt
  rw [jumps_count G.outer_paired,hs',exposed_size] at hh
  have z := G.outer_count he
  rw [G.component_count he] at z
  have hA : A.card ≤ (frameBases C e s t).card + (jumpPairs C e s t).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (frame_count C e s t) _)
  unfold C at *
  omega

end Third
end

-- InnerFrame
section
lemma Paired.step_miss (P : Paired C) (B : Base C a b) (L : Step C e b x)
    (hn : ¬ Base C a x) : Tip C e a b := by
  by_contra h
  exact hn (B.after P L h)

lemma Frame.step_left (H : Frame C e s t p b a x) (P : Paired C) :
    Spin e a p b := by simpa using (P.skip_base H.first.rev H.base).flip

lemma Frame.step_right (H : Frame C e s t p b a x) (P : Paired C) :
    Spin e p b x := (P.skip_base H.last H.base.flip).rot.rot

namespace Top
variable (T : Top X D s)
include T

lemma inner_wing (hb : b ∈ innerEnds X D s)
    (H : Frame (outer X D s) e s t p b a x)
    (hn : ¬ Base (outer X D s) a b) :
    a ∈ active X D ∧ dist a b = s ∧ ∃ y, Jump (outer X D s) e a p y b := by
  obtain ⟨F,h⟩ := H.left.resolve_left hn
  have ha := (T.nonbase_s F h).resolve_right (fun hv => active_inner_out hv hb)
  obtain ⟨y,K⟩ := T.outer_paired.retreat F.sign F.right
  have A := (T.window_s F H.first K h).1
  have hp := (T.inner_mate hb H.base.flip).1
  exact ⟨ha,h,y,T.outer_paired.cross_next H.first K A hn fun B =>
    active_inner_out (T.pin_partner (T.pin_partner ha A) B.flip) hp⟩

lemma twin_wing (hp : p ∈ innerEnds X D s) (hb : b ∈ innerEnds X D s)
    (H : Frame (outer X D s) e s t p b a x)
    (F : Frame (outer X D s) e s t b p y z) :
    a ∈ active X D ∧ dist a b = s ∧ Jump (outer X D s) e a p y b := by
  have mk : ¬ Base (outer X D s) a b := by
    intro B
    have h₁ : ¬Tip (outer X D s) (-e) b p :=
      (T.outer_paired.share_unique H.first.rev H.base).mp B
    have h₂ := (H.base.peer_tips H.first.rev.sign).resolve_right h₁
    have h₃ := mt (T.outer_paired.share_unique F.first.rev H.base.flip).mp
      (not_not.mpr h₂)
    obtain ⟨_,_,u,J⟩ := T.inner_wing hp F h₃
    exact h₁ J.finish
  obtain ⟨ha,h,u,J⟩ := T.inner_wing hb H mk
  have hu := J.other.rev.unique F.first.rev
  exact ⟨ha,h,hu ▸ J⟩

end Top
end

-- BothFrames
section
structure DoubleGap (X : Finset Pt) (D s t e : ℝ) (p b a y z x : Pt) : Prop where
  hp : p ∈ innerEnds X D s
  hb : b ∈ innerEnds X D s
  ha : a ∈ active X D
  hz : z ∈ active X D
  J : Jump (outer X D s) e a p y b
  K : Jump (outer X D s) e p z b x
  ab : dist a b = s
  yp : dist y p = s
  zb : dist z b = s
  xp : dist x p = s
  ax : dist a x = t
  yz : dist y z = t

namespace Third
variable (G : Third X D s t)
include G

lemma second_frame (ha : a ∈ active X D) (J : Jump (outer X D s) e a p y b)
    (H : Frame (outer X D s) e s t p b a x) : dist a x = t := by
  refine H.long.resolve_left fun h => ?_
  have hax := ne_of_length h G.positive
  have h₁ := (H.last.side J.edge.left J.across.ac.symm hax.symm).rot.rot
  have h₂ := G.outer_held.spin J.edge.left J.start.right J.other.right H.last.right J.across h₁
  exact H.last.ne ((G.follow_tip ha H.last.right h J.start h₂).unique J.other).symm

lemma double_gap (hp : p ∈ innerEnds X D s) (hb : b ∈ innerEnds X D s)
    (H : Frame (outer X D s) e s t p b a x)
    (F : Frame (outer X D s) e s t b p y z) : DoubleGap X D s t e p b a y z x := by
  obtain ⟨ha,h₁,J⟩ := G.twin_wing hp hb H F
  obtain ⟨hy,h₂,_⟩ := G.twin_wing hb hp F H
  obtain ⟨hz,h₃,K⟩ := G.twin_wing hp hb F.rev H.rev
  obtain ⟨hx,h₄,_⟩ := G.twin_wing hb hp H.rev F.rev
  exact ⟨hp,hb,ha,hz,J,by simpa using K.rev,h₁,h₂,h₃,h₄,G.second_frame ha J H,
    G.second_frame hy J.swap F⟩

end Third

namespace DoubleGap
variable (H : DoubleGap X D s t e p b a y z x)
include H
lemma swap (G : Top X D s) : DoubleGap X D s t e b p y a x z :=
  ⟨H.hb,H.hp,G.pin_partner H.ha H.J.start.toBase,G.pin_partner H.hz H.K.finish.toBase,
    H.J.swap,H.K.swap,H.yp,H.ab,H.xp,H.zb,H.yz,H.ax⟩
lemma rev : DoubleGap X D s t (-e) p b z x a y :=
  ⟨H.hp,H.hb,H.hz,H.ha,H.K.rev,H.J.rev,H.zb,H.xp,H.ab,H.yp,
    (dist_comm _ _).trans H.yz,(dist_comm _ _).trans H.ax⟩
lemma ay (G : Top X D s) : dist a y = D := G.outer_D H.ha H.J.start.toBase
lemma zx (G : Top X D s) : dist z x = D := G.outer_D H.hz H.K.finish.toBase
lemma pb (G : Top X D s) : dist p b = s := (G.inner_mate H.hp H.K.start.toBase).2
lemma az : a ≠ z := by
  rintro rfl
  exact H.K.front.skew H.J.back.rot
lemma yx (G : Top X D s) : y ≠ x := (H.swap G).az
end DoubleGap
end

-- GapAxis
section
lemma equal_cross_axis (haz : dist a z ≤ D) (hyx : dist y x ≤ D)
    (ht : 0 < t) (hd : t < D) (hn : a ≠ z)
    (hay : dist a y = D) (hzx : dist z x = D) (hax : dist a x = t) (hzy : dist z y = t)
    (hp : dist y p = dist x p) : dist a p = dist z p := by
  have H := along_eq a z y
  have K := along_eq a z x
  have Hy := coords a z y
  have Kx := coords a z x
  rw [hay,hzy] at H
  rw [hax,hzx] at K
  rw [hay] at Hy
  rw [hax] at Kx
  have he : along a z y+along a z x=dist a z^2 := by linarith only [H,K]
  have hf : along a z y-along a z x=D^2-t^2 := by linarith only [H,K]
  have hh : turn a z y^2 = turn a z x^2 := by
    linarith only [Hy,Kx,congrArg (fun u => (along a z y-along a z x)*u) he,
      congrArg (fun u => u*dist a z^2) hf]
  have hl : turn a z y = turn a z x := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with hh|hh
    · exact hh
    have h := coords_dist a z y x
    rw [hh] at h Hy
    have hh' : 0 < dist a z^2 * (2*D^2+2*t^2-dist a z^2-dist y x^2) :=
      mul_pos (sq_pos_of_pos (dist_pos.mpr hn)) (by linarith only [sq_cap haz,sq_cap hyx,sq_pos_of_pos ht])
    linarith only [h,Hy,Kx,congrArg (fun u : ℝ => u^2) he,hh']
  have h₁ := coords_dist a z y p
  have h₂ := coords_dist a z x p
  rw [hl,hp] at h₁
  have h : (along a z y-along a z x)*(along a z y+along a z x-2*along a z p)=0 := by
    linarith only [h₁,h₂]
  rw [he,hf] at h
  have h' := (mul_eq_zero.mp h).resolve_left (sub_pos.mpr ((sq_lt_sq₀ ht.le (ht.trans hd).le).mpr hd)).ne'
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  linarith only [along_eq a z p,h']

lemma DoubleGap.reflect (H : DoubleGap X D s t e p b a y z x) (G : Third X D s t) :
    dist a p = dist z p :=
  equal_cross_axis (G.bound _ (active_sub H.ha) _ (active_sub H.hz))
    (G.bound _ (outer_X H.J.other.left) _ (outer_X H.K.other.right)) G.tpos
    (G.lt.trans G.gap) H.az (H.ay G.toTop) (H.zx G.toTop) H.ax ((dist_comm _ _).trans H.yz)
    (H.yp.trans H.xp.symm)
end

-- GapMetric
section
lemma gap_product_axis {W U V M N P Z : ℝ}
    (hw : 0 < W) (h₁ : 4*M^2 = U*(4*W-U)) (h₂ : 4*N^2 = V*(4*W-V))
    (h₃ : 2*W*P=U*V-4*M*N) (h₄ : W*Z = U*V) :
    P^2 = Z*(4*W-U-V+P) := by
  apply mul_left_cancel₀ (show 4*W^2 ≠ 0 by positivity)
  have he : (2*W*P-U*V)^2 = (U*(4*W-U))*(V*(4*W-V)) := by
    rw [h₃,← h₁,← h₂]
    ring
  linarith only [he,congrArg (fun w => 4*W*w*(4*W-U-V+P)) h₄]

namespace DoubleGap
variable (H : DoubleGap X D s t e p b a y z x) (G : Third X D s t)
include H G

lemma turn_eq : turn p b y = -turn p b x := by
  have h := (H.swap G.toTop).reflect G
  have hy : dist p y = dist p x := (dist_comm _ _).trans
    (H.yp.trans (H.xp.symm.trans (dist_comm _ _)))
  have he : along p b y = along p b x := by
    rw [dist_comm y b,dist_comm x b] at h
    have hh := along_eq p b y
    rw [hy,h] at hh
    linarith only [hh,along_eq p b x]
  have hu := coords p b y
  rw [hy,he] at hu
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (show turn p b y^2=turn p b x^2 by
    linarith only [hu,coords p b x])).resolve_left fun ht =>
      H.yx G.toTop (coord_inj H.K.start.ne he ht)

lemma metric :
    s^2*(D^2+t^2-2*s^2) = dist a p^2*dist y b^2 ∧
    (D^2-s^2)^2 = (D^2+t^2-2*s^2)*(4*s^2-dist a p^2-dist y b^2+(D^2-s^2)) := by
  have h := H.pb G.toTop
  have hu : 2*along p b a = dist a p^2 := by
    have hh := along_eq p b a
    rw [h,dist_comm p a,dist_comm b a,H.ab] at hh
    linarith only [hh]
  have hv : 2*along p b y = 2*s^2-dist y b^2 := by
    have hh := along_eq p b y
    rw [h,dist_comm p y,dist_comm b y,H.yp] at hh
    linarith only [hh]
  have hx : 2*along p b x = 2*s^2-dist y b^2 := by
    have hh := along_eq p b x
    rw [h,dist_comm p x,dist_comm b x,H.xp,← (H.swap G.toTop).reflect G] at hh
    linarith only [hh]
  have h₁ : 4*turn p b a^2 = dist a p^2*(4*s^2-dist a p^2) := by
    have hh := coords p b a
    rw [h,dist_comm p a] at hh
    linarith only [hh,congrArg (fun u : ℝ => u^2) hu]
  have h₂ : 4*turn p b y^2 = dist y b^2*(4*s^2-dist y b^2) := by
    have hh := coords p b y
    rw [h,dist_comm p y,H.yp] at hh
    linarith only [hh,congrArg (fun u : ℝ => u^2) hv]
  have k := coords_dist p b a y
  have l' := coords_dist p b a x
  rw [h,H.ay G.toTop] at k
  rw [h,H.ax,show turn p b x = -turn p b y by rw [H.turn_eq G,neg_neg]] at l'
  have h₃ : 2*s^2*(D^2-s^2) = dist a p^2*dist y b^2-4*turn p b a*turn p b y := by
    linarith only [k,h₁,h₂,congrArg (fun u : ℝ => u^2) (congrArg₂ (· - ·) hu hv)]
  have h₄ : s^2*(D^2+t^2-2*s^2) = dist a p^2*dist y b^2 := by
    linarith only [l',h₁,h₂,h₃,congrArg (fun u : ℝ => u^2) (congrArg₂ (· - ·) hu hx)]
  exact ⟨h₄,gap_product_axis (sq_pos_of_pos G.positive) h₁ h₂ h₃ h₄⟩

end DoubleGap
end

-- GapLow
section
namespace DoubleGap
variable (H : DoubleGap X D s t e p b a y z x) (G : Third X D s t)
include H G

lemma positive : 0 < D^2+t^2-2*s^2 := by
  apply pos_of_mul_pos_right _ (sq_nonneg s)
  rw [(H.metric G).1]
  exact mul_pos (sq_pos_of_pos (dist_pos.mpr H.J.edge.ne)) (sq_pos_of_pos (dist_pos.mpr H.J.other.ne))

lemma low : t < 2*s-D := by
  obtain ⟨hu,hv⟩ := H.metric G
  have h₁ := sq_cap (G.rest_limit (inner_rest H.hp) (active_sub H.ha))
  have h₂ := sq_cap (G.rest_limit (inner_rest H.hb) (outer_X H.J.other.left))
  rw [dist_comm] at h₁ h₂
  have he : dist a p^2+dist y b^2 ≤ s^2+(D^2+t^2-2*s^2) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos G.positive)
    linarith only [hu,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  have hl : 3*s^2 < 4*s^2-dist a p^2-dist y b^2+(D^2-s^2) := by
    linarith only [he,(sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt]
  have hf : (D+s)^2 < 6*s^2 := by
    have h : 2*D < 3*s := G.high
    linarith only [G.strong_ratio,mul_lt_mul_of_pos_right h G.positive]
  have h₃ : 0 < 2*s-D := by linarith only [G.high,G.positive]
  apply (sq_lt_sq₀ G.tpos.le h₃.le).mp
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 3*s^2 by positivity)
  linarith only [hv,mul_lt_mul_of_pos_left hl (H.positive G),
    mul_lt_mul_of_pos_right hf (sq_pos_of_pos (sub_pos.mpr G.gap))]

end DoubleGap
end

-- FramePairs
section
def innerFrames (X : Finset Pt) (D s t e : ℝ) :=
  links (innerEnds X D s) (innerEnds X D s) s ∩ frameBases (outer X D s) e s t

def pinFrames (X : Finset Pt) (D s t e : ℝ) :=
  bases (active X D) ∩ frameBases (outer X D s) e s t

def doubleFrames (X : Finset Pt) (D s t e : ℝ) :=
  innerFrames X D s t e ∩ (innerFrames X D s t e).image Prod.swap

def vacantFrames (X : Finset Pt) (D s t e : ℝ) :=
  links (innerEnds X D s) (innerEnds X D s) s \
    (innerFrames X D s t e ∪ (innerFrames X D s t e).image Prod.swap)

lemma innerFrames_sub : innerFrames X D s t e ⊆ links (innerEnds X D s) (innerEnds X D s) s :=
  inter_subset_left

@[simp] lemma mem_swap_image {S : Finset (Pt × Pt)} : o ∈ S.image Prod.swap ↔ o.swap ∈ S := by
  constructor
  · rintro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    simpa using hz
  exact fun h => mem_image.mpr ⟨o.swap,h,Prod.swap_swap _⟩

lemma innerFrames_swap :
    (innerFrames X D s t e).image Prod.swap ⊆ links (innerEnds X D s) (innerEnds X D s) s := by
  intro o ho
  obtain ⟨h,k,l⟩ := mem_links.mp (innerFrames_sub (mem_swap_image.mp ho))
  exact mem_links.mpr ⟨k,h,(dist_comm _ _).trans l⟩

namespace Third
variable (G : Third X D s t)
include G

lemma frame_sum (e : ℝ) :
    2*(innerFrames X D s t e).card + (vacantFrames X D s t e).card =
    2*distMult (rest X D) s + (doubleFrames X D s t e).card := by
  have h := card_union_add_card_inter (innerFrames X D s t e) ((innerFrames X D s t e).image Prod.swap)
  rw [card_image_of_injective _ Prod.swap_injective] at h
  unfold vacantFrames doubleFrames
  rw [card_sdiff_of_subset (union_subset innerFrames_sub innerFrames_swap),
    links_twice _ G.positive,show distMult (innerEnds X D s) s = distMult (rest X D) s from active_eq _ _]
  have u := card_le_card (union_subset (innerFrames_sub (X:=X) (D:=D) (s:=s) (t:=t) (e:=e))
    (innerFrames_swap (e:=e) (t:=t)))
  rw [links_twice _ G.positive,show distMult (innerEnds X D s) s = distMult (rest X D) s from active_eq _ _] at u
  omega

lemma double_of_mem (h : o ∈ doubleFrames X D s t e) :
    ∃ a y z x, DoubleGap X D s t e o.1 o.2 a y z x := by
  obtain ⟨h₁,h₂⟩ := mem_inter.mp h
  obtain ⟨hp,hb,_⟩ := mem_links.mp (innerFrames_sub h₁)
  obtain ⟨a,x,H⟩ := mem_frameBases.mp (mem_inter.mp h₁).2
  obtain ⟨y,z,F⟩ := mem_frameBases.mp (mem_inter.mp (mem_swap_image.mp h₂)).2
  exact ⟨a,y,z,x,G.double_gap hp hb H F⟩

lemma no_double (h : 2*s-D ≤ t) (e : ℝ) : doubleFrames X D s t e = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro o ho
  obtain ⟨a,y,z,x,H⟩ := G.double_of_mem ho
  exact h.not_gt (H.low G)

lemma outer_budget (he : e^2 = 1) :
    2*(distMult (outer X D s) s + distMult (outer X D s) t +
      (shortJumps (outer X D s) e t).card) + (vacantFrames X D s t e).card ≤
    4*components X D + 4*(innerEnds X D s).card + 2*(pinFrames X D s t e).card +
      (doubleFrames X D s t e).card := by
  have h : frameBases (outer X D s) e s t ⊆ pinFrames X D s t e ∪ innerFrames X D s t e := by
    intro o ho
    have hb := (mem_filter.mp ho).1
    rw [G.outer_bases] at hb
    exact (mem_union.mp hb).elim (fun h => mem_union_left _ (mem_inter.mpr ⟨h,ho⟩))
      (fun h => mem_union_right _ (mem_inter.mpr ⟨h,ho⟩))
  have := (card_le_card h).trans (card_union_le _ _)
  have := G.frame_sum e
  have := G.long_outer he
  omega

end Third
end

-- VacantFrame
section
namespace Jump
variable (J : Jump C e p z b x)
include J

lemma blocks (h : dist p x ≠ s) (F : Frame C e s t p b a y) : False := by
  have hy := F.last.unique J.other
  subst y
  rcases F.right with B|⟨_,k⟩
  · exact J.swap.not_bp B.flip
  exact h ((dist_comm _ _).trans k)

lemma obstruct (h : dist p x ≠ s) (k : dist b z ≠ s) (he : f^2=1) :
    (p,b) ∉ frameBases C f s t ∧ (b,p) ∉ frameBases C f s t := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (he.trans J.edge.sign.symm) with rfl|rfl
  · constructor
    · intro u; obtain ⟨_,_,F⟩ := mem_frameBases.mp u; exact J.blocks h F
    intro u; obtain ⟨_,_,F⟩ := mem_frameBases.mp u; exact J.swap.blocks k F
  constructor
  · intro u; obtain ⟨_,_,F⟩ := mem_frameBases.mp u; exact J.swap.blocks k (by simpa using F.rev)
  intro u; obtain ⟨_,_,F⟩ := mem_frameBases.mp u; exact J.blocks h (by simpa using F.rev)

end Jump

def silentSteps (X : Finset Pt) (D s e : ℝ) :=
  (jumps (outer X D s) e (innerEnds X D s) (outer X D s)).filter fun o =>
    ∃ b x, Jump (outer X D s) e o.1 o.2 b x ∧ dist o.1 x ≠ s ∧ dist b o.2 ≠ s

namespace Third
variable (G : Third X D s t)
include G

lemma silent_count (e : ℝ) (hf : f^2=1) :
    (silentSteps X D s e).card ≤ (vacantFrames X D s t f).card := by
  apply relation_bound fun m n => m.1=n.1 ∧ Step (outer X D s) e m.1 m.2
  · intro m hm
    obtain ⟨h,b,x,J,k,l⟩ := mem_filter.mp hm
    have hp := (mem_jumps.mp h).1
    obtain ⟨h₁,h₂⟩ := J.obstruct (t:=t) k l hf
    refine ⟨(m.1,b),mem_sdiff.mpr ⟨mem_links.mpr ⟨hp,G.inner_mate hp J.start.toBase⟩,?_⟩,
      rfl,J.edge⟩
    intro u
    exact (mem_union.mp u).elim (fun u => h₁ (mem_inter.mp u).2)
      (fun u => h₂ (mem_inter.mp (mem_swap_image.mp u)).2)
  rintro m _ n _ k _ ⟨h,H⟩ ⟨h',F⟩
  have hn := h.trans h'.symm
  rw [hn] at H
  exact Prod.ext hn (H.unique F)

lemma inside_silent (e : ℝ) : insideSteps X D s e ⊆ silentSteps X D s e := by
  intro m hm
  obtain ⟨hp,hz,b,x,J⟩ := mem_jumps.mp hm
  have hb := (G.inner_mate hp J.start.toBase).1
  have hx := (G.inner_mate hz J.finish.toBase).1
  exact mem_filter.mpr ⟨J.mem hp (inner_outer hz),b,x,J,
    fun h => J.swap.not_bp (G.outer_inner_base hp hx h),
    fun h => J.not_bp (G.outer_inner_base hb hz h)⟩

lemma inside_vacant (he : e^2=1) :
    (insideSteps X D s e).card ≤ (vacantFrames X D s t e).card :=
  (card_le_card (G.inside_silent e)).trans (G.silent_count e he)

end Third
end

-- HighFrame
section
structure HighThird (X : Finset Pt) (D s t : ℝ) : Prop extends Third X D s t where
  height : 2*s-D ≤ t

lemma Frame.monge (H : Frame C e s t p b a x) (P : Paired C) (hn : a ≠ x) :
    dist a x + dist p b < dist a b + dist p x := by
  have ht := H.step_left P
  have hu := (H.last.side H.first.left ht.ac.symm hn.symm).rot.rot
  exact P.held.outer_cost H.first.left H.first.right H.last.left H.last.right ht hu

lemma HighThird.paid (G : HighThird X D s t) (hp : p ∈ active X D)
    (H : Frame (outer X D s) e s t p b a x) :
    Base (outer X D s) a b ∨ Base (outer X D s) x p := by
  by_contra! h
  have h₁ := (H.left.resolve_left h.1).2
  have h₂ := (H.right.resolve_left h.2).2
  rw [dist_comm] at h₂
  have hx : t ≤ dist a x := H.long.elim (fun h => G.lt.le.trans_eq h.symm) (fun h => h.ge)
  have hn := dist_pos.mp (G.tpos.trans_le hx)
  linarith only [G.height,hx,H.monge G.outer_paired hn,h₁,h₂,G.outer_D hp H.base]

def extensions (C : Finset Pt) (e : ℝ) := bases C \ tips C e

@[simp] lemma mem_extensions : o ∈ extensions C e ↔ Base C o.1 o.2 ∧ ¬ Tip C e o.1 o.2 := by
  simp [extensions]

def continuations (C : Finset Pt) (e : ℝ) :=
  extensions C e ∩ (extensions C (-e)).image Prod.swap

@[simp] lemma mem_cont : o ∈ continuations C e ↔
    Base C o.1 o.2 ∧ ¬Tip C e o.1 o.2 ∧ ¬Tip C (-e) o.2 o.1 := by
  rw [continuations,mem_inter,mem_extensions,mem_swap_image,mem_extensions]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1.flip,h.2.2⟩⟩

lemma HighThird.frame_cover (G : HighThird X D s t) (e : ℝ) :
    pinFrames X D s t e ⊆ extensions (active X D) e ∪ (extensions (active X D) (-e)).image Prod.swap := by
  rintro ⟨p,b⟩ h
  obtain ⟨h,k⟩ := mem_inter.mp h
  have B := mem_bases.mp h
  obtain ⟨a,x,H⟩ := mem_frameBases.mp k
  rcases G.paid B.left H with F|F
  · exact mem_union_right _ (mem_swap_image.mpr (mem_extensions.mpr ⟨B.flip,fun h =>
      (G.outer_paired.share_unique H.first.rev H.base).mp F ((G.tip_outer B.right).mpr h)⟩))
  exact mem_union_left _ (mem_extensions.mpr ⟨B,fun h =>
    (G.outer_paired.share_unique H.last H.base.flip).mp F ((G.tip_outer B.left).mpr h)⟩)

lemma Top.extension_count (T : Top X D s) (he : e^2=1) :
    (extensions (active X D) e).card + 2*components X D = (active X D).card := by
  have h : tips (active X D) e ⊆ bases (active X D) :=
    fun _ k => mem_bases.mpr (mem_tips.mp k).toBase
  have k : (extensions (active X D) e).card + (tips (active X D) e).card =
      (bases (active X D)).card := card_sdiff_add_card_eq_card h
  rw [T.pins_paired.tips he,T.pin_edges,links_twice _ T.pos,active_eq] at k
  have := T.component_edges
  omega
end

-- FrameBudget
section
namespace Top
variable (T : Top X D s)
include T

lemma is_tipD (H : Tip (active X D) e a b) (F : Tip (active X D) (-e) a b) :
    a ∈ tipsD X D := by
  have all {x} (hx : x ∈ X) (hax : dist a x = D) : x=b := by
    by_contra h
    have B := T.pin_base (active_sub H.left) hx hax
    exact (H.last B h).skew (spin_neg.mp (F.last B h))
  refine mem_sdiff.mpr ⟨H.left,fun h => ?_⟩
  obtain ⟨u,hu,v,hv,hn,hau,hav⟩ := hub_pair h
  exact hn ((all hu hau).trans (all hv hav).symm)

lemma tipD_both (ha : a ∈ tipsD X D) (B : Base (active X D) a b) (he : e^2=1) :
    Tip (active X D) e a b :=
  ⟨B,he,fun _ H hn => (hn (tipsD_unique ha (active_sub H.right) (active_sub B.right)
    (T.base_pin H) (T.base_pin B))).elim⟩

lemma hub_cont (ha : a ∈ hubs X D) (hb : b ∈ hubs X D) (h : dist a b = D)
    (he : e^2=1) :
    (a,b) ∈ continuations (active X D) e ∨ (b,a) ∈ continuations (active X D) e := by
  have B := T.pin_base (hubs_X ha) (hubs_X hb) h
  have hu (x : Tip (active X D) e a b) (y : Tip (active X D) (-e) a b) : False :=
    (mem_sdiff.mp (T.is_tipD x y)).2 ha
  have hv (x : Tip (active X D) e b a) (y : Tip (active X D) (-e) b a) : False :=
    (mem_sdiff.mp (T.is_tipD x y)).2 hb
  rcases B.peer_tips he with F|F
  · have H := (B.peer_tips (sign_neg he)).resolve_left (hu F)
    exact .inr (mem_cont.mpr ⟨B.flip,fun K => hv K H,hu F⟩)
  have H := (B.peer_tips (sign_neg he)).resolve_right (hv F)
  exact .inl (mem_cont.mpr ⟨B,fun K => hu K H,hv F⟩)

lemma extension_hub (he : e^2=1) (h : o ∈ extensions (active X D) e) :
    o.1 ∈ hubs X D := by
  obtain ⟨B,F⟩ := mem_extensions.mp h
  by_contra k
  exact F (T.tipD_both (mem_sdiff.mpr ⟨B.left,k⟩) B he)

lemma cont_hubs (he : e^2=1) (h : o ∈ continuations (active X D) e) :
    o ∈ links (hubs X D) (hubs X D) D := by
  obtain ⟨h₁,h₂⟩ := mem_inter.mp h
  exact mem_links.mpr ⟨T.extension_hub he h₁,T.extension_hub (sign_neg he) (mem_swap_image.mp h₂),
    T.base_pin (mem_cont.mp h).1⟩

lemma cont_count (he : e^2=1) :
    (continuations (active X D) e).card = distMult (hubs X D) D := by
  let C := continuations (active X D) e
  have h : C ∪ C.image Prod.swap = links (hubs X D) (hubs X D) D := by
    ext ⟨a,b⟩
    rw [mem_union,mem_swap_image]
    constructor
    · rintro (h|h)
      · exact T.cont_hubs he h
      obtain ⟨hb,ha,hab⟩ := mem_links.mp (T.cont_hubs he h)
      exact mem_links.mpr ⟨ha,hb,(dist_comm _ _).trans hab⟩
    intro h
    obtain ⟨ha,hb,k⟩ := mem_links.mp h
    exact T.hub_cont ha hb k he
  have hd : Disjoint C (C.image Prod.swap) := by
    apply disjoint_left.mpr
    intro m hm hk
    obtain ⟨B,h₁,_⟩ := mem_cont.mp hm
    exact (mem_cont.mp (mem_swap_image.mp hk)).2.1 ((B.peer_tips he).resolve_left h₁)
  apply_fun Finset.card at h
  rw [card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective,
    links_twice _ T.pos] at h
  unfold C at h
  omega

end Top

namespace HighThird
variable (G : HighThird X D s t)
include G

lemma frame_limit (he : e^2=1) :
    (pinFrames X D s t e).card + isolatedD X D ≤ distMult X D + extrasD X D := by
  have h := card_union_add_card_inter (extensions (active X D) e)
    ((extensions (active X D) (-e)).image Prod.swap)
  rw [card_image_of_injective _ Prod.swap_injective] at h
  have k := G.cont_count he
  unfold continuations at k
  have := card_le_card (G.frame_cover e)
  have := G.extension_count he
  have := G.extension_count (sign_neg he)
  have := G.component_edges
  have := G.hub_edges
  unfold extrasD
  omega

lemma outer_high (he : e^2=1) :
    2*(distMult (outer X D s) s + distMult (outer X D s) t +
      (shortJumps (outer X D s) e t).card + components X D + (hubs X D).card + isolatedD X D) +
      (vacantFrames X D s t e).card ≤ 4*(outer X D s).card := by
  have h := G.outer_budget he
  rw [G.no_double G.height,card_empty] at h
  have k := G.frame_limit he
  have := G.component_edges
  have := G.hub_bound
  unfold extrasD at k
  rw [outer_card]
  omega

end HighThird
end

-- BetweenRays
section
/-- The direction zx lies between za and zb in a sector of at most 90 degrees. -/
structure MidRay (e : ℝ) (z a x b : Pt) : Prop where
  sign : e^2=1
  left : Spin e z a x
  right : Spin e z x b
  span : Spin e z a b
  acute : 0 ≤ along z a b

lemma Spin.strict_along (h : Spin e z a b) :
    along z a b < dist z a * dist z b := by
  have ht : turn z a b ≠ 0 := fun ht => by simp [Spin,ht] at h
  exact lt_of_le_of_ne (along_upper z a b) (fun he => by
    have hh := coords z a b
    rw [he,mul_pow] at hh
    linarith only [hh,sq_pos_of_ne_zero ht])

def rayProj (z u a : Pt) := along z u a / dist z a

lemma rayProj_eq (hz : z ≠ a) : dist z a * rayProj z u a = along z u a :=
  mul_div_cancel₀ _ (dist_pos.mpr hz).ne'

namespace MidRay
variable (H : MidRay e z a x b)
include H

lemma rev : MidRay (-e) z b x a :=
  ⟨sign_neg H.sign,H.right.rev,H.left.rev,H.span.rev,by rw [along_commute];exact H.acute⟩

lemma weights :
    e*turn z a b*dist z x < e*turn z a x*dist z b + e*turn z x b*dist z a := by
  have h := spin_dot e z x a x b
  rw [along_last,along_commute z x a] at h
  apply lt_of_mul_lt_mul_right _ (dist_nonneg (x:=z) (y:=x))
  linarith only [h,mul_lt_mul_of_pos_left H.right.strict_along (show 0 < e*turn z a x from H.left),
    mul_lt_mul_of_pos_left H.left.strict_along (show 0 < e*turn z x b from H.right)]

lemma weight_lt : e*turn z a x*dist z b < e*turn z a b*dist z x := by
  have h := spin_dot e z b a x b
  rw [along_last,along_commute z b a,along_commute z b x] at h
  apply lt_of_mul_lt_mul_right _ (dist_nonneg (x:=z) (y:=b))
  linarith only [h,mul_nonneg (le_of_lt H.right) H.acute,
    mul_lt_mul_of_pos_left H.right.strict_along (show 0 < e*turn z a b from H.span)]

lemma balance (u : Pt) :
    e*turn z a x*dist z b*rayProj z u b + e*turn z x b*dist z a*rayProj z u a =
      e*turn z a b*dist z x*rayProj z u x := by
  rw [mul_assoc _ (dist z b),mul_assoc _ (dist z a),mul_assoc _ (dist z x),
    rayProj_eq H.span.ac,rayProj_eq H.span.ab,rayProj_eq H.left.ac]
  exact spin_dot e z u a x b

lemma lower (h₁ : rayProj z u x ≤ rayProj z u a) (h₂ : rayProj z u x ≤ rayProj z u b)
    (h : 0 < rayProj z u a) : False := by
  have hp := mul_pos (show 0 < e*turn z x b from H.right) (dist_pos.mpr H.span.ab)
  have hq := mul_pos (show 0 < e*turn z a x from H.left) (dist_pos.mpr H.span.ac)
  rcases le_or_gt (rayProj z u x) 0 with hl|hl
  · linarith only [H.balance u,mul_le_mul_of_nonneg_left h₂ hq.le,
      mul_le_mul_of_nonpos_right H.weight_lt.le hl,mul_pos hp h]
  linarith only [H.balance u,mul_le_mul_of_nonneg_left h₁ hp.le,
    mul_le_mul_of_nonneg_left h₂ hq.le,mul_lt_mul_of_pos_right H.weights hl]

end MidRay
end

-- RayBounds
section
lemma ray_above (ht : 0 < t) (ha : t ≤ dist z a) (hd : dist z u ≤ r) (hua : dist u a ≤ r) :
    dist z u^2 + t^2 - r^2 ≤ 2*t*rayProj z u a := by
  have hp := ht.trans_le ha
  apply le_of_mul_le_mul_left _ hp
  have he := rayProj_eq (u:=u) (dist_pos.mp hp)
  linarith only [congrArg (fun v => 2*t*v) he,
    congrArg (fun v => t*v) (along_eq z u a),mul_le_mul_of_nonneg_left (sq_cap hua) ht.le,
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (sq_cap hd)),
    mul_nonneg (sub_nonneg.mpr ha) (mul_pos ht hp).le]

lemma ray_below (ht : 0 < t) (ha : z ≠ a) (h : dist z a ≤ t)
    (hd : dist z u ≤ r) (hua : r ≤ dist u a) :
    2*t*rayProj z u a ≤ dist z u^2 + t^2 - r^2 := by
  have hp := dist_pos.mpr ha
  apply le_of_mul_le_mul_left _ hp
  have he := rayProj_eq (u:=u) ha
  linarith only [congrArg (fun v => 2*t*v) he,
    congrArg (fun v => t*v) (along_eq z u a),mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (dist_nonneg.trans hd) dist_nonneg).mpr hua) ht.le,
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (sq_cap hd)),
    mul_nonneg (sub_nonneg.mpr h) (mul_pos ht hp).le]

lemma ray_pos (ha : z ≠ u) (h : dist u a ≤ dist z a) : 0 < rayProj z u a := by
  have hn : z ≠ a := by
    rintro rfl
    rw [dist_self,dist_comm u z] at h
    exact (dist_pos.mpr ha).not_ge h
  apply div_pos _ (dist_pos.mpr hn)
  linarith only [along_eq z u a,sq_cap h,sq_pos_of_pos (dist_pos.mpr ha)]

lemma MidRay.support (H : MidRay e z a x b) (ht : 0 < t)
    (ha : t ≤ dist z a) (hb : t ≤ dist z b) (hx : dist z x ≤ t)
    (hn : z ≠ u) (hd : dist z u ≤ r) (hux : r ≤ dist u x)
    (hua : dist u a ≤ r) (hub : dist u b ≤ r) : t < dist u a ∧ t < dist u b := by
  have he := ray_below ht H.left.ac hx hd hux
  have h₁ := le_of_mul_le_mul_left (he.trans (ray_above ht ha hd hua)) (by positivity : 0 < 2*t)
  have h₂ := le_of_mul_le_mul_left (he.trans (ray_above ht hb hd hub)) (by positivity : 0 < 2*t)
  exact ⟨lt_of_not_ge fun h => H.lower h₁ h₂ (ray_pos hn (h.trans ha)),
    lt_of_not_ge fun h => H.rev.lower h₂ h₁ (ray_pos hn (h.trans hb))⟩

lemma MidRay.circle (H : MidRay e z a x b) (_ht : 0 < t)
    (ha : dist z a = t) (hb : dist z b = t) (hx : dist z x = t)
    (hn : z ≠ u) (_hd : dist z u ≤ r) (hux : dist u x = r)
    (hua : dist u a = r) (hub : dist u b = r) : False := by
  have hh : ({a,x,b} : Finset Pt).card ≤ 2 :=
    circles_bound hn (fun y hy => by
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl|rfl <;> assumption)
      (fun y hy => by
        simp only [mem_insert,mem_singleton] at hy
        rcases hy with rfl|rfl|rfl <;> assumption) (r:=t) (s:=r)
  have := H.left.bc
  have h' := H.span.bc
  have h'' := H.right.bc
  simp [this,h',h''] at hh
end

-- MiddleThree
section
lemma ray_acute (ha : t ≤ dist z a) (hb : t ≤ dist z b) (hab : dist a b^2 ≤ 2*t^2)
    (ht : 0 < t) : 0 ≤ along z a b := by
  linarith only [along_eq z a b,hab,(sq_le_sq₀ ht.le dist_nonneg).mpr ha,
    (sq_le_sq₀ ht.le dist_nonneg).mpr hb]

lemma MidRay.of (he : e^2=1) (h : Spin e z a x) (h' : Spin e z x b)
    (ha : 0 ≤ along z a x) (hb : 0 ≤ along z a b) : MidRay e z a x b := by
  have hi := spin_dot e z a a x b
  rw [along_last] at hi
  have hp : 0 < e*turn z a b*along z a x := hi ▸
    add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt h) hb)
      (mul_pos h' (sq_pos_of_pos (dist_pos.mpr h.ab)))
  exact ⟨he,h,h',pos_of_mul_pos_left hp ha,hb⟩

lemma middle_three (hab : turn z a b ≠ 0) (hac : turn z a c ≠ 0) (hbc : turn z b c ≠ 0)
    (ab : 0 ≤ along z a b) (ac : 0 ≤ along z a c) (bc : 0 ≤ along z b c) :
    ∃ e, MidRay e z a b c ∨ MidRay e z b c a ∨ MidRay e z c a b := by
  obtain ⟨e,he,h⟩ := dir_of_ne hab
  have h₁ : Spin e z a c ∨ Spin e z c a := by
    rcases (mul_ne_zero (show e ≠ 0 by rintro rfl;norm_num at he) hac).lt_or_gt with k|k
    · exact Or.inr (by rwa [Spin,turn_swap,mul_neg,neg_pos])
    exact Or.inl k
  have h₂ : Spin e z b c ∨ Spin e z c b := by
    rcases (mul_ne_zero (show e ≠ 0 by rintro rfl;norm_num at he) hbc).lt_or_gt with k|k
    · exact Or.inr (by rwa [Spin,turn_swap,mul_neg,neg_pos])
    exact Or.inl k
  rcases h₂ with k|k
  · exact ⟨e,.inl (MidRay.of he h k ab ac)⟩
  rcases h₁ with hl|hl
  · exact ⟨-e,.inr (.inl (MidRay.of he hl k ac ab).rev)⟩
  rw [along_commute z a c] at ac
  rw [along_commute z b c] at bc
  exact ⟨e,.inr (.inr (MidRay.of he hl h ac bc))⟩

lemma rays_two (ht : 0 < t) (h : ∀ a ∈ C, dist z a = t)
    (hh : ∀ a ∈ C, ∀ b ∈ C, dist a b^2 ≤ 2*t^2)
    (no : ∀ ⦃a⦄, a ∈ C → ∀ ⦃x⦄, x ∈ C → ∀ ⦃b⦄, b ∈ C → ∀ ⦃e⦄, MidRay e z a x b → False) :
    C.card ≤ 2 := by
  by_contra! hu
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := choose_three hu
  have sep {a b} (ha : a ∈ C) (hb : b ∈ C) (hn : a ≠ b) : turn z a b ≠ 0 :=
    cone_ne (h _ ha) (h _ hb) hn ((sq_lt_sq₀ dist_nonneg (by positivity)).mp
      (by linarith only [hh _ ha _ hb,sq_pos_of_pos ht]))
  have dot {a b} (ha : a ∈ C) (hb : b ∈ C) : 0 ≤ along z a b :=
    ray_acute (h _ ha).ge (h _ hb).ge (hh _ ha _ hb) ht
  obtain ⟨e,H|H|H⟩ := middle_three (sep ha hb ab) (sep ha hc ac) (sep hb hc bc)
    (dot ha hb) (dot ha hc) (dot hb hc)
  · exact no ha hb hc H
  · exact no hb hc ha H
  exact no hc ha hb H
end

-- RayFocus
section
lemma spin_negative (he : e^2=1) (h : Spin e z a x)
    (hp : rayProj z u a < 0) (hx : rayProj z u x ≤ rayProj z u a) :
    Spin e z u a := by
  have ha := dist_pos.mpr h.ab
  have heq := rayProj_eq (u:=u) h.ab
  have heq' := rayProj_eq (u:=u) h.ac
  have hh : along z a u < 0 := by
    rw [along_commute,← heq];exact mul_neg_of_pos_of_neg ha hp
  have h₁ : dist z a * along z u x ≤ dist z x * along z a u := by
    rw [along_commute z a u,← heq,← heq']
    linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg ha.le (dist_nonneg (x:=z) (y:=x)))]
  have ht : turn z a u * turn z a x < 0 := by
    linarith only [coord_dot z a u x,mul_le_mul_of_nonneg_left h₁ ha.le,
      mul_lt_mul_of_neg_left h.strict_along hh]
  unfold Spin
  rw [turn_swap,mul_neg,neg_pos]
  exact neg_of_mul_neg_left (by rw [mul_mul_mul_comm,← sq,he,one_mul];exact ht) (show 0 ≤ e*turn z a x from le_of_lt h)

namespace MidRay
variable (H : MidRay e z a x b)
include H

lemma negative (ha : rayProj z u x ≤ rayProj z u a) (hb : rayProj z u x ≤ rayProj z u b)
    (hu : z ≠ u) : rayProj z u a < 0 := by
  have h₁ := not_lt.mp (fun h => H.lower ha hb h)
  refine h₁.lt_of_ne ?_
  intro he
  have hx : rayProj z u x = 0 := by
    apply (ha.trans_eq he).antisymm
    have h := H.balance u
    rw [he,mul_zero] at h
    by_contra! k
    have hp := mul_pos (show 0 < e*turn z a x from H.left) (dist_pos.mpr H.span.ac)
    linarith only [h,mul_lt_mul_of_neg_right H.weight_lt k,mul_le_mul_of_nonneg_left hb hp.le]
  have h : along z a u = 0 := by rw [along_commute,← rayProj_eq H.span.ab,he,mul_zero]
  have hh := coord_dot z a u x
  rw [h,← rayProj_eq (u:=u) H.left.ac,hx] at hh
  have ht : turn z a u = 0 :=
    (mul_eq_zero.mp (show turn z a u * turn z a x = 0 by linarith only [hh])).resolve_right
      (fun k => by have hi := H.left;simp [Spin,k] at hi)
  have hm := coords z a u
  rw [h,ht] at hm
  linarith only [hm,mul_pos (sq_pos_of_pos (dist_pos.mpr H.span.ab)) (sq_pos_of_pos (dist_pos.mpr hu))]

lemma focus (ha : rayProj z u x ≤ rayProj z u a) (hb : rayProj z u x ≤ rayProj z u b)
    (hu : z ≠ u) (hh : 0 ≤ along u a b) : MidRay e u a z b := by
  have h₁ := (spin_negative H.sign H.left (H.negative ha hb hu) ha).rot
  have h₂ := spin_neg.mp (spin_negative H.rev.sign H.rev.left (H.rev.negative hb ha hu) hb).rot
  have h₃ : 0 < e*turn u a b := by
    linarith only [spin_areas e u a z b,show 0 < e*turn u a z from h₁,show 0 < e*turn u z b from h₂,
      show 0 < e*turn z a b from H.span,congrArg (fun w => e*w) (turn_rev a z b)]
  exact ⟨H.sign,h₁,h₂,h₃,hh⟩

end MidRay
end

-- RayOffset
section
namespace MidRay
variable (H : MidRay e z a x b)
include H

lemma weights_sq :
    (e*turn z a x*dist z b + e*turn z x b*dist z a)^2 ≤ 2*(e*turn z a b*dist z x)^2 := by
  have h₁ := spin_dot e z a a x b
  have h₂ := spin_dot e z b a x b
  have h₃ := spin_dot e z x a x b
  rw [along_last] at h₁
  rw [along_last,along_commute z b a] at h₂
  rw [along_last,along_commute z x a,along_commute z x b] at h₃
  have hp : 0 ≤ (e*turn z a x)*(e*turn z x b)*along z a b :=
    mul_nonneg (mul_nonneg (le_of_lt H.left) (le_of_lt H.right)) H.acute
  linarith only [congrArg (fun u => u*(e*turn z x b)) h₁,
    congrArg (fun u => u*(e*turn z a x)) h₂,congrArg (fun u => u*(e*turn z a b)) h₃,
    sq_nonneg (e*turn z a x*dist z b-e*turn z x b*dist z a),hp]

lemma weight_limit :
    2*(e*turn z a x*dist z b + e*turn z x b*dist z a) ≤ 3*(e*turn z a b*dist z x) := by
  have hu : 0 < e*turn z a b*dist z x := mul_pos H.span (dist_pos.mpr H.left.ac)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [H.weights_sq,sq_nonneg (e*turn z a b*dist z x)]

lemma offset (ha : t ≤ dist z a) (hb : t ≤ dist z b) (hx : dist z x ≤ t) (ht : 0 < t)
    (hu : z ≠ u) (hz : dist z u ≤ s) (hs : s < D)
    (hua : dist u a ≤ s) (hub : dist u b ≤ s) (hux : D ≤ dist u x) :
    2*D^2+t^2+dist z u^2 ≤ 3*s^2 := by
  have h₁ := ray_above ht ha hz hua
  have h₂ := ray_above ht hb hz hub
  have h₃ := ray_below ht H.left.ac hx (hz.trans hs.le) hux
  have ha' := le_of_mul_le_mul_left ((ray_below ht H.left.ac hx hz (hs.le.trans hux)).trans h₁)
    (by positivity : 0 < 2*t)
  have hb' := le_of_mul_le_mul_left ((ray_below ht H.left.ac hx hz (hs.le.trans hux)).trans h₂)
    (by positivity : 0 < 2*t)
  have hn : dist z u^2+t^2-s^2 ≤ 0 :=
    h₁.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (H.negative ha' hb' hu).le)
  have hp : 0 < e*turn z a b*dist z x := mul_pos H.span (dist_pos.mpr H.left.ac)
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonpos_right H.weight_limit hn,
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg (le_of_lt H.right) (dist_nonneg (x:=z) (y:=a))),
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg (le_of_lt H.left) (dist_nonneg (x:=z) (y:=b))),
    mul_le_mul_of_nonneg_left h₃ hp.le,congrArg (fun v => t*v) (H.balance u)]

end MidRay
end

-- RayMixed
section
lemma MidRay.farther (H : MidRay e u a z b) :
    rayProj u b a < rayProj u b z := by
  have ha := dist_pos.mpr H.span.ab
  have hb := dist_pos.mpr H.span.ac
  have hz := dist_pos.mpr H.left.ac
  have h : rayProj u b b = dist u b := by
    unfold rayProj
    rw [along_last,sq,mul_div_cancel_right₀ _ hb.ne']
  have hl : rayProj u b z < rayProj u b b := by
    rw [h,rayProj,div_lt_iff₀ hz,along_commute,mul_comm (dist u b)]
    exact H.right.strict_along
  exact lt_of_not_ge fun k => H.rev.lower hl.le k (by rw [h];exact hb)

lemma MidRay.mixed (H : MidRay e z a x b)
    (ha : t ≤ dist z a) (hb : t ≤ dist z b) (hx : dist z x ≤ t) (ht : 0 < t)
    (hl : t < s) (hs : s < D) (hz : dist z u ≤ s) (hua : dist u a = D)
    (hub : dist u b = s) (hux : dist u x = D) (hab : dist a b ≤ t) :
    D*dist z u < s^2-t^2 := by
  have hd := (ht.trans hl).trans hs
  have hu : z ≠ u := by rintro rfl; linarith only [hx,hux,hl,hs]
  have hh := ray_below ht H.left.ac hx (hz.trans hs.le) hux.ge
  have h₁ := le_of_mul_le_mul_left (hh.trans (ray_above ht ha (hz.trans hs.le) hua.le))
    (by positivity : 0 < 2*t)
  have h₂ := le_of_mul_le_mul_left (hh.trans (ray_above ht hb (hz.trans hs.le) (hub.le.trans hs.le)))
    (by positivity : 0 < 2*t)
  have h : 0 ≤ along u a b := by
    have hk := along_eq u a b
    rw [hua,hub] at hk
    linarith only [hk,sq_cap hab,(sq_lt_sq₀ ht.le (ht.trans hl).le).mpr hl,sq_nonneg D]
  have hp := (H.focus h₁ h₂ hu h).farther
  rw [rayProj,rayProj,hua,dist_comm u z,div_lt_div_iff₀ hd (dist_pos.mpr hu)] at hp
  have hk := along_eq u b a
  have hk' := along_eq u b z
  rw [hua,hub,dist_comm b a] at hk
  rw [hub,dist_comm u z,dist_comm b z] at hk'
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr (hz.trans hs.le))
  linarith only [hp,congrArg (fun v => dist z u*v) hk,congrArg (fun v => D*v) hk',
    mul_le_mul_of_nonneg_left (sq_cap hab) (dist_nonneg (x:=z) (y:=u)),
    mul_le_mul_of_nonneg_left ((sq_le_sq₀ ht.le dist_nonneg).mpr hb) hd.le]

lemma MidRay.circle_spin (H : MidRay e z a x b) (hua : dist u a = D)
    (hux : dist u x = D) (hzu : dist z u < D) (hax : 0 ≤ along z a x) : Spin e u a x := by
  have hn := along_eq a x u
  rw [dist_comm a u,dist_comm x u,hua,hux] at hn
  have he := along_eq a u z
  rw [dist_comm a u,hua,dist_comm u z,dist_comm a z] at he
  have hk := along_eq a x z
  rw [dist_comm a z,dist_comm x z] at hk
  have hp : turn a x u * turn a x z > 0 := by
    have hg : along a x z < 2*along a u z := by
      linarith only [he,hk,hax,along_eq z a x,(sq_lt_sq₀ dist_nonneg (dist_nonneg.trans hzu.le)).mpr hzu]
    linarith only [coord_dot a x u z,congrArg (fun w => w*along a x z) hn,
      mul_lt_mul_of_pos_left hg (sq_pos_of_pos (dist_pos.mpr H.left.bc))]
  rw [Spin,turn_cycle u]
  exact pos_of_mul_pos_left (by rw [mul_mul_mul_comm,← sq,H.sign,one_mul];exact hp)
    (le_of_lt H.left.rot)
end

-- HighRay
section
/-- Hypotheses for locating the third-longest chords in the upper range. -/
structure HighRay (X : Finset Pt) (D s t : ℝ) : Prop extends HighThird X D s t where
  major : 3*D^2 ≤ 4*s^2
  wideD : D^2 ≤ 2*t^2
  mixed : ∀ ⦃a b z⦄, a ∈ X → b ∈ X → z ∈ X → dist a b = D → dist a z = s → dist b z ≤ t

lemma HighThird.rays (H : HighThird X D s t) (h : 3 ≤ components X D) :
    HighRay X D s t :=
  ⟨H,H.component_ratio h,(H.component_t h H.height).le,fun _ _ _ => Broad.mixed ⟨H.toThird,h⟩⟩

namespace HighThird
variable (G : HighThird X D s t)
include G

lemma across_gap (hd : D-t ≤ r) : s^2-t^2 < D*r := by
  linarith only [mul_le_mul_of_nonneg_left G.height G.pos.le,
    mul_lt_mul_of_pos_right G.gap (sub_pos.mpr G.lt),
    mul_lt_mul_of_pos_right (G.lt.trans G.gap) (sub_pos.mpr G.lt),mul_le_mul_of_nonneg_left hd G.pos.le]

lemma middle_bound (H : MidRay e z a x b) (ha : t ≤ dist z a) (hb : t ≤ dist z b)
    (hx : dist z x ≤ t) (hz : dist z u ≤ s) (hux : dist u x = D)
    (hua : dist u a ≤ s) (hub : dist u b ≤ s) : False := by
  have hn : z ≠ u := by rintro rfl;linarith only [hx,hux,G.lt,G.gap]
  have hh := H.offset ha hb hx G.tpos hn hz G.gap hua hub hux.ge
  have hf : (2*s)^2 ≤ (D+t)^2 := (sq_le_sq₀ (by have := G.positive;positivity)
    (by have := G.pos;have := G.tpos;positivity)).mpr (by linarith only [G.height])
  linarith only [hh,hf,sq_nonneg (dist z u),sq_pos_of_pos (sub_pos.mpr (G.lt.trans G.gap)),
    (sq_lt_sq₀ G.tpos.le G.pos.le).mpr (G.lt.trans G.gap)]

end HighThird

namespace HighRay
variable (G : HighRay X D s t)
include G

lemma shared (ha : a ∈ X) (hb : b ∈ X) (hu : u ∈ X)
    (hua : dist u a = D) (hub : dist u b = D) : dist a b ≤ t := by
  have hn := G.no_triangle hu ha hb hua hub
  apply G.cap_t ha hb
  apply (G.cap _ ha _ hb hn).lt_of_ne
  intro h
  have hk := G.mixed ha hu hb ((dist_comm _ _).trans hua) h
  exact (G.lt.trans G.gap).not_ge (hub.symm.trans_le hk)

lemma middle_partner (H : MidRay e z a x b) (ha : a ∈ X) (hb : b ∈ X) (hu : u ∈ X)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) (hzx : dist z x ≤ t)
    (hzu : dist z u ≤ s) (hux : dist u x = D) :
    dist u a = D ∧ dist u b = D := by
  have hn : z ≠ u := by rintro rfl;linarith only [hzx,hux,G.lt,G.gap]
  have h₀ := H.support G.tpos hza hzb hzx hn (hzu.trans G.gap.le) hux.ge
    (G.bound _ hu _ ha) (G.bound _ hu _ hb)
  have hd := G.across_gap (show D-t ≤ dist z u by
    linarith only [hux,hzx,dist_triangle u z x,dist_comm z u])
  by_cases h : dist u a = D
  · refine ⟨h,?_⟩
    by_contra h'
    have k := G.next hu hb (G.cap _ hu _ hb h') h₀.2
    exact hd.asymm (H.mixed hza hzb hzx G.tpos G.lt G.gap hzu h k hux (G.mixed hu ha hb h k))
  have k := G.next hu ha (G.cap _ hu _ ha h) h₀.1
  by_cases h' : dist u b = D
  · exact (hd.asymm (H.rev.mixed hzb hza hzx G.tpos G.lt G.gap hzu h' k hux (G.mixed hu hb ha h' k))).elim
  exact (G.middle_bound H hza hzb hzx hzu hux k.le (G.cap _ hu _ hb h')).elim

end HighRay
end

-- LastLayer
section
def lastLayer (X : Finset Pt) (D s : ℝ) := rest X D \ innerEnds X D s

lemma last_rest : lastLayer X D s ⊆ rest X D := sdiff_subset
lemma last_X : lastLayer X D s ⊆ X := last_rest.trans rest_sub
lemma single_last : singleEnd X D s ⊆ lastLayer X D s :=
  sdiff_subset_sdiff rim_sub (Subset.refl _)
lemma unused_last : unused X D s ⊆ lastLayer X D s :=
  sdiff_subset_sdiff (Subset.refl _) inner_sub

lemma last_cases (hz : z ∈ lastLayer X D s) : z ∈ singleEnd X D s ∨ z ∈ unused X D s := by
  by_cases h : z ∈ rim X D s
  · exact .inl (mem_sdiff.mpr ⟨h,(mem_sdiff.mp hz).2⟩)
  exact .inr (mem_sdiff.mpr ⟨last_rest hz,h⟩)

lemma outer_last (X : Finset Pt) (D s : ℝ) : X \ outer X D s = lastLayer X D s := by
  ext a; simp [lastLayer,rest,outer,and_assoc]

lemma last_card (X : Finset Pt) (D s : ℝ) :
    (lastLayer X D s).card + (outer X D s).card = X.card := by
  rw [← outer_last]
  exact card_sdiff_add_card_eq_card outer_X

lemma last_union (X : Finset Pt) (D s : ℝ) :
    lastLayer X D s = singleEnd X D s ∪ unused X D s :=
  Subset.antisymm (fun _ h => mem_union.mpr (last_cases h)) (union_subset single_last unused_last)

lemma last_parts (X : Finset Pt) (D s : ℝ) :
    (lastLayer X D s).card = (singleEnd X D s).card + (unused X D s).card := by
  rw [last_union,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (single_sub h)

namespace Third
variable (G : Third X D s t)
include G

lemma last_limit (hz : z ∈ lastLayer X D s) (hx : x ∈ rest X D) : dist z x ≤ t :=
  (last_cases hz).elim (fun h => G.single_le h hx) (fun h => G.unused_le h (rest_sub hx))

lemma last_diam (hz : z ∈ lastLayer X D s) (hx : x ∈ lastLayer X D s) : dist z x ≤ t :=
  G.last_limit hz (last_rest hx)

omit G in
lemma last_split (hr : 0 < r) :
    distMult X r = distMult (outer X D s) r + distMult (lastLayer X D s) r +
      betweenCount (lastLayer X D s) (outer X D s) r := by
  rw [split_mult (outer_X (D:=D) (s:=s)) hr,outer_last,between_comm]

lemma last_mult : distMult (lastLayer X D s) t ≤ (lastLayer X D s).card :=
  (mult_bound G.tpos (fun _ hx _ hy => G.last_diam hx hy)).trans (card_le_card active_sub)

lemma last_zero : distMult (lastLayer X D s) s = 0 := by
  have h : links (lastLayer X D s) (lastLayer X D s) s = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro m hm
    obtain ⟨ha,hb,h⟩ := mem_links.mp hm
    exact G.lt.not_ge (h.symm.trans_le (G.last_diam ha hb))
  have := links_twice (lastLayer X D s) G.positive
  rw [h,card_empty] at this
  omega

end Third
end

-- OuterRay
section
lemma Third.inner_focus (G : Third X D s t) (H : MidRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hz : z ∈ lastLayer X D s) (hx : x ∈ innerEnds X D s)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) :
    ∃ u ∈ innerEnds X D s, dist u x = s ∧ dist u a = s ∧ dist u b = s := by
  obtain ⟨u,hu,hxu⟩ := active_support hx
  have hn : z ≠ u := by rintro rfl; exact (mem_sdiff.mp hz).2 hu
  have hua := G.rest_limit (inner_rest hu) ha
  have hub := G.rest_limit (inner_rest hu) hb
  have hux := (dist_comm u x).trans hxu
  have hh := H.support G.tpos hza hzb (G.last_limit hz (inner_rest hx)) hn
    (G.rest_limit (last_rest hz) (inner_X hu)) hux.ge hua hub
  exact ⟨u,hu,hux,G.next (inner_X hu) ha hua hh.1,G.next (inner_X hu) hb hub hh.2⟩

lemma Third.inner_three (G : Third X D s t) (H : MidRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hz : z ∈ lastLayer X D s) (hx : x ∈ innerEnds X D s)
    (hza : dist z a = t) (hzx : dist z x = t) (hzb : dist z b = t) : False := by
  obtain ⟨u,hu,hux,hua,hub⟩ := G.inner_focus H ha hb hz hx hza.ge hzb.ge
  exact H.circle G.tpos hza hzb hzx (fun h => (mem_sdiff.mp hz).2 (h ▸ hu))
    (G.rest_limit (last_rest hz) (inner_X hu)) hux hua hub

namespace HighRay
variable (G : HighRay X D s t)
include G

lemma no_middle (H : MidRay e z a x b) (ha : a ∈ X) (hb : b ∈ X)
    (hz : z ∈ lastLayer X D s) (hx : x ∈ outer X D s)
    (hza : dist z a = t) (hzx : dist z x = t) (hzb : dist z b = t) : False := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨u,hu,hxu⟩ := active_support h
    have hn : z ≠ u := by rintro rfl;exact (mem_sdiff.mp (last_rest hz)).2 hu
    have hux := (dist_comm u x).trans hxu
    have hzu := G.rest_limit (last_rest hz) (active_sub hu)
    have hh := G.middle_partner H ha hb (active_sub hu) hza.ge hzb.ge hzx.le hzu hux
    exact H.circle G.tpos hza hzb hzx hn (hzu.trans G.gap.le) hux hh.1 hh.2
  exact G.inner_three H ha hb hz h hza hzx hzb

lemma outer_t (hz : z ∈ lastLayer X D s) : (shell (outer X D s) z t).card ≤ 2 := by
  apply rays_two G.tpos (fun _ h => (mem_shell.mp h).2)
    (fun _ h _ k => (sq_cap (G.bound _ (outer_X (shell_sub h)) _ (outer_X (shell_sub k)))).trans G.wideD)
  intro a ha x hx b hb e H
  exact G.no_middle H (outer_X (shell_sub ha)) (outer_X (shell_sub hb)) hz (shell_sub hx)
    (mem_shell.mp ha).2 (mem_shell.mp hx).2 (mem_shell.mp hb).2

end HighRay
end

-- RayPeak
section
lemma spin_positive (he : e^2=1) (h : Spin e z a x) (hh : 0 ≤ along z a x)
    (hp : 0 < rayProj z u x) (ha : rayProj z u a ≤ rayProj z u x) :
    Spin e z a u := by
  have hl : 0 < dist z a * rayProj z u x := mul_pos (dist_pos.mpr h.ab) hp
  have hk : along z a u ≤ dist z a * rayProj z u x := by
    rw [along_commute,← rayProj_eq h.ab]
    exact mul_le_mul_of_nonneg_left ha dist_nonneg
  have ht : 0 < turn z a u * turn z a x := by
    have hd := coord_dot z a u x
    rw [← rayProj_eq (u:=u) h.ac] at hd
    linarith only [hd,mul_le_mul_of_nonneg_right hk hh,mul_lt_mul_of_pos_left h.strict_along hl]
  exact pos_of_mul_pos_left (by rw [mul_mul_mul_comm,← sq,he,one_mul];exact ht) (le_of_lt h)

namespace MidRay
variable (H : MidRay e z a x b)
include H

lemma small_angle : 0 < along z a x := by
  have h := spin_dot e z a a x b
  rw [along_last] at h
  have hh : 0 < e*turn z a b*along z a x :=
    h ▸ add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt H.left) H.acute)
      (mul_pos H.right (sq_pos_of_pos (dist_pos.mpr H.span.ab)))
  exact pos_of_mul_pos_right hh (le_of_lt H.span)

lemma positive_peak (ha : rayProj z u a ≤ rayProj z u x) (hb : rayProj z u b ≤ rayProj z u x)
    (hu : z ≠ u) : 0 < rayProj z u x := by
  have hp := mul_pos (show 0 < e*turn z x b from H.right) (dist_pos.mpr H.span.ab)
  have hq := mul_pos (show 0 < e*turn z a x from H.left) (dist_pos.mpr H.span.ac)
  by_contra! h
  have he : rayProj z u x = 0 := by
    refine h.eq_or_lt.resolve_right fun h => ?_
    linarith only [H.balance u,mul_le_mul_of_nonneg_left ha hp.le,
      mul_le_mul_of_nonneg_left hb hq.le,mul_lt_mul_of_neg_right H.weights h]
  have h₁ : rayProj z u a = 0 := by
    refine (ha.trans_eq he).eq_or_lt.resolve_right fun h => ?_
    linarith only [H.balance u,mul_nonpos_of_nonneg_of_nonpos hq.le (hb.trans_eq he),
      mul_neg_of_pos_of_neg hp h,congrArg (fun v => e*turn z a b*dist z x*v) he]
  have h₂ : rayProj z u b = 0 := by
    refine (hb.trans_eq he).eq_or_lt.resolve_right fun h => ?_
    linarith only [H.balance u,mul_nonpos_of_nonneg_of_nonpos hp.le (ha.trans_eq he),
      mul_neg_of_pos_of_neg hq h,congrArg (fun v => e*turn z a b*dist z x*v) he]
  exact (H.negative (he.trans h₁.symm).le (he.trans h₂.symm).le hu).ne h₁

lemma peak (ha : rayProj z u a ≤ rayProj z u x) (hb : rayProj z u b ≤ rayProj z u x)
    (hu : z ≠ u) : MidRay e z a u b := by
  have hp := H.positive_peak ha hb hu
  exact ⟨H.sign,spin_positive H.sign H.left H.small_angle.le hp ha,
    spin_neg.mp (spin_positive H.rev.sign H.rev.left H.rev.small_angle.le hp hb),H.span,H.acute⟩

end MidRay
end

-- RayBarrier
section
lemma MidRay.peak_bound (H : MidRay e z a u b)
    (ha : rayProj z u a ≤ r) (hb : rayProj z u b ≤ r) (hr : 0 ≤ r) :
    2*dist z u ≤ 3*r := by
  have h := H.balance u
  have hp := dist_pos.mpr H.left.ac
  rw [show rayProj z u u = dist z u by
    rw [rayProj,along_last,sq,mul_div_cancel_right₀ _ hp.ne']] at h
  apply le_of_mul_le_mul_left _ (show 0 < e*turn z a b*dist z u from mul_pos H.span hp)
  linarith only [h,mul_le_mul_of_nonneg_right H.weight_limit hr,
    mul_le_mul_of_nonneg_left ha (mul_nonneg (le_of_lt H.right) (dist_nonneg (x:=z) (y:=a))),
    mul_le_mul_of_nonneg_left hb (mul_nonneg (le_of_lt H.left) (dist_nonneg (x:=z) (y:=b)))]

lemma MidRay.barrier (H : MidRay e z a x b)
    (ht : 0 < t) (ha : dist z a ≤ t) (hb : dist z b ≤ t) (hx : t ≤ dist z x)
    (hu : z ≠ u) (hd : dist z u ≤ r) (h₀ : 3*dist z u < 4*t) (hr : t ≤ r)
    (hua : r ≤ dist u a) (hub : r ≤ dist u b) : r < dist u x := by
  by_contra! hn
  have h₁ := ray_below ht H.span.ab ha hd hua
  have h₂ := ray_below ht H.span.ac hb hd hub
  have h₃ := ray_above ht hx hd hn
  have hp := H.peak (le_of_mul_le_mul_left (h₁.trans h₃) (by positivity : 0 < 2*t))
    (le_of_mul_le_mul_left (h₂.trans h₃) (by positivity : 0 < 2*t)) hu
  have hf := (sq_le_sq₀ ht.le (ht.le.trans hr)).mpr hr
  have h := hp.peak_bound (r:=dist z u^2/(2*t))
    ((le_div_iff₀ (by positivity)).mpr (by linarith only [hf,h₁]))
    ((le_div_iff₀ (by positivity)).mpr (by linarith only [hf,h₂])) (by positivity)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at h
  linarith only [h,mul_lt_mul_of_pos_right h₀ (dist_pos.mpr hu)]

lemma HighRay.four_t (H : HighRay X D s t) : 3*s < 4*t := by
  have hf : 6*D < 7*s := by nlinarith only [H.major,H.pos,H.positive]
  linarith only [H.height,hf,H.pos]
end

-- ThirdMarks
section
lemma outer_disjoint_last (ha : a ∈ outer X D s) (hb : a ∈ lastLayer X D s) : False := by
  rw [← outer_last] at hb
  exact (mem_sdiff.mp hb).2 ha

lemma outer_ne_last (ha : a ∈ outer X D s) (hb : b ∈ lastLayer X D s) : a ≠ b :=
  fun h => outer_disjoint_last (h ▸ ha) hb

namespace HighRay
variable (G : HighRay X D s t)
include G

lemma acute (ha : a ∈ X) (hb : b ∈ X) (hza : t ≤ dist z a) (hzb : t ≤ dist z b) :
    0 ≤ along z a b :=
  ray_acute hza hzb ((sq_cap (G.bound _ ha _ hb)).trans G.wideD) G.tpos

lemma two_dirs (ha : a ∈ X) (hb : b ∈ X) (hza : dist z a = t) (hzb : dist z b = t)
    (hn : a ≠ b) : turn z a b ≠ 0 :=
  cone_ne hza hzb hn ((sq_lt_sq₀ dist_nonneg (by have := G.tpos; positivity)).mp (by
    linarith only [sq_cap (G.bound _ ha _ hb),G.wideD,sq_pos_of_pos G.tpos]))

lemma bracket (hz : z ∈ lastLayer X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ lastLayer X D s) (hn : a ≠ b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t) :
    ∃ e, MidRay e z a x b := by
  have aa := outer_X ha
  have bb := outer_X hb
  have xx := last_X hx
  obtain ⟨e,H|H|H⟩ := middle_three (G.two_dirs aa xx hza hzx (outer_ne_last ha hx))
    (G.two_dirs aa bb hza hzb hn) (G.two_dirs xx bb hzx hzb (outer_ne_last hb hx).symm)
    (G.acute aa xx hza.ge hzx.ge) (G.acute aa bb hza.ge hzb.ge) (G.acute xx bb hzx.ge hzb.ge)
  · exact ⟨e,H⟩
  · exact (G.no_middle H xx aa hz hb hzx hzb hza).elim
  exact (G.no_middle H bb xx hz ha hzb hza hzx).elim

lemma between_ne (hz : z ∈ lastLayer X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ lastLayer X D s) (hn : a ≠ b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t)
    (hy : y ∈ lastLayer X D s) (hne : z ≠ y) (hya : t ≤ dist y a) (hyb : t ≤ dist y b) :
    False := by
  obtain ⟨e,H⟩ := G.bracket hz ha hb hx hn hza hzb hzx
  have hl := G.last_diam hz hy
  exact (H.barrier G.tpos hza.le hzb.le hzx.ge hne hl (by linarith only [hl,G.tpos])
    le_rfl hya hyb).not_ge (G.last_diam hy hx)

end HighRay

structure ThirdMark (X : Finset Pt) (D s t e : ℝ) (z a b : Pt) : Prop extends HighRay X D s t where
  hz : z ∈ unused X D s
  ha : a ∈ outer X D s
  hb : b ∈ outer X D s
  za : dist z a = t
  zb : dist z b = t
  face : Spin e z a b
  sign : e^2=1
  extra : ∃ x ∈ lastLayer X D s, dist z x = t
end

-- ClearMark
section
namespace HighRay
variable (G : HighRay X D s t)
include G

lemma clear_s (hz : z ∈ lastLayer X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ lastLayer X D s) (hn : a ≠ b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t)
    (hu : u ∈ outer X D s) (hua : s ≤ dist u a) (hub : s ≤ dist u b) : False := by
  obtain ⟨e,H⟩ := G.bracket hz ha hb hx hn hza hzb hzx
  have hl := G.rest_limit (last_rest hz) (outer_X hu)
  have hu' := G.rest_limit (last_rest hx) (outer_X hu)
  rw [dist_comm] at hu'
  exact (H.barrier G.tpos hza.le hzb.le hzx.ge (outer_ne_last hu hz).symm hl
    (by linarith only [hl,G.four_t]) G.lt.le hua hub).not_ge hu'

lemma clear_t (hz : z ∈ lastLayer X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ lastLayer X D s) (hn : a ≠ b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t)
    (hu : u ∈ innerEnds X D s) (hua : t ≤ dist u a) (hub : t ≤ dist u b) : False := by
  obtain ⟨e,H⟩ := G.bracket hz ha hb hx hn hza hzb hzx
  have hl := G.last_limit hz (inner_rest hu)
  have hu' := G.last_limit hx (inner_rest hu)
  rw [dist_comm] at hu'
  exact (H.barrier G.tpos hza.le hzb.le hzx.ge (outer_ne_last (inner_outer hu) hz).symm hl
    (by linarith only [hl,G.tpos]) le_rfl hua hub).not_ge hu'

lemma outer_focus (H : MidRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hz : z ∈ lastLayer X D s) (hx : x ∈ outer X D s)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) (hzx : dist z x ≤ t) :
    ∃ u ∈ outer X D s, s ≤ dist u a ∧ s ≤ dist u b := by
  rcases mem_union.mp hx with hv|hr
  · obtain ⟨u,hu,hxu⟩ := active_support hv
    obtain ⟨hua,hub⟩ := G.middle_partner H ha hb (active_sub hu) hza hzb hzx
      (G.rest_limit (last_rest hz) (active_sub hu)) ((dist_comm _ _).trans hxu)
    exact ⟨u,pin_outer hu,G.gap.le.trans_eq hua.symm,G.gap.le.trans_eq hub.symm⟩
  obtain ⟨u,hu,_,hua,hub⟩ := G.inner_focus H ha hb hz hr hza hzb
  exact ⟨u,inner_outer hu,hua.ge,hub.ge⟩

end HighRay

lemma Top.base_s (T : Top X D s) (B : Base (outer X D s) a b) : s ≤ dist a b := by
  rcases mem_union.mp B.left with ha|ha
  · exact T.gap.le.trans_eq (T.outer_D ha B).symm
  exact (T.inner_mate ha B).2.ge

namespace ThirdMark
variable (H : ThirdMark X D s t e z a b)
include H

lemma rev : ThirdMark X D s t (-e) z b a :=
  ⟨H.toHighRay,H.hz,H.hb,H.ha,H.zb,H.za,H.face.rev,sign_neg H.sign,H.extra⟩

lemma clean (hu : u ∈ outer X D s) (hua : s ≤ dist u a) (hub : s ≤ dist u b) : False := by
  obtain ⟨x,hx,h⟩ := H.extra
  exact H.clear_s (unused_last H.hz) H.ha H.hb hx H.face.bc H.za H.zb h hu hua hub

lemma step : Step (outer X D s) e a b := by
  refine ⟨H.outer_held,H.sign,H.ha,H.hb,H.face.bc,?_⟩
  intro x hx hax hbx
  apply (H.outer_held.spin_or H.sign H.ha H.hb hx H.face.bc hax hbx).resolve_right
  intro h
  have hl := H.unused_le H.hz (outer_X hx)
  have F : DiskCap z t e a b x := ⟨H.tpos,H.za,H.zb,hl,H.face,h⟩
  have G : MidRay e z a x b := ⟨H.sign,F.left,F.right,H.face,
    H.acute (outer_X H.ha) (outer_X H.hb) H.za.ge H.zb.ge⟩
  obtain ⟨u,hu,hua,hub⟩ := H.outer_focus G (outer_X H.ha) (outer_X H.hb) (unused_last H.hz)
    hx H.za.ge H.zb.ge hl
  exact H.clean hu hua hub

lemma jump : ∃ p q, Jump (outer X D s) e a b p q := by
  rcases H.outer_paired.shared H.step with ⟨p,A,B⟩|h
  · exact (H.clean A.right (H.base_s A.toBase.flip) (H.base_s B.toBase.flip)).elim
  exact h

lemma short (hu : u ∈ innerEnds X D s) (hua : t ≤ dist u a) : dist u b < t := by
  obtain ⟨x,hx,h⟩ := H.extra
  exact lt_of_not_ge fun h' =>
    H.clear_t (unused_last H.hz) H.ha H.hb hx H.face.bc H.za H.zb h hu hua h'

lemma unique (hy : y ∈ lastLayer X D s) (hya : t ≤ dist y a) (hyb : t ≤ dist y b) :
    z = y := by
  obtain ⟨x,hx,h⟩ := H.extra
  by_contra hn
  exact H.between_ne (unused_last H.hz) H.ha H.hb hx H.face.bc H.za H.zb h hy hn hya hyb

end ThirdMark
end

-- OuterSense
section
lemma signed_trans (h : Spin e a b c) (k : Spin e a c d) (hb : 0 < along a u b)
    (hc : 0 < along a u c) (hd : 0 < along a u d) : Spin e a b d :=
  pos_of_mul_pos_left ((spin_dot e a u b c d) ▸ add_pos (mul_pos h hd) (mul_pos k hb)) hc.le

namespace Top
variable (T : Top X D s)
include T

lemma outer_support (ha : a ∈ outer X D s) :
    ∃ u ∈ outer X D s, a ≠ u ∧ ∀ z ∈ X, dist z u ≤ dist a u := by
  rcases mem_union.mp ha with hv|hr
  · obtain ⟨u,hu,h⟩ := active_support hv
    exact ⟨u,pin_outer hu,ne_of_length h T.pos,fun z hz => (T.bound z hz u (active_sub hu)).trans_eq h.symm⟩
  obtain ⟨u,hu,h⟩ := active_support hr
  exact ⟨u,inner_outer hu,ne_of_length h T.positive,fun z hz =>
    (dist_comm _ _).trans_le ((T.rest_limit (inner_rest hu) hz).trans_eq h.symm)⟩

lemma outer_trans (ha : a ∈ outer X D s) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (h : Spin e a b c) (k : Spin e a c d) : Spin e a b d := by
  obtain ⟨u,_,_,hu⟩ := T.outer_support ha
  exact signed_trans h k
    (strict_along ((dist_comm _ _).trans_le (hu _ hb)) h.ab)
    (strict_along ((dist_comm _ _).trans_le (hu _ hc)) h.ac)
    (strict_along ((dist_comm _ _).trans_le (hu _ hd)) k.ac)

lemma arc_split (ha : a ∈ outer X D s) (hb : b ∈ outer X D s) (hz : z ∈ X) (hx : x ∈ X)
    (h : Spin e z a b) (k : Spin e a x b) : Spin e z a x ∧ Spin e z x b := by
  exact ⟨(T.outer_trans ha hx (outer_X hb) hz k h.rot).rot.rot,
    (T.outer_trans hb hz (outer_X ha) hx h.rot.rot k.rot.rot).rot⟩

lemma insert_supported (hz : z ∈ lastLayer X D s) (_ha : a ∈ X) (hza : dist z a = s) :
    Held (insert z ((outer X D s).filter fun x => dist x a ≤ s)) := by
  intro u hu
  rcases mem_insert.mp hu with rfl|hu
  · refine ⟨a,fun x hx => ?_⟩
    rcases mem_insert.mp hx with rfl|h
    · exact le_rfl
    exact (mem_filter.mp h).2.trans_eq hza.symm
  obtain ⟨v,_,_,hv⟩ := T.outer_support (mem_filter.mp hu).1
  refine ⟨v,fun x hx => hv _ ?_⟩
  rcases mem_insert.mp hx with rfl|h
  · exact last_X hz
  exact outer_X (mem_filter.mp h).1

lemma outer_insert (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hza : dist z a = s)
    (hb : b ∈ outer X D s) (hab : dist a b ≤ s) (hn : a ≠ b) : turn z a b ≠ 0 := by
  have h₀ := T.positive
  have va := pin_outer (D:=D) (s:=s) (show a ∈ active X D from by
    by_contra h
    exact (mem_sdiff.mp hz).2 (mem_pin (last_rest hz) (mem_sdiff.mpr ⟨ha,h⟩) hza))
  have H := T.insert_supported hz ha hza
  exact H.general (mem_insert_self _ _) (mem_insert_of_mem (mem_filter.mpr
    ⟨va,by rw [dist_self];exact h₀.le⟩)) (mem_insert_of_mem (mem_filter.mpr
    ⟨hb,(dist_comm _ _).trans_le hab⟩)) (ne_of_length hza h₀) (outer_ne_last hb hz).symm hn

end Top
end

-- LongSweep
section
lemma last_pin (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hza : dist z a = s) :
    a ∈ active X D := by
  by_contra h
  exact (mem_sdiff.mp hz).2 (mem_pin (last_rest hz) (mem_sdiff.mpr ⟨ha,h⟩) hza)

lemma Third.rim_short (G : Third X D s t)
    (hz : z ∈ lastLayer X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ innerEnds X D s) (hza : dist z a = s) (hab : dist a b ≤ s)
    (H : MidRay e z a x b) (hzb : t ≤ dist z b) : False := by
  obtain ⟨u,hu,hxu⟩ := active_support hx
  have F := G.insert_supported hz (outer_X ha) hza
  have hz' : z ∈ insert z ((outer X D s).filter fun x => dist x a ≤ s) := mem_insert_self _ _
  have ha' : a ∈ insert z ((outer X D s).filter fun x => dist x a ≤ s) :=
    mem_insert_of_mem (mem_filter.mpr ⟨ha,by rw [dist_self];exact G.positive.le⟩)
  have hb' : b ∈ insert z ((outer X D s).filter fun x => dist x a ≤ s) :=
    mem_insert_of_mem (mem_filter.mpr ⟨hb,(dist_comm _ _).trans_le hab⟩)
  have hx' : x ∈ insert z ((outer X D s).filter fun x => dist x a ≤ s) :=
    mem_insert_of_mem (mem_filter.mpr ⟨inner_outer hx,G.rest_limit (inner_rest hx) (outer_X ha)⟩)
  have hu' : u ∈ insert z ((outer X D s).filter fun x => dist x a ≤ s) :=
    mem_insert_of_mem (mem_filter.mpr ⟨inner_outer hu,G.rest_limit (inner_rest hu) (outer_X ha)⟩)
  have hzx := G.last_limit hz (inner_rest hx)
  rcases F.spin_or H.sign hz' hx' hu' H.left.ac (outer_ne_last (inner_outer hu) hz).symm
      (ne_of_length hxu G.positive) with h|h
  · have hh := F.monge_dir hz' ha' hx' hu' H.left h
    rw [dist_comm a u] at hh
    linarith only [hh,hza,hxu,hzx,G.rest_limit (inner_rest hu) (outer_X ha),G.lt]
  have hh := F.monge_dir hz' hb' hx' hu' H.right.rev h.rev
  rw [dist_comm b u] at hh
  linarith only [hh,hxu,hzx,hzb,G.rest_limit (inner_rest hu) (outer_X hb)]

lemma HighThird.not_turned (G : HighThird X D s t) (_hz : z ∈ lastLayer X D s) (_ha : a ∈ X)
    (_hb : b ∈ X) (hab : dist a b = D) (hza : dist z a = s) (hzb : dist z b = t) :
    turn z a b ≠ 0 := by
  intro h
  have hh := coords z a b
  have hl := along_eq z a b
  rw [hza,hzb,h] at hh
  rw [hza,hzb,hab] at hl
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show along z a b^2 = (s*t)^2 by
    rw [mul_pow];linarith only [hh]) with h|h
  · have hd : s-t < D := by linarith only [G.tpos,G.gap]
    linarith only [hl,h,(sq_lt_sq₀ (sub_nonneg.mpr G.lt.le) G.pos.le).mpr hd]
  have ht : D < s+t := by
    linarith only [G.high,G.height,G.pos]
  linarith only [hl,h,(sq_lt_sq₀ G.pos.le (G.pos.le.trans ht.le)).mpr ht]
end

-- HighField
section
structure HighField (X : Finset Pt) (D s t : ℝ) : Prop extends HighRay X D s t where
  space : ∀ ⦃a b e⦄, Base (active X D) a b → e^2=1 →
    ∀ y, ∃ x ∈ active X D, Spin e a x b ∧ x ≠ y

lemma HighThird.field (G : HighThird X D s t) (h : 3 ≤ components X D) :
    HighField X D s t := by
  refine ⟨G.rays h,?_⟩
  intro a b e B he y
  obtain ⟨x,_,S,h,_,hy⟩ := G.far_strip h B y he
  exact ⟨x,S.left,h,fun h => hy (.inl h.symm)⟩

namespace HighField
variable (G : HighField X D s t)
include G

lemma spare (hz : z ∈ lastLayer X D s) (B : Base (active X D) a b) (hza : dist z a = s)
    (he : e^2=1) : ∃ x ∈ active X D, Spin e a x b ∧ dist z x ≤ t := by
  obtain ⟨u,hu,h₁,_⟩ := G.space B he a
  by_cases h : dist z u ≤ t
  · exact ⟨u,hu,h₁,h⟩
  have hzu := G.next (last_X hz) (active_sub hu) (G.rest_limit (last_rest hz) (active_sub hu))
    (lt_of_not_ge h)
  obtain ⟨x,hx,h₂,hn⟩ := G.space B he u
  refine ⟨x,hx,h₂,?_⟩
  by_contra! h'
  have hzx := G.next (last_X hz) (active_sub hx) (G.rest_limit (last_rest hz) (active_sub hx)) h'
  have hh : ({a,x,u} : Finset Pt) ⊆ shell (active X D) z s := by
    rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_shell.mpr ⟨B.left,hza⟩,mem_shell.mpr ⟨hx,hzx⟩,mem_shell.mpr ⟨hu,hzu⟩⟩
  have hi := (card_le_card hh).trans (G.rest_two (last_rest hz))
  simp [hn,h₁.ab,h₂.ab] at hi

lemma s_other (hz : z ∈ lastLayer X D s) (B : Base (active X D) a b) (hza : dist z a = s) :
    dist z b < t := by
  have hb := G.mixed (active_sub B.left) (active_sub B.right) (last_X hz) (G.base_pin B)
    ((dist_comm _ _).trans hza)
  rw [dist_comm] at hb
  refine hb.lt_of_ne fun h => ?_
  obtain ⟨e,he,h₁⟩ := dir_of_ne
    (G.not_turned hz (active_sub B.left) (active_sub B.right) (G.base_pin B) hza h)
  obtain ⟨x,hx,h₂,hx'⟩ := G.spare hz B hza he
  obtain ⟨h₃,h₄⟩ := G.arc_split (pin_outer B.left) (pin_outer B.right) (last_X hz) (active_sub hx) h₁ h₂
  have F : MidRay e z a x b := ⟨he,h₃,h₄,h₁,
    G.acute (active_sub B.left) (active_sub B.right) (G.lt.le.trans_eq hza.symm) h.ge⟩
  obtain ⟨u,hu,hxu⟩ := active_support hx
  obtain ⟨hua,hub⟩ := G.middle_partner F (active_sub B.left) (active_sub B.right) (active_sub hu)
    (G.lt.le.trans_eq hza.symm) h.ge hx' (G.rest_limit (last_rest hz) (active_sub hu))
    ((dist_comm _ _).trans hxu)
  exact G.no_triangle (active_sub hu) (active_sub B.left) (active_sub B.right) hua hub (G.base_pin B)

end HighField
end

-- Reach
section
/-- Two contacts of an inner point. -/
structure Reach (X : Finset Pt) (D s t e : ℝ) (z a b : Pt) : Prop extends HighField X D s t where
  hz : z ∈ lastLayer X D s
  va : a ∈ active X D
  hb : b ∈ outer X D s
  za : dist z a = s
  zb : dist z b = t
  face : Spin e z a b
  sign : e^2=1

lemma HighField.reach (G : HighField X D s t)
    (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hb : b ∈ outer X D s)
    (hza : dist z a = s) (hzb : dist z b = t) :
    ∃ e, Reach X D s t e z a b := by
  have h : dist a b ≤ s := by
    apply G.cap _ ha _ (outer_X hb)
    intro hd
    exact (G.s_other hz (G.pin_base ha (outer_X hb) hd) hza).ne hzb
  have hn : a ≠ b := by rintro rfl;exact G.lt.ne (hzb.symm.trans hza)
  obtain ⟨e,he,h⟩ := dir_of_ne (G.outer_insert hz ha hza hb h hn)
  exact ⟨e,G,hz,last_pin hz ha hza,hb,hza,hzb,h,he⟩

namespace Reach
variable (F : Reach X D s t e z a b)
include F

lemma ha : a ∈ outer X D s := pin_outer F.va
lemma xa : a ∈ X := active_sub F.va
lemma xb : b ∈ X := outer_X F.hb
lemma xz : z ∈ X := last_X F.hz

lemma ab : dist a b ≤ s :=
  F.cap _ F.xa _ F.xb fun h => (F.s_other F.hz (F.pin_base F.xa F.xb h) F.za).ne F.zb

lemma middle (hx : x ∈ outer X D s) (h : Spin e a x b) : MidRay e z a x b := by
  obtain ⟨h₁,h₂⟩ := F.arc_split F.ha F.hb F.xz (outer_X hx) F.face h
  exact ⟨F.sign,h₁,h₂,F.face,F.acute F.xa F.xb (F.lt.le.trans_eq F.za.symm) F.zb.ge⟩

lemma sweep (hx : x ∈ outer X D s) (h : Spin e a x b) (hxs : dist z x ≠ s) :
    ∃ u, Base (active X D) u a ∧ Base (active X D) u x ∧ Base (active X D) u b := by
  have H := F.middle hx h
  rcases mem_union.mp hx with hv|hr
  · obtain ⟨u,hu,hxu⟩ := active_support hv
    have hux := (dist_comm _ _).trans hxu
    have ht := F.cap_t F.xz (outer_X hx)
      ((F.rest_limit (last_rest F.hz) (outer_X hx)).lt_of_ne hxs)
    obtain ⟨hua,hub⟩ := F.middle_partner H F.xa F.xb (active_sub hu)
      (F.lt.le.trans_eq F.za.symm) F.zb.ge ht (F.rest_limit (last_rest F.hz) (active_sub hu)) hux
    exact ⟨u,F.pin_base (active_sub hu) F.xa hua,F.pin_base (active_sub hu) (outer_X hx) hux,
      F.pin_base (active_sub hu) F.xb hub⟩
  exact (F.rim_short F.hz F.ha F.hb hr F.za F.ab H F.zb.ge).elim

lemma step_or_fan (hn : ∀ x ∈ outer X D s, Spin e a x b → dist z x ≠ s) :
    Step (outer X D s) e a b ∨ ∃ u, Base (active X D) u a ∧ Base (active X D) u b := by
  by_cases k : ∃ x ∈ outer X D s, Spin e a x b
  · obtain ⟨x,hx,h⟩ := k
    obtain ⟨u,A,_,B⟩ := F.sweep hx h (hn x hx h)
    exact .inr ⟨u,A,B⟩
  exact .inl ⟨F.outer_held,F.sign,F.ha,F.hb,F.face.bc,fun x hx hax hbx =>
    (F.outer_held.spin_or F.sign F.ha F.hb hx F.face.bc hax hbx).resolve_right
      (fun h => k ⟨x,hx,h⟩)⟩

lemma choice (hn : ∀ x ∈ outer X D s, Spin e a x b → dist z x ≠ s) :
    (∃ p q, Jump (outer X D s) e a b p q) ∨
    ∃ u, Base (active X D) u a ∧ Base (active X D) u b := by
  rcases F.step_or_fan hn with L|h
  · rcases F.outer_paired.shared L with ⟨u,A,B⟩|k
    · have U := (F.base_outer F.va).mp A.toBase
      exact .inr ⟨u,U.flip,(F.base_outer U.right).mp B.toBase.flip⟩
    exact .inl k
  exact .inr h

end Reach
end

-- CentralPin
section
namespace HighThird
variable (G : HighThird X D s t)
include G

lemma s_cast (hza : dist z a = s) (hua : dist u a = D)  :
    2*t*rayProj z u a ≤ dist z u^2 + t^2 - s^2 := by
  have hn : z ≠ a := dist_pos.mp (G.positive.trans_eq hza.symm)
  have h₀ : D-s ≤ dist z u := by
    linarith only [dist_triangle u z a,dist_comm z u,hza,hua]
  have h₁ := (sq_le_sq₀ (sub_pos.mpr G.gap).le dist_nonneg).mpr h₀
  have h₃ := rayProj_eq (u:=u) hn
  have h₄ := along_eq z u a
  rw [hza] at h₃
  rw [hza,hua] at h₄
  have ht := G.tpos
  have hs := G.positive
  have hD := G.pos
  apply le_of_mul_le_mul_left _ (show 0 < s by positivity)
  linarith only [congrArg (fun v => t*v) h₃,congrArg (fun v => t*v) h₄,
    mul_le_mul_of_nonneg_left h₁ (sub_pos.mpr G.lt).le,
    mul_nonneg (show 0 ≤ s*(D+t) by positivity) (show 0 ≤ t+D-2*s by linarith only [G.height])]

lemma s_proj (hza : dist z a = s) (hua : dist u a = D) (hzb : t ≤ dist z b)
    (hub : dist u b ≤ s) (hzu : dist z u ≤ s) :
    rayProj z u a ≤ rayProj z u b :=
  le_of_mul_le_mul_left ((G.s_cast hza hua).trans (ray_above G.tpos hzb hzu hub))
    (mul_pos zero_lt_two G.tpos)

lemma s_center (H : MidRay e z b a c) (hu : u ∈ X) (hb : b ∈ X)
    (hza : dist z a = s) (hua : dist u a = D) (hzb : t ≤ dist z b) (hzc : t ≤ dist z c)
    (hub : dist u b ≤ s) (huc : dist u c ≤ s) (hzu : dist z u ≤ s) :
    dist u b = s ∧ dist z b < s := by
  have hn : z ≠ u := by rintro rfl;exact G.gap.ne (hza.symm.trans hua)
  have h := H.negative (G.s_proj hza hua hzb hub hzu) (G.s_proj hza hua hzc huc hzu) hn
  have k : dist z b < dist u b := lt_of_not_ge fun h' => h.asymm (ray_pos hn h')
  exact ⟨G.next hu hb hub (hzb.trans_lt k),k.trans_le hub⟩

end HighThird
end

-- ReachLock
section
lemma MidRay.no_peak (H : MidRay e z a u b) (ht : 0 < t) (h₀ : 3*dist z u < 4*t)
    (ha : 2*t*rayProj z u a ≤ dist z u^2)
    (hb : 2*t*rayProj z u b ≤ dist z u^2) : False := by
  have h := H.peak_bound (r:=dist z u^2/(2*t))
    ((le_div_iff₀ (by positivity)).mpr (by linarith only [ha]))
    ((le_div_iff₀ (by positivity)).mpr (by linarith only [hb])) (by positivity)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at h
  linarith only [h,mul_lt_mul_of_pos_right h₀ (dist_pos.mpr H.left.ac)]

lemma MidRay.force (H : MidRay e z a x b) (ht : 0 < t) (h₀ : 3*dist z u < 4*t)
    (ha : 2*t*rayProj z u a ≤ dist z u^2 + t^2 - r^2)
    (hb : 2*t*rayProj z u b ≤ dist z u^2 + t^2 - r^2)
    (hx : t ≤ dist z x) (hu : z ≠ u) (hd : dist z u ≤ r) (hr : t ≤ r) :
    r < dist u x := by
  by_contra! hn
  have h₃ := ray_above ht hx hd hn
  have hp := H.peak (le_of_mul_le_mul_left (ha.trans h₃) (by positivity : 0 < 2*t))
    (le_of_mul_le_mul_left (hb.trans h₃) (by positivity : 0 < 2*t)) hu
  have hf := (sq_le_sq₀ ht.le (ht.le.trans hr)).mpr hr
  exact hp.no_peak ht h₀ (by linarith only [ha,hf]) (by linarith only [hb,hf])

namespace Reach
variable (F : Reach X D s t e z a b)
include F

lemma locked (H : MidRay e z a x b) (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (hy : y ∈ lastLayer X D s) (hya : dist y a = s) (hyb : t ≤ dist y b) : z = y := by
  by_contra hn
  have hl := F.last_diam F.hz hy
  have h₁ := ray_below F.positive F.face.ab F.za.le (hl.trans F.lt.le) hya.ge
  have h₂ := ray_below F.tpos F.face.ac F.zb.le hl hyb
  have hk : 2*t*rayProj z y a ≤ dist z y^2 + t^2 - t^2 := by
    by_cases h : rayProj z y a ≤ 0
    · linarith only [mul_nonpos_of_nonneg_of_nonpos F.tpos.le h,sq_nonneg (dist z y)]
    linarith only [h₁,mul_le_mul_of_nonneg_right F.lt.le (le_of_not_ge h)]
  exact (H.force F.tpos (by linarith only [hl,F.tpos]) hk h₂ hzx.ge hn hl le_rfl).not_ge
    (F.last_diam hy hx)

lemma escape (H : MidRay e z a x b) (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) : dist u b < s := by
  have hl := F.rest_limit (last_rest F.hz) (active_sub B.left)
  by_contra! h
  have h₁ := F.s_cast F.za (F.base_pin B)
  have h₂ := ray_below F.tpos F.face.ac F.zb.le hl h
  have hn := (outer_ne_last (pin_outer B.left) F.hz).symm
  have he := H.force F.tpos (by linarith only [hl,F.four_t]) h₁ h₂ hzx.ge hn hl F.lt.le
  rw [dist_comm] at he
  exact he.not_ge (F.rest_limit (last_rest hx) (active_sub B.left))

lemma inner_s (H : MidRay e z a x b) (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : t ≤ dist u b) : dist u x = s := by
  have hl := (F.s_other F.hz B.flip F.za).le
  have h₁ := F.s_cast F.za (F.base_pin B)
  have h₂ := ray_below F.tpos F.face.ac F.zb.le hl hub
  have hn := (outer_ne_last (pin_outer B.left) F.hz).symm
  refine F.next (active_sub B.left) (last_X hx) ((dist_comm _ _).trans_le
    (F.rest_limit (last_rest hx) (active_sub B.left))) (H.force F.tpos
    (by linarith only [hl,F.tpos]) ?_ h₂ hzx.ge hn hl le_rfl)
  linarith only [h₁,(sq_le_sq₀ F.tpos.le F.positive.le).mpr F.lt.le]

end Reach
end

-- ReachLine
section
lemma HighThird.collapse (G : HighThird X D s t) (hza : dist z a = s)
    (hzx : dist z x = t) (hua : dist u a = D) (hux : dist u x ≤ s)
    (h : turn z a x = 0) (ha : 0 ≤ along z a x) :
    dist z u = D-s ∧ D+t = 2*s := by
  have hs := G.positive
  have ht := G.tpos
  have hd := G.pos
  have he := coords z a x
  rw [h,hza,hzx] at he
  have hk : along z a x = s*t := (sq_eq_sq₀ ha (by positivity)).mp (by
    rw [mul_pow];linarith only [he])
  have hp := coord_dot z a x u
  rw [hk,h,hza] at hp
  have hp' : t*along z a u = s*along z x u :=
    mul_left_cancel₀ hs.ne' (by linarith only [hp] : s*(t*along z a u)=s*(s*along z x u))
  have h₁ := along_eq z a u
  have h₂ := along_eq z x u
  rw [hza,dist_comm a u,hua] at h₁
  rw [hzx,dist_comm x u] at h₂
  have hl : D-s ≤ dist z u := by linarith only [dist_triangle u z a,dist_comm z u,hza,hua]
  have hh : 0 ≤ D+t-2*s := by linarith only [G.height]
  have h₀ : (s-t)*(dist z u^2-(D-s)^2)+s*(D+t)*(D+t-2*s) ≤ 0 := by
    linarith only [hp',congrArg (fun v => t*v) h₁,congrArg (fun v => s*v) h₂,
      mul_le_mul_of_nonneg_left (sq_cap hux) hs.le]
  have hn := sub_nonneg.mpr ((sq_le_sq₀ (sub_pos.mpr G.gap).le dist_nonneg).mpr hl)
  have hf := sub_pos.mpr G.lt
  have hg : 0 < s*(D+t) := by positivity
  constructor
  · apply le_antisymm _ hl
    by_contra! h'
    have hk := sub_pos.mpr ((sq_lt_sq₀ (sub_pos.mpr G.gap).le dist_nonneg).mpr h')
    exact h₀.not_gt (add_pos_of_pos_of_nonneg (mul_pos hf hk) (mul_nonneg hg.le hh))
  by_contra h'
  exact h₀.not_gt (add_pos_of_nonneg_of_pos (mul_nonneg hf.le hn)
    (mul_pos hg (lt_of_le_of_ne hh (Ne.symm (sub_ne_zero.mpr h')))))

namespace Reach
variable (F : Reach X D s t e z a b)
include F

lemma side (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) : turn z a x ≠ 0 := by
  intro h
  obtain ⟨u,hu,hau⟩ := active_support F.va
  have hua := (dist_comm _ _).trans hau
  have hux := (dist_comm _ _).trans_le (F.rest_limit (last_rest hx) (active_sub hu))
  obtain ⟨hd,he⟩ := F.collapse F.za hzx hua hux h
    (F.acute F.xa (last_X hx) (F.lt.le.trans_eq F.za.symm) hzx.ge)
  have h₁ := along_eq z a u
  rw [F.za,hd,hau] at h₁
  have h₂ : along z a u = -s*(D-s) := by linarith only [h₁]
  have h₃ := coords z a u
  rw [F.za,hd,h₂] at h₃
  have h₄ : turn z a u = 0 := by
    apply sq_eq_zero_iff.mp
    linarith only [h₃]
  have h₅ := coord_dot z a u b
  rw [h₂,h₄,F.za] at h₅
  have hp : along z u b ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (sq_pos_of_pos F.positive)
    rw [← h₅,zero_mul,add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr F.positive.le) (sub_pos.mpr F.gap).le)
      (F.acute F.xa F.xb (F.lt.le.trans_eq F.za.symm) F.zb.ge)
  have hq : t < dist u b := by
    apply (sq_lt_sq₀ F.tpos.le dist_nonneg).mp
    have hr := along_eq z u b
    rw [F.zb,hd] at hr
    linarith only [hr,hp,sq_pos_of_pos (sub_pos.mpr F.gap)]
  have hb : turn u b z ≠ 0 := by
    intro h'
    have hi := coord_cross z a u b
    rw [h₂,h₄,turn_cycle z u b,h'] at hi
    have hf : turn z a b = 0 := (mul_eq_zero.mp
      (show -s*(D-s)*turn z a b = 0 by linarith only [hi])).resolve_left
        (mul_ne_zero (neg_ne_zero.mpr F.positive.ne') (sub_pos.mpr F.gap).ne')
    have := F.face
    simp [Spin,hf] at this
  have hn : dist u b < s := by
    linarith only [strict_triangle hb,hd,he,F.zb,dist_comm z u]
  exact hq.not_ge (F.cap_t (active_sub hu) F.xb hn)

end Reach
end

-- ReachInner
section
lemma spin_cases (he : e^2=1) (h : turn z a b ≠ 0) : Spin e z a b ∨ Spin e z b a := by
  rcases (mul_ne_zero (show e ≠ 0 by rintro rfl;norm_num at he) h).lt_or_gt with k|k
  · exact Or.inr (by rwa [Spin,turn_swap,mul_neg,neg_pos])
  exact Or.inl k

lemma Spin.sign_eq (h : Spin e z a b) (k : Spin f z a b) (he : e^2=1) (hf : f^2=1) :
    e = f := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans hf.symm) with g|g
  · exact g
  subst e
  exact (k.skew (spin_neg.mp h)).elim

namespace Reach
variable (F : Reach X D s t e z a b)
include F

lemma partner (B : Base (active X D) a u) : Spin e a b u := by
  have hn : b ≠ u := by rintro rfl;exact F.gap.not_ge ((F.base_pin B).symm.trans_le F.ab)
  refine (F.outer_held.spin_or F.sign F.ha F.hb (pin_outer B.right) F.face.bc B.ne hn).resolve_right ?_
  intro h
  obtain ⟨v,A,H,_⟩ := F.sweep (pin_outer B.right) h ((F.s_other F.hz B F.za).trans F.lt).ne
  exact F.no_triangle (active_sub A.left) F.xa (active_sub B.right)
    (F.base_pin A) (F.base_pin H) (F.base_pin B)

lemma unique (H : Reach X D s t f y a b) : z = y := by
  obtain ⟨u,hu,hau⟩ := active_support F.va
  have B := F.pin_base F.xa (active_sub hu) hau
  have he := (F.partner B).sign_eq (H.partner B) F.sign H.sign
  subst f
  refine eq_of_radii_on_side F.face.bc
    (by rw [dist_comm a z,dist_comm a y,F.za,H.za])
    (by rw [dist_comm b z,dist_comm b y,F.zb,H.zb]) ?_
  have hp := mul_pos F.face.rot H.face.rot
  rw [mul_mul_mul_comm,← sq,F.sign,one_mul] at hp
  exact hp.le

lemma za' : t ≤ dist z a := F.lt.le.trans_eq F.za.symm

lemma inside (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) : Spin e z x b := by
  refine (spin_cases F.sign (F.two_dirs (last_X hx) F.xb hzx F.zb
    (outer_ne_last F.hb hx).symm)).resolve_right ?_
  intro h
  have H := MidRay.of F.sign F.face h (F.acute F.xa F.xb F.za' F.zb.ge)
    (F.acute F.xa (last_X hx) F.za' hzx.ge)
  rcases mem_union.mp F.hb with hv|hr
  · obtain ⟨u,hu,hbu⟩ := active_support hv
    have hux := (F.middle_partner H F.xa (last_X hx) (active_sub hu) F.za' hzx.ge F.zb.le
      (F.rest_limit (last_rest F.hz) (active_sub hu)) ((dist_comm _ _).trans hbu)).2
    exact (mem_sdiff.mp (last_rest hx)).2 (mem_pin' (active_sub hu) (last_X hx) hux)
  obtain ⟨u,hu,_,_,hux⟩ := F.inner_focus H F.xa (last_X hx) F.hz hr F.za' hzx.ge
  exact F.lt.not_ge (hux.symm.trans_le ((dist_comm _ _).trans_le (F.last_limit hx (inner_rest hu))))

lemma division (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) :
    MidRay e z a x b ∨ MidRay e z x a b := by
  have h := F.inside hx hzx
  rcases spin_cases F.sign (F.side hx hzx) with k|k
  · exact .inl ⟨F.sign,k,h,F.face,F.acute F.xa F.xb F.za' F.zb.ge⟩
  exact .inr ⟨F.sign,k,F.face,h,F.acute (last_X hx) F.xb hzx.ge F.zb.ge⟩

lemma outside (H : MidRay e z x a b) (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) : dist u x = s ∧ dist u b = s := by
  have hu := active_sub B.left
  have hux := (dist_comm _ _).trans_le (F.rest_limit (last_rest hx) hu)
  have hl := F.rest_limit (last_rest F.hz) hu
  exact ⟨(F.s_center H hu (last_X hx) F.za (F.base_pin B) hzx.ge F.zb.ge hux hub hl).1,
    (F.s_center H.rev hu F.xb F.za (F.base_pin B) F.zb.ge hzx.ge hub hux hl).1⟩

end Reach
end

-- ReachLeaf
section
namespace HighRay
variable (G : HighRay X D s t)
include G

omit G in
lemma three_eq (hz : z ∈ lastLayer X D s) (hu : u ∈ active X D)
    (hxa : x ≠ a) (hxb : x ≠ b)
    (hzx : dist z x = t) (hza : dist z a = t) (hzb : dist z b = t)
    (hux : dist u x = s) (hua : dist u a = s) (hub : dist u b = s) : a = b := by
  have hh : ({x,a,b} : Finset Pt).card ≤ 2 :=
    circles_bound (active_ne_rest hu (last_rest hz)).symm (fun y hy => by
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl|rfl <;> assumption)
      (fun y hy => by
        simp only [mem_insert,mem_singleton] at hy
        rcases hy with rfl|rfl|rfl <;> assumption) (r:=t) (s:=s)
  by_contra hn
  simp [hxa,hxb,hn] at hh

lemma shadow (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hx : x ∈ lastLayer X D s)
    (hy : y ∈ lastLayer X D s) (hza : dist z a = s)
    (hzx : dist z x = t) (hzy : dist z y = t)
    (B : Base (active X D) u a) (huy : dist u y = s)
    (hl : Spin e z a x) (hr : Spin e z x y) (he : e^2=1) : False := by
  have hd := G.lt.le.trans_eq hza.symm
  have H := MidRay.of he hl hr (G.acute ha (last_X hx) hd hzx.ge) (G.acute ha (last_X hy) hd hzy.ge)
  have hzu := G.rest_limit (last_rest hz) (active_sub B.left)
  have hn := (active_ne_rest B.left (last_rest hz)).symm
  have h₁ := G.s_cast hza (G.base_pin B)
  have h₂ := ray_below G.tpos H.span.ac hzy.le hzu huy.ge
  exact (H.force G.tpos (by linarith only [G.four_t,hzu]) h₁ h₂ hzx.ge hn hzu G.lt.le).not_ge
    ((dist_comm _ _).trans_le (G.rest_limit (last_rest hx) (active_sub B.left)))

end HighRay

namespace Reach
variable (F : Reach X D s t e z a b)
include F

lemma shape (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : t ≤ dist u b) (hub' : dist u b ≤ s) :
    dist u x = s ∧ (dist u b < s → Spin e z a x) := by
  rcases F.division hx hzx with H|H
  · exact ⟨F.inner_s H hx hzx B hub,fun _ => H.left⟩
  obtain ⟨h,h'⟩ := F.outside H hx hzx B hub'
  exact ⟨h,fun h'' => (h''.ne h').elim⟩

lemma leaf (B : Base (active X D) u a) (hub : t ≤ dist u b) (hub' : dist u b ≤ s) :
    (shell (lastLayer X D s) z t).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hzx⟩ := mem_shell.mp hx
  obtain ⟨hy,hzy⟩ := mem_shell.mp hy
  obtain ⟨hux,h₁⟩ := F.shape hx hzx B hub hub'
  obtain ⟨huy,h₂⟩ := F.shape hy hzy B hub hub'
  rcases hub'.eq_or_lt with h|h
  · exact HighRay.three_eq F.hz B.left (outer_ne_last F.hb hx) (outer_ne_last F.hb hy)
      F.zb hzx hzy h hux huy
  by_contra hn
  rcases spin_cases F.sign (F.two_dirs (last_X hx) (last_X hy) hzx hzy hn) with k|k
  · exact F.shadow F.hz F.xa hx hy F.za hzx hzy B huy (h₁ h) k F.sign
  exact F.shadow F.hz F.xa hy hx F.za hzy hzx B hux (h₂ h) k F.sign

end Reach
end

-- ReachRatio
section
lemma rim_equation (hab : a ≠ b) (huz : u ≠ z)
    (hua : dist u a = s) (hub : dist u b = s) (hza : dist z a = t) (hzb : dist z b = t) :
    (4*s^2-dist a b^2)*dist u z^2 = (dist u z^2+s^2-t^2)^2 := by
  have h₁ := symmetric_chord hab huz hua hub hza hzb
  have h₂ := coords u z a
  have h₃ := along_eq u z a
  rw [hua,hza] at h₃
  rw [hua] at h₂
  rw [← h₃]
  linarith only [h₁,h₂]

namespace HighRay
variable (G : HighRay X D s t)
include G

lemma spread_ratio (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b)
    (hua : dist u a = s) (hub : dist u b = s) (hza : dist z a = t) (hzb : dist z b = t)
    (hl : D-s ≤ dist u z) (hh : dist u z ≤ s) : 7*(D^2-s^2) < 12*(s^2-t^2) := by
  have hd := G.pos
  have hs := G.positive
  have h₀ := sub_pos.mpr G.gap
  have h₁ := rim_equation hab (dist_pos.mp (h₀.trans_le hl)) hua hub hza hzb
  have h₂ : (4*D/3)^2 ≤ 4*s^2-dist a b^2 := by
    linarith only [G.major,sq_cap (G.bound _ ha _ hb),sq_nonneg D]
  have h₃ : 4*D/3*dist u z ≤ dist u z^2+s^2-t^2 := by
    apply (sq_le_sq₀ (by positivity)
      (by linarith only [sq_nonneg (dist u z),(sq_le_sq₀ G.tpos.le hs.le).mpr G.lt.le])).mp
    rw [mul_pow,← h₁]
    exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
  have h₄ : 3*D < 5*s := by nlinarith only [G.major,hd,hs]
  linarith only [h₃,mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ s+D/3-dist u z by linarith only [hh,hd]),
    mul_pos h₀ (sub_pos.mpr h₄)]

end HighRay

lemma Reach.ratio (F : Reach X D s t e z a b) (hx : x ∈ X)
    (hxz : dist z x = t) (h : MidRay e z x a b)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) (hux : dist u x ≤ s) :
    7*(D^2-s^2) < 12*(s^2-t^2) := by
  have hu := active_sub B.left
  have hl := F.rest_limit (last_rest F.hz) hu
  have hd := F.base_pin B
  have h₁ := (F.s_center h hu hx F.za hd hxz.ge F.zb.ge hux hub hl).1
  have h₂ := (F.s_center h.rev hu F.xb F.za hd F.zb.ge hxz.ge hub hux hl).1
  refine F.spread_ratio hx F.xb h.span.bc h₁ h₂ hxz F.zb ?_ ((dist_comm _ _).trans_le hl)
  linarith only [dist_triangle u z a,F.za,hd]
end

-- ParallelSides
section
structure Ruler (a b : Pt) where
  u : Pt → ℝ
  v : Pt → ℝ
  left : u a = -(dist a b/2)
  right : u b = dist a b/2
  start : v a = 0
  finish : v b = 0
  metric : ∀ x y, dist x y^2 = (u x-u y)^2+(v x-v y)^2

def ruler (hn : a ≠ b) : Ruler a b where
  u x := along a b x / dist a b - dist a b/2
  v x := turn a b x / dist a b
  left := by simp [along_first]
  right := by
    rw [along_last,sq,mul_div_cancel_right₀ _ (dist_pos.mpr hn).ne']
    ring
  start := by simp [turn_first]
  finish := by simp [turn_last]
  metric x y := by
    have hd := (dist_pos.mpr hn).ne'
    field_simp
    linarith only [coords_dist a b x y]

namespace Ruler
variable (F : Ruler a b)
include F

lemma difference (x : Pt) : dist a x^2-dist b x^2=2*dist a b*F.u x := by
  rw [F.metric,F.metric b,F.left,F.start,F.right,F.finish]
  ring

lemma midpoint (hn : a ≠ b) (h : dist z a = dist z b) : F.u z = 0 := by
  have hd := F.difference z
  rw [dist_comm a z,dist_comm b z,h,sub_self] at hd
  exact (mul_eq_zero.mp hd.symm).resolve_left (mul_pos zero_lt_two (dist_pos.mpr hn)).ne'

end Ruler

lemma wide_sum {X H : ℝ} (hx : 0 < X) (hh : 0 < H)
    (hp : 3*s^2 ≤ 4*X^2) (hq : 3*s^2 ≤ 4*H^2) : 3*s^2 ≤ (X+H)^2 := by
  rcases le_total X H with h|h
  · linarith only [hp,(sq_le_sq₀ (by positivity : 0 ≤ 2*X) (by positivity : 0 ≤ X+H)).mpr
      (by linarith only [h])]
  linarith only [hq,(sq_le_sq₀ (by positivity : 0 ≤ 2*H) (by positivity : 0 ≤ X+H)).mpr
    (by linarith only [h])]

lemma double_base {w h H y Y : ℝ} (hw : 0 < w) (hh : 0 < h)
    (hw' : 2*w ≤ s) (hh' : 2*h ≤ s)
    (hy : 0 < y) (hY : 0 < Y) (hH : 0 < H)
    (he : H^2+(w-h)^2 = s^2) (hy' : y^2+w^2=s^2) (hY' : Y^2+h^2=s^2)
    (hd : 4*w*h = D^2-s^2) :
    12*(s^2-(y+Y-H)^2) ≤ 7*(D^2-s^2) := by
  have hs : 0 < s := by linarith only [hw,hw']
  have hl : 4*(w-h)^2 ≤ s^2 := by
    linarith only [mul_nonneg (show 0 ≤ s-2*(w-h) by linarith only [hw',hh])
      (show 0 ≤ s+2*(w-h) by linarith only [hh',hw])]
  have hH' : 3*s^2 ≤ 4*H^2 := by linarith only [he,hl]
  have h₁ := wide_sum hy hH (by linarith only [hy',
    (sq_le_sq₀ (by positivity : 0 ≤ 2*w) hs.le).mpr hw']) hH'
  have h₂ := wide_sum hY hH (by linarith only [hY',
    (sq_le_sq₀ (by positivity : 0 ≤ 2*h) hs.le).mpr hh']) hH'
  have h₃ : 3*s^2 ≤ (y+H)*(Y+H) := by
    rcases le_total y Y with h|h
    · linarith only [h₁,mul_nonneg (add_pos hy hH).le (sub_nonneg.mpr h)]
    linarith only [h₂,mul_nonneg (add_pos hY hH).le (sub_nonneg.mpr h)]
  have h₄ : 6*(y-H)*(Y-H) ≥ -(w*h) := by
    apply le_of_mul_le_mul_right _ (show 0 < (y+H)*(Y+H) by positivity)
    have ha : (y-H)*(y+H) = h*(h-2*w) := by linarith only [he,hy']
    have hb : (Y-H)*(Y+H) = w*(w-2*h) := by linarith only [he,hY']
    linarith only [congrArg (fun k => 6*k) (congrArg₂ (· * ·) ha hb),
      mul_nonneg (mul_pos hw hh).le (show 0 ≤ (y+H)*(Y+H) + 6*(w*h-2*(w-h)^2) by
        linarith only [h₃,mul_pos hw hh,hl])]
  linarith only [h₄,he,hy',hY',hd]
end

-- ParallelLock
section
lemma positive_axis (hn : a ≠ b) (p : Pt) : ∃ F : Ruler a b, 0 ≤ F.v p := by
  let F := ruler hn
  rcases le_total 0 (F.v p) with h|h
  · exact ⟨F,h⟩
  exact ⟨⟨F.u,fun x => -F.v x,F.left,F.right,by simp [F.start],by simp [F.finish],
    fun x y => by rw [F.metric];ring⟩,neg_nonneg.mpr h⟩

structure PairedGap (D s : ℝ) (a b p q : Pt) : Prop where
  pos : 0 < s
  gap : s < D
  ne : a ≠ b
  ap : dist a p = D
  bq : dist b q = D
  aq : dist a q = s
  bp : dist b p = s
  ab : dist a b ≤ s
  pq : dist p q ≤ s

namespace PairedGap
variable (J : PairedGap D s a b p q)
include J

lemma coordinates (F : Ruler a b) :
    0 < F.u p ∧ F.u q = -F.u p ∧ F.v q = F.v p ∧
    4*(dist a b/2)*F.u p = D^2-s^2 ∧ 2*F.u p = dist p q ∧
    (F.v p)^2 + (dist a b/2-F.u p)^2=s^2 ∧ 3*s^2 ≤ 4*(F.v p)^2 := by
  have hs := J.pos
  have hl := dist_pos.mpr J.ne
  have h₁ := F.difference p
  have h₂ := F.difference q
  rw [J.ap,J.bp] at h₁
  rw [J.aq,J.bq] at h₂
  have hp : 0 < F.u p := pos_of_mul_pos_right
    (h₁ ▸ sub_pos.mpr ((sq_lt_sq₀ hs.le (hs.trans J.gap).le).mpr J.gap)) (by positivity)
  have hq : F.u q = -F.u p := mul_left_cancel₀ hl.ne'
    (by linarith only [h₁,h₂] : dist a b*F.u q=dist a b*(-F.u p))
  have h₃ := F.metric b p
  have h₄ := F.metric a q
  rw [J.bp,F.right,F.finish] at h₃
  rw [J.aq,F.left,F.start,hq] at h₄
  have h₅ := F.metric p q
  rw [hq] at h₅
  have hx : 2*F.u p ≤ s := by
    apply (sq_le_sq₀ (by positivity) hs.le).mp
    linarith only [h₅,sq_cap J.pq,sq_nonneg (F.v p-F.v q)]
  have hv : 3*s^2 ≤ 4*(F.v p)^2 := by
    linarith only [h₃,mul_nonneg (show 0 ≤ s-dist a b+2*F.u p by linarith only [J.ab,hp])
      (show 0 ≤ s+dist a b-2*F.u p by linarith only [hx,hl])]
  have he : F.v q = F.v p := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (show F.v q^2=F.v p^2 by linarith only [h₃,h₄]) with h|h
    · exact h
    rw [h] at h₅
    linarith only [h₅,hv,sq_cap J.pq,sq_pos_of_pos hs,sq_nonneg (F.u p)]
  refine ⟨hp,hq,he,by linarith only [h₁],?_,by linarith only [h₃],hv⟩
  rw [he] at h₅
  exact (sq_eq_sq₀ (by positivity) dist_nonneg).mp (by linarith only [h₅])

lemma product : dist a b * dist p q = D^2-s^2 := by
  obtain ⟨_,_,_,h,h',_⟩ := J.coordinates (ruler J.ne)
  rw [← h']
  linarith only [h]

lemma ratio (hza : dist z a = s) (hzb : dist z b = s) (hzp : dist z p ≤ s)
    (hxp : dist x p = s) (hxq : dist x q = s) (hxa : dist x a ≤ s) :
    12*(s^2-dist z x^2) ≤ 7*(D^2-s^2) := by
  obtain ⟨F,hp⟩ := positive_axis J.ne p
  obtain ⟨h,hq,hv,hd,hl,he,hh⟩ := J.coordinates F
  have hs := J.pos
  have h₀ := sq_pos_of_pos hs
  have hh' := dist_pos.mpr J.ne
  have h₁ := F.midpoint J.ne (hza.trans hzb.symm)
  have h₂ := F.metric z a
  rw [F.left,F.start,h₁,hza] at h₂
  have h₃ := F.metric x p
  have h₄ := F.metric x q
  rw [hxp] at h₃
  rw [hxq,hq,hv] at h₄
  have hx : F.u x = 0 :=
    (mul_eq_zero.mp (show F.u x*F.u p=0 by linarith only [h₃,h₄])).resolve_right h.ne'
  rw [hx] at h₃
  have hz : 0 < F.v z := by
    by_contra! hn
    have k := F.metric z p
    rw [h₁] at k
    linarith only [hh,h₂,k,sq_cap hzp,sq_cap J.ab,h₀,sq_nonneg (F.u p),
      mul_nonpos_of_nonpos_of_nonneg hn hp]
  have hk : 0 < F.v p-F.v x := by
    by_contra! hn
    have k := F.metric x a
    rw [F.left,F.start,hx] at k
    have hf : 2*F.u p ≤ s := hl.trans_le J.pq
    linarith only [hh,h₃,k,sq_cap hxa,(sq_le_sq₀ (by positivity) hs.le).mpr hf,h₀,
      sq_nonneg (dist a b),mul_nonpos_of_nonneg_of_nonpos hp hn]
  have hu : 0 < F.v p := hp.lt_of_ne (by intro g;rw [← g] at hh;linarith only [hh,h₀])
  have hi := double_base (show 0 < dist a b/2 by positivity) h
    (by linarith only [J.ab] : 2*(dist a b/2) ≤ s) (hl.trans_le J.pq) hz hk hu he
    (by linarith only [h₂]) (by linarith only [h₃]) hd
  rw [F.metric,h₁,hx]
  linarith only [hi]

end PairedGap
end

-- SlotInner
section
namespace JoinS
variable (J : JoinS X D s e z a b) (G : HighRay X D s t)
include J G

lemma angled (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) : turn z a x ≠ 0 := by
  intro h
  have hua := G.base_pin B
  have hux := (dist_comm _ _).trans_le (G.rest_limit (last_rest hx) (active_sub B.left))
  obtain ⟨hd,_⟩ := G.collapse J.za hzx hua hux h
    (G.acute J.ha (last_X hx) (G.lt.le.trans_eq J.za.symm) hzx.ge)
  have h₁ := along_eq z a u
  rw [J.za,hd,dist_comm a u,hua] at h₁
  have h₂ : along z a u = -s*(D-s) := by linarith only [h₁]
  have h₃ := coords z a u
  rw [J.za,hd,h₂] at h₃
  have h₄ : turn z a u = 0 := by
    apply sq_eq_zero_iff.mp
    linarith only [h₃]
  have h₅ := coord_dot z a u b
  rw [h₂,h₄,J.za] at h₅
  have hp : along z u b ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (sq_pos_of_pos G.positive)
    rw [← h₅,zero_mul,add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr G.positive.le) (sub_pos.mpr G.gap).le)
      (G.acute J.ha J.hb (G.lt.le.trans_eq J.za.symm) (G.lt.le.trans_eq J.zb.symm))
  have hr := along_eq z u b
  rw [J.zb,hd] at hr
  linarith only [hr,hp,sq_cap hub,sq_pos_of_pos (sub_pos.mpr G.gap)]

lemma toward (hx : x ∈ X) (hzx : dist z x = t) (hn : turn z a x ≠ 0)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) (hux : dist u x ≤ s) :
    Spin e z a x := by
  refine (spin_cases J.sign hn).resolve_right ?_
  intro h
  have H := MidRay.of J.sign h J.front (G.acute hx J.ha hzx.ge (G.lt.le.trans_eq J.za.symm))
    (G.acute hx J.hb hzx.ge (G.lt.le.trans_eq J.zb.symm))
  exact (G.s_center H.rev (active_sub B.left) J.hb J.za (G.base_pin B)
    (G.lt.le.trans_eq J.zb.symm) hzx.ge hub hux (G.rest_limit J.hz (active_sub B.left))).2.ne J.zb

lemma aim (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) : Spin e z a x :=
  J.toward G (last_X hx) hzx (J.angled G hx hzx B hub) B hub
    ((dist_comm _ _).trans_le (G.rest_limit (last_rest hx) (active_sub B.left)))

end JoinS

structure SlotInner (X : Finset Pt) (D s t e : ℝ) (z a b p q : Pt) : Prop
    extends HighRay X D s t where
  hz : z ∈ lastLayer X D s
  joined : JoinS X D s e z a b
  skip : Jump (outer X D s) e a b p q

namespace SlotInner
variable (J : SlotInner X D s t e z a b p q)
include J

lemma rev : SlotInner X D s t (-e) z b a q p :=
  ⟨J.toHighRay,J.hz,J.joined.rev,J.skip.rev⟩

lemma pin : Base (active X D) p a :=
  ((J.base_outer J.joined.va).mp J.skip.start.toBase).flip

lemma edge_cap : dist p b ≤ s := by
  apply J.cap _ (active_sub J.pin.left) _ J.joined.hb
  intro h
  exact J.skip.not_bp ((J.base_outer J.pin.left).mpr
    (J.pin_base (active_sub J.pin.left) J.joined.hb h))

lemma aim (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) : Spin e z a x :=
  J.joined.aim J.toHighRay hx hzx J.pin J.edge_cap

lemma inward (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) : MidRay e z a x b :=
  ⟨J.joined.sign,J.aim hx hzx,spin_neg.mp (J.rev.aim hx hzx),J.joined.front,
    J.acute J.joined.ha J.joined.hb (J.lt.le.trans_eq J.joined.za.symm)
      (J.lt.le.trans_eq J.joined.zb.symm)⟩

lemma paired (hpb : dist p b = s) (hqa : dist q a = s) :
    PairedGap D s a b p q := by
  refine ⟨J.positive,J.gap,J.joined.ne,J.base_pin J.pin.flip,J.base_pin J.rev.pin.flip,
    (dist_comm _ _).trans hqa,(dist_comm _ _).trans hpb,J.joined.limit,?_⟩
  apply J.cap _ (active_sub J.pin.left) _ (active_sub J.rev.pin.left)
  intro h
  exact J.outer_paired.no_side J.skip.other (J.bar_base J.outer_held outer_X (pin_outer J.pin.left)
    (pin_outer J.rev.pin.left) h)

lemma hit (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (hpb : dist p b = s) : dist p x = s := by
  have H := J.inward hx hzx
  have hl := J.mixed J.joined.ha (active_sub J.pin.left) J.joined.xz
    (J.base_pin J.pin.flip) ((dist_comm _ _).trans J.joined.za)
  rw [dist_comm] at hl
  have hn := (active_ne_rest J.pin.left J.joined.hz).symm
  have h₁ := J.s_cast J.joined.za (J.base_pin J.pin)
  have h₂ := ray_below J.positive H.span.ac J.joined.zb.le (hl.trans J.lt.le) hpb.ge
  refine J.next (active_sub J.pin.left) (last_X hx)
    ((dist_comm _ _).trans_le (J.rest_limit (last_rest hx) (active_sub J.pin.left)))
    (H.force J.tpos (by linarith only [hl,J.tpos]) ?_ ?_ hzx.ge hn hl le_rfl)
  · linarith only [h₁,(sq_le_sq₀ J.tpos.le J.positive.le).mpr J.lt.le]
  by_cases h : rayProj z p b ≤ 0
  · linarith only [mul_nonpos_of_nonneg_of_nonpos J.tpos.le h,sq_nonneg (dist z p)]
  linarith only [h₂,mul_le_mul_of_nonneg_right J.lt.le (le_of_not_ge h)]

lemma leaf (hpb : dist p b = s) : (shell (lastLayer X D s) z t).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hzx⟩ := mem_shell.mp hx
  obtain ⟨hy,hzy⟩ := mem_shell.mp hy
  by_contra hn
  rcases spin_cases J.joined.sign (J.two_dirs (last_X hx) (last_X hy) hzx hzy hn) with k|k
  · exact J.shadow J.hz J.joined.ha hx hy J.joined.za hzx hzy J.pin (J.hit hy hzy hpb)
      (J.aim hx hzx) k J.joined.sign
  exact J.shadow J.hz J.joined.ha hy hx J.joined.za hzy hzx J.pin (J.hit hx hzx hpb)
    (J.aim hy hzy) k J.joined.sign

lemma squeeze (hpb : dist p b = s) (hqa : dist q a = s)
    (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) :
    12*(s^2-t^2) ≤ 7*(D^2-s^2) := by
  have h := (J.paired hpb hqa).ratio J.joined.za J.joined.zb
    (J.rest_limit J.joined.hz (active_sub J.pin.left))
    ((dist_comm _ _).trans (J.hit hx hzx hpb)) ((dist_comm _ _).trans (J.rev.hit hx hzx hqa))
    (J.rest_limit (last_rest hx) J.joined.ha)
  rwa [hzx] at h

end SlotInner
end

-- BandMark
section
def tDegree (X : Finset Pt) (D s t : ℝ) (z : Pt) := (shell (lastLayer X D s) z t).card

lemma tDegree_pos : 0 < tDegree X D s t z ↔ ∃ x ∈ lastLayer X D s, dist z x = t := by
  simp [tDegree,card_pos,Finset.Nonempty]

def nodes (X : Finset Pt) (D s t : ℝ) (z : Pt) := min 2 (tDegree X D s t z)

def forkCost (X : Finset Pt) (D s t : ℝ) (z : Pt) := max 1 (nodes X D s t z)

lemma nodes_le (X : Finset Pt) (D s t : ℝ) (z : Pt) : nodes X D s t z ≤ 2 := min_le_left _ _

lemma fork_le (X : Finset Pt) (D s t : ℝ) (z : Pt) : forkCost X D s t z ≤ 2 :=
  max_le (by decide) (nodes_le _ _ _ _ _)

structure BandMark (X : Finset Pt) (D s t e : ℝ) (z a b : Pt) : Prop
    extends Reach X D s t e z a b where
  jump : ∃ p q, Jump (outer X D s) e a b p q
  second : 0 < tDegree X D s t z ∨
    ∃ x ∈ X, dist z x = t ∧ MidRay e z x a b ∧
      ∀ p q, Jump (outer X D s) e a b p q → dist p x ≤ s

def OpenMark (X : Finset Pt) (D s t e : ℝ) (z a b : Pt) : Prop :=
  z ∈ lastLayer X D s ∧ JoinS X D s e z a b ∧ 0 < tDegree X D s t z

namespace BandMark
variable (F : BandMark X D s t e z a b)
include F

lemma pin (J : Jump (outer X D s) e a b p q) : Base (active X D) p a :=
  ((F.base_outer F.va).mp J.start.toBase).flip

lemma cap_edge (J : Jump (outer X D s) e a b p q) : dist p b ≤ s := by
  have B := F.pin J
  exact F.cap _ (active_sub B.left) _ F.xb fun h =>
    J.not_bp ((F.base_outer B.left).mpr (F.pin_base (active_sub B.left) F.xb h))

lemma joined (J : Jump (outer X D s) e a b p q)
    (hy : y ∈ lastLayer X D s) (hya : dist y a = s) (hyb : dist y b = s) :
    dist p b = s ∧ 7*(D^2-s^2) < 12*(s^2-t^2) := by
  have B := F.pin J
  have hpb := F.cap_edge J
  rcases F.second with h|⟨x,hx,hzx,H,h⟩
  · obtain ⟨x,hx,hzx⟩ := tDegree_pos.mp h
    rcases F.division hx hzx with H|H
    · have hn := F.locked H hx hzx hy hya (F.lt.le.trans_eq hyb.symm)
      subst y
      exact (F.lt.ne (F.zb.symm.trans hyb)).elim
    exact ⟨(F.outside H hx hzx B hpb).2,F.ratio (last_X hx) hzx H B hpb
      ((dist_comm _ _).trans_le (F.rest_limit (last_rest hx) (active_sub B.left)))⟩
  exact ⟨(F.s_center H.rev (active_sub B.left) F.xb F.za (F.base_pin B) F.zb.ge hzx.ge
      hpb (h _ _ J) (F.rest_limit (last_rest F.hz) (active_sub B.left))).1,
    F.ratio hx hzx H B hpb (h _ _ J)⟩

lemma thin (J : Jump (outer X D s) e a b p q) (h : t ≤ dist p b) :
    forkCost X D s t z ≤ 1 :=
  max_le le_rfl ((min_le_right _ _).trans (F.leaf (F.pin J) h (F.cap_edge J)))

lemma opposite (J : Jump (outer X D s) e a b p q) (E : OpenMark X D s t e y a b)
    (K : BandMark X D s t (-e) w b a) : False := by
  obtain ⟨hy,H,h⟩ := E
  obtain ⟨x,hx,hyx⟩ := tDegree_pos.mp h
  have L : SlotInner X D s t e y a b p q := ⟨F.toHighRay,hy,H,J⟩
  obtain ⟨hpb,h₁⟩ := F.joined J hy H.za H.zb
  have hqa := (K.joined J.rev hy H.zb H.za).1
  exact h₁.not_ge (L.squeeze hpb hqa hx hyx)

end BandMark
end

-- BandWeight
section
def flagN (P : Prop) : ℕ := if P then 1 else 0

lemma flagN_of {P : Prop} (h : P) : flagN P = 1 := if_pos h
lemma flagN_off {P : Prop} (h : ¬P) : flagN P = 0 := if_neg h
lemma flagN_le (P : Prop) : flagN P ≤ 1 := by unfold flagN;split <;> decide

lemma marked_sum {α : Type*} (C : Finset α) (P : α → Prop) (w : α → ℕ)
    (h : ∀ ⦃x y⦄, P x → P y → x = y) :
    (∑ z ∈ C, if P z then w z else 0) = 0 ∨
    ∃ z, P z ∧ (∑ u ∈ C, if P u then w u else 0) = w z := by
  by_cases k : ∃ z ∈ C, P z
  · obtain ⟨z,hz,H⟩ := k
    refine .inr ⟨z,H,?_⟩
    rw [sum_eq_single_of_mem z hz,if_pos H]
    exact fun x _ hn => if_neg (fun hx => hn (h hx H))
  exact .inl (sum_eq_zero fun z hz => if_neg (fun H => k ⟨z,hz,H⟩))

def bandWeight (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) : ℕ :=
  if BandMark X D s t e z a b then forkCost X D s t z else 0

def openWeight (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) : ℕ :=
  if OpenMark X D s t e z a b then nodes X D s t z else 0

def thirdWeight (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) : ℕ :=
  if ThirdMark X D s t e z a b then 2 else 0

def jumpWeight (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :=
  thirdWeight X D s t e a b z + openWeight X D s t e a b z +
    bandWeight X D s t e a b z + bandWeight X D s t (-e) b a z

def bandSum (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :=
  ∑ z ∈ lastLayer X D s, bandWeight X D s t e a b z

lemma bandSum_cases (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    bandSum X D s t e a b = 0 ∨ ∃ z, BandMark X D s t e z a b ∧
      bandSum X D s t e a b = forkCost X D s t z :=
  marked_sum _ _ _ fun _ _ F K => F.unique K.toReach

lemma openSum_cases (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    (∑ z ∈ lastLayer X D s, openWeight X D s t e a b z) = 0 ∨
    ∃ z, OpenMark X D s t e z a b ∧
      (∑ u ∈ lastLayer X D s, openWeight X D s t e a b u) = nodes X D s t z :=
  marked_sum _ _ _ fun _ _ F K => F.2.1.uniq K.2.1

lemma thirdSum_cases (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    (∑ z ∈ lastLayer X D s, thirdWeight X D s t e a b z) = 0 ∨
    ∃ z, ThirdMark X D s t e z a b ∧
      (∑ u ∈ lastLayer X D s, thirdWeight X D s t e a b u) = 2 :=
  marked_sum _ _ _ fun _ _ F K => F.unique (unused_last K.hz) K.za.ge K.zb.ge

lemma jumpWeight_rev (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :
    jumpWeight X D s t (-e) b a z = jumpWeight X D s t e a b z := by
  have h₁ : ThirdMark X D s t (-e) z b a ↔ ThirdMark X D s t e z a b :=
    ⟨fun H => by simpa using H.rev,fun H => H.rev⟩
  have h₂ : OpenMark X D s t (-e) z b a ↔ OpenMark X D s t e z a b := by
    unfold OpenMark
    exact and_congr_right fun _ => and_congr ⟨fun H => by simpa using H.rev,fun H => H.rev⟩ .rfl
  simp only [jumpWeight,thirdWeight,openWeight,h₁,h₂,neg_neg]
  omega

lemma bandSum_limit (J : Jump (outer X D s) e a b p q) :
    bandSum X D s t e a b ≤ flagN (a ∈ active X D) + flagN (dist p b < t) := by
  rcases bandSum_cases X D s t e a b with h|⟨z,F,h⟩
  · rw [h];exact Nat.zero_le _
  rw [h,flagN_of F.va]
  rcases lt_or_ge (dist p b) t with k|k
  · rw [flagN_of k]
    exact fork_le _ _ _ _ _
  exact (F.thin J k).trans (Nat.le_add_right _ _)

lemma BandMark.open_limit (F : BandMark X D s t e z a b)
    (J : Jump (outer X D s) e a b p q) (E : OpenMark X D s t e y a b) :
    nodes X D s t y + forkCost X D s t z ≤ 2 := by
  have H : SlotInner X D s t e y a b p q := ⟨F.toHighRay,E.1,E.2.1,J⟩
  have h := (F.joined J E.1 E.2.1.za E.2.1.zb).1
  exact Nat.add_le_add ((min_le_right _ _).trans (H.leaf h)) (F.thin J (F.lt.le.trans_eq h.symm))
end

-- BandLimit
section
namespace ThirdMark
variable (H : ThirdMark X D s t e z a b)
include H

lemma no_band : bandSum X D s t e a b = 0 := by
  apply (bandSum_cases X D s t e a b).resolve_right
  rintro ⟨y,F,_⟩
  have h := H.unique F.hz F.za' F.zb.ge
  subst y
  exact H.lt.ne (H.za.symm.trans F.za)

lemma no_open : (∑ y ∈ lastLayer X D s, openWeight X D s t e a b y) = 0 := by
  apply (openSum_cases X D s t e a b).resolve_right
  rintro ⟨y,⟨hy,J,_⟩,_⟩
  have h := H.unique hy (H.lt.le.trans_eq J.za.symm) (H.lt.le.trans_eq J.zb.symm)
  subst y
  exact H.lt.ne (H.za.symm.trans J.za)

lemma takes (J : Jump (outer X D s) e a b p q) :
    1 ≤ flagN (a ∈ active X D) + flagN (dist p b < t) := by
  rcases mem_union.mp H.ha with hv|hr
  · rw [flagN_of hv];exact Nat.le_add_right _ _
  obtain ⟨hp,hap⟩ := H.inner_mate hr J.start.toBase
  have hpa := (dist_comm _ _).trans hap
  rw [flagN_of (H.short hp (H.lt.le.trans_eq hpa.symm))]
  exact Nat.le_add_left _ _

end ThirdMark

lemma open_cost (J : Jump (outer X D s) e a b p q) (E : OpenMark X D s t e z a b) :
    nodes X D s t z + bandSum X D s t e a b + bandSum X D s t (-e) b a ≤ 2 := by
  rcases bandSum_cases X D s t e a b with h|⟨x,F,h⟩
  · rw [h,add_zero]
    rcases bandSum_cases X D s t (-e) b a with k|⟨y,K,k⟩
    · rw [k,add_zero];exact nodes_le _ _ _ _ _
    rw [k]
    exact K.open_limit J.rev ⟨E.1,E.2.1.rev,E.2.2⟩
  rw [h]
  rcases bandSum_cases X D s t (-e) b a with k|⟨y,K,_⟩
  · rw [k,add_zero];exact F.open_limit J E
  exact (F.opposite J E K).elim

lemma jumpWeight_bound (J : Jump (outer X D s) e a b p q) :
    (∑ z ∈ lastLayer X D s, jumpWeight X D s t e a b z) ≤
      flagN (a ∈ active X D) + flagN (b ∈ active X D) +
      flagN (dist p b < t) + flagN (dist q a < t) := by
  simp only [jumpWeight,sum_add_distrib]
  rw [← bandSum,← bandSum]
  rcases thirdSum_cases X D s t e a b with h|⟨z,H,h⟩
  · rw [h,zero_add]
    rcases openSum_cases X D s t e a b with k|⟨z,E,k⟩
    · rw [k,zero_add]
      have h₁ := bandSum_limit (t:=t) J
      have h₂ := bandSum_limit (t:=t) J.rev
      omega
    rw [k,flagN_of E.2.1.va,flagN_of E.2.1.vb]
    exact (open_cost J E).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  rw [h,H.no_band,H.rev.no_band,H.no_open]
  have h₁ := H.takes J
  have h₂ := H.rev.takes J.rev
  omega

def allJumps (X : Finset Pt) (D s e : ℝ) :=
  jumps (outer X D s) e (outer X D s) (outer X D s)

def bandTotal (X : Finset Pt) (D s t e : ℝ) (z : Pt) :=
  ∑ m ∈ allJumps X D s e, jumpWeight X D s t e m.1 m.2 z

lemma bandTotal_rev (X : Finset Pt) (D s t e : ℝ) (z : Pt) :
    bandTotal X D s t (-e) z = bandTotal X D s t e z := by
  have h : allJumps X D s (-e) = (allJumps X D s e).image Prod.swap := by
    ext ⟨a,b⟩
    rw [mem_swap_image]
    exact ⟨fun h => by
      obtain ⟨ha,hb,p,q,J⟩ := mem_jumps.mp h
      exact mem_jumps.mpr ⟨hb,ha,q,p,by simpa using J.rev⟩,
      fun h => by
        obtain ⟨hb,ha,q,p,J⟩ := mem_jumps.mp h
        exact mem_jumps.mpr ⟨ha,hb,p,q,J.rev⟩⟩
  rw [bandTotal,h,sum_image (Prod.swap_injective.injOn)]
  exact sum_congr rfl fun _ _ => jumpWeight_rev _ _ _ _ _ _ _ _
end

-- BandBudget
section
lemma flagN_mono {P Q : Prop} (h : P → Q) : flagN P ≤ flagN Q := by
  by_cases k : P
  · rw [flagN_of k,flagN_of (h k)]
  rw [flagN_off k];exact Nat.zero_le _

lemma flags_card {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] :
    (∑ z ∈ S, flagN (P z)) = (S.filter P).card := by
  rw [Finset.card_filter]
  apply sum_congr rfl
  intro z _
  by_cases h : P z <;> simp [flagN,h]

def backJumps (C : Finset Pt) (e t : ℝ) :=
  (jumps C e C C).filter fun o => ∃ p q, Jump C e o.1 o.2 p q ∧ dist p o.2 < t

lemma back_le (C : Finset Pt) (e t : ℝ) :
    (backJumps C e t).card ≤ (shortJumps C e t).card := by
  apply relation_bound (fun m n => Jump C e m.1 m.2 n.1 n.2)
  · intro m hm
    obtain ⟨p,q,J,h⟩ := (mem_filter.mp hm).2
    exact ⟨(p,q),mem_filter.mpr ⟨J.swap.mem J.other.left J.other.right,_,_,J.swap,h⟩,J⟩
  intro m _ n _ _ _ J K
  obtain ⟨h,h'⟩ := J.swap.unique K.swap
  exact Prod.ext h h'

lemma Top.jump_left (T : Top X D s) (he : e^2=1) :
    (jumps (outer X D s) e (active X D) (outer X D s)).card = 2*components X D :=
  (jumps_split _ _ _ (pin_disjoint X D s)).trans (T.open_count he)

lemma Top.jump_sides (T : Top X D s) (he : e^2=1) :
    (∑ m ∈ allJumps X D s e, flagN (m.1 ∈ active X D)) = 2*components X D ∧
    (∑ m ∈ allJumps X D s e, flagN (m.2 ∈ active X D)) = 2*components X D := by
  have h₁ : (allJumps X D s e).filter (fun m => m.1 ∈ active X D) =
      jumps (outer X D s) e (active X D) (outer X D s) := by
    ext m
    simp only [mem_filter,allJumps,mem_jumps]
    exact ⟨fun ⟨h,k⟩ => ⟨k,h.2⟩,fun ⟨h,k⟩ => ⟨⟨pin_outer h,k⟩,h⟩⟩
  have h₂ : (allJumps X D s e).filter (fun m => m.2 ∈ active X D) =
      jumps (outer X D s) e (outer X D s) (active X D) := by
    ext m
    simp only [mem_filter,allJumps,mem_jumps]
    exact ⟨fun ⟨h,k⟩ => ⟨h.1,k,h.2.2⟩,fun ⟨h,k,r⟩ => ⟨⟨h,pin_outer k,r⟩,k⟩⟩
  rw [flags_card,flags_card,h₁,h₂,T.jump_left he,jumps_rev _ e (outer X D s),T.jump_left (sign_neg he)]
  exact ⟨rfl,rfl⟩

lemma Top.band_budget (T : Top X D s) (he : e^2 = 1) (t : ℝ) :
    (∑ z ∈ lastLayer X D s, bandTotal X D s t e z) ≤
      4*components X D + 2*(shortJumps (outer X D s) e t).card := by
  let C := outer X D s
  unfold bandTotal
  rw [sum_comm]
  have h : ∀ m ∈ allJumps X D s e,
      (∑ z ∈ lastLayer X D s, jumpWeight X D s t e m.1 m.2 z) ≤
        flagN (m.1 ∈ active X D) + flagN (m.2 ∈ active X D) +
          flagN (∃ p q, Jump C e m.1 m.2 p q ∧ dist p m.2 < t) +
          flagN (∃ p q, Jump C e m.1 m.2 p q ∧ dist m.1 q < t) := by
    intro m hm
    obtain ⟨_,_,p,q,J⟩ := mem_jumps.mp hm
    refine (jumpWeight_bound J).trans (Nat.add_le_add (Nat.add_le_add le_rfl
      (flagN_mono fun h => ⟨p,q,J,h⟩)) (flagN_mono fun h => ⟨p,q,J,?_⟩))
    exact (dist_comm _ _).trans_lt h
  have k := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,(T.jump_sides he).1,(T.jump_sides he).2,
    flags_card,flags_card] at k
  change _ ≤ 2*components X D + 2*components X D + (backJumps C e t).card +
    (shortJumps C e t).card at k
  have := back_le C e t
  exact k.trans (by change _ ≤ 4*components X D + 2*(shortJumps C e t).card;omega)
end

-- LastNodes
section
def lastCore (X : Finset Pt) (D s t : ℝ) :=
  (lastLayer X D s).filter fun z => z ∈ singleEnd X D s ∨ 2 ≤ tDegree X D s t z

lemma lastCore_sub : lastCore X D s t ⊆ lastLayer X D s := filter_subset _ _

def innerShare (X : Finset Pt) (D s t : ℝ) (z : Pt) : ℕ :=
  if z ∈ singleEnd X D s then nodes X D s t z else 2*flagN (0 < tDegree X D s t z)

namespace Third
variable (G : Third X D s t)
include G

lemma core_two (hz : z ∈ lastLayer X D s) :
    (shell (lastCore X D s t) z t).card ≤ 2 := by
  have sub : shell (lastCore X D s t) z t ⊆ lastLayer X D s := shell_sub.trans lastCore_sub
  apply rays_two G.tpos (fun _ h => (mem_shell.mp h).2)
    (fun _ h _ k => by linarith only [sq_cap (G.last_diam (sub h) (sub k)),sq_nonneg t])
  intro a ha x hx b hb e H
  have hza := (mem_shell.mp ha).2
  have hzx := (mem_shell.mp hx).2
  have hzb := (mem_shell.mp hb).2
  rcases (mem_filter.mp (shell_sub hx)).2 with hy|hy
  · obtain ⟨u,hu,hxu⟩ := G.single_contact hy
    have hv := linked_sub hu
    have h₁ := G.rest_limit (last_rest (sub ha)) (active_sub hv)
    have h₂ := G.rest_limit (last_rest (sub hb)) (active_sub hv)
    rw [dist_comm] at h₁ h₂ hxu
    have hn := (active_ne_rest hv (last_rest hz)).symm
    have hl := G.rest_limit (last_rest hz) (active_sub hv)
    have h := H.support G.tpos hza.ge hzb.ge hzx.le hn hl hxu.ge h₁ h₂
    exact H.circle G.tpos hza hzb hzx hn hl hxu
      (G.next (active_sub hv) (last_X (sub ha)) h₁ h.1)
      (G.next (active_sub hv) (last_X (sub hb)) h₂ h.2)
  obtain ⟨u,hu,hn⟩ := exists_mem_ne (show 1 < (shell (lastLayer X D s) x t).card from hy) z
  obtain ⟨hu,hxu⟩ := mem_shell.mp hu
  rw [dist_comm] at hxu
  have h := H.support G.tpos hza.ge hzb.ge hzx.le hn.symm (G.last_diam hz hu) hxu.ge
    (G.last_diam hu (sub ha)) (G.last_diam hu (sub hb))
  exact h.1.not_ge (G.last_diam hu (sub ha))

lemma core_pay :
    betweenCount (lastCore X D s t) (lastLayer X D s) t ≤
      ∑ z ∈ lastLayer X D s, nodes X D s t z := by
  rw [between_comm]
  exact sum_le_sum fun z hz => le_min (G.core_two hz) (card_le_card (shell_mono lastCore_sub))

lemma nodes_total :
    2*distMult (lastLayer X D s) t ≤
      ∑ z ∈ lastLayer X D s, innerShare X D s t z := by
  let N := lastLayer X D s
  let K := lastCore X D s t
  have hl : K ⊆ N := lastCore_sub
  rw [← between_self _ G.tpos,between_sum N N K t hl]
  apply (Nat.add_le_add_left G.core_pay _).trans
  rw [← sum_sdiff hl,← sum_sdiff hl (f := innerShare X D s t)]
  rw [← add_assoc]
  apply Nat.add_le_add
  · unfold betweenCount
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro z hz
    obtain ⟨hz,h⟩ := mem_sdiff.mp hz
    have h₁ : z ∉ singleEnd X D s := fun k => h (mem_filter.mpr ⟨hz,Or.inl k⟩)
    have h₂ : ¬ 2 ≤ tDegree X D s t z := fun k => h (mem_filter.mpr ⟨hz,Or.inr k⟩)
    change tDegree X D s t z + _ ≤ _
    rw [innerShare,if_neg h₁,nodes,flagN]
    split <;> omega
  apply sum_le_sum
  intro z _
  rw [innerShare,flagN,nodes]
  split_ifs <;> omega

end Third
end

-- UnusedShare
section
lemma band_at (J : Jump (outer X D s) f a b p q) (he : e^2=1) (t : ℝ) (z : Pt) :
    jumpWeight X D s t f a b z ≤ bandTotal X D s t e z := by
  have h : jumpWeight X D s t f a b z ≤ bandTotal X D s t f z :=
    single_le_sum (f:=fun m : Pt × Pt => jumpWeight X D s t f m.1 m.2 z)
      (fun _ _ => Nat.zero_le _) (J.mem J.edge.left J.edge.right)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (J.edge.sign.trans he.symm) with rfl|rfl
  · exact h
  rwa [bandTotal_rev] at h

lemma ThirdMark.charge (H : ThirdMark X D s t f z a b) (he : e^2=1) :
    2 ≤ bandTotal X D s t e z := by
  obtain ⟨p,q,J⟩ := H.jump
  apply le_trans _ (band_at J he t z)
  rw [jumpWeight,thirdWeight,if_pos H]
  omega

lemma BandMark.charge (F : BandMark X D s t f z a b) (he : e^2=1) :
    forkCost X D s t z ≤ bandTotal X D s t e z := by
  obtain ⟨p,q,J⟩ := F.jump
  apply le_trans _ (band_at J he t z)
  rw [jumpWeight,bandWeight,if_pos F]
  omega

lemma SlotInner.charge (H : SlotInner X D s t f z a b p q) (he : e^2=1) :
    nodes X D s t z ≤ bandTotal X D s t e z := by
  by_cases h : 0 < tDegree X D s t z
  · have h' : OpenMark X D s t f z a b := ⟨H.hz,H.joined,h⟩
    apply le_trans _ (band_at H.skip he t z)
    rw [jumpWeight,openWeight,if_pos h']
    omega
  unfold nodes
  omega

def demand (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  2*((shell (outer X D s) z s).card+(shell (outer X D s) z t).card) + innerShare X D s t z

def rebates (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  4*flagN (z ∈ zeroT X X D s t) + 2*flagN (z ∈ oneT X X D s t)

lemma shell_outer_last (X : Finset Pt) (D s r : ℝ) (z : Pt) :
    (shell (outer X D s) z r).card+(shell (lastLayer X D s) z r).card =
      (shell X z r).card := by
  have h : shell (lastLayer X D s) z r = shell X z r \ shell (outer X D s) z r := by
    ext x
    rw [← outer_last,mem_shell,mem_sdiff,mem_sdiff,mem_shell,mem_shell]
    tauto
  rw [h,add_comm,card_sdiff_add_card_eq_card (shell_mono outer_X)]

namespace HighRay
variable (G : HighRay X D s t)
include G

lemma unused_charge (hz : z ∈ unused X D s) (he : e^2=1)
    (h₁ : 1 < (shell (outer X D s) z t).card) (h₂ : 0 < tDegree X D s t z) :
    2 ≤ bandTotal X D s t e z := by
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp h₁
  obtain ⟨ha,hza⟩ := mem_shell.mp ha
  obtain ⟨hb,hzb⟩ := mem_shell.mp hb
  obtain ⟨f,hf,h⟩ := dir_of_ne (G.two_dirs (outer_X ha) (outer_X hb) hza hzb hn)
  have H : ThirdMark X D s t f z a b := ⟨G,hz,ha,hb,hza,hzb,h,hf,tDegree_pos.mp h₂⟩
  exact H.charge he

lemma unused_share (hz : z ∈ unused X D s) (he : e^2=1) :
    demand X D s t z + rebates X D s t z ≤ 4 + bandTotal X D s t e z := by
  have h : shell (outer X D s) z s = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact (G.unused_lt hz (outer_X (shell_sub ha))).ne (mem_shell.mp ha).2
  have hh := G.unused_charge hz he
  have hn : z ∉ singleEnd X D s := fun k => (mem_sdiff.mp hz).2 (single_sub k)
  have h' := shell_outer_last X D s t z
  change _ + tDegree X D s t z = _ at h'
  have h₁ := G.outer_t (unused_last hz)
  rw [demand,h,card_empty,innerShare,if_neg hn]
  simp only [rebates,zeroT,oneT,mem_filter,hz,true_and,flagN]
  split_ifs <;> omega

end HighRay
end

-- LonelyStep
section
def SameFan (X : Finset Pt) (D : ℝ) (a b : Pt) : Prop :=
  ∃ u, Base (active X D) u a ∧ Base (active X D) u b

lemma SameFan.flip (h : SameFan X D a b) : SameFan X D b a := by
  obtain ⟨u,H,K⟩ := h
  exact ⟨u,K,H⟩

lemma Top.fan_cap (T : Top X D s) (B : Base (active X D) u a) (hb : b ∈ X)
    (hn : ¬ SameFan X D a b) : dist u b ≤ s :=
  T.cap _ (active_sub B.left) _ hb fun h => hn ⟨u,B,T.pin_base (active_sub B.left) hb h⟩

lemma Top.between_skip (T : Top X D s) (L : Step (outer X D s) e a b)
    (hz : z ∈ X) (hx : x ∈ outer X D s) (h₁ : Spin e z a x) (h₂ : Spin e z x b) : False :=
  L.skip hx (T.outer_trans hx (outer_X L.right) hz (outer_X L.left) h₂.rot h₁.rot.rot).rot.rot

lemma HighField.angled (G : HighField X D s t)
    (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hb : b ∈ outer X D s)
    (hza : dist z a = s) (hzb : dist z b = t) : turn z a b ≠ 0 := by
  obtain ⟨e,F⟩ := G.reach hz ha hb hza hzb
  intro h
  have := F.face
  simp [Spin,h] at this

lemma SlotInner.fan (J : SlotInner X D s t e z a b p q) (G : HighField X D s t)
    (hx : x ∈ outer X D s) (hzx : dist z x = t) : SameFan X D a x ∨ SameFan X D b x := by
  by_contra! h
  have h₁ := J.joined.toward J.toHighRay (outer_X hx) hzx
    (G.angled J.hz J.joined.ha hx J.joined.za hzx) J.pin J.edge_cap
    (J.fan_cap J.pin (outer_X hx) h.1)
  have h₂ := J.joined.rev.toward J.toHighRay (outer_X hx) hzx
    (G.angled J.hz J.joined.hb hx J.joined.zb hzx) J.rev.pin J.rev.edge_cap
    (J.fan_cap J.rev.pin (outer_X hx) h.2)
  exact J.between_skip J.skip.edge J.joined.xz hx h₁ (spin_neg.mp h₂)

namespace Reach
variable (F : Reach X D s t e z a b)
include F

lemma next_jump (ho : (shell (outer X D s) z s).card ≤ 1) (hn : ¬ SameFan X D a b) :
    ∃ p q, Jump (outer X D s) e a b p q :=
  (F.choice (fun _ hx h k => h.ab (card_le_one.mp ho _ (mem_shell.mpr ⟨F.ha,F.za⟩)
    _ (mem_shell.mpr ⟨hx,k⟩)))).resolve_right hn

lemma apart (K : Reach X D s t f z a c) (hbc : b ≠ c)
    (L : Step (outer X D s) e a b) (M : Step (outer X D s) f a c) : f = -e := by
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp (K.sign.trans F.sign.symm)).resolve_left
  intro he
  subst f
  exact hbc (L.unique M)

lemma other_side (K : Reach X D s t (-e) z a c) : MidRay e z c a b :=
  MidRay.of F.sign (spin_neg.mp K.face) F.face (F.acute K.xb F.xa K.zb.ge F.za')
    (F.acute K.xb F.xb K.zb.ge F.zb.ge)

lemma flat (K : Reach X D s t (-e) z a c)
    (B : Base (active X D) p a) (hpb : dist p b ≤ s) (hpc : dist p c ≤ s) :
    tDegree X D s t z = 0 := by
  have H := F.other_side K
  have hp := active_sub B.left
  have hpa := F.base_pin B
  have h := F.rest_limit (last_rest F.hz) hp
  have hb := (F.s_center H.rev hp F.xb F.za hpa F.zb.ge K.zb.ge hpb hpc h).1
  have hc := (F.s_center H hp K.xb F.za hpa K.zb.ge F.zb.ge hpc hpb h).1
  by_contra hn
  obtain ⟨x,hx,hzx⟩ := tDegree_pos.mp (Nat.pos_of_ne_zero hn)
  have hpx := (F.shape hx hzx B (F.lt.le.trans_eq hb.symm) hpb).1
  exact H.span.bc (HighRay.three_eq F.hz B.left (outer_ne_last K.hb hx).symm
    (outer_ne_last F.hb hx).symm hzx K.zb F.zb hpx hc hb)

lemma paired_mark (K : Reach X D s t (-e) z a c)
    (h : ∃ p q, Jump (outer X D s) e a b p q) (hn : ¬ SameFan X D a c) :
    BandMark X D s t e z a b := by
  refine ⟨F,h,.inr ⟨c,K.xb,K.zb,F.other_side K,?_⟩⟩
  intro p q J
  exact F.fan_cap ((F.base_outer F.va).mp J.start.toBase).flip K.xb hn

end Reach
end

-- LonelyPay
section
lemma pay_pair {α : Type*} {S : Finset α} {i j : α} (f : α → ℕ) (hi : i ∈ S) (hj : j ∈ S)
    (hn : i ≠ j) : f i + f j ≤ ∑ x ∈ S, f x := by
  rw [← add_sum_erase _ _ hi]
  exact Nat.add_le_add le_rfl (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hn.symm,hj⟩))

lemma BandMark.charge_pair (F : BandMark X D s t e z a b)
    (K : BandMark X D s t (-e) z a c) (hf : f^2=1) :
    2 ≤ bandTotal X D s t f z := by
  obtain ⟨_,_,J⟩ := F.jump
  obtain ⟨_,_,L⟩ := K.jump
  have h : 2 ≤ bandTotal X D s t e z := by
    apply le_trans _ (pay_pair (fun m : Pt × Pt => jumpWeight X D s t e m.1 m.2 z)
      (J.mem J.edge.left J.edge.right)
      (show (c,a) ∈ allJumps X D s e by simpa [allJumps] using L.rev.mem L.edge.right L.edge.left)
      (fun h => K.face.bc (congrArg Prod.fst h)))
    simp only [jumpWeight,bandWeight,if_pos F,if_pos K,forkCost]
    omega
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (F.sign.trans hf.symm) with rfl|rfl
  · exact h
  rwa [bandTotal_rev] at h

def PlainEnd (X : Finset Pt) (D s t : ℝ) (z : Pt) : Prop :=
  ∀ ⦃a b⦄, a ∈ outer X D s → b ∈ outer X D s → a ≠ b →
    dist z a = s → t ≤ dist z b → ¬ SameFan X D a b

namespace HighField
variable (G : HighField X D s t)
include G

lemma no_bend (F : Reach X D s t e z a b) (K : Reach X D s t f z a c)
    (hbc : b ≠ c) (ho : (shell (outer X D s) z s).card ≤ 1)
    (hn : ¬ SameFan X D a b) (hn' : ¬ SameFan X D a c) (hl : r^2=1) :
    tDegree X D s t z = 0 ∧ 2 ≤ bandTotal X D s t r z := by
  obtain ⟨p,q,J⟩ := F.next_jump ho hn
  obtain ⟨u,v,L⟩ := K.next_jump ho hn'
  obtain rfl := F.apart K hbc J.edge L.edge
  have B := ((G.base_outer F.va).mp J.start.toBase).flip
  have F' : Reach X D s t (- -e) z a b := by simpa using F
  exact ⟨F.flat K B (G.jump_cap J) (G.fan_cap B K.xb hn'),
    (F.paired_mark K ⟨_,_,J⟩ hn').charge_pair (K.paired_mark F' ⟨_,_,L⟩ hn) hl⟩

lemma plain_one (hz : z ∈ singleEnd X D s) (hp : PlainEnd X D s t z)
    (he : e^2=1) (ho : (shell (outer X D s) z s).card ≤ 1) :
    2*(shell (outer X D s) z t).card + nodes X D s t z ≤ 2 + bandTotal X D s t e z := by
  obtain ⟨a,ha,hza⟩ := G.single_contact hz
  have hv := pin_outer (s:=s) (linked_sub ha)
  have hl := G.outer_t (single_last hz)
  by_cases h : 0 < (shell (outer X D s) z t).card
  · obtain ⟨b,hb⟩ := card_pos.mp h
    obtain ⟨f,F⟩ := G.reach (single_last hz) (outer_X hv) (shell_sub hb) hza (mem_shell.mp hb).2
    have hn := hp hv F.hb F.face.bc hza F.zb.ge
    by_cases k : 1 < (shell (outer X D s) z t).card
    · obtain ⟨c,hc,hcb⟩ := exists_mem_ne k b
      obtain ⟨g,K⟩ := G.reach (single_last hz) (outer_X hv) (shell_sub hc) hza (mem_shell.mp hc).2
      obtain ⟨h₁,h₂⟩ := G.no_bend F K hcb.symm ho hn (hp hv K.hb K.face.bc hza K.zb.ge) he
      rw [nodes,h₁]
      omega
    by_cases hx : 0 < tDegree X D s t z
    · have H : BandMark X D s t f z a b := ⟨F,F.next_jump ho hn,.inl hx⟩
      have h₁ := H.charge he
      unfold forkCost at h₁
      omega
    unfold nodes
    omega
  have := nodes_le X D s t z
  omega

lemma last_outer (hz : z ∈ lastLayer X D s) :
    (shell (outer X D s) z s).card ≤ 2 :=
  (card_le_card fun _ hx => mem_shell.mpr ⟨last_pin hz (outer_X (shell_sub hx))
    (mem_shell.mp hx).2,(mem_shell.mp hx).2⟩).trans (G.rest_two (last_rest hz))

end HighField
end

-- PlainBudget
section
lemma single_not_unused (hz : z ∈ singleEnd X D s) : z ∉ unused X D s :=
  fun k => (mem_sdiff.mp k).2 (single_sub hz)

lemma single_charge (hz : z ∈ singleEnd X D s) (t : ℝ) :
    demand X D s t z + rebates X D s t z =
      2*((shell (outer X D s) z s).card+(shell (outer X D s) z t).card)+nodes X D s t z := by
  simp [demand,innerShare,hz,rebates,flagN,single_not_unused hz,zeroT,oneT]

lemma HighRay.gap_join (G : HighRay X D s t) (h : JoinS X D s e z a b)
    (hz : z ∈ singleEnd X D s) (hn : ¬ SameFan X D a b) :
    ∃ p q, SlotInner X D s t e z a b p q := by
  have H := (h.outer_or_fan hz).resolve_left hn
  rcases G.outer_paired.shared H with ⟨u,A,B⟩|⟨p,q,J⟩
  · exact (hn ⟨u,((G.base_outer h.va).mp A.toBase).flip,
      ((G.base_outer h.vb).mp B.toBase).flip⟩).elim
  exact ⟨p,q,G,single_last hz,h,J⟩

lemma Top.heavy_last (T : Top X D s) (hz : z ∈ singleEnd X D s)
    (h : 1 < (shell (outer X D s) z s).card) : z ∈ cornersY X D s := by
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp h
  have lift {a} (ha : a ∈ shell (outer X D s) z s) : a ∈ shell (active X D) z s :=
    mem_shell.mpr ⟨last_pin (single_last hz) (outer_X (shell_sub ha)) (mem_shell.mp ha).2,
      (mem_shell.mp ha).2⟩
  obtain ⟨e,J⟩ := T.join_s (rim_sub (single_sub hz)) (shell_sub (lift ha)) (shell_sub (lift hb))
    hn (mem_shell.mp ha).2 (mem_shell.mp hb).2
  exact J.corners hz

lemma HighField.plain_share (G : HighField X D s t) (hz : z ∈ lastLayer X D s)
    (hp : PlainEnd X D s t z) (he : e^2=1) :
    demand X D s t z + rebates X D s t z ≤ 4 + bandTotal X D s t e z := by
  rcases last_cases hz with h|h
  · rw [single_charge h]
    rcases le_or_gt (shell (outer X D s) z s).card 1 with ho|ho
    · have := G.plain_one h hp he ho
      omega
    obtain ⟨a,b,J⟩ := G.choose_join (G.heavy_last h ho) he
    have ha := pin_outer (s:=s) J.va
    have hb := pin_outer (s:=s) J.vb
    obtain ⟨p,q,K⟩ := G.gap_join J h (hp ha hb J.ne J.za (G.lt.le.trans_eq J.zb.symm))
    have hx : shell (outer X D s) z t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,hzx⟩ := mem_shell.mp hx
      have n {c} (hc : dist z c = s) : c ≠ x := by rintro rfl;exact G.lt.ne (hzx.symm.trans hc)
      exact (K.fan G hx hzx).elim (hp ha hx (n J.za) J.za hzx.ge) (hp hb hx (n J.zb) J.zb hzx.ge)
    rw [hx,card_empty]
    have := K.charge he
    have := G.last_outer hz
    omega
  exact G.unused_share h he

lemma flag_filter {α : Type*} {A B : Finset α} [DecidableEq α] (h : B ⊆ A) :
    A.filter (· ∈ B) = B := by
  ext a
  exact mem_filter.trans ⟨And.right,fun k => ⟨h k,k⟩⟩

lemma sum_rebates (X : Finset Pt) (D s t : ℝ) :
    (∑ z ∈ lastLayer X D s, rebates X D s t z) =
    4*(zeroT X X D s t).card+2*(oneT X X D s t).card := by
  have h₁ : zeroT X X D s t ⊆ lastLayer X D s := zero_sub.trans unused_last
  have h₂ : oneT X X D s t ⊆ lastLayer X D s := one_sub.trans unused_last
  simp only [rebates,sum_add_distrib,← mul_sum,flags_card,flag_filter h₁,flag_filter h₂]

lemma Third.sum_demand (G : Third X D s t) :
    2*(distMult X s + distMult X t) ≤
      2*(distMult (outer X D s) s + distMult (outer X D s) t) +
        ∑ z ∈ lastLayer X D s, demand X D s t z := by
  rw [Third.last_split (D:=D) (s:=s) G.positive,Third.last_split (D:=D) (s:=s) G.tpos,
    G.last_zero]
  simp only [demand,sum_add_distrib,← mul_sum,betweenCount]
  have := G.nodes_total
  omega
end

-- HighMatching
section
def carry (X : Finset Pt) (D s t e : ℝ) (z : Pt) :=
  demand X D s t z + rebates X D s t z - (4+bandTotal X D s t e z)

def totalCarry (X : Finset Pt) (D s t e : ℝ) :=
  ∑ z ∈ lastLayer X D s, carry X D s t e z

lemma HighRay.unused_zero (G : HighRay X D s t) (hz : z ∈ unused X D s) (he : e^2=1) :
    carry X D s t e z = 0 := Nat.sub_eq_zero_of_le (G.unused_share hz he)

lemma HighRay.total_eq (G : HighRay X D s t) (he : e^2=1) :
    totalCarry X D s t e = ∑ z ∈ singleEnd X D s, carry X D s t e z := by
  symm
  exact sum_subset single_last fun _ hx hy =>
    G.unused_zero ((last_cases hx).resolve_left hy) he

lemma HighThird.reserve (G : HighThird X D s t) (he : e^2=1) :
    2*(distMult X s+distMult X t)+4*(zeroT X X D s t).card+2*(oneT X X D s t).card+
        (vacantFrames X D s t e).card ≤
      4*(lastLayer X D s).card + 8*components X D + 4*(innerEnds X D s).card +
        2*(pinFrames X D s t e).card + totalCarry X D s t e := by
  have h (z : Pt) (_ : z ∈ lastLayer X D s) :
      demand X D s t z + rebates X D s t z ≤ 4+bandTotal X D s t e z+carry X D s t e z := by
    unfold carry;omega
  have k := sum_le_sum h
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_rebates] at k
  have hh := G.outer_budget he
  rw [G.no_double G.height,card_empty] at hh
  have := G.sum_demand
  have := G.band_budget he t
  unfold totalCarry
  omega

lemma HighThird.carry_lower (G : HighThird X D s t) (he : e^2=1) :
    4 + 2*((hubs X D).card + isolatedD X D) + 4*(zeroT X X D s t).card +
      2*(oneT X X D s t).card + (vacantFrames X D s t e).card ≤
      2*components X D + totalCarry X D s t e := by
  have h := G.reserve he
  have k := G.frame_limit he
  have := G.many
  have := G.many_t
  have := G.component_edges
  have := G.hub_bound
  have h' := last_card X D s
  rw [outer_card] at h'
  unfold extrasD at k
  omega

lemma HighField.with_fan (G : HighField X D s t) :
    ∃ z ∈ singleEnd X D s, ¬ PlainEnd X D s t z := by
  by_contra! h
  have he : (1:ℝ)^2=1 := by norm_num
  have k := G.carry_lower he
  rw [G.total_eq he,sum_eq_zero (fun z hz => show carry X D s t 1 z = 0 from
    Nat.sub_eq_zero_of_le (G.plain_share (single_last hz) (h z hz) he))] at k
  have := G.hub_edges
  omega

lemma HighField.not_matching (G : HighField X D s t) : (hubs X D).Nonempty := by
  obtain ⟨z,hz,h⟩ := G.with_fan
  by_contra h'
  refine h fun a b _ _ hn _ _ => ?_
  rintro ⟨u,F,K⟩
  exact h' ⟨u,hub_of (active_sub F.left) (active_sub F.right) (active_sub K.right)
    hn (G.base_pin F) (G.base_pin K)⟩

lemma HighThird.matching (G : HighThird X D s t) (h : 3 ≤ components X D)
    (hn : hubs X D = ∅) : False :=
  (G.field h).not_matching.ne_empty hn
end

-- FanEnds
section
def middleD (X : Finset Pt) (D : ℝ) (u : Pt) := shell X u D \ visible X u D

lemma Top.tip_visible (T : Top X D s) (H : Tip (active X D) e u a)
    (K : Tip (active X D) (-e) u c) :
    a ∈ visible X u D := by
  have hua := T.base_pin H.toBase
  have huc := T.base_pin K.toBase
  refine mem_visible.mpr ⟨mem_shell.mpr ⟨active_sub H.right,hua⟩,c,active_sub K.right,
    K.ne.symm,?_⟩
  intro x hx
  obtain ⟨hx,hux⟩ := mem_shell.mp hx
  by_cases ha : x = a
  · rw [ha]
  by_cases hc : x = c
  · rw [hc,dist_self];exact dist_nonneg
  have B := T.pin_base (active_sub H.left) hx hux
  have h := T.held.outer_cost H.left K.right B.right H.right
    (spin_neg.mp (K.last B hc)) (H.last B ha)
  rw [hua,hux] at h
  exact (lt_of_add_lt_add_left h).le

lemma Top.ends (T : Top X D s) (hu : u ∈ hubs X D)
    (H : Tip (active X D) e u a) (K : Tip (active X D) (-e) u c) :
    a ≠ c ∧ visible X u D = {a,c} := by
  have hn : a ≠ c := by
    rintro rfl
    exact (mem_sdiff.mp (T.is_tipD H K)).2 hu
  refine ⟨hn,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨T.tip_visible H K,T.tip_visible K (by simpa using H)⟩
  simpa [hn] using T.fan_limit u

structure FanEnds (X : Finset Pt) (D s : ℝ) (u a c : Pt) : Prop extends Top X D s where
  vu : u ∈ hubs X D
  ha : a ∈ visible X u D
  hc : c ∈ visible X u D
  ne : a ≠ c

lemma Top.fan_ends (T : Top X D s) (hu : u ∈ hubs X D) (he : e^2=1) :
    ∃ a c, Tip (active X D) (-e) u a ∧ Tip (active X D) e u c ∧ FanEnds X D s u a c := by
  obtain ⟨a,H⟩ := T.pins_paired.tip (sign_neg he) (hubs_pin hu)
  obtain ⟨c,K⟩ := T.pins_paired.tip he (hubs_pin hu)
  have h := T.ends hu K H
  exact ⟨a,c,H,K,T,hu,T.tip_visible H (by simpa using K),T.tip_visible K H,h.1.symm⟩

lemma Top.ends_card (T : Top X D s) (hu : u ∈ hubs X D) : (visible X u D).card = 2 := by
  obtain ⟨a,c,H,K,_⟩ := T.fan_ends hu (show (1:ℝ)^2=1 by norm_num)
  obtain ⟨hn,h⟩ := T.ends hu K H
  simp [h,hn]

lemma Top.another_end (T : Top X D s) (hu : u ∈ hubs X D) (ha : a ∈ visible X u D) :
    ∃ c, FanEnds X D s u a c := by
  obtain ⟨c,hc,hn⟩ := exists_mem_ne (show 1 < (visible X u D).card by rw [T.ends_card hu];decide) a
  exact ⟨c,T,hu,ha,hc,hn.symm⟩

namespace FanEnds
variable (L : FanEnds X D s u a c)
include L

lemma rev : FanEnds X D s u c a := ⟨L.toTop,L.vu,L.hc,L.ha,L.ne.symm⟩
lemma xu : u ∈ X := hubs_X L.vu
lemma xa : a ∈ X := shell_sub (visible_sub L.ha)
lemma xc : c ∈ X := L.rev.xa
lemma ua : dist u a = D := (mem_shell.mp (visible_sub L.ha)).2
lemma uc : dist u c = D := L.rev.ua
lemma U : Base (active X D) u a := L.pin_base L.xu L.xa L.ua
lemma V : Base (active X D) u c := L.rev.U
lemma ac : dist a c ≤ s := L.cap _ L.xa _ L.xc (L.no_triangle L.xu L.xa L.xc L.ua L.uc)

lemma all : visible X u D = {a,c} := by
  symm
  exact eq_of_subset_of_card_le (by rw [insert_subset_iff,singleton_subset_iff]; exact ⟨L.ha,L.hc⟩)
    (by simpa [L.ne] using L.fan_limit u)

lemma cases (hx : x ∈ visible X u D) : x = a ∨ x = c := by
  simpa [L.all] using hx

lemma middle (hx : x ∈ X) (hux : dist u x = D) (ha : x ≠ a) (hc : x ≠ c) :
    x ∈ middleD X D u :=
  mem_sdiff.mpr ⟨mem_shell.mpr ⟨hx,hux⟩,fun h => (L.cases h).elim ha hc⟩

lemma mix (hx : x ∈ middleD X D u) : ArcMix u a c x := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  obtain ⟨_,p,hp,hpu,h⟩ := mem_visible.mp L.ha
  obtain ⟨_,q,hq,hqu,k⟩ := mem_visible.mp L.hc
  obtain ⟨hx',hux⟩ := mem_shell.mp hx
  exact arc_mix L.pos L.ua L.uc hux (L.ac.trans L.gap.le) (L.bound _ L.xa _ hx')
    (L.bound _ L.xc _ hx') L.ne (fun g => hn (g ▸ L.ha)) (fun g => hn (g ▸ L.hc))
    ⟨p,hpu,h _ (visible_sub L.hc),h _ hx,L.bound _ hp _ L.xa⟩
    ⟨q,hqu,k _ (visible_sub L.ha),k _ hx,L.bound _ hq _ L.xc⟩

lemma orient (h : Spin e u a c) (he : e^2=1) :
    Tip (active X D) (-e) u a ∧ Tip (active X D) e u c := by
  obtain ⟨x,y,H,K,F⟩ := L.fan_ends L.vu he
  rcases L.cases F.ha with rfl|rfl
  · obtain rfl := (L.cases F.hc).resolve_left F.ne.symm
    exact ⟨H,K⟩
  exact (h.skew (spin_neg.mp (H.last L.U L.ne))).elim

end FanEnds
end
end

end

end Erdos132.First
