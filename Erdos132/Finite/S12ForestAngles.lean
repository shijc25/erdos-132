module

public import Erdos132.Finite.S11InnerInherit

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
open Real
variable {α β γ : ℝ}
-- ForestAngles
section
namespace AnglePattern
variable (P : AnglePattern X D s t l α β)
include P

lemma ends : (claimEnds X D s t).Nonempty :=
  card_pos.mp ((card_pos.mpr P.full).trans (P.more_ends P.full))

lemma both : ∃ a u v b c z w, FullClaim X D s t a u v b c z w := by
  obtain ⟨a,ha⟩ := P.full
  exact ⟨a,P.full_claim ha⟩

lemma left : 0 < α ∧ α < π/3 := by
  obtain ⟨_,_,_,_,_,_,_,F⟩ := P.both
  rw [← P.endAngle _ F.left_end]
  exact F.L.ends.angles

lemma right : 0 < β ∧ β < π/3 := by
  obtain ⟨_,_,_,_,_,_,_,F⟩ := P.both
  rw [← P.centerAngle _ F.marked]
  exact F.toFanEnds.angles

lemma relation : D^2*deficit α β = D^2-s^2 := by
  obtain ⟨_,_,_,_,_,_,_,F⟩ := P.both
  rw [← P.endAngle _ F.left_end,← P.centerAngle _ F.marked,deficit_symm]
  exact F.equation P.toHighField

lemma profile : ArcProfile D s t (fanChord D α) := by
  obtain ⟨_,_,_,_,_,_,_,F⟩ := P.both
  rw [← P.endAngle _ F.left_end,← F.L.ends.chord_eq]
  exact F.profile P.toHighField

lemma offset {p q : ℝ} (R : Radial D s s (fanChord D α) p q) :
    Thin D s (p-q) ∧ l ≤ p-q := by
  obtain ⟨_,_,_,_,_,_,_,F⟩ := P.both
  rw [← P.endAngle _ F.left_end,← F.L.ends.chord_eq] at R
  rw [← F.L.radius R]
  exact ⟨F.L.thin,P.M.le F.L.xa F.L.xz F.L.az⟩

lemma chord_lb {b c m k : ℝ} (hs : c*D ≤ s) (hb : 0 ≤ b) (hm : 0 < m) (hk : 0 < k)
    (hp : m^2+b^2/4 ≤ 1) (he : 2*b^2 ≤ 1)
    (hd : 1 ≤ k*m*c) (hc : 4*c-1+k^2 < 2*k*m*(1+c^2-2*b^2)) : b*D < fanChord D α := by
  obtain ⟨hh,p,q,_,R,_⟩ := P.profile
  exact profile_cut R hh hs hb hm hk hp he hd hc (P.profile_gap P.profile R (P.offset R).2)

lemma fan_lb : 0.28*D < fanChord D α := by
  apply P.chord_lb (m:=0.99) (k:=1.57) P.lower <;> norm_num

lemma chord_width : fanChord D α ≤ D*α := by
  obtain ⟨_,_,_,_,_,_,_,F⟩ := P.both
  rw [← P.endAngle _ F.left_end,← F.L.ends.chord_eq]
  exact F.L.ends.chord

lemma center_lb : 0.28 < α := by
  apply lt_of_mul_lt_mul_right _ P.pos.le
  rw [mul_comm α]
  exact P.fan_lb.trans_le P.chord_width

lemma relation_sin :
    D^2-s^2+(fanChord D α)^2 = 2*D*fanChord D α*sin (α/2+β) := by
  have h := P.relation
  rw [deficit_sin] at h
  rw [fanChord_sq,fanChord]
  linarith only [h]

lemma radial_formula {p q : ℝ} (R : Radial D s s (fanChord D α) p q) :
    p = D*cos (α/2) := by
  have hh := cos_pos_of_mem_Ioo (show α/2 ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [P.left.1,pi_pos],by linarith only [P.left.2,pi_pos]⟩)
  apply (sq_eq_sq₀ R.hp (mul_pos R.pos hh).le).mp
  rw [R.outer,fanChord]
  linarith only [congrArg (fun u => D^2*u) (sin_sq_add_cos_sq (α/2))]

lemma formula {p q : ℝ} (R : Radial D s s (fanChord D α) p q) :
    D^2-2*s^2+t^2 = 2*(p-q)*fanChord D α*sin (α+β) := by
  obtain ⟨hh,u,v,g,S,hg,he,hf⟩ := P.profile
  have hp := (sq_eq_sq₀ S.hp R.hp).mp (S.outer.trans R.outer.symm)
  have hq := (sq_eq_sq₀ S.hq R.hq).mp (S.inner.trans R.inner.symm)
  subst u v
  have hc := cos_pos_of_mem_Ioo (show α/2+β ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [P.left.1,P.right.1,pi_pos],by linarith only [P.left.2,P.right.2]⟩)
  have eg : g = D*fanChord D α*cos (α/2+β) := by
    apply (sq_eq_sq₀ hg.le (mul_pos (mul_pos R.pos hh) hc).le).mp
    rw [he,P.relation_sin]
    linarith only [congrArg (fun u => D^2*(fanChord D α)^2*u) (sin_sq_add_cos_sq (α/2+β))]
  rw [P.relation_sin,eg] at hf
  apply mul_left_cancel₀ (sq_pos_of_pos R.pos).ne'
  rw [hf,P.radial_formula R,show α+β=α/2+(α/2+β) by ring,sin_add (α/2) (α/2+β),fanChord]
  ring

lemma equal_ratio (he : α = β) : s = D*(2*cos α-1) := by
  have h := P.relation
  rw [← he,deficit,← two_mul α,cos_two_mul] at h
  have hc := cos_lt_cos_of_nonneg_of_le_pi P.left.1.le
    (show π/3 ≤ π by linarith only [pi_pos]) P.left.2
  rw [cos_pi_div_three] at hc
  apply (sq_eq_sq₀ P.positive.le (mul_pos P.pos (by linarith only [hc])).le).mp
  linarith only [h]

end AnglePattern
end

-- ForestSpan
section
namespace AnglePattern
variable (P : AnglePattern X D s t l α β)
include P

lemma partial_angle (h : A ⊆ hubs X D) :
    D*(∑ a ∈ A, fanAngle (active X D) a) + 2*(components X D:ℝ)*√(D^2-s^2) ≤ π*D := by
  have hh := sum_le_sum_of_subset_of_nonneg h (f:=widthD X D)
    (fun a _ _ => widthD_nonneg a P.pos)
  have he : (∑ a ∈ A, widthD X D a) = D*(∑ a ∈ A, fanAngle (active X D) a) := by
    rw [mul_sum];rfl
  linarith only [he,hh,P.span]

lemma triple (hj : 3 ≤ components X D) : D*(β+α+α) + 6*√(D^2-s^2) ≤ π*D := by
  obtain ⟨a,u,v,_,_,_,_,F⟩ := P.both
  have hh : ({a,u,v} : Finset Pt) ⊆ hubs X D := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨F.vu,F.L.hub,F.R.hub⟩
  have k := P.partial_angle hh
  have hn : (3:ℝ) ≤ components X D := by exact_mod_cast hj
  rw [sum_insert (by simp [F.U.ne,F.V.ne]),sum_insert (by simp [F.ne]),sum_singleton,
    P.centerAngle _ F.marked,P.endAngle _ F.left_end,P.endAngle _ F.swap.left_end] at k
  linarith only [k,mul_le_mul_of_nonneg_right hn (sqrt_nonneg (D^2-s^2))]

lemma different_three (hj : 3 ≤ components X D) : α ≠ β := by
  intro he
  have h : s ≤ 0.922*D := by
    apply le_of_mul_le_mul_left _ P.pos
    have hh := (sq_lt_sq₀ (show 0 ≤ 0.28*D by have := P.pos;positivity)
      P.profile.1.le).mpr P.fan_lb
    rw [fanChord_sq] at hh
    linarith only [congrArg (fun u => D*u) (P.equal_ratio he),hh,sq_pos_of_pos P.pos]
  have hk : 0.386*D ≤ √(D^2-s^2) := by
    have := P.pos
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ P.positive.le P.pos.le).mpr P.gap.le))]
    linarith only [(sq_le_sq₀ P.positive.le (by positivity)).mpr h,sq_pos_of_pos P.pos]
  have hh := P.triple hj
  rw [← he] at hh
  linarith only [hh,hk,mul_lt_mul_of_pos_left P.center_lb P.pos,
    mul_lt_mul_of_pos_right pi_lt_d20 P.pos,P.pos]

end AnglePattern

lemma HighSmall.forest_pattern (G : HighSmall X D s t l) (hj : 3 ≤ components X D) :
    ∃ α β, ForestPattern X D s t l α β := by
  have W := G.weakWide hj
  obtain ⟨α,β,P⟩ := W.angle_pattern (W.has_claim hj)
  exact ⟨α,β,P,Or.inl hj,G.dual_limit hj,P.different_three hj⟩

namespace ForestPattern
variable (P : ForestPattern X D s t l α β)
include P

lemma distinct : Disjoint (claimEnds X D s t) (claims X D s t) := by
  exact disjoint_left.mpr fun a ha hb => P.different ((P.endAngle a ha).symm.trans (P.centerAngle a hb))

lemma angles_total :
    D*((claimEnds X D s t).card*α+(claims X D s t).card*β) + 2*(components X D:ℝ)*√(D^2-s^2) ≤ π*D := by
  have h := P.partial_angle (union_subset (claimEnds_sub (X:=X) (D:=D) (s:=s) (t:=t))
    (show claims X D s t ⊆ hubs X D from filter_subset _ _))
  rw [sum_union P.distinct,sum_congr rfl P.endAngle,sum_congr rfl P.centerAngle,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  exact h

lemma count_span {i j : ℕ} (hi : i ≤ (claimEnds X D s t).card)
    (hj : j ≤ (claims X D s t).card) :
    D*(i*α + j*β) + 2*(components X D:ℝ)*√(D^2-s^2) ≤ π*D := by
  apply le_trans _ P.angles_total
  exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) P.left.1.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) P.right.1.le)) P.pos.le) _

lemma end_span {i : ℕ} (hi : i ≤ (claimEnds X D s t).card) :
    D*(i*α) + 2*(components X D:ℝ)*√(D^2-s^2) ≤ π*D := by
  simpa using P.count_span hi (Nat.zero_le _)

lemma limited {i j : ℕ} (hi : i ≤ (claimEnds X D s t).card)
    (hj : j ≤ (claims X D s t).card) :
    D*(i*α + j*β) + 2*√(D^2-s^2) ≤ π*D := by
  have h₁ : (1:ℝ) ≤ components X D := by exact_mod_cast P.positive_components
  linarith only [P.count_span hi hj,mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg (D^2-s^2))]

lemma many_hubs {i j : ℕ} (hi : i ≤ (claimEnds X D s t).card)
    (hj : j ≤ (claims X D s t).card) : i+j ≤ (hubs X D).card := by
  have h := card_le_card (union_subset (claimEnds_sub (X:=X) (D:=D) (s:=s) (t:=t))
    (show claims X D s t ⊆ hubs X D from filter_subset _ _))
  rw [card_union_of_disjoint P.distinct] at h
  omega

end ForestPattern
end

-- ClaimCount
section
lemma HighSmall.near_angle (G : HighSmall X D s t l) (ha : a ∈ nearHubs X D l)
    (hu : u ∈ nearHubs X D l) : fanAngle (active X D) a = fanAngle (active X D) u := by
  obtain ⟨ha,z,hz,haz⟩ := mem_linked.mp ha
  obtain ⟨hu,w,hw,huw⟩ := mem_linked.mp hu
  obtain ⟨b,c,_,_,F⟩ := G.fan_ends ha (show (1:ℝ)^2=1 by norm_num)
  obtain ⟨v,y,_,_,H⟩ := G.fan_ends hu (show (1:ℝ)^2=1 by norm_num)
  have M := G.shortest_corner F hz haz
  have N := G.shortest_corner H hw huw
  have h := corner_sq M.ne M.az M.ab M.ac M.zb M.zc
  have k := corner_sq N.ne N.az N.ab N.ac N.zb N.zc
  rw [haz] at h
  rw [huw] at k
  apply F.angle_eq H
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  apply mul_right_cancel₀ (sq_pos_of_pos G.M.pos).ne'
  linarith only [h,k]

namespace ForestPattern
variable (P : ForestPattern X D s t l α β)
include P

lemma saved : (claims X D s t).card ≤ (savedHubs X D l).card := by
  by_cases h : ∃ a ∈ claims X D s t, a ∈ nearHubs X D l
  · obtain ⟨a,ha,hn⟩ := h
    apply (P.more_ends P.full).le.trans
    apply card_le_card
    intro u hu
    obtain ⟨p,v,b,c,z,w,F⟩ := P.at_end hu
    refine mem_filter.mpr ⟨F.L.hub,P.fixed_empty F.L,⟨p,mem_shell.mpr ⟨F.vu,F.L.ab⟩⟩,?_⟩
    intro hh
    exact P.different ((P.endAngle _ hu).symm.trans ((P.near_angle hh hn).trans (P.centerAngle _ ha)))
  apply card_le_card
  intro a ha
  obtain ⟨he,hc⟩ := P.claim_clear ha
  exact mem_filter.mpr ⟨(mem_filter.mp ha).1,he,card_pos.mp (by omega),fun hn => h ⟨a,ha,hn⟩⟩

lemma short_need :
    (claims X D s t).card + (boundaryPts X X D s t).card <
      distMult (boundaryPts X X D s t) l + lostMiddle X D s t + (starExceptions X D s l).card +
      3*(oneT X X D s t).card + (oneT X X D s t).card.choose 2 + 5*(zeroT X X D s t).card := by
  have := P.saved
  have := P.star_need
  have := P.short_with_loss
  omega

lemma short_need' :
    (claims X D s t).card < lostMiddle X D s t + (starExceptions X D s l).card +
      3*(oneT X X D s t).card + (oneT X X D s t).card.choose 2 + 5*(zeroT X X D s t).card := by
  have h := bound_between (fun _ hx => P.boundary_two hx)
  rw [between_self _ P.M.pos] at h
  have := P.short_need
  omega

lemma long_need :
    4+4*(zeroT X X D s t).card + 2*(oneT X X D s t).card +
        2*lostMiddle X D s t + 2*(starExceptions X D s l).card + hubRemainder X D s t ≤
      2*(claims X D s t).card + (dualJumps X D s t 1).card := by
  have := P.star_save 1
  have := P.improved P.parts (show (1:ℝ)^2=1 by norm_num)
  omega

lemma no_dual : dualJumps X D s t 1 = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  intro h
  obtain ⟨_,_⟩ := P.dual h
  have := P.long_need
  have hn := P.short_need'
  have hk : (oneT X X D s t).card = 0 := by omega
  rw [hk,show Nat.choose 0 2 = 0 by decide] at hn
  omega

lemma four : 4 ≤ (claims X D s t).card := by
  by_contra! hn
  have h := P.long_need
  rw [P.no_dual,card_empty] at h
  have k := P.short_need'
  have hh : (oneT X X D s t).card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  omega

lemma five : 5 ≤ (claimEnds X D s t).card := by
  have := P.more_ends P.full
  have := P.four
  omega

end ForestPattern
end

-- ClaimSize
section
namespace ForestPattern
variable (P : ForestPattern X D s t l α β)
include P

lemma spread_floor {i : ℕ} {c r : ℝ} (hi : i ≤ (claimEnds X D s t).card)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (he : r^2+c^2 ≤ 1)
    (hk : 3.1416 ≤ (2+0.707*(i+3:ℝ))*r) : c*D < s := by
  have hd := P.pos
  have hm := P.many_hubs hi P.four
  have he' := P.hub_edges
  have hj := P.positive_components
  have hh : (1:ℝ) ≤ components X D := by exact_mod_cast (show 1 ≤ components X D from hj)
  have hh' : (i:ℝ)+4 ≤ distMult (hubs X D) D+(components X D:ℝ) := by
    exact_mod_cast (show i+4 ≤ distMult (hubs X D) D+components X D by omega)
  have hf : 2+0.707*(i+3:ℝ) ≤ 2*(components X D:ℝ)+0.707*(distMult (hubs X D) D:ℝ) := by
    linarith only [hh,hh']
  have h₁ := (mul_le_mul_of_nonneg_right hf (sqrt_nonneg (D^2-s^2))).trans P.diam_spread
  have h₂ : √(D^2-s^2) < r*D := by
    by_contra! hn
    have h₃ := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2+0.707*(i+3:ℝ) by positivity)
    linarith only [h₁,h₃,mul_lt_mul_of_pos_right
      (lt_of_lt_of_le (show π < 3.1416 by linarith only [pi_lt_d20]) hk) hd]
  have h₄ := (sq_lt_sq₀ (sqrt_nonneg _) (mul_nonneg hr hd.le)).mpr h₂
  rw [sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ P.positive.le P.pos.le).mpr P.gap.le))] at h₄
  apply (sq_lt_sq₀ (mul_nonneg hc hd.le) P.positive.le).mp
  linarith only [h₄,mul_le_mul_of_nonneg_right he (sq_nonneg D)]

lemma limit_pair {i j : ℕ} (hi : i ≤ (claimEnds X D s t).card)
    (hj : j ≤ (claims X D s t).card) : i*α+j*β ≤ π := by
  apply le_of_mul_le_mul_left _ P.pos
  linarith only [P.limited hi hj,sqrt_nonneg (D^2-s^2)]

lemma limit {i : ℕ} (hi : i ≤ (claimEnds X D s t).card) : i*α ≤ π := by
  simpa using P.limit_pair hi (Nat.zero_le _)

lemma nine : (claimEnds X D s t).card ≤ 9 := by
  by_contra! h
  have hn : 10 ≤ (claimEnds X D s t).card := by omega
  have hi := P.limit hn
  have hs : 0.95*D < s := by apply P.spread_floor (r:=0.3) hn <;> norm_num
  have hq : 0.32*D < fanChord D α := by
    apply P.chord_lb (m:=0.987) (k:=1.674) hs.le <;> norm_num
  norm_num at hi
  linarith only [mul_le_mul_of_nonneg_left hi P.pos.le,hq,P.chord_width,
    mul_lt_mul_of_pos_right pi_lt_d20 P.pos,P.pos]

lemma five_span : 5*α ≤ π := by simpa using P.limit P.five

lemma short_chord (ha : 5*α ≤ π) : fanChord D α ≤ 0.623*D := by
  have hx := cos_lower P.left.1.le (show α ≤ 0.629 by linarith only [ha,pi_lt_d20])
    (by norm_num)
  apply (sq_le_sq₀ P.profile.1.le (by have := P.pos;positivity)).mp
  rw [fanChord_sq]
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg D),sq_nonneg D]

lemma midpoint_radius {p q : ℝ} (R : Radial D s s (fanChord D α) p q) (ha : 5*α ≤ π) :
    0.95*D ≤ p := by
  apply (sq_le_sq₀ (by have := P.pos;positivity) R.hp).mp
  have h := (sq_le_sq₀ P.profile.1.le (by have := P.pos;positivity)).mpr (P.short_chord ha)
  linarith only [R.outer,h,sq_nonneg D]

lemma ratio_estimate {p q : ℝ} (R : Radial D s s (fanChord D α) p q) {c : ℝ}
    (hc : 2*α*(α+β) ≤ c) :
    D^2-2*s^2+t^2 ≤ c*D*(p-q) := by
  have h₁ := sin_le (add_nonneg P.left.1.le P.right.1.le)
  have h₂ : 2*fanChord D α*sin (α+β) ≤ c*D := by
    linarith only [mul_le_mul_of_nonneg_left h₁ P.profile.1.le,
      mul_le_mul_of_nonneg_right P.chord_width (add_nonneg P.left.1.le P.right.1.le),
      mul_le_mul_of_nonneg_left hc P.pos.le]
  linarith only [P.formula R,mul_le_mul_of_nonneg_right h₂ R.diff.le]

lemma good_ratio : 27*(D^2-s^2) < 50*(s^2-t^2) := by
  obtain ⟨hf,p,q,g,R,_,_⟩ := P.profile
  have hd := P.pos
  have h₁ := P.limit_pair P.five P.four
  norm_num at h₁
  have h₂ : α ≤ 0.629 := by linarith only [P.five_span,pi_lt_d20]
  have h₃ : 2*α*(α+β) ≤ 0.8 := by
    have h₄ : 4*(α+β) ≤ 3.142-α := by linarith only [h₁,pi_lt_d20]
    linarith only [mul_le_mul_of_nonneg_left h₄ P.left.1.le,
      mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ 3.142-α-0.629 by linarith only [h₂])]
  have hp := P.midpoint_radius R P.five_span
  have hq : 0.8*D ≤ q := by
    apply (sq_le_sq₀ (by positivity) R.hq).mp
    linarith only [R.inner,P.major,(sq_le_sq₀ hf.le (by positivity)).mpr (P.short_chord P.five_span),
      sq_nonneg D]
  have h₅ : 0.8*D < 0.46*(p+q) := by linarith only [hd,hp,hq]
  linarith only [P.ratio_estimate R h₃,mul_lt_mul_of_pos_right h₅ R.diff,R.inner,R.outer]

end ForestPattern
end

-- ClaimPair
section
def jointEnds (X : Finset Pt) (D s t : ℝ) :=
  heavy (hubs X D) (claims X D s t) D

lemma claims_sub : claims X D s t ⊆ hubs X D := filter_subset _ _

structure ClaimPair (X : Finset Pt) (D s t : ℝ) (a b c d u : Pt) : Prop
    extends FanEnds X D s a b c where
  L : FanEnds X D s b a d
  R : FanEnds X D s c a u
  hb : b ∈ claims X D s t
  hc' : c ∈ claims X D s t
  cd : dist c d = s
  bu : dist b u = s

lemma HighField.claim_edge (G : HighField X D s t) (F : FanEnds X D s a b c)
    (hb : b ∈ claims X D s t) : ∃ d, FanEnds X D s b a d ∧ dist c d = s := by
  obtain ⟨d,x,i,z,w,H⟩ := G.claim_ends hb F.xu ((dist_comm _ _).trans F.ua)
  obtain rfl := (F.cases H.L.swap.visible_b).resolve_left H.L.ne.symm
  exact ⟨d,H.toFanEnds,(dist_comm _ _).trans (H.swap.uc' G)⟩

lemma HighField.claim_joint (G : HighField X D s t) (ha : a ∈ jointEnds X D s t) :
    ∃ b c d u, ClaimPair X D s t a b c d u := by
  obtain ⟨hh,h⟩ := mem_heavy.mp ha
  obtain ⟨b,hb,c,hc,hn⟩ := one_lt_card.mp h
  have L : FanEnds X D s a b c :=
    ⟨G.toTop,hh,G.hub_visible (claims_sub (shell_sub hb)) (mem_shell.mp hb).2,
      G.hub_visible (claims_sub (shell_sub hc)) (mem_shell.mp hc).2,hn⟩
  obtain ⟨d,F,hcd⟩ := G.claim_edge L (shell_sub hb)
  obtain ⟨u,K,hbu⟩ := G.claim_edge L.rev (shell_sub hc)
  exact ⟨b,c,d,u,L,F,K,shell_sub hb,shell_sub hc,hcd,hbu⟩

namespace ClaimPair
variable (J : ClaimPair X D s t a b c d u) (G : HighField X D s t)
include J

lemma swap : ClaimPair X D s t a c b u d := ⟨J.rev,J.R,J.L,J.hc',J.hb,J.bu,J.cd⟩

lemma edge : FanEdge X D s a b c d :=
  ⟨J.xu,J.xa,J.xc,J.L.xc,J.ua,J.uc,J.L.uc,J.cd,J.ne.symm,J.L.ne.symm⟩

lemma marked : a ∈ claimEnds X D s t :=
  mem_linked.mpr ⟨J.vu,b,J.hb,J.ua⟩

lemma hub_shell : shell (hubs X D) a D = {b,c} := by
  symm
  apply eq_of_subset_of_card_le _ (by simpa [J.ne] using J.hubs_two a)
  rw [insert_subset_iff,singleton_subset_iff]
  exact ⟨mem_shell.mpr ⟨J.L.vu,J.ua⟩,mem_shell.mpr ⟨J.R.vu,J.uc⟩⟩

include G

lemma exact_a (hx : x ∈ X) (hax : dist a x = D) : x = b ∨ x = c := by
  obtain ⟨_,_,_,_,_,_,F⟩ := G.at_end J.marked
  by_cases h : x ∈ visible X a D
  · exact J.cases h
  have hm := mem_middleD.mpr (show x ∈ X ∧ dist a x = D ∧ x ∉ visible X a D from ⟨hx,hax,h⟩)
  rw [G.fixed_empty F.L] at hm
  exact (notMem_empty _ hm).elim

lemma exact_b (hx : x ∈ X) (hbx : dist b x = D) : x = a ∨ x = d := by
  by_cases h : x ∈ visible X b D
  · exact J.L.cases h
  have hm := mem_middleD.mpr (show x ∈ X ∧ dist b x = D ∧ x ∉ visible X b D from ⟨hx,hbx,h⟩)
  rw [(G.claim_clear J.hb).1] at hm
  exact (notMem_empty _ hm).elim

lemma target (F : FanSeat X D s t b a z) : dist z d = t := by
  obtain ⟨x,hx,hbx,hzx⟩ := F.exists_t
  obtain rfl := (J.exact_b G hx hbx).resolve_left (fun h => G.lt.ne (hzx.symm.trans (h.symm ▸ F.za)))
  exact hzx

end ClaimPair
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- SpineAvoid
section
def VertexCoverD (C : Finset Pt) (D : ℝ) (A : Finset Pt) :=
  ∀ ⦃x y⦄, x ∈ C → y ∈ C → dist x y = D → x ∈ A ∨ y ∈ A

lemma VertexCoverD.edge_count (H : VertexCoverD C D A) (hd : 0 < D) (hs : A ⊆ C) :
    distMult C D + distMult A D = betweenCount A C D := by
  have he : distMult (C \ A) D = 0 := by
    apply empty_mult hd
    intro x hx y hy hxy
    exact (H (sdiff_subset hx) (sdiff_subset hy) hxy).elim (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2
  have hh := between_sum C A A D hs
  rw [between_self _ hd,between_comm (C \ A),between_comm C] at hh
  rw [split_mult hs hd]
  omega
lemma Top.spine_cover (G : Top X D s) (hs : A ⊆ spine X D)
    (hc : VertexCoverD (spine X D) D A) :
    (hubs X D).card + components X D + distMult A D ≤ 2*A.card := by
  have h := hc.edge_count G.pos hs
  rw [G.spine_edges] at h
  have hh : betweenCount A (spine X D) D ≤ A.card*2 :=
    bound_between (fun _ hx => G.spine_two (spine_X (hs hx)))
  omega

lemma HighField.twin_limit (P : HighField X D s t)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ rest X D)
    (hab : dist a b = s) (hax : dist a x = s) (hbx : t ≤ dist b x) :
    (hubs X D).card + components X D ≤ 8 := by
  let V := shell (spine X D) a D ∪ shell (spine X D) b D
  have hs : V ⊆ spine X D := union_subset shell_sub shell_sub
  have hv : VertexCoverD (spine X D) D V := by
    intro u v hu hv huv
    have h₁ := (P.rest_limit hx (spine_X hu)).trans_lt P.gap
    have h₂ := (P.rest_limit hx (spine_X hv)).trans_lt P.gap
    have := h₁.ne
    have := h₂.ne
    simp only [V,mem_union,mem_shell,hu,hv,true_and]
    rcases P.cover ha hb (rest_sub hx) hab hax hbx (spine_X hu) (spine_X hv)
      huv with h|h|h|h|h|h <;> tauto
  have hh := P.spine_cover hs hv
  have hk : V.card ≤ 2+2 := (card_union_le _ _).trans (Nat.add_le_add (P.spine_two ha) (P.spine_two hb))
  omega
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
variable {α β γ : ℝ}
-- JointMiddle
section
namespace ClaimPair
variable (J : ClaimPair X D s t a b c d u) (P : ForestPattern X D s t l α β)
include J P

lemma equal : dist a d = dist a u := by
  rw [J.L.chord_eq,J.R.chord_eq,P.centerAngle b J.hb,P.centerAngle c J.hc']

lemma no_front : ¬FrontSeat X D s t b a := by
  intro h
  obtain ⟨x,z,F,M⟩ := J.rev.forward P.toHighField h
  have ex := (J.swap.exact_b P.toHighField F.xc F.ac).resolve_left F.ne.symm
  subst x
  have hi : ArcProfile D s t (dist a u) := by
    obtain ⟨e,he,ht,hk⟩ := J.swap.edge.orientation P.toTop
    have hh := J.edge.next_r P.toTop P.positive (sign_neg he)
      (by rwa [turn_swap,neg_mul,mul_neg,neg_neg])
    apply F.forest_profile P.toHighField J.cd (J.equal P) (J.target P.toHighField M)
    exact Spin.opposed hk (spin_neg.mp hh) he
  obtain ⟨_,_,_,_,_,_,K⟩ := P.at_end J.marked
  have he := F.ends.angle_eq K.L.ends (hi.unique (K.profile P.toHighField))
  exact P.different ((P.endAngle a J.marked).symm.trans (he.symm.trans (P.centerAngle c J.hc')))

lemma no_double (haz : dist a z = s) (hzd : dist z d = t) (hzu : dist z u = t) : False := by
  obtain ⟨_,p,q,_,R,_,_⟩ := P.profile
  have hn : d ≠ u := by rintro rfl;exact P.gap.ne (J.cd.symm.trans J.R.uc)
  have hw : dist b c = fanChord D α := by rw [J.chord_eq,P.endAngle _ J.marked]
  have hi := P.product J.edge
  rw [hw] at hi
  have ho := R.outer
  rw [← hw] at ho
  have ht := midpoint_equation P.positive P.tpos P.lt R.hp haz rfl (J.equal P).symm hn hzd hzu
    J.ua J.uc J.ne J.L.uc J.bu J.cd J.R.uc ho
  exact P.good_ratio.not_ge (midpoint_upper P.pos P.positive P.gap
    (P.midpoint_radius R P.five_span) R.outer hi dist_nonneg P.profile.1.le
    (ht.resolve_right ((sq_lt_sq₀ P.positive.le P.pos.le).mpr P.gap).not_ge))

lemma no_nodes (hz : z ∈ lastLayer X D s) (F : FanSeat X D s t b a z) :
    tDegree X D s t z = 0 := by
  have hd := J.target P.toHighField F
  obtain ⟨e,R⟩ := P.reach hz J.xu (pin_outer J.L.V.right) F.za hd
  by_contra h
  obtain ⟨x,hx,hzx⟩ := tDegree_pos.mp (Nat.pos_of_ne_zero h)
  have hcx := (R.outside (R.reverse_side J.L.U J.L.V hx hzx) hx hzx J.V.flip J.cd.le).1
  have hxd := P.shared_far J.xc (last_rest hz) (outer_ne_last (pin_outer J.L.V.right) hx)
    hd hzx J.cd hcx
  have h₁ := P.twin_limit J.xc J.L.xc (last_rest hx) J.cd hcx hxd
  have h₂ := P.many_hubs P.five P.four
  omega

end ClaimPair
end

-- JointSave
section
namespace ClaimPair
variable (J : ClaimPair X D s t a b c d u) (P : ForestPattern X D s t l α β)
include J P

lemma lone (hz : z ∈ singleEnd X D s) (F : FanSeat X D s t b a z) :
    (shell (outer X D s) z s).card ≤ 1 := by
  by_contra! h
  exact J.no_front P ⟨z,P.heavy_last hz h,F⟩

lemma sole_t (hz : z ∈ singleEnd X D s) (F : FanSeat X D s t b a z)
    (hx : x ∈ outer X D s) (hzx : dist z x = t) : x = d := by
  obtain ⟨e,R⟩ := P.reach (single_last hz) J.xu hx F.za hzx
  have ho := J.lone P hz F
  have hh : SameFan X D a x := by
    by_contra h
    obtain ⟨i,j,K⟩ := R.next_jump ho h
    have S := (P.seam_outer J.U.left).mp K.seam
    have hn := (mem_sdiff.mp (P.seam_leaf S J.vu)).2
    rcases J.exact_a P.toHighField (active_sub S.right) (P.base_pin S.toBase) with h'|h'
    · exact hn (h'.symm ▸ J.L.vu)
    · exact hn (h'.symm ▸ J.R.vu)
  obtain ⟨i,U,X'⟩ := hh
  have hn := R.face.bc.symm
  rcases J.exact_a P.toHighField (active_sub U.left) ((dist_comm a i).trans (P.base_pin U)) with hi|hi
  · subst i
    exact (J.exact_b P.toHighField (outer_X hx) (P.base_pin X')).resolve_left hn
  subst i
  have hu := (J.swap.exact_b P.toHighField (outer_X hx) (P.base_pin X')).resolve_left hn
  exact (J.no_double P F.az (J.target P.toHighField F) (hu ▸ hzx)).elim

lemma positive (hz : z ∈ singleEnd X D s) (F : FanSeat X D s t b a z) (e : ℝ) :
    z ∉ bareLayer X D s t ∧ 1 ≤ layerSlack X D s t e z := by
  constructor
  · intro h
    have k := bare_no_t h (Subset.refl X)
    exact notMem_empty d (k ▸ (show d ∈ shell X z t from
      mem_shell.mpr ⟨J.L.xc,J.target P.toHighField F⟩))
  have ht : (shell (outer X D s) z t).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact (J.sole_t P hz F (shell_sub hx) (mem_shell.mp hx).2).trans
      (J.sole_t P hz F (shell_sub hy) (mem_shell.mp hy).2).symm
  have hk := single_charge hz t
  rw [nodes,J.no_nodes P (single_last hz) F] at hk
  have := F.paid_one.trans (layerPrice_ge hz t)
  have := J.lone P hz F
  unfold layerSlack
  omega

lemma only (hz : z ∈ singleEnd X D s) (F : FanSeat X D s t b a z)
    (K : FanSeat X D s t p q z) : a = q ∧ b = p := by
  have hq := card_le_one.mp (J.lone P hz F) _ (mem_shell.mpr ⟨pin_outer J.U.left,F.za⟩)
    _ (mem_shell.mpr ⟨pin_outer K.base.right,K.za⟩)
  subst q
  refine ⟨rfl,?_⟩
  rcases J.exact_a P.toHighField K.xu K.au with hp|hp
  · exact hp.symm
  subst p
  exact (J.no_double P F.az (J.target P.toHighField F) (J.swap.target P.toHighField K)).elim

end ClaimPair
end

-- JointTotal
section
def paidJoints (X : Finset Pt) (D s t : ℝ) :=
  (links (hubs X D) (jointEnds X D s t) D).filter fun o =>
    ∃ z ∈ singleEnd X D s, FanSeat X D s t o.1 o.2 z

def otherSavings (X : Finset Pt) (D s t e : ℝ) :=
  (lastLayer X D s \ bareLayer X D s t).filter fun z => 1 ≤ layerSlack X D s t e z

lemma HighField.joint_at (G : HighField X D s t) (ha : a ∈ jointEnds X D s t)
    (hb : b ∈ hubs X D) (hba : dist b a = D) : ∃ c d u, ClaimPair X D s t a b c d u := by
  obtain ⟨i,j,d,u,J⟩ := G.claim_joint ha
  rcases J.exact_a G (hubs_X hb) ((dist_comm _ _).trans hba) with h|h
  · subst i;exact ⟨_,_,_,J⟩
  subst j;exact ⟨_,_,_,J.swap⟩

lemma HighField.joint_count (G : HighField X D s t) :
    2*(claims X D s t).card ≤ (claimEnds X D s t).card + (jointEnds X D s t).card := by
  have h : betweenCount (claims X D s t) (hubs X D) D = 2*(claims X D s t).card := by
    have hh := sum_congr (s₁:=claims X D s t) rfl (fun _ ha => (G.claim_clear ha).2)
    rw [sum_const,smul_eq_mul,mul_comm] at hh
    exact hh
  rw [← h,between_comm,claimEnds,linked_count,jointEnds,heavy,card_filter,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have := (card_le_card (shell_mono (x:=a) (l:=D) (claims_sub (X:=X) (D:=D) (s:=s) (t:=t)))).trans
    (G.hubs_two a)
  split <;> split <;> omega

namespace ForestPattern
variable (P : ForestPattern X D s t l α β)
include P

lemma joint_prices : 2*(jointEnds X D s t).card ≤
    (paidJoints X D s t).card + hubRemainder X D s t := by
  have h : (paidJoints X D s t).card =
      ∑ a ∈ jointEnds X D s t, ∑ b ∈ shell (hubs X D) a D, insidePrice X D s t b a := by
    rw [paidJoints,← flags_card,sum_links_right]
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    obtain ⟨_,_,_,J⟩ := P.joint_at ha (shell_sub hb) ((dist_comm _ _).trans (mem_shell.mp hb).2)
    exact (if_neg (J.no_front P)).symm
  rw [h]
  have hi : (∑ a ∈ jointEnds X D s t, insideSlack X D s t a) ≤ hubRemainder X D s t :=
    sum_le_sum_of_subset (show jointEnds X D s t ⊆ hubs X D from heavy_sub)
  apply le_trans _ (Nat.add_le_add_left hi _)
  rw [← sum_add_distrib,← show (∑ _a ∈ jointEnds X D s t, 2) = 2*(jointEnds X D s t).card by
    rw [sum_const,smul_eq_mul,mul_comm]]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨_,_,_,_,J⟩ := P.claim_joint ha
  have hh : (shell (hubs X D) a D).card = 2 := by simp [J.hub_shell,J.ne]
  unfold insideSlack
  omega

lemma joint_pay (e : ℝ) : (paidJoints X D s t).card ≤ (otherSavings X D s t e).card := by
  apply relation_bound (fun o z => z ∈ singleEnd X D s ∧ FanSeat X D s t o.1 o.2 z)
  · rintro ⟨b,a⟩ h
    obtain ⟨hm,z,hz,F⟩ := mem_filter.mp h
    obtain ⟨hb,ha,hba⟩ := mem_links.mp hm
    obtain ⟨_,_,_,J⟩ := P.joint_at ha hb hba
    have hh := J.positive P hz F e
    exact ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr ⟨single_last hz,hh.1⟩,hh.2⟩,hz,F⟩
  rintro ⟨b,a⟩ h ⟨i,j⟩ _ z _ ⟨hz,F⟩ ⟨_,K⟩
  obtain ⟨hb,ha,hba⟩ := mem_links.mp (mem_filter.mp h).1
  obtain ⟨_,_,_,J⟩ := P.joint_at ha hb hba
  obtain ⟨he,hf⟩ := J.only P hz F K
  exact Prod.ext hf he

lemma both_savings (e : ℝ) :
    2*(starExceptions X D s l).card + 2*(jointEnds X D s t).card ≤
      layerRemainder X D s t e + hubRemainder X D s t := by
  have h₁ := sum_le_sum (fun w hw => bare_save (X:=X) (D:=D) (s:=s) (t:=t) (w:=w) hw e)
  rw [sum_const,smul_eq_mul,mul_comm] at h₁
  have h₂ : (otherSavings X D s t e).card ≤
      ∑ z ∈ lastLayer X D s \ bareLayer X D s t, layerSlack X D s t e z :=
    sum_lower _ (filter_subset _ _) (fun _ hz => (mem_filter.mp hz).2)
  have h₃ := sum_sdiff (f:=layerSlack X D s t e) (bare_sub (X:=X) (D:=D) (s:=s) (t:=t))
  have := P.joint_pay e
  have := P.joint_prices
  have := P.star_bound
  unfold layerRemainder
  omega

end ForestPattern
end

-- EightEnds
section
namespace ForestPattern
variable (P : ForestPattern X D s t l α β)
include P

lemma need_joint :
    2+2*(zeroT X X D s t).card + (oneT X X D s t).card +
      lostMiddle X D s t + (starExceptions X D s l).card + (jointEnds X D s t).card ≤
        (claims X D s t).card := by
  have h := P.improved P.parts (show (1:ℝ)^2=1 by norm_num)
  rw [P.no_dual,card_empty] at h
  have := P.both_savings 1
  omega

lemma need_two :
    2*(zeroT X X D s t).card + (oneT X X D s t).card +
      lostMiddle X D s t + (starExceptions X D s l).card = 2 := by
  have := P.need_joint
  have := P.joint_count
  have := P.four
  have := P.nine
  have := P.short_need'
  by_cases k : (oneT X X D s t).card < 2
  · have h := Nat.choose_eq_zero_of_lt k
    omega
  omega

lemma eight : 8 ≤ (claimEnds X D s t).card := by
  have := P.need_two
  have := P.need_joint
  have := P.joint_count
  have := P.four
  omega

lemma small_loss : (boundaryPts X X D s t).card < distMult (boundaryPts X X D s t) l + 4 := by
  have := P.need_two
  have := P.four
  have := P.short_need
  by_cases h : (oneT X X D s t).card < 2
  · have := Nat.choose_eq_zero_of_lt h
    omega
  have k : (oneT X X D s t).card = 2 := by omega
  have h' : (oneT X X D s t).card.choose 2 = 1 := by rw [k];decide
  omega

lemma upper_chord : fanChord D α ≤ 0.393*D := by
  have h := P.limit P.eight
  norm_num at h
  have k : α ≤ 0.393 := by linarith only [h,pi_lt_d20]
  linarith only [P.chord_width,mul_le_mul_of_nonneg_left k P.pos.le]

lemma very_high : 0.96*D < s := by
  by_contra! hn
  have hd := P.pos
  have hp := (sq_le_sq₀ P.positive.le (by positivity)).mpr hn
  have h₁ : 0.28*D ≤ √(D^2-s^2) := by
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ P.positive.le P.pos.le).mpr P.gap.le))]
    linarith only [hp]
  obtain ⟨a,u,v,b,c,z,w,F⟩ := P.both
  have hu : dist u v ≤ D*β := by
    rw [← P.centerAngle _ F.marked]
    exact F.toFanEnds.chord
  have hb : dist a b ≤ 0.393*D := by
    rw [F.L.ends.chord_eq,P.endAngle _ F.left_end]
    exact P.upper_chord
  have h₂ : 0.099*D ≤ D*β := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [hp,F.toFanEnds.benefit F.L.ends,
      mul_le_mul hu hb dist_nonneg (dist_nonneg.trans hu),sq_nonneg D]
  have h₃ := P.limited P.eight P.four
  norm_num at h₃
  linarith only [h₁,h₂,h₃,P.fan_lb,P.chord_width,mul_lt_mul_of_pos_right pi_lt_d20 hd,hd]

end ForestPattern
end

-- EndNarrow
section
namespace ForestPattern
variable (P : ForestPattern X D s t l α β)
include P

lemma steep : 1.6*D*l < s^2-t^2 := by
  obtain ⟨hf,p,q,g,R,_,_⟩ := P.profile
  have hd := P.pos
  have hs := P.positive
  have hh := (sq_le_sq₀ hf.le (by positivity)).mpr P.upper_chord
  have he := (sq_lt_sq₀ (by positivity) hs.le).mpr P.very_high
  have hp : 0.98*D ≤ p := by
    apply (sq_le_sq₀ (by positivity) R.hp).mp
    linarith only [hh,R.outer,sq_pos_of_pos hd]
  have hq : 0.938*D ≤ q := by
    apply (sq_le_sq₀ (by positivity) R.hq).mp
    linarith only [hh,R.inner,he,sq_pos_of_pos hd]
  have hm := P.limit_pair P.eight P.four
  norm_num at hm
  have hi : 2*α*(α+β) ≤ 0.31 := by
    linarith only [mul_le_mul_of_nonneg_left
      (show 4*(α+β) ≤ 3.142-4*α by linarith only [hm,pi_lt_d20]) P.left.1.le,
      sq_nonneg (4*α-1.571)]
  have hk : 1.6*D < p+q-0.31*D := by linarith only [hp,hq,hd]
  linarith only [P.ratio_estimate R hi,R.outer,R.inner,mul_lt_mul_of_pos_right hk R.diff,
    mul_le_mul_of_nonneg_left (P.offset R).2 hd.le]

lemma side_t (F : FixedCorner X D s a b c z) (ha : a ∈ claimEnds X D s t)
    (hx : x ∈ rest X D) (hzx : dist z x = l) : dist x b ≤ t := by
  apply P.cap_t (rest_sub hx) F.xb
  apply (P.rest_limit hx F.xb).lt_of_ne
  intro hxb
  have hc : dist x c ≤ t := by
    apply P.cap_t (rest_sub hx) F.xc
    apply (P.rest_limit hx F.xc).lt_of_ne
    intro hxc
    exact ne_of_length hzx P.M.pos (P.long_unique P.strong_ratio F.xb F.xc F.xz (rest_sub hx)
      F.ne F.zb F.zc hxb hxc)
  have hc' : dist b c ≤ 0.393*D := by
    rw [F.ends.chord_eq,P.endAngle _ ha]
    exact P.upper_chord
  have h := along_eq z x b
  have k := along_eq z x c
  have h₁ := coords_dist z x c b
  rw [hzx,F.zb,hxb] at h
  rw [hzx,F.zc] at k
  rw [hzx,dist_comm c b] at h₁
  have hu : along z x c-along z x b ≤ l*dist b c := by
    apply le_of_sq_le_sq _ (mul_nonneg P.M.pos.le dist_nonneg)
    rw [mul_pow]
    linarith only [h₁,sq_nonneg (turn z x c-turn z x b)]
  linarith only [h,k,sq_cap hc,hu,mul_le_mul_of_nonneg_left hc' P.M.pos.le,P.steep,
    mul_pos P.pos P.M.pos]

lemma end_unused (F : FixedCorner X D s a b c z) (ha : a ∈ claimEnds X D s t)
    (hx : x ∈ rest X D) (hzx : dist z x = l) : x ∈ unused X D s := by
  refine mem_sdiff.mpr ⟨hx,fun h => ?_⟩
  obtain ⟨_,hv⟩ := mem_rim.mp h
  obtain ⟨u,hu,hxu⟩ := active_support hv
  have hux := active_sub hu
  have hb := P.side_t F ha hx hzx
  have hc := P.side_t F.swap ha hx hzx
  have hu' : dist z u ≤ t := by
    apply P.cap_t F.xz hux
    apply (P.rest_limit F.hz hux).lt_of_ne
    intro hzu
    have hk : ({b,c} : Finset Pt) = shell X z s := by
      apply eq_of_subset_of_card_le (insert_subset (mem_shell.mpr ⟨F.xb,F.zb⟩)
        (singleton_subset_iff.mpr (mem_shell.mpr ⟨F.xc,F.zc⟩)))
      simp [F.support_size,F.ne]
    have h' : u ∈ ({b,c} : Finset Pt) := hk.symm ▸ mem_shell.mpr ⟨hux,hzu⟩
    simp only [mem_insert,mem_singleton] at h'
    rcases h' with rfl|rfl <;> linarith only [hxu,hb,hc,P.lt]
  have hq := cross_product_lower hzx F.zb hxu hu' hb
  linarith only [hq,mul_le_mul_of_nonneg_left (P.bound _ F.xb _ hux) P.M.pos.le,P.steep,
    mul_pos P.pos P.M.pos]

end ForestPattern
end

-- EndSteep
section
lemma steep_narrow {h A B Y Z : ℝ} (hd : 0 < D) (hl : 0 < l) (hr : 0 < r)
    (hh : 0.28*D < h) (ha : A^2 ≤ r^2*D^2) (hb : 4*B^2 = r^2*h^2)
    (hy : Y^2 + Z^2 = r^2*l^2)
    (he : 0.8*D*l*r^2 ≤ A*Y+B*Z) (hf : 0.8*D*l*r^2 ≤ A*Y-B*Z) :
    0 < A*Y ∧ 4*Z^2 < r^2*l^2 := by
  have hp : 0 < D*l*r^2 := by positivity
  have hm : 0 < A*Y := by linarith only [hp,he,hf]
  refine ⟨hm,?_⟩
  by_contra! hn
  have hx : A*Y ≤ 0.869*D*l*r^2 := by
    apply (sq_le_sq₀ hm.le (by positivity)).mp
    rw [mul_pow]
    have k := mul_le_mul ha (show Y^2 ≤ 0.75*(r^2*l^2) by linarith only [hy,hn])
      (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith only [k,sq_pos_of_pos hp]
  have hz : 0.07*D*l*r^2 ≤ |B*Z| := by
    apply (sq_le_sq₀ (by positivity) (abs_nonneg _)).mp
    rw [sq_abs,mul_pow B]
    have hk : 4*(0.14*r*D)^2 ≤ 4*B^2 := by
      linarith only [hb,mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (by positivity) (show 0 ≤ h by linarith only [hd,hh])).mpr hh.le) (sq_nonneg r)]
    linarith only [mul_le_mul hk hn (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _))]
  rcases le_total 0 (B*Z) with hk|hk
  · rw [abs_of_nonneg hk] at hz
    linarith only [he,hf,hx,hz,hp]
  rw [abs_of_nonpos hk] at hz
  linarith only [he,hf,hx,hz,hp]

lemma steep_short {A Y Z U V L : ℝ} (hl : 0 < L)
    (hy : Y^2+Z^2 = L) (hu : U^2+V^2 = L) (h₁ : 0 < A*Y ∧ 4*Z^2 < L)
    (h₂ : 0 < A*U ∧ 4*V^2 < L) : L < 2*(Y*U+Z*V) := by
  have h : 0 < Y*U := pos_of_mul_pos_right (show 0 < A^2*(Y*U) by
    linarith only [mul_pos h₁.1 h₂.1]) (sq_nonneg _)
  have k : 3*L/4 < Y*U := by
    apply (sq_lt_sq₀ (by positivity) h.le).mp
    rw [mul_pow]
    have hk : 3*L/4 < Y^2 := by linarith only [hy,h₁.2]
    have hj : 3*L/4 < U^2 := by linarith only [hu,h₂.2]
    rw [sq (3*L/4)]
    exact mul_lt_mul hk hj.le (by positivity) (by linarith only [hl,hk])
  linarith only [k,h₁.2,h₂.2,sq_nonneg (Z+V)]

namespace ForestPattern
variable (P : ForestPattern X D s t l α β)
include P

lemma end_axis (F : FixedCorner X D s a b c z) (ha : a ∈ claimEnds X D s t)
    (hx : x ∈ rest X D) (hzx : dist z x = l) :
    0 < along z a b*along z a x ∧ 4*turn z a x^2 < dist z a^2*l^2 := by
  have h₁ := P.side_t F ha hx hzx
  have h₂ := P.side_t F.swap ha hx hzx
  have h₃ := along_eq z x b
  have h₄ := along_eq z x c
  rw [hzx,F.zb] at h₃
  rw [hzx,F.zc] at h₄
  have h₅ : 0.8*D*l ≤ along z b x := by
    rw [along_commute]
    linarith only [P.steep,sq_nonneg l,h₃,sq_cap h₁]
  have h₆ : 0.8*D*l ≤ along z c x := by
    rw [along_commute]
    linarith only [P.steep,sq_nonneg l,h₄,sq_cap h₂]
  have hc := coords z a b
  rw [F.zb] at hc
  have hh : 0.28*D < dist b c := by
    rw [F.ends.chord_eq,P.endAngle a ha]
    exact P.fan_lb
  have hk := coords z a x
  rw [hzx] at hk
  refine steep_narrow P.pos P.M.pos (dist_pos.mpr F.az.symm) hh ?_
    (symmetric_chord F.ne F.az.symm F.zb F.zc F.ab F.ac) hk ?_ ?_
  · linarith only [hc,sq_nonneg (turn z a b),mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ P.positive.le P.pos.le).mpr P.gap.le) (sq_nonneg (dist z a))]
  · linarith only [coord_dot z a b x,mul_le_mul_of_nonneg_right h₅ (sq_nonneg (dist z a))]
  obtain ⟨he,hf⟩ := diam_side F.ne F.az.symm F.zb F.zc F.ab F.ac
  rw [he,hf]
  linarith only [coord_dot z a c x,mul_le_mul_of_nonneg_right h₆ (sq_nonneg (dist z a))]

end ForestPattern
end

-- HighThree
section
namespace ForestPattern
variable (P : ForestPattern X D s t l α β)
include P

lemma end_one (F : FixedCorner X D s a b c z) (ha : a ∈ claimEnds X D s t) :
    (shell (boundaryPts X X D s t) z l).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hzx⟩ := mem_shell.mp hx
  obtain ⟨hy,hzy⟩ := mem_shell.mp hy
  have hk := coords z a x
  have hj := coords z a y
  rw [hzx] at hk
  rw [hzy] at hj
  have hd := sq_pos_of_pos (dist_pos.mpr F.az.symm)
  have hh := steep_short (mul_pos hd (sq_pos_of_pos P.M.pos)) hk hj
    (P.end_axis F ha (boundary_sub hx) hzx) (P.end_axis F ha (boundary_sub hy) hzy)
  rw [coord_dot] at hh
  have ha' := along_eq z x y
  rw [hzx,hzy] at ha'
  by_contra hn
  have h := (sq_le_sq₀ P.M.pos.le dist_nonneg).mpr
    (P.M.le (rest_sub (boundary_sub hx)) (rest_sub (boundary_sub hy)) hn)
  have h' : l^2 < 2*along z x y := lt_of_mul_lt_mul_left
    (show dist z a^2*l^2 < dist z a^2*(2*along z x y) by linarith only [hh]) hd.le
  linarith only [ha',h,h']

lemma few_ends : (claimEnds X D s t).card + 2*distMult (boundaryPts X X D s t) l ≤
    2*(boundaryPts X X D s t).card := by
  let V := boundaryPts X X D s t
  let W := V.filter (fun z => (shell V z l).card ≤ 1)
  have h₁ : (claimEnds X D s t).card ≤ W.card := by
    apply relation_bound (fun a z => ∃ b c, FixedCorner X D s a b c z)
    · intro a ha
      obtain ⟨_,_,_,_,z,_,F⟩ := P.at_end ha
      exact ⟨z,mem_filter.mpr ⟨mem_union_left _ F.L.wz,P.end_one F.L ha⟩,_,_,F.L⟩
    rintro _ _ _ _ _ _ ⟨_,_,F⟩ ⟨_,_,K⟩
    exact F.same_hub K
  have h₂ : W.card + betweenCount V V l ≤ 2*V.card := by
    rw [show W = V.filter (fun z => (shell V z l).card ≤ 1) from rfl,
      card_filter,betweenCount,← sum_add_distrib,
      ← show (∑ _a ∈ V, 2) = 2*V.card by rw [sum_const,smul_eq_mul,mul_comm]]
    apply sum_le_sum
    intro z hz
    have h : (shell V z l).card ≤ 2 := P.boundary_two hz
    split <;> omega
  rw [between_self _ P.M.pos] at h₂
  exact le_trans (Nat.add_le_add_right h₁ _) h₂

lemma impossible : False := by
  have := P.few_ends
  have := P.small_loss
  have := P.eight
  omega

end ForestPattern

theorem HighThird.few_components (G : HighThird X D s t) : components X D ≤ 2 := by
  by_contra! h
  obtain ⟨l,M⟩ := G.minimal
  have H : HighSmall X D s t l := ⟨G.field h,M⟩
  obtain ⟨_,_,P⟩ := H.forest_pattern h
  exact P.impossible
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- TwoBlues
section
lemma inner_am {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : Pt) :
    2*a*b*inner ℝ u v ≤ a^2*‖u‖^2+b^2*‖v‖^2 := by
  have h := (le_abs_self _).trans (abs_real_inner_le_norm u v)
  linarith only [sq_nonneg (a*‖u‖-b*‖v‖),mul_le_mul_of_nonneg_left h (mul_nonneg ha hb)]

lemma two_blue_bound (hl : 0 < l) (ht : 0 < t)
    (hu : ‖u‖ = l) (hv : ‖v‖ = l) (hp : ‖p‖ ≤ t) (hq : ‖q‖ ≤ t)
    (ha : √3*l ≤ ‖u-v‖) (hb : ‖p-q‖ ≤ t) :
    inner ℝ u p + inner ℝ v q ≤ √3*t*l := by
  have h₁ := inner_am (a:=√3*t) (b:=l) (by positivity) hl.le (u+v) (p+q)
  have h₂ := inner_am (a:=t) (b:=√3*l) ht.le (by positivity) (u-v) (p-q)
  rw [inner_add_left,inner_add_right,inner_add_right,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at h₁
  rw [inner_sub_left,inner_sub_right,inner_sub_right,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at h₂
  have h₃ : ‖u+v‖^2+‖u-v‖^2 = 4*l^2 := by
    rw [norm_add_sq_real,norm_sub_sq_real,hu,hv]
    ring
  have h₄ : ‖p+q‖^2+‖p-q‖^2 ≤ 4*t^2 := by
    rw [norm_add_sq_real,norm_sub_sq_real]
    linarith only [(sq_le_sq₀ (norm_nonneg _) ht.le).mpr hp,(sq_le_sq₀ (norm_nonneg _) ht.le).mpr hq]
  have h₅ := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr ha
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at h₅
  apply le_of_mul_le_mul_left _ (show 0 < √3*t*l by positivity)
  rw [← sq,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith only [h₁,h₂,congrArg (fun v => t^2*v) h₃,
    mul_le_mul_of_nonneg_left h₄ (sq_nonneg l),mul_le_mul_of_nonneg_left h₅ (sq_nonneg t),
    mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) ht.le).mpr hb) (sq_nonneg l)]

lemma BlueContact.outward (F : BlueContact X D s t l x w p) :
    √3*t*l < 2 * inner ℝ (w-x) (x-p) := by
  rw [← neg_sub p x,inner_neg_right,← along]
  have h := along_eq x w p
  rw [F.xw,F.wp] at h
  linarith only [h,F.margin,sq_cap F.upper]

lemma BlueContact.unique_of_close (F : BlueContact X D s t l x w p)
    (K : BlueContact X D s t l x z q) (hh : dist p q ≤ t) : w = z := by
  by_contra hn
  have hwq := F.cap_t F.wx K.hp ((F.rest_limit (rim_sub F.hw) K.hp).lt_of_ne
    (fun he => hn (F.distinct F.hx F.wx K.wx K.hp F.xw K.xw he K.wp)))
  have hzp := F.cap_t K.wx F.hp ((F.rest_limit (rim_sub K.hw) F.hp).lt_of_ne
    (fun he => hn (F.distinct F.hx F.wx K.wx F.hp F.xw K.xw F.wp he)))
  have h : √3*l ≤ dist w z := by
    apply le_of_mul_le_mul_right _ F.tpos
    linarith only [F.margin,cross_product_lower rfl F.wp K.wp hwq hzp,
      mul_le_mul_of_nonneg_left hh (dist_nonneg (x:=w) (y:=z)),sq_nonneg l]
  have hk := two_blue_bound (u:=w-x) (v:=z-x) (p:=x-p) (q:=x-q) F.M.pos F.tpos
    (by rw [← dist_eq_norm,dist_comm,F.xw]) (by rw [← dist_eq_norm,dist_comm,K.xw])
    (by rw [← dist_eq_norm];exact F.upper) (by rw [← dist_eq_norm];exact K.upper)
    (by rw [sub_sub_sub_cancel_right,← dist_eq_norm];exact h)
    (by rw [sub_sub_sub_cancel_left,← dist_eq_norm,dist_comm];exact hh)
  linarith only [F.outward,K.outward,hk]
end

-- ContactCap
section
lemma BlueContact.point_angle (F : BlueContact X D s t l x w p)
    (hy : y ∈ unused X D s) (hxy : dist x y = l) :
    |bearing x p y| < 2*π/3 := by
  have h := F.height_bound hy hxy
  have h₁ := bearing_cos x p y
  rw [hxy,along,← neg_sub x p,← out_scale F.len,inner_neg_left,real_inner_smul_left] at h₁
  by_contra! hh
  have h₂ := cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (abs_le.mpr (bearing_range x p y)) hh
  rw [cos_abs,show 2*π/3=π-π/3 by ring,cos_pi_sub,cos_pi_div_three] at h₂
  linarith only [h₁,mul_le_mul_of_nonneg_left h F.len.le,
    mul_le_mul_of_nonneg_right h₂ (mul_pos F.len F.M.pos).le,mul_pos F.len F.M.pos]

lemma BlueContact.four (F : BlueContact X D s t l x w p) :
    (shell (unused X D s) x l).card ≤ 4 := by
  by_contra! hh
  obtain ⟨y,hy,z,hz,h⟩ := packed_span F.M (card_pos.mp
    (show 0 < (shell (unused X D s) x l).card by omega)) (dist_pos.mp F.len) (shell_mono unused_subset)
  have h' : 5 ≤ ((shell (unused X D s) x l).card:ℝ) := by exact_mod_cast hh
  have h₁ := abs_lt.mp (F.point_angle (shell_sub hy) (mem_shell.mp hy).2)
  have h₂ := abs_lt.mp (F.point_angle (shell_sub hz) (mem_shell.mp hz).2)
  linarith only [h,h₁.1,h₂.2,mul_le_mul_of_nonneg_right h' (show 0 ≤ π/3 by positivity)]

lemma strict_normals (hn : ‖u‖ = 1) (hm : ‖v‖ = 1)
    (hc : |inner ℝ u v| ≤ 0.7) (hw : ‖w‖ = l) (hl : 0 < l)
    (h₁ : inner ℝ u w ≤ l/4) (h₂ : inner ℝ v w ≤ l/4) :
    inner ℝ (u+v) w < 0 := by
  rw [inner_add_left]
  by_contra! h
  have ha : |inner ℝ u w| ≤ l/4 := abs_le.mpr ⟨by linarith only [h,h₂],h₁⟩
  have hb : |inner ℝ v w| ≤ l/4 := abs_le.mpr ⟨by linarith only [h,h₁],h₂⟩
  have hk := plane_gram u v w
  rw [hn,hm,hw] at hk
  have h₃ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hc
  have h₄ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr ha
  have h₅ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hb
  rw [sq_abs] at h₃ h₄ h₅
  have h₆ := mul_le_mul (mul_le_mul hc ha (abs_nonneg _) (by norm_num)) hb
    (abs_nonneg _) (by positivity)
  rw [← abs_mul,← abs_mul] at h₆
  linarith only [hk,h₄,h₅,mul_le_mul_of_nonneg_left h₃ (sq_nonneg l),
    (abs_le.mp h₆).1,sq_pos_of_pos hl]

lemma BlueContact.three (F : BlueContact X D s t l x w p)
    (K : BlueContact X D s t l x z q) (hn : w ≠ z) :
    (shell (unused X D s) x l).card ≤ 3 := by
  let v := outVector x p + outVector x q
  have h (y) (hy : y ∈ shell (unused X D s) x l) : 0 < along x (-v+x) y := by
    obtain ⟨hy,hxy⟩ := mem_shell.mp hy
    have ha := F.angle K hn
    rw [along,add_sub_cancel_right,inner_neg_left,neg_pos]
    exact strict_normals F.norm K.norm (by rw [abs_of_nonneg ha.1];exact ha.2)
      (by rw [← dist_eq_norm,dist_comm,hxy]) F.M.pos (F.height_bound hy hxy) (K.height_bound hy hxy)
  by_cases he : (shell (unused X D s) x l).Nonempty
  · apply F.M.half (shell_mono unused_subset) _ h
    obtain ⟨y,hy⟩ := he
    intro he
    have k := h y hy
    rw [← he] at k
    simp [along] at k
  simp [not_nonempty_iff_eq_empty.mp he]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- ContactCredit
section
namespace StrongField
variable (G : StrongField X D s t l)
include G

lemma unit_cost (hx : x ∈ unused X D s) (red : Bool) :
    (shell (unused X D s) x l).card + 2*tariff X D s t l red x ≤ 7 ∧
    ((shell (rim X D s) x l).card ≤ 1 → red = false →
      (shell (unused X D s) x l).card + 2*tariff X D s t l red x ≤ 6) := by
  unfold tariff
  split
  · rename_i h
    obtain ⟨_,p,hp,hxp⟩ := mem_active.mp h.2
    have hh : (shell (unused X D s) x l).card ≤ 3 :=
      G.M.contact_three unused_subset (ne_of_length hxp G.tpos)
        (fun _ hy => (dist_comm _ _).trans_le ((G.unused_le hy hp).trans_eq hxp.symm))
    exact ⟨by omega,fun _ h' => by simp [h'] at h⟩
  by_cases hh : 1 < (shell (rim X D s) x l).card
  · obtain ⟨w,hw,z,hz,hn⟩ := one_lt_card.mp hh
    obtain ⟨_,F⟩ := G.blue hx hw
    obtain ⟨_,K⟩ := G.blue hx hz
    have := F.three K hn
    have := G.blue_two hx
    omega
  by_cases h : (shell (rim X D s) x l).Nonempty
  · obtain ⟨w,hw⟩ := h
    obtain ⟨_,F⟩ := G.blue hx hw
    have := F.four
    omega
  have := (card_le_card (shell_mono (x:=x) (l:=l) (unused_subset (D:=D) (s:=s)))).trans (G.M.six x)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  omega

lemma contact_credit (red : Bool) (ha : A ⊆ unused X D s)
    (he : ∀ x ∈ unused X D s, x ∉ A → (shell (rim X D s) x l).card ≤ 1 ∧ red = false) :
    2*(distMult (unused X D s) l + ∑ x ∈ unused X D s, tariff X D s t l red x) ≤
      6*(unused X D s).card + A.card := by
  let U := unused X D s
  have h (x) (hx : x ∈ U) :
      (shell U x l).card + 2 * tariff X D s t l red x ≤ 6 + if x ∈ A then 1 else 0 := by
    split
    · exact (G.unit_cost hx red).1
    rename_i hn
    exact (G.unit_cost hx red).2 (he x hx hn).1 (he x hx hn).2
  have hh := sum_le_sum h
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_flag ha,sum_const,smul_eq_mul,
    ← show betweenCount U U l = ∑ x ∈ U, (shell U x l).card from rfl,
    between_self _ G.M.pos,← mul_add,mul_comm (U.card)] at hh
  exact hh

lemma red_nine (hm : (unused X D s).card ≤ 9) :
    distMult (unused X D s) l + ∑ x ∈ unused X D s, tariff X D s t l true x ≤
      3*(unused X D s).card + 4 := by
  have := G.contact_credit true (Subset.refl _) (fun _ hx hn => (hn hx).elim)
  omega

lemma blue_five (hm : (zeroT X X D s t).card ≤ 5)
    (hs : ∀ x ∈ unused X D s, x ∈ active X t → (shell (rim X D s) x l).card ≤ 1) :
    distMult (unused X D s) l + ∑ x ∈ unused X D s, tariff X D s t l false x ≤
      3*(unused X D s).card + 2 := by
  have := G.contact_credit false (A:=zeroT X X D s t) (filter_subset _ _) (fun x hx hn =>
    ⟨hs x hx (Classical.byContradiction fun h => hn ((zero_iff hx).mpr h)),rfl⟩)
  omega

end StrongField
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- NineFixed
section
lemma FixedCorner.narrow_radial (F : FixedCorner X D s a b c z)
    (hs : 0.935*D ≤ s) (hw : widthD X D a ≤ 0.35*D) :
    dist a z ≤ 1.02*(D-s) := by
  have h₁ := corner_sq F.ne F.az F.ab F.ac F.zb F.zc
  have h₂ : (1.961*s)^2 ≤ 4*s^2-dist b c^2 := by
    have hd := F.pos
    linarith only [(sq_le_sq₀ (by positivity) F.positive.le).mpr hs,sq_cap (F.ends.chord.trans hw),
      sq_nonneg D]
  have h₃ : 1.961*s*dist a z ≤ D^2-s^2-dist a z^2 := by
    apply (sq_le_sq₀ (mul_nonneg (mul_nonneg (by norm_num) F.positive.le) dist_nonneg)
      (sub_nonneg.mpr F.gap_sq.le)).mp
    rw [mul_pow,h₁]
    exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < 1.961*s by linarith only [F.positive])
  linarith only [h₃,(sq_lt_sq₀ (sub_pos.mpr F.gap).le dist_nonneg).mpr F.radial,
    mul_pos F.positive (sub_pos.mpr F.gap)]

lemma Top.nine_fixed (T : Top X D s) (hn : 9 ≤ (fixedHubs X D s).card) :
    ∃ a b c z, FixedCorner X D s a b c z ∧ widthD X D a ≤ 0.35*D := by
  obtain ⟨a,ha,hmin⟩ := exists_min_image (fixedHubs X D s) (widthD X D)
    (card_pos.mp (by omega))
  obtain ⟨_,b,c,z,F⟩ := mem_filter.mp ha
  refine ⟨a,b,c,z,F,?_⟩
  have hh := (sum_le_sum hmin).trans (sum_le_sum_of_subset_of_nonneg fixed_sub
    (f:=widthD X D) (fun x _ _ => widthD_nonneg x T.pos))
  rw [sum_const,nsmul_eq_mul] at hh
  have h : (9:ℝ) ≤ (fixedHubs X D s).card := by exact_mod_cast hn
  have hi : 0 ≤ 2*(components X D:ℝ)*√(D^2-s^2) := by positivity
  linarith only [T.span,hh,mul_le_mul_of_nonneg_right h (widthD_nonneg (X:=X) a T.pos),hi,
    mul_lt_mul_of_pos_right Real.pi_lt_d20 T.pos,T.pos]

lemma HighSmall.large_layer (G : HighSmall X D s t l)
    (hm : 10 ≤ (unused X D s).card) (hs : 0.935*D ≤ s)
    (h : 7*(D^2-s^2) < 12*(s^2-t^2)) : l ≤ 1.02*(D-s) := by
  have he : (1:ℝ)^2=1 := by norm_num
  have hn : 9 ≤ (fixedHubs X D s).card := by
    have := G.refined_s he
    have := G.pair_cost h he
    have := G.many
    have := G.isolated_bound
    have := G.few_components
    omega
  obtain ⟨_,_,_,_,F,hw⟩ := G.nine_fixed hn
  exact (G.M.le F.xa F.xz F.az).trans (F.narrow_radial hs hw)
end

-- CountSpan
section
lemma span_narrow {c : ℝ} (hD : 0 < D) (hs : 0.935*D ≤ s) (hg : s < D)
    (hc : 0 ≤ c) (h : c*√(D^2-s^2) ≤ π*D) :
    1.935*c^2*(D-s) ≤ 3.142^2*D := by
  have hp : 0 < s := by linarith only [hs,hD]
  have he : 0 ≤ D^2-s^2 := sub_nonneg.mpr ((sq_le_sq₀ hp.le hD.le).mpr hg.le)
  have hk : c^2*(D^2-s^2) ≤ 3.142^2*D^2 := by
    have hπ : π ≤ 3.142 := by linarith only [Real.pi_lt_d20]
    have h₂ := (sq_le_sq₀ (mul_nonneg hc (Real.sqrt_nonneg _)) (by positivity)).mpr
      (h.trans (mul_le_mul_of_nonneg_right hπ hD.le))
    rw [mul_pow,Real.sq_sqrt he,mul_pow] at h₂
    exact h₂
  apply le_of_mul_le_mul_left _ hD
  linarith only [hk,mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hg.le))]

lemma high_ten {m : ℝ} (hm : 10 ≤ m) (hg : s < D)
    (h : 1.935*(0.707*m+2)^2*(D-s) ≤ 3.142^2*D) :
    D + (m-2)*(1.02*(D-s)) < 1.732*(s-1.02*(D-s)) := by
  have k : 3.142^2*(1.732+(m-2+1.732)*1.02) < 0.732*1.935*(0.707*m+2)^2 := by
    linarith only [sq_nonneg (m-10),hm]
  linarith only [mul_lt_mul_of_pos_right k (sub_pos.mpr hg),h]

lemma rough_ten {m : ℝ} (hm : 10 ≤ m) (hg : s < D)
    (h : 1.866*(0.707*m+1.293)^2*(D-s) ≤ 3.142^2*D) :
    D + (m-2)*(0.77*(D-s)) < 1.732*(s-0.77*(D-s)) := by
  have k : 3.142^2*(1.732+(m-2+1.732)*0.77) < 0.732*1.866*(0.707*m+1.293)^2 := by
    linarith only [sq_nonneg (m-10),hm]
  linarith only [mul_lt_mul_of_pos_right k (sub_pos.mpr hg),h]

namespace StrongField
variable (G : StrongField X D s t l)
include G

lemma broad_ten (hm : 10 ≤ (unused X D s).card) :
    D + (((unused X D s).card:ℝ)-2)*l < 1.732*min t (s-l) := by
  have hm' : (10:ℝ) ≤ (unused X D s).card := by exact_mod_cast hm
  have hh : 0 ≤ ((unused X D s).card:ℝ)-2 := by linarith only [hm']
  have hj : (1:ℝ) ≤ components X D := by exact_mod_cast G.positive_components
  by_cases h : 7*(D^2-s^2) < 12*(s^2-t^2)
  · have h' : (unused X D s).card + 1 ≤ distMult (hubs X D) D + components X D := by
      have := G.few_unused h
      omega
    have h₁ : ((unused X D s).card:ℝ) + 1 ≤ (distMult (hubs X D) D:ℝ) + components X D :=
      by exact_mod_cast h'
    have k : 0.707*((unused X D s).card:ℝ)+2 ≤
        2*(components X D:ℝ)+0.707*(distMult (hubs X D) D : ℝ) := by linarith only [h₁,hj]
    have hk := (mul_le_mul_of_nonneg_right k (sqrt_nonneg _)).trans G.diam_spread
    have hn : 0.935*D ≤ s := by
      have h₂ := span_scaled G.pos G.lower G.gap (by positivity) hk
      have h₃ : 9.07^2 ≤ (0.707*((unused X D s).card:ℝ)+2)^2 :=
        (sq_le_sq₀ (by norm_num) (by positivity)).mpr (by linarith only [hm'])
      linarith only [h₂,mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr G.gap.le),G.pos]
    have hl := G.large_layer hm hn h
    have hw : s-1.02*(D-s) ≤ min t (s-l) :=
      le_min (by linarith only [G.height,G.gap]) (by linarith only [hl])
    linarith only [high_ten hm' G.gap (span_narrow G.pos hn G.gap (by positivity) hk),
      hw,mul_le_mul_of_nonneg_left hl hh]
  have h' : (unused X D s).card + 1 ≤ distMult (hubs X D) D + 2*components X D := by
    have := G.unused_rough
    omega
  have h₁ : ((unused X D s).card:ℝ) + 1 ≤ (distMult (hubs X D) D:ℝ) + 2*components X D :=
    by exact_mod_cast h'
  have k : 0.707*((unused X D s).card:ℝ)+1.293 ≤
      2*(components X D:ℝ)+0.707*(distMult (hubs X D) D : ℝ) := by linarith only [h₁,hj]
  have hk := (mul_le_mul_of_nonneg_right k (sqrt_nonneg _)).trans G.diam_spread
  obtain ⟨hl,hl'⟩ := G.minor (not_lt.mp h)
  have hw : s-0.77*(D-s) ≤ min t (s-l) := le_min hl'.le (by linarith only [hl])
  linarith only [rough_ten hm' G.gap (span_scaled G.pos G.lower G.gap (by positivity) hk),
    hw,mul_le_mul_of_nonneg_left hl.le hh]

end StrongField
end

-- LayerAllowance
section
namespace StrongField
variable (G : StrongField X D s t l)
include G

lemma six_zeros (hz : 6 ≤ (zeroT X X D s t).card)
    (hm : (unused X D s).card ≤ 9) :
    D + (((unused X D s).card:ℝ)-2)*l < 1.732*min t (s-l) := by
  have h : 14 ≤ distMult (hubs X D) D + 3*components X D := by
    have := G.loss_limit
    have := G.terminal_count
    have := card_le_card (show claims X D s t ⊆ hubs X D from filter_subset _ _)
    have := card_le_card (show clashes X X D s t ⊆ terminalDirs X D from clashes_sub)
    have := G.hub_edges
    omega
  have hj : (components X D:ℝ) ≤ 2 := by exact_mod_cast G.few_components
  have h' : (14:ℝ) ≤ distMult (hubs X D) D + 3*(components X D:ℝ) := by exact_mod_cast h
  have k : 9.6 ≤ 2*(components X D:ℝ)+0.707*(distMult (hubs X D) D : ℝ) := by
    linarith only [hj,h']
  have hk := span_scaled G.pos G.lower G.gap (by norm_num : (0:ℝ) ≤ 9.6)
    ((mul_le_mul_of_nonneg_right k (sqrt_nonneg _)).trans G.diam_spread)
  have h₁ : ((unused X D s).card:ℝ) ≤ 9 := by exact_mod_cast hm
  have h₂ : s-7/6*(D-s) ≤ min t (s-l) :=
    le_min (by linarith only [G.height,G.gap]) (by linarith only [G.L.fraction])
  linarith only [h₂,G.pos,hk,G.L.fraction,mul_le_mul_of_nonneg_right h₁ G.M.pos.le]

lemma weight_from_span (h : D + (((unused X D s).card:ℝ)-2)*l < 1.732*min t (s-l))
    (red : Bool) : distMult (unused X D s) l + ∑ x ∈ unused X D s, tariff X D s t l red x ≤
      3*(unused X D s).card := by
  by_contra! he
  obtain ⟨A,ha,hg,hc,h₂⟩ := small_block G.M.pos (fun _ hx => G.tariff_two hx) he
  apply hg.not_ge
  apply G.contact_total ha
  intro x hx y hy
  have h₁ := (hc.width G.M.pos h₂ hx hy).1
  have h₃ : (A.card:ℝ) ≤ (unused X D s).card := by exact_mod_cast card_le_card ha
  linarith only [h,h₁,mul_le_mul_of_nonneg_right h₃ G.M.pos.le]

lemma raw_two (hs : ∀ x ∈ unused X D s, x ∈ active X t → (shell (rim X D s) x l).card ≤ 1) :
    distMult (unused X D s) l + betweenCount (unused X D s) (rim X D s) l ≤
      3*(unused X D s).card + 2 := by
  suffices distMult (unused X D s) l + ∑ x ∈ unused X D s, tariff X D s t l false x ≤
      3*(unused X D s).card + 2 by simpa [tariff,betweenCount] using this
  by_cases h : (zeroT X X D s t).card ≤ 5
  · exact G.blue_five h hs
  apply le_trans _ (Nat.le_add_right _ 2)
  apply G.weight_from_span
  rcases le_or_gt (unused X D s).card 9 with hm|hm
  · exact G.six_zeros (by omega) hm
  exact G.broad_ten hm

lemma red_four :
    distMult (unused X D s) l + betweenCount (zeroT X X D s t) (rim X D s) l ≤
      (unused X D s).card + 2*(zeroT X X D s t).card + 4 := by
  let Z := zeroT X X D s t
  let U := unused X D s
  have hs : Z ⊆ U := filter_subset _ _
  let f := tariff X D s t l true
  have h₁ : ∑ x ∈ Z, f x = betweenCount Z (rim X D s) l := by
    apply sum_congr rfl
    intro x hx
    simp [f,tariff,(zero_iff (hs hx)).mp hx]
  have h₂ : ∑ x ∈ U \ Z, f x = (U \ Z).card * 2 := by
    have h : ∑ x ∈ U \ Z, f x = ∑ _x ∈ U \ Z, 2 := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨hx,hz⟩ := mem_sdiff.mp hx
      have h : x ∈ active X t := Classical.byContradiction fun he => hz ((zero_iff hx).mpr he)
      simp [f,tariff,h]
    simpa using h
  have h : distMult U l + ∑ x ∈ U, f x ≤ 3*U.card + 4 := by
    rcases le_or_gt U.card 9 with hm|hm
    · exact G.red_nine hm
    exact (G.weight_from_span (G.broad_ten hm) true).trans (Nat.le_add_right _ _)
  rw [← sum_sdiff hs,h₁,h₂] at h
  change distMult U l + betweenCount Z (rim X D s) l ≤ U.card + 2*Z.card + 4
  have := card_sdiff_add_card_eq_card hs
  omega

end StrongField
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- PartialTrough
section
lemma MidRay.trough_side (H : MidRay e z a x b) (hu : z ≠ u)
    (ha : rayProj z u x ≤ rayProj z u a) (hb : rayProj z u x ≤ rayProj z u b) :
    dist z u*along z a b < -(dist z b * along z u a) := by
  let y := z + (z-u)
  have he : y-z = -(u-z) := by unfold y;abel
  have hd : dist z y = dist z u := by
    rw [dist_comm z y,dist_comm z u,dist_eq_norm,dist_eq_norm,he,norm_neg]
  have hn := dist_pos.mp (hd.symm ▸ dist_pos.mpr hu : 0 < dist z y)
  have hp (v : Pt) : rayProj z y v = -rayProj z u v := by
    rw [rayProj,rayProj,along,along,he,inner_neg_left,neg_div]
  have hk := (H.peak (u:=y) (by rw [hp,hp];exact neg_le_neg ha)
    (by rw [hp,hp];exact neg_le_neg hb) hn).rev.farther
  rw [rayProj,rayProj,div_lt_div_iff₀ (dist_pos.mpr H.span.ac) (dist_pos.mpr hn),hd,
    along_commute z a y,along,along,he,inner_neg_left] at hk
  unfold along
  linarith only [hk]

lemma StrongField.trough_loss (G : StrongField X D s t l)
    (hr : s-l ≤ r) (ht : r ≤ t) :
    D*(t^2-r^2) < (D-t)*(t^2+D*t-D^2) := by
  have hd := G.pos
  have he : 0 ≤ t-r := sub_nonneg.mpr ht
  have ha : t-r ≤ 0.134*l := by linarith only [G.separation,hr]
  have hb : t+r ≤ 2*D := by linarith only [G.gap,G.lt,ht]
  have hk : t^2-r^2 ≤ 0.268*D*l := by
    linarith only [mul_le_mul_of_nonneg_right hb he,mul_le_mul_of_nonneg_left ha hd.le]
  have h₀ : 1.5*l ≤ D-t := by linarith only [G.separation,G.L.fraction,G.M.pos]
  have h₁ : 0.25*D^2 ≤ t^2+D*t-D^2 := by
    linarith only [mul_le_mul_of_nonneg_left G.lower_t hd.le,
      (sq_le_sq₀ (by positivity) G.tpos.le).mpr G.lower_t,sq_nonneg D]
  linarith only [mul_le_mul_of_nonneg_left hk hd.le,
    mul_le_mul h₀ h₁ (by positivity) (sub_nonneg.mpr (G.lt.trans G.gap).le),
    mul_pos G.M.pos (sq_pos_of_pos hd)]

lemma StrongField.partial_hollow (G : StrongField X D s t l) (H : MidRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hu : u ∈ X)
    (hza : s-l ≤ dist z a) (ha' : dist z a ≤ t) (hzb : dist z b = t)
    (hx : dist z x ≤ t) (hu' : dist z u ≤ t)
    (hua : dist u a ≤ s) (hux : dist u x = D) (hab : s ≤ dist a b) : False := by
  by_cases hb' : dist u b = D
  · have h₀ : dist u a ≤ t := by
      rcases hab.eq_or_lt with k|k
      · exact G.mixed hb hu ha ((dist_comm _ _).trans hb') ((dist_comm _ _).trans k.symm)
      have h' : dist a b = D := Classical.byContradiction fun hn => k.not_ge (G.cap _ ha _ hb hn)
      exact G.shared hu ha hb ((dist_comm _ _).trans hb') ((dist_comm _ _).trans h')
    have hr : 0 < s-l := by linarith only [G.length.1,G.pos]
    have hd : D-t ≤ dist z u := by linarith only [hux,dist_triangle u z x,dist_comm u z,hx]
    have hn := dist_pos.mp ((sub_pos.mpr (G.lt.trans G.gap)).trans_le hd)
    have hs := hu'.trans G.lt.le
    have h₁ := (strong_ray_limit G.M.pos hr (hza.trans ha') G.third_gap
      (by linarith only [hd,G.third_gap] : l ≤ dist z u) hs hza hua).2
    have h₂ := ray_above G.tpos hzb.ge (hs.trans G.gap.le) hb'.le
    have hh := ray_below G.tpos H.left.ac hx (hs.trans G.gap.le) hux.ge
    have hp : 0 < 2*t := by linarith only [G.tpos]
    have hi := H.trough_side hn (le_of_mul_le_mul_left (hh.trans h₁) hp)
      (le_of_mul_le_mul_left (hh.trans h₂) hp)
    have h₃ := along_eq z a b
    rw [hzb] at hi h₃
    have h₄ : 0 ≤ dist z a^2+t^2-D^2 := by
      linarith only [(sq_le_sq₀ hr.le dist_nonneg).mpr hza,
        (sq_le_sq₀ hr.le G.tpos.le).mpr (hza.trans ha'),
        (sq_lt_sq₀ (show 0 ≤ 0.709*D by have := G.pos;positivity) hr.le).mpr G.length.1,
        sq_nonneg D]
    linarith only [hi,congrArg (fun v => dist z u*v) h₃,
      congrArg (fun v => t*v) (along_eq z u a),
      mul_le_mul_of_nonneg_left (sq_cap (G.bound _ ha _ hb)) (dist_nonneg (x:=z) (y:=u)),
      mul_le_mul_of_nonneg_right hd h₄,
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ (sub_nonneg.mpr (G.lt.trans G.gap).le)
        dist_nonneg).mpr hd) G.tpos.le,
      mul_le_mul_of_nonneg_left (sq_cap h₀) G.tpos.le,G.trough_loss hza ha']
  exact G.hollow H hza ha' ((hza.trans ha').trans_eq hzb.symm) hx hu' hua
    (G.cap _ hu _ hb hb') hux
end

-- SpareDiameter
section
/-- A diameter avoiding b and all diametral neighbours of a. -/
def SpareDiameter (X : Finset Pt) (D : ℝ) (a b : Pt) : Prop :=
  ∃ x ∈ X, ∃ u ∈ X, dist x u = D ∧ x ≠ b ∧ u ≠ b ∧ dist a x ≠ D ∧ dist a u ≠ D

lemma Top.side_cost (G : Top X D s)
    (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ outer X D s) (hu : u ∈ outer X D s)
    (h : Spin e a b x) (k : Spin e a x u) (hax : dist a x ≤ s)
    (hab : s ≤ dist a b) (hxu : dist x u = D) : False := by
  have H := G.outer_held
  have hh := H.outer_cost hb hx hu ha (H.mid_spin ha hb hx hu h k) (H.spin ha hb hx hu h k).rot
  rw [dist_comm b a,dist_comm x a,hxu] at hh
  linarith only [hh,G.bound _ (outer_X hb) _ (outer_X hu),hax,hab]

lemma Top.spare_cross (G : Top X D s)
    (ha : a ∈ outer X D s) (hb : b ∈ X) (hx : x ∈ active X D) (hu : u ∈ active X D)
    (he : e^2=1) (h : Spin e z a b) (hab : s ≤ dist a b) (hxu : dist x u = D)
    (hxb : x ≠ b) (hub : u ≠ b) (hax : dist a x ≤ s) (hau : dist a u ≤ s) :
    Spin e a x b ∨ Spin e a u b := by
  have xa : a ≠ x := by rintro rfl;linarith only [hau,hxu,G.gap]
  have ua : a ≠ u := by rintro rfl;linarith only [hax,hxu,dist_comm x a,G.gap]
  by_contra! hn
  by_cases hv : b ∈ active X D
  · have hx' := pin_outer (s:=s) hx
    have hu' := pin_outer (s:=s) hu
    have hb' := pin_outer (s:=s) hv
    have h₁ := (G.outer_held.spin_or he ha hb' hx' h.bc xa hxb.symm).resolve_right hn.1
    have h₂ := (G.outer_held.spin_or he ha hb' hu' h.bc ua hub.symm).resolve_right hn.2
    rcases G.outer_held.spin_or he ha hx' hu' xa ua (ne_of_length hxu G.pos) with k|k
    · exact G.side_cost ha hb' hx' hu' h₁ k hax hab hxu
    exact G.side_cost ha hb' hu' hx' h₂ k hau hab ((dist_comm _ _).trans hxu)
  have hr := mem_rest.mpr ⟨hb,hv⟩
  have h₁ : 0 ≤ e*turn a b x := by
    by_contra! k
    exact hn.1 (by rwa [Spin,turn_swap,mul_neg,neg_pos])
  have h₂ : 0 ≤ e*turn a b u := by
    by_contra! k
    exact hn.2 (by rwa [Spin,turn_swap,mul_neg,neg_pos])
  rcases side_opposite he h.bc (hax.trans hab) ((G.rest_limit hr (active_sub hx)).trans hab)
    (hau.trans hab) ((G.rest_limit hr (active_sub hu)).trans hab)
    h₁ h₂ ((G.bound _ (outer_X ha) _ hb).trans_eq hxu.symm) with k|k|k|k
  · exact xa k.symm
  · exact hxb k
  · exact ua k.symm
  exact hub k

lemma BlueContact.outer (F : BlueContact X D s t l x w p) : p ∈ outer X D s := by
  by_cases h : p ∈ active X D
  · exact pin_outer h
  exact inner_outer (mem_pin (mem_rest.mpr ⟨F.hp,h⟩) (rim_sub F.hw) ((dist_comm _ _).trans F.wp))
end

-- SpareSupport
section
lemma StrongField.spare_support (G : StrongField X D s t l)
    (hz : z ∈ unused X D s) (ha : a ∈ outer X D s) (hb : b ∈ X)
    (hza : s-l ≤ dist z a) (hzb : dist z b = t) (hs : SpareDiameter X D a b) :
    dist a b ≤ t := by
  have ha' := G.unused_le hz (outer_X ha)
  have hb' := G.unused_le hz hb
  apply G.cap_t (outer_X ha) hb
  by_contra! hh
  have hi := G.length.1
  have hd := G.pos
  have hp : 0 < s-l := by linarith only [hi,hd]
  have hs' : dist a b^2 ≤ 2*(s-l)^2 := by
    linarith only [sq_cap (G.bound _ (outer_X ha) _ hb),
      (sq_lt_sq₀ (by positivity) hp.le).mpr hi,sq_nonneg D]
  have h₁ := ray_acute hza ((hza.trans ha').trans_eq hzb.symm) hs' hp
  have h₂ := ha'.trans_lt (G.lt.trans_le hh)
  have h₃ := hb'.trans_lt (G.lt.trans_le hh)
  obtain ⟨e,he,h⟩ := dir_of_ne (near_nonflat h₂ h₃ (hp.trans_le hza)
    (G.tpos.trans_eq hzb.symm) h₁)
  have h : Spin e z a b := h
  have aux (x u : Pt) (hx : x ∈ X) (hu : u ∈ X) (hux : dist u x = D)
      (hax : dist a x ≤ s) (hau : dist a u ≤ s) (k : Spin e a x b) : False := by
    have H : MidRay e z a x b := by
      by_cases hv : b ∈ active X D
      · obtain ⟨hl,hr⟩ := G.arc_split ha (pin_outer hv) (unused_subset hz) hx h k
        exact ⟨he,hl,hr,h,h₁⟩
      exact near_middle he h k h₂.le h₃.le (hax.trans hh)
        ((G.rest_limit (mem_rest.mpr ⟨hb,hv⟩) hx).trans hh) h₁
    exact G.partial_hollow H (outer_X ha) hb hu hza ha' hzb (G.unused_le hz hx)
      (G.unused_le hz hu) ((dist_comm _ _).trans_le hau) hux hh
  obtain ⟨x,hx,u,hu,hxu,hxb,hub,hx',hu'⟩ := hs
  have hax := G.cap _ (outer_X ha) _ hx hx'
  have hau := G.cap _ (outer_X ha) _ hu hu'
  rcases G.spare_cross ha hb (mem_pin hx hu hxu) (mem_pin' hx hu hxu)
      he h hh hxu hxb hub hax hau with k|k
  · exact aux x u hx hu ((dist_comm _ _).trans hxu) hax hau k
  exact aux u x hu hx hxu hau hax k

lemma HighField.pin_step (G : HighField X D s t) (L : Step (active X D) e a x) :
    dist a x ≤ t := by
  obtain ⟨b,B⟩ := G.pins_paired.tip (sign_neg L.sign) L.left
  obtain ⟨p,hp,hk,hxp⟩ := G.space B.toBase L.sign x
  have hh := G.cap _ (active_sub B.left) _ (active_sub hp) (fun h =>
    hk.skew (spin_neg.mp (B.last (G.pin_base (active_sub B.left) (active_sub hp) h) hk.bc)))
  have h₃ := L.side hp hk.ab hxp.symm
  have hb : dist a p < dist a b := by rw [G.base_pin B.toBase];exact hh.trans_lt G.gap
  exact G.cap_t (active_sub L.left) (active_sub L.right)
    (((G.pins_paired.toMutual.incline_dir B.left L.right hp B.right h₃ hk
      ⟨b,B.right,hb⟩).resolve_right hb.asymm).trans_le hh)

lemma HighField.pin_centers (G : HighField X D s t)
    (hz : z ∈ rest X D) (ha : a ∈ active X D) (hb : b ∈ active X D)
    (hza : dist z a = s) (hzb : dist z b = s) : dist a b ≤ t := by
  by_cases hn : a = b
  · rw [hn,dist_self];exact G.tpos.le
  obtain ⟨_,J⟩ := G.join_s hz ha hb hn hza hzb
  rcases J.fan_or_step with ⟨_,L,K⟩|L
  · exact G.shared (active_sub ha) (active_sub hb) (active_sub L.left) (G.base_pin L) (G.base_pin K)
  exact G.pin_step L
end

-- Spacious
section
def Spacious (X : Finset Pt) (D : ℝ) := ∀ a ∈ X, ∀ b ∈ X, SpareDiameter X D a b

lemma HighThird.center_inside (G : HighThird X D s t) (H : Spacious X D)
    (hz : z ∈ rest X D) (ha : a ∈ X) (hb : b ∈ rest X D)
    (hza : dist z a = s) (hzb : dist z b = s) : dist a b < t := by
  by_contra! h
  obtain ⟨p,hp,q,hq,hpq,_,_,h₁,h₂⟩ := H a ha b (rest_sub hb)
  have hn (x y : Pt) (hx : x ∈ rest X D) (hy : y ∈ X) : dist x y ≠ D :=
    (G.rest_limit hx hy).trans_lt G.gap |>.ne
  rcases G.cover (rest_sub hz) ha (rest_sub hb) hza hzb h hp hq hpq with k|k|k|k|k|k
  · exact hn _ _ hz hp k
  · exact hn _ _ hz hq k
  · exact h₁ k
  · exact h₂ k
  · exact hn _ _ hb hp k
  exact hn _ _ hb hq k

lemma HighField.room_centers (G : HighField X D s t) (H : Spacious X D)
    (hz : z ∈ rest X D) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = s) (hzb : dist z b = s) : dist a b ≤ t := by
  by_cases va : a ∈ active X D
  · by_cases vb : b ∈ active X D
    · exact G.pin_centers hz va vb hza hzb
    exact (G.center_inside H hz ha (mem_rest.mpr ⟨hb,vb⟩) hza hzb).le
  rw [dist_comm]
  exact (G.center_inside H hz hb (mem_rest.mpr ⟨ha,va⟩) hzb hza).le

lemma RimGap.short_one_room (K : RimGap X D s t l) (G : HighField X D s t) (H : Spacious X D)
    (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (hxy : dist x y = l) :
    (shell X x s).card ≤ 1 := by
  obtain ⟨b,hb,hxb,hyb⟩ := K.rim_common hx hy hxy
  have h (a) (ha : a ∈ shell X x s) : a = b := by
    obtain ⟨ha,hxa⟩ := mem_shell.mp ha
    by_contra hn
    have e := K.next (rim_subset hy) ha (K.rest_limit (rim_sub hy) ha)
      (lt_of_not_ge (fun h => K.sharp hxy hxa h hxb hyb (G.room_centers H (rim_sub hx) ha hb hxa hxb)))
    exact hn (K.long_unique K.strong_ratio (rim_subset hx) (rim_subset hy) ha hb
      (ne_of_length hxy K.M.pos) ((dist_comm _ _).trans hxa) ((dist_comm _ _).trans e)
        ((dist_comm _ _).trans hxb) ((dist_comm _ _).trans hyb))
  exact card_le_one.mpr (fun a ha c hc => (h a ha).trans (h c hc).symm)

namespace StrongField
variable (G : StrongField X D s t l)
include G

lemma simple_bound_room (hj : Spacious X D) :
    distMult (rim X D s) l + (rimOwners X D s).card ≤ (simpleRim X D s).card := by
  have hh : links (rim X D s) (rim X D s) l ⊆ links (simpleRim X D s) (simpleRim X D s) l := by
    intro m hm
    obtain ⟨ha,hb,h⟩ := mem_links.mp hm
    exact mem_links.mpr ⟨mem_filter.mpr ⟨ha,G.rimGap.short_one_room G.toHighField hj ha hb h⟩,
      mem_filter.mpr ⟨hb,G.rimGap.short_one_room G.toHighField hj hb ha ((dist_comm _ _).trans h)⟩,h⟩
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

lemma leaf_only_room (ha : a ∈ tipsD X D) (hb : b ∈ X)
    (hab : dist a b = D) (hw : w ∈ rest X D) (haw : dist a w = l)
    (hy : y ∈ X) (hwy : dist w y = s) : y = b := by
  by_contra hn
  have xa := active_sub (tipsD_sub ha)
  have hwb := G.forced hb hw hab haw
  have hay := G.cap _ xa _ hy (fun h => hn (tipsD_unique ha hy hb h hab))
  have ht' : ¬ dist a y ≤ t := by
    intro ht
    have hwa := (dist_comm _ _).trans haw
    have h₁ := along_eq w a b
    have h₂ := coords_dist w a b y
    rw [hwa,hwb,hab] at h₁
    rw [hwa] at h₂
    have h₃ := (G.rimGap.projection hwa hwy ht).1
    have hl := G.M.pos
    have hs := G.positive
    have hp : Real.sqrt 3*s*l < along w a y - along w a b := by
      linarith only [h₁,h₃,G.L.small]
    have hk := (sq_lt_sq₀ (by positivity) ((by positivity :
      0 ≤ Real.sqrt 3*s*l).trans hp.le)).mpr hp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hk
    linarith only [hk,h₂,sq_nonneg (turn w a b-turn w a y),
      mul_le_mul_of_nonneg_left (sq_cap (G.bound _ hb _ hy)) (sq_nonneg l),
      mul_le_mul_of_nonneg_right G.major (sq_nonneg l),sq_nonneg (s*l)]
  have hby := G.cap _ hb _ hy (fun hh => ht'
    (G.shared xa hy hb ((dist_comm _ _).trans hab) hh))
  have he := G.next xa hy hay (lt_of_not_ge ht')
  exact G.L.no_common hab haw hwb he hby hwy

lemma leaf_owner_room (ha : a ∈ tipsD X D) (hb : b ∈ X)
    (hab : dist a b = D) (hw : w ∈ rest X D) (haw : dist a w = l) :
    b ∈ rimOwners X D s ∧ w ∈ simpleRim X D s := by
  have hwb := G.forced hb hw hab haw
  have he : w ∈ simpleRim X D s := by
    refine mem_filter.mpr ⟨mem_rim.mpr ⟨hw,mem_pin (rest_sub hw) hb hwb⟩,card_le_one.mpr ?_⟩
    intro y hy z hz
    exact (G.leaf_only_room ha hb hab hw haw (shell_sub hy) (mem_shell.mp hy).2).trans
      (G.leaf_only_room ha hb hab hw haw (shell_sub hz) (mem_shell.mp hz).2).symm
  exact ⟨mem_linked.mpr ⟨hb,w,he,(dist_comm _ _).trans hwb⟩,he⟩

end StrongField

lemma StrongField.leaf_rest_room (G : StrongField X D s t l) :
    betweenCount (active X D) (rest X D) l ≤
      (nearHubs X D l).card + (rimOwners X D s).card + leafSum X (tipsD X D) D := by
  let A := linked (tipsD X D) (rest X D) l
  have hs : A ⊆ tipsD X D := linked_sub
  have h : linked (active X D) A D ⊆ rimOwners X D s := by
    intro b hb
    obtain ⟨hb,a,ha,hba⟩ := mem_linked.mp hb
    obtain ⟨ha,w,hw,haw⟩ := mem_linked.mp ha
    exact (G.leaf_owner_room ha (active_sub hb) ((dist_comm _ _).trans hba) hw haw).1
  have hh : leafSum X A D ≤ leafSum X (tipsD X D) D := sum_le_sum fun _ _ => surplus_mono hs
  have he : betweenCount (active X D) (rest X D) l = A.card + (nearHubs X D l).card := by
    rw [between_sum _ _ _ _ hubs_pin,G.smallGap.rest_count hubs_pin,
      G.smallGap.rest_count (show (active X D \ hubs X D) ⊆ active X D from tipsD_sub)]
    rfl
  have := leafSum_count hs
  have := card_le_card h
  omega
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- RoomCorners
section
lemma BlueContact.inherit_t_room (F : BlueContact X D s t l x w p)
    (hj : Spacious X D) (hq : q ∈ X) (hxq : dist x q = t) : dist w q = s := by
  apply F.next F.wx hq (F.rest_limit (rim_sub F.hw) hq)
  by_contra! hwq
  have hp := F.spare_support F.hx F.outer hq F.lower hxq (hj p F.hp q hq)
  have ha := along_eq x w p
  have hb := along_eq x w q
  have hc := along_eq x p q
  have hd := coord_dot x w p q
  have he := coords x w p
  rw [F.xw,F.wp] at ha
  rw [F.xw,hxq] at hb
  rw [hxq] at hc
  rw [F.xw] at hd he
  have hl := F.M.pos
  have ht := F.tpos
  have h₁ : √3*t*l < -(2*along x w p) := by linarith only [F.margin,sq_cap F.upper,ha]
  have h₂ : l^2 ≤ 2*along x w q := by linarith only [hb,sq_cap hwq]
  have h₃ := (sq_lt_sq₀ (by positivity) ((by positivity : 0 ≤ √3*t*l).trans h₁.le)).mpr h₁
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),neg_sq] at h₃
  have h₄ : 2*|turn x w p| ≤ l*t := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_abs,mul_pow]
    linarith only [h₃,he,mul_le_mul_of_nonneg_left (sq_cap F.upper) (sq_nonneg l)]
  have h₅ := mul_le_mul h₄ (turn_bound F.xw hxq) (abs_nonneg _) (mul_pos hl ht).le
  rw [mul_assoc,← abs_mul,← sq] at h₅
  have h₆ : 1 < √3 := by nlinarith only [sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have h₇ : t*l < -(2*along x w p) := by
    linarith only [h₁,mul_lt_mul_of_pos_right h₆ (mul_pos ht hl)]
  have hh : dist x p^2 < t^2-0.5*t*l := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg l)
    linarith only [hd,h₅,le_abs_self (turn x w p*turn x w q),
      mul_le_mul_of_nonneg_left (show dist x p^2 ≤ 2*along x p q by
        linarith only [hc,sq_cap hp]) (sq_nonneg l),
      mul_lt_mul_of_pos_right h₇ (sq_pos_of_pos hl),
      mul_le_mul_of_nonneg_left h₂ (le_trans (mul_pos ht hl).le h₇.le)]
  have h₈ : t-0.134*l ≤ dist x p := by linarith only [F.lower,F.separation]
  have h₉ : 0 ≤ t-0.134*l := by linarith only [F.lengths,ht]
  linarith only [hh,(sq_le_sq₀ h₉ dist_nonneg).mpr h₈,sq_nonneg l,mul_pos ht hl]

lemma StrongField.red_single_room (G : StrongField X D s t l) (hj : Spacious X D)
    (hx : x ∈ unused X D s) (he : x ∈ active X t) : (shell (rim X D s) x l).card ≤ 1 := by
  obtain ⟨_,q,hq,hxq⟩ := mem_active.mp he
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨_,F⟩ := G.blue hx hy
  obtain ⟨_,K⟩ := G.blue hx hz
  exact G.distinct hx F.wx K.wx hq F.xw K.xw (F.inherit_t_room hj hq hxq) (K.inherit_t_room hj hq hxq)

lemma StrongField.shortage_room (G : StrongField X D s t l) (hj : Spacious X D) :
    1 + missV X D s ≤ (nearHubs X D l).card + distMult (active X D) l + leafSum X (tipsD X D) D := by
  have h := G.M.many G.toTop
  rw [split_mult (active_sub (d:=D)) G.M.pos,← show rest X D = X \ active X D from rfl,
    split_rest X D s G.M.pos] at h
  have := G.many
  have := G.raw_corners
  have := Top.corner_complement (X:=X) (D:=D) (s:=s)
  have := G.leaf_rest_room
  have := G.raw_two (fun _ hx h => G.red_single_room hj hx h)
  have := G.simple_bound_room hj
  have := card_rest X D
  have hi : (unused X D s).card + (rim X D s).card = (rest X D).card :=
    card_sdiff_add_card_eq_card rim_sub
  omega

namespace StrongField
variable (G : StrongField X D s t l)
include G

lemma selected_room (hj : Spacious X D) : ∃ a b c z y, SelectedHub X D s l a b c z y := by
  let A := nearHubs X D l
  let B := closeLeaves X D l
  let R := linked (active X D) B D
  have hs : A ⊆ hubs X D := linked_sub
  have hb : B ⊆ tipsD X D := G.close_tips
  have h₀ : Disjoint (A \ R) B := by
    apply disjoint_left.mpr
    exact fun _ hx hy => (mem_sdiff.mp (hb hy)).2 (hs (mem_sdiff.mp hx).1)
  have he : ∃ a ∈ A \ R, (shell (outer X D s) a s).Nonempty := by
    by_contra! hn
    have h₁ : (A \ R) ∪ B ⊆ active X D :=
      union_subset ((sdiff_subset.trans hs).trans hubs_pin) (hb.trans tipsD_sub)
    have hh := G.closed_loss h₁ (fun x hx => (mem_union.mp hx).elim
      (fun h => by simpa using hn x h) G.close_silent)
    rw [card_union_of_disjoint h₀] at hh
    have hk : A.card ≤ (A \ R).card + R.card := by
      have := card_le_card (show A ⊆ (A \ R) ∪ R from
        fun x hx => mem_union.mpr (if h : x ∈ R then .inr h else .inl (mem_sdiff.mpr ⟨hx,h⟩)))
      exact this.trans (card_union_le _ _)
    have hk' := G.close_edges
    change distMult (active X D) l + R.card ≤ B.card at hk'
    have hm := G.shortage_room hj
    change 1 + missV X D s ≤ A.card + distMult (active X D) l + leafSum X (tipsD X D) D at hm
    have := G.surplus_loss
    omega
  obtain ⟨a,ha,y,hy⟩ := he
  obtain ⟨ha,hnot⟩ := mem_sdiff.mp ha
  obtain ⟨ha,z,hz,haz⟩ := mem_linked.mp ha
  obtain ⟨b,c,_,_,L⟩ := G.fan_ends ha (show (1:ℝ)^2=1 by norm_num)
  have F := G.shortest_corner L hz haz
  refine ⟨a,b,c,z,y,F,haz,?_,shell_sub hy,(mem_shell.mp hy).2⟩
  refine (G.M.le F.xb F.xc F.ne).lt_of_ne fun hn => hnot ?_
  exact mem_linked.mpr ⟨F.va,b,mem_pin F.vb F.vc hn.symm,F.ab⟩

lemma fixed_base_room (hj : Spacious X D) (F : FixedCorner X D s a b c z) :
    l < dist b c := by
  obtain ⟨u,v,w,p,q,H⟩ := G.selected_room hj
  have he := corner_sq H.ne H.az H.ab H.ac H.zb H.zc
  rw [H.short_leg] at he
  have hh := corner_sq F.ne F.az F.ab F.ac F.zb F.zc
  have hs := (sq_le_sq₀ G.M.pos.le dist_nonneg).mpr (G.M.le F.xa F.xz F.az)
  have h₁ : 0 ≤ D^2-s^2-dist a z^2 := by linarith only [F.gap_sq]
  have h₂ : D^2-s^2-dist a z^2 ≤ D^2-s^2-l^2 := by linarith only [hs]
  have h₃ := (sq_le_sq₀ h₁ (h₁.trans h₂)).mpr h₂
  have hp : 0 ≤ 4*s^2-dist b c^2 := by linarith only [sq_cap F.cap_bc,sq_nonneg s]
  have h₄ : dist v w^2 ≤ dist b c^2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos G.M.pos)
    linarith only [he,hh,h₃,mul_le_mul_of_nonneg_left hs hp]
  exact H.long_base.trans_le ((sq_le_sq₀ dist_nonneg dist_nonneg).mp h₄)

end StrongField
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- RoomGap
section
lemma StrongField.side_long_room (G : StrongField X D s t l)
    (ha : a ∈ X) (hb : b ∈ X) (hab : dist a b = D) (hy : y ∈ outer X D s)
    (hay : dist a y = s) : l < dist b y := by
  have hn : b ≠ y := fun h => G.gap.ne (hay.symm.trans (h ▸ hab))
  refine (G.M.le hb (outer_X hy) hn).lt_of_ne fun k => ?_
  have hv := mem_pin' ha hb hab
  rcases mem_union.mp hy with hy|hy
  · have h := G.same hv hy k.symm ha ((dist_comm _ _).trans hab)
    exact G.gap.ne (hay.symm.trans ((dist_comm _ _).trans h))
  by_cases h : b ∈ hubs X D
  · obtain ⟨u,v,_,_,L⟩ := G.fan_ends h (show (1:ℝ)^2=1 by norm_num)
    have F := G.shortest_corner L (inner_rest hy) k.symm
    exact (mem_sdiff.mp F.yz).2 hy
  have hl := (G.leaf_owner_room (mem_sdiff.mpr ⟨hv,h⟩) ha ((dist_comm _ _).trans hab)
    (inner_rest hy) k.symm).2
  obtain ⟨_,x,hx,hyx⟩ := mem_active.mp hy
  exact active_ne_rest (mem_pin ha hb hab) hx
    (simple_unique hl ha (rest_sub hx) ((dist_comm _ _).trans hay) hyx)

lemma FixedCorner.side_gap_room (F : FixedCorner X D s a b c z)
    (G : StrongField X D s t l)
    (haz : dist a z = l) (hy : y ∈ outer X D s) (hay : dist a y = s)
    (ht : turn a b z * turn a b y ≤ 0) :
    2*l^2 < D^2-2*s^2+t^2 := by
  have hb := G.side_long_room F.xa F.xb F.ab hy hay
  have h₁ := along_eq a b z
  have h₂ := along_eq a b y
  have h₃ := along_eq a z y
  have h₄ := coords a b z
  have h₅ := coords a b y
  have h₆ := coord_dot a b z y
  rw [F.ab,haz,dist_comm b z,F.zb] at h₁
  rw [F.ab,hay] at h₂
  rw [haz,hay] at h₃
  rw [F.ab,haz] at h₄
  rw [F.ab,hay] at h₅
  rw [F.ab] at h₆
  have hA := F.proj_pos
  have hB : 0 < along a b y := by
    linarith only [h₂,sq_cap (F.bound _ F.xb _ (outer_X hy)),sq_pos_of_pos F.positive]
  have hU : 0 < D^2-along a b y-along a b z := by
    linarith only [h₁,h₂,(sq_lt_sq₀ G.M.pos.le dist_nonneg).mpr hb]
  have hT : turn a b z^2 ≤ turn a b y^2 := by
    linarith only [h₄,h₅,mul_pos hU (add_pos hU (add_pos hB hB)),
      congrArg (fun v => D^2*v) h₁]
  have hTT : turn a b z^2 ≤ -(turn a b z*turn a b y) := by
    apply (sq_le_sq₀ (sq_nonneg _) (neg_nonneg.mpr ht)).mp
    rw [neg_sq,mul_pow,pow_two (turn a b z^2)]
    exact mul_le_mul_of_nonneg_left hT (sq_nonneg _)
  have h₇ : l^2 < along a b z-along a z y := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
    linarith only [hTT,h₄,h₆,mul_pos hU hA]
  have hyz := G.cap_t F.xz (outer_X hy) (F.away (outer_X hy) hay.le)
  linarith only [h₁,h₃,h₇,sq_cap hyz]

lemma StrongField.leg_gap_room (G : StrongField X D s t l) (hj : Spacious X D) :
    2*l^2 < D^2-2*s^2+t^2 := by
  obtain ⟨a,b,c,z,y,F⟩ := G.selected_room hj
  by_cases h : turn a b z * turn a b y ≤ 0
  · exact F.side_gap_room G F.short_leg F.hy F.ay h
  apply F.swap.side_gap_room G F.short_leg F.hy F.ay
  have ht := (diam_side F.ne F.az F.ab F.ac F.zb F.zc).2
  rw [turn_swap a z b,turn_swap a z c] at ht
  by_contra! he
  have hb := mul_pos (not_le.mp h) he
  rw [mul_mul_mul_comm] at hb
  have heq : turn a b z = -turn a c z := by linarith only [ht]
  rw [heq,neg_mul,← sq] at hb
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (F.same F.hy F.ay).le)) hb

lemma StrongField.fixed_closed_room (G : StrongField X D s t l) (hj : Spacious X D)
    (ha : a ∈ fixedHubs X D s) : shell (closeLeaves X D l) a D = ∅ := by
  obtain ⟨_,b,c,z,F⟩ := mem_filter.mp ha
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨hu,hau⟩ := mem_shell.mp hu
  obtain ⟨hu,v,hv,huv⟩ := mem_active.mp hu
  have hav := (dist_comm _ _).trans (G.same hu hv huv F.xa ((dist_comm _ _).trans hau))
  have hn := ne_of_length huv G.M.pos
  have hh := G.fixed_base_room hj F
  rcases G.no_extra F (active_sub hu) hau with rfl|rfl <;>
    rcases G.no_extra F (active_sub hv) hav with rfl|rfl
  · exact hn rfl
  · exact hh.ne huv.symm
  · exact hh.ne (huv.symm.trans (dist_comm _ _))
  · exact hn rfl

lemma FixedCorner.no_twin_room (F : FixedCorner X D s a b c z)
    (haz : dist a z = l) (G : StrongField X D s t l) (hj : Spacious X D)
    (hxz : dist x z = l) (hxb : dist x b = t) (hxc : dist x c = t) : False := by
  have h₁ := corner_sq F.ne F.az F.ab F.ac F.zb F.zc
  have hzx := (dist_comm _ _).trans hxz
  have h₂ := corner_sq F.ne (ne_of_length hzx G.M.pos) F.zb F.zc hxb hxc
  rw [haz] at h₁
  rw [hzx] at h₂
  have hp : 0 < s^2-t^2+l^2 := by
    linarith only [(sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt,sq_nonneg l]
  have hh : s^2-t^2+l^2 < D^2-s^2-l^2 := by linarith only [G.leg_gap_room hj]
  linarith only [h₁,h₂,(sq_lt_sq₀ hp.le (hp.trans hh).le).mpr hh]

lemma StrongField.rich_link_room (G : StrongField X D s t l) (hj : Spacious X D)
    (hx : x ∈ unused X D s) (hh : 2 ≤ (shell X x t).card) (hz : z ∈ shell (rim X D s) x l) :
    z ∈ (rim X D s \ simpleRim X D s) \ nearCorners X D s l := by
  obtain ⟨p,H⟩ := G.blue hx hz
  have h : shell X x t ⊆ shell X z s := by
    intro q hq
    obtain ⟨hq,hxq⟩ := mem_shell.mp hq
    exact mem_shell.mpr ⟨hq,H.inherit_t_room hj hq hxq⟩
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨H.hw,fun he => ?_⟩,fun he => ?_⟩
  · have := (hh.trans (card_le_card h)).trans (mem_filter.mp he).2
    omega
  obtain ⟨_,a,b,c,F,haz⟩ := mem_filter.mp he
  have eq := eq_of_subset_of_card_le h (F.support_size.le.trans hh)
  have aux (q : Pt) (hq : q ∈ X) (hzq : dist z q = s) : dist x q = t :=
    (mem_shell.mp (show q ∈ shell X x t from eq.symm ▸ mem_shell.mpr ⟨hq,hzq⟩)).2
  exact F.no_twin_room haz G hj H.xw (aux b F.xb F.zb) (aux c F.xc F.zc)
end

-- RoomSaving
section
lemma Spacious.pair (H : Spacious X D) (ha : a ∈ X) (hb : b ∈ X) :
    ∃ x ∈ X, ∃ y ∈ X, dist x y = D ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b := by
  obtain ⟨x,hx,y,hy,hxy,hxb,hyb,hax,hay⟩ := H a ha b hb
  exact ⟨x,hx,y,hy,hxy,by rintro rfl;exact hay hxy,hxb,
    by rintro rfl;exact hax ((dist_comm _ _).trans hxy),hyb⟩

lemma HighField.core_edge (G : HighField X D s t) (H : Spacious X D) :
    distMult (hubs X D) D + 1 ≤ (active (hubs X D) D).card + isolatedD X D := by
  by_cases h : (active (hubs X D) D).Nonempty
  · have he := G.toBad.forest.strict G.pos (active_sub.trans hubs_X) h
    rw [active_eq] at he
    omega
  have hm : distMult (hubs X D) D = 0 := by
    rw [← active_eq (hubs X D) D,not_nonempty_iff_eq_empty.mp h]
    have he := links_twice ∅ G.pos
    simp [links] at he
    exact he
  have hk : (hubs X D).card ≤ 2 := by have := G.few_components;have := G.hub_edges;omega
  obtain ⟨a,ha⟩ := G.has_fixed.mono fixed_sub
  have hp : ∃ b ∈ hubs X D, hubs X D ⊆ {a,b} := by
    by_cases hn : ∃ b ∈ hubs X D, a ≠ b
    · obtain ⟨b,hb,hn⟩ := hn
      have he := eq_of_subset_of_card_le (show ({a,b} : Finset Pt) ⊆ hubs X D from
        insert_subset ha (singleton_subset_iff.mpr hb))
        (by simpa [hn] using hk)
      exact ⟨b,hb,he.ge⟩
    push Not at hn
    exact ⟨a,ha,fun x hx => mem_insert.mpr (.inl (hn x hx).symm)⟩
  obtain ⟨b,hb,hs⟩ := hp
  obtain ⟨x,hx,y,hy,he,h₁,h₂,h₃,h₄⟩ := H.pair (hubs_X ha) (hubs_X hb)
  have hx' : x ∈ tipsD X D := mem_sdiff.mpr ⟨mem_pin hx hy he,
    fun h => by have := hs h;simp [h₁,h₂] at this⟩
  have hy' : y ∈ tipsD X D := mem_sdiff.mpr ⟨mem_pin' hx hy he,
    fun h => by have := hs h;simp [h₃,h₄] at this⟩
  have hp : 0 < (links (tipsD X D) (tipsD X D) D).card :=
    card_pos.mpr ⟨(x,y),mem_links.mpr ⟨hx',hy',he⟩⟩
  rw [links_twice _ G.pos] at hp
  unfold isolatedD
  omega

namespace StrongField
variable (G : StrongField X D s t l)
include G

lemma hub_saving_room (hj : Spacious X D) (ha : a ∈ hubs X D) :
    leafSurplus (tipsD X D) D a + leafSurplus (closeLeaves X D l) D a +
      (fanRises X D s t a).card + (fanEchoes X D s t a).card +
      (if a ∈ claims X D s t then 1 else 0) + (clashEnds X D s t a).card +
      2*(if a ∈ active (hubs X D) D then 1 else 0) ≤
      (shell (tipsD X D) a D).card + 1 + 2*(middleD X D a).card +
        (shell (hubs X D) a D).card := by
  have := G.leaf_count ha
  have := G.hubs_two a
  have := G.fan_cost ha
  have h₁ := surplus_mono (D:=D) (a:=a) G.close_tips
  have h₂ := card_le_card (clashes_leaf (X:=X) (D:=D) (s:=s) (t:=t) (a:=a))
  have h₃ := card_le_card (rises_hub (X:=X) (D:=D) (s:=s) (t:=t) (a:=a))
  have h₄ : (fanEchoes X D s t a).card ≤ 2 :=
    (card_le_card (filter_subset _ _)).trans_eq (G.ends_card ha)
  have h₅ : (if a ∈ active (hubs X D) D then 1 else 0) ≤ (shell (hubs X D) a D).card := by
    split
    · rename_i he
      obtain ⟨_,x,hx,hd⟩ := mem_active.mp he
      exact card_pos.mpr ⟨x,mem_shell.mpr ⟨hx,hd⟩⟩
    exact Nat.zero_le _
  have h₆ : (if a ∈ active (hubs X D) D then 1 else 0) ≤ 1 := by split <;> omega
  unfold leafSurplus at *
  split
  · rename_i h
    obtain ⟨he,hh⟩ := G.claim_clear h
    have := card_eq_zero.mpr he
    omega
  by_cases h : (clashEnds X D s t a).Nonempty
  · have ha' := clashes_fix h
    obtain ⟨_,_,_,_,F⟩ := mem_filter.mp ha'
    have := card_eq_zero.mpr (G.fixed_empty F)
    have := card_eq_zero.mpr (G.fixed_closed_room hj ha')
    omega
  have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
  omega

end StrongField
end

-- RoomEnd
section
namespace StrongField
variable (G : StrongField X D s t l)
include G

lemma hub_total_room (hj : Spacious X D) :
    leafSum X (tipsD X D) D + leafSum X (closeLeaves X D l) D +
      (claims X D s t).card + (clashes X X D s t).card + 2 ≤
      (active X D).card + lostMiddle X D s t := by
  have h := sum_le_sum fun a ha => G.hub_saving_room hj (a:=a) ha
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum,G.middle_total] at h
  rw [sum_flag (show active (hubs X D) D ⊆ hubs X D from active_sub)] at h
  have hm := G.core_edge hj
  have he := between_self (hubs X D) G.pos
  have h₀ : (claims X D s t).card = ∑ a ∈ hubs X D, if a ∈ claims X D s t then 1 else 0 := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (show claims X D s t ⊆ hubs X D from
      filter_subset _ _)]
  have h₁ : (rises X D s t).card = ∑ a ∈ hubs X D, (fanRises X D s t a).card := by
    simp only [rises,fanRises,card_filter,sum_fanDirs]
  have h₂ : (echoes X D s t).card = ∑ a ∈ hubs X D, (fanEchoes X D s t a).card := by
    simp only [echoes,fanEchoes,card_filter,sum_fanDirs]
  rw [← h₀,← h₁,← h₂,← clashes_card] at h
  have := G.echo_total
  have := G.few_extras
  have := G.ends_count
  have hi : (tipsD X D).card + (hubs X D).card = (active X D).card :=
    card_sdiff_add_card_eq_card hubs_pin
  unfold leafSum betweenCount at *
  omega

lemma rest_need_room (hj : Spacious X D) :
    (rest X D).card + 2*(zeroT X X D s t).card +
      (oneT X X D s t).card + 5 ≤ distMult (rest X D) l + (nearHubs X D l).card + (rimOwners X D s).card := by
  have h := G.M.many G.toTop
  rw [split_mult (active_sub (d:=D)) G.M.pos,← show rest X D = X \ active X D from rfl] at h
  have := card_rest X D
  have := G.hub_total_room hj
  have := G.leaf_min
  have := G.leaf_rest_room
  have := G.loss_limit
  omega

end StrongField

lemma StrongField.count_rich_room (G : StrongField X D s t l) (hj : Spacious X D) (hs : A ⊆ unused X D s)
    (h : ∀ x ∈ A, 2 ≤ (shell X x t).card) :
    betweenCount A (rim X D s) l + (nearHubs X D l).card + (simpleRim X D s).card ≤
      (rim X D s).card := by
  let E := (rim X D s \ simpleRim X D s) \ nearCorners X D s l
  have he : E ⊆ rim X D s := sdiff_subset.trans sdiff_subset
  have hk : betweenCount A (rim X D s) l ≤ betweenCount A E l := by
    apply sum_le_sum
    intro x hx
    apply card_le_card
    exact fun _ hz => mem_shell.mpr ⟨G.rich_link_room hj (hs hx) (h x hx) hz,(mem_shell.mp hz).2⟩
  rw [between_comm A E] at hk
  have hh : betweenCount E A l ≤ E.card * 1 :=
    bound_between fun _ hz => (card_le_card (shell_mono hs)).trans (G.rimGap.rim_one (he hz))
  have hi : E.card + (nearCorners X D s l).card = (rim X D s \ simpleRim X D s).card :=
    card_sdiff_add_card_eq_card near_multi
  have := card_sdiff_add_card_eq_card (simple_sub (X:=X) (D:=D) (s:=s))
  have := G.near_marks
  omega

lemma StrongField.end_case_room (G : StrongField X D s t l) (hj : Spacious X D) : False := by
  let U := unused X D s
  let W := rim X D s
  let Z := zeroT X X D s t
  let P := oneT X X D s t
  let A := (U \ Z) \ P
  have hz : Z ⊆ U := filter_subset _ _
  have hp : P ⊆ U \ Z := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hx,fun h => Nat.one_ne_zero (he.symm.trans (mem_filter.mp h).2)⟩
  have h₀ : ∀ x ∈ U \ Z, 1 ≤ (shell X x t).card := by
    intro x hx
    obtain ⟨hx,hz⟩ := mem_sdiff.mp hx
    exact Nat.pos_of_ne_zero (fun he => hz (mem_filter.mpr ⟨hx,he⟩))
  have h₁ : betweenCount P W l ≤ P.card * 1 := by
    apply bound_between
    intro x hx
    obtain ⟨hx,hz⟩ := mem_sdiff.mp (hp hx)
    exact G.red_single_room hj hx (Classical.byContradiction fun h => hz ((zero_iff hx).mpr h))
  have h₂ : ∀ x ∈ A, 2 ≤ (shell X x t).card := by
    intro x hx
    obtain ⟨hx,hp⟩ := mem_sdiff.mp hx
    have hn : (shell X x t).card ≠ 1 := fun he =>
      hp (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he⟩)
    have := h₀ x hx
    omega
  have he := G.count_rich_room hj (sdiff_subset.trans sdiff_subset) h₂
  have hh := G.rest_need_room hj
  rw [split_rest X D s G.M.pos,between_sum _ _ _ _ hz,between_sum _ _ _ _ hp] at hh
  have hi : U.card + W.card = (rest X D).card := card_sdiff_add_card_eq_card rim_sub
  have := G.red_four
  have := G.simple_bound_room hj
  unfold A P U Z W at *
  omega

theorem HighSmall.room_weak (G : HighSmall X D s t l) (hj : Spacious X D) :
    s^2-t^2 ≤ Real.sqrt 3*t*l+l^2 := by
  by_contra! h
  exact StrongField.end_case_room ⟨G,h⟩ hj
end

-- SpineCover
section
def LargeSpine (X : Finset Pt) (D : ℝ) : Prop :=
  ∀ A : Finset Pt, A.card ≤ 3 → ∃ x ∈ spine X D, ∃ y ∈ spine X D,
    dist x y = D ∧ x ∉ A ∧ y ∉ A

lemma Forest.alternate (F : Forest X D) (hd : 0 < D) (hc : C ⊆ X) :
    ∃ B ⊆ C, C.card ≤ 2*B.card ∧ ∀ x ∈ B, ∀ y ∈ B, dist x y ≠ D := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases hn : C.Nonempty
    · obtain ⟨a,ha,h₀⟩ := F C hc hn
      let R := insert a (shell C a D)
      have hr : R ⊆ C := insert_subset ha shell_sub
      have he : a ∈ R := mem_insert_self _ _
      have hs : C \ R ⊂ C := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h ha)).2 he⟩
      obtain ⟨B,hb,hk,hi⟩ := ih _ hs (sdiff_subset.trans hc)
      have hne : a ∉ B := fun h => (mem_sdiff.mp (hb h)).2 he
      have h : ∀ y ∈ B, dist a y ≠ D := by
        intro y hy k
        obtain ⟨hy,hr⟩ := mem_sdiff.mp (hb hy)
        exact hr (mem_insert_of_mem (mem_shell.mpr ⟨hy,k⟩))
      refine ⟨insert a B,insert_subset ha (hb.trans sdiff_subset),?_,?_⟩
      · rw [card_insert_of_notMem hne]
        have : R.card ≤ 2 := (card_insert_le _ _).trans (by omega)
        have := card_sdiff_add_card_eq_card hr
        omega
      intro x hx y hy
      rcases mem_insert.mp hx with rfl|hxx <;> rcases mem_insert.mp hy with rfl|hyy
      · rw [dist_self];exact hd.ne
      · exact h _ hyy
      · rw [dist_comm];exact h _ hxx
      exact hi _ hxx _ hyy
    exact ⟨∅,empty_subset _,by simp [not_nonempty_iff_eq_empty.mp hn],by simp⟩

lemma LargeSpine.eight (H : LargeSpine X D) (G : Bad X D) : 8 ≤ (spine X D).card := by
  obtain ⟨B,hb,hk,hi⟩ := G.forest.alternate G.pos (show spine X D ⊆ X from spine_X)
  by_contra! hn
  have := card_sdiff_add_card_eq_card hb
  obtain ⟨x,hx,y,hy,hxy,hx',hy'⟩ := H (spine X D \ B) (by omega)
  exact hi x (Classical.byContradiction fun h => hx' (mem_sdiff.mpr ⟨hx,h⟩))
    y (Classical.byContradiction fun h => hy' (mem_sdiff.mpr ⟨hy,h⟩)) hxy

lemma LargeSpine.size (H : LargeSpine X D) (G : Top X D s) :
    8 ≤ (hubs X D).card + 2*components X D := G.spine_size ▸ H.eight G.toBad

lemma LargeSpine.spare (H : LargeSpine X D) (G : Top X D s) : Spacious X D := by
  intro a ha b _
  obtain ⟨x,hx,y,hy,hxy,h₁,h₂⟩ := H (insert b (shell (spine X D) a D))
    ((card_insert_le _ _).trans (Nat.succ_le_succ (G.spine_two ha)))
  exact ⟨x,spine_X hx,y,spine_X hy,hxy,fun h => h₁ (mem_insert.mpr (.inl h)),
    fun h => h₂ (mem_insert.mpr (.inl h)),fun h => h₁ (mem_insert_of_mem (mem_shell.mpr ⟨hx,h⟩)),
    fun h => h₂ (mem_insert_of_mem (mem_shell.mpr ⟨hy,h⟩))⟩
end

-- SpineTriangle
section
namespace Top
variable (T : Top X D s)
include T

lemma short_sector (ha : a ∈ active X D) (hb : b ∈ active X D) (hc : c ∈ active X D)
    (hx : x ∈ active X D) (he : e^2=1) (h : Spin e a b c) (hax : a ≠ x) (hbx : b ≠ x)
    (hca : s ≤ dist c a) (hcb : s ≤ dist c b) (hcx : dist c x ≠ D) :
    Spin e a b x := by
  apply (T.held.spin_or he ha hb hx h.ab hax hbx).resolve_right
  intro k
  have h₁ := (T.held.spin ha hx hb hc k h).rot.rot
  have h₂ := (T.held.mid_spin ha hx hb hc k h).rot.rot
  obtain ⟨y,hy,hcy⟩ := active_support hc
  have hk := T.cap _ (active_sub hc) _ (active_sub hx) hcx
  rcases T.pins_paired.toMutual.incline_dir hc ha hx hb h₁ h₂
      ⟨y,hy,(hk.trans_lt T.gap).trans_eq hcy.symm⟩ with hl|hl
  · exact hl.not_ge (hk.trans hca)
  exact hl.not_ge (hk.trans hcb)

lemma large_triangle (ha : a ∈ active X D) (hb : b ∈ active X D) (hc : c ∈ active X D)
    (hab : dist a b = D) (hac : s ≤ dist a c) (hbc : s ≤ dist b c) :
    (spine X D).card ≤ 7 := by
  have hn := ne_of_length hab T.pos
  have na := dist_pos.mp (T.positive.trans_le hac)
  have nb := dist_pos.mp (T.positive.trans_le hbc)
  obtain ⟨e,he,h⟩ := dir_of_ne (T.held.general ha hb hc hn na nb)
  have h : Spin e a b c := h
  let S := shell (spine X D) a D ∪ shell (spine X D) b D
  have sub : spine X D ⊆ insert c (S ∪ shell (spine X D) c D) := by
    intro x hx
    by_contra hh
    have hx' := spine_sub hx
    simp only [S,mem_insert,mem_union,mem_shell,hx,true_and,not_or] at hh
    obtain ⟨hxc,⟨hax,hbx⟩,hcx⟩ := hh
    have na : a ≠ x := by rintro rfl;exact hbx ((dist_comm _ _).trans hab)
    have nb : b ≠ x := by rintro rfl;exact hax hab
    have h₁ := T.short_sector ha hb hc hx' he h na nb
      (hac.trans_eq (dist_comm _ _)) (hbc.trans_eq (dist_comm _ _)) hcx
    have h₂ := T.short_sector hb hc ha hx' he h.rot nb (Ne.symm hxc)
      (T.gap.le.trans_eq hab.symm) hac hax
    have h₃ := T.short_sector hc ha hb hx' he h.rot.rot (Ne.symm hxc) na hbc
      (T.gap.le.trans_eq (hab.symm.trans (dist_comm _ _))) hbx
    exact h₂.skew (T.held.mid_spin ha hb hx' hc h₁ h₃.rot)
  have h₀ : S.card ≤ 4 := (card_union_le _ _).trans
    (Nat.add_le_add (T.spine_two (active_sub ha)) (T.spine_two (active_sub hb)))
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_union_le _ _).trans
      (Nat.add_le_add h₀ (T.spine_two (active_sub hc))))))

end Top

lemma Third.spine_mixed (G : Third X D s t) (h : 8 ≤ (spine X D).card)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : dist a b = D) (hac : dist a c = s) : dist b c ≤ t := by
  apply G.cap_t hb hc
  by_contra! hbc
  by_cases hv : c ∈ active X D
  · exact (Nat.not_succ_le_self 7) (h.trans
      (G.large_triangle (mem_pin ha hb hab) (mem_pin' ha hb hab) hv hab hac.ge hbc))
  have h' := mem_rest.mpr ⟨hc,hv⟩
  exact G.no_both h' ha hb hab ((dist_comm _ _).trans hac)
    ((G.rest_limit h' hb).antisymm (hbc.trans_eq (dist_comm _ _)))
end

-- SpineSpace
section
lemma LargeSpine.side (H : LargeSpine X D) (G : Top X D s) (B : Base (active X D) a b)
    (he : e^2=1) (y : Pt) : ∃ x ∈ spine X D, Spin e a x b ∧ x ≠ y := by
  obtain ⟨p,hp,q,hq,hpq,h₁,h₂⟩ := H {a,b,y} card_le_three
  simp only [mem_insert,mem_singleton,not_or] at h₁ h₂
  rcases (G.lens (active_sub B.left) (active_sub B.right) (G.base_pin B)).cut he
      (spine_X hp) (spine_X hq) h₁.1 h₁.2.1 h₂.1 h₂.2.1 hpq.ge with h|h
  · exact ⟨q,hq,by rw [Spin,turn_swap,mul_neg,neg_pos];exact h.2,h₂.2.2⟩
  exact ⟨p,hp,by rw [Spin,turn_swap,mul_neg,neg_pos];exact h.1,h₁.2.2⟩

lemma LargeSpine.field (H : LargeSpine X D) (G : HighThird X D s t) (h : 3*D^2 ≤ 4*s^2) :
    HighField X D s t := by
  have hs : 0.866*D ≤ s :=
    (sq_le_sq₀ (mul_nonneg (by norm_num) G.pos.le) G.positive.le).mp (by linarith only [h,sq_nonneg D])
  have ht : 0.732*D ≤ t := by linarith only [G.height,hs]
  have hw : D^2 ≤ 2*t^2 := by
    have hd := G.pos
    linarith only [(sq_le_sq₀ (by positivity) G.tpos.le).mpr ht,sq_nonneg D]
  refine ⟨⟨G,h,hw,fun _ _ _ => G.spine_mixed (H.eight G.toBad)⟩,?_⟩
  intro a b e B he y
  obtain ⟨x,hx,k,hn⟩ := H.side G.toTop B he y
  exact ⟨x,spine_sub hx,k,hn⟩
end

-- PinSectors
section
lemma Top.sector_long (G : Top X D s)
    (hu : u ∈ active X D) (ha : a ∈ active X D) (hx : x ∈ active X D) (hb : b ∈ active X D)
    (h : Spin e u a x) (k : Spin e u x b) (hua : s ≤ dist u a) (hub : s ≤ dist u b) :
    dist u x = D := by
  by_contra hn
  obtain ⟨y,hy,huy⟩ := active_support hu
  have hh := G.cap _ (active_sub hu) _ (active_sub hx) hn
  rcases G.pins_paired.toMutual.incline_dir hu ha hx hb h k
      ⟨y,hy,(hh.trans_lt G.gap).trans_eq huy.symm⟩ with hl|hl
  · exact hl.not_ge (hh.trans hua)
  exact hl.not_ge (hh.trans hub)

lemma Third.after_t (G : Third X D s t) (L : Step (active X D) e a b)
    (hab : t ≤ dist a b) (B : Base (active X D) a u)
    (hx : x ∈ active X D) (ha : a ≠ x) (hb : b ≠ x)
    (hax : dist a x < s) : Spin e a u x := by
  have hau := G.base_pin B
  have h₀ := G.cap_t (active_sub L.left) (active_sub hx) hax
  have hn : u ≠ x := by rintro rfl;linarith only [hau,hax,G.gap]
  apply (G.held.spin_or L.sign L.left B.right hx B.ne ha hn).resolve_right
  intro h
  have hk := hax.trans (G.gap.trans_eq hau.symm)
  rcases G.pins_paired.toMutual.incline_dir L.left L.right hx B.right (L.side hx ha hb)
    h ⟨u,B.right,hk⟩ with h'|h'
  · exact h'.not_ge (h₀.trans hab)
  exact h'.asymm hk

lemma Jump.at_t (J : Jump (active X D) e a b u v) (G : Third X D s t)
    (hab : t ≤ dist a b) (hx : x ∈ active X D) (ha : a ≠ x) (hb : b ≠ x) :
    s ≤ dist a x ∨ s ≤ dist b x := by
  by_contra! h
  have h₁ := G.after_t J.edge hab J.start.toBase hx ha hb h.1
  have h₂ := spin_neg.mp (G.after_t J.edge.rev (hab.trans_eq (dist_comm _ _))
    J.finish.toBase hx hb ha h.2)
  have h₃ := G.held.mid_spin J.edge.left J.edge.right J.start.right hx J.front h₁
  exact J.other.skip hx (G.held.mid_spin J.edge.right J.start.right hx J.finish.right h₃ h₂)

lemma HighField.sector_pair (G : HighField X D s t)
    (L : Step (active X D) e a b) (hx : x ∈ active X D) (hy : y ∈ active X D)
    (hax : dist a x = s) (hxy : dist x y = D) (hby : dist b y = D) (_hb : b ≠ x) :
    ∃ c ∈ active X D, c ≠ y ∧ dist x c = D := by
  have h₀ := G.pin_base (active_sub L.right) (active_sub hy) hby
  have hay := G.mixed (active_sub hx) (active_sub hy) (active_sub L.left) hxy
    ((dist_comm _ _).trans hax)
  have h₁ : Spin e a b y := L.side hy (by rintro rfl;exact G.gap.ne (hax.symm.trans ((dist_comm _ _).trans hxy))) h₀.ne
  have h₂ := (G.held.spin_or L.sign L.left hx hy (ne_of_length hax G.positive)
    h₁.ac (ne_of_length hxy G.pos)).resolve_right (fun h => (G.lt.trans G.gap).not_ge
      ((G.sector_long hy hx L.left L.right h.rot h₁.rot.rot
        (G.gap.le.trans_eq (hxy.symm.trans (dist_comm _ _)))
        (G.gap.le.trans_eq (hby.symm.trans (dist_comm _ _)))).symm.trans_le hay))
  obtain ⟨c,hc,h₃,hca⟩ := G.space h₀.flip L.sign a
  have h₄ := G.held.mid_spin L.right hy hc L.left h₃.rot.rot
    (L.side hc hca.symm h₃.bc.symm).rot
  have h₅ := G.held.mid_spin L.left hx hy hc h₂ h₄.rot.rot
  have h₆ := (G.held.spin L.left hx hy hc h₂ h₄.rot.rot).rot
  exact ⟨c,hc,h₃.ab.symm,G.sector_long hx hy hc L.left h₅ h₆
    (G.gap.le.trans_eq hxy.symm) (hax.ge.trans_eq (dist_comm _ _))⟩
end

-- SpineSparse
section
namespace HighField
variable (G : HighField X D s t)
include G

lemma two_centers_cover (hz : z ∈ rest X D) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = s) (hzb : dist z b = s) (h : t ≤ dist a b)
    (hx : x ∈ X) (hy : y ∈ X) (hxy : dist x y = D) :
    dist a x = D ∨ dist a y = D ∨ dist b x = D ∨ dist b y = D := by
  have h₁ := (G.rest_limit hz hx).trans_lt G.gap
  have h₂ := (G.rest_limit hz hy).trans_lt G.gap
  exact ((G.cover (rest_sub hz) ha hb hza hzb h hx hy hxy).resolve_left h₁.ne).resolve_left h₂.ne

lemma sector_ban (L : Step (active X D) e a b) (hz : z ∈ rest X D)
    (hza : dist z a = s) (hzb : dist z b = s) (h : t ≤ dist a b)
    (hx : x ∈ active X D) (hb : b ≠ x) (hbx : dist b x ≠ D) (hax : dist a x = s) : False := by
  have hx' := active_sub hx
  have ha' := active_sub L.left
  have hb' := active_sub L.right
  have k (u : Pt) (hu : u ∈ X) (hxu : dist x u = D) : dist b u = D := by
    have h₀ : dist a u ≠ D := ((dist_comm _ _).trans_lt
      ((G.mixed hx' hu ha' hxu ((dist_comm _ _).trans hax)).trans_lt (G.lt.trans G.gap))).ne
    exact (((G.two_centers_cover hz ha' hb' hza hzb h hx' hu hxu).resolve_left
      (hax.trans_ne G.gap.ne)).resolve_left h₀).resolve_left hbx
  obtain ⟨y,hy,hxy⟩ := active_support hx
  have hby := k _ (active_sub hy) hxy
  obtain ⟨c,hc,hn,hxc⟩ := G.sector_pair L hx hy hax hxy hby hb
  exact G.no_four hb' hx' (active_sub hc) (active_sub hy) hb hn
    (k _ (active_sub hc) hxc) hby hxc hxy

lemma no_shared_fan (H : LargeSpine X D) (hz : z ∈ rest X D) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = s) (hzb : dist z b = s) (h : t ≤ dist a b)
    (P : Base (active X D) u a) (Q : Base (active X D) u b) : False := by
  let A := shell (spine X D) a D
  let B := shell (spine X D) b D
  have hu := G.hubs_spine (hub_of (active_sub P.left) ha hb (dist_pos.mp (G.tpos.trans_le h))
    (G.base_pin P) (G.base_pin Q))
  have h₀ : 0 < (A ∩ B).card := card_pos.mpr ⟨u,mem_inter.mpr
    ⟨mem_shell.mpr ⟨hu,G.base_pin P.flip⟩,mem_shell.mpr ⟨hu,G.base_pin Q.flip⟩⟩⟩
  have hn : (A ∪ B).card ≤ 3 := by
    have := card_union_add_card_inter A B
    have h₁ : A.card ≤ 2 := G.spine_two ha
    have h₂ : B.card ≤ 2 := G.spine_two hb
    omega
  obtain ⟨x,hx,y,hy,hxy,h₁,h₂⟩ := H _ hn
  simp only [A,B,mem_union,mem_shell,hx,hy,true_and,not_or] at h₁ h₂
  rcases G.two_centers_cover hz ha hb hza hzb h (spine_X hx) (spine_X hy) hxy with k|k|k|k
  · exact h₁.1 k
  · exact h₂.1 k
  · exact h₁.2 k
  exact h₂.2 k

lemma sparse_room (H : LargeSpine X D) : SparseSupport X D s t := by
  intro z a b hz ha hb hza hzb
  by_contra! h
  have HS := H.spare G.toTop
  have va : a ∈ active X D := Classical.byContradiction fun hn =>
    (G.center_inside HS hz hb (mem_rest.mpr ⟨ha,hn⟩) hzb hza).not_ge (h.trans_eq (dist_comm _ _))
  have vb : b ∈ active X D := Classical.byContradiction fun hn =>
    (G.center_inside HS hz ha (mem_rest.mpr ⟨hb,hn⟩) hza hzb).not_ge h
  obtain ⟨_,S⟩ := G.join_s hz va vb (dist_pos.mp (G.tpos.trans_le h)) hza hzb
  rcases S.fan_or_step with ⟨_,P,Q⟩|L
  · exact G.no_shared_fan H hz ha hb hza hzb h P Q
  rcases G.pins_paired.shared L with ⟨_,P,Q⟩|⟨u,v,J⟩
  · exact G.no_shared_fan H hz ha hb hza hzb h P.toBase.flip Q.toBase.flip
  let A := insert a (insert b (shell (spine X D) a D ∪ shell (spine X D) b D))
  have hs : A.card ≤ 6 := (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans
      (Nat.add_le_add (G.spine_two ha) (G.spine_two hb))))))
  have h₁ : ¬ spine X D ⊆ A := fun k => by
    have := (H.eight G.toBad).trans ((card_le_card k).trans hs)
    omega
  obtain ⟨x,hx,hn⟩ := not_subset.mp h₁
  simp only [A,mem_insert,mem_union,mem_shell,hx,true_and,not_or] at hn
  obtain ⟨hxa,hxb,hax,hbx⟩ := hn
  rcases J.at_t G.toThird h (spine_sub hx) (Ne.symm hxa) (Ne.symm hxb) with k|k
  · exact G.sector_ban L hz hza hzb h (spine_sub hx) (Ne.symm hxb) hbx
      ((G.cap _ ha _ (spine_X hx) hax).antisymm k)
  exact G.sector_ban L.rev hz hzb hza (h.trans_eq (dist_comm _ _)) (spine_sub hx)
    (Ne.symm hxa) hax ((G.cap _ hb _ (spine_X hx) hbx).antisymm k)

end HighField
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- PairSpan
section
lemma FanEnds.pair_ratio (F : FanEnds X D s a b c) (K : FanEnds X D s b a d) :
    2*D*cos ((fanAngle (active X D) a+fanAngle (active X D) b)/2) ≤ D+s := by
  have L : FanEdge X D (dist c d) a b c d :=
    ⟨F.xu,F.xa,F.xc,K.xc,F.ua,F.uc,K.uc,rfl,F.ne.symm,K.ne.symm⟩
  have h : dist c d^2 = D^2*(3 - 2*cos (fanAngle (active X D) a) -
      2*cos (fanAngle (active X D) b) +
      2*cos (fanAngle (active X D) a+fanAngle (active X D) b)) := by
    rw [F.angle,K.angle]
    exact L.length F.toTop
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ (fanAngle (active X D) a+fanAngle (active X D) b)/2 by
      linarith only [F.angles.1,K.angles.1])
    (show π/2 ≤ π by linarith only [pi_pos]) (by linarith only [F.angles.2,K.angles.2,pi_pos])
  rw [cos_pi_div_two] at hc
  have hh := mul_le_mul_of_nonneg_left (half_angle_lb hc) (sq_nonneg D)
  rw [← h,← mul_pow] at hh
  have hl : D*(2*cos ((fanAngle (active X D) a+fanAngle (active X D) b)/2)-1) ≤ s := by
    nlinarith only [hh,sq_cap (F.diagonal K),F.positive]
  linarith only [hl]

lemma cos_quarter_est {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1) :
    2*(2*(1-(x/2)^2/8)^2-1)^2-1 ≤ cos x := by
  have h := cos_lower (by linarith : 0 ≤ x/2) le_rfl (by linarith)
  have hk : (0:ℝ) ≤ 2*(1-(x/2)^2/8)^2-1 := by
    have h₀ : (31:ℝ)/32 ≤ 1-(x/2)^2/8 := by
      linarith only [(sq_le_sq₀ hx zero_le_one).mpr hh]
    linarith only [(sq_le_sq₀ (by norm_num) (le_trans (by norm_num) h₀)).mpr h₀]
  have he := (sq_le_sq₀ hk (hk.trans h)).mpr h
  have hr := cos_two_mul (x/2)
  rw [show 2*(x/2)=x by ring] at hr
  linarith only [he,hr]

lemma Top.pair_floor (T : Top X D s) (hs : s ≤ 0.875*D)
    (ha : a ∈ hubs X D) (hb : b ∈ hubs X D) (hab : dist a b = D) :
    0.7106*D ≤ widthD X D a + widthD X D b := by
  obtain ⟨c,F⟩ := T.another_end ha (T.hub_visible hb hab)
  obtain ⟨d,K⟩ := T.another_end hb (T.hub_visible ha ((dist_comm _ _).trans hab))
  have h : 0.9375 < cos 0.3553 := by
    linarith only [cos_quarter_est (by norm_num : (0:ℝ) ≤ 0.3553) (by norm_num)]
  have hh : 0.3553 ≤ (fanAngle (active X D) a+fanAngle (active X D) b)/2 := by
    by_contra! k
    have hc := cos_le_cos_of_nonneg_of_le_pi (by linarith only [F.angles.1,K.angles.1])
      (by linarith only [pi_gt_three]) k.le
    linarith only [F.pair_ratio K,mul_lt_mul_of_pos_left (h.trans_le hc) T.pos,hs]
  unfold widthD
  linarith only [mul_le_mul_of_nonneg_left hh T.pos.le]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- PriceCover
section
lemma Forest.price_cover (F : Forest X D) (hd : 0 < D)
    (f : Pt → ℝ) (r : ℝ) (hc : C ⊆ X)
    (h : ∀ a ∈ C, 0 ≤ f a)
    (k : ∀ a ∈ C, ∀ b ∈ C, dist a b = D → r ≤ f a + f b) :
    ∃ A ⊆ C, VertexCoverD C D A ∧ (A.card:ℝ)*r ≤ ∑ a ∈ C, f a := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases hn : C.Nonempty
    · obtain ⟨a,ha,h₀⟩ := F C hc hn
      let R := insert a (shell C a D)
      have hr : R ⊆ C := insert_subset ha shell_sub
      have he : a ∈ R := mem_insert_self _ _
      have hs : C \ R ⊂ C := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h ha)).2 he⟩
      obtain ⟨B,hb,hk,hi⟩ := ih _ hs (sdiff_subset.trans hc)
        (fun x hx => h x (sdiff_subset hx))
        (fun x hx y hy => k x (sdiff_subset hx) y (sdiff_subset hy))
      have hcov : VertexCoverD C D (B ∪ shell C a D) := by
        intro x y hx hy hxy
        by_cases hp : x ∈ shell C a D
        · exact .inl (mem_union_right _ hp)
        by_cases hq : y ∈ shell C a D
        · exact .inr (mem_union_right _ hq)
        have hxa : x ≠ a := by rintro rfl;exact hq (mem_shell.mpr ⟨hy,hxy⟩)
        have hya : y ≠ a := by
          rintro rfl
          exact hp (mem_shell.mpr ⟨hx,(dist_comm _ _).trans hxy⟩)
        exact (hk (mem_sdiff.mpr ⟨hx,by simp [R,hxa,hp]⟩)
          (mem_sdiff.mpr ⟨hy,by simp [R,hya,hq]⟩) hxy).imp (mem_union_left _) (mem_union_left _)
      refine ⟨_,union_subset (hb.trans sdiff_subset) shell_sub,hcov,?_⟩
      have hdis : Disjoint B (shell C a D) := disjoint_left.mpr
        (fun _ hx hy => (mem_sdiff.mp (hb hx)).2 (mem_insert_of_mem hy))
      rw [card_union_of_disjoint hdis,Nat.cast_add,add_mul,← sum_sdiff hr]
      apply add_le_add hi
      by_cases ht : (shell C a D).Nonempty
      · obtain ⟨b,hb⟩ := ht
        have heq : shell C a D = {b} := eq_of_subset_of_card_le
          (singleton_subset_iff.mpr hb) (by rwa [card_singleton]) |>.symm
        have hn := ne_of_length (mem_shell.mp hb).2 hd
        have he : ∑ x ∈ R, f x = f a + f b := by simp [R,heq,hn]
        rw [he,heq,card_singleton,Nat.cast_one,one_mul]
        exact k a ha b (shell_sub hb) (mem_shell.mp hb).2
      rw [not_nonempty_iff_eq_empty.mp ht,card_empty,Nat.cast_zero,zero_mul]
      exact sum_nonneg fun _ hx => h _ (hr hx)
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨∅,Subset.rfl,by simp [VertexCoverD],by simp⟩
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- LargeScale
section
lemma Top.spine_restrict (T : Top X D s) (ha : A ⊆ hubs X D) :
    distMult (spine X D \ A) D + 2*A.card =
      (hubs X D).card + components X D + distMult A D := by
  have hs := ha.trans T.hubs_spine
  have hh := between_sum (spine X D) A A D hs
  have hk : betweenCount A (spine X D) D = A.card * 2 := by
    calc
      _ = ∑ _ ∈ A, 2 := sum_congr rfl (fun _ hx => by
        rw [T.spine_neighbors (hubs_X (ha hx)),T.ends_card (ha hx)])
      _ = _ := by simp
  rw [between_self _ T.pos,between_comm (spine X D \ A),between_comm (spine X D),hk] at hh
  have he := split_mult hs T.pos
  rw [T.spine_edges] at he
  omega

lemma LargeSpine.internal (H : LargeSpine X D) (G : HighThird X D s t)
    (ha : A ⊆ hubs X D) (hc : VertexCoverD (hubs X D) D A) :
    4 ≤ A.card + components X D := by
  have h₁ := hc.edge_count G.pos ha
  have h₂ : betweenCount A (hubs X D) D ≤ A.card * 2 :=
    bound_between (fun x _ => G.hubs_two x)
  have h₃ := H.size G.toTop
  have h₄ := G.hub_edges
  have h₅ := G.few_components
  by_contra! hn
  have hk : distMult (hubs X D \ A) D = 0 := by
    apply empty_mult G.pos
    intro x hx y hy hxy
    exact (hc (sdiff_subset hx) (sdiff_subset hy) hxy).elim (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2
  have he := G.spine_restrict (show hubs X D \ A ⊆ hubs X D from sdiff_subset)
  have := card_sdiff_add_card_eq_card ha
  obtain ⟨x,hx,y,hy,hxy,hx',hy'⟩ := H (hubs X D \ A) (by omega)
  have hi := mult_nonzero G.pos (mem_sdiff.mpr ⟨hx,hx'⟩) (mem_sdiff.mpr ⟨hy,hy'⟩) hxy
  omega

lemma LargeSpine.scale (H : LargeSpine X D) (G : HighThird X D s t) : 0.875*D < s := by
  by_contra! h
  have hd := G.pos
  have hcos : 0.875 < cos 0.505 := by
    linarith only [cos_quarter_est (by norm_num : (0:ℝ) ≤ 0.505) (by norm_num)]
  have hs : s < D*cos 0.505 := by linarith only [h,mul_lt_mul_of_pos_left hcos hd]
  have he := G.span_floor (by norm_num : (0:ℝ) ≤ 0.505) (by linarith only [pi_gt_three]) hs
  obtain ⟨A,ha,hc,hw⟩ := G.toBad.forest.price_cover G.pos (widthD X D) (0.7106*D)
    hubs_X (fun a _ => widthD_nonneg a G.pos) (fun _ ha _ hb => G.pair_floor h ha hb)
  have h₁ : (4:ℝ) ≤ A.card + (components X D:ℝ) := by exact_mod_cast H.internal G ha hc
  have h₂ : (1:ℝ) ≤ components X D := by exact_mod_cast G.positive_components
  linarith only [he,hw,mul_le_mul_of_nonneg_right h₁ hd.le,mul_le_mul_of_nonneg_right h₂ hd.le,
    mul_lt_mul_of_pos_right pi_lt_d20 hd,hd]

lemma LargeSpine.high_field (H : LargeSpine X D) (G : HighThird X D s t) :
    HighField X D s t := by
  have hd := G.pos
  apply H.field G
  linarith only [(sq_lt_sq₀ (by positivity) G.positive.le).mpr (H.scale G),sq_nonneg D]

theorem LargeSpine.weak_wide (H : LargeSpine X D) (G : HighThird X D s t) (M : Minimal X l) :
    WeakWide X D s t l := by
  have K := H.high_field G
  have F : HighSmall X D s t l := ⟨K,M⟩
  exact ⟨⟨F,F.room_weak (H.spare G.toTop),K.sparse_room H⟩,
    by linarith only [G.height,H.scale G]⟩
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
open Real
-- SharpProfile
section
namespace ArcProfile
variable {h : ℝ} (A : ArcProfile D s t h)
include A
lemma large_squared (hs : 0.875*D < s) (hr : 12*(s^2-t^2) ≤ 7*(D^2-s^2)) :
    (5/12)*D^2-0.635*(D^2-s^2) ≤ h^2 := by
  obtain ⟨hh,p,q,g,R,hg,he,hf⟩ := A
  have h₀ := sub_pos.mpr ((sq_lt_sq₀ R.mid.le R.pos.le).mpr R.gap)
  have hp := R.positive
  have hq := R.hq
  have h₁ : g ≤ p*h := by
    apply (sq_le_sq₀ hg.le (by positivity)).mp
    rw [mul_pow,R.outer]
    linarith only [he,mul_pos h₀ (sq_pos_of_pos hh),sq_nonneg (D^2-s^2)]
  have h₂ : D^2*(D^2-2*s^2+t^2) ≤ p*(p-q)*((D^2-s^2)+2*h^2) := by
    linarith only [hf,mul_le_mul_of_nonneg_left h₁ (mul_pos R.diff hh).le]
  have hD := R.pos
  by_cases K : 0.42*D^2 ≤ h^2
  · linarith only [K,h₀,sq_nonneg D]
  have h₃ : D^2 ≤ 1.125*p^2 := by linarith only [K,R.outer,sq_nonneg D]
  have hq' : 0.8*p ≤ q := by
    apply (sq_le_sq₀ (by positivity) hq).mp
    linarith only [R.outer,R.inner,K,(sq_lt_sq₀ (by positivity) R.mid.le).mpr hs,sq_nonneg D]
  have h₄ : D^2*(p-q) ≤ 0.625*p*(D^2-s^2) := by
    linarith only [mul_le_mul_of_nonneg_right h₃ R.diff.le,
      mul_le_mul_of_nonneg_left hq' (mul_nonneg hp.le R.diff.le),congrArg (fun r => p*r) R.outer,
      congrArg (fun r => p*r) R.inner]
  have h₅ : 5*D^2*(p+q) ≤ 12*p*(D^2-s^2+2*h^2) := by
    apply le_of_mul_le_mul_left _ h₀
    have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show 5*(D^2-s^2) ≤ 12*(D^2-2*s^2+t^2) by linarith only [hr]) (sq_nonneg D))
      (add_nonneg hp.le hq)
    linarith only [hh',mul_le_mul_of_nonneg_right h₂ (add_nonneg hp.le hq),
      congrArg (fun r => p*(D^2-s^2+2*h^2)*r) R.outer,
      congrArg (fun r => p*(D^2-s^2+2*h^2)*r) R.inner]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₄,h₅,mul_pos hp h₀]

lemma large_linear (hs : 0.875*D < s) (hr : 12*(s^2-t^2) ≤ 7*(D^2-s^2)) :
    0.645*D^2-0.55*(D^2-s^2) ≤ D*h := by
  have hb := A.large_squared hs hr
  obtain ⟨hh,p,q,g,R,_⟩ := A
  have hD := R.pos
  have h₀ := sub_pos.mpr ((sq_lt_sq₀ R.mid.le R.pos.le).mpr R.gap)
  have h₁ : D^2-s^2 ≤ 0.235*D^2 := by
    linarith only [(sq_lt_sq₀ (by positivity) R.mid.le).mpr hs,sq_nonneg D]
  apply (sq_le_sq₀ (by linarith only [h₁,sq_nonneg D]) (mul_nonneg hD.le hh.le)).mp
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg D),
    mul_le_mul_of_nonneg_right h₁ h₀.le,mul_nonneg (sq_nonneg D) h₀.le,sq_nonneg (D^2)]

end ArcProfile

namespace Top
variable (G : Top X D s) (hs : 0.875*D < s)
include G hs

lemma p_limit : D^2-s^2 ≤ 0.235*D^2 := by
  have hD := G.pos
  linarith only [(sq_lt_sq₀ (by positivity) G.positive.le).mpr hs,sq_nonneg D]

lemma sharp_side (hb : 0.645*D^2-0.55*(D^2-s^2) ≤ D*r) :
    √(D^2-s^2) < r := by
  have hd := G.pos
  have h₀ : 0 < D^2-s^2 := sub_pos.mpr ((sq_lt_sq₀ G.positive.le hd.le).mpr G.gap)
  have h₁ : √(D^2-s^2) < 0.5*D := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [sq_sqrt h₀.le]
    linarith only [G.p_limit hs,h₀]
  apply h₁.trans_le
  apply le_of_mul_le_mul_left _ hd
  linarith only [G.p_limit hs,hb,sq_nonneg D]

end Top
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- SharpJoint
section
namespace DoubleWay
variable (H : DoubleWay X D s t a p b q) (G : HighField X D s t)
  (J : Jump (outer X D s) e a p b q) (hj : 0.875*D < s)
include H G J hj

lemma side_sharp (h : 0 < wayCost X D s t a b) :
    a ∈ profileHubs X D s t ∧ 0.645*D^2-0.55*(D^2-s^2) ≤ D*dist b q := by
  obtain ⟨c,z,y,w,F,W,_⟩ := clash_witness (pos_way h)
  obtain ⟨_,v,_,hv,_⟩ := H.pair
  obtain ⟨h₁,h₂,h₃⟩ := F.center_length G W J H.aq ⟨v,hv⟩
  have R := F.forest_profile G H.aq h₁ h₂ h₃
  exact ⟨mem_filter.mpr ⟨F.hub,b,c,z,F.toFixedCorner,R⟩,h₁.symm ▸ R.large_linear hj (H.ratio G J)⟩

lemma same_end_room (h : 0 < wayCost X D s t a b) : 0 < wayCost X D s t p q := by
  have k := H.last
  unfold endCost at k
  rcases cost_split k with k|k
  · exact k
  have h₁ := (H.side_sharp G J hj h).2
  have h₂ := (H.rev.swap.side_sharp G J.rev.swap hj k).2
  rw [dist_comm p a] at h₂
  have hh := mul_lt_mul (G.sharp_side hj h₂) (G.sharp_side hj h₁).le
    (sqrt_pos.mpr (sub_pos.mpr ((sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap))) dist_nonneg
  rw [← sq,sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ G.positive.le G.pos.le).mpr G.gap.le)),
    (H.trapezoid G J).product] at hh
  exact (lt_irrefl _ hh).elim

end DoubleWay

namespace HighField
variable (G : HighField X D s t) (hj : 0.875*D < s)
include G hj

lemma dual_bound_room :
    (dualLead X D s t).card ≤
      (insideNext (active X D) (profileHubs X D s t) \ commonNext (active X D) (profileHubs X D s t)).card := by
  apply relation_bound (fun m a => m.1 = a)
  · rintro ⟨a,p⟩ h
    obtain ⟨b,q,J,H⟩ := dual_witness (mem_filter.mp h).1
    have ha := ((dualLead_mem J).mp h).2
    have hp := H.same_end_room G J hj ha
    have K := H.restrict G J
    exact ⟨a,mem_sdiff.mpr ⟨mem_insideNext K.edge (H.side_width G J ha).1
      (H.rev.side_width G J.rev hp).1,K.no_common⟩,rfl⟩
  intro m hm n hn _ _ h k
  exact jumps_fst (dual_sub (mem_filter.mp hm).1) (dual_sub (mem_filter.mp hn).1) (h.trans k.symm)

lemma joint_limit_room (h : (dualJumps X D s t 1).Nonempty) :
    (claims X D s t).card + (dualLead X D s t).card < (profileHubs X D s t).card := by
  obtain ⟨⟨a,p⟩,h⟩ := h
  obtain ⟨b,q,J,H⟩ := dual_witness h
  have hn := card_pos.mp (show 0 < (profileHubs X D s t).card by
    have := H.two G J
    omega)
  have := G.hub_step_limit profile_sub hn
  have := G.dual_bound_room hj
  have := G.claims_next G.profiled
  have h₀ := card_sdiff_add_card_eq_card (show commonNext (active X D) (profileHubs X D s t) ⊆
    insideNext (active X D) (profileHubs X D s t) from filter_subset _ _)
  omega

end HighField

lemma Top.gap_sharp (G : Top X D s) (hs : 0.875*D < s)
    (hr : 0 ≤ r) (hl : 0 ≤ l) (he : r*l = D^2-s^2)
    (h : 0.645*D^2-0.55*(D^2-s^2) ≤ D*r) :
    0.645*D^2+(D^2-s^2) ≤ D*(r+l) := by
  have hd := G.pos
  by_cases hu : r ≤ 0.645*D
  · linarith only [he,h,mul_le_mul_of_nonneg_right hu hl,mul_nonneg hd.le hl]
  have hv : 1.55*l ≤ D := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [he,G.p_limit hs,mul_le_mul_of_nonneg_right (le_of_not_ge hu) hl,sq_nonneg D]
  linarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hu)) (sub_nonneg.mpr hv),he,
    mul_nonneg hd.le hl,mul_nonneg hr hl]

lemma DoubleWay.sharp_gap (H : DoubleWay X D s t a p b q)
    (G : HighField X D s t) (J : Jump (outer X D s) 1 a p b q)
    (hs : 0.875*D < s) :
    0.645*D^2+(D^2-s^2) ≤ D*(D*separationAngle (active X D) a) := by
  have K := H.restrict G J
  have hab := G.base_pin K.start.toBase
  have hpq := G.base_pin K.finish.toBase
  have h₁ := along_eq a b q
  have h₂ := along_eq a p b
  rw [hab,H.aq] at h₁
  rw [hab,dist_comm p b,H.bp] at h₂
  have h := (H.trapezoid G J).product
  have h₃ : dist a p+dist b q ≤ D*separationAngle (active X D) a := by
    apply le_of_sq_le_sq _ (mul_nonneg G.pos.le K.gap_positive)
    linarith only [K.gap_cos hab hpq,h₁,h₂,h,
      mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=separationAngle (active X D) a))
        (sq_nonneg D)]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₃ G.pos.le)
  have hh := H.first
  unfold endCost at hh
  rcases cost_split hh with k|k
  · rw [add_comm (dist a p)]
    rw [mul_comm (dist a p)] at h
    exact G.gap_sharp hs dist_nonneg dist_nonneg h (H.side_sharp G J hs k).2
  exact G.gap_sharp hs dist_nonneg dist_nonneg h (H.swap.side_sharp G J.swap hs k).2
end

-- SharpSum
section
lemma Top.benefit_one (T : Top X D s) (ha : a ∈ active (hubs X D) D) :
    (D^2-s^2)/2 ≤ D*widthD X D a := by
  obtain ⟨b,hb,hab⟩ := active_support ha
  obtain ⟨c,F⟩ := T.another_end (active_sub ha) (T.hub_visible (active_sub hb) hab)
  obtain ⟨d,H⟩ := T.another_end (active_sub hb) (T.hub_visible (active_sub ha) ((dist_comm _ _).trans hab))
  linarith only [F.benefit H,mul_le_mul F.chord (T.bound _ H.xa _ H.xc) dist_nonneg
    (widthD_nonneg _ T.pos)]

lemma Top.active_hubs (G : Top X D s) :
    distMult (hubs X D) D ≤ (active (hubs X D) D).card ∧
      (0 < distMult (hubs X D) D → distMult (hubs X D) D < (active (hubs X D) D).card) := by
  rw [← active_eq (hubs X D) D]
  by_cases h : (active (hubs X D) D).Nonempty
  · have := G.toBad.forest.strict G.pos (active_sub.trans hubs_X) h
    exact ⟨this.le,fun _ => this⟩
  rw [not_nonempty_iff_eq_empty.mp h,empty_mult G.pos (by simp)]
  simp

namespace HighField
variable (G : HighField X D s t)
include G

lemma sharp_sum (hs : 0.875*D < s) (h : (dualJumps X D s t 1).Nonempty)
    {k m : ℕ} (hk : k ≤ (profileHubs X D s t).card)
    (hm : m = 0 ∨ k+m ≤ (active (hubs X D) D).card) :
    k*(0.645*D^2-0.55*(D^2-s^2)) + m*((D^2-s^2)/2) ≤ D*(∑ a ∈ hubs X D, widthD X D a) := by
  obtain ⟨⟨a,p⟩,h⟩ := h
  obtain ⟨b,q,J,H⟩ := dual_witness h
  obtain ⟨W,hW,hw⟩ := exists_subset_card_eq hk
  have hu : W ⊆ hubs X D := hW.trans profile_sub
  have hv : ∀ x ∈ W, 0.645*D^2-0.55*(D^2-s^2) ≤ D*widthD X D x := by
    intro x hx
    obtain ⟨_,i,j,z,F,R⟩ := mem_filter.mp (hW hx)
    exact (R.large_linear hs (H.ratio G J)).trans (mul_le_mul_of_nonneg_left F.ends.chord G.pos.le)
  have h₁ := sum_le_sum hv
  rw [sum_const,nsmul_eq_mul,hw,← mul_sum] at h₁
  have hl : m ≤ (active (hubs X D) D \ W).card := by
    have := card_le_card (show active (hubs X D) D ⊆ (active (hubs X D) D \ W) ∪ W from
      fun x hx => by
        by_cases hx' : x ∈ W
        · exact mem_union_right _ hx'
        exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hx'⟩))
    have := card_union_le (active (hubs X D) D \ W) W
    omega
  obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq hl
  have h₂ := sum_le_sum (s:=Y) fun _ hx => G.benefit_one (sdiff_subset (hY hx))
  rw [sum_const,nsmul_eq_mul,hy,← mul_sum] at h₂
  have hh := sum_le_sum_of_subset_of_nonneg (show Y ⊆ hubs X D \ W from
    fun _ hx => mem_sdiff.mpr ⟨active_sub (sdiff_subset (hY hx)),(mem_sdiff.mp (hY hx)).2⟩)
    (f:=widthD X D) (fun a _ _ => widthD_nonneg a G.pos)
  rw [← sum_sdiff hu (f:=widthD X D),mul_add,add_comm (D*_)]
  exact add_le_add h₁ (h₂.trans (mul_le_mul_of_nonneg_left hh G.pos.le))

end HighField
end

-- SharpDual
section
def sharpSeams (X : Finset Pt) (D s : ℝ) :=
  (seams (active X D) 1).filter (fun m => (0.645*D^2+(D^2-s^2)) ≤ D*(D*separationAngle (active X D) m.1))

namespace HighField
variable (G : HighField X D s t)
variable (hw : 0.875*D < s)
include G hw

lemma dual_sharp : (dualJumps X D s t 1).card ≤ (sharpSeams X D s).card := by
  apply relation_bound (fun m n => m.1 = n.1)
  · rintro ⟨a,p⟩ h
    obtain ⟨b,q,J,H⟩ := dual_witness h
    exact ⟨(a,b),mem_filter.mpr ⟨mem_seams.mpr (H.restrict G J).seam,H.sharp_gap G J hw⟩,rfl⟩
  intro m hm n hn _ _ h k
  exact jumps_fst (dual_sub hm) (dual_sub hn) (h.trans k.symm)

lemma sharp_span {k m : ℕ} (hk : k+m ≤ 2*components X D)
    (hl : k ≤ (dualJumps X D s t 1).card) :
    2*D*(∑ a ∈ hubs X D, widthD X D a) + k*(0.645*D^2+(D^2-s^2)) + m*(D^2-s^2) ≤ 2*π*D^2 := by
  obtain ⟨W,hW,hk'⟩ := exists_subset_card_eq (hl.trans (G.dual_sharp hw))
  have hs : W ⊆ seams (active X D) 1 := hW.trans (filter_subset _ _)
  let f : Pt × Pt → ℝ := fun m => D*(D*separationAngle (active X D) m.1)
  have h₁ : ∀ m ∈ W, (0.645*D^2+(D^2-s^2)) ≤ f m :=
    fun _ hm => (mem_filter.mp (hW hm)).2
  have h₀ := sub_nonneg.mpr ((sq_le_sq₀ G.positive.le G.pos.le).mpr G.gap.le)
  have h₂ : ∀ m ∈ seams (active X D) 1 \ W, D^2-s^2 ≤ f m := by
    intro n hn
    unfold f
    linarith only [mul_le_mul_of_nonneg_left (G.seam_width (mem_seams.mp (mem_sdiff.mp hn).1)) G.pos.le,
      mul_le_mul_of_nonneg_right G.slant (sqrt_nonneg (D^2-s^2)),sq_sqrt h₀,h₀]
  have h₃ := sum_le_sum h₁
  have h₄ := sum_le_sum h₂
  rw [sum_const,nsmul_eq_mul,hk'] at h₃
  rw [sum_const,nsmul_eq_mul] at h₄
  have h₅ := card_sdiff_add_card_eq_card hs
  rw [G.component_count (by norm_num : (1:ℝ)^2=1),hk'] at h₅
  have h₆ : (m:ℝ) ≤ (seams (active X D) 1 \ W).card := by
    exact_mod_cast (show m ≤ (seams (active X D) 1 \ W).card by omega)
  have h₇ := sum_sdiff hs (f:=f)
  have h₈ : k*(0.645*D^2+(D^2-s^2)) + m*(D^2-s^2) ≤ ∑ m ∈ seams (active X D) 1, f m := by
    linarith only [h₃,h₄,h₇,mul_le_mul_of_nonneg_right h₆ h₀]
  have hu := sum_le_sum_of_subset_of_nonneg (show hubs X D ⊆ active X D from hubs_pin)
    (f:=widthD X D) (fun a _ _ => widthD_nonneg a G.pos)
  unfold widthD at hu ⊢
  unfold f at h₈
  rw [← mul_sum,← mul_sum] at hu
  rw [← mul_sum,← mul_sum] at h₈
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hu G.pos.le,h₈,congrArg (fun r => D^2*r) G.pins_paired.full_turn]

lemma no_sharp_four (h : (dualJumps X D s t 1).Nonempty) :
    (dualJumps X D s t 1).card < 4 := by
  have hu : (dualJumps X D s t 1).card ≤ 2*components X D := by
    have k := card_le_card (show sharpSeams X D s ⊆ seams (active X D) 1 from filter_subset _ _)
    rw [G.component_count (by norm_num : (1:ℝ)^2=1)] at k
    exact (G.dual_sharp hw).trans k
  by_contra! hn
  have := dual_both X D s t
  have := G.joint_limit_room hw h
  have h₁ := G.sharp_sum hw h (k:=3) (m:=0) (by omega) (.inl rfl)
  have h₂ := G.sharp_span hw (k:=4) (m:=0) (by omega) hn
  push_cast at h₁ h₂
  linarith only [h₁,h₂,mul_lt_mul_of_pos_right pi_lt_d20 (sq_pos_of_pos G.pos),
    (sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap,sq_nonneg D]

end HighField

lemma HighField.dual_limit_room (G : HighField X D s t) (H : LargeSpine X D)
    (h : (dualJumps X D s t 1).Nonempty) :
    (dualJumps X D s t 1).card = 2 ∧ (claims X D s t).card ≤ 1 := by
  have hw := H.scale G.toHighThird
  have hn := card_pos.mpr h
  have ha := G.no_sharp_four hw h
  have hb := dual_both X D s t
  have hc := G.joint_limit_room hw h
  have h₂ : 2 ≤ (dualJumps X D s t 1).card := by omega
  refine ⟨by omega,?_⟩
  by_contra! hk
  have hp : 4 ≤ (profileHubs X D s t).card := by omega
  have hd := mul_lt_mul_of_pos_right pi_lt_d20 (sq_pos_of_pos G.pos)
  have hl := G.p_limit hw
  by_cases hj : 2 ≤ components X D
  · have h₁ := G.sharp_sum hw h hp (m:=0) (.inl rfl)
    have h₃ := G.sharp_span hw (m:=2) (by omega) h₂
    push_cast at h₁ h₃
    linarith only [h₁,h₃,hd,hl,sq_nonneg D]
  have ho := H.size G.toTop
  have hi := G.hub_edges
  have he := G.active_hubs.2 (by omega)
  have h₁ := G.sharp_sum hw h hp (m:=2) (.inr (by omega))
  have hu := G.positive_components
  have h₃ := G.sharp_span hw (m:=0) (by omega) h₂
  push_cast at h₁ h₃
  linarith only [h₁,h₃,hd,hl,sq_nonneg D]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

variable {α β : ℝ}
-- RoomPattern
section
lemma HighField.no_dual_room (G : HighField X D s t) (H : LargeSpine X D)
    (P : AnglePattern X D s t l α α) : dualJumps X D s t 1 = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨a,p⟩ ha
  obtain ⟨b,q,J,F⟩ := dual_witness ha
  have hs := H.scale G.toHighThird
  have hd := P.pos
  have h₁ := P.profile.large_squared hs (F.ratio G J)
  rw [fanChord_sq] at h₁
  linarith only [h₁,P.p_limit hs,mul_lt_mul_of_pos_left hs hd,
    congrArg (fun x => D*x) (P.equal_ratio rfl),sq_pos_of_pos hd]

lemma WeakWide.equal_angle (P : WeakWide X D s t l) (H : LargeSpine X D)
    (hn : NoMarker X D s t) : ∃ α, AnglePattern X D s t l α α := by
  have hk : MarkerLimit X D s t := Or.inr hn
  have hd := P.dual_limit_room H
  have hf : (claims X D s t).Nonempty := by
    have h := P.improved hk (show (1:ℝ)^2=1 by norm_num)
    apply card_pos.mp
    by_cases ht : (dualJumps X D s t 1).Nonempty
    · have := (hd ht).1
      omega
    rw [not_nonempty_iff_eq_empty.mp ht,card_empty] at h
    omega
  obtain ⟨α,β,A⟩ := P.angle_pattern hf
  have he : α = β := by
    by_contra ht
    exact (show ForestPattern X D s t l α β from ⟨A,hk,hd,ht⟩).impossible
  exact ⟨α,he.symm ▸ A⟩

structure LevelFans (X : Finset Pt) (D s t l α : ℝ) : Prop extends AnglePattern X D s t l α α where
  room : LargeSpine X D
  clean : NoMarker X D s t

lemma WeakWide.level_fans (P : WeakWide X D s t l) (H : LargeSpine X D)
    (hn : NoMarker X D s t) : ∃ α, LevelFans X D s t l α := by
  obtain ⟨α,A⟩ := P.equal_angle H hn
  exact ⟨α,A,H,hn⟩

lemma LevelFans.long_need (P : LevelFans X D s t l α) :
    2+2*(zeroT X X D s t).card + (oneT X X D s t).card +
        lostMiddle X D s t + (starExceptions X D s l).card ≤ (claims X D s t).card := by
  have := P.star_save 1
  have h := P.improved (Or.inr P.clean) (show (1:ℝ)^2=1 by norm_num)
  rw [P.no_dual_room P.room P.toAnglePattern,card_empty] at h
  omega
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

variable {α u₀ v₀ : ℝ}
-- LevelProjection
section
structure Tilted (X : Finset Pt) (D s t l : ℝ) : Prop extends WeakWide X D s t l where
  room : LargeSpine X D
  projected : 1.72*s*l ≤ s^2-t^2+l^2
  main : 7*(D^2-s^2) < 12*(s^2-t^2)

namespace AnglePattern
variable (P : AnglePattern X D s t l α α)
include P

lemma square_chord : (fanChord D α)^2 = D*(D-s) := by
  rw [fanChord_sq,P.equal_ratio rfl]
  ring

lemma level_relation (R : Radial D s s (fanChord D α) u₀ v₀) :
    D^2*(s^2-t^2+(u₀-v₀)^2) = 2*(u₀-v₀)*u₀*s^2 := by
  have hh : D^2*(u₀-fanChord D α*sin (α+α)) = u₀*s^2 := by
    rw [P.radial_formula R,P.equal_ratio rfl,sin_add,fanChord]
    have hs := sin_two_mul (α/2)
    have hc := cos_two_mul' (α/2)
    rw [show 2*(α/2)=α by ring] at hs hc
    rw [hs,show cos α = 1 - 2*sin (α/2)^2 by linarith only [hc,sin_sq_add_cos_sq (α/2)]]
    ring
  linarith only [congrArg (fun y => 2*(u₀-v₀)*y) hh,congrArg (fun y => D^2*y) (P.formula R),
    congrArg (fun y => D^2*y) R.outer,congrArg (fun y => D^2*y) R.inner]

lemma level_lower (hs : 0.875*D < s) (R : Radial D s s (fanChord D α) u₀ v₀) :
    0.984*D ≤ u₀ := by
  have hd := P.pos
  apply (sq_le_sq₀ (by positivity) R.hp).mp
  rw [R.outer,P.square_chord]
  linarith only [mul_lt_mul_of_pos_left hs hd,sq_nonneg D]

lemma level_project (R : Radial D s s (fanChord D α) u₀ v₀) {c : ℝ}
    (hc : 1.7 ≤ c) (hu : c*D^2 ≤ 2*s*u₀) :
    c*s*l ≤ s^2-t^2+l^2 := by
  have h : c*s*(u₀-v₀) ≤ s^2-t^2+(u₀-v₀)^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos P.pos)
    linarith only [P.level_relation R,mul_le_mul_of_nonneg_right hu (mul_pos P.positive R.diff).le]
  linarith only [h,mul_nonneg (sub_nonneg.mpr (P.offset R).2)
    (show 0 ≤ c*s-((u₀-v₀)+l) by
      linarith only [mul_le_mul_of_nonneg_right hc P.positive.le,R.shorter,P.short,P.lower,P.pos])]

lemma level_scale (hs : 0.875*D < s) : s < 0.91*D := by
  by_contra! hn
  obtain ⟨_,u,v,_,R,_⟩ := P.profile
  have hd := P.pos
  have h₁ : 1.79*D^2 ≤ 2*s*u := by
    linarith only [mul_le_mul hn (P.level_lower hs R) (by positivity) P.positive.le,sq_nonneg D]
  have h₂ := P.level_project R (by norm_num : (1.7:ℝ) ≤ 1.79) h₁
  have ht : 0.9*s ≤ t := by linarith only [hn,P.height,hd]
  have h₃ : 4*s^2-t^2 < (1.79*s)^2 := by
    have hs' := P.positive
    linarith only [(sq_le_sq₀ (by positivity) P.tpos.le).mpr ht,sq_pos_of_pos hs']
  have h₄ := weak_chord P.tpos P.M.pos P.lt P.lengths P.weak
  have hpos := P.positive
  have hl := P.M.pos
  linarith only [h₄,mul_lt_mul_of_pos_right h₃ (sq_pos_of_pos hl),
    (sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ 1.79*s*l).trans h₂)).mpr h₂]

lemma level_angle (hs : 0.875*D < s) : 0.30 < α := by
  by_contra! hn
  have h₁ := cos_le_cos_of_nonneg_of_le_pi P.left.1.le (by linarith only [pi_gt_three]) hn
  have h₂ : 0.955 ≤ cos α := by
    linarith only [h₁,one_sub_sq_div_two_le_cos (x:=0.30)]
  linarith only [P.level_scale hs,P.equal_ratio rfl,mul_le_mul_of_nonneg_left h₂ P.pos.le]

lemma tilted (H : LargeSpine X D) : Tilted X D s t l := by
  obtain ⟨_,u,v,_,R,_⟩ := P.profile
  have hd := P.pos
  have hs := H.scale P.toHighThird
  have hu := P.level_lower hs R
  have h₁ : 1.72*D^2 ≤ 2*s*u := by
    linarith only [mul_le_mul hs.le hu (by positivity) P.positive.le,sq_nonneg D]
  refine ⟨P.toWeakWide,H,P.level_project R (by norm_num) h₁,?_⟩
  have h₂ : 1.72*s*(u-v) ≤ s^2-t^2+(u-v)^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos P.pos)
    linarith only [P.level_relation R,mul_le_mul_of_nonneg_right h₁ (mul_pos P.positive R.diff).le]
  have h₃ : u ≤ D := by
    apply (sq_le_sq₀ R.hp hd.le).mp
    linarith only [R.outer,sq_nonneg (fanChord D α)]
  have h₄ : 7*(u+v) < 12*(1.72*s-(u-v)) := by
    linarith only [h₃,R.short,R.diff,hs,hd]
  linarith only [h₂,R.outer,R.inner,mul_lt_mul_of_pos_right h₄ R.diff]

end AnglePattern
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- Tilted
section
lemma CenterMark.projection (F : CenterMark X D s t e z a b p x)
    (G : HighSmall X D s t l) : √3*s*l ≤ s^2-t^2+l^2 := by
  have hn := active_ne_rest F.key.left (last_rest F.hz)
  have hl := G.M.le F.xp F.xz hn
  have h₁ := (dist_comm _ _).trans_le (F.rest_limit (last_rest F.hz) F.xp)
  have h := corner_sq F.neq hn F.px F.pb F.hzx F.zb
  have hr := F.chord_small (dist_pos.mpr hn) h₁ F.cap_xb h
  have h₂ : √3*s*dist p z ≤ s^2-t^2+dist p z^2 := by
    have hs := G.positive
    apply (sq_le_sq₀ (by positivity) (by
      linarith only [(sq_lt_sq₀ G.tpos.le hs.le).mpr G.lt,sq_nonneg (dist p z)])).mp
    rw [mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [h,mul_le_mul_of_nonneg_right (sq_cap F.cap_xb) (sq_nonneg (dist p z))]
  have h₃ : 1.5 ≤ √3 := by nlinarith only [sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have h₄ : dist p z + l ≤ √3*s := by
    linarith only [mul_le_mul_of_nonneg_right h₃ G.positive.le,hr,G.lower_t,G.lower,G.width,G.pos]
  linarith only [h₂,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h₄)]

lemma HighThird.tilted (G : HighThird X D s t) (H : LargeSpine X D) (M : Minimal X l) :
    Tilted X D s t l := by
  have W := H.weak_wide G M
  by_cases hn : NoMarker X D s t
  · obtain ⟨_,P⟩ := W.equal_angle H hn
    exact P.tilted H
  unfold NoMarker at hn
  push Not at hn
  obtain ⟨e,z,a,b,p,x,F,_⟩ := hn
  have h : 1.72 ≤ √3 := by nlinarith only [sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  exact ⟨W,H,by linarith only [F.projection W.toHighSmall,
    mul_le_mul_of_nonneg_right h (mul_pos G.positive M.pos).le],F.large⟩

namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma high_s : 0.875*D < s := G.room.scale G.toHighThird

lemma length : 0.729*D < s-l ∧ l < 0.146*D := by
  constructor <;> linarith only [G.high_s,G.L.fraction,G.pos]

lemma separation : t+0.77*l < s := by
  by_contra! hn
  have h : s-t ≤ 0.77*l := by linarith only [hn]
  linarith only [G.projected,mul_le_mul_of_nonneg_right h (add_nonneg G.positive.le G.tpos.le),
    mul_lt_mul_of_pos_right (show 0.77*(s+t)+l < 1.72*s by
      linarith only [G.lt,G.high_s,G.length.2,G.pos]) G.M.pos]

lemma wide : 1.35*D*l < s^2-t^2 := by
  linarith only [G.projected,mul_lt_mul_of_pos_right G.high_s G.M.pos,
    mul_lt_mul_of_pos_right G.length.2 G.M.pos,mul_pos G.pos G.M.pos]

lemma spare : Spacious X D := G.room.spare G.toTop

lemma short_gap : l*D < s^2-t^2 := by linarith only [G.wide,mul_pos G.pos G.M.pos]

end Tilted
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- TiltSupport
section
lemma Tilted.hollow (G : Tilted X D s t l) (H : MidRay e z a x b)
    (ha : s-l ≤ dist z a) (ha' : dist z a ≤ t) (hb : s-l ≤ dist z b)
    (hx : dist z x ≤ t) (hu : dist z u ≤ t)
    (hua : dist u a ≤ s) (hub : dist u b ≤ s) (hux : dist u x = D) : False := by
  have hr : 0 < s-l := by linarith only [G.length.1,G.pos]
  have hd : 3*l < 2*dist z u := by
    linarith only [G.L.fraction,G.separation,G.M.pos,hux,dist_triangle u z x,dist_comm u z,hx]
  have hd' : l ≤ dist z u := by linarith only [hd,G.M.pos]
  have hs := hu.trans G.lt.le
  obtain ⟨ha₁,ha₂⟩ := strong_ray_limit G.M.pos hr (ha.trans ha') G.third_gap hd' hs ha hua
  obtain ⟨hb₁,hb₂⟩ := strong_ray_limit G.M.pos hr (ha.trans ha') G.third_gap hd' hs hb hub
  have hh := ray_below G.tpos H.left.ac hx (hs.trans G.gap.le) hux.ge
  have hp : 0 < 2*t := by linarith only [G.tpos]
  exact hd.not_ge (H.trough_bound (dist_pos.mp (G.M.pos.trans_le hd'))
    (le_of_mul_le_mul_left (hh.trans ha₂) hp) (le_of_mul_le_mul_left (hh.trans hb₂) hp)
    ha₁ hb₁ G.M.pos.le)

lemma Tilted.trough_loss (G : Tilted X D s t l)
    (hr : s-l ≤ r) (ht : r ≤ t) :
    D*(t^2-r^2) < (D-t)*(t^2+D*t-D^2) := by
  have hd := G.pos
  have he : 0 ≤ t-r := sub_nonneg.mpr ht
  have ha : t-r ≤ 0.23*l := by linarith only [G.separation,hr]
  have hb : t+r ≤ 2*D := by linarith only [G.gap,G.lt,ht]
  have hk : t^2-r^2 ≤ 0.46*D*l := by
    linarith only [mul_le_mul_of_nonneg_right hb he,mul_le_mul_of_nonneg_left ha hd.le]
  have h₀ : 1.6*l ≤ D-t := by linarith only [G.separation,G.L.fraction,G.M.pos]
  have h₁ : 0.31*D^2 ≤ t^2+D*t-D^2 := by
    linarith only [mul_le_mul_of_nonneg_left G.wide_t.le hd.le,
      (sq_le_sq₀ (by positivity) G.tpos.le).mpr G.wide_t.le,sq_nonneg D]
  linarith only [mul_le_mul_of_nonneg_left hk hd.le,
    mul_le_mul h₀ h₁ (by positivity) (sub_nonneg.mpr (G.lt.trans G.gap).le),
    mul_pos G.M.pos (sq_pos_of_pos hd)]

lemma Tilted.partial_hollow (G : Tilted X D s t l) (H : MidRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hu : u ∈ X)
    (hza : s-l ≤ dist z a) (ha' : dist z a ≤ t) (hzb : dist z b = t)
    (hx : dist z x ≤ t) (hu' : dist z u ≤ t)
    (hua : dist u a ≤ s) (hux : dist u x = D) (hab : s ≤ dist a b) : False := by
  by_cases hb' : dist u b = D
  · have h₀ : dist u a ≤ t := by
      rcases hab.eq_or_lt with k|k
      · exact G.mixed hb hu ha ((dist_comm _ _).trans hb') ((dist_comm _ _).trans k.symm)
      have h' : dist a b = D := Classical.byContradiction fun hn => k.not_ge (G.cap _ ha _ hb hn)
      exact G.shared hu ha hb ((dist_comm _ _).trans hb') ((dist_comm _ _).trans h')
    have hr : 0 < s-l := by linarith only [G.length.1,G.pos]
    have hd : D-t ≤ dist z u := by linarith only [hux,dist_triangle u z x,dist_comm u z,hx]
    have hn := dist_pos.mp ((sub_pos.mpr (G.lt.trans G.gap)).trans_le hd)
    have hs := hu'.trans G.lt.le
    have h₁ := (strong_ray_limit G.M.pos hr (hza.trans ha') G.third_gap
      (by linarith only [hd,G.third_gap] : l ≤ dist z u) hs hza hua).2
    have h₂ := ray_above G.tpos hzb.ge (hs.trans G.gap.le) hb'.le
    have hh := ray_below G.tpos H.left.ac hx (hs.trans G.gap.le) hux.ge
    have hp : 0 < 2*t := by linarith only [G.tpos]
    have hi := H.trough_side hn (le_of_mul_le_mul_left (hh.trans h₁) hp)
      (le_of_mul_le_mul_left (hh.trans h₂) hp)
    have h₃ := along_eq z a b
    rw [hzb] at hi h₃
    have h₄ : 0 ≤ dist z a^2+t^2-D^2 := by
      linarith only [(sq_le_sq₀ hr.le dist_nonneg).mpr hza,
        (sq_le_sq₀ hr.le G.tpos.le).mpr (hza.trans ha'),
        (sq_lt_sq₀ (show 0 ≤ 0.729*D by have := G.pos;positivity) hr.le).mpr G.length.1,
        sq_nonneg D]
    linarith only [hi,congrArg (fun v => dist z u*v) h₃,
      congrArg (fun v => t*v) (along_eq z u a),
      mul_le_mul_of_nonneg_left (sq_cap (G.bound _ ha _ hb)) (dist_nonneg (x:=z) (y:=u)),
      mul_le_mul_of_nonneg_right hd h₄,
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ (sub_nonneg.mpr (G.lt.trans G.gap).le)
        dist_nonneg).mpr hd) G.tpos.le,
      mul_le_mul_of_nonneg_left (sq_cap h₀) G.tpos.le,G.trough_loss hza ha']
  exact G.hollow H hza ha' ((hza.trans ha').trans_eq hzb.symm) hx hu' hua
    (G.cap _ hu _ hb hb') hux

lemma Tilted.spare_support (G : Tilted X D s t l)
    (hz : z ∈ unused X D s) (ha : a ∈ outer X D s) (hb : b ∈ X)
    (hza : s-l ≤ dist z a) (hzb : dist z b = t) (hs : SpareDiameter X D a b) :
    dist a b ≤ t := by
  have ha' := G.unused_le hz (outer_X ha)
  have hb' := G.unused_le hz hb
  apply G.cap_t (outer_X ha) hb
  by_contra! hh
  have hi := G.length.1
  have hd := G.pos
  have hp : 0 < s-l := by linarith only [hi,hd]
  have hs' : dist a b^2 ≤ 2*(s-l)^2 := by
    linarith only [sq_cap (G.bound _ (outer_X ha) _ hb),
      (sq_lt_sq₀ (by positivity) hp.le).mpr hi,sq_nonneg D]
  have h₁ := ray_acute hza ((hza.trans ha').trans_eq hzb.symm) hs' hp
  have h₂ := ha'.trans_lt (G.lt.trans_le hh)
  have h₃ := hb'.trans_lt (G.lt.trans_le hh)
  obtain ⟨e,he,h⟩ := dir_of_ne (near_nonflat h₂ h₃ (hp.trans_le hza)
    (G.tpos.trans_eq hzb.symm) h₁)
  have h : Spin e z a b := h
  have aux (x u : Pt) (hx : x ∈ X) (hu : u ∈ X) (hux : dist u x = D)
      (hax : dist a x ≤ s) (hau : dist a u ≤ s) (k : Spin e a x b) : False := by
    have H : MidRay e z a x b := by
      by_cases hv : b ∈ active X D
      · obtain ⟨hl,hr⟩ := G.arc_split ha (pin_outer hv) (unused_subset hz) hx h k
        exact ⟨he,hl,hr,h,h₁⟩
      exact near_middle he h k h₂.le h₃.le (hax.trans hh)
        ((G.rest_limit (mem_rest.mpr ⟨hb,hv⟩) hx).trans hh) h₁
    exact G.partial_hollow H (outer_X ha) hb hu hza ha' hzb (G.unused_le hz hx)
      (G.unused_le hz hu) ((dist_comm _ _).trans_le hau) hux hh
  obtain ⟨x,hx,u,hu,hxu,hxb,hub,hx',hu'⟩ := hs
  have hax := G.cap _ (outer_X ha) _ hx hx'
  have hau := G.cap _ (outer_X ha) _ hu hu'
  rcases G.spare_cross ha hb (mem_pin hx hu hxu) (mem_pin' hx hu hxu)
      he h hh hxu hxb hub hax hau with k|k
  · exact aux x u hx hu ((dist_comm _ _).trans hxu) hax hau k
  exact aux u x hu hx hxu hau hax k
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- TiltEquality
section
lemma contact_turn (h : dist x q = t) (hv : dist p q ≤ t) :
    dist x p^2 ≤ 2*along x q p ∧
    4*turn x q p^2 ≤ dist x p^2*(4*t^2-dist x p^2) := by
  have a := along_eq x q p
  have b := coords x q p
  rw [h,dist_comm q p] at a
  rw [h] at b
  have ha : dist x p^2 ≤ 2*along x q p := by linarith only [a,sq_cap hv]
  exact ⟨ha,by linarith only [b,(sq_le_sq₀ (sq_nonneg _) ((sq_nonneg _).trans ha)).mpr ha]⟩

set_option maxHeartbeats 600000 in
lemma limiting_turn (ht : 0 < t) (hl : 0 < l) (hs : 0 < s) (hlt : l < t)
    (h : dist x q = t) (hu : dist x p ≤ t) (hv : dist p q ≤ t)
    (h₁ : dist x w = l) (h₂ : dist w q ≤ t) (h₃ : dist w p = s)
    (hq : √3*s*l ≤ s^2-t^2+l^2) (hw : l^2 < s^2-t^2) :
    √3*s*l = s^2-t^2+l^2 ∧ dist x p = t ∧ dist p q = t ∧ dist w q = t := by
  obtain ⟨hp,hp'⟩ := contact_turn h hv
  obtain ⟨ha,ha'⟩ := contact_turn h h₂
  rw [h₁] at ha ha'
  have he := coord_dot x q w p
  have hf := along_eq x w p
  rw [h] at he
  rw [h₁,h₃] at hf
  have hk := mul_le_mul ha hp (sq_nonneg _) ((sq_nonneg _).trans ha)
  have hlt' := (sq_lt_sq₀ hl.le ht.le).mpr hlt
  have hy : t^2*(2*(s^2-t^2)-l^2) ≤ -4*turn x q w*turn x q p := by
    linarith only [he,hk,congrArg (fun v => t^2*v) hf,
      mul_nonneg (sub_nonneg.mpr (sq_cap hu)) (show 0 ≤ 2*t^2-l^2 by linarith only [hlt',sq_nonneg t])]
  have hz : 4*turn x q p^2 ≤ 3*(t^2)^2 := by
    linarith only [hp',mul_nonneg (sub_nonneg.mpr (sq_cap hu))
      (show 0 ≤ 3*t^2-dist x p^2 by linarith only [sq_cap hu,sq_nonneg t])]
  have hsq : (-4*turn x q w*turn x q p)^2 ≤ (t^2)^2*(3*l^2*(4*t^2-l^2)) := by
    linarith only [mul_le_mul ha' hz (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (by linarith only [hlt',sq_pos_of_pos ht]))]
  have hp₀ : 0 ≤ t^2*(2*(s^2-t^2)-l^2) := mul_nonneg (sq_nonneg _)
    (by linarith only [hw,sq_nonneg l])
  have hq' := (sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ √3*s*l).trans hq)).mpr hq
  rw [mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hq'
  have heq : t^2*(2*(s^2-t^2)-l^2) = -4*turn x q w*turn x q p := by
    apply hy.antisymm
    apply (sq_le_sq₀ (hp₀.trans hy) hp₀).mp
    linarith only [hsq,mul_le_mul_of_nonneg_left hq' (sq_nonneg (t^2))]
  rw [← heq,mul_pow] at hsq
  have hz' := le_of_mul_le_mul_left hsq (sq_pos_of_pos (sq_pos_of_pos ht))
  have heq' : dist x p = t := by
    apply hu.eq_of_not_lt
    intro hn
    linarith only [he,hk,heq,congrArg (fun v => t^2*v) hf,
      mul_pos (sub_pos.mpr ((sq_lt_sq₀ dist_nonneg ht.le).mpr hn))
        (show 0 < 2*t^2-l^2 by linarith only [hlt',sq_pos_of_pos ht])]
  rw [heq'] at hf hp hk
  have hprod : (2*along x q w)*(2*along x q p) ≤ l^2*t^2 := by
    linarith only [he,heq,congrArg (fun v => t^2*v) hf]
  have hpa : 2*along x q p ≤ t^2 := le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right ha ((sq_nonneg _).trans hp)).trans hprod) (sq_pos_of_pos hl)
  have hwa : 2*along x q w ≤ l^2 := le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_left hp ((sq_nonneg _).trans ha)).trans hprod) (sq_pos_of_pos ht)
  refine ⟨?_,heq',?_,?_⟩
  · apply hq.antisymm
    apply (sq_le_sq₀ ((by positivity : 0 ≤ √3*s*l).trans hq) (by positivity)).mp
    rw [mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [hz']
  · have h' := along_eq x q p
    rw [h,heq',dist_comm q p] at h'
    exact hv.antisymm ((sq_le_sq₀ ht.le dist_nonneg).mp (by linarith only [hpa,h']))
  have h' := along_eq x q w
  rw [h,h₁,dist_comm q w] at h'
  exact h₂.antisymm ((sq_le_sq₀ ht.le dist_nonneg).mp (by linarith only [hwa,h']))
end

-- SupportLeg
section
structure SupportLeg (X : Finset Pt) (D s t l : ℝ) (x w p : Pt) : Prop
    extends Tilted X D s t l where
  hx : x ∈ unused X D s
  hw : w ∈ rim X D s
  hp : p ∈ X
  xw : dist x w = l
  wp : dist w p = s

lemma Tilted.leg (N : Tilted X D s t l) (hx : x ∈ unused X D s)
    (hw : w ∈ shell (rim X D s) x l) : ∃ p, SupportLeg X D s t l x w p := by
  obtain ⟨hw,hxw⟩ := mem_shell.mp hw
  obtain ⟨p,hp,hwp⟩ := (mem_active.mp (mem_rim.mp hw).2).2
  exact ⟨p,N,hx,hw,hp,hxw,hwp⟩

namespace SupportLeg
variable (F : SupportLeg X D s t l x w p)
include F

lemma xx : x ∈ X := unused_subset F.hx

lemma wx : w ∈ X := rim_subset F.hw

lemma lower : s-l ≤ dist x p := by
  linarith only [dist_triangle w x p,dist_comm w x,F.xw,F.wp]

lemma upper : dist x p ≤ t := F.unused_le F.hx F.hp

lemma len : 0 < dist x p := by linarith only [F.lower,F.length.1,F.pos]

lemma outer : p ∈ outer X D s := by
  by_cases h : p ∈ active X D
  · exact pin_outer h
  exact inner_outer (mem_pin (mem_rest.mpr ⟨F.hp,h⟩) (rim_sub F.hw) ((dist_comm _ _).trans F.wp))

lemma large : 0.95*t ≤ dist x p := by
  linarith only [F.lower,F.separation,F.wide_t,F.length.2,F.pos]

lemma compare (hb : b ∈ X) (hxb : dist x b = t) : dist p b ≤ t :=
  F.spare_support F.hx F.outer hb F.lower hxb (F.spare p F.hp b hb)

lemma forward (hb : b ∈ X) (hxb : dist x b = t) (hwb : dist w b ≤ t)
    (h : √3*s*l ≤ s^2-t^2+l^2) :
    √3*s*l = s^2-t^2+l^2 ∧ dist x p = t ∧ dist p b = t ∧ dist w b = t :=
  limiting_turn F.tpos F.M.pos F.positive F.lengths hxb F.upper (F.compare hb hxb)
    F.xw hwb F.wp h (by linarith only [F.short_gap,mul_lt_mul_of_pos_left (F.lengths.trans (F.lt.trans F.gap)) F.M.pos])

lemma tilt : 0.78*l*t ≤ -along x w p := by
  have h₁ := along_eq x w p
  rw [F.xw,F.wp] at h₁
  have h₂ : 1.56*t+2*l ≤ 1.72*s := by
    linarith only [F.length.2,F.separation,F.wide_t,F.pos]
  linarith only [h₁,F.projected,mul_le_mul_of_nonneg_right h₂ F.M.pos.le,sq_cap F.upper]

lemma direction (hb : b ∈ X) (hxb : dist x b = t) (hwb : dist w b ≤ t) :
    0.45*l*t ≤ |turn x w p| ∧ 0 < turn x w p*turn x w b := by
  have h₁ := along_eq x w b
  rw [F.xw,hxb] at h₁
  have h₂ : 0 ≤ along x w b := by linarith only [h₁,sq_cap hwb,sq_nonneg l]
  have ht := F.tpos
  have hl := F.M.pos
  have h₃ := coord_dot x w p b
  rw [F.xw] at h₃
  have h₄ := along_eq x p b
  rw [hxb] at h₄
  have h₅ : 0.45*(l*t)^2 < turn x w p*turn x w b := by
    have h₆ : 0.9*t^2 < 2*along x p b := by
      linarith only [h₄,sq_cap (F.compare hb hxb),sq_pos_of_pos ht,
        (sq_le_sq₀ (by positivity) dist_nonneg).mpr F.large]
    linarith only [h₃,mul_lt_mul_of_pos_left h₆ (sq_pos_of_pos hl),
      mul_nonpos_of_nonpos_of_nonneg (show along x w p ≤ 0 by
        linarith only [F.tilt,mul_pos hl ht]) h₂]
  refine ⟨?_,lt_trans (by positivity) h₅⟩
  apply le_of_mul_le_mul_right _ (mul_pos hl ht)
  have h₆ := mul_le_mul_of_nonneg_left (turn_bound F.xw hxb) (abs_nonneg (turn x w p))
  rw [← abs_mul] at h₆
  linarith only [h₅,h₆,le_abs_self (turn x w p*turn x w b)]

lemma cone (hb : b ∈ X) (hxb : dist x b = t) (hwb : dist w b ≤ t) :
    -along x w p ≤ 0.9*l*t ∧ |turn x w p| ≤ 0.63*l*t := by
  have ht := F.tpos
  have hl := F.M.pos
  have h₁ := coords x w p
  rw [F.xw] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (sq_cap F.upper) (sq_nonneg l)
  constructor
  · have h₃ := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr (F.direction hb hxb hwb).1
    rw [sq_abs] at h₃
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h₁,h₂,h₃,sq_nonneg (l*t)]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  have h₃ := (sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ 0.78*l*t).trans F.tilt)).mpr F.tilt
  linarith only [h₁,h₂,h₃,sq_nonneg (l*t)]

end SupportLeg

lemma SupportLeg.pinched (F : SupportLeg X D s t l x w p) (G : SupportLeg X D s t l x w q)
    (hb : b ∈ X) (hxb : dist x b = t) (hwb : dist w b ≤ t) :
    dist p q < 0.28*D := by
  have ht := F.tpos
  have hl := F.M.pos
  obtain ⟨hp,hs⟩ := F.direction hb hxb hwb
  obtain ⟨hq,hk⟩ := G.direction hb hxb hwb
  obtain ⟨h₁,h₂⟩ := F.cone hb hxb hwb
  obtain ⟨h₃,h₄⟩ := G.cone hb hxb hwb
  have hpq := mul_pos hs hk
  rw [mul_mul_mul_comm,← sq] at hpq
  have h₅ := pos_of_mul_pos_left hpq (sq_nonneg _)
  have h₆ : (turn x w p-turn x w q)^2 ≤ (0.18*l*t)^2 := by
    have h := (sq_le_sq₀ (abs_nonneg (|turn x w p|-|turn x w q|)) (by positivity :
      0 ≤ 0.18*l*t)).mpr (abs_le.mpr ⟨by linarith only [hp,h₄],by linarith only [hq,h₂]⟩)
    rw [sq_abs,sub_sq,sq_abs,sq_abs,mul_assoc,← abs_mul,abs_of_pos h₅] at h
    linarith only [h]
  have h₇ : (along x w p-along x w q)^2 ≤ (0.12*l*t)^2 := by
    rw [sq_le_sq]
    rw [abs_of_nonneg (by positivity : 0 ≤ 0.12*l*t)]
    exact abs_le.mpr ⟨by linarith only [G.tilt,h₁],by linarith only [F.tilt,h₃]⟩
  have h₈ := coords_dist x w p q
  rw [F.xw] at h₈
  have hd := F.pos
  apply (sq_lt_sq₀ dist_nonneg (by positivity)).mp
  apply lt_of_mul_lt_mul_left _ (sq_nonneg l)
  linarith only [h₆,h₇,h₈,mul_lt_mul_of_pos_left
    ((sq_lt_sq₀ ht.le hd.le).mpr (F.lt.trans F.gap)) (sq_pos_of_pos hl),sq_nonneg (l*t)]
end

-- TiltRim
section
namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma sharper (h : 0.91*D < s) : √3*s*l ≤ s^2-t^2+l^2 := by
  by_cases hn : NoMarker X D s t
  · obtain ⟨_,P⟩ := G.equal_angle G.room hn
    exact (h.asymm (P.level_scale G.high_s)).elim
  unfold NoMarker at hn
  push Not at hn
  obtain ⟨_,_,_,_,_,_,F,_⟩ := hn
  exact F.projection G.toHighSmall

lemma rim_common (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (hxy : dist x y = l) :
    ∃ a ∈ X, dist x a = s ∧ dist y a = s := by
  obtain ⟨_,a,ha,hxa⟩ := mem_active.mp (mem_rim.mp hx).2
  obtain ⟨_,b,hb,hyb⟩ := mem_active.mp (mem_rim.mp hy).2
  by_cases h : dist y a = s
  · exact ⟨a,ha,hxa,h⟩
  by_cases k : dist x b = s
  · exact ⟨b,hb,k,hyb⟩
  exact ((G.short_gap.trans_le' (mul_le_mul_of_nonneg_left
    (G.bound _ ha _ hb) G.M.pos.le)).not_ge (cross_product_lower hxy hxa hyb
    (G.cap_t (rim_subset hx) hb (lt_of_le_of_ne (G.rest_limit (rim_sub hx) hb) k))
    (G.cap_t (rim_subset hy) ha (lt_of_le_of_ne (G.rest_limit (rim_sub hy) ha) h)))).elim

lemma sharp_at {f : ℝ} (hxy : dist x y = l) (hxa : dist x a = s) (hya : dist y a ≤ t)
    (hxb : dist x b = s) (hyb : dist y b = s) (hab : dist a b ≤ t)
    (hf : 0 ≤ f) (hturn : 4*s^2*l^2-(s^2-t^2+l^2)^2 ≤ (f*l*s)^2)
    (hcost : l*s+(f-1)*s^2 < s^2-t^2) : False := by
  have h₁ : 2*|turn x y a| ≤ f*l*s := by
    have h := coords x y a
    have hh := along_eq x y a
    rw [hxy,hxa] at h hh
    have hp : s^2-t^2+l^2 ≤ 2*along x y a := by linarith only [hh,sq_cap hya]
    have hk : 0 ≤ s^2-t^2+l^2 := by
      linarith only [(sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt,sq_nonneg l]
    have hd := G.M.pos
    have hs := G.positive
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_abs]
    linarith only [hturn,h,(sq_le_sq₀ hk (hk.trans hp)).mpr hp]
  have hh := along_eq x y b
  rw [hxy,hxb,hyb] at hh
  have hh' := along_upper x y a
  rw [hxy,hxa] at hh'
  have ht : |turn x y b| ≤ l*s := by
    have h := coords x y b
    rw [hxy,hxb] at h
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg G.M.pos.le G.positive.le)).mp
    rw [sq_abs,mul_pow]
    linarith only [h,sq_nonneg (along x y b)]
  have h₂ := mul_le_mul h₁ ht (abs_nonneg _) (mul_nonneg (mul_nonneg hf G.M.pos.le) G.positive.le)
  rw [mul_assoc,← abs_mul] at h₂
  have hc := coord_dot x y a b
  rw [hxy] at hc
  have h₃ : 2*along x a b ≤ l*s + f*s^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos G.M.pos)
    linarith only [hc,h₂,le_abs_self (turn x y a*turn x y b),
      mul_le_mul_of_nonneg_left hh' (sq_nonneg l),congrArg (fun w => along x y a*w) hh]
  have h₄ := along_eq x a b
  rw [hxa,hxb] at h₄
  linarith only [h₃,h₄,sq_cap hab,hcost]

lemma sharp (hxy : dist x y = l) (hxa : dist x a = s) (hya : dist y a ≤ t)
    (hxb : dist x b = s) (hyb : dist y b = s) (hab : dist a b ≤ t) : False := by
  have hl := G.M.pos
  have hs := G.positive
  have hd := G.pos
  rcases le_or_gt s (0.91*D) with h|h
  · apply G.sharp_at hxy hxa hya hxb hyb hab (by norm_num : (0:ℝ) ≤ 1.021)
    · linarith only [(sq_le_sq₀ (by positivity)
        ((by positivity : 0 ≤ 1.72*s*l).trans G.projected)).mpr G.projected,sq_nonneg (s*l)]
    linarith only [mul_le_mul_of_nonneg_left h hd.le,G.reserve_scale,G.wide,
      mul_lt_mul_of_pos_left G.gap hl,(sq_lt_sq₀ hs.le hd.le).mpr G.gap,sq_nonneg D]
  apply G.sharp_at hxy hxa hya hxb hyb hab (by norm_num : (0:ℝ) ≤ 1)
  · have he := (sq_le_sq₀ (by positivity)
      ((by positivity : 0 ≤ √3*s*l).trans (G.sharper h))).mpr (G.sharper h)
    rw [mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at he
    linarith only [he]
  linarith only [G.short_gap,mul_lt_mul_of_pos_left G.gap hl]

end Tilted
end

-- TiltLeaf
section
namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma rim_single
    (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (hxy : dist x y = l) :
    (shell X x s).card ≤ 1 := by
  obtain ⟨b,hb,hxb,hyb⟩ := G.rim_common hx hy hxy
  have h (a) (ha : a ∈ shell X x s) : a = b := by
    obtain ⟨ha,hxa⟩ := mem_shell.mp ha
    by_contra hn
    have e := G.next (rim_subset hy) ha (G.rest_limit (rim_sub hy) ha)
      (lt_of_not_ge (fun h => G.sharp hxy hxa h hxb hyb (G.room_centers G.spare (rim_sub hx) ha hb hxa hxb)))
    exact hn (G.long_unique G.strong_ratio (rim_subset hx) (rim_subset hy) ha hb
      (ne_of_length hxy G.M.pos) ((dist_comm _ _).trans hxa) ((dist_comm _ _).trans e)
        ((dist_comm _ _).trans hxb) ((dist_comm _ _).trans hyb))
  exact card_le_one.mpr (fun a ha c hc => (h a ha).trans (h c hc).symm)

lemma simple_bound :
    distMult (rim X D s) l + (rimOwners X D s).card ≤ (simpleRim X D s).card := by
  have hh : links (rim X D s) (rim X D s) l ⊆ links (simpleRim X D s) (simpleRim X D s) l := by
    intro m hm
    obtain ⟨ha,hb,h⟩ := mem_links.mp hm
    exact mem_links.mpr ⟨mem_filter.mpr ⟨ha,G.rim_single ha hb h⟩,
      mem_filter.mpr ⟨hb,G.rim_single hb ha ((dist_comm _ _).trans h)⟩,h⟩
  have he := card_le_card hh
  rw [links_twice _ G.M.pos,links_twice _ G.M.pos] at he
  have h : distMult (simpleRim X D s) l + (rimOwners X D s).card ≤
      betweenCount X (simpleRim X D s) s := by
    apply partition_arcs G.positive G.M.pos
    · exact fun _ hx _ hy => G.rest_limit (rim_sub (simple_sub hx)) (simple_X hy)
    intro x hx y hy hxy
    obtain ⟨a,ha,hxa,hya⟩ := G.rim_common (simple_sub hx) (simple_sub hy) hxy
    exact ⟨a,ha,(dist_comm _ _).trans hxa,(dist_comm _ _).trans hya⟩
  rw [between_comm] at h
  have hi : betweenCount (simpleRim X D s) X s ≤ (simpleRim X D s).card * 1 :=
    bound_between (fun _ hx => (mem_filter.mp hx).2)
  omega

lemma leaf_only (ha : a ∈ tipsD X D) (hb : b ∈ X)
    (hab : dist a b = D) (hw : w ∈ rest X D) (haw : dist a w = l)
    (hy : y ∈ X) (hwy : dist w y = s) : y = b := by
  by_contra hn
  have xa := active_sub (tipsD_sub ha)
  have hwb := G.forced hb hw hab haw
  have hay := G.cap _ xa _ hy (fun h => hn (tipsD_unique ha hy hb h hab))
  have ht' : ¬ dist a y ≤ t := by
    intro ht
    have hwa := (dist_comm _ _).trans haw
    have h₁ := along_eq w a b
    have h₂ := coords_dist w a b y
    rw [hwa,hwb,hab] at h₁
    rw [hwa] at h₂
    have h₃ := along_eq w a y
    rw [hwa,hwy] at h₃
    have hl := G.M.pos
    have hs := G.positive
    have hp : 1.7*s*l < along w a y - along w a b := by
      have h₄ : 1.72 ≤ √3 := by nlinarith only [sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      linarith only [h₁,h₃,G.L.small,G.projected,sq_cap ht,
        mul_le_mul_of_nonneg_right h₄ (mul_pos hs hl).le,mul_pos hs hl]
    have hk := (sq_lt_sq₀ (by positivity) ((by positivity : 0 ≤ 1.7*s*l).trans hp.le)).mpr hp
    linarith only [hk,h₂,sq_nonneg (turn w a b-turn w a y),
      mul_le_mul_of_nonneg_left (sq_cap (G.bound _ hb _ hy)) (sq_nonneg l),
      mul_le_mul_of_nonneg_right G.major (sq_nonneg l),sq_nonneg (s*l)]
  have hby := G.cap _ hb _ hy (fun hh => ht'
    (G.shared xa hy hb ((dist_comm _ _).trans hab) hh))
  have he := G.next xa hy hay (lt_of_not_ge ht')
  exact G.L.no_common hab haw hwb he hby hwy

lemma leaf_owner (ha : a ∈ tipsD X D) (hb : b ∈ X)
    (hab : dist a b = D) (hw : w ∈ rest X D) (haw : dist a w = l) :
    b ∈ rimOwners X D s ∧ w ∈ simpleRim X D s := by
  have hwb := G.forced hb hw hab haw
  have he : w ∈ simpleRim X D s := by
    refine mem_filter.mpr ⟨mem_rim.mpr ⟨hw,mem_pin (rest_sub hw) hb hwb⟩,card_le_one.mpr ?_⟩
    intro y hy z hz
    exact (G.leaf_only ha hb hab hw haw (shell_sub hy) (mem_shell.mp hy).2).trans
      (G.leaf_only ha hb hab hw haw (shell_sub hz) (mem_shell.mp hz).2).symm
  exact ⟨mem_linked.mpr ⟨hb,w,he,(dist_comm _ _).trans hwb⟩,he⟩

lemma leaf_rest :
    betweenCount (active X D) (rest X D) l ≤
      (nearHubs X D l).card + (rimOwners X D s).card + leafSum X (tipsD X D) D := by
  let A := linked (tipsD X D) (rest X D) l
  have hs : A ⊆ tipsD X D := linked_sub
  have h : linked (active X D) A D ⊆ rimOwners X D s := by
    intro b hb
    obtain ⟨hb,a,ha,hba⟩ := mem_linked.mp hb
    obtain ⟨ha,w,hw,haw⟩ := mem_linked.mp ha
    exact (G.leaf_owner ha (active_sub hb) ((dist_comm _ _).trans hba) hw haw).1
  have hh : leafSum X A D ≤ leafSum X (tipsD X D) D := sum_le_sum fun _ _ => surplus_mono hs
  have he : betweenCount (active X D) (rest X D) l = A.card + (nearHubs X D l).card := by
    rw [between_sum _ _ _ _ hubs_pin,G.smallGap.rest_count hubs_pin,
      G.smallGap.rest_count (show (active X D \ hubs X D) ⊆ active X D from tipsD_sub)]
    rfl
  have := leafSum_count hs
  have := card_le_card h
  omega

end Tilted
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- TiltBudget
section
lemma Top.leaf_surplus (G : Top X D s) :
    leafSum X (tipsD X D) D + (active (hubs X D) D).card ≤ extrasD X D + (hubs X D).card := by
  have h : ∀ a ∈ hubs X D, leafSurplus (tipsD X D) D a +
      (if a ∈ active (hubs X D) D then 1 else 0) ≤ (middleD X D a).card + 1 := by
    intro a ha
    have := G.leaf_count ha
    unfold leafSurplus
    split
    · rename_i he
      obtain ⟨_,x,hx,hd⟩ := mem_active.mp he
      have : 0 < (shell (hubs X D) a D).card := card_pos.mpr ⟨x,mem_shell.mpr ⟨hx,hd⟩⟩
      omega
    omega
  have hh := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_flag (show active (hubs X D) D ⊆ hubs X D from active_sub),
    G.middle_total,sum_const,smul_eq_mul,Nat.mul_one] at hh
  exact hh

lemma HighSmall.pin_short (G : HighSmall X D s t l) :
    distMult (active X D) l ≤ leafSum X (tipsD X D) D :=
  G.leaf_min.trans (sum_le_sum fun _ _ => surplus_mono G.close_tips)

namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma few : (unused X D s).card + extrasD X D + 1 ≤
    (fixedHubs X D s).card + isolatedD X D := by
  have he : (1:ℝ)^2=1 := by norm_num
  have := G.refined_s he
  have := G.pair_cost G.main he
  have := G.many
  omega

lemma internal : distMult (hubs X D) D + 1 ≤ (active (hubs X D) D).card := by
  have := G.room.size G.toTop
  have := G.few_components
  have := G.hub_edges
  exact G.active_hubs.2 (by omega)

lemma needed :
    (unused X D s).card + (hubs X D).card + 3 + 2*isolatedD X D +
      (rim X D s \ simpleRim X D s).card ≤
    distMult (unused X D s) l + betweenCount (unused X D s) (rim X D s) l +
      extrasD X D + (nearHubs X D l).card := by
  have h := G.M.many G.toTop
  rw [split_mult (active_sub (d:=D)) G.M.pos,← show rest X D = X \ active X D from rfl,
    split_rest X D s G.M.pos] at h
  have := G.pin_short
  have := G.leaf_surplus
  have := G.internal
  have := G.hub_edges
  have := G.leaf_rest
  have := G.simple_bound
  have := card_rest X D
  have := G.hub_bound
  have := card_sdiff_add_card_eq_card (show simpleRim X D s ⊆ rim X D s from simple_sub)
  have hi : (unused X D s).card + (rim X D s).card = (rest X D).card :=
    card_sdiff_add_card_eq_card rim_sub
  unfold extrasD at *
  omega

lemma need_four :
    2*(unused X D s).card + 4 + isolatedD X D + (hubs X D).card ≤
      distMult (unused X D s) l + betweenCount (unused X D s) (rim X D s) l +
        (fixedHubs X D s).card := by
  have := G.few
  have := G.needed
  have := G.near_marks
  have := card_le_card (near_multi (X:=X) (D:=D) (s:=s) (l:=l))
  omega

lemma four_more :
    2*(unused X D s).card + 4 + isolatedD X D ≤
      distMult (unused X D s) l + betweenCount (unused X D s) (rim X D s) l := by
  have := G.need_four
  have := card_le_card (fixed_sub (X:=X) (D:=D) (s:=s))
  omega

end Tilted
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- FullContact
section
lemma middle_projection (M : Minimal X l) (ht : 0 < t)
    (hy : y ∈ X) (hz : z ∈ X) (hn : y ≠ z)
    (hxy : dist x y = l) (hxz : dist x z = l) (hxp : dist x p = t)
    (hyp : dist y p ≤ t) (hzp : dist z p ≤ t)
    (he : e^2=1) (ha : 0 < e*turn x z p) (hb : 0 < e*turn x y p)
    (hc : 0 < e*turn x z y) : 0.8*l*t < along x y p := by
  have hl := M.pos
  have h₁ := along_eq x y p
  have h₂ := along_eq x z p
  have h₃ := along_eq x z y
  have h₄ := coord_cross x z y p
  rw [hxy,hxp] at h₁
  rw [hxz,hxp] at h₂
  rw [hxz,hxy,dist_comm z y] at h₃
  rw [hxz] at h₄
  have h₅ : along x z y ≤ l^2/2 := by
    linarith only [h₃,(sq_le_sq₀ hl.le dist_nonneg).mpr (M.le hy hz hn)]
  have h₆ : e*turn x z p ≤ l*t := by
    apply (sq_le_sq₀ ha.le (by positivity)).mp
    rw [mul_pow,he,one_mul]
    have h := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (turn_bound hxz hxp)
    rwa [sq_abs] at h
  have h₇ : e*turn x y p ≤ l*t/2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hl)
    linarith only [congrArg (fun v => e*v) h₄,mul_le_mul_of_nonneg_right h₅ ha.le,
      mul_le_mul_of_nonneg_left h₆ (sq_nonneg l),
      mul_nonneg hc.le (show 0 ≤ along x z p by linarith only [h₂,sq_cap hzp,sq_nonneg l])]
  have h₈ := (sq_le_sq₀ hb.le (by positivity)).mpr h₇
  rw [mul_pow,he,one_mul] at h₈
  have h₉ := coords x y p
  rw [hxy,hxp] at h₉
  apply (sq_lt_sq₀ (by positivity) (by linarith only [h₁,sq_cap hyp,sq_nonneg l])).mp
  linarith only [h₈,h₉,sq_pos_of_pos (mul_pos hl ht)]

namespace WeakWide
variable (G : WeakWide X D s t l)
include G

lemma full_projection (hx : x ∈ oneT X X D s t) (hy : y ∈ oneT X X D s t)
    (hp : p ∈ X) (hxp : dist x p = t) (hxy : dist x y = l)
    (h : 4 ≤ (shell (boundaryPts X X D s t) x l).card) :
    0.8*l*t < along x y p := by
  let W := shell (boundaryPts X X D s t) x l
  have hh : (W.filter (fun z => ¬ dist z p ≤ t)).card ≤ 2 := by
    apply circles_bound (ne_of_length hxp G.tpos) (r:=l) (s:=s)
    · exact fun _ hz => (mem_shell.mp (mem_filter.mp hz).1).2
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    have hr := boundary_sub (shell_sub hz)
    exact (dist_comm _ _).trans (G.next (rest_sub hr) hp
      (G.rest_limit hr hp) (lt_of_not_ge hz'))
  have hk := card_filter_add_card_filter_not (s:=W) (fun z => dist z p ≤ t)
  change 4 ≤ W.card at h
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp (show 1 < (W.filter (fun z => dist z p ≤ t)).card by omega)
  have hu := one_sub hx
  have hv := one_sub hy
  have hu' : InDisks X (dist x p) x := by rw [hxp];exact fun _ ha => G.unused_le hu ha
  have hv' := G.unused_le hv hp
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (shell X y t).card by
    rw [(mem_filter.mp hy).2];decide)
  obtain ⟨hq,hyq⟩ := mem_shell.mp hq
  obtain ⟨e,he,H⟩ := dir_of_ne (left_ne_zero_of_mul
    (G.dot le_rfl le_rfl hp hq hxy hxp hv' (G.unused_le hu hq) hyq).ne')
  have hz : ∃ z ∈ W.filter (fun z => dist z p ≤ t), 0 < e*turn x z p := by
    by_contra! hf
    have neg (z) (hz : z ∈ W.filter (fun z => dist z p ≤ t)) : 0 < -e*turn x z p := by
      obtain ⟨hz,hk⟩ := mem_filter.mp hz
      have h' := G.support_side (unused_sub hu) (shell_sub hz) hp hxp.ge hu'
        (hk.trans_eq hxp.symm) (mem_shell.mp hz).2
      rw [neg_mul,neg_pos]
      exact (hf _ (mem_filter.mpr ⟨hz,hk⟩)).lt_of_ne
        (mul_ne_zero (by intro hh;rw [hh] at he;norm_num at he) h')
    exact hn (G.single_side (sign_neg he) (unused_sub hu) hp hxp.ge hu' (mem_filter.mp ha).1
      (mem_filter.mp hb).1 ((mem_filter.mp ha).2.trans_eq hxp.symm)
      ((mem_filter.mp hb).2.trans_eq hxp.symm) (neg _ ha) (neg _ hb))
  obtain ⟨z,hz,h₁⟩ := hz
  obtain ⟨hz,hzp⟩ := mem_filter.mp hz
  obtain ⟨hz,hxz⟩ := mem_shell.mp hz
  have hne : y ≠ z := by
    rw [← remainder_eq] at hz
    exact ne_of_mem_of_not_mem hy (mem_sdiff.mp hz).2
  apply middle_projection G.M G.tpos (unused_subset hv) (rest_sub (boundary_sub hz)) hne hxy hxz
    hxp hv' hzp he h₁ H
  have h₂ := G.extreme he (unused_sub hu) hz (unused_sub hv) hp hxp.ge hu' hxz hxy
    (hzp.trans_eq hxp.symm) (hv'.trans_eq hxp.symm) h₁
  have h₃ := same_side_ne G.M.pos hxy hxz (signed_product he H h₁) hne
  rw [turn_swap x z y,mul_neg,neg_pos]
  exact (not_lt.mp h₂).lt_of_ne
    (mul_ne_zero (by intro hh;rw [hh] at he;norm_num at he) h₃)

end WeakWide
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- TwoSingles
section
namespace WeakWide
variable (G : WeakWide X D s t l)
include G

lemma singles_apart (hx : x ∈ oneT X X D s t) (hy : y ∈ oneT X X D s t)
    (h : 4 ≤ (shell (boundaryPts X X D s t) x l).card)
    (k : 4 ≤ (shell (boundaryPts X X D s t) y l).card) :
    dist x y ≠ l := by
  intro hxy
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (shell X x t).card by
    rw [(mem_filter.mp hx).2];decide)
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (shell X y t).card by
    rw [(mem_filter.mp hy).2];decide)
  obtain ⟨hp,hxp⟩ := mem_shell.mp hp
  obtain ⟨hq,hyq⟩ := mem_shell.mp hq
  have h₁ := G.full_projection hx hy hp hxp hxy h
  have h₂ := G.full_projection hy hx hq hyq ((dist_comm _ _).trans hxy) k
  rw [along_rev,hxy] at h₂
  have h₃ : l*dist p q < along x y p - along x y q := by
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (G.bound _ hp _ hq) G.M.pos.le,
      mul_lt_mul_of_pos_left G.wide_t G.M.pos,mul_lt_mul_of_pos_left G.width G.M.pos,
      mul_pos G.M.pos G.pos]
  have h₄ := coords_dist x y p q
  have hl := mul_nonneg G.M.pos.le (dist_nonneg (x:=p) (y:=q))
  rw [hxy] at h₄
  linarith only [h₄,(sq_lt_sq₀ hl (hl.trans h₃.le)).mpr h₃,sq_nonneg (turn x y p-turn x y q)]

lemma single_count (h : (oneT X X D s t).card ≤ 2) :
    distMult (oneT X X D s t) l + betweenCount (oneT X X D s t) (boundaryPts X X D s t) l ≤
      (oneT X X D s t).card * 4 := by
  have h₁ := mult_all (W:=oneT X X D s t) l
  have hn : (oneT X X D s t).card.choose 2 ≤ 1 := by
    interval_cases (oneT X X D s t).card <;> decide
  have hh := bound_between (fun _ hx => G.single_four hx)
  by_contra! k
  have hp (a : Pt) (ha : a ∈ oneT X X D s t) :
      4 ≤ (shell (boundaryPts X X D s t) a l).card := by
    by_contra! he
    have hv : betweenCount (oneT X X D s t) (boundaryPts X X D s t) l <
        ∑ _ ∈ oneT X X D s t, (4:ℕ) :=
      sum_lt_sum (fun _ hx => G.single_four hx) ⟨a,ha,he⟩
    rw [sum_const,smul_eq_mul] at hv
    omega
  have he := empty_mult G.M.pos (fun _ hx _ hy => G.singles_apart hx hy (hp _ hx) (hp _ hy))
  omega

lemma short_two (h : (oneT X X D s t).card ≤ 2) :
    distMult (rest X D) l + (boundaryPts X X D s t).card ≤
      distMult (boundaryPts X X D s t) l + (rest X D).card +
      3*(oneT X X D s t).card + 5*(zeroT X X D s t).card := by
  have := G.single_count h
  have := erase_short G.M
    (zero_sub.trans unused_sub : zeroT X X D s t ⊆ rest X D) rest_sub
  have hh := split_mult (first_sub (X:=X) (C:=X) (D:=D) (s:=s) (t:=t)) G.M.pos
  rw [remainder_eq] at hh
  have := boundary_size (X:=X) (C:=X) (D:=D) (s:=s) (t:=t)
  omega

end WeakWide
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- LevelSize
section
lemma between_double_le (hs : A ⊆ B) (hd : 0 < D) :
    betweenCount A B D ≤ distMult A D + distMult B D := by
  rw [between_comm,between_sum B A _ _ hs,between_self _ hd,between_comm,split_mult hs hd]
  omega

lemma HighField.claim_degree (G : HighField X D s t) (h : claimEnds X D s t ⊆ A)
    (k : A ⊆ hubs X D) : betweenCount (claims X D s t) A D = 2*(claims X D s t).card := by
  calc
    _ = ∑ _ ∈ claims X D s t, 2 := by
      apply sum_congr rfl
      intro a ha
      have he : shell A a D = shell (hubs X D) a D := by
        apply Subset.antisymm (shell_mono k)
        intro b hb
        obtain ⟨hb,hb'⟩ := mem_shell.mp hb
        exact mem_shell.mpr ⟨h (mem_linked.mpr ⟨hb,a,ha,(dist_comm _ _).trans hb'⟩),hb'⟩
      rw [he,(G.claim_clear ha).2]
    _ = _ := by simp [mul_comm]

lemma HighField.claim_small (G : HighField X D s t) (h : (claims X D s t).Nonempty) :
    (claims X D s t).card < distMult (hubs X D) D := by
  have ha := G.toBad.forest.strict G.pos (claims_sub.trans hubs_X) h
  have hh := between_double_le (claims_sub (X:=X) (D:=D) (s:=s) (t:=t)) G.pos
  rw [G.claim_degree claimEnds_sub (Subset.refl _)] at hh
  omega

lemma HighField.extra_ends (G : HighField X D s t)
    (h : distMult (hubs X D) D < 2*(claims X D s t).card) :
    (claims X D s t).card + 2 ≤ (claimEnds X D s t).card := by
  let U := claims X D s t ∪ claimEnds X D s t
  let C := active (claims X D s t) D
  have hu : U ⊆ hubs X D := union_subset claims_sub claimEnds_sub
  have hc : C ⊆ claims X D s t ∩ claimEnds X D s t := by
    intro x hx
    obtain ⟨hx,y,hy,hxy⟩ := mem_active.mp hx
    exact mem_inter.mpr ⟨hx,mem_linked.mpr ⟨claims_sub hx,y,hy,hxy⟩⟩
  have h₁ := between_double_le (claims_sub (X:=X) (D:=D) (s:=s) (t:=t)) G.pos
  rw [G.claim_degree claimEnds_sub (Subset.refl _),← active_eq (claims X D s t)] at h₁
  have hn : C.Nonempty := by
    by_contra! hn
    have h' : distMult C D = 0 := empty_mult G.pos (by simp [hn])
    unfold C at h'
    omega
  have hi : claims X D s t ⊆ U := subset_union_left
  have h₂ := between_double_le hi G.pos
  rw [G.claim_degree subset_union_right hu,← active_eq (claims X D s t)] at h₂
  have he := G.toBad.forest.strict G.pos (hu.trans hubs_X) (hn.mono (active_sub.trans hi))
  have hf := G.toBad.forest.strict G.pos ((active_sub.trans hi).trans (hu.trans hubs_X)) hn
  have hg := card_le_card hc
  have hh := card_union_add_card_inter (claims X D s t) (claimEnds X D s t)
  unfold U C at *
  omega

namespace LevelFans
variable {α : ℝ} (P : LevelFans X D s t l α)
include P

lemma wide : 0.875*D < s := P.room.scale P.toHighThird
lemma narrow : s < 0.91*D := P.level_scale P.wide
lemma opening : 0.30 < α := P.level_angle P.wide

lemma paired (ha : a ∈ hubs X D) (hb : b ∈ hubs X D) (hab : dist a b = D) :
    0.60*D ≤ widthD X D a + widthD X D b := by
  obtain ⟨c,F⟩ := P.another_end ha (P.hub_visible hb hab)
  obtain ⟨d,K⟩ := P.another_end hb (P.hub_visible ha ((dist_comm _ _).trans hab))
  have hh : α ≤ (fanAngle (active X D) a+fanAngle (active X D) b)/2 := by
    by_contra! h
    have hc := cos_lt_cos_of_nonneg_of_le_pi (by linarith only [F.angles.1,K.angles.1])
      (show α ≤ π by linarith only [P.left.2,pi_pos]) h
    linarith only [F.pair_ratio K,mul_lt_mul_of_pos_left hc P.pos,P.equal_ratio rfl]
  unfold widthD
  linarith only [mul_lt_mul_of_pos_left (P.opening.trans_le hh) P.pos]

lemma seven : (hubs X D).card ≤ 7 := by
  obtain ⟨A,ha,hc,hw⟩ := P.toBad.forest.price_cover P.pos (widthD X D) (0.60*D)
    hubs_X (fun a _ => widthD_nonneg a P.pos) (fun _ ha _ hb => P.paired ha hb)
  have hs : 0.414*D ≤ √(D^2-s^2) := by
    have hd := P.pos
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ P.positive.le P.pos.le).mpr P.gap.le))]
    linarith only [(sq_lt_sq₀ P.positive.le (by positivity)).mpr P.narrow,sq_nonneg D]
  have he := hc.edge_count P.pos ha
  have h₁ : betweenCount A (hubs X D) D ≤ A.card*2 := bound_between (fun a _ => P.hubs_two a)
  have := P.hub_edges
  have := P.positive_components
  have := P.few_components
  by_contra! hn
  have h₂ : (5:ℝ) ≤ A.card + (components X D:ℝ) := by
    exact_mod_cast (show 5 ≤ A.card + components X D by omega)
  have h₃ : (1:ℝ) ≤ components X D := by exact_mod_cast P.positive_components
  linarith only [P.span,hw,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (components X D)),
    mul_le_mul_of_nonneg_right h₂ P.pos.le,mul_le_mul_of_nonneg_right h₃ P.pos.le,
    mul_lt_mul_of_pos_right pi_lt_d20 P.pos,P.pos]

lemma marked_five : (claims X D s t).card ≤ 5 := by
  have := P.seven
  have := P.hub_edges
  have := P.isolated_lt (P.full.mono claims_sub)
  have := P.claim_small P.full
  omega

lemma two_more (h : 4 ≤ (claims X D s t).card) :
    (claims X D s t).card+2 ≤ (claimEnds X D s t).card := by
  apply P.extra_ends
  have := P.seven
  have := P.hub_edges
  have := P.isolated_bound
  omega

end LevelFans
end

-- LevelCorners
section
namespace LevelFans
variable {α : ℝ} (P : LevelFans X D s t l α)
include P

lemma field : Tilted X D s t l := P.tilted P.room

lemma isolated_corner (F : FixedCorner X D s a b c z) (ha : a ∈ claimEnds X D s t) :
    (shell (boundaryPts X X D s t) z l).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx,hzx⟩ := mem_shell.mp hx
  rcases mem_union.mp hx with h|h
  · have := P.field.rim_single F.wz h hzx
    rw [F.support_size] at this
    omega
  obtain ⟨hu,hh⟩ := mem_heavy.mp h
  obtain ⟨p,hp,q,hq,hn⟩ := one_lt_card.mp hh
  obtain ⟨hp,hxp⟩ := mem_shell.mp hp
  obtain ⟨hq,hxq⟩ := mem_shell.mp hq
  have hb : SupportLeg X D s t l x z b := ⟨P.field,hu,F.wz,F.xb,(dist_comm _ _).trans hzx,F.zb⟩
  have hc : SupportLeg X D s t l x z c := ⟨P.field,hu,F.wz,F.xc,(dist_comm _ _).trans hzx,F.zc⟩
  have hk : 0.28*D < dist b c := by
    rw [F.ends.chord_eq,P.endAngle _ ha]
    exact P.fan_lb
  rcases P.available F.hz (unused_sub hu) hp hq hn hxp hxq with h|h
  · exact hk.asymm (hb.pinched hc hp hxp h)
  exact hk.asymm (hb.pinched hc hq hxq h)

lemma few_ends : 2*(claimEnds X D s t).card + 2*distMult (boundaryPts X X D s t) l ≤
    2*(boundaryPts X X D s t).card := by
  let V := boundaryPts X X D s t
  let W := V.filter (fun z => (shell V z l).card = 0)
  have h₁ : (claimEnds X D s t).card ≤ W.card := by
    apply relation_bound (fun a z => ∃ b c, FixedCorner X D s a b c z)
    · intro a ha
      obtain ⟨_,_,_,_,z,_,F⟩ := P.at_end ha
      exact ⟨z,mem_filter.mpr ⟨mem_union_left _ F.L.wz,P.isolated_corner F.L ha⟩,_,_,F.L⟩
    rintro _ _ _ _ _ _ ⟨_,_,F⟩ ⟨_,_,K⟩
    exact F.same_hub K
  have h₂ : W.card + W.card + betweenCount V V l ≤ 2*V.card := by
    rw [show W = V.filter (fun z => (shell V z l).card = 0) from rfl,
      card_filter,betweenCount,← sum_add_distrib,← sum_add_distrib,
      ← show (∑ _a ∈ V, 2) = 2*V.card by rw [sum_const,smul_eq_mul,mul_comm]]
    apply sum_le_sum
    intro z hz
    have h : (shell V z l).card ≤ 2 := P.boundary_two hz
    split <;> omega
  rw [between_self _ P.M.pos] at h₂
  unfold W V at *
  omega

lemma five_claims : (claims X D s t).card = 5 := by
  have h := P.long_need
  have k := P.marked_five
  by_contra! hn
  have := P.field.short_two (by omega)
  have := P.few_ends
  have := P.star_need
  have := P.more_ends P.full
  by_cases hc : 4 ≤ (claims X D s t).card
  · have := P.two_more hc
    omega
  omega

lemma seven_ends : 7 ≤ (claimEnds X D s t).card := by
  have := P.five_claims
  have := P.two_more (by omega)
  omega

lemma above : 0.882*D < s := by
  by_contra! hn
  have hd := P.pos
  have hs : 0.47*D ≤ √(D^2-s^2) := by
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ P.positive.le P.pos.le).mpr P.gap.le))]
    linarith only [(sq_le_sq₀ P.positive.le (by positivity)).mpr hn,sq_nonneg D]
  have ha : 0.34*D ≤ D*α := by
    apply le_trans _ P.chord_width
    apply (sq_le_sq₀ (by positivity) P.profile.1.le).mp
    rw [P.square_chord]
    linarith only [mul_le_mul_of_nonneg_left hn hd.le,sq_nonneg D]
  have h := P.partial_angle (claimEnds_sub (X:=X) (D:=D) (s:=s) (t:=t))
  rw [sum_congr rfl P.endAngle,sum_const,nsmul_eq_mul] at h
  have h₁ : (7:ℝ) ≤ (claimEnds X D s t).card := by exact_mod_cast P.seven_ends
  have h₂ : (1:ℝ) ≤ components X D := by exact_mod_cast P.positive_components
  linarith only [h,ha,hs,mul_le_mul_of_nonneg_right h₁ (mul_pos hd P.left.1).le,
    mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg (D^2-s^2)),mul_lt_mul_of_pos_right pi_lt_d20 hd,hd]

lemma strong : √3*s*l < s^2-t^2+l^2 := by
  obtain ⟨_,u,v,_,R,_⟩ := P.profile
  have hd := P.pos
  have h₁ : 1.733*D^2 ≤ 2*s*u := by
    linarith only [mul_le_mul P.above.le (P.level_lower P.wide R) (by positivity) P.positive.le,
      sq_nonneg D]
  have h₂ : √3 < 1.733 := by nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith only [P.level_project R (by norm_num) h₁,
    mul_lt_mul_of_pos_right h₂ (mul_pos P.positive P.M.pos)]

end LevelFans
end

-- ActiveShort
section
def touchedU (X : Finset Pt) (D s t : ℝ) := unused X D s \ zeroT X X D s t

lemma touched_sub : touchedU X D s t ⊆ unused X D s := sdiff_subset

lemma touched_degree (hx : x ∈ touchedU X D s t) : 0 < (shell X x t).card :=
  Nat.pos_of_ne_zero (fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨touched_sub hx,h⟩))

lemma touched_contact (hx : x ∈ touchedU X D s t) : ∃ p ∈ X, dist x p = t := by
  obtain ⟨p,hp⟩ := card_pos.mp (touched_degree hx)
  exact ⟨p,mem_shell.mp hp⟩

lemma touched_single : oneT X X D s t ⊆ touchedU X D s t :=
  fun _ hx => mem_sdiff.mpr ⟨one_sub hx,(mem_sdiff.mp (first_sub hx)).2⟩

namespace WeakWide
variable (G : WeakWide X D s t l)
include G

lemma touched_dot (hx : x ∈ touchedU X D s t) (hp : p ∈ X) (hxp : dist x p = t)
    (hy : y ∈ shell (touchedU X D s t) x l) (ha : a ∈ X) (hya : dist y a = t) :
    0 < turn x y p * turn x y a :=
  G.dot le_rfl le_rfl hp ha (mem_shell.mp hy).2 hxp (G.unused_le (touched_sub (shell_sub hy)) hp)
    (G.unused_le (touched_sub hx) ha) hya

lemma touched_extreme (he : e^2=1) (hx : x ∈ touchedU X D s t) (hp : p ∈ X)
    (hxp : dist x p = t) (hy : y ∈ shell (touchedU X D s t) x l)
    (hz : z ∈ shell (touchedU X D s t) x l)
    (h : 0 < e*turn x y p) (k : 0 < e*turn x z y) : False := by
  obtain ⟨a,ha,hya⟩ := touched_contact (shell_sub hy)
  exact (G.unused_le (touched_sub (shell_sub hz)) ha).not_gt
    (G.far_contact he hp ha hxp.ge le_rfl hya (mem_shell.mp hy).2 (mem_shell.mp hz).2
      ((G.unused_le (touched_sub (shell_sub hy)) hp).trans_eq hxp.symm)
      ((G.unused_le (touched_sub (shell_sub hz)) hp).trans_eq hxp.symm)
      (G.touched_dot hx hp hxp hy ha hya) h k)

lemma touched_two (hx : x ∈ touchedU X D s t) : (shell (touchedU X D s t) x l).card ≤ 2 := by
  obtain ⟨p,hp,hxp⟩ := touched_contact hx
  apply two_signed (fun y e => 0 < e*turn x y p)
  · intro y hy
    obtain ⟨a,ha,hya⟩ := touched_contact (shell_sub hy)
    exact dir_of_ne (left_ne_zero_of_mul (G.touched_dot hx hp hxp hy ha hya).ne')
  intro y hy z hz e he h k
  by_contra hn
  have hh := same_side_ne G.M.pos (mem_shell.mp hy).2 (mem_shell.mp hz).2 (signed_product he h k) hn
  rcases (mul_ne_zero (show e ≠ 0 by rintro rfl;norm_num at he) hh).lt_or_gt with hu|hu
  · exact G.touched_extreme he hx hp hxp hy hz h (by rwa [turn_swap,mul_neg,neg_pos])
  exact G.touched_extreme he hx hp hxp hz hy k hu

lemma touched_edges : distMult (touchedU X D s t) l ≤ (touchedU X D s t).card := by
  have := cap_mult G.M.pos (fun _ hx => G.touched_two hx)
  omega

lemma erased_zeros :
    distMult (unused X D s) l + betweenCount (zeroT X X D s t) (rim X D s) l ≤
       (unused X D s).card + 5*(zeroT X X D s t).card := by
  have he : rest X D \ zeroT X X D s t = rim X D s ∪ touchedU X D s t := by
    ext x
    simp only [mem_union,touchedU,mem_sdiff,unused]
    by_cases h : x ∈ rim X D s
    · have hh : x ∉ zeroT X X D s t := fun hx => (mem_sdiff.mp (zero_sub hx)).2 h
      simp [h,rim_sub h,hh]
    simp [h]
  have h := erase_short G.M (zero_sub.trans unused_sub : zeroT X X D s t ⊆ rest X D) rest_sub
  rw [split_rest X D s G.M.pos,between_sum _ _ (zeroT X X D s t) _ zero_sub,he] at h
  have hs : touchedU X D s t ⊆ rim X D s ∪ touchedU X D s t := subset_union_right
  have hh := split_mult hs G.M.pos
  rw [show (rim X D s ∪ touchedU X D s t) \ touchedU X D s t = rim X D s by
    ext z
    have hn : z ∈ touchedU X D s t → z ∉ rim X D s := fun hz => (mem_sdiff.mp (touched_sub hz)).2
    simp only [mem_sdiff,mem_union];tauto] at hh
  have hi := G.touched_edges
  have := card_sdiff_add_card_eq_card (zero_sub (X:=X) (C:=X) (D:=D) (s:=s) (t:=t))
  unfold touchedU at *
  omega

end WeakWide
end

-- LevelEnd
section
namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma strict_pass (h : √3*s*l < s^2-t^2+l^2)
    (hx : x ∈ touchedU X D s t) (hw : w ∈ shell (rim X D s) x l)
    (hb : b ∈ X) (hxb : dist x b = t) : dist w b = s := by
  obtain ⟨p,F⟩ := G.leg (touched_sub hx) hw
  apply G.next F.wx hb (G.rest_limit (rim_sub F.hw) hb)
  exact lt_of_not_ge fun hwb => h.ne (F.forward hb hxb hwb h.le).1

lemma strict_count (h : √3*s*l < s^2-t^2+l^2) :
    betweenCount (touchedU X D s t) (rim X D s) l ≤ 2*(oneT X X D s t).card := by
  have hh : betweenCount (oneT X X D s t) (rim X D s) l ≤ (oneT X X D s t).card * 2 := by
    apply bound_between
    intro x hx
    obtain ⟨p,hp,hxp⟩ := touched_contact (touched_single hx)
    apply circles_bound (ne_of_length hxp G.tpos) (r:=l) (s:=s)
    · exact fun _ hw => (mem_shell.mp hw).2
    exact fun _ hw => (dist_comm _ _).trans (G.strict_pass h (touched_single hx) hw hp hxp)
  have hk : betweenCount (touchedU X D s t \ oneT X X D s t) (rim X D s) l = 0 := by
    apply sum_eq_zero
    intro x hx
    obtain ⟨hx,hk⟩ := mem_sdiff.mp hx
    have h₁ : (shell X x t).card ≠ 1 := fun he => hk (mem_filter.mpr ⟨touched_sub hx,he⟩)
    have := touched_degree hx
    obtain ⟨p,hp,q,hq,hn⟩ := one_lt_card.mp (show 1 < (shell X x t).card by omega)
    obtain ⟨hp,hxp⟩ := mem_shell.mp hp
    obtain ⟨hq,hxq⟩ := mem_shell.mp hq
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro w hw
    exact G.no_shared (rim_sub (shell_sub hw)) (unused_sub (touched_sub hx)) hp hq hn hxp hxq
      (G.strict_pass h hx hw hp hxp) (G.strict_pass h hx hw hq hxq)
  rw [between_sum _ _ _ _ touched_single,hk,zero_add,mul_comm]
  exact hh

lemma strict_cost (h : √3*s*l < s^2-t^2+l^2) :
    distMult (unused X D s) l + betweenCount (unused X D s) (rim X D s) l ≤
      (unused X D s).card + 2*(oneT X X D s t).card + 5*(zeroT X X D s t).card := by
  have hh := G.strict_count h
  unfold touchedU at hh
  rw [between_sum _ _ (zeroT X X D s t) _ zero_sub]
  have := G.erased_zeros
  omega

end Tilted

lemma HighField.multi_count (P : HighField X D s t) :
    (claimEnds X D s t).card ≤ (rim X D s \ simpleRim X D s).card := by
  apply relation_bound (fun a z => ∃ b c, FixedCorner X D s a b c z)
  · intro a ha
    obtain ⟨_,_,_,_,z,_,F⟩ := P.at_end ha
    have hn : z ∉ simpleRim X D s := fun h => by
      have := (mem_filter.mp h).2
      have := F.L.support_size
      omega
    exact ⟨z,mem_sdiff.mpr ⟨F.L.wz,hn⟩,_,_,F.L⟩
  rintro _ _ _ _ _ _ ⟨_,_,F⟩ ⟨_,_,K⟩
  exact F.same_hub K

lemma LevelFans.impossible {α : ℝ} (P : LevelFans X D s t l α) : False := by
  have := P.five_claims
  have := P.seven_ends
  have := P.long_need
  have := P.multi_count
  have := P.field.strict_cost P.strong
  have := P.field.simple_bound
  have h := P.star_need
  rw [split_rest X D s P.M.pos] at h
  have := card_sdiff_add_card_eq_card (show simpleRim X D s ⊆ rim X D s from simple_sub)
  have hi : (unused X D s).card + (rim X D s).card = (rest X D).card :=
    card_sdiff_add_card_eq_card rim_sub
  omega

theorem HighThird.must_mark (G : HighThird X D s t) (H : LargeSpine X D) :
    ∃ e z a b p x, CenterMark X D s t e z a b p x ∧ z ∉ fixedY X D s := by
  by_contra! h
  obtain ⟨l,M⟩ := G.minimal
  obtain ⟨α,F⟩ := (H.weak_wide G M).level_fans H (fun _ _ _ _ _ _ => h _ _ _ _ _ _)
  exact F.impossible
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- MarkFrame
section
structure MarkFrame (X : Finset Pt) (D s t e : ℝ) (p a x b : Pt) : Prop
    extends HighField X D s t where
  room : LargeSpine X D
  key : Base (active X D) p a
  leaf : p ∈ tipsD X D
  vx : x ∈ active X D
  vb : b ∈ active X D
  px : dist p x = s
  pb : dist p b = s
  lowerX : t ≤ dist x b
  upperX : dist x b ≤ s
  sign : e^2=1
  left : Spin e p x a
  right : Spin e p a b
  annex : ∀ u ∈ X, dist a u = D → u = p ∨ dist x u = D ∨ dist b u = D

namespace CenterMark
variable (F : CenterMark X D s t e z a b p x) (G : WeakField X D s t l)
  (H : LargeSpine X D) (hn : z ∉ fixedY X D s)
include F

lemma annex (hu : u ∈ X) (hau : dist a u = D) (hn : u ≠ p)
    (hx : dist x u ≠ D) (hb : dist b u ≠ D) : False := by
  have k := (F.s_center F.axis.rev hu F.xb F.za ((dist_comm _ _).trans hau)
    F.zb.ge F.hzx.ge ((dist_comm _ _).trans_le (F.cap _ F.xb _ hu hb))
    ((dist_comm _ _).trans_le (F.cap _ F.hx _ hu hx))
    (F.rest_limit (last_rest F.hz) hu)).1
  have hab := F.mixed F.xp F.xa F.xb F.pa F.pb
  exact F.unequal_partners F.xa hu F.xp hn hau (F.base_pin F.key.flip)
    F.hb F.face.bc (hab.trans F.lt.le) (by rw [dist_comm b u,dist_comm b p,k,F.pb])

include G H hn

lemma both_pins : x ∈ active X D ∧ b ∈ active X D := by
  have hxb := G.shared_far F.xp (last_rest F.hz) F.neq F.hzx F.zb F.px F.pb
  have hp := F.p_tip hn
  have limit (y : Pt) (hy : y ∈ X) (h : ∀ i ∈ X, ∀ j ∈ X, dist i j = D →
      dist p i = D ∨ dist p j = D ∨ dist y i = D ∨ dist y j = D) : False := by
    obtain ⟨i,hi,j,hj,hij,hin,hjn⟩ := H (insert a (shell (spine X D) y D))
      ((card_insert_le _ _).trans (Nat.succ_le_succ (G.spine_two hy)))
    simp only [mem_insert,mem_shell,hi,hj,true_and,not_or] at hin hjn
    rcases h i (spine_X hi) j (spine_X hj) hij with k|k|k|k
    · exact hin.1 (tipsD_unique hp (spine_X hi) F.xa k F.pa)
    · exact hjn.1 (tipsD_unique hp (spine_X hj) F.xa k F.pa)
    · exact hin.2 k
    exact hjn.2 k
  constructor
  · by_contra hx
    apply limit b F.xb
    intro i hi j hj hij
    have hu := mem_rest.mpr (show x ∈ X ∧ x ∉ active X D from ⟨F.hx,hx⟩)
    have := (G.rest_limit hu hi).trans_lt G.gap |>.ne
    have := (G.rest_limit hu hj).trans_lt G.gap |>.ne
    have := G.cover F.xp F.hx F.xb F.px F.pb hxb hi hj hij
    tauto
  by_contra hb
  apply limit x F.hx
  intro i hi j hj hij
  have hu := mem_rest.mpr (show b ∈ X ∧ b ∉ active X D from ⟨F.xb,hb⟩)
  have := (G.rest_limit hu hi).trans_lt G.gap |>.ne
  have := (G.rest_limit hu hj).trans_lt G.gap |>.ne
  have := G.cover F.xp F.hx F.xb F.px F.pb hxb hi hj hij
  tauto

lemma frame : ∃ f, MarkFrame X D s t f p a x b := by
  obtain ⟨vx,vb⟩ := F.both_pins G H hn
  have hpx := ne_of_length F.px G.positive
  have hpb := ne_of_length F.pb G.positive
  have hxa : x ≠ a := by rintro rfl;exact G.gap.ne (F.px.symm.trans F.pa)
  obtain ⟨f,hf,h⟩ := dir_of_ne (G.held.general F.key.left vx F.va hpx F.key.ne hxa)
  have h : Spin f p x a := h
  have k : Spin f p a b := by
    apply (G.held.spin_or hf F.key.left F.va vb F.key.ne hpb F.face.bc).resolve_right
    intro hb
    rcases G.held.spin_or hf F.key.left vx vb hpx hpb F.neq with hu|hu
    · exact G.gap.ne (F.pb.symm.trans (G.sector_long F.key.left vx vb F.va hu hb F.px.ge
        (G.gap.le.trans_eq F.pa.symm)))
    exact G.gap.ne (F.px.symm.trans (G.sector_long F.key.left vb vx F.va hu h F.pb.ge
      (G.gap.le.trans_eq F.pa.symm)))
  exact ⟨f,G.toHighField,H,F.key,F.p_tip hn,vx,vb,F.px,F.pb,
    G.shared_far F.xp (last_rest F.hz) F.neq F.hzx F.zb F.px F.pb,F.cap_xb,hf,h,k,
    fun u hu hau => by by_contra! h;exact F.annex hu hau h.1 h.2.1 h.2.2⟩

end CenterMark

lemma MarkFrame.swap (F : MarkFrame X D s t e p a x b) :
    MarkFrame X D s t (-e) p a b x :=
  ⟨F.toHighField,F.room,F.key,F.leaf,F.vb,F.vx,F.pb,F.px,F.lowerX.trans_eq (dist_comm _ _),
    (dist_comm _ _).trans_le F.upperX,sign_neg F.sign,F.right.rev,F.left.rev,
    fun u hu h => (F.annex u hu h).imp_right Or.symm⟩
end

-- MarkArc
section
def pinFlank (X : Finset Pt) (D e : ℝ) (p x : Pt) :=
  (spine X D).filter fun y => Spin e p y x

def flankEdge (X : Finset Pt) (D e : ℝ) (p x b : Pt) :=
  pinFlank X D e p x \ shell (spine X D) b D

lemma pinFlank_sub : pinFlank X D e p x ⊆ spine X D := filter_subset _ _

namespace MarkFrame
variable (F : MarkFrame X D s t e p a x b)
include F

lemma pa : dist p a = D := F.base_pin F.key
lemma px_b : Spin e p x b := F.held.spin F.key.left F.vx F.key.right F.vb F.left F.right

lemma left_of (hy : y ∈ active X D) (h : Spin e p y a) (hn : y ≠ x) :
    Spin e p y x := by
  apply (F.held.spin_or F.sign F.key.left hy F.vx h.ab F.left.ab hn).resolve_right
  intro k
  have hd := F.sector_long F.key.left F.vx hy F.key.right k h F.px.ge (F.gap.le.trans_eq F.pa.symm)
  exact h.bc (tipsD_unique F.leaf (active_sub hy) (active_sub F.key.right) hd F.pa)

lemma partition (hy : y ∈ spine X D) (hp : y ≠ p) (ha : y ≠ a) (hx : y ≠ x) (hb : y ≠ b) :
    y ∈ pinFlank X D e p x ∨ y ∈ pinFlank X D (-e) p b := by
  rcases F.held.spin_or F.sign F.key.left (spine_sub hy) F.key.right hp.symm F.key.ne ha with k|k
  · exact .inl (mem_filter.mpr ⟨hy,F.left_of (spine_sub hy) k hx⟩)
  exact .inr (mem_filter.mpr ⟨hy,F.swap.left_of (spine_sub hy) k.rev hb⟩)

lemma b_partner (hy : y ∈ active X D) (hby : dist b y = D) : Spin e p y x := by
  have hp : p ≠ y := by rintro rfl;exact F.gap.ne (F.pb.symm.trans ((dist_comm _ _).trans hby))
  have ha : a ≠ y := by
    rintro rfl
    have h := F.mixed (active_sub F.key.left) (active_sub F.key.right) (active_sub F.vb) F.pa F.pb
    exact (h.trans_lt (F.lt.trans F.gap)).ne ((dist_comm _ _).trans hby)
  apply F.left_of hy _ (fun h => (F.upperX.trans_lt F.gap).ne ((dist_comm _ _).trans (h ▸ hby)))
  exact spin_neg.mp (F.key.cross (F.pin_base (active_sub F.vb) (active_sub hy) hby)
    (sign_neg F.sign) F.right.rev hp ha)

lemma left_long (hy : y ∈ pinFlank X D e p x) : s ≤ dist b y := by
  have vy := spine_sub (pinFlank_sub hy)
  have py := (mem_filter.mp hy).2
  have h₁ := F.held.spin F.key.left vy F.vx F.vb py F.px_b
  have h₂ := F.held.mid_spin F.key.left vy F.vx F.vb py F.px_b
  by_contra! hn
  obtain ⟨u,hu,hbu⟩ := active_support F.vb
  rcases F.pins_paired.toMutual.incline_dir F.vb F.key.left vy F.vx h₁.rot.rot h₂.rot.rot
    ⟨u,hu,(hn.trans F.gap).trans_eq hbu.symm⟩ with k|k
  · exact hn.not_ge (((dist_comm _ _).trans F.pb).symm.trans_le k.le)
  exact k.not_ge ((F.cap_t (active_sub F.vb) (active_sub vy) hn).trans
    (F.lowerX.trans_eq (dist_comm _ _)))

lemma left_upper (hy : y ∈ pinFlank X D e p x) : dist x y ≠ D := by
  intro h
  have h₁ := spin_neg.mp (F.swap.b_partner (spine_sub (pinFlank_sub hy)) h)
  have h₂ := (mem_filter.mp hy).2
  exact h₁.skew (F.held.spin F.key.left (spine_sub (pinFlank_sub hy)) F.vx F.vb h₂ F.px_b)

lemma left_subset : shell (spine X D) b D ⊆ pinFlank X D e p x := by
  intro y hy
  exact mem_filter.mpr ⟨shell_sub hy,F.b_partner (spine_sub (shell_sub hy)) (mem_shell.mp hy).2⟩

lemma left_price (hy : y ∈ flankEdge X D e p x b) : dist b y = s ∧ dist x b < s := by
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  have vy := spine_sub (pinFlank_sub hy)
  have hby : dist b y ≠ D := fun k => hn (mem_shell.mpr ⟨pinFlank_sub hy,k⟩)
  refine ⟨(F.cap _ (active_sub F.vb) _ (active_sub vy) hby).antisymm (F.left_long hy),?_⟩
  by_contra! h
  have py := (mem_filter.mp hy).2
  exact hby (F.sector_long F.vb F.key.left vy F.vx
    (F.held.spin F.key.left vy F.vx F.vb py F.px_b).rot.rot
    (F.held.mid_spin F.key.left vy F.vx F.vb py F.px_b).rot.rot
    (F.pb.ge.trans_eq (dist_comm _ _)) (h.trans_eq (dist_comm _ _)))

lemma last_left (hy : y ∈ flankEdge X D e p x b) (hu : u ∈ pinFlank X D e p x)
    (hn : u ≠ y) : Spin e p u y := by
  have vy := spine_sub (pinFlank_sub (sdiff_subset hy))
  have vu := spine_sub (pinFlank_sub hu)
  have py := (mem_filter.mp (sdiff_subset hy)).2
  have pu := (mem_filter.mp hu).2
  apply (F.held.spin_or F.sign F.key.left vu vy pu.ab py.ab hn).resolve_right
  intro h
  have kb := F.held.spin F.key.left vu F.vx F.vb pu F.px_b
  have hk := F.sector_long F.vb F.key.left vy vu
    (F.held.spin F.key.left vy vu F.vb h kb).rot.rot
    (F.held.mid_spin F.key.left vy vu F.vb h kb).rot.rot (F.pb.ge.trans_eq (dist_comm _ _))
    (F.left_long hu)
  exact F.gap.ne ((F.left_price hy).1.symm.trans hk)

lemma left_one : (flankEdge X D e p x b).card ≤ 1 := by
  apply card_le_one.mpr
  intro y hy u hu
  by_contra hn
  exact (F.last_left hy (sdiff_subset hu) (Ne.symm hn)).skew (F.last_left hu (sdiff_subset hy) hn)

end MarkFrame
end

-- MarkEdge
section
namespace MarkFrame
variable (F : MarkFrame X D s t e p a x b)
include F

lemma flank_before (hy : y ∈ pinFlank X D e p x) : Spin e p y a :=
  F.held.spin F.key.left (spine_sub (pinFlank_sub hy)) F.vx F.key.right
    (mem_filter.mp hy).2 F.left

lemma separated (hy : y ∈ pinFlank X D e p x) (hu : u ∈ pinFlank X D (-e) p b) :
    Spin e p y u :=
  F.held.spin F.key.left (spine_sub (pinFlank_sub hy)) F.key.right (spine_sub (pinFlank_sub hu))
    (F.flank_before hy) (spin_neg.mp (F.swap.flank_before hu))

lemma edge_partner (hy : y ∈ flankEdge X D e p x b)
    (hu : u ∈ spine X D) (hyu : dist y u = D) : dist x u = D := by
  have hy' := sdiff_subset hy
  have vy := pinFlank_sub hy'
  have hb := (F.left_price hy).1
  have hby := hb.trans_ne F.gap.ne
  have hxy := F.left_upper hy'
  have hpy : dist p y ≠ D := fun h => (F.flank_before hy').bc
    (tipsD_unique F.leaf (spine_X vy) (active_sub F.key.right) h F.pa)
  have hpu : dist p u ≠ D := by
    intro h
    have h' := tipsD_unique F.leaf (spine_X hu) (active_sub F.key.right) h F.pa
    subst u
    rcases F.annex _ (spine_X vy) ((dist_comm _ _).trans hyu) with k|k|k
    · exact (F.flank_before hy').ab k.symm
    · exact hxy k
    exact hby k
  have hbu : dist b u ≠ D := ((dist_comm _ _).trans_lt
    ((F.mixed (spine_X vy) (spine_X hu) (active_sub F.vb) hyu ((dist_comm _ _).trans hb)).trans_lt
      (F.lt.trans F.gap))).ne
  rcases F.cover (active_sub F.key.left) (active_sub F.vx) (active_sub F.vb) F.px F.pb F.lowerX
    (spine_X vy) (spine_X hu) hyu with k|k|k|k|k|k <;> tauto

lemma edge_first (hy : y ∈ flankEdge X D e p x b) :
    ∃ u ∈ pinFlank X D (-e) p b, dist y u = D ∧ dist x u = D ∧
      ∀ v ∈ pinFlank X D (-e) p b, u ≠ v → Spin e p u v := by
  have hy' := sdiff_subset hy
  have vy := spine_sub (pinFlank_sub hy')
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (shell (spine X D) y D).card by
    rw [F.spine_degree vy];omega)
  obtain ⟨hu,hyu⟩ := mem_shell.mp hu
  have hxu := F.edge_partner hy hu hyu
  have hu' := F.swap.left_subset (mem_shell.mpr ⟨hu,hxu⟩)
  refine ⟨u,hu',hyu,hxu,?_⟩
  intro v hv hn
  have hvs := pinFlank_sub hv
  have vu := spine_sub hu
  have vv := spine_sub hvs
  apply (F.held.spin_or F.sign F.key.left vu vv (F.separated hy' hu').ac
    (F.separated hy' hv).ac hn).resolve_right
  intro k
  have h₁ := F.held.mid_spin F.key.left vy F.vb vv
    (F.held.spin F.key.left vy F.key.right F.vb (F.flank_before hy') F.right)
    (spin_neg.mp (mem_filter.mp hv).2)
  have h₂ := F.held.mid_spin F.key.left vy vv vu (F.separated hy' hv) k
  have hyv := F.sector_long vy F.vb vv vu h₁ h₂ ((F.left_price hy).1.ge.trans_eq (dist_comm _ _))
    (F.gap.le.trans_eq hyu.symm)
  exact F.no_four (active_sub F.vx) (active_sub vy) (spine_X hu) (spine_X hvs)
    (mem_filter.mp hy').2.bc.symm hn hxu (F.edge_partner hy hvs hyv) hyu hyv

lemma edge_lone (hy : y ∈ flankEdge X D e p x b) :
    flankEdge X D (-e) p b x = ∅ := by
  obtain ⟨u,hu,_,hxu,hf⟩ := F.edge_first hy
  apply eq_empty_of_forall_notMem
  intro v hv
  have hn : u ≠ v := by
    rintro rfl
    exact (mem_sdiff.mp hv).2 (mem_shell.mpr ⟨pinFlank_sub hu,hxu⟩)
  exact (hf v (sdiff_subset hv) hn).skew (spin_neg.mp (F.swap.last_left hv hu hn))

end MarkFrame
end

-- MarkOrder
section
namespace MarkFrame
variable (F : MarkFrame X D s t e p a x b)
include F

lemma flank_size : (pinFlank X D e p x).card =
    (shell (spine X D) b D).card + (flankEdge X D e p x b).card := by
  have := card_sdiff_add_card_eq_card F.left_subset
  unfold flankEdge
  omega

lemma total_spine :
    (spine X D).card ≤ 4 + (pinFlank X D e p x).card + (pinFlank X D (-e) p b).card := by
  let C : Finset Pt := {p,a,x,b}
  have hs : spine X D ⊆ C ∪ pinFlank X D e p x ∪ pinFlank X D (-e) p b := by
    intro u hu
    by_cases h : u ∈ C
    · exact mem_union_left _ (mem_union_left _ h)
    simp only [C,mem_insert,mem_singleton,not_or] at h
    exact mem_union.mpr ((F.partition hu h.1 h.2.1 h.2.2.1 h.2.2.2).imp_left (mem_union_right _))
  have hk : C.card ≤ 4 := (card_insert_le _ _).trans (Nat.succ_le_succ card_le_three)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hk le_rfl)) le_rfl))

lemma count_all :
    (spine X D).card ≤ 8 + (flankEdge X D e p x b).card + (flankEdge X D (-e) p b x).card := by
  have := F.total_spine
  have := F.flank_size
  have := F.swap.flank_size
  have := F.spine_two (active_sub F.vx)
  have := F.spine_two (active_sub F.vb)
  omega

lemma edge_thin (hy : y ∈ flankEdge X D e p x b) :
    (shell (spine X D) y D).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  by_contra h
  obtain ⟨hi,hyi⟩ := mem_shell.mp hi
  obtain ⟨hj,hyj⟩ := mem_shell.mp hj
  exact F.no_four (spine_X (pinFlank_sub (sdiff_subset hy))) (active_sub F.vx)
    (spine_X hi) (spine_X hj) (mem_filter.mp (sdiff_subset hy)).2.bc h hyi hyj
    (F.edge_partner hy hi hyi) (F.edge_partner hy hj hyj)

lemma no_same (hu : u ∈ pinFlank X D e p x) (hv : v ∈ pinFlank X D e p x) :
    dist u v ≠ D := by
  intro h
  have H := F.flank_before hv
  exact H.skew (F.key.cross (F.pin_base (spine_X (pinFlank_sub hu)) (spine_X (pinFlank_sub hv)) h)
    F.sign (F.flank_before hu) H.ab H.bc.symm)

lemma split_ban (hx : x ∈ spine X D) (hy : y ∈ flankEdge X D e p x b)
    (hi : i ∈ pinFlank X D e p x) (hj : j ∈ pinFlank X D (-e) p b) (hin : i ≠ y) :
    dist i j ≠ D := by
  intro h
  obtain ⟨u,hu,hyu,hxu,hf⟩ := F.edge_first hy
  have vy := pinFlank_sub (sdiff_subset hy)
  have vi := pinFlank_sub hi
  have vj := pinFlank_sub hj
  have vu := pinFlank_sub hu
  have hiy := F.last_left hy hi hin
  have hiu := F.separated hi hu
  have hn : u ≠ j := by
    rintro rfl
    have hh : ({i,y,x} : Finset Pt) ⊆ shell (spine X D) u D := by
      rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_shell.mpr ⟨vi,(dist_comm _ _).trans h⟩,mem_shell.mpr ⟨vy,(dist_comm _ _).trans hyu⟩,
        mem_shell.mpr ⟨hx,(dist_comm _ _).trans hxu⟩⟩
    have hc := (card_le_card hh).trans (F.spine_two (spine_X vu))
    simp [hin,(mem_filter.mp hi).2.bc,(mem_filter.mp (sdiff_subset hy)).2.bc] at hc
  have h₁ := F.held.mid_spin F.key.left (spine_sub vi) (spine_sub vy) (spine_sub vj)
    hiy (F.separated (sdiff_subset hy) hj)
  have h₂ := F.held.mid_spin F.key.left (spine_sub vi) (spine_sub vu) (spine_sub vj)
    hiu (hf _ hj hn)
  exact h₂.skew ((F.pin_base (spine_X vi) (spine_X vj) h).cross
    (F.pin_base (spine_X vy) (spine_X vu) hyu) F.sign h₁ hiu.bc hn.symm)

end MarkFrame
end

-- MarkSeven
section
namespace MarkFrame
variable (F : MarkFrame X D s t e p a x b)
include F

lemma edge_cover (hx : x ∈ spine X D) (hy : y ∈ flankEdge X D e p x b) :
    VertexCoverD (spine X D) D ({a,x,b,y} ∩ spine X D) := by
  intro i j hi hj hij
  simp only [mem_inter,hi,hj,and_true,mem_insert,mem_singleton]
  by_contra! h
  obtain ⟨⟨ia,ix,ib,iy⟩,⟨ja,jx,jb,jy⟩⟩ := h
  have ip : i ≠ p := by
    rintro rfl
    exact ja (tipsD_unique F.leaf (spine_X hj) (active_sub F.key.right) hij F.pa)
  have jp : j ≠ p := by
    rintro rfl
    exact ia (tipsD_unique F.leaf (spine_X hi) (active_sub F.key.right) ((dist_comm _ _).trans hij) F.pa)
  rcases F.partition hi ip ia ix ib with h|h <;> rcases F.partition hj jp ja jx jb with k|k
  · exact F.no_same h k hij
  · exact F.split_ban hx hy h k iy hij
  · exact F.split_ban hx hy k h jy ((dist_comm _ _).trans hij)
  exact F.swap.no_same h k hij

lemma edge_seven (hy : y ∈ flankEdge X D e p x b) :
    (hubs X D).card + components X D ≤ 7 := by
  by_cases hx : x ∈ spine X D
  case neg =>
    have he := F.spine_degree F.vx
    rw [if_neg (fun h => hx (F.hubs_spine h))] at he
    have hk := F.swap.flank_size
    rw [F.edge_lone hy,card_empty] at hk
    have := F.flank_size
    have := F.left_one
    have := F.spine_two (active_sub F.vb)
    have := F.total_spine
    have := F.spine_size
    have := F.positive_components
    omega
  let A := ({a,x,b,y} : Finset Pt) ∩ spine X D
  have ha : A ⊆ spine X D := inter_subset_right
  have hc : A.card ≤ 4 := (card_le_card (show A ⊆ {a,x,b,y} from inter_subset_left)).trans
    ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_three))
  have h₁ := (F.edge_cover hx hy).edge_count F.pos ha
  rw [F.spine_edges] at h₁
  have hya : y ∈ A := mem_inter.mpr ⟨by simp,pinFlank_sub (sdiff_subset hy)⟩
  have h₂ : betweenCount (A.erase y) (spine X D) D ≤ (A.erase y).card*2 :=
    bound_between (fun _ hu => F.spine_two (spine_X (ha (mem_of_mem_erase hu))))
  have h₃ : betweenCount (A.erase y) (spine X D) D + (shell (spine X D) y D).card =
      betweenCount A (spine X D) D := sum_erase_add _ _ hya
  have := card_erase_add_one hya
  have := F.edge_thin hy
  change (hubs X D).card + components X D + distMult A D = betweenCount A (spine X D) D at h₁
  omega

lemma seven : (hubs X D).card + components X D ≤ 7 := by
  by_cases h : (flankEdge X D e p x b).Nonempty
  · obtain ⟨_,hy⟩ := h;exact F.edge_seven hy
  by_cases k : (flankEdge X D (-e) p b x).Nonempty
  · obtain ⟨_,hy⟩ := k;exact F.swap.edge_seven hy
  have hh := F.count_all
  rw [not_nonempty_iff_eq_empty.mp h,not_nonempty_iff_eq_empty.mp k,card_empty,F.spine_size] at hh
  have := F.positive_components
  omega

end MarkFrame
end

-- TiltSlot
section
namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma tilt_notch (J : Jump (outer X D s) e a p b q) (h : dist b p = s)
    (hc : 0 < cutSum X D s t e a p) : a ∈ active X D ∧ b ∈ tipsD X D := by
  obtain ⟨z,F,hz⟩ := cutSum_pos hc
  obtain ⟨_,H⟩ := (F.center_or J).resolve_left (fun k => k.1.ne h)
  exact ⟨H.va,H.p_tip hz⟩

lemma tilt_cut (J : Jump (outer X D s) e a p b q) (h : dist b p = s) :
    cutSum X D s t e a p ≤ 1 := by
  have H := (cutSum_le X D s t e a p).trans (bandSum_limit J)
  rw [flagN_off (not_lt.mpr (G.lt.le.trans_eq h.symm)),add_zero] at H
  exact H.trans (flagN_le _)

lemma tilt_non (J : Jump (outer X D s) e a p b q) (h : dist b p ≠ s)
    (hs : HasSlot X D s a p) : cutSum X D s t e a p = 0 := by
  by_contra! hn
  obtain ⟨_,F,_⟩ := cutSum_pos (Nat.pos_of_ne_zero hn)
  exact ((F.center_or J).resolve_right (fun ⟨_,H⟩ => h H.pb)).2 hs

lemma tilt_single (J : Jump (outer X D s) e a p b q) (h : dist b p = s) (k : dist a q ≠ s) :
    slotCost X D s t e a p ≤ 2 +
      flagN (dist a q < t ∧ ¬HasSlot X D s a p) := by
  have H := (G.paid_slot J h).1
  have hh := G.tilt_cut J h
  by_cases hs : HasSlot X D s a p
  · rw [flagN_of hs,G.tilt_non J.rev (by rwa [dist_comm]) (slot_flip.mpr hs)] at H
    omega
  rw [flagN_off hs] at H
  have hc := (cutSum_le X D s t (-e) p a).trans (bandSum_limit J.rev)
  rw [dist_comm q a] at hc
  have h₁ := flagN_le (p ∈ active X D)
  have h₂ := flagN_mono (P:=dist a q < t) (fun hk => And.intro hk hs)
  omega

lemma tilt_both (J : Jump (outer X D s) e a p b q) (h : dist b p = s) (k : dist a q = s) :
    slotCost X D s t e a p ≤ cutSum X D s t e a p + cutSum X D s t (-e) p a := by
  obtain ⟨_,_,E⟩ := G.paid_slot J h
  suffices ¬ 0 < (∑ z ∈ lastLayer X D s, openWeight X D s t e a p z) by omega
  intro hm
  obtain ⟨z,⟨hz,Z,ht⟩,_⟩ := (openSum_cases X D s t e a p).resolve_left hm.ne'
  obtain ⟨w,hw,hzw⟩ := tDegree_pos.mp ht
  have F : SlotInner X D s t e z a p b q := ⟨G.toHighRay,hz,Z,J⟩
  exact G.main.not_ge (F.squeeze h ((dist_comm _ _).trans k) hw hzw)

lemma tilt_pay (J : Jump (outer X D s) e a p b q) (h : dist b p = s) (k : dist a q = s) :
    2*(cutSum X D s t e a p + cutSum X D s t e b q + endCost X D s t a b) ≤
      3*(flagN (a ∈ active X D)+flagN (b ∈ active X D)) := by
  have h₁ := G.tilt_cut J h
  have h₂ := G.tilt_cut J.swap k
  have h₃ := endCost_cap X D s t a b
  by_cases hn : a ∈ active X D ∧ b ∈ active X D
  · rw [flagN_of hn.1,flagN_of hn.2]
    by_cases hc : 0 < cutSum X D s t e a p ∧ 0 < cutSum X D s t e b q
    · have hb := (G.tilt_notch J h hc.1).2
      have ha := (G.tilt_notch J.swap k hc.2).2
      have no {i j : Pt} (hi : i ∈ tipsD X D) : wayCost X D s t i j = 0 := by
        by_contra! hw
        obtain ⟨_,_,_,_,L,_,_⟩ := clash_witness (pos_way (Nat.pos_of_ne_zero hw))
        exact (mem_sdiff.mp hi).2 L.hub
      rw [endCost,no ha,no hb]
      omega
    omega
  have h₄ : ¬ 0 < cutSum X D s t e a p := fun r => by
    obtain ⟨u,v⟩ := G.tilt_notch J h r
    exact hn ⟨u,tipsD_sub v⟩
  have h₅ : ¬ 0 < cutSum X D s t e b q := fun r => by
    obtain ⟨u,v⟩ := G.tilt_notch J.swap k r
    exact hn ⟨tipsD_sub v,u⟩
  have h₆ : ¬ 0 < endCost X D s t a b := fun r => hn (endCost_pins r)
  omega

end Tilted
end

-- TiltPaid
section
def TiltPaid (X : Finset Pt) (D s t e : ℝ) (a p b q : Pt) : Prop :=
  2*(slotCost X D s t e a p + slotCost X D s t e b q +
    endCost X D s t a b + endCost X D s t p q) ≤
  3*(flagN (a ∈ active X D) + flagN (p ∈ active X D) + flagN (b ∈ active X D) + flagN (q ∈ active X D)) +
    4*flagN (dist b p < t) + 4*flagN (dist a q < t)

lemma TiltPaid.swap (H : TiltPaid X D s t e a p b q) : TiltPaid X D s t e b q a p := by
  unfold TiltPaid at *
  rw [endCost_swap X D s t b,endCost_swap X D s t q]
  omega

namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma tilt_one
    (J : Jump (outer X D s) e a p b q) (h : dist b p = s) (k : dist a q ≠ s)
    (hc : 0 < endCost X D s t a b + endCost X D s t p q) :
    TiltPaid X D s t e a p b q := by
  obtain ⟨ha,hb,hp,hq⟩ := G.single_pins J k hc
  have h₁ := G.tilt_single J h k
  have h₂ := G.tilt_single J.rev.swap ((dist_comm _ _).trans h) (by rwa [dist_comm])
  rw [slotCost_rev,dist_comm q a,slot_flip] at h₂
  unfold TiltPaid
  rw [flagN_of ha,flagN_of hb,flagN_of hp,flagN_of hq]
  have h₅ := endCost_cap X D s t a b
  have h₆ := endCost_cap X D s t p q
  have h₇ := flagN_mono (fun h : dist a q < t ∧ ¬HasSlot X D s a p => h.1)
  have h₈ := flagN_mono (fun h : dist a q < t ∧ ¬HasSlot X D s b q => h.1)
  by_cases H : 0 < endCost X D s t a b
  · by_cases K : 0 < endCost X D s t p q
    · have L := (G.one_side J k H).2
      rw [endCost_swap] at K
      have R := slot_flip.mp (G.one_side J.rev.swap (by rwa [dist_comm]) K).2
      rw [flagN_off (fun u : dist a q < t ∧ ¬HasSlot X D s a p => u.2 L)] at h₁
      rw [flagN_off (fun u : dist a q < t ∧ ¬HasSlot X D s b q => u.2 R)] at h₂
      rw [flagN_of (G.skew_short J h k L R)]
      omega
    omega
  omega

lemma tilt_paid
    (J : Jump (outer X D s) e a p b q) : TiltPaid X D s t e a p b q := by
  rcases eq_or_ne (endCost X D s t a b + endCost X D s t p q) 0 with hh|hh
  · have h₁ := slotCost_le (t:=t) J
    have h₂ := slotCost_le (t:=t) J.swap
    rw [dist_comm q a] at h₁
    rw [dist_comm p b] at h₂
    unfold TiltPaid
    omega
  have hc := Nat.pos_of_ne_zero hh
  by_cases h : dist b p = s
  · by_cases k : dist a q = s
    · have h₁ := G.tilt_both J h k
      have h₂ := G.tilt_both J.swap k h
      have h₃ := G.tilt_pay J h k
      have h₄ := G.tilt_pay J.rev ((dist_comm _ _).trans k) ((dist_comm _ _).trans h)
      unfold TiltPaid
      omega
    exact G.tilt_one J h k hc
  have k : dist a q = s := by
    rcases cost_split hc with L|L
    · rcases G.with_end J L with R|R|R
      · exact R.1
      · exact R.1
      exact (h R.1).elim
    have h' : dist p b ≠ s := by rwa [dist_comm]
    exact (dist_comm _ _).trans (G.one_side J.rev h' L).1
  rw [endCost_swap X D s t a b,endCost_swap X D s t p q] at hc
  exact (G.tilt_one J.swap k h hc).swap

end Tilted
end

-- TiltTotal
section
namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma tilt_gaps (he : e^2=1) :
    2*((∑ z ∈ lastLayer X D s, cleanTotal X D s t e z) +
      ((clashes X X D s t).card + (clashes X (outer X D s) D s t).card)) ≤
    2*(4*components X D+2*(shortJumps (outer X D s) e t).card) +
      4*components X D := by
  let f := fun m : Pt × Pt => slotCost X D s t e m.1 m.2
  let g := jumpBase X D s t e
  let d := fun m : Pt × Pt => flagN (m.1 ∈ active X D) + flagN (m.2 ∈ active X D)
  let m' := mates (outer X D s) e
  have h : ∀ m ∈ allJumps X D s e, 2*(f m + f (m' m) + payEnds X D s t e m) ≤
      2*(g m + g (m' m)) + (d m + d (m' m)) := by
    rintro ⟨a,p⟩ hm
    obtain ⟨_,_,b,q,J⟩ := mem_jumps.mp hm
    have F : Jump (outer X D s) e a p b q := J
    have H := G.tilt_paid F
    have h' := facing_eq F.end_right
    simp only [f,g,m',jumpBase,payEnds,d,mates_eq F,
      facing_eq F.start,facing_eq F.finish,h']
    unfold TiltPaid at H
    omega
  have hk := sum_le_sum h
  simp only [sum_add_distrib,← mul_sum,G.end_total he] at hk
  unfold m' at hk
  rw [sum_mates _ _ _ _ f,sum_mates _ _ _ _ g,sum_mates _ _ _ _ d] at hk
  have hd : (∑ m ∈ allJumps X D s e, d m) = 4*components X D := by
    unfold d
    rw [sum_add_distrib,(G.jump_sides he).1,(G.jump_sides he).2]
    omega
  have hf : (∑ m ∈ allJumps X D s e, f m) = ∑ z ∈ lastLayer X D s, cleanTotal X D s t e z :=
    Top.sum_slots _ _ _ _ _
  have hg : (∑ m ∈ allJumps X D s e, g m) ≤ 4*components X D+2*(shortJumps (outer X D s) e t).card :=
    G.jumpBase_sum he t
  omega

set_option maxHeartbeats 600000 in
lemma tilt_raw (he : e^2=1) :
    2*(2*(distMult X s + distMult X t) + 4*(zeroT X X D s t).card+2*(oneT X X D s t).card+
        (vacantFrames X D s t e).card + layerRemainder X D s t e +
        ((clashes X X D s t).card + (clashes X (outer X D s) D s t).card)) ≤
    2*(4*(lastLayer X D s).card + 8*components X D + 4*(innerEnds X D s).card +
        2*(pinFrames X D s t e).card + (∑ z ∈ singleEnd X D s, seatSum X D s t z) +
        2*middleTotal X D s t + (wayDirs X X D s t).card + (wayDirs X (outer X D s) D s t).card) +
      4*components X D := by
  have k := sum_le_sum (fun _ hz => G.local_price he hz)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_rebates] at k
  have hh := G.outer_budget he
  rw [G.no_double G.height,card_empty] at hh
  have := G.sum_demand
  have := G.tilt_gaps he
  have hp := G.price_total
  unfold layerRemainder
  omega

set_option maxHeartbeats 600000 in
lemma tilt_weak (he : e^2=1) :
    2*(4 + 4*(zeroT X X D s t).card + 2*(oneT X X D s t).card +
        (vacantFrames X D s t e).card + 2*lostMiddle X D s t +
        layerRemainder X D s t e + hubRemainder X D s t) ≤
      4*(claims X D s t).card + 4*components X D := by
  have := G.tilt_raw he
  have := G.arm_save he
  have h := G.echo_total
  have := G.terminal_count
  have := G.hub_edges
  have := G.hub_bound
  have h' := last_card X D s
  rw [outer_card] at h'
  unfold extrasD at h
  have := clash_bound X X D s t
  have := clash_bound X (outer X D s) D s t
  have := G.many
  have := G.many_t
  omega

lemma price :
    2 + 2*(zeroT X X D s t).card + (oneT X X D s t).card +
      lostMiddle X D s t ≤ (claims X D s t).card + components X D := by
  have := G.tilt_weak (show (1:ℝ)^2=1 by norm_num)
  omega

lemma three (hm : (hubs X D).card + components X D ≤ 7) :
    2*(zeroT X X D s t).card + (oneT X X D s t).card ≤ 3 := by
  have hp := G.price
  have := G.few_components
  have := G.hub_edges
  have := G.positive_components
  have := G.loss_limit
  have := card_le_card (clashes_sub (X:=X) (A:=X) (D:=D) (s:=s) (t:=t))
  have := G.terminal_count
  rcases (claims X D s t).eq_empty_or_nonempty with h|h
  · rw [h,card_empty] at hp
    omega
  have := G.claim_small h
  omega

end Tilted
end
end

end

end Erdos132.First
