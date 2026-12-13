module

public import Erdos132.Finite.S12ForestAngles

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
-- AcutePole
section
lemma acute_pair (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hk : 0 < inner ℝ u v) (hx : ‖x‖ = 1)
    (h₁ : inner ℝ u v ≤ inner ℝ u x) (h₂ : inner ℝ u v ≤ inner ℝ v x) :
    ‖u+v‖^2/2 ≤ inner ℝ (u+v) x := by
  have h := plane_gram u v x
  rw [hu,hv,hx] at h
  have h' := gram_floor (lt_trans (by norm_num : -(1/2:ℝ) < 0) hk) h₁ h₂ (by linarith only [h])
  have k := norm_add_sq_real u v
  rw [hu,hv] at k
  rw [inner_add_left]
  linarith only [h',k]

lemma acute_pole (N : Finset Pt) (hh : ∀ x ∈ N, ‖x‖ = 1)
    (hp : ∀ x ∈ N, ∀ y ∈ N, 0 < inner ℝ x y) :
    ∃ g : Pt, 2 < ‖g‖^2 ∧ ∀ x ∈ N, ‖g‖^2/2 ≤ inner ℝ g x := by
  by_cases h : N.Nonempty
  · obtain ⟨⟨u,v⟩,hm,k⟩ := exists_min_image (N ×ˢ N) (fun o => inner ℝ o.1 o.2)
      (h.product h)
    obtain ⟨hu,hv⟩ := mem_product.mp hm
    have hf (x) (hx : x ∈ N) : ‖u+v‖^2/2 ≤ inner ℝ (u+v) x :=
      acute_pair (hh u hu) (hh v hv) (hp u hu v hv) (hh x hx)
        (k (u,x) (mem_product.mpr ⟨hu,hx⟩)) (k (v,x) (mem_product.mpr ⟨hv,hx⟩))
    refine ⟨u+v,?_,hf⟩
    rw [norm_add_sq_real,hh u hu,hh v hv]
    linarith only [hp u hu v hv]
  obtain ⟨g,hg⟩ := exists_ne (0:Pt)
  refine ⟨(2*‖g‖⁻¹:ℝ) • g,?_,fun x hx => (h ⟨x,hx⟩).elim⟩
  have k := norm_pos_iff.mpr hg
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_assoc,inv_mul_cancel₀ k.ne']
  norm_num

lemma acute_tilt (hl : 0 < l) (hx : ‖x‖ = 1) (hy : ‖y‖ = l) (hg : 2 < ‖u‖^2)
    (ha : ‖u‖^2/2 ≤ inner ℝ u x) (hb : 0.78*l ≤ inner ℝ y x) : 0 < inner ℝ u y := by
  by_contra! h
  have H := inner_am (a:=1) (b:=2*l) zero_le_one (by positivity) (l • u + (1.5:ℝ) • y) x
  rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hl,abs_of_pos (show (0:ℝ)<1.5 by norm_num),hx,hy,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right] at H
  linarith only [H,mul_le_mul_of_nonneg_left h hl.le,mul_le_mul_of_nonneg_left ha (sq_nonneg l),
    mul_le_mul_of_nonneg_left hb hl.le,mul_lt_mul_of_pos_left hg (sq_pos_of_pos hl),sq_pos_of_pos hl]

lemma out_acute (hr : 0 < r) (hp : r ≤ dist x p) (hq : r ≤ dist x q)
    (hd : dist p q ≤ 1.4*r) : 0 < inner ℝ (outVector x p) (outVector x q) := by
  have hp' := hr.trans_le hp
  have hq' := hr.trans_le hq
  have h := norm_sub_sq_real (x-p) (x-q)
  rw [sub_sub_sub_cancel_left,← dist_eq_norm,dist_comm q p,← dist_eq_norm x p,← dist_eq_norm x q] at h
  rw [outVector,outVector,real_inner_smul_left,real_inner_smul_right]
  apply mul_pos (by positivity)
  apply mul_pos (by positivity)
  linarith only [h,sq_cap hd,(sq_le_sq₀ hr.le hp'.le).mpr hp,(sq_le_sq₀ hr.le hq'.le).mpr hq,
    sq_pos_of_pos hr]
end

-- TiltThree
section
lemma SupportLeg.out_tilt (F : SupportLeg X D s t l x w p) :
    0.78*l ≤ inner ℝ (w-x) (outVector x p) := by
  apply le_of_mul_le_mul_left _ F.len
  rw [← real_inner_smul_right,out_scale F.len,← neg_sub p x,inner_neg_right,← along]
  linarith only [F.tilt,mul_le_mul_of_nonneg_left F.upper F.M.pos.le]

namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma at_most_three (hx : x ∈ unused X D s) : (shell (rim X D s) x l).card ≤ 3 := by
  let S := X.filter (fun p => s-l ≤ dist x p)
  have hs : 0 < s-l := by linarith only [G.length.1,G.pos]
  obtain ⟨u,hu,h⟩ := acute_pole (S.image (outVector x)) (by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact out_norm (hs.trans_le (mem_filter.mp hp).2)) (by
    intro y hy z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,hxp⟩ := mem_filter.mp hp
    obtain ⟨hq,hxq⟩ := mem_filter.mp hq
    exact out_acute hs hxp hxq (by linarith only [G.length.1,G.pos,G.bound _ hp _ hq]))
  apply G.M.half (shell_mono rim_subset) (p:=u+x)
  · intro he
    have hn : u = 0 := by rw [← add_left_inj x,zero_add];exact he.symm
    norm_num [hn] at hu
  intro w hw
  obtain ⟨p,F⟩ := G.leg hx hw
  rw [along,add_sub_cancel_right]
  exact acute_tilt G.M.pos (out_norm F.len) (by rw [← dist_eq_norm,dist_comm,F.xw]) hu
    (h _ (mem_image_of_mem _ (mem_filter.mpr ⟨F.hp,F.lower⟩))) F.out_tilt

lemma cross_three (ha : A ⊆ unused X D s) :
    betweenCount A (rim X D s) l ≤ A.card*3 :=
  bound_between (fun _ hx => G.at_most_three (ha hx))

lemma at_least_three : 3 ≤ (unused X D s).card := by
  have := G.four_more
  have := G.cross_three (Subset.refl _)
  have h := mult_all (W:=unused X D s) l
  by_contra! k
  have h₂ : (unused X D s).card.choose 2 ≤ 1 :=
    (Nat.choose_le_choose 2 (Nat.le_of_lt_succ k)).trans (by decide)
  omega

lemma tight (hm : (hubs X D).card + components X D ≤ 7)
    (h : √3*s*l ≤ s^2-t^2+l^2) : √3*s*l = s^2-t^2+l^2 := by
  apply h.eq_or_lt.resolve_right
  intro k
  have := G.three hm
  have := G.strict_cost k
  have h₁ := G.strict_count k
  have h₂ := G.cross_three (zero_sub (C:=X) (t:=t))
  have h₃ := G.four_more
  have := G.at_least_three
  have h₄ : (unused X D s).card = 3 := by omega
  have h₅ := mult_all (W:=unused X D s) l
  rw [h₄] at h₅
  norm_num [Nat.choose] at h₅
  rw [between_sum _ _ (zeroT X X D s t) _ zero_sub] at h₃
  unfold touchedU at h₁
  omega

end Tilted
end

-- TiltFive
section
lemma Top.all_multi (T : Top X D s) (he : e^2=1) :
    2*distMult X s + 2*(unused X D s).card + 2*extrasD X D + 2*missVV X D s e +
      2*missVR X D s e + (insideSteps X D s e).card + (openSteps X D s e).card ≤
      2*X.card + 2*isolatedD X D + 2*(rim X D s \ simpleRim X D s).card := by
  have h : betweenCount (singleEnd X D s) (active X D) s ≤
      (singleEnd X D s).card + (cornersY X D s).card :=
    two_between (fun _ hz => T.rest_two (rim_sub (single_sub hz)))
  have h₀ : cornersY X D s ⊆ rim X D s \ simpleRim X D s := by
    intro z hz
    obtain ⟨hz,hw⟩ := mem_heavy.mp hz
    refine mem_sdiff.mpr ⟨single_sub hz,fun hn => ?_⟩
    have := hw.trans ((card_le_card (shell_mono active_sub)).trans (mem_filter.mp hn).2)
    omega
  have := card_le_card h₀
  have := T.split_outer
  have := T.all_steps he
  have := T.open_count he
  have := point_sum X D s
  have := T.vr_count he
  have := T.vv_limit he
  have := T.hub_edges
  have := T.hub_bound
  unfold missVR missVV extrasD
  omega

namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma five_more (he : e^2=1) (ha : (openSteps X D s e).Nonempty) :
    2*(unused X D s).card + 5 + isolatedD X D ≤
      distMult (unused X D s) l + betweenCount (unused X D s) (rim X D s) l := by
  have := G.all_multi he
  have := G.needed
  have := card_pos.mpr ha
  have := G.many
  have := card_le_card (show nearHubs X D l ⊆ hubs X D from linked_sub)
  omega

lemma edge_budget :
    (unused X D s).card ≤ 5 ∧ 2*(zeroT X X D s t).card + (oneT X X D s t).card ≤ 3 ∧
    2*(unused X D s).card + 5 + isolatedD X D ≤
      distMult (unused X D s) l + betweenCount (unused X D s) (rim X D s) l ∧
    √3*s*l = s^2-t^2+l^2 := by
  obtain ⟨e,z,a,b,p,x,F,hz⟩ := G.must_mark G.room
  obtain ⟨f,N⟩ := F.frame G.toWeakField G.room hz
  obtain ⟨i,j,J⟩ := F.jump
  have hs := G.three N.seven
  refine ⟨?_,hs,G.five_more J.edge.sign ⟨_,J.mem F.va N.vb⟩,
    G.tight N.seven (F.projection G.toHighSmall)⟩
  have hh := G.room.size G.toTop
  have := G.few_components
  have := G.positive_components
  have := G.isolated_lt (card_pos.mp (by omega))
  have := G.few
  have := card_le_card (fixed_sub (X:=X) (D:=D) (s:=s))
  have := N.seven
  omega

end Tilted
end

-- RichGap
section
lemma equi_max (ht : 0 < t) (hxp : dist x p = t) (hxq : dist x q = t)
    (hpq : dist p q = t) (hyp : dist y p ≤ t) (hyq : dist y q ≤ t) :
    0.865*dist x y*t ≤ along x y p ∨ 0.865*dist x y*t ≤ along x y q := by
  have hp := along_eq x y p
  have hq := along_eq x y q
  have hu := along_eq x p q
  rw [hxp] at hp
  rw [hxq] at hq
  rw [hxp,hxq,hpq] at hu
  have hk : along x p q = t^2/2 := by linarith only [hu]
  have hm := plane_gram (y-x) (p-x) (q-x)
  rw [← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,dist_comm y x,dist_comm p x,dist_comm q x,
    hxp,hxq,← along,← along,← along,hk] at hm
  have he : 4*(along x y p^2 + along x y q^2 - along x y p * along x y q) =
      3*(dist x y*t)^2 := by
    apply mul_left_cancel₀ (sq_pos_of_pos ht).ne'
    linarith only [hm]
  have ha : 0 ≤ along x y p := by linarith only [hp,sq_cap hyp,sq_nonneg (dist x y)]
  have hb : 0 ≤ along x y q := by linarith only [hq,sq_cap hyq,sq_nonneg (dist x y)]
  rcases le_total (along x y p) (along x y q) with h|h
  · right
    apply (sq_le_sq₀ (by positivity) hb).mp
    linarith only [he,mul_le_mul_of_nonneg_left h ha,sq_nonneg (dist x y*t)]
  left
  apply (sq_le_sq₀ (by positivity) ha).mp
  linarith only [he,mul_le_mul_of_nonneg_left h hb,sq_nonneg (dist x y*t)]

def richLegs (X : Finset Pt) (D s t l : ℝ) :=
  linked (innerCorners X X D s t) (rim X D s) l

lemma rich_sub : richLegs X D s t l ⊆ innerCorners X X D s t := linked_sub

namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma rich_triangle (hx : x ∈ richLegs X D s t l) :
    ∃ p ∈ X, ∃ q ∈ X, dist x p = t ∧ dist x q = t ∧ dist p q = t := by
  obtain ⟨hx,w,hw,hxw⟩ := mem_linked.mp hx
  obtain ⟨hx,hh⟩ := mem_heavy.mp hx
  obtain ⟨p,F⟩ := G.leg hx (mem_shell.mpr ⟨hw,hxw⟩)
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp hh
  obtain ⟨ha,hxa⟩ := mem_shell.mp ha
  obtain ⟨hb,hxb⟩ := mem_shell.mp hb
  have h := G.edge_budget.2.2.2.le
  rcases G.available (rim_sub hw) (unused_sub hx) ha hb hn hxa hxb with k|k
  · obtain ⟨_,hu,hv,_⟩ := F.forward ha hxa k h
    exact ⟨p,F.hp,a,ha,hu,hxa,hv⟩
  obtain ⟨_,hu,hv,_⟩ := F.forward hb hxb k h
  exact ⟨p,F.hp,b,hb,hu,hxb,hv⟩

lemma rich_forward (hx : x ∈ richLegs X D s t l) (hy : y ∈ unused X D s) :
    ∃ p ∈ X, 0.865*dist x y*t ≤ along x y p := by
  obtain ⟨p,hp,q,hq,hxp,hxq,hpq⟩ := G.rich_triangle hx
  rcases equi_max G.tpos hxp hxq hpq (G.unused_le hy hp) (G.unused_le hy hq) with h|h
  · exact ⟨p,hp,h⟩
  exact ⟨q,hq,h⟩

lemma rich_far (hx : x ∈ richLegs X D s t l) (hy : y ∈ richLegs X D s t l)
    (hn : x ≠ y) : 2*l < dist x y := by
  by_contra! h
  obtain ⟨p,hp,h₁⟩ := G.rich_forward hx (heavy_sub (rich_sub hy))
  obtain ⟨q,hq,h₂⟩ := G.rich_forward hy (heavy_sub (rich_sub hx))
  rw [dist_comm y x,along_rev] at h₂
  have ha := dist_pos.mpr hn
  have h₃ : dist x y*dist p q < along x y p - along x y q := by
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (G.bound _ hp _ hq) ha.le,
      mul_lt_mul_of_pos_left G.wide_t ha,mul_lt_mul_of_pos_left G.length.2 ha,
      mul_le_mul_of_nonneg_left h ha.le,mul_pos ha G.pos]
  have hl := mul_nonneg ha.le (dist_nonneg (x:=p) (y:=q))
  linarith only [coords_dist x y p q,(sq_lt_sq₀ hl (hl.trans h₃.le)).mpr h₃,
    sq_nonneg (turn x y p-turn x y q)]

end Tilted
end

-- RichTouches
section
lemma touched_inner : touchedU X D s t \ oneT X X D s t = innerCorners X X D s t := by
  ext x
  simp only [touchedU,zeroT,oneT,mem_sdiff,mem_filter,innerCorners,mem_heavy]
  by_cases h : x ∈ unused X D s <;> simp only [h,true_and,false_and,not_false_eq_true]
  omega

lemma rich_touched : richLegs X D s t l ⊆ touchedU X D s t :=
  rich_sub.trans (by rw [← touched_inner];exact sdiff_subset)

lemma rich_boundary : richLegs X D s t l ⊆ boundaryPts X X D s t :=
  rich_sub.trans subset_union_right

lemma rich_size :
    (richLegs X D s t l).card + (oneT X X D s t).card ≤ (touchedU X D s t).card := by
  have h := card_le_card (rich_sub (X:=X) (D:=D) (s:=s) (t:=t) (l:=l))
  rw [← touched_inner] at h
  have := card_sdiff_add_card_eq_card (touched_single (X:=X) (D:=D) (s:=s) (t:=t))
  omega

namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma to_rich (A : Finset Pt) :
    betweenCount A (richLegs X D s t l) l ≤ A.card := by
  rw [← Nat.mul_one A.card]
  apply bound_between
  intro x _
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hy,hxy⟩ := mem_shell.mp hy
  obtain ⟨hz,hxz⟩ := mem_shell.mp hz
  by_contra hn
  linarith only [G.rich_far hy hz hn,hxy,hxz,dist_triangle y x z,dist_comm y x]

lemma from_rich :
    betweenCount (richLegs X D s t l) (rim X D s) l +
    betweenCount (richLegs X D s t l) (innerCorners X X D s t) l ≤
    (richLegs X D s t l).card * 2 := by
  have he : Disjoint (rim X D s) (innerCorners X X D s t) := by
    exact disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (innerCorners_sub hb)).2 ha
  have h : betweenCount (richLegs X D s t l) (boundaryPts X X D s t) l ≤
      (richLegs X D s t l).card*2 := bound_between (fun _ hx => G.boundary_two (rich_boundary hx))
  unfold betweenCount boundaryPts shell at *
  rw [← sum_add_distrib]
  refine le_trans (le_of_eq (sum_congr rfl fun _ _ => ?_)) h
  rw [filter_union,card_union_of_disjoint (he.mono (filter_subset _ _) (filter_subset _ _))]

lemma from_single :
    betweenCount (oneT X X D s t) (rim X D s) l ≤ (oneT X X D s t).card*2 := by
  apply bound_between
  intro x hx
  obtain ⟨p,hp,hxp⟩ := touched_contact (touched_single hx)
  apply circles_bound (ne_of_length hxp G.tpos) (r:=l) (s:=s)
  · exact fun _ hw => (mem_shell.mp hw).2
  intro w hw
  obtain ⟨q,F⟩ := G.leg (one_sub hx) hw
  rw [dist_comm]
  apply G.next F.wx hp (G.rest_limit (rim_sub F.hw) hp)
  by_contra! k
  obtain ⟨_,h₁,h₂,_⟩ := F.forward hp hxp k G.edge_budget.2.2.2.le
  have h₃ := card_le_one.mp (mem_filter.mp hx).2.le
    q (mem_shell.mpr ⟨F.hp,h₁⟩) p (mem_shell.mpr ⟨hp,hxp⟩)
  exact (ne_of_length h₂ G.tpos) h₃

lemma touched_price :
    2*(distMult (touchedU X D s t) l + betweenCount (touchedU X D s t) (rim X D s) l) ≤
      2*(touchedU X D s t).card + 5*(oneT X X D s t).card + 2*(richLegs X D s t l).card := by
  have h := between_sum (touchedU X D s t) (touchedU X D s t) _ l (rich_touched (l:=l))
  rw [between_self _ G.M.pos,between_comm (richLegs _ _ _ _ _),
    between_sum _ _ _ _ touched_single,touched_inner,between_comm (innerCorners _ _ _ _ _)] at h
  have h₁ := between_sum (touchedU X D s t) (rim X D s) _ l touched_single
  rw [touched_inner,between_restrict (innerCorners _ _ _ _ _)] at h₁
  have h₂ : betweenCount (touchedU X D s t \ richLegs X D s t l) (touchedU X D s t) l ≤
      (touchedU X D s t \ richLegs X D s t l).card*2 :=
    bound_between (fun _ hx => G.touched_two (sdiff_subset hx))
  have := card_sdiff_add_card_eq_card (rich_touched (X:=X) (D:=D) (s:=s) (t:=t) (l:=l))
  have := G.from_single
  have := G.from_rich
  have := G.to_rich (oneT X X D s t)
  unfold richLegs at *
  omega

end Tilted
end

-- HighSpine
section
lemma Tilted.impossible (G : Tilted X D s t l) : False := by
  obtain ⟨_,hs,h,_⟩ := G.edge_budget
  have h₁ := G.touched_price
  have h₂ := rich_size (X:=X) (D:=D) (s:=s) (t:=t) (l:=l)
  have h₃ := G.cross_three (zero_sub (C:=X) (t:=t))
  have h₄ := card_sdiff_add_card_eq_card (rich_touched (X:=X) (D:=D) (s:=s) (t:=t) (l:=l))
  have h₅ := card_sdiff_add_card_eq_card (zero_sub (X:=X) (C:=X) (D:=D) (s:=s) (t:=t))
  have h₆ : (zeroT X X D s t).card ≤ 1 := by omega
  have h₇ := mult_all (W:=zeroT X X D s t) l
  rw [Nat.choose_eq_zero_of_lt (by omega : (zeroT X X D s t).card < 2)] at h₇
  have ha : betweenCount (touchedU X D s t \ richLegs X D s t l) (zeroT X X D s t) l ≤
      (touchedU X D s t \ richLegs X D s t l).card * 1 :=
    bound_between fun _ _ => (card_le_card shell_sub).trans h₆
  have hb := G.to_rich (zeroT X X D s t)
  rw [between_comm] at hb
  rw [split_mult (zero_sub (C:=X) (t:=t)) G.M.pos,
    between_sum _ _ (zeroT X X D s t) _ zero_sub,between_comm (zeroT X X D s t),
    ← show touchedU X D s t = unused X D s \ zeroT X X D s t from rfl] at h
  rcases eq_or_ne (zeroT X X D s t).card 0 with he|he
  · have hk : betweenCount (touchedU X D s t) (zeroT X X D s t) l ≤
        (touchedU X D s t).card * 0 :=
      bound_between fun _ _ => (card_le_card shell_sub).trans he.le
    unfold touchedU at *
    omega
  rw [between_sum _ _ _ _ (rich_touched (l:=l))] at h
  unfold touchedU at *
  omega

theorem HighThird.small_spine (G : HighThird X D s t) : ¬LargeSpine X D := by
  intro H
  obtain ⟨l,M⟩ := G.minimal
  exact (G.tilted H M).impossible

theorem HighThird.three_cover (G : HighThird X D s t) :
    ∃ A ⊆ spine X D, A.card ≤ 3 ∧ VertexCoverD (spine X D) D A := by
  have h := G.small_spine
  unfold LargeSpine at h
  push Not at h
  obtain ⟨A,ha,h⟩ := h
  refine ⟨A ∩ spine X D,inter_subset_right,(card_le_card inter_subset_left).trans ha,?_⟩
  intro x y hx hy hxy
  simp only [mem_inter,hx,hy,and_true]
  exact or_iff_not_imp_left.mpr (h x hx y hy hxy)
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- PocketCount
section
lemma Top.leaf_neighbor (G : Top X D s) (ha : a ∈ tipsD X D) (hb : b ∈ X)
    (hab : dist a b = D) : b ∈ spine X D := by
  have h : 0 < (shell (spine X D) a D).card := by rw [G.spine_degree (tipsD_sub ha)]; omega
  obtain ⟨c,hc⟩ := card_pos.mp h
  obtain ⟨hc,hac⟩ := mem_shell.mp hc
  rwa [tipsD_unique ha hb (spine_X hc) hab hac]

lemma Top.cover_tips (G : Top X D s) (H : VertexCoverD (spine X D) D A) :
    isolatedD X D ≤ (A ∩ tipsD X D).card := by
  have K : VertexCoverD (tipsD X D) D (A ∩ tipsD X D) := by
    intro a b ha hb hab
    rcases H (G.leaf_neighbor hb (active_sub (tipsD_sub ha)) ((dist_comm _ _).trans hab))
        (G.leaf_neighbor ha (active_sub (tipsD_sub hb)) hab) hab with h|h
    · exact Or.inl (mem_inter.mpr ⟨h,ha⟩)
    exact Or.inr (mem_inter.mpr ⟨h,hb⟩)
  have k := K.edge_count G.pos inter_subset_right
  have h : betweenCount (A ∩ tipsD X D) (tipsD X D) D ≤
      ∑ _a ∈ A ∩ tipsD X D, 1 := by
    apply sum_le_sum
    intro a ha
    exact (card_le_card (shell_mono (tipsD_sub.trans active_sub))).trans_eq
      (tipsD_one (mem_inter.mp ha).2)
  simp only [sum_const,smul_eq_mul,mul_one] at h
  unfold isolatedD
  omega

lemma HighThird.six_edges (G : HighThird X D s t) :
    (hubs X D).card + components X D + isolatedD X D ≤ 6 := by
  obtain ⟨A,ha,hc,H⟩ := G.three_cover
  have k := H.edge_count G.pos ha
  rw [G.spine_edges] at k
  have h : betweenCount A (spine X D) D + (∑ a ∈ A, if a ∈ A ∩ tipsD X D then 1 else 0) =
      ∑ _a ∈ A, 2 := by
    unfold betweenCount
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro a hx
    have hh := spine_sub (ha hx)
    rw [G.spine_degree hh]
    by_cases hu : a ∈ hubs X D <;> simp [hx,tipsD,hh,hu]
  rw [sum_flag inter_subset_left] at h
  simp only [sum_const,smul_eq_mul] at h
  have := G.cover_tips H
  omega

lemma HighThird.five_unused (G : HighThird X D s t) :
    (unused X D s).card + extrasD X D ≤ 5 := by
  have := G.six_edges
  have := G.unused_rough
  have := G.hub_edges
  omega
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- Pocket
section
structure Pocket (X : Finset Pt) (D s t l : ℝ) : Prop extends HighThird X D s t where
  M : Minimal X l
  margin : √3*t*l+l^2 < s^2-t^2
  scale : 0.58*D ≤ t ∨ (0.75*D ≤ s ∧ 0.53*D ≤ t ∧ t ≤ 0.58*D ∧ l ≤ 0.18*D)

namespace Pocket
variable (N : Pocket X D s t l)
include N

lemma separation : t+0.866*l < s := by
  have ht : 1.732 ≤ Real.sqrt 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have hl := N.M.pos
  have hp := N.tpos
  apply (sq_lt_sq₀ (by positivity) N.positive.le).mp
  linarith only [N.margin,mul_le_mul_of_nonneg_right ht (mul_pos hp hl).le,sq_nonneg l]

lemma strict_q : Real.sqrt 3*s*l < s^2-t^2+l^2 := by
  have h : √3 < 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hp := N.M.pos
  by_cases he : s ≤ t+l
  · have hh := mul_le_mul_of_nonneg_left he (mul_nonneg (sqrt_nonneg 3) hp.le)
    linarith only [N.margin,hh,mul_lt_mul_of_pos_right h (sq_pos_of_pos hp)]
  have ht : 0 < s-l := by linarith only [N.tpos,not_le.mp he]
  linarith only [(sq_lt_sq₀ N.tpos.le ht.le).mpr (show t < s-l by linarith only [not_le.mp he]),
    mul_lt_mul_of_pos_right h (mul_pos N.positive hp)]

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

lemma rimGap : RimGap X D s t l := by
  refine ⟨N.toThird,N.M,N.strict_q,?_⟩
  have h : 1.732 ≤ √3 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3]
  rcases N.scale with k|⟨hs,_,ht,hl⟩
  · linarith only [N.margin,mul_le_mul_of_nonneg_right h (mul_pos N.tpos N.M.pos).le,
      mul_le_mul_of_nonneg_right k N.M.pos.le,mul_pos N.M.pos N.pos,sq_nonneg l]
  linarith only [mul_le_mul_of_nonneg_right hl N.pos.le,sq_pos_of_pos N.pos,
    (sq_le_sq₀ (by linarith only [N.pos]) N.positive.le).mpr hs,
    (sq_le_sq₀ N.tpos.le (N.tpos.le.trans ht)).mpr ht]

lemma L : Thin D s l := by
  refine ⟨N.positive,N.gap,N.M.pos,?_⟩
  have r := sqrt_nonneg (3:ℝ)
  have h : √3*l ≤ 2*(D-s) := by
    have hs : √3*l < 2*(s-t) := by
      by_contra! hn
      have hv := (sq_le_sq₀ (mul_nonneg (by norm_num) (sub_pos.mpr N.lt).le) (mul_nonneg r N.M.pos.le)).mpr hn
      rw [mul_pow (√3),sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hv
      linarith only [hv,mul_le_mul_of_nonneg_right hn N.tpos.le,N.margin,sq_nonneg l]
    linarith only [hs,N.height]
  have hh : 0 ≤ 2*s-D := by linarith only [N.high,N.pos]
  linarith only [N.margin,(sq_le_sq₀ hh N.tpos.le).mpr N.height,
    mul_le_mul_of_nonneg_right h (sub_pos.mpr N.lt).le,
    mul_le_mul_of_nonneg_left (show s-t ≤ D-s by linarith only [N.height]) (sub_pos.mpr N.gap).le]

lemma short : t+l < D := by linarith only [N.separation,N.height,N.M.pos]

lemma length : 0.555*D < s-l ∧ s ≤ 1.44*(s-l) ∧ l < 0.42*t := by
  have h : 1.732 ≤ √3 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3]
  rcases N.scale with k|⟨hs,ht,_,hl⟩
  case inr => exact ⟨by linarith only [hs,hl,N.pos],by linarith only [hs,hl,N.pos],
    by linarith only [ht,hl,N.pos]⟩
  have hh := mul_le_mul_of_nonneg_right h (mul_pos N.tpos N.M.pos).le
  have h1 : l < 0.42*t := by
    by_contra! hl
    have ht : s ≤ 1.363*t := by linarith only [k,N.tpos,N.height]
    linarith only [N.margin,hh,(sq_le_sq₀ N.positive.le (N.positive.le.trans ht)).mpr ht,
      mul_le_mul_of_nonneg_left hl N.tpos.le,
      (sq_le_sq₀ (by linarith only [N.tpos]) N.M.pos.le).mpr hl,sq_nonneg t]
  have h2 : l+0.959*t < s := by
    apply (sq_lt_sq₀ (by linarith only [N.M.pos,N.tpos]) N.positive.le).mp
    linarith only [N.margin,hh,mul_lt_mul_of_pos_left h1 N.tpos,sq_nonneg t]
  exact ⟨by linarith only [k,h2,N.pos],by linarith only [h2,h1,N.tpos],h1⟩

end Pocket
end

-- PocketLeg
section
structure PocketLeg (X : Finset Pt) (D s t l : ℝ) (x w p : Pt) : Prop
    extends Pocket X D s t l where
  hx : x ∈ unused X D s
  hw : w ∈ rim X D s
  hp : p ∈ X
  xw : dist x w = l
  wp : dist w p = s

lemma Pocket.blue (N : Pocket X D s t l) (hx : x ∈ unused X D s)
    (hw : w ∈ shell (rim X D s) x l) : ∃ p, PocketLeg X D s t l x w p := by
  obtain ⟨hw,hxw⟩ := mem_shell.mp hw
  obtain ⟨p,hp,hwp⟩ := (mem_active.mp (mem_rim.mp hw).2).2
  exact ⟨p,N,hx,hw,hp,hxw,hwp⟩

namespace PocketLeg
variable (F : PocketLeg X D s t l x w p)
include F

lemma xx : x ∈ X := unused_subset F.hx
lemma wx : w ∈ X := rim_subset F.hw
lemma lower : s-l ≤ dist x p := by
  linarith only [dist_triangle w x p,dist_comm w x,F.xw,F.wp]

lemma upper : dist x p ≤ t := F.unused_le F.hx F.hp
lemma len : 0 < dist x p := by linarith only [F.lower,F.length.1,F.pos]
lemma norm : ‖outVector x p‖ = 1 := out_norm F.len

end PocketLeg

lemma PocketLeg.outward (F : PocketLeg X D s t l x w p) :
    √3*t*l < 2 * inner ℝ (w-x) (x-p) := by
  rw [← neg_sub p x,inner_neg_right,← along]
  have h := along_eq x w p
  rw [F.xw,F.wp] at h
  linarith only [h,F.margin,sq_cap F.upper]

lemma PocketLeg.unique_of_close (F : PocketLeg X D s t l x w p)
    (K : PocketLeg X D s t l x z q) (hh : dist p q ≤ t) : w = z := by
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

namespace PocketLeg
variable (F : PocketLeg X D s t l x w p) (K : PocketLeg X D s t l x z q)
include F K

lemma far (hn : w ≠ z) : s ≤ dist p q := by
  by_contra! h
  exact hn (F.unique_of_close K (F.cap_t F.hp K.hp h))

lemma inner_upper (hn : w ≠ z) :
    inner ℝ (outVector x p) (outVector x q) < 0.5 ∧
    (s-l < 0.578*D → inner ℝ (outVector x p) (outVector x q) ≤ 0.35) := by
  have h := along_eq x p q
  rw [← out_pair F.len K.len] at h
  have h₁ : dist x p ^2+dist x q ^2 ≤ t^2+dist x p*dist x q := by
    linarith only [mul_le_mul_of_nonneg_left F.upper F.len.le,mul_le_mul_of_nonneg_left K.upper K.len.le,
      mul_nonneg (sub_nonneg.mpr F.upper) (sub_nonneg.mpr K.upper)]
  have h₂ := (sq_le_sq₀ F.positive.le dist_nonneg).mpr (F.far K hn)
  constructor
  · apply lt_of_mul_lt_mul_left _ (mul_nonneg F.len.le K.len.le)
    linarith only [h,h₁,h₂,(sq_lt_sq₀ F.tpos.le F.positive.le).mpr F.lt]
  intro hh
  have hs : 0.707*D < s := by
    apply (sq_lt_sq₀ (by linarith only [F.pos]) F.positive.le).mp
    linarith only [F.strong_ratio,sq_nonneg D]
  have h₃ : 0.21*t < l := by linarith only [hs,hh,F.separation,F.pos]
  have h₄ : 1.18*t ≤ s := by linarith only [F.separation,h₃,F.tpos]
  apply le_of_mul_le_mul_left _ (mul_pos F.len K.len)
  linarith only [h,h₁,h₂,(sq_le_sq₀ (by linarith only [F.tpos]) F.positive.le).mpr h₄,
    mul_le_mul F.upper K.upper K.len.le F.tpos.le,sq_nonneg t]

lemma inner_lower (hr : 0 ≤ r) (hd : dist p q^2 < 2*(1+r)*(s-l)^2) :
    -r < inner ℝ (outVector x p) (outVector x q) := by
  have h := along_eq x p q
  rw [← out_pair F.len K.len] at h
  have hl : 0 ≤ s-l := by linarith only [F.pos,F.length.1]
  apply lt_of_mul_lt_mul_left _ (mul_nonneg F.len.le K.len.le)
  linarith only [h,hd,sq_nonneg (dist x p-dist x q),mul_le_mul_of_nonneg_left
    (mul_le_mul F.lower K.lower hl F.len.le) (show 0 ≤ 1+r by positivity)]

lemma inner_large (hd : 0.578*D ≤ s-l) : -0.5 < inner ℝ (outVector x p) (outVector x q) := by
  apply F.inner_lower K (by norm_num)
  linarith only [sq_cap (F.bound _ F.hp _ K.hp),sq_pos_of_pos F.pos,
    (sq_le_sq₀ (by linarith only [F.pos]) (by linarith only [hd,F.pos])).mpr hd]

lemma inner_small : -0.65 < inner ℝ (outVector x p) (outVector x q) := by
  apply F.inner_lower K (by norm_num)
  linarith only [sq_cap (F.bound _ F.hp _ K.hp),sq_pos_of_pos F.pos,
    (sq_lt_sq₀ (by linarith only [F.pos]) (by linarith only [F.length.1,F.pos])).mpr F.length.1]

lemma inner_middle (hd : dist p q ≠ D) : -0.1 < inner ℝ (outVector x p) (outVector x q) := by
  apply F.inner_lower K (by norm_num)
  linarith only [sq_cap (F.cap _ F.hp _ K.hp hd),sq_pos_of_pos F.positive,
    (sq_le_sq₀ F.positive.le (F.positive.le.trans F.length.2.1)).mpr F.length.2.1]

end PocketLeg
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- PocketTwo
section
lemma pocket_gram_large {a b c : ℝ} (h : a^2+b^2+c^2 = 1+2*a*b*c)
    (ha : |a| < 0.5) (hb : |b| < 0.5) (hc : |c| < 0.5) : False := by
  have h₁ := (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mpr ha
  have h₂ := (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mpr hb
  have h₃ := (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mpr hc
  rw [sq_abs] at h₁ h₂ h₃
  have hh := mul_le_mul (mul_le_mul ha.le hb.le (abs_nonneg _) (by norm_num))
    hc.le (abs_nonneg _) (by norm_num)
  rw [← abs_mul,← abs_mul] at hh
  linarith only [h,h₁,h₂,h₃,hh,neg_le_abs (a*b*c)]

lemma pocket_gram_small {a b c : ℝ} (h : a^2+b^2+c^2 = 1+2*a*b*c)
    (ha : -0.1 < a) (hb : -0.65 < b) (hc : -0.65 < c)
    (h₁ : a ≤ 0.35) (h₂ : b ≤ 0.35) (h₃ : c ≤ 0.35) : False := by
  have h1 := sub_nonneg.mpr ha.le
  have h2 := sub_nonneg.mpr h₁
  have h3 := sub_nonneg.mpr hb.le
  have h4 := sub_nonneg.mpr h₂
  have h5 := sub_nonneg.mpr hc.le
  have h6 := sub_nonneg.mpr h₃
  linarith only [h,mul_nonneg h1 h2,mul_nonneg h3 h4,mul_nonneg h5 h6,
    mul_nonneg (mul_nonneg h1 h3) h5,
    mul_nonneg (mul_nonneg h2 h3) h5,
    mul_nonneg (mul_nonneg h1 h4) h5,
    mul_nonneg (mul_nonneg h2 h4) h5,
    mul_nonneg (mul_nonneg h1 h3) h6,
    mul_nonneg (mul_nonneg h2 h3) h6,
    mul_nonneg (mul_nonneg h1 h4) h6,
    mul_nonneg (mul_nonneg h2 h4) h6]

lemma Pocket.blue_two (N : Pocket X D s t l) (hx : x ∈ unused X D s) :
    (shell (rim X D s) x l).card ≤ 2 := by
  by_contra! h
  obtain ⟨u,hu,v,hv,w,hw,h₁,h₂,h₃⟩ := choose_three h
  obtain ⟨a,F⟩ := N.blue hx hu
  obtain ⟨b,K⟩ := N.blue hx hv
  obtain ⟨c,H⟩ := N.blue hx hw
  have ht := plane_gram (outVector x a) (outVector x b) (outVector x c)
  rw [F.norm,K.norm,H.norm] at ht
  obtain ⟨ha,ha'⟩ := F.inner_upper K h₁
  obtain ⟨hb,hb'⟩ := F.inner_upper H h₂
  obtain ⟨hc,hc'⟩ := K.inner_upper H h₃
  by_cases hd : 0.578*D ≤ s-l
  · exact pocket_gram_large (by linarith only [ht])
      (abs_lt.mpr ⟨F.inner_large K hd,ha⟩) (abs_lt.mpr ⟨F.inner_large H hd,hb⟩)
      (abs_lt.mpr ⟨K.inner_large H hd,hc⟩)
  have hd' := lt_of_not_ge hd
  by_cases hab : dist a b = D
  · by_cases hac : dist a c = D
    · exact pocket_gram_small (by linarith only [ht])
        (K.inner_middle H (N.no_triangle F.hp K.hp H.hp hab hac)) (F.inner_small K) (F.inner_small H)
        (hc' hd') (ha' hd') (hb' hd')
    exact pocket_gram_small (by linarith only [ht]) (F.inner_middle H hac) (F.inner_small K)
      (K.inner_small H) (hb' hd') (ha' hd') (hc' hd')
  exact pocket_gram_small (by linarith only [ht]) (F.inner_middle K hab) (F.inner_small H)
    (K.inner_small H) (ha' hd') (hb' hd') (hc' hd')
end

-- PocketFive
section
lemma mult_five (hl : 0 < l) (hw : A.card ≤ 5) : distMult A l ≤ A.card+2 := by
  by_contra! h
  have k (x) (hx : x ∈ A) : 3 ≤ (shell A x l).card := by
    have := card_erase_add_one hx
    have := mult_four (W:=A.erase x) hl (by omega)
    rw [mult_add hx hl,shell_erase hl] at h
    omega
  have hk : distMult A l ≤ A.card := by
    apply hopf_pannwitz_aux _ _ rfl _ hl
    intro x hx y hy
    by_contra! hxy
    have hn : x ≠ y := ne_of_apply_ne (dist x) (by
      rw [dist_self];linarith only [hxy,hl])
    have hb : shell A x l ∪ shell A y l ⊆ (A.erase x).erase y := by
      intro z hz
      rcases mem_union.mp hz with hz|hz
      · obtain ⟨hz,hxz⟩ := mem_shell.mp hz
        exact mem_erase.mpr ⟨fun e => hxy.ne' (e ▸ hxz),mem_erase.mpr ⟨(ne_of_length hxz hl).symm,hz⟩⟩
      obtain ⟨hz,hyz⟩ := mem_shell.mp hz
      exact mem_erase.mpr ⟨(ne_of_length hyz hl).symm,mem_erase.mpr
        ⟨fun e => hxy.ne' (by rw [← e,dist_comm,hyz]),hz⟩⟩
    have hh : (shell A x l ∩ shell A y l).card ≤ 2 :=
      circles_bound hn (fun _ hz => (mem_shell.mp (mem_inter.mp hz).1).2)
        (fun _ hz => (mem_shell.mp (mem_inter.mp hz).2).2)
    have := card_le_card hb
    have := card_erase_add_one hx
    have := card_erase_add_one (mem_erase.mpr ⟨hn.symm,hy⟩)
    have := k x hx
    have := k y hy
    have := card_union_add_card_inter (shell A x l) (shell A y l)
    omega
  omega
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- PocketRim
section
lemma chord_projection {A B U V : ℝ}
    (ha : U^2+A^2 = l^2*s^2) (hb : V^2+B^2 = l^2*s^2)
    (hv : 2*V=l^2) (hd : l^2*s^2 ≤ 2*(U*V+A*B))
    (hl : 0 < l) (hs : 0 < s) (hu : U ≤ s^2) :
    4*U^2-2*l^2*U+l^4 ≤ 3*l^2*s^2 := by
  have h : l^2*(s^2-U) ≤ 2*A*B := by
    linarith only [hd,congrArg (fun x => U*x) hv]
  have hn := mul_nonneg (sq_nonneg l) (sub_nonneg.mpr hu)
  have hh := (sq_le_sq₀ hn (hn.trans h)).mpr h
  have he : (2*A*B)^2 = 4*(l^2*s^2-U^2)*(l^2*s^2-l^4/4) := by
    rw [mul_pow,mul_pow,show A^2 = l^2*s^2-U^2 by linarith only [ha],
      show B^2 = l^2*s^2-l^4/4 by linarith only [hb,congrArg (fun x => x^2) hv]]
    ring
  apply le_of_mul_le_mul_left _ (show 0 < l^2*s^2 by positivity)
  linarith only [hh,he]

namespace Pocket
variable (G : Pocket X D s t l)
include G

lemma sharp (hxy : dist x y = l) (hxa : dist x a = s) (hya : dist y a ≤ t)
    (hxb : dist x b = s) (hyb : dist y b = s) (hab : dist a b ≤ s) : False := by
  have h₁ := along_eq x y a
  have h₂ := along_eq x y b
  have h₃ := along_eq x a b
  have ha := coords x y a
  have hb := coords x y b
  have hu := along_upper x y a
  have hd := coord_dot x y a b
  rw [hxy,hxa] at h₁ ha hu
  rw [hxy,hxb] at h₂ hb
  rw [hyb] at h₂
  rw [hxa,hxb] at h₃
  rw [hxy] at hd
  have hls : l < s := by linarith only [G.length.1,G.pos]
  have hk := chord_projection ha hb (by linarith only [h₂])
    (by linarith only [hd,mul_le_mul_of_nonneg_left (sq_cap hab) (sq_nonneg l),
      congrArg (fun v => v*l^2) h₃]) G.M.pos G.positive
    (by linarith only [hu,mul_lt_mul_of_pos_right hls G.positive])
  have hl := G.M.pos
  have ht := G.tpos
  have h : √3*t*l < s^2-t^2-l^2 := by linarith only [G.margin]
  have j := (sq_lt_sq₀ (by positivity) ((by positivity : 0 ≤ √3*t*l).trans h.le)).mpr h
  rw [mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at j
  have hn : 0 ≤ s^2-t^2+l^2/2 := by linarith only [h,show 0 ≤ √3*t*l by positivity,sq_nonneg l]
  have hm : s^2-t^2+l^2/2 ≤ 2*along x y a-l^2/2 := by linarith only [h₁,sq_cap hya]
  linarith only [hk,j,(sq_le_sq₀ hn (hn.trans hm)).mpr hm]

lemma rim_single
    (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (hxy : dist x y = l) :
    (shell X x s).card ≤ 1 := by
  obtain ⟨b,hb,hxb,hyb⟩ := G.rimGap.rim_common hx hy hxy
  have h (a) (ha : a ∈ shell X x s) : a = b := by
    obtain ⟨ha,hxa⟩ := mem_shell.mp ha
    by_contra hn
    have e := G.next (rim_subset hy) ha (G.rest_limit (rim_sub hy) ha)
      (lt_of_not_ge (fun h => G.sharp hxy hxa h hxb hyb (G.cap _ ha _ hb (fun hh => G.no_both (rim_sub hx) ha hb hh hxa hxb))))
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
    obtain ⟨a,ha,hxa,hya⟩ := G.rimGap.rim_common (simple_sub hx) (simple_sub hy) hxy
    exact ⟨a,ha,(dist_comm _ _).trans hxa,(dist_comm _ _).trans hya⟩
  rw [between_comm] at h
  have hi : betweenCount (simpleRim X D s) X s ≤ (simpleRim X D s).card * 1 :=
    bound_between (fun _ hx => (mem_filter.mp hx).2)
  omega
end Pocket
end

-- PocketLeaf
section
namespace Pocket
variable (G : Pocket X D s t l)
include G

lemma smallGap : SmallGap X D s l := ⟨G.toTop,G.M,G.L.small⟩

lemma forced (hb : b ∈ X) (hw : w ∈ rest X D) (hab : dist a b = D)
    (haw : dist a w = l) : dist w b = s :=
  G.next (rest_sub hw) hb (G.rest_limit hw hb)
    (by linarith only [G.short,hab,haw,dist_triangle a w b])

lemma shortest_corner (L : FanEnds X D s a b c) (hw : w ∈ rest X D)
    (haw : dist a w = l) : FixedCorner X D s a b c w :=
  ⟨G.toTop,L.xu,L.xa,L.xc,L.ne,L.ua,L.uc,hw,
    G.forced L.xa hw L.ua haw,G.forced L.xc hw L.uc haw⟩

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
      linarith only [h₁,h₃,G.L.small,G.strict_q,sq_cap ht,
        mul_le_mul_of_nonneg_right h₄ (mul_pos hs hl).le,mul_pos hs hl]
    have hk := (sq_lt_sq₀ (by positivity) ((by positivity : 0 ≤ 1.7*s*l).trans hp.le)).mpr hp
    linarith only [hk,h₂,sq_nonneg (turn w a b-turn w a y),
      mul_le_mul_of_nonneg_left (sq_cap (G.bound _ hb _ hy)) (sq_nonneg l),
      mul_le_mul_of_nonneg_right G.strong_ratio.le (sq_nonneg l),sq_nonneg (s*l)]
  have hby := G.cap _ hb _ hy (fun hh => G.no_both hw hb hy hh hwb hwy)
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
end Pocket

lemma Pocket.close_tips (G : Pocket X D s t l) : closeLeaves X D l ⊆ tipsD X D := by
  intro a ha
  obtain ⟨ha,b,hb,h⟩ := mem_active.mp ha
  exact G.tip ha hb h

lemma Pocket.close_edges (G : Pocket X D s t l) :
    distMult (active X D) l + (linked (active X D) (closeLeaves X D l) D).card ≤
      (closeLeaves X D l).card := by
  have h : distMult (closeLeaves X D l) l + (linked (active X D) (closeLeaves X D l) D).card ≤
      betweenCount (active X D) (closeLeaves X D l) D := by
    apply partition_arcs G.pos G.M.pos
    · exact fun _ hx _ hy => G.bound _ (active_sub (active_sub hx)) _ (active_sub (active_sub hy))
    intro x hx y hy he
    obtain ⟨a,ha,hxa⟩ := active_support (active_sub hx)
    exact ⟨a,ha,(dist_comm _ _).trans hxa,(dist_comm _ _).trans
      (G.same (active_sub hx) (active_sub hy) he (active_sub ha) hxa)⟩
  have hh : betweenCount (active X D) (closeLeaves X D l) D ≤ (closeLeaves X D l).card := by
    rw [between_comm]
    simpa using bound_between (A:=closeLeaves X D l) (B:=active X D) (d:=D) (k:=1)
      (fun _ hx => by rw [shell_active (active_sub (active_sub hx)),tipsD_one (G.close_tips hx)])
  exact (congrArg (· + (linked (active X D) (closeLeaves X D l) D).card)
    (active_eq (active X D) l).symm).le.trans (h.trans hh)

lemma Pocket.leaf_min (G : Pocket X D s t l) :
    distMult (active X D) l ≤ leafSum X (closeLeaves X D l) D := by
  have := G.close_edges
  have := leafSum_count G.close_tips
  omega

lemma Pocket.pin_short (G : Pocket X D s t l) :
    distMult (active X D) l ≤ leafSum X (tipsD X D) D :=
  G.leaf_min.trans (sum_le_sum fun _ _ => surplus_mono G.close_tips)

lemma Pocket.near_marks (G : Pocket X D s t l) :
    (nearHubs X D l).card ≤ (nearCorners X D s l).card := by
  apply relation_bound fun a z => ∃ b c, FixedCorner X D s a b c z
  · intro a ha
    obtain ⟨ha,z,hz,haz⟩ := mem_linked.mp ha
    obtain ⟨b,c,_,_,L⟩ := G.fan_ends ha (show (1:ℝ)^2=1 by norm_num)
    have F := G.shortest_corner L hz haz
    exact ⟨z,mem_filter.mpr ⟨F.wz,a,b,c,F,haz⟩,b,c,F⟩
  rintro _ _ _ _ _ _ ⟨_,_,F⟩ ⟨_,_,K⟩
  exact F.same_hub K
end

-- PocketBudget
section
lemma Third.one_lock (G : Third X D s t)
    (h : 7*(D^2-s^2) < 12*(s^2-t^2)) (J : Jump (outer X D s) e a p b q)
    (hm : (a,p) ∈ pairedMarks X D s e) (hn : (b,q) ∈ pairedMarks X D s e) : False := by
  obtain ⟨_,z,hz,Z⟩ := mem_filter.mp (mem_inter.mp hm).1
  obtain ⟨_,w,hw,W⟩ := mem_filter.mp (mem_inter.mp hn).1
  have P : PairedGap D s a p b q :=
    ⟨G.positive,G.gap,Z.ne,G.outer_D Z.va J.start.toBase,G.outer_D Z.vb J.finish.toBase,
      J.swap.marked hn,(dist_comm _ _).trans (J.marked hm),Z.limit,W.limit⟩
  have k := P.ratio Z.za Z.zb (G.rest_limit Z.hz W.ha) W.za W.zb (G.rest_limit W.hz Z.ha)
  linarith only [k,h,sq_cap (G.single_le hz W.hz)]

lemma Third.lock_limit (G : Third X D s t)
    (h : 7*(D^2-s^2) < 12*(s^2-t^2)) (e : ℝ) :
    2*(pairedMarks X D s e).card ≤ (openSteps X D s e).card := by
  have h' : (pairedMarks X D s e).card ≤ (openSteps X D s e \ pairedMarks X D s e).card := by
    apply relation_bound (fun m n => Jump (outer X D s) e m.1 m.2 n.1 n.2)
    · rintro ⟨a,p⟩ hm
      obtain ⟨ha,hp,b,q,J⟩ := mem_jumps.mp (pairedMarks_sub hm)
      exact ⟨(b,q),mem_sdiff.mpr ⟨J.swap.mem (G.pin_partner ha J.start.toBase)
        (G.pin_partner hp J.finish.toBase),G.one_lock h J hm⟩,J⟩
    intro m _ n _ o _ J K
    exact Prod.ext (J.swap.unique K.swap).1 (J.swap.unique K.swap).2
  have k : (openSteps X D s e \ pairedMarks X D s e).card + (pairedMarks X D s e).card =
      (openSteps X D s e).card := card_sdiff_add_card_eq_card pairedMarks_sub
  omega

lemma Third.lock_cost (G : Third X D s t)
    (h : 7*(D^2-s^2) < 12*(s^2-t^2)) (he : e^2=1) :
    2*(openCorners X D s e).card ≤ (openSteps X D s e).card + 2*missVV X D s e := by
  let M := markedSteps (outer X D s) e s (active X D) (active X D)
  have h₁ := card_union_add_card_inter (openCorners X D s e) M
  have h₂ := card_le_card (show openCorners X D s e ∪ M ⊆ openSteps X D s e from
    union_subset openCorners_sub markedSteps_sub)
  have h₃ := G.lock_limit h e
  have h₄ := G.vv_count he
  have h₅ : (crosses X D s e (active X D)).card ≤ M.card := G.cross_bound _ _
  unfold pairedMarks at h₃
  unfold M at *
  unfold missVV
  omega

lemma Third.lock_unused (G : Third X D s t)
    (h : 7*(D^2-s^2) < 12*(s^2-t^2)) :
    (unused X D s).card + extrasD X D + 1 ≤ distMult (hubs X D) D + components X D := by
  have he : (1:ℝ)^2=1 := by norm_num
  have := G.refined_s he
  have := G.lock_cost h he
  have := card_le_card (show fixedHubs X D s ⊆ hubs X D from fixed_sub)
  have := G.many
  have := G.hub_edges
  omega

namespace Pocket
variable (G : Pocket X D s t l)
include G

lemma shortage : 3 + missV X D s + (unused X D s).card ≤ (nearHubs X D l).card +
    2*leafSum X (tipsD X D) D + distMult (unused X D s) l := by
  have h := G.M.many G.toTop
  rw [split_mult (active_sub (d:=D)) G.M.pos,← show rest X D = X \ active X D from rfl,
    split_rest X D s G.M.pos] at h
  have := G.many
  have := G.raw_corners
  have := Top.corner_complement (X:=X) (D:=D) (s:=s)
  have := G.leaf_rest
  have := bound_between (fun _ hx => G.blue_two hx)
  have := G.pin_short
  have := G.simple_bound
  have := card_rest X D
  have hi : (unused X D s).card + (rim X D s).card = (rest X D).card :=
    card_sdiff_add_card_eq_card rim_sub
  omega

lemma near : (nearHubs X D l).Nonempty := by
  have := G.shortage
  have := G.surplus_loss
  have := mult_five (A:=unused X D s) G.M.pos ((Nat.le_add_right ..).trans G.five_unused)
  exact card_pos.mp (by omega)

lemma bottom : D-s < l := by
  obtain ⟨a,ha⟩ := G.near
  obtain ⟨ha,z,hz,haz⟩ := mem_linked.mp ha
  obtain ⟨b,c,_,_,L⟩ := G.fan_ends ha (show (1:ℝ)^2=1 by norm_num)
  exact (G.shortest_corner L hz haz).radial.trans_eq haz

lemma regime : 7*(D^2-s^2) < 12*(s^2-t^2) := by
  have h : 1.71 ≤ √3 := by nlinarith only [sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have ht : 0.58*D ≤ t := G.scale.resolve_right (fun ⟨_,_,k,m⟩ => by
    linarith only [k,m,G.bottom,G.height,G.pos])
  have hi : 7*(D+s) < 12*(1.71*t+(D-s)) := by linarith only [ht,G.height,G.pos]
  have hd := sub_pos.mpr G.gap
  linarith only [mul_lt_mul_of_pos_right hi hd,G.margin,
    mul_le_mul_of_nonneg_right h (mul_pos G.tpos G.M.pos).le,
    mul_lt_mul_of_pos_left G.bottom G.tpos,(sq_lt_sq₀ hd.le G.M.pos.le).mpr G.bottom]

lemma unused : (unused X D s).card + extrasD X D + components X D ≤ 5 := by
  have := G.lock_unused G.regime
  have := G.six_edges
  have := G.hub_edges
  omega

end Pocket
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- PocketMass
section
lemma Top.corner_weight (T : Top X D s) (he : e^2=1) :
    2*distMult X s + 2*(Erdos132.First.unused X D s).card + 2*extrasD X D + 2*missVV X D s e +
      2*missVR X D s e + (insideSteps X D s e).card + (openSteps X D s e).card ≤
      2*X.card + 2*isolatedD X D + 2*(cornersY X D s).card := by
  have h : betweenCount (singleEnd X D s) (active X D) s ≤
      (singleEnd X D s).card + (cornersY X D s).card :=
    two_between (fun _ hz => T.rest_two (rim_sub (single_sub hz)))
  have := T.split_outer
  have := T.all_steps he
  have := T.open_count he
  have := point_sum X D s
  have := T.vr_count he
  have := T.vv_limit he
  have := T.hub_edges
  have := T.hub_bound
  unfold missVR missVV extrasD
  omega

lemma Top.multi_weight (T : Top X D s) : 2*(cornersY X D s).card +
    betweenCount (active X D) (innerEnds X D s) s ≤
      2*(rim X D s \ simpleRim X D s).card := by
  let W := rim X D s \ simpleRim X D s
  have h : betweenCount (active X D) (innerEnds X D s) s ≤
      2*(W ∩ innerEnds X D s).card := by
    have k : linked (innerEnds X D s) (active X D) s ⊆ W ∩ innerEnds X D s := by
      intro x hx
      obtain ⟨hx,a,ha,hxa⟩ := mem_linked.mp hx
      refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨inner_sub hx,fun hs => ?_⟩,hx⟩
      obtain ⟨b,hb,hxb⟩ := active_support hx
      exact active_ne_rest ha (inner_rest hb) (card_le_one.mp (mem_filter.mp hs).2 a
        (mem_shell.mpr ⟨active_sub ha,hxa⟩) b (mem_shell.mpr ⟨inner_X hb,hxb⟩))
    rw [between_comm,between_restrict]
    have := bound_between (A:=linked (innerEnds X D s) (active X D) s)
      (fun _ hx => T.rest_two (inner_rest (linked_sub hx)))
    have := card_le_card k
    omega
  have k : cornersY X D s ⊆ W \ (W ∩ innerEnds X D s) := by
    intro z hz
    obtain ⟨hz,hw⟩ := mem_heavy.mp hz
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨single_sub hz,?_⟩,
      fun hn => (mem_sdiff.mp hz).2 (mem_inter.mp hn).2⟩
    intro hn
    have := hw.trans ((card_le_card (shell_mono active_sub)).trans (mem_filter.mp hn).2)
    omega
  have := card_le_card k
  have := card_sdiff_add_card_eq_card (show W ∩ innerEnds X D s ⊆ W from inter_subset_left)
  change _ ≤ 2*W.card
  omega

lemma Top.multi_floor (T : Top X D s) (he : e^2=1) :
    2*(Erdos132.First.unused X D s).card + 2*extrasD X D + 2 + 2*components X D +
      2*missVV X D s e + missVR X D s e + (insideSteps X D s e).card +
      (borderSteps X D s e).card ≤
      2*isolatedD X D + 2*(rim X D s \ simpleRim X D s).card := by
  have := T.corner_weight he
  have := T.multi_weight
  have := T.open_count he
  have := T.many
  unfold missVR at *
  omega

namespace Pocket
variable (G : Pocket X D s t l)
include G

lemma mass : (active X D).card + (Erdos132.First.unused X D s).card +
      (rim X D s \ simpleRim X D s).card + 1 ≤
    distMult (Erdos132.First.unused X D s) l + 2*(Erdos132.First.unused X D s).card +
      2*leafSum X (tipsD X D) D + (nearHubs X D l).card := by
  have h := G.M.many G.toTop
  rw [split_mult (active_sub (d:=D)) G.M.pos,← show rest X D = X \ active X D from rfl,
    split_rest X D s G.M.pos] at h
  have := G.pin_short
  have := G.leaf_rest
  have := G.simple_bound
  have := card_rest X D
  have := card_sdiff_add_card_eq_card (show simpleRim X D s ⊆ rim X D s from simple_sub)
  have hi : (Erdos132.First.unused X D s).card + (rim X D s).card = (rest X D).card :=
    card_sdiff_add_card_eq_card rim_sub
  have := bound_between (fun _ hx => G.blue_two hx)
  omega

lemma shape (he : e^2=1) :
    (hubs X D).card = 5 ∧ components X D = 1 ∧ isolatedD X D = 0 ∧
    extrasD X D = 0 ∧ (Erdos132.First.unused X D s).card = 4 ∧ (nearHubs X D l).card = 5 ∧
    (active X D).card = 7 ∧ distMult (active X D) s = 6 ∧ distMult X D = 6 ∧
    distMult (hubs X D) D = 4 ∧ distMult (Erdos132.First.unused X D s) l = 5 := by
  have := G.unused
  have := G.positive_components
  have h := mult_four (W:=Erdos132.First.unused X D s) G.M.pos (by omega)
  have := G.mass
  have := G.multi_floor he
  have := G.six_edges
  have := G.hub_edges
  have := G.component_edges
  have := G.few_components
  have := G.active_hubs
  have := G.leaf_surplus
  have := G.hub_bound
  have := G.open_count he
  have := G.vv_limit he
  have := G.lock_unused G.regime
  have := card_le_card (show nearHubs X D l ⊆ hubs X D from linked_sub)
  unfold missVV extrasD at *
  omega

end Pocket
end

-- PocketTree
section
structure Strand (C : Finset Pt) (D : ℝ) (a : Pt) : Prop where
  forest : Forest C D
  pos : 0 < D
  edges : distMult C D + 1 = C.card
  two : ∀ x ∈ C, (shell C x D).card ≤ 2
  root : a ∈ C
  one : (shell C a D).card ≤ 1

lemma Strand.tail (S : Strand C D a) (h : 2 ≤ C.card) :
    ∃ b, dist a b = D ∧ Strand (C.erase a) D b := by
  have hc := card_erase_add_one S.root
  have hh := S.forest.strict S.pos (erase_subset a C) (card_pos.mp (by omega))
  have he := S.edges
  rw [mult_add S.root S.pos,shell_erase S.pos] at he
  have := S.one
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (shell C a D).card by omega)
  obtain ⟨hb,hab⟩ := mem_shell.mp hb
  refine ⟨b,hab,S.forest.subset (erase_subset _ _),S.pos,by omega,fun x hx =>
    (card_le_card (shell_mono (erase_subset _ _))).trans (S.two x (mem_erase.mp hx).2),
    mem_erase.mpr ⟨(ne_of_length hab S.pos).symm,hb⟩,?_⟩
  have hi : shell (C.erase a) b D ⊆ (shell C b D).erase a := by
    intro x hx
    exact mem_erase.mpr ⟨(mem_erase.mp (shell_sub hx)).1,shell_mono (erase_subset _ _) hx⟩
  have := card_erase_add_one (show a ∈ shell C b D from
    mem_shell.mpr ⟨S.root,(dist_comm _ _).trans hab⟩)
  exact (card_le_card hi).trans (by have := S.two b hb; omega)

lemma Pocket.full (G : Pocket X D s t l) : spine X D = active X D := by
  obtain ⟨h₁,h₂,_,_,_,_,h₃,_⟩ := G.shape (by norm_num : (1:ℝ)^2=1)
  apply eq_of_subset_of_card_le spine_sub
  rw [G.spine_size,h₁,h₂,h₃]

lemma Pocket.start (G : Pocket X D s t l) : ∃ a, Strand (active X D) D a := by
  obtain ⟨_,_,_,_,_,_,hv,_,he,_⟩ := G.shape (by norm_num : (1:ℝ)^2=1)
  obtain ⟨a,ha,h⟩ := G.toBad.forest (active X D) active_sub (card_pos.mp (by omega))
  refine ⟨a,G.toBad.forest.subset active_sub,G.pos,by rw [active_eq,he,hv],?_,ha,h⟩
  exact fun x hx => (by rw [← G.full];exact G.spine_two (active_sub hx))

lemma Pocket.marked (G : Pocket X D s t l) : hubs X D ⊆ nearHubs X D l := by
  obtain ⟨h,_,_,_,_,k,_⟩ := G.shape (by norm_num : (1:ℝ)^2=1)
  exact (eq_of_subset_of_card_le (show nearHubs X D l ⊆ hubs X D from linked_sub)
    (by omega)).symm.subset

lemma Pocket.ends (G : Pocket X D s t l) (ha : a ∈ active X D) (hb : b ∈ active X D)
    (hc : c ∈ active X D) (hn : b ≠ c) (hab : dist a b = D) (hac : dist a c = D) :
    FanEnds X D s a b c := by
  have he := G.spine_neighbors (active_sub ha)
  rw [G.full] at he
  exact ⟨G.toTop,hub_of (active_sub ha) (active_sub hb) (active_sub hc) hn hab hac,
    he ▸ mem_shell.mpr ⟨hb,hab⟩,he ▸ mem_shell.mpr ⟨hc,hac⟩,hn⟩

lemma Pocket.near_angle (G : Pocket X D s t l) (ha : a ∈ nearHubs X D l)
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
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- PocketStride
section
lemma Top.some_fan_edge (G : Top X D s) (h : 2*components X D < distMult (active X D) s) :
    ∃ a b x y, FanEdge X D s a b x y := by
  have he : (1:ℝ)^2=1 := by norm_num
  have k := (card_le_card (G.vv_cover he)).trans (card_union_le _ _)
  rw [links_twice _ G.positive] at k
  have := card_union_le (crosses X D s 1 (active X D)) (crosses X D s (-1) (active X D))
  have := G.cross_equal 1
  have hh : (crosses X D s 1 (active X D)).card ≤ (openSteps X D s 1).card :=
    (G.cross_bound _ _).trans (card_le_card markedSteps_sub)
  have := G.open_count he
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < (fanLinks X D s).card by omega)
  obtain ⟨a,b,F⟩ := (mem_filter.mp ho).2
  exact ⟨a,b,_,_,F⟩

namespace Pocket
variable (G : Pocket X D s t l)
include G

lemma some_edge : ∃ a b x y, FanEdge X D s a b x y := by
  obtain ⟨_,hj,_,_,_,_,_,hs,_⟩ := G.shape (by norm_num : (1:ℝ)^2=1)
  exact G.some_fan_edge (by omega)

lemma chord (F : FanEnds X D s a b c) (K : FanEnds X D s u v w) :
    dist b c = dist v w := by
  rw [F.chord_eq,K.chord_eq,G.near_angle (G.marked F.vu) (G.marked K.vu)]

lemma bend_const (F : FanEdge X D r a b x y) (hu : u ∈ hubs X D) :
    bend a b x = fanAngle (active X D) u := by
  have H := G.ends (hubs_pin F.hub) (hubs_pin F.swap.hub) (mem_pin' F.ha F.hx F.ax)
    F.xb.symm F.ab F.ax
  exact H.angle.symm.trans (G.near_angle (G.marked F.hub) (G.marked hu))

lemma triple (F : FanEdge X D r a b x y) : r = s := by
  obtain ⟨u,v,z,w,K⟩ := G.some_edge
  have h₁ := F.length G.toTop
  have h₂ := K.length G.toTop
  rw [G.bend_const F F.hub,G.bend_const F.swap F.hub] at h₁
  rw [G.bend_const K F.hub,G.bend_const K.swap F.hub] at h₂
  exact (sq_eq_sq₀ (F.positive G.toTop).le G.positive.le).mp (h₁.trans h₂.symm)

lemma double (F : FanEnds X D s a b c) : dist b c < s := by
  obtain ⟨u,v,z,w,K⟩ := G.some_edge
  have L := G.ends (hubs_pin K.hub) (hubs_pin K.swap.hub) (mem_pin' K.ha K.hx K.ax)
    K.xb.symm K.ab K.ax
  have M := G.ends (hubs_pin K.swap.hub) (hubs_pin K.hub) (mem_pin' K.hb K.hy K.by')
    K.swap.xb.symm K.swap.ab K.by'
  have h := G.product K
  rw [← G.chord F L,← G.chord F M] at h
  apply (sq_lt_sq₀ dist_nonneg G.positive.le).mp
  linarith only [h,G.strong_ratio]

lemma four (ha : a ∈ active X D) (hb : b ∈ active X D) (hc : c ∈ active X D)
    (hd : d ∈ active X D) (hn : a ≠ d)
    (hab : dist a b = D) (hcd : dist c d = D)
    (hac : dist a c = s) (hbd : dist b d = s) :
    dist a d * dist b c = D^2-s^2 := by
  have hk : dist a d ≤ s := by
    apply G.cap _ (active_sub ha) _ (active_sub hd)
    intro h
    exact (G.double (G.ends ha hb hd (ne_of_length hbd G.positive) hab h)).ne hbd
  have hl : dist b c ≤ s := by
    apply G.cap _ (active_sub hb) _ (active_sub hc)
    intro h
    exact (G.double (G.ends hb ha hc (ne_of_length hac G.positive) ((dist_comm _ _).trans hab) h)).ne hac
  exact (show PairedGap D s a d b c from
    ⟨G.positive,G.gap,hn,hab,(dist_comm _ _).trans hcd,hac,(dist_comm _ _).trans hbd,hk,hl⟩).product

lemma five (F : FanEnds X D s a b c) (hx : x ∈ active X D) (hcx : dist c x = s) :
    dist b x ≠ s := by
  obtain ⟨_,z,hz,haz⟩ := mem_linked.mp (G.marked F.vu)
  have K := G.shortest_corner F hz haz
  intro hbx
  exact active_ne_rest hx hz (G.long_unique G.strong_ratio F.xa F.xc (active_sub hx) K.xz F.ne
    ((dist_comm _ _).trans hbx) ((dist_comm _ _).trans hcx) K.zb K.zc)

end Pocket
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- StrandSeven
section
lemma mult_insert_sum (ha : a ∉ C) (hs : 0 < s) :
    distMult (insert a C) s = distMult C s + ∑ b ∈ C, if dist a b = s then 1 else 0 := by
  rw [mult_add (mem_insert_self _ _) hs,erase_insert ha,← card_filter]
  rfl

lemma Strand.seven (S : Strand C D a) (h : C.card = 7) :
    ∃ b c d p q u, C = {a,b,c,d,p,q,u} ∧
      a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ d ∈ C ∧ p ∈ C ∧ q ∈ C ∧ u ∈ C ∧
      dist a b = D ∧ dist b c = D ∧ dist c d = D ∧ dist d p = D ∧ dist p q = D ∧ dist q u = D ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ p ∧ a ≠ q ∧ a ≠ u ∧ b ≠ c ∧ b ≠ d ∧ b ≠ p ∧ b ≠ q ∧ b ≠ u ∧ c ≠ d ∧ c ≠ p ∧ c ≠ q ∧ c ≠ u ∧ d ≠ p ∧ d ≠ q ∧ d ≠ u ∧ p ≠ q ∧ p ≠ u ∧ q ≠ u := by
  have Sa := S
  have ha := S.root
  have ka := h
  obtain ⟨b,eab,Sb⟩ := Sa.tail (by rw [ka];decide)
  have kb : (C.erase a).card = 6 := by
    have := card_erase_add_one Sa.root
    omega
  have h' := Sb.root
  simp only [mem_erase] at h'
  obtain ⟨nab',hb⟩ := h'
  obtain ⟨c,ebc,Sc⟩ := Sb.tail (by rw [kb];decide)
  have kc : ((C.erase a).erase b).card = 5 := by
    have := card_erase_add_one Sb.root
    omega
  have h' := Sc.root
  simp only [mem_erase] at h'
  obtain ⟨nbc',nac',hc⟩ := h'
  obtain ⟨d,ecd,Sd⟩ := Sc.tail (by rw [kc];decide)
  have kd : (((C.erase a).erase b).erase c).card = 4 := by
    have := card_erase_add_one Sc.root
    omega
  have h' := Sd.root
  simp only [mem_erase] at h'
  obtain ⟨ncd',nbd',nad',hd⟩ := h'
  obtain ⟨p,edp,Sp⟩ := Sd.tail (by rw [kd];decide)
  have kp : ((((C.erase a).erase b).erase c).erase d).card = 3 := by
    have := card_erase_add_one Sd.root
    omega
  have h' := Sp.root
  simp only [mem_erase] at h'
  obtain ⟨ndp',ncp',nbp',nap',hp⟩ := h'
  obtain ⟨q,epq,Sq⟩ := Sp.tail (by rw [kp];decide)
  have kq : (((((C.erase a).erase b).erase c).erase d).erase p).card = 2 := by
    have := card_erase_add_one Sp.root
    omega
  have h' := Sq.root
  simp only [mem_erase] at h'
  obtain ⟨npq',ndq',ncq',nbq',naq',hq⟩ := h'
  obtain ⟨u,equ,Su⟩ := Sq.tail (by rw [kq])
  have ku : ((((((C.erase a).erase b).erase c).erase d).erase p).erase q).card = 1 := by
    have := card_erase_add_one Sq.root
    omega
  have h' := Su.root
  simp only [mem_erase] at h'
  obtain ⟨nqu',npu',ndu',ncu',nbu',nau',hu⟩ := h'
  have he : C = {a,b,c,d,p,q,u} := by
    have hu' : ((((((C.erase a).erase b).erase c).erase d).erase p).erase q) = {u} := eq_of_subset_of_card_le (singleton_subset_iff.mpr Su.root) (by rw [card_singleton,ku]) |>.symm
    have h5 := insert_erase Sq.root
    rw [hu'] at h5
    have h4 := insert_erase Sp.root
    rw [← h5] at h4
    have h3 := insert_erase Sd.root
    rw [← h4] at h3
    have h2 := insert_erase Sc.root
    rw [← h3] at h2
    have h1 := insert_erase Sb.root
    rw [← h2] at h1
    have h0 := insert_erase Sa.root
    rw [← h1] at h0
    exact h0.symm
  exact ⟨b,c,d,p,q,u,he,ha,hb,hc,hd,hp,hq,hu,eab,ebc,ecd,edp,epq,equ,
    nab'.symm,nac'.symm,nad'.symm,nap'.symm,naq'.symm,nau'.symm,nbc'.symm,nbd'.symm,nbp'.symm,nbq'.symm,nbu'.symm,ncd'.symm,ncp'.symm,ncq'.symm,ncu'.symm,ndp'.symm,ndq'.symm,ndu'.symm,npq'.symm,npu'.symm,nqu'.symm⟩

set_option maxHeartbeats 600000 in
lemma seven_frequency (hp' : 0 < s)
    (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nap : a ≠ p) (naq : a ≠ q) (nau : a ≠ u)
    (nbc : b ≠ c) (nbd : b ≠ d) (nbp : b ≠ p) (nbq : b ≠ q) (nbu : b ≠ u)
    (ncd : c ≠ d) (ncp : c ≠ p) (ncq : c ≠ q) (ncu : c ≠ u)
    (ndp : d ≠ p) (ndq : d ≠ q) (ndu : d ≠ u)
    (npq : p ≠ q) (npu : p ≠ u)
    (nqu : q ≠ u)
    (xab : dist a b ≠ s) (xac : dist a c ≠ s) (xaq : dist a q ≠ s)
    (xbc : dist b c ≠ s) (xbd : dist b d ≠ s) (xbu : dist b u ≠ s)
    (xcd : dist c d ≠ s) (xcp : dist c p ≠ s)
    (xdp : dist d p ≠ s) (xdq : dist d q ≠ s)
    (xpq : dist p q ≠ s) (xpu : dist p u ≠ s)
    (xqu : dist q u ≠ s)
    (tad : dist a d = s) (tbp : dist b p = s) (tcq : dist c q = s) (tdu : dist d u = s)
    (k₁ : dist b q = dist a p) (k₂ : dist c u = dist a p) :
    distMult {a,b,c,d,p,q,u} s ≠ 6 := by
  have N0 : a ∉ ({b,c,d,p,q,u} : Finset Pt) := by simp [nab,nac,nad,nap,naq,nau]
  have N1 : b ∉ ({c,d,p,q,u} : Finset Pt) := by simp [nbc,nbd,nbp,nbq,nbu]
  have N2 : c ∉ ({d,p,q,u} : Finset Pt) := by simp [ncd,ncp,ncq,ncu]
  have N3 : d ∉ ({p,q,u} : Finset Pt) := by simp [ndp,ndq,ndu]
  have N4 : p ∉ ({q,u} : Finset Pt) := by simp [npq,npu]
  have N5 : q ∉ ({u} : Finset Pt) := by simp [nqu]
  have h : distMult {u} s = 0 := empty_mult hp' (by simp [hp'.ne])
  rw [mult_insert_sum N0 hp',
    mult_insert_sum N1 hp',
    mult_insert_sum N2 hp',
    mult_insert_sum N3 hp',
    mult_insert_sum N4 hp',
    mult_insert_sum N5 hp',h]
  simp only [sum_insert N1,sum_insert N2,sum_insert N3,sum_insert N4,sum_insert N5,sum_singleton,k₁,k₂,
    xab,xac,xaq,xbc,xbd,xbu,xcd,xcp,xdp,xdq,xpq,xpu,xqu,
    tad,tbp,tcq,tdu,if_true]
  split_ifs <;> decide
end

-- PocketEnd
section
set_option maxHeartbeats 600000 in
theorem Pocket.impossible (G : Pocket X D s t l) : False := by
  obtain ⟨_,_,_,_,_,_,hv,hm,_⟩ := G.shape (by norm_num : (1:ℝ)^2=1)
  obtain ⟨a,S⟩ := G.start
  obtain ⟨b,c,d,p,q,u,H,ha,hb,hc,hd,hp,hq,hu,eab,ebc,ecd,edp,epq,equ,
    nab,nac,nad,nap,naq,nau,nbc,nbd,nbp,nbq,nbu,ncd,ncp,ncq,ncu,ndp,ndq,ndu,npq,npu,nqu⟩ := S.seven hv
  have F0 := G.ends hb ha hc nac ((dist_comm _ _).trans eab) ebc
  have F1 := G.ends hc hb hd nbd ((dist_comm _ _).trans ebc) ecd
  have F2 := G.ends hd hc hp ncp ((dist_comm _ _).trans ecd) edp
  have F3 := G.ends hp hd hq ndq ((dist_comm _ _).trans edp) epq
  have F4 := G.ends hq hp hu npu ((dist_comm _ _).trans epq) equ
  have tad : dist a d = s :=
    G.triple (show FanEdge X D (dist a d) b c a d from
      ⟨F0.xu,F0.xc,F0.xa,F1.xc,F0.uc,F0.ua,F1.uc,rfl,F0.ne,F1.ne.symm⟩)
  have tbp : dist b p = s :=
    G.triple (show FanEdge X D (dist b p) c d b p from
      ⟨F1.xu,F1.xc,F1.xa,F2.xc,F1.uc,F1.ua,F2.uc,rfl,F1.ne,F2.ne.symm⟩)
  have tcq : dist c q = s :=
    G.triple (show FanEdge X D (dist c q) d p c q from
      ⟨F2.xu,F2.xc,F2.xa,F3.xc,F2.uc,F2.ua,F3.uc,rfl,F2.ne,F3.ne.symm⟩)
  have tdu : dist d u = s :=
    G.triple (show FanEdge X D (dist d u) p q d u from
      ⟨F3.xu,F3.xc,F3.xa,F4.xc,F3.uc,F3.ua,F4.uc,rfl,F3.ne,F4.ne.symm⟩)
  have h₀ := G.four ha hb hd hp nap eab edp tad tbp
  have h₁ := G.four hb hc hp hq nbq ebc epq tbp tcq
  have h₂ := G.four hc hd hq hu ncu ecd equ tcq tdu
  rw [G.chord F2 F1] at h₁
  rw [G.chord F3 F1] at h₂
  have k₁ := mul_right_cancel₀ (dist_pos.mpr nbd).ne' (h₁.trans h₀.symm)
  have k₂ := mul_right_cancel₀ (dist_pos.mpr nbd).ne' (h₂.trans h₀.symm)
  rw [H] at hm
  exact seven_frequency G.positive
    nab nac nad nap naq nau nbc nbd nbp nbq nbu ncd ncp ncq ncu ndp ndq ndu npq npu nqu
    (eab.trans_ne G.gap.ne')
    (G.double F0).ne
    (G.five F0 hq tcq)
    (ebc.trans_ne G.gap.ne')
    (G.double F1).ne
    (G.five F1 hu tdu)
    (ecd.trans_ne G.gap.ne')
    (G.double F2).ne
    (edp.trans_ne G.gap.ne')
    (G.double F3).ne
    (epq.trans_ne G.gap.ne')
    (G.double F4).ne
    (equ.trans_ne G.gap.ne')
    tad tbp tcq tdu k₁ k₂ hm
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- ShortThird
section
structure ShortThird (X : Finset Pt) (D s t : ℝ) : Prop extends HighThird X D s t where
  small_t : t ≤ 0.58*D

structure FlatFour (X : Finset Pt) (D s t : ℝ) (a b c d : Pt) : Prop extends
    ShortThird X D s t, TwoBars X D a b c d where
  main : dist a c = s
  left : dist a d = s
  right : dist b c = s
  short : dist b d ≤ t

namespace ShortThird
variable (G : ShortThird X D s t)
include G

lemma small_s : s ≤ 0.79*D := by linarith only [G.height,G.small_t]

lemma short_sq : s^2+t^2 < D^2 := by
  linarith only [(sq_le_sq₀ G.positive.le (G.positive.le.trans G.small_s)).mpr G.small_s,
    (sq_le_sq₀ G.tpos.le (G.tpos.le.trans G.small_t)).mpr G.small_t,sq_pos_of_pos G.pos]

lemma tight (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : dist a b = D) (hcd : dist c d = D)
    (hac : dist a c ≤ s) (had : dist a d ≤ s) (hbc : dist b c ≤ s) (hbd : dist b d ≤ t) :
    dist a c = s ∧ dist a d = s ∧ dist b c = s := by
  have h := four_le a b c d
  rw [hab,hcd] at h
  refine ⟨G.next ha hc hac ?_,G.next ha hd had ?_,G.next hb hc hbc ?_⟩ <;>
    by_contra! k <;> linarith only [G.short_sq,h,sq_cap hac,sq_cap had,sq_cap hbc,sq_cap hbd,sq_cap k]

lemma form : ∃ a b c d, FlatFour X D s t a b c d := by
  obtain ⟨a,b,c,d,L⟩ := G.loose
  by_cases hk : dist b d ≤ t
  · obtain ⟨h,i,j⟩ := G.tight L.ha L.hb L.hc L.hd L.ab L.cd L.ac_le L.ad_le L.bc_le hk
    exact ⟨a,b,c,d,G,L.toTwoBars,h,i,j,hk⟩
  have m := G.next L.hb L.hd L.bd_le (lt_of_not_ge hk)
  by_cases hl : dist b c ≤ t
  · obtain ⟨h,i,j⟩ := G.tight L.ha L.hb L.hd L.hc L.ab ((dist_comm _ _).trans L.cd)
      L.ad_le L.ac_le L.bd_le hl
    exact ⟨a,b,d,c,G,⟨L.ha,L.hb,L.hd,L.hc,L.ab,(dist_comm _ _).trans L.cd,
      L.ad,L.ac,L.bd,L.bc⟩,h,i,j,hl⟩
  have n := G.next L.hb L.hc L.bc_le (lt_of_not_ge hl)
  by_cases hi : dist a d ≤ t
  · obtain ⟨h,i,j⟩ := G.tight L.hb L.ha L.hc L.hd ((dist_comm _ _).trans L.ab) L.cd
      L.bc_le L.bd_le L.ac_le hi
    exact ⟨b,a,c,d,G,⟨L.hb,L.ha,L.hc,L.hd,(dist_comm _ _).trans L.ab,L.cd,
      L.bc,L.bd,L.ac,L.ad⟩,h,i,j,hi⟩
  have k := G.next L.ha L.hd L.ad_le (lt_of_not_ge hi)
  have p := rhombus (D:=s) (ne_of_length L.ab G.pos) (ne_of_length L.cd G.pos)
  have hq : dist a c ≤ t := by
    refine G.cap_t L.ha L.hc (L.ac_le.lt_of_ne ?_)
    intro he
    have h := p he k n m
    rw [L.ab,L.cd] at h
    linarith only [G.strong_ratio,h]
  exact ⟨b,a,d,c,G,⟨L.hb,L.ha,L.hd,L.hc,(dist_comm _ _).trans L.ab,
    (dist_comm _ _).trans L.cd,L.bd,L.bc,L.ad,L.ac⟩,m,n,k,hq⟩

end ShortThird

namespace FlatFour
variable (F : FlatFour X D s t a b c d)
include F

lemma gap_pair : PairedGap D s a c b d :=
  ⟨F.positive,F.gap,F.ac,F.ab,F.cd,F.left,(dist_comm _ _).trans F.right,F.main.le,
    F.short.trans F.lt.le⟩

lemma product_eq : s * dist b d = D^2-s^2 := by simpa only [F.main] using F.gap_pair.product

lemma large_s : 0.7512*D < s := by
  by_contra! h
  linarith only [F.product_eq,mul_le_mul h (F.short.trans F.small_t) dist_nonneg
    (F.positive.le.trans h),(sq_le_sq₀ F.positive.le (F.positive.le.trans h)).mpr h,
    sq_pos_of_pos F.pos]

lemma large_t : 0.53*D < t := by
  by_contra! hl
  have h : s ≤ 0.765*D := by linarith only [F.height,hl]
  linarith only [F.product_eq,mul_le_mul h (F.short.trans hl) dist_nonneg
    (F.positive.le.trans h),(sq_le_sq₀ F.positive.le (F.positive.le.trans h)).mpr h,
    sq_pos_of_pos F.pos]

lemma sep (hx : x ∈ X) (hy : y ∈ X) (hn : x ≠ y) : 0.18*D < dist x y := by
  obtain ⟨l,M⟩ := F.minimal
  apply lt_of_lt_of_le _ (M.le hx hy hn)
  by_contra! hl
  have h : √3 ≤ 1.74 := by nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hs := F.large_s
  have ht := F.small_t
  refine Pocket.impossible (X:=X) (D:=D) (s:=s) (t:=t) (l:=l)
    ⟨F.toHighThird,M,?_,.inr ⟨by linarith only [hs,F.pos],F.large_t.le,ht,hl⟩⟩
  have h₁ := mul_le_mul ht hl M.pos.le (F.tpos.le.trans ht)
  linarith only [mul_le_mul_of_nonneg_right h (mul_pos F.tpos M.pos).le,h₁,
    (sq_le_sq₀ M.pos.le (M.pos.le.trans hl)).mpr hl,
    (sq_le_sq₀ F.tpos.le (F.tpos.le.trans ht)).mpr ht,
    (sq_lt_sq₀ (by linarith only [F.pos]) F.positive.le).mpr hs,sq_pos_of_pos F.pos]

end FlatFour
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- SmallCore
section
namespace Top
variable (G : Top X D s)
include G

lemma long_flat (h : s ≤ 0.8*D) (hx : x ∈ rest X D) (hy : y ∈ rest X D)
    (hxy : dist x y = s) (ha : a ∈ X) (hb : b ∈ X) (hab : dist a b = D) :
    s^2 < turn x y a-turn x y b ∨ s^2 < turn x y b-turn x y a := by
  have hl := long_tilt hxy hab (G.rest_limit hx hb) (G.rest_limit hy ha)
  have hk := long_tilt hxy ((dist_comm _ _).trans hab) (G.rest_limit hx ha) (G.rest_limit hy hb)
  have he := coords_dist x y a b
  rw [hxy,hab] at he
  have h₁ : 25*s^2 ≤ 16*D^2 := by
    linarith only [(sq_le_sq₀ G.positive.le (G.positive.le.trans h)).mpr h]
  have h₂ := mul_nonneg
    (show 0 ≤ 23*s^2-32*(along x y a-along x y b) by linarith only [h₁,hk])
    (show 0 ≤ 23*s^2+32*(along x y a-along x y b) by linarith only [h₁,hl])
  by_contra! hh
  linarith only [h₂,he,mul_nonneg (sub_nonneg.mpr hh.1) (sub_nonneg.mpr hh.2),
    sq_pos_of_pos (sq_pos_of_pos G.positive),mul_le_mul_of_nonneg_left h₁ (sq_nonneg s)]

lemma no_small_inner (h : s ≤ 0.8*D) (hx : x ∈ rest X D) (hy : y ∈ rest X D) :
    dist x y ≠ s := by
  intro hxy
  obtain ⟨a,b,c,d,F⟩ := G.loose
  have k (u v : Pt) (huv : dist u v ≤ s) : turn x y u-turn x y v ≤ s^2 :=
    (normal_span hxy _ _).trans (by rw [sq];exact mul_le_mul_of_nonneg_left huv G.positive.le)
  rcases G.long_flat h hx hy hxy F.ha F.hb F.ab with h₁|h₁ <;>
    rcases G.long_flat h hx hy hxy F.hc F.hd F.cd with h₂|h₂ <;>
    linarith only [h₁,h₂,k _ _ F.ac_le,k _ _ F.ad_le,k _ _ F.bc_le,k _ _ F.bd_le,
      k c a ((dist_comm _ _).trans_le F.ac_le),k c b ((dist_comm _ _).trans_le F.bc_le),
      k d a ((dist_comm _ _).trans_le F.ad_le),k d b ((dist_comm _ _).trans_le F.bd_le)]

lemma small_rest (h : s ≤ 0.8*D) : distMult (rest X D) s = 0 :=
  empty_mult G.positive fun _ hx _ hy => G.no_small_inner h hx hy

lemma small_support (h : s ≤ 0.8*D) (hx : x ∈ rim X D s) :
    ∃ a ∈ active X D, dist x a = s := by
  obtain ⟨_,a,ha,hxa⟩ := mem_active.mp (mem_rim.mp hx).2
  exact ⟨a,Classical.byContradiction fun hn =>
    G.no_small_inner h (rim_sub hx) (mem_rest.mpr ⟨ha,hn⟩) hxa,hxa⟩

end Top

lemma FlatFour.flip (F : FlatFour X D s t a b c d) : FlatFour X D s t c d a b :=
  ⟨F.toShortThird,⟨F.hc,F.hd,F.ha,F.hb,F.cd,F.ab,F.ac.symm,F.bc.symm,F.ad.symm,F.bd.symm⟩,
    (dist_comm _ _).trans F.main,(dist_comm _ _).trans F.right,(dist_comm _ _).trans F.left,
    (dist_comm _ _).trans_le F.short⟩
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
variable {R M H i' j' : ℝ}
variable {U V : Pt → ℝ}
-- FlatPlane
section
structure FlatShape (R M H : ℝ) : Prop where
  lower : 0.7512 < R
  upper : R ≤ 0.79
  width : 2*R*M = 1-R^2
  high : 0 ≤ H
  metric : (R/2+M)^2 + H^2 = 1

def flatA (R i j : ℝ) := (i + R/2)^2 + j^2
def flatD (M H i j : ℝ) := (i + M)^2 + (j-H)^2
def sqDiff (i j v w : ℝ) := (i-v)^2+(j-w)^2

structure FlatPlane (X : Finset Pt) (D s t : ℝ) (a b c d : Pt)
    (R M H : ℝ) (U V : Pt → ℝ) : Prop extends FlatFour X D s t a b c d where
  shape : FlatShape R M H
  size_s : R*D = s
  distance : ∀ x y, sqDiff (U x) (V x) (U y) (V y) * D^2 = dist x y^2
  ua : U a = -(R/2)
  uc : U c = R/2
  ub : U b = M
  ud : U d = -M
  va0 : V a = 0
  vc0 : V c = 0
  vbH : V b = H
  vdH : V d = H

lemma FlatFour.plane (F : FlatFour X D s t a b c d) :
    ∃ R M H U V, FlatPlane X D s t a b c d R M H U V := by
  obtain ⟨T,ht⟩ := positive_axis F.ac b
  obtain ⟨_,h₁,h₂,h₃,_,_,_⟩ := F.gap_pair.coordinates T
  rw [F.main] at h₃
  have hx := T.metric a b
  rw [F.ab,T.left,T.start,F.main] at hx
  have hp := F.pos
  refine ⟨s/D,T.u b/D,T.v b/D,fun x => T.u x/D,fun x => T.v x/D,F,
    ⟨(lt_div_iff₀ hp).mpr F.large_s,(div_le_iff₀ hp).mpr F.small_s,
      ?_,div_nonneg ht hp.le,?_⟩,div_mul_cancel₀ _ hp.ne',?_,?_,?_,rfl,?_,?_,?_,rfl,?_⟩
  · field_simp
    linarith only [h₃]
  · field_simp
    linarith only [hx]
  · intro x y
    rw [T.metric]
    dsimp [sqDiff]
    field_simp
  · rw [T.left,F.main]; ring
  · rw [T.right,F.main]; ring
  · rw [h₁,neg_div]
  · rw [T.start,zero_div]
  · rw [T.finish,zero_div]
  · rw [h₂]

namespace FlatPlane
variable (F : FlatPlane X D s t a b c d R M H U V)
include F

lemma flip : FlatPlane X D s t c d a b R M H (fun x => -U x) V :=
  ⟨F.toFlatFour.flip,F.shape,F.size_s,fun x y => by rw [← F.distance];unfold sqDiff;ring,
    by rw [F.uc],by rw [F.ua,neg_neg],by rw [F.ud,neg_neg],by rw [F.ub],
    F.vc0,F.va0,F.vdH,F.vbH⟩

lemma distA (x : Pt) : flatA R (U x) (V x)*D^2 = dist x a^2 := by
  rw [← F.distance,F.ua,F.va0]; unfold sqDiff flatA;ring

lemma distC (x : Pt) : flatA R (-U x) (V x)*D^2 = dist x c^2 := by
  rw [← F.distance,F.uc,F.vc0]; unfold sqDiff flatA;ring

lemma distD (x : Pt) : flatD M H (U x) (V x)*D^2 = dist x d^2 := by
  rw [← F.distance,F.ud,F.vdH]; unfold sqDiff flatD;ring

lemma distB (x : Pt) : flatD M H (-U x) (V x)*D^2 = dist x b^2 := by
  rw [← F.distance,F.ub,F.vbH]; unfold sqDiff flatD;ring

lemma short_of {k : ℝ} (h : k * D^2 = dist x y^2) (hk : dist x y ≤ t) :
    k ≤ 0.58^2 := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos F.pos)
  rw [← mul_pow,h]
  exact sq_cap (hk.trans F.small_t)

lemma mid_of {k : ℝ} (h : k * D^2 = dist x y^2) (hk : dist x y = s) :
    k = R^2 := by
  apply mul_right_cancel₀ (sq_pos_of_pos F.pos).ne'
  rw [← mul_pow,h,hk,F.size_s]

lemma far_of {k : ℝ} (h : k * D^2 = dist x y^2) (hk : dist x y = D) :
    k = 1 := by
  apply mul_right_cancel₀ (sq_pos_of_pos F.pos).ne'
  rw [h,hk,one_mul]

lemma wide_of {k : ℝ} (h : k * D^2 = dist x y^2) (hx : x ∈ X) (hy : y ∈ X) :
    k ≤ 1 := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos F.pos)
  rw [h,one_mul]
  exact sq_cap (F.bound _ hx _ hy)

lemma identify (hx : x ∈ X) (hy : y ∈ X) (h : sqDiff (U x) (V x) (U y) (V y) ≤ 0.18^2) :
    x = y := by
  by_contra hn
  have hh := mul_le_mul_of_nonneg_right h (sq_nonneg D)
  rw [F.distance,← mul_pow] at hh
  exact (F.sep hx hy hn).not_ge ((sq_le_sq₀ dist_nonneg (by linarith only [F.pos])).mp hh)

end FlatPlane
end
end

section
variable {R M H i j u v : ℝ}
-- FlatBounds
section
namespace FlatShape
variable (F : FlatShape R M H)
include F

lemma pos : 0 < R := by linarith only [F.lower]
lemma balance : M^2+H^2 = 1/2+R^2/4 := by linarith only [F.width,F.metric]
lemma R₂ : 0.7512^2 ≤ R^2 ∧ R^2 ≤ 0.79^2 :=
  ⟨(sq_le_sq₀ (by norm_num) F.pos.le).mpr F.lower.le,
    (sq_le_sq₀ F.pos.le (by norm_num)).mpr F.upper⟩
lemma lowM : 0.2375 ≤ M := by
  apply le_of_mul_le_mul_left _ F.pos
  linarith only [F.width,F.upper,F.R₂.2]
lemma highM : M ≤ 0.2901 := by
  apply le_of_mul_le_mul_left _ F.pos
  linarith only [F.width,F.lower,F.R₂.1]
lemma lowH : 0.746 ≤ H := by
  apply (sq_le_sq₀ (by norm_num) F.high).mp
  linarith only [F.balance,F.R₂.1,(sq_le_sq₀ (by linarith only [F.lowM]) (by norm_num)).mpr F.highM]
lemma highH : H ≤ 0.775 := by
  apply (sq_le_sq₀ F.high (by norm_num)).mp
  linarith only [F.balance,F.R₂.2,(sq_le_sq₀ (by norm_num) (by linarith only [F.lowM])).mpr F.lowM]
lemma height : H ≤ R := by
  apply (sq_le_sq₀ F.high F.pos.le).mp
  linarith only [F.balance,F.width,sq_nonneg (R/2-M)]
lemma slope : 1.29-1.335*R ≤ M := by
  apply le_of_mul_le_mul_left _ F.pos
  linarith only [F.width,sq_nonneg (1.67*R-1.29)]
lemma roof : H ≤ 0.75*R+0.19 := by
  apply (sq_le_sq₀ F.high (by linarith only [F.pos])).mp
  linarith only [F.balance,(sq_le_sq₀ (by linarith only [F.upper])
    (by linarith only [F.lowM])).mpr F.slope,sq_nonneg (R-0.75),F.lower,F.upper]

lemma slope_sum :
    0.255*(R-2*M)+0.9*H < R^2+0.1636 := by
  linarith only [F.slope,F.roof,sq_nonneg (R-0.805425)]

lemma gap_side (ha : flatA R i j = R^2) (hc : flatA R (-i) j ≤ 0.58^2) :
    0.151 ≤ i ∧ R-0.61 ≤ i := by
  unfold flatA at ha hc
  constructor <;> apply le_of_mul_le_mul_left _ F.pos
  · linarith only [ha,hc,sq_nonneg (R-0.7512),F.lower]
  linarith only [ha,hc,mul_nonneg (show 0 ≤ R-0.7512 by linarith only [F.lower])
    (show 0 ≤ 0.79-R by linarith only [F.upper]),F.lower,F.upper]

lemma narrow (ha : flatA R i j = R^2) (hc : flatA R (-i) j ≤ 0.58^2)
    (hd : flatD M H i j ≤ 0.58^2) :
    (0.151 ≤ i ∧ i ≤ 0.255) ∧ (0.45 ≤ j ∧ j ≤ 0.55) := by
  have h := (F.gap_side ha hc).1
  unfold flatA at ha hc
  unfold flatD at hd
  have ht : i + 0.7*j ≤ 0.721*R := by
    by_contra! he
    have hx : 1.221*R < i+R/2+0.7*j := by linarith only [he]
    linarith only [ha,sq_pos_of_pos F.pos,sq_nonneg (0.7*(i+R/2)-j),
      (sq_lt_sq₀ (by linarith only [F.pos]) (by linarith only [hx,F.pos])).mpr hx]
  have hj : 0.45 ≤ j := by
    by_contra! hj
    have hi : i ≤ 0.255+0.7*(0.45-j) := by linarith only [F.upper,ht]
    linarith only [F.slope_sum,ha,hd,F.balance,
      mul_le_mul_of_nonneg_left hi (show 0 ≤ R-2*M by linarith only [F.lower,F.highM]),
      mul_nonneg (show 0 ≤ 2*H-0.7*(R-2*M) by linarith only [F.lowH,F.lowM,F.upper])
        (sub_nonneg.mpr hj.le)]
  refine ⟨⟨h,by linarith only [ht,hj,F.upper]⟩,hj,(sq_le_sq₀
    (by linarith only [hj]) (by norm_num)).mp ?_⟩
  linarith only [ha,hc,F.R₂.2,(sq_le_sq₀ (by norm_num) (by linarith only [h])).mpr h]

lemma exclude_right (ha : flatA R (-i) j ≤ 0.58^2) (hd : flatD M H i j ≤ 0.58^2)
    (hb : flatD M H (-i) j = R^2) : False := by
  unfold flatA at ha
  unfold flatD at hd hb
  have h : i ≤ -0.196 := by
    apply le_of_mul_le_mul_left _ (show 0 < M by linarith only [F.lowM])
    linarith only [hd,hb,F.R₂.1,F.highM]
  have h₁ : 0.16 ≤ j := by
    by_contra! k
    linarith only [hd,sq_nonneg (i+M),sq_nonneg (j-H+0.586),F.lowH,k]
  linarith only [ha,sq_nonneg (-i+R/2-0.571),sq_nonneg (j-0.16),F.lower,h,h₁]

end FlatShape
end

-- FlatRanges
section
namespace FlatShape
variable (F : FlatShape R M H)
include F

lemma span : R*(R+2*M) = 1 := by linarith only [F.width]

lemma upper_span : R+2*M ≤ 1.33121 := by
  apply le_of_mul_le_mul_left _ F.pos
  linarith only [F.span,F.lower]

lemma lower_span : 1.2658 ≤ R+2*M := by
  apply le_of_mul_le_mul_left _ F.pos
  linarith only [F.span,F.upper]

lemma secant :
    R^2 ≤ (0.7512+0.79)*R-0.7512*0.79 ∧
    (R+2*M)^2 ≤ (1.33121+1.2658)*(R+2*M)-1.33121*1.2658 ∧
    R+(0.7512*0.79)*(R+2*M) ≤ 0.7512+0.79 := by
  have h := mul_nonneg (sub_nonneg.mpr F.lower.le) (sub_nonneg.mpr F.upper)
  constructor
  · linarith only [h]
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr F.lower_span) (sub_nonneg.mpr F.upper_span)]
  apply le_of_mul_le_mul_left _ F.pos
  linarith only [F.span,h]

lemma tangent (u : ℝ) : 2*u-R ≤ u^2*(R+2*M) := by
  apply le_of_mul_le_mul_left _ F.pos
  linarith only [sq_nonneg (R-u),congrArg (fun x => u^2*x) F.span]

lemma short_pos (ha : flatA R i j = 1) (hd : flatD M H i j = R^2)
    (hc : flatA R (-i) j = (2*M)^2) :
    (0.44 ≤ i ∧ i ≤ 0.49) ∧ (0.465 ≤ j ∧ j ≤ 0.58) := by
  unfold flatA at ha hc
  unfold flatD at hd
  have h : 2*R*i+R^2+(R+2*M)^2 = 3 := by linarith only [ha,hc,F.width]
  obtain ⟨h₁,h₂,h₃⟩ := F.secant
  have hl : 0.44 ≤ i := by
    apply le_of_mul_le_mul_left _ F.pos
    linarith only [h,h₁,h₂,h₃,F.lower]
  have hu : i ≤ 0.49 := by
    apply le_of_mul_le_mul_left _ F.pos
    linarith only [h,F.upper,F.tangent 0.79,sq_nonneg (R-0.79),sq_nonneg (R+2*M-1.2658)]
  have hp : 0 < j := by
    by_contra! hj
    linarith only [hd,F.R₂.2,sq_nonneg (i+M-0.67),sq_nonneg (j-H+0.74),hl,F.lowM,hj,F.lowH]
  refine ⟨⟨hl,hu⟩,(sq_le_sq₀ (by norm_num) hp.le).mp ?_,(sq_le_sq₀ hp.le (by norm_num)).mp ?_⟩
  · have hk : i+R/2 ≤ 0.885 := by linarith only [hu,F.upper]
    linarith only [ha,(sq_le_sq₀ (by linarith only [hl,F.lower]) (by norm_num)).mpr hk]
  linarith only [ha,sq_nonneg (i+R/2-0.8156),hl,F.lower]

set_option maxHeartbeats 700000 in
lemma tall_eq (ha : flatA R i j = 1) (hd : flatD M H i j = 1) :
    4*R^2*i^2+2*R*i+R^2+(R+2*M)^2 = 4 := by
  unfold flatA at ha
  unfold flatD at hd
  have h : 2*H*j = 1/2-(R-2*M)*i := by linarith only [ha,hd,F.balance]
  have h₁ : 4*H^2+(R-2*M)^2 = 4*R^2 := by linarith only [F.metric,F.width]
  have h₂ : 4*H^2*R-(R-2*M) = 2*R := by
    linarith only [congrArg (fun x => R*x) F.metric,congrArg (fun x => (R+2*M)*x) F.span]
  have h₃ : 1/4+H^2*(R^2-4) = R^2+(R+2*M)^2-4 := by
    linarith only [congrArg (fun x => x^2) F.span,congrArg (fun x => (R^2-4)*x) F.metric]
  linarith only [congrArg (fun x => x^2) h,congrArg (fun x => i^2*x) h₁,
    congrArg (fun x => i*x) h₂,h₃,congrArg (fun x => H^2*x) ha]

lemma tall_pos (ha : flatA R i j = 1) (hd : flatD M H i j = 1)
    (hb : flatD M H (-i) j ≤ 1) :
    (0.58 ≤ i ∧ i ≤ 0.59) ∧ (0.19 ≤ j ∧ j ≤ 0.28) := by
  have he := F.tall_eq ha hd
  unfold flatA at ha
  unfold flatD at hd hb
  have hi : 0 ≤ i := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < M by linarith only [F.lowM])
    linarith only [hd,hb]
  have hl : 0.58 ≤ i := by
    by_contra! k
    obtain ⟨h₁,h₂,h₃⟩ := F.secant
    linarith only [he,h₁,h₂,h₃,F.upper,mul_lt_mul_of_pos_left k F.pos,
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ hi (by norm_num)).mpr k.le) (sq_nonneg R)]
  have hu : i ≤ 0.59 := by
    by_contra! k
    linarith only [he,F.tangent 0.75,sq_nonneg (R-0.75),sq_nonneg (R+2*M-1.33),F.lower,
      mul_lt_mul_of_pos_left k F.pos,
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by norm_num) hi).mpr k.le) (sq_nonneg R)]
  have h : 2*H*j = 1/2-(R-2*M)*i := by linarith only [ha,hd,F.balance]
  have h₀ : 0 < H := by linarith only [F.lowH]
  refine ⟨⟨hl,hu⟩,le_of_mul_le_mul_left ?_ h₀,le_of_mul_le_mul_left ?_ h₀⟩
  · linarith only [h,F.highH,mul_le_mul (show R-2*M ≤ 0.315 by linarith only [F.upper,F.lowM])
      hu hi (by norm_num)]
  linarith only [h,F.lowH,mul_le_mul (show 0.171 ≤ R-2*M by linarith only [F.lower,F.highM])
    hl (by norm_num) (by linarith only [F.lower,F.highM])]

end FlatShape
end

-- FlatMiddle
section
namespace FlatShape
variable (F : FlatShape R M H)
include F

lemma no_tall (ha : flatA R i j = R^2) (hc : flatA R (-i) j ≤ 0.58^2)
    (hd : flatD M H i j ≤ 0.58^2) (hu : 0.58 ≤ u) (hv : v ≤ 0.28) :
    R^2 < sqDiff i j (-u) v := by
  obtain ⟨⟨hi,_⟩,hj,_⟩ := F.narrow ha hc hd
  have hi' := (F.gap_side ha hc).2
  unfold sqDiff
  by_cases h : R-0.59 ≤ i
  · have hl : R-0.01 ≤ i- -u := by linarith only [hu,h]
    linarith only [(sq_le_sq₀ (by linarith only [F.lower]) (by linarith only [hi,hu])).mpr hl,
      sq_nonneg (j-v-0.17),hj,hv,F.upper]
  have hx : i+R/2 ≤ 1.5*R-0.59 := by linarith only [not_le.mp h]
  have hk : 0.5 ≤ j := by
    unfold flatA at ha
    apply (sq_le_sq₀ (by norm_num) (by linarith only [hj])).mp
    linarith only [ha,(sq_le_sq₀ (by linarith only [hi,F.lower])
      (by linarith only [F.lower])).mpr hx,F.secant.1,F.upper,F.lower]
  have hl : R-0.03 ≤ i- -u := by linarith only [hi',hu]
  linarith only [(sq_le_sq₀ (by linarith only [F.lower]) (by linarith only [hi,hu])).mpr hl,
    sq_nonneg (j-v-0.22),hk,hv,F.upper]

lemma core_u (ha : flatA R i j ≤ 0.58^2) (hd : flatD M H i j ≤ 0.58^2) :
    i ≤ 0.115 := by
  unfold flatA at ha
  unfold flatD at hd
  linarith only [ha,hd,sq_nonneg (i+R/2-0.495),sq_nonneg (j-0.32),
    sq_nonneg (i+M-0.385),sq_nonneg (j-H+0.43),F.lowH,F.slope,F.upper]

lemma core (ha : flatA R i j ≤ 0.58^2) (hc : flatA R (-i) j ≤ 0.58^2)
    (hd : flatD M H i j ≤ 0.58^2) (hb : flatD M H (-i) j ≤ 0.58^2) :
    (-0.115 ≤ i ∧ i ≤ 0.115) ∧ (0.216 ≤ j ∧ j ≤ 0.445) := by
  refine ⟨⟨neg_le.mp (F.core_u hc hb),F.core_u ha hd⟩,?_⟩
  unfold flatA at ha hc
  unfold flatD at hd hb
  constructor
  · linarith only [hd,hb,sq_nonneg i,sq_nonneg (j-H+0.53),sq_nonneg (M-0.2375),
      F.lowM,F.lowH]
  linarith only [ha,hc,F.R₂.1,sq_nonneg i,sq_nonneg (j-0.445)]

lemma center_A {L : ℝ} (ha : flatA R i j = L) (hc : flatA R (-i) j = L) :
    i = 0 ∧ j^2+R^2/4 = L := by
  unfold flatA at ha hc
  have he : i = 0 := by
    apply mul_left_cancel₀ F.pos.ne'
    linarith only [ha,hc]
  rw [he] at ha
  exact ⟨he,by linarith only [ha]⟩

lemma center_B {L : ℝ} (hb : flatD M H (-i) j = L) (hd : flatD M H i j = L) :
    i = 0 ∧ (j-H)^2+M^2 = L := by
  unfold flatD at hd hb
  have he : i = 0 := by
    apply mul_left_cancel₀ (show 0 < M by linarith only [F.lowM]).ne'
    linarith only [hd,hb]
  rw [he] at hd
  exact ⟨he,by linarith only [hd]⟩

lemma upper_axis (ha : flatA R i j = 1) (hc : flatA R (-i) j = 1)
    (hd : flatD M H i j ≤ 1) : i = 0 ∧ 0.91 ≤ j ∧ j ≤ 0.93 := by
  obtain ⟨rfl,h⟩ := F.center_A ha hc
  unfold flatD at hd
  have hj : 0 ≤ j := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < H by linarith only [F.lowH])
    linarith only [F.balance,h,hd]
  exact ⟨rfl,(sq_le_sq₀ (by norm_num) hj).mp (by linarith only [h,F.R₂.2]),
    (sq_le_sq₀ hj (by norm_num)).mp (by linarith only [h,F.R₂.1])⟩

lemma lower_axis (hb : flatD M H (-i) j = 1) (hd : flatD M H i j = 1)
    (ha : flatA R i j ≤ 1) : i = 0 ∧ -0.22 ≤ j ∧ j ≤ -0.193 := by
  obtain ⟨rfl,h⟩ := F.center_B hb hd
  unfold flatA at ha
  have hj : j ≤ H := by
    apply le_of_mul_le_mul_left _ (show 0 < H by linarith only [F.lowH])
    linarith only [F.balance,h,ha,sq_nonneg (H-0.746),F.lowH,F.R₂.2]
  have h₀ := sub_nonneg.mpr hj
  refine ⟨rfl,?_,?_⟩
  · have hh : H-j ≤ H+0.22 := by
      apply (sq_le_sq₀ h₀ (by linarith only [F.lowH])).mp
      linarith only [F.balance,h,F.lowH,F.R₂.1]
    linarith only [hh]
  have hh : H+0.193 ≤ H-j := by
    apply (sq_le_sq₀ (by linarith only [F.lowH]) h₀).mp
    linarith only [F.balance,h,F.highH,F.R₂.2]
  linarith only [hh]

end FlatShape
end
end

-- FlatCorners
section
lemma equal_triangle_x {R x y a b : ℝ} (hr : 0 < R) (ha : a^2+b^2=R^2)
    (hx : x^2+y^2=R^2) (hy : (x-a)^2+(y-b)^2=R^2) : (2*x-a)^2=3*b^2 := by
  have h : 2*b*y = R^2-2*a*x := by linarith only [ha,hx,hy]
  apply mul_left_cancel₀ (sq_pos_of_pos hr).ne'
  linarith only [congrArg (fun u => u^2) h,congrArg (fun u => b^2*u) hx,
    congrArg (fun u => x^2*u) ha,congrArg (fun u => R^2*u) ha]

variable {R M H i j u v : ℝ}
namespace FlatShape
variable (F : FlatShape R M H)
include F

lemma ac_height (ha : flatA R i j = R^2) (hc : flatA R (-i) j = R^2)
    (hd : flatD M H i j ≤ 1) : 0.65 ≤ j := by
  obtain ⟨rfl,h⟩ := F.center_A ha hc
  unfold flatD at hd
  have hj : 0 ≤ j := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < H by linarith only [F.lowH])
    linarith only [F.balance,h,hd,F.R₂.1]
  exact (sq_le_sq₀ (by norm_num) hj).mp (by linarith only [F.R₂.1,h])

lemma bd_height (hb : flatD M H (-i) j = R^2) (hd : flatD M H i j = R^2)
    (ha : flatA R i j ≤ 1) : i = 0 ∧ 0 < j ∧ j ≤ 0.06 := by
  obtain ⟨rfl,h⟩ := F.center_B hb hd
  unfold flatA at ha
  have hj : j ≤ H := by
    apply le_of_mul_le_mul_left _ (show 0 < H by linarith only [F.lowH])
    linarith only [F.balance,h,ha,sq_nonneg (H-0.746),F.lowH,F.R₂.1]
  have h₀ := sub_nonneg.mpr hj
  have h₁ : H-j < H := (sq_lt_sq₀ h₀ F.high).mp (by linarith only [F.balance,h,F.R₂.2])
  have h₂ : H-0.06 ≤ H-j := by
    apply (sq_le_sq₀ (by linarith only [F.lowH]) h₀).mp
    linarith only [F.balance,h,F.lowH,F.R₂.1]
  exact ⟨rfl,by linarith only [h₁],by linarith only [h₂]⟩

lemma ad_width (ha : flatA R i j = R^2) (hd : flatD M H i j = R^2)
    (hc : flatA R (-i) j ≤ R^2) : 0.3 ≤ i := by
  unfold flatA at ha hc
  unfold flatD at hd
  have h := equal_triangle_x F.pos (a:=R/2-M) (b:=H) (by linarith only [F.width,F.metric])
    ha (by linarith only [hd])
  have hi : 0 ≤ i := by
    apply nonneg_of_mul_nonneg_left _ F.pos
    linarith only [ha,hc]
  have hh : 1.29 ≤ 2*(i+R/2)-(R/2-M) := by
    apply (sq_le_sq₀ (by norm_num) (by linarith only [hi,F.lower,F.lowM])).mp
    linarith only [h,(sq_le_sq₀ (by norm_num) F.high).mpr F.lowH]
  linarith only [hh,F.upper,F.highM]

end FlatShape
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
variable {R M H i' j' : ℝ}
variable {U V : Pt → ℝ}
-- FlatEdges
section
lemma Top.triangle_cover (T : Top X D s) (ha : a ∈ active X D) (hb : b ∈ active X D)
    (hc : c ∈ active X D) (hab : dist a b = D) (hac : s ≤ dist a c) (hbc : s ≤ dist b c)
    (hx' : x ∈ active X D) (hxc : x ≠ c) :
    dist a x = D ∨ dist b x = D ∨ dist c x = D := by
  have hn := ne_of_length hab T.pos
  have na := dist_pos.mp (T.positive.trans_le hac)
  have nb := dist_pos.mp (T.positive.trans_le hbc)
  obtain ⟨e,he,h⟩ := dir_of_ne (T.held.general ha hb hc hn na nb)
  have h : Spin e a b c := h
  by_contra! hh
  obtain ⟨hax,hbx,hcx⟩ := hh
  have na : a ≠ x := by rintro rfl;exact hbx ((dist_comm _ _).trans hab)
  have nb : b ≠ x := by rintro rfl;exact hax hab
  have h₁ := T.short_sector ha hb hc hx' he h na nb
    (hac.trans_eq (dist_comm _ _)) (hbc.trans_eq (dist_comm _ _)) hcx
  have h₂ := T.short_sector hb hc ha hx' he h.rot nb (Ne.symm hxc)
    (T.gap.le.trans_eq hab.symm) hac hax
  have h₃ := T.short_sector hc ha hb hx' he h.rot.rot (Ne.symm hxc) na hbc
    (T.gap.le.trans_eq (hab.symm.trans (dist_comm _ _))) hbx
  exact h₂.skew (T.held.mid_spin ha hb hx' hc h₁ h₃.rot)

def quadPts (a b c d : Pt) : Finset Pt := {a,b,c,d}
def quadNew (X : Finset Pt) (D : ℝ) (a b c d : Pt) := active X D \ quadPts a b c d

lemma quad_sub : quadNew X D a b c d ⊆ active X D := sdiff_subset
lemma quad_X : quadNew X D a b c d ⊆ X := quad_sub.trans active_sub
lemma quad_rev (hx : x ∈ quadNew X D a b c d) : x ∈ quadNew X D c d a b := by
  simp only [quadNew,quadPts,mem_sdiff,mem_insert,mem_singleton] at hx ⊢
  tauto

namespace FlatFour
variable (F : FlatFour X D s t a b c d)
include F

lemma aV : a ∈ active X D := mem_pin F.ha F.hb F.ab
lemma bV : b ∈ active X D := mem_pin' F.ha F.hb F.ab
lemma cV : c ∈ active X D := F.flip.aV
lemma dV : d ∈ active X D := F.flip.bV

lemma base_sub : quadPts a b c d ⊆ active X D :=
  insert_subset F.aV (insert_subset F.bV (insert_subset F.cV (singleton_subset_iff.mpr F.dV)))

lemma base_size : (quadPts a b c d).card = 4 := by
  have h₁ := ne_of_length F.ab F.pos
  have h₂ := ne_of_length F.cd F.pos
  simp [quadPts,h₁,h₂,F.ac,F.ad,F.bc,F.bd]

lemma base_mult (r : ℝ) (hr : 0 < r) :
    distMult (quadPts a b c d) r =
    (if D=r then 1 else 0) + (if s=r then 1 else 0) +
      (if dist b d=r then 1 else 0) + (if D=r then 1 else 0) +
      (if s=r then 1 else 0) + (if s=r then 1 else 0) := by
  have hn : a ∉ ({b,c,d} : Finset Pt) := by simp [ne_of_length F.ab F.pos,F.ac,F.ad]
  have hm : b ∉ ({c,d} : Finset Pt) := by simp [F.bc,F.bd]
  have hk : c ∉ ({d} : Finset Pt) := by simp [ne_of_length F.cd F.pos]
  have h : distMult {d} r = 0 := empty_mult hr (by simp [hr.ne])
  unfold quadPts
  rw [mult_insert_sum hn hr,mult_insert_sum hm hr,mult_insert_sum hk hr,h]
  simp only [sum_insert hm,sum_insert hk,sum_singleton,F.ab,F.cd,F.main,F.left,F.right]
  omega

lemma base_D : distMult (quadPts a b c d) D = 2 := by
  rw [F.base_mult D F.pos]
  simp [F.gap.ne,(F.short.trans_lt (F.lt.trans F.gap)).ne]

lemma base_s : distMult (quadPts a b c d) s = 3 := by
  rw [F.base_mult s F.positive]
  simp [F.gap.ne',(F.short.trans_lt F.lt).ne]

lemma exclude_a (hx : x ∈ quadNew X D a b c d) : dist x a ≠ s := by
  intro h
  have k : ({c,d} : Finset Pt) ⊆ shell (active X D) a s :=
    insert_subset (mem_shell.mpr ⟨F.cV,F.main⟩)
      (singleton_subset_iff.mpr (mem_shell.mpr ⟨F.dV,F.left⟩))
  have e := eq_of_subset_of_card_le k ((F.two F.positive F.gap F.aV).trans_eq
    (card_pair (ne_of_length F.cd F.pos)).symm)
  have h' : x ∈ ({c,d} : Finset Pt) := e.symm ▸ mem_shell.mpr ⟨quad_sub hx,(dist_comm _ _).trans h⟩
  exact (mem_sdiff.mp hx).2 (mem_insert_of_mem (mem_insert_of_mem h'))

lemma cover (hx : x ∈ quadNew X D a b c d) :
    dist x a = D ∨ dist x c = D ∨ (dist x b = D ∧ dist x d = D) := by
  have h := (mem_sdiff.mp hx).2
  simp only [quadPts,mem_insert,mem_singleton,not_or] at h
  have k := F.triangle_cover F.aV F.bV F.cV F.ab F.main.ge F.right.ge (quad_sub hx) h.2.2.1
  have k' := F.triangle_cover F.cV F.dV F.aV F.cd F.flip.main.ge F.flip.right.ge (quad_sub hx) h.1
  rw [dist_comm x a,dist_comm x b,dist_comm x c,dist_comm x d]
  tauto

lemma extra_step (hx : x ∈ quadNew X D a b c d) (hxa : dist x a = D)
    (hxc : dist x c ≠ D) (hxd : dist x d ≠ D) : dist x d = s := by
  have hl := F.cap _ (quad_X hx) _ F.hc hxc
  exact (F.tight F.ha (quad_X hx) F.hd F.hc ((dist_comm _ _).trans hxa) ((dist_comm _ _).trans F.cd)
    F.left.le F.main.le (F.cap _ (quad_X hx) _ F.hd hxd)
    (F.cap_t (quad_X hx) F.hc (hl.lt_of_ne (F.flip.exclude_a (quad_rev hx))))).2.2

end FlatFour
end

-- FlatExtra
section
def flatJoin (X : Finset Pt) (D : ℝ) (a b c d : Pt) :=
  heavy (quadNew X D a b c d) (quadPts a b c d) D

def flatLeaf (X : Finset Pt) (D s : ℝ) (a b c d : Pt) :=
  (quadNew X D a b c d).filter fun x => dist x a = D ∧ dist x c ≠ D ∧ dist x d = s

lemma quad_flip : quadPts c d a b = quadPts a b c d := by
  ext x
  simp only [quadPts,mem_insert,mem_singleton]
  tauto

lemma join_flip (hx : x ∈ flatJoin X D a b c d) : x ∈ flatJoin X D c d a b :=
  mem_heavy.mpr ⟨quad_rev (heavy_sub hx),by rw [quad_flip];exact (mem_heavy.mp hx).2⟩

lemma flatLeaf_sub : flatLeaf X D s a b c d ⊆ quadNew X D a b c d := filter_subset _ _

lemma two_in_shell {r : ℝ} (ha : a ∈ C) (hb : b ∈ C) (hn : a ≠ b)
    (hxa : dist x a = r) (hxb : dist x b = r) : 2 ≤ (shell C x r).card :=
  one_lt_card.mpr ⟨a,mem_shell.mpr ⟨ha,hxa⟩,b,mem_shell.mpr ⟨hb,hxb⟩,hn⟩

namespace FlatFour
variable (F : FlatFour X D s t a b c d)
include F

lemma joins : (flatJoin X D a b c d).card ≤ 1 := by
  let E := quadNew X D a b c d
  let A := quadPts a b c d
  have h (x) (hx : x ∈ E) : 1+(if x ∈ flatJoin X D a b c d then 1 else 0) ≤
      (shell A x D).card := by
    split
    · rename_i hi
      exact (mem_heavy.mp hi).2
    apply card_pos.mpr
    rcases F.cover hx with k|k|k
    · exact ⟨a,mem_shell.mpr ⟨by simp [A,quadPts],k⟩⟩
    · exact ⟨c,mem_shell.mpr ⟨by simp [A,quadPts],k⟩⟩
    exact ⟨b,mem_shell.mpr ⟨by simp [A,quadPts],k.1⟩⟩
  have k := sum_le_sum h
  rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_one,sum_flag (show flatJoin X D a b c d ⊆ E from heavy_sub)] at k
  change E.card + _ ≤ betweenCount E A D at k
  have h₁ := split_mult F.base_sub F.pos
  rw [F.base_D,between_comm (quadPts a b c d)] at h₁
  have h₂ := F.toBad.forest.strict F.pos (show active X D ⊆ X from active_sub) ⟨a,F.aV⟩
  have h₃ := card_sdiff_add_card_eq_card F.base_sub
  rw [F.base_size] at h₃
  unfold E A quadNew at k
  omega

lemma classify (hx : x ∈ quadNew X D a b c d) :
    x ∈ flatLeaf X D s a b c d ∨ x ∈ flatLeaf X D s c d a b ∨ x ∈ flatJoin X D a b c d := by
  by_cases hxa : dist x a = D
  · by_cases hxc : dist x c = D
    · exact .inr (.inr (mem_heavy.mpr ⟨hx,
        two_in_shell (by simp [quadPts]) (by simp [quadPts]) F.ac hxa hxc⟩))
    by_cases hxd : dist x d = D
    · exact .inr (.inr (mem_heavy.mpr ⟨hx,
        two_in_shell (by simp [quadPts]) (by simp [quadPts]) F.ad hxa hxd⟩))
    exact .inl (mem_filter.mpr ⟨hx,hxa,hxc,F.extra_step hx hxa hxc hxd⟩)
  by_cases hxc : dist x c = D
  · by_cases hxb : dist x b = D
    · exact .inr (.inr (mem_heavy.mpr ⟨hx,
        two_in_shell (by simp [quadPts]) (by simp [quadPts]) F.bc.symm hxc hxb⟩))
    exact .inr (.inl (mem_filter.mpr ⟨quad_rev hx,hxc,hxa,F.flip.extra_step (quad_rev hx) hxc hxa hxb⟩))
  obtain ⟨hxb,hxd⟩ := ((F.cover hx).resolve_left hxa).resolve_left hxc
  exact .inr (.inr (mem_heavy.mpr ⟨hx,
    two_in_shell (by simp [quadPts]) (by simp [quadPts]) F.bd hxb hxd⟩))

set_option maxHeartbeats 500000 in
lemma joined_cases (hx : x ∈ flatJoin X D a b c d) :
    (dist x b = D ∧ dist x d = D) ∨ (dist x a = D ∧ dist x c = D) ∨
    (dist x a = D ∧ dist x d = D) ∨ (dist x c = D ∧ dist x b = D) := by
  obtain ⟨hx,h⟩ := mem_heavy.mp hx
  have m : ∀ y ∈ shell (quadPts a b c d) x D,
      (y=a ∧ dist x a = D) ∨ (y=b ∧ dist x b = D) ∨
      (y=c ∧ dist x c = D) ∨ (y=d ∧ dist x d = D) := by
    intro y hy
    obtain ⟨hy,hxy⟩ := mem_shell.mp hy
    simp only [quadPts,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> tauto
  obtain ⟨y,hy,z,hz,hn⟩ := one_lt_card.mp h
  have h₁ : dist x a = D → dist x b = D → False := fun k k' =>
    F.no_triangle (quad_X hx) F.ha F.hb k k' F.ab
  have h₂ : dist x c = D → dist x d = D → False := fun k k' =>
    F.no_triangle (quad_X hx) F.hc F.hd k k' F.cd
  rcases m y hy with ⟨rfl,hy'⟩|⟨rfl,hy'⟩|⟨rfl,hy'⟩|⟨rfl,hy'⟩ <;>
    rcases m z hz with ⟨rfl,hz'⟩|⟨rfl,hz'⟩|⟨rfl,hz'⟩|⟨rfl,hz'⟩
  · exact (hn rfl).elim
  · exact (h₁ hy' hz').elim
  · exact .inr <| .inl ⟨hy',hz'⟩
  · exact .inr <| .inr <| .inl ⟨hy',hz'⟩
  · exact (h₁ hz' hy').elim
  · exact (hn rfl).elim
  · exact .inr <| .inr <| .inr ⟨hz',hy'⟩
  · exact .inl ⟨hy',hz'⟩
  · exact .inr <| .inl ⟨hz',hy'⟩
  · exact .inr <| .inr <| .inr ⟨hy',hz'⟩
  · exact (hn rfl).elim
  · exact (h₂ hy' hz').elim
  · exact .inr <| .inr <| .inl ⟨hz',hy'⟩
  · exact .inl ⟨hz',hy'⟩
  · exact (h₂ hz' hy').elim
  · exact (hn rfl).elim

end FlatFour
end
end

-- FlatCells
section
abbrev Cell (i j a b c d : ℝ) := (a ≤ i ∧ i ≤ b) ∧ (c ≤ j ∧ j ≤ d)

abbrev leafCell (i j : ℝ) := Cell i j 0.44 0.49 0.465 0.58
abbrev tallCell (i j : ℝ) := Cell i j 0.58 0.59 0.19 0.28
abbrev topCell (i j : ℝ) := Cell i j 0 0 0.91 0.93
abbrev lowCell (i j : ℝ) := Cell i j 0 0 (-0.22) (-0.193)
abbrev sideCell (i j : ℝ) := Cell i j 0.151 0.255 0.45 0.55
abbrev coreCell (i j : ℝ) := Cell i j (-0.115) 0.115 0.216 0.445
abbrev pinCell (i j : ℝ) := Cell i j 0.2375 0.2901 0.746 0.775

section

variable {i j x y a b c d p q u v t : ℝ}

lemma flip_cell (h : Cell (-i) j a b c d) : Cell i j (-b) (-a) c d :=
  ⟨⟨neg_le.mp h.1.2,le_neg.mp h.1.1⟩,h.2⟩

def cellHigh (a b p q : ℝ) := (max (b-p) (q-a))^2
def cellLow (a b p q : ℝ) := (max (max (a-q) (p-b)) 0)^2

lemma cell_high_one (hi : a ≤ i ∧ i ≤ b) (hx : p ≤ x ∧ x ≤ q) :
    (i-x)^2 ≤ cellHigh a b p q := by
  rw [← sq_abs]
  have h : |i-x| ≤ max (b-p) (q-a) := by
    apply abs_le.mpr
    constructor
    · linarith only [le_max_right (b-p) (q-a),hi.1,hx.2]
    exact (sub_le_sub hi.2 hx.1).trans (le_max_left _ _)
  exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h)).mpr h

lemma cell_low_one (hi : a ≤ i ∧ i ≤ b) (hx : p ≤ x ∧ x ≤ q) :
    cellLow a b p q ≤ (i-x)^2 := by
  rw [← sq_abs]
  apply (sq_le_sq₀ (le_max_right _ _) (abs_nonneg _)).mpr
  exact max_le (max_le ((sub_le_sub hi.1 hx.2).trans (le_abs_self _))
    (by linarith only [neg_le_abs (i-x),hi.2,hx.1])) (abs_nonneg _)

lemma cell_high (hi : Cell i j a b c d) (hx : Cell x y p q u v)
    (h : cellHigh a b p q + cellHigh c d u v ≤ t) : sqDiff i j x y ≤ t :=
  (add_le_add (cell_high_one hi.1 hx.1) (cell_high_one hi.2 hx.2)).trans h

lemma cell_low (hi : Cell i j a b c d) (hx : Cell x y p q u v)
    (h : t < cellLow a b p q + cellLow c d u v) : t < sqDiff i j x y :=
  h.trans_le (add_le_add (cell_low_one hi.1 hx.1) (cell_low_one hi.2 hx.2))

end
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
variable {R M H i' j' : ℝ}
variable {U V : Pt → ℝ}

namespace FlatPlane
variable (F : FlatPlane X D s t a b c d R M H U V)
include F

lemma far_short (h : sqDiff (U x) (V x) (U y) (V y) ≤ 0.7512^2) : dist x y < s := by
  apply (sq_lt_sq₀ dist_nonneg F.positive.le).mp
  rw [← F.distance,← F.size_s,mul_pow]
  exact mul_lt_mul_of_pos_right (h.trans_lt
    ((sq_lt_sq₀ (by norm_num) F.shape.pos.le).mpr F.shape.lower)) (sq_pos_of_pos F.pos)

lemma far_long (h : 0.79^2 < sqDiff (U x) (V x) (U y) (V y)) : s < dist x y := by
  apply (sq_lt_sq₀ F.positive.le dist_nonneg).mp
  rw [← F.distance,← F.size_s,mul_pow]
  exact mul_lt_mul_of_pos_right (F.shape.R₂.2.trans_lt h) (sq_pos_of_pos F.pos)

lemma no_pair (hx : x ∈ X) (hy : y ∈ X)
    (h : 0.79^2 < sqDiff (U x) (V x) (U y) (V y))
    (k : sqDiff (U x) (V x) (U y) (V y) ≤ 0.99^2) : False := by
  have he : dist x y = D := Classical.byContradiction fun hn =>
    (F.far_long h).not_ge (F.cap _ hx _ hy hn)
  rw [F.far_of (F.distance _ _) he] at k
  norm_num at k

lemma b_box : pinCell (U b) (V b) := by
  rw [F.ub,F.vbH]
  exact ⟨⟨F.shape.lowM,F.shape.highM⟩,F.shape.lowH,F.shape.highH⟩

lemma leaf_box (hx : x ∈ flatLeaf X D s a b c d) : leafCell (U x) (V x) := by
  obtain ⟨hx,hxa,hxc,hxd⟩ := mem_filter.mp hx
  have hn : a ≠ d := F.ad
  have H' : PairedGap D s a d x c :=
    ⟨F.positive,F.gap,hn,(dist_comm _ _).trans hxa,(dist_comm _ _).trans F.cd,F.main,
      (dist_comm _ _).trans hxd,F.left.le,F.cap _ (quad_X hx) _ F.hc hxc⟩
  have h := H'.product
  rw [F.left,← F.product_eq] at h
  have k := mul_left_cancel₀ F.positive.ne' h
  refine F.shape.short_pos (F.far_of (F.distA _) hxa) (F.mid_of (F.distD _) hxd) ?_
  apply mul_right_cancel₀ (sq_pos_of_pos F.pos).ne'
  rw [F.distC,k,← F.distance,F.ub,F.ud,F.vbH,F.vdH]
  unfold sqDiff
  ring

lemma tall_box (hx : x ∈ X) (hxa : dist x a = D) (hxd : dist x d = D) :
    tallCell (U x) (V x) :=
  F.shape.tall_pos (F.far_of (F.distA _) hxa) (F.far_of (F.distD _) hxd)
    (F.wide_of (F.distB _) hx F.hb)

lemma top_box (hx : x ∈ X) (hxa : dist x a = D) (hxc : dist x c = D) :
    topCell (U x) (V x) := by
  obtain ⟨h,k⟩ := F.shape.upper_axis (F.far_of (F.distA _) hxa) (F.far_of (F.distC _) hxc)
    (F.wide_of (F.distD _) hx F.hd)
  exact ⟨⟨h.ge,h.le⟩,k⟩

lemma low_box (hx : x ∈ X) (hxb : dist x b = D) (hxd : dist x d = D) :
    lowCell (U x) (V x) := by
  obtain ⟨h,k⟩ := F.shape.lower_axis (F.far_of (F.distB _) hxb) (F.far_of (F.distD _) hxd)
    (F.wide_of (F.distA _) hx F.ha)
  exact ⟨⟨h.ge,h.le⟩,k⟩

end FlatPlane
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
variable {R M H i' j' : ℝ}
variable {U V : Pt → ℝ}
-- FlatLeaf
section
namespace FlatPlane
variable (F : FlatPlane X D s t a b c d R M H U V)
include F

lemma leaf_unique (hx : x ∈ flatLeaf X D s a b c d) (hy : y ∈ flatLeaf X D s a b c d) :
    x = y :=
  F.identify (quad_X (flatLeaf_sub hx)) (quad_X (flatLeaf_sub hy))
    (cell_high (F.leaf_box hx) (F.leaf_box hy) (by norm_num [cellHigh,max_def]))

lemma leaf_opp (hx : x ∈ flatLeaf X D s a b c d) (hy : y ∈ flatLeaf X D s c d a b) : False := by
  have k := flip_cell (F.flip.leaf_box hy)
  exact F.no_pair (quad_X (flatLeaf_sub hx)) (quad_X (flatLeaf_sub hy))
    (cell_low (F.leaf_box hx) k (by norm_num [cellLow,max_def]))
    (cell_high (F.leaf_box hx) k (by norm_num [cellHigh,max_def]))

lemma leaf_low (hx : x ∈ flatLeaf X D s a b c d) (hy : y ∈ X)
    (hyb : dist y b = D) (hyd : dist y d = D) : False := by
  have k := F.low_box hy hyb hyd
  exact F.no_pair (quad_X (flatLeaf_sub hx)) hy
    (cell_low (F.leaf_box hx) k (by norm_num [cellLow,max_def]))
    (cell_high (F.leaf_box hx) k (by norm_num [cellHigh,max_def]))

lemma leaf_s (hx : x ∈ flatLeaf X D s a b c d) (hy : y ∈ quadNew X D a b c d) :
    dist x y ≠ s := by
  rcases F.classify hy with h|h|h
  · rw [F.leaf_unique hx h,dist_self]
    exact F.positive.ne
  · exact (F.leaf_opp hx h).elim
  have k := F.leaf_box hx
  rcases F.joined_cases h with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact (F.leaf_low hx (quad_X hy) i j).elim
  · exact (F.far_short (cell_high k (F.top_box (quad_X hy) i j)
      (by norm_num [cellHigh,max_def]))).ne
  · exact (F.far_short (cell_high k (F.tall_box (quad_X hy) i j)
      (by norm_num [cellHigh,max_def]))).ne
  exact (F.far_long (cell_low k (flip_cell (F.flip.tall_box (quad_X hy) i j))
    (by norm_num [cellLow,max_def]))).ne'

lemma extras_zero : distMult (quadNew X D a b c d) s = 0 := by
  apply empty_mult F.positive
  intro x hx y hy
  rcases F.classify hx with h|h|h
  · exact F.leaf_s h hy
  · exact F.flip.leaf_s h (quad_rev hy)
  rcases F.classify hy with k|k|k
  · exact fun hh => F.leaf_s k hx ((dist_comm _ _).trans hh)
  · exact fun hh => F.flip.leaf_s k (quad_rev hx) ((dist_comm _ _).trans hh)
  rw [card_le_one.mp F.joins x h y k,dist_self]
  exact F.positive.ne

lemma joined_b (hx : x ∈ flatJoin X D a b c d) : dist x b ≠ s := by
  have h := quad_X (heavy_sub hx)
  rcases F.joined_cases hx with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact i.trans_ne F.gap.ne'
  · exact (F.far_short (cell_high (F.top_box h i j) F.b_box
      (by norm_num [cellHigh,max_def]))).ne
  · exact (F.far_short (cell_high (F.tall_box h i j) F.b_box
      (by norm_num [cellHigh,max_def]))).ne
  exact j.trans_ne F.gap.ne'

lemma if_b (hx : x ∈ quadNew X D a b c d) (h : dist x b = s) :
    x ∈ flatLeaf X D s c d a b := by
  rcases F.classify hx with k|k|k
  · exact ((F.far_short (cell_high (F.leaf_box k) F.b_box
      (by norm_num [cellHigh,max_def]))).ne h).elim
  · exact k
  exact (F.joined_b k h).elim

end FlatPlane
end

-- FlatPins
section
namespace FlatPlane
variable (F : FlatPlane X D s t a b c d R M H U V)
include F

lemma extra_link (ho : o ∈ links (quadNew X D a b c d) (quadPts a b c d) s) :
    (o.2 = b ∧ o.1 ∈ flatLeaf X D s c d a b) ∨
    (o.2 = d ∧ o.1 ∈ flatLeaf X D s a b c d) := by
  obtain ⟨hx,hy,h⟩ := mem_links.mp ho
  simp only [quadPts,mem_insert,mem_singleton] at hy
  rcases hy with k|k|k|k <;> rw [k] at h
  · exact (F.exclude_a hx h).elim
  · exact .inl ⟨k,F.if_b hx h⟩
  · exact (F.flip.exclude_a (quad_rev hx) h).elim
  exact .inr ⟨k,F.flip.if_b (quad_rev hx) h⟩

lemma pin_count : distMult (active X D) s = 3 +
    (links (quadNew X D a b c d) (quadPts a b c d) s).card := by
  rw [links_card,between_comm,split_mult F.base_sub F.positive,F.base_s]
  change 3+distMult (quadNew X D a b c d) s + _ = _
  rw [F.extras_zero,add_zero]
  rfl

lemma pin_limit : distMult (active X D) s ≤ 4 := by
  have h : (links (quadNew X D a b c d) (quadPts a b c d) s).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    rcases F.extra_link hx with ⟨i,h⟩|⟨i,h⟩ <;> rcases F.extra_link hy with ⟨j,k⟩|⟨j,k⟩
    · exact Prod.ext (F.flip.leaf_unique h k) (i.trans j.symm)
    · exact (F.leaf_opp k h).elim
    · exact (F.leaf_opp h k).elim
    exact Prod.ext (F.leaf_unique h k) (i.trans j.symm)
  rw [F.pin_count];omega

lemma pin_extra (h : 3 < distMult (active X D) s) :
    (flatLeaf X D s a b c d).Nonempty ∨ (flatLeaf X D s c d a b).Nonempty := by
  rw [F.pin_count] at h
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < (links (quadNew X D a b c d) (quadPts a b c d) s).card by omega)
  rcases F.extra_link ho with ⟨_,k⟩|⟨_,k⟩
  · exact .inr ⟨_,k⟩
  exact .inl ⟨_,k⟩

lemma core_block (h : coreCell (U x) (V x)) (hy : y ∈ quadNew X D a b c d) :
    dist x y < s := by
  rcases F.classify hy with k|k|k
  · exact F.far_short (cell_high h (F.leaf_box k) (by norm_num [cellHigh,max_def]))
  · exact F.far_short (cell_high h (flip_cell (F.flip.leaf_box k)) (by norm_num [cellHigh,max_def]))
  rcases F.joined_cases k with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact F.far_short (cell_high h (F.low_box (quad_X hy) i j) (by norm_num [cellHigh,max_def]))
  · exact F.far_short (cell_high h (F.top_box (quad_X hy) i j) (by norm_num [cellHigh,max_def]))
  · exact F.far_short (cell_high h (F.tall_box (quad_X hy) i j) (by norm_num [cellHigh,max_def]))
  exact F.far_short (cell_high h (flip_cell (F.flip.tall_box (quad_X hy) i j))
    (by norm_num [cellHigh,max_def]))

lemma has_support (hx : x ∈ rim X D s) :
    dist x a = s ∨ dist x c = s ∨ dist x b = s ∨ dist x d = s := by
  by_contra! h
  have hh := F.small_support (by linarith only [F.small_s,F.pos]) hx
  obtain ⟨y,hy,hxy⟩ := hh
  have h₀ (z : Pt) (hz : z ∈ X) (h : dist x z ≠ s) : dist x z ≤ t :=
    F.cap_t (rim_subset hx) hz ((F.rest_limit (rim_sub hx) hz).lt_of_ne h)
  have k := F.shape.core (F.short_of (F.distA _) (h₀ a F.ha h.1))
    (F.short_of (F.distC _) (h₀ c F.hc h.2.1)) (F.short_of (F.distD _) (h₀ d F.hd h.2.2.2))
    (F.short_of (F.distB _) (h₀ b F.hb h.2.2.1))
  refine (F.core_block k (mem_sdiff.mpr ⟨hy,?_⟩)).ne hxy
  simp only [quadPts,mem_insert,mem_singleton]
  rintro (rfl|rfl|rfl|rfl) <;> tauto

end FlatPlane
end

-- FlatRim
section
def flatSide (X : Finset Pt) (D s : ℝ) (a c d : Pt) :=
  (rim X D s).filter fun x => dist x a = s ∧ dist x c ≠ s ∧ dist x d ≠ s

def flatDual (X : Finset Pt) (D s : ℝ) (a c : Pt) :=
  (rim X D s).filter fun x => dist x a = s ∧ dist x c = s

lemma flatSide_sub : flatSide X D s a c d ⊆ rim X D s := filter_subset _ _
lemma flatDual_sub : flatDual X D s a c ⊆ rim X D s := filter_subset _ _

lemma Top.flatDual_unique (G : Top X D s) (ha : a ∈ X) (hb : b ∈ X) (hn : a ≠ b) :
    (flatDual X D s a b).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hxa,hxb⟩ := mem_filter.mp hx
  obtain ⟨hy,hya,hyb⟩ := mem_filter.mp hy
  exact G.long_unique G.strong_ratio ha hb (rim_subset hx) (rim_subset hy) hn hxa hxb hya hyb

lemma Third.rim_cap (G : Third X D s t) (hx : x ∈ rim X D s) (hy : y ∈ X)
    (hne : dist x y ≠ s) : dist x y ≤ t :=
  G.cap_t (rim_subset hx) hy ((G.rest_limit (rim_sub hx) hy).lt_of_ne hne)

namespace FlatPlane
variable (F : FlatPlane X D s t a b c d R M H U V)
include F

lemma rim_cap_t (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) : dist x y ≤ t :=
  F.rim_cap hx (rim_subset hy)
    (F.no_small_inner (by linarith only [F.small_s,F.pos]) (rim_sub hx) (rim_sub hy))

lemma at_b (hx : x ∈ rim X D s) (hb : dist x b = s) : dist x c = s ∨ dist x d = s := by
  by_contra! h
  exact F.shape.exclude_right (F.short_of (F.distC _) (F.rim_cap hx F.hc h.1))
    (F.short_of (F.distD _) (F.rim_cap hx F.hd h.2)) (F.mid_of (F.distB _) hb)

lemma side_box (hx : x ∈ flatSide X D s a c d) : sideCell (U x) (V x) := by
  obtain ⟨hx,ha,hc,hd⟩ := mem_filter.mp hx
  exact F.shape.narrow (F.mid_of (F.distA _) ha)
    (F.short_of (F.distC _) (F.rim_cap hx F.hc hc))
    (F.short_of (F.distD _) (F.rim_cap hx F.hd hd))

lemma side_one : (flatSide X D s a c d).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  exact F.identify (rim_subset (flatSide_sub hx)) (rim_subset (flatSide_sub hy))
    (cell_high (F.side_box hx) (F.side_box hy) (by norm_num [cellHigh,max_def]))

lemma rim_regions : rim X D s ⊆ flatSide X D s a c d ∪ flatSide X D s c a b ∪
    ((flatDual X D s a c ∪ flatDual X D s b d) ∪ (flatDual X D s a d ∪ flatDual X D s c b)) := by
  intro x hx
  have h := F.has_support hx
  have k := F.at_b hx
  have m := F.flip.at_b hx
  simp only [flatSide,flatDual,mem_filter,mem_union,hx,true_and]
  by_cases ha : dist x a = s
  · by_cases hc : dist x c = s
    · exact .inr (.inl (.inl ⟨ha,hc⟩))
    by_cases hd : dist x d = s
    · exact .inr (.inr (.inl ⟨ha,hd⟩))
    exact .inl (.inl ⟨ha,hc,hd⟩)
  by_cases hc : dist x c = s
  · by_cases hb : dist x b = s
    · exact .inr (.inr (.inr ⟨hc,hb⟩))
    exact .inl (.inr ⟨hc,ha,hb⟩)
  right;left;right
  rcases (h.resolve_left ha).resolve_left hc with hb|hd
  · exact ⟨hb,(k hb).resolve_left hc⟩
  exact ⟨(m hd).resolve_left ha,hd⟩

lemma ac_height (hx : x ∈ flatDual X D s a c) : 0.65 ≤ V x := by
  obtain ⟨hx,ha,hc⟩ := mem_filter.mp hx
  exact F.shape.ac_height (F.mid_of (F.distA _) ha) (F.mid_of (F.distC _) hc)
    (F.wide_of (F.distD _) (rim_subset hx) F.hd)

lemma bd_height (hx : x ∈ flatDual X D s b d) : U x = 0 ∧ 0 < V x ∧ V x ≤ 0.06 := by
  obtain ⟨hx,hb,hd⟩ := mem_filter.mp hx
  exact F.shape.bd_height (F.mid_of (F.distB _) hb) (F.mid_of (F.distD _) hd)
    (F.wide_of (F.distA _) (rim_subset hx) F.ha)

lemma ad_width (hx : x ∈ flatDual X D s a d) : 0.3 ≤ U x := by
  obtain ⟨hx,ha,hd⟩ := mem_filter.mp hx
  have h := sq_cap (F.rest_limit (rim_sub hx) F.hc)
  rw [← F.distC,← F.size_s,mul_pow] at h
  exact F.shape.ad_width (F.mid_of (F.distA _) ha) (F.mid_of (F.distD _) hd)
    (le_of_mul_le_mul_right h (sq_pos_of_pos F.pos))

lemma vertical (hx : x ∈ flatDual X D s a c) (hy : y ∈ flatDual X D s b d) : False := by
  have h := F.short_of (F.distance _ _) (F.rim_cap_t (flatDual_sub hx) (flatDual_sub hy))
  unfold sqDiff at h
  linarith only [h,sq_nonneg (U x-U y),F.ac_height hx,(F.bd_height hy).2.2,
    sq_nonneg (V x-V y-0.59)]

lemma horizontal (hx : x ∈ flatDual X D s a d) (hy : y ∈ flatDual X D s c b) : False := by
  have h := F.short_of (F.distance _ _) (F.rim_cap_t (flatDual_sub hx) (flatDual_sub hy))
  unfold sqDiff at h
  linarith only [h,sq_nonneg (V x-V y),F.ad_width hx,F.flip.ad_width hy,
    sq_nonneg (U x-U y-0.6)]

lemma dual_limit : ((flatDual X D s a c ∪ flatDual X D s b d) ∪
    (flatDual X D s a d ∪ flatDual X D s c b)).card ≤ 2 := by
  have h : ∀ {A B : Finset Pt}, A.card ≤ 1 → B.card ≤ 1 →
      (∀ ⦃x y⦄, x ∈ A → y ∈ B → False) → (A ∪ B).card ≤ 1 := by
    intro A B ha hb hk
    apply card_le_one.mpr
    intro x hx y hy
    rcases mem_union.mp hx with l|l <;> rcases mem_union.mp hy with k|k
    · exact card_le_one.mp ha _ l _ k
    · exact (hk l k).elim
    · exact (hk k l).elim
    exact card_le_one.mp hb _ l _ k
  exact (card_union_le _ _).trans (Nat.add_le_add
    (h (F.flatDual_unique F.ha F.hc F.ac) (F.flatDual_unique F.hb F.hd F.bd) (fun _ _ => F.vertical))
    (h (F.flatDual_unique F.ha F.hd F.ad) (F.flatDual_unique F.hc F.hb F.bc.symm) (fun _ _ => F.horizontal)))

lemma four_rim : (rim X D s).card ≤ 4 :=
  (card_le_card F.rim_regions).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add F.side_one F.flip.side_one)) F.dual_limit))

end FlatPlane
end

-- FlatLow
section
def lowPin (X : Finset Pt) (D : ℝ) (b d : Pt) :=
  ∃ y ∈ X, dist y b = D ∧ dist y d = D

lemma lowPin.flip (h : lowPin X D b d) : lowPin X D d b := by
  obtain ⟨y,hy,hb,hd⟩ := h
  exact ⟨y,hy,hd,hb⟩

lemma FlatShape.narrow_left (G : FlatShape R M H)
    (ha : flatA R i' j' = R^2)
    (hk : 0.45 ≤ j') : i' ≤ R-0.52 := by
  unfold flatA at ha
  by_contra! he
  have hi : 1.5*R-0.52 ≤ i'+R/2 := by linarith only [he]
  linarith only [ha,(sq_le_sq₀ (by linarith only [G.lower])
      (by linarith only [hi,G.lower])).mpr hi,(sq_le_sq₀ (by norm_num)
      (by linarith only [hk])).mpr hk,sq_nonneg (R-0.7512),G.lower]

namespace FlatPlane
variable (F : FlatPlane X D s t a b c d R M H U V)
include F

lemma side_new (hx : x ∈ flatSide X D s a c d) (hy : y ∈ quadNew X D a b c d)
    (hxy : dist x y = s) : lowPin X D b d := by
  have p := F.side_box hx
  have h := F.mid_of (F.distance x y) hxy
  have hi := F.mid_of (F.distA x) (mem_filter.mp hx).2.1
  rcases F.classify hy with k|k|k
  · exact ((F.far_short (cell_high p (F.leaf_box k) (by norm_num [cellHigh,max_def]))).ne hxy).elim
  · obtain ⟨⟨i,j⟩,u,v⟩ := F.flip.leaf_box k
    obtain ⟨⟨hi',_⟩,hj,hj'⟩ := p
    have hm : U x-U y ≤ R-0.03 := by
      linarith only [F.shape.narrow_left hi hj,j]
    have hv : (V x-V y)^2 ≤ 0.13^2 := by
      linarith only [mul_nonneg (show 0 ≤ 0.13-(V x-V y) by linarith only [u,hj'])
        (show 0 ≤ 0.13+(V x-V y) by linarith only [v,hj])]
    unfold sqDiff at h
    linarith only [h,hv,(sq_le_sq₀ (by linarith only [hi',i])
      (by linarith only [F.shape.lower])).mpr hm,F.shape.lower]
  rcases F.joined_cases k with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact ⟨y,quad_X hy,i,j⟩
  · exact ((F.far_short (cell_high p (F.top_box (quad_X hy) i j)
      (by norm_num [cellHigh,max_def]))).ne hxy).elim
  · exact ((F.far_short (cell_high p (F.tall_box (quad_X hy) i j)
      (by norm_num [cellHigh,max_def]))).ne hxy).elim
  have q := F.flip.tall_box (quad_X hy) i j
  obtain ⟨hx',_,hc,hd⟩ := mem_filter.mp hx
  have hh := F.shape.no_tall hi (F.short_of (F.distC _) (F.rim_cap hx' F.hc hc))
    (F.short_of (F.distD _) (F.rim_cap hx' F.hd hd)) q.1.1 q.2.2
  rw [neg_neg] at hh
  exact (hh.ne' h).elim

lemma side_heavy (hx : x ∈ flatSide X D s a c d)
    (h : 2 ≤ (shell (active X D) x s).card) : lowPin X D b d := by
  obtain ⟨y,hy,hne⟩ : ∃ y ∈ shell (active X D) x s, y ≠ a := by
    by_contra! hh
    have : (shell (active X D) x s).card ≤ 1 := card_le_one.mpr
      (fun u hu v hv => (hh u hu).trans (hh v hv).symm)
    omega
  obtain ⟨hy,hxy⟩ := mem_shell.mp hy
  refine F.side_new hx (mem_sdiff.mpr ⟨hy,?_⟩) hxy
  obtain ⟨hx,ha,hc,hd⟩ := mem_filter.mp hx
  simp only [quadPts,mem_insert,mem_singleton]
  rintro (k|rfl|rfl|rfl)
  · exact hne k
  · exact F.no_both (rim_sub hx) F.ha F.hb F.ab ha hxy
  · exact hc hxy
  exact hd hxy

lemma empty_side (h : (flatLeaf X D s a b c d).Nonempty) :
    (flatSide X D s c a b).card = 0 := by
  obtain ⟨y,hy⟩ := h
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  have k : ¬ lowPin X D b d := by
    rintro ⟨z,hz,hzb,hzd⟩
    exact F.leaf_low hy hz hzb hzd
  have hn : dist x y ≠ s := fun e => k (F.flip.side_new hx (quad_rev (flatLeaf_sub hy)) e).flip
  have ht := F.rim_cap (flatSide_sub hx) (quad_X (flatLeaf_sub hy)) hn
  exact (cell_low (flip_cell (F.flip.side_box hx)) (F.leaf_box hy)
    (show 0.58^2 < _ by norm_num [cellLow,max_def])).not_ge (F.short_of (F.distance _ _) ht)

end FlatPlane
end

-- FlatCount
section
namespace FlatPlane
variable (F : FlatPlane X D s t a b c d R M H U V)
include F

lemma needed :
    X.card+1 ≤ distMult (active X D) s + (rim X D s).card +
      (heavy (rim X D s) (active X D) s).card := by
  have h := F.many
  rw [F.split_s,F.small_rest (by linarith only [F.small_s,F.pos]),
    show centers X D s = linked (active X D) (rim X D s) s from rfl,
    ← between_restrict,between_comm] at h
  have := two_between (W:=rim X D s) (fun _ hx => F.rest_two (rim_sub hx))
  omega

lemma ledges : (rim X D s).card ≤
    (flatSide X D s a c d).card + (flatSide X D s c a b).card + 2 :=
  (card_le_card F.rim_regions).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) F.dual_limit))

lemma low : lowPin X D b d := by
  by_contra hn
  have k : heavy (rim X D s) (active X D) s ⊆
      (flatDual X D s a c ∪ flatDual X D s b d) ∪ (flatDual X D s a d ∪ flatDual X D s c b) := by
    intro x hx
    obtain ⟨hx,h⟩ := mem_heavy.mp hx
    refine (mem_union.mp (F.rim_regions hx)).resolve_left ?_
    intro h'
    rcases mem_union.mp h' with k|k
    · exact hn (F.side_heavy k h)
    exact hn (F.flip.side_heavy k h).flip
  have := (card_le_card k).trans F.dual_limit
  have := F.needed
  have := F.nine
  have := F.four_rim
  have := F.pin_limit
  have := F.ledges
  rcases F.pin_extra (by omega) with h|h
  · have := F.empty_side h
    have := F.side_one
    omega
  have := F.flip.empty_side h
  have := F.flip.side_one
  omega

lemma pin_bound : distMult (active X D) s ≤ 3 := by
  obtain ⟨y,hy,hb,hd⟩ := F.low
  by_contra! h
  rcases F.pin_extra h with ⟨x,hx⟩|⟨x,hx⟩
  · exact F.leaf_low hx hy hb hd
  exact F.flip.leaf_low hx hy hd hb

lemma small_card : X.card ≤ 10 ∧ (rim X D s).card = 4 := by
  have := F.pin_bound
  have := F.needed
  have := F.nine
  have := F.four_rim
  have := card_le_card (show heavy (rim X D s) (active X D) s ⊆ rim X D s from heavy_sub)
  omega

lemma low_contact : (flatDual X D s b d).Nonempty := by
  obtain ⟨y,hy,hb,hd⟩ := F.low
  have ha : (flatDual X D s a c).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x hx
    have hs := F.rest_limit (rim_sub (flatDual_sub hx)) hy
    have k := sq_cap hs
    rw [← F.distance,← F.size_s,mul_pow] at k
    have h := le_of_mul_le_mul_right k (sq_pos_of_pos F.pos)
    unfold sqDiff at h
    linarith only [F.ac_height hx,(F.low_box hy hb hd).2.2,h,F.shape.R₂.2,
      sq_nonneg (U x-U y),sq_nonneg (V x-V y-0.84)]
  have k : (flatDual X D s a d ∪ flatDual X D s c b).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx z hz
    rcases mem_union.mp hx with i|i <;> rcases mem_union.mp hz with j|j
    · exact card_le_one.mp (F.flatDual_unique F.ha F.hd F.ad) x i z j
    · exact (F.horizontal i j).elim
    · exact (F.horizontal j i).elim
    exact card_le_one.mp (F.flatDual_unique F.hc F.hb F.bc.symm) x i z j
  have h := (card_le_card F.rim_regions).trans (card_union_le _ _)
  have := (card_union_le (flatSide X D s a c d) (flatSide X D s c a b)).trans
    (Nat.add_le_add F.side_one F.flip.side_one)
  have := card_union_le (flatDual X D s a c ∪ flatDual X D s b d)
    (flatDual X D s a d ∪ flatDual X D s c b)
  have := card_union_le (flatDual X D s a c) (flatDual X D s b d)
  have := F.small_card
  exact card_pos.mp (by omega)

end FlatPlane
end

-- FlatEnd
section
lemma five_lengths {m : ℝ} (h₁ : m < l) (h₂ : l < r) (h₃ : r < s) (h₄ : s < D)
    (hm : m ∈ distSet X) (hl : l ∈ distSet X) (hr : r ∈ distSet X)
    (hs : s ∈ distSet X) (hd : D ∈ distSet X) : 5 ≤ (distSet X).card := by
  have h : ({m,l,r,s,D} : Finset ℝ) ⊆ distSet X :=
    insert_subset hm (insert_subset hl (insert_subset hr (insert_subset hs (singleton_subset_iff.mpr hd))))
  have k := card_le_card h
  simpa [h₁.ne,h₂.ne,h₃.ne,h₄.ne,(h₁.trans h₂).ne,((h₁.trans h₂).trans h₃).ne,
    (((h₁.trans h₂).trans h₃).trans h₄).ne,(h₂.trans h₃).ne,((h₂.trans h₃).trans h₄).ne,
    (h₃.trans h₄).ne] using k

theorem FlatPlane.impossible (F : FlatPlane X D s t a b c d R M H U V) : False := by
  obtain ⟨y,hy,hb,hd⟩ := F.low
  obtain ⟨x,hx⟩ := F.low_contact
  obtain ⟨h₀,h₁,h₂⟩ := F.bd_height hx
  obtain ⟨h₃,h₄,h₅⟩ := F.shape.lower_axis (F.far_of (F.distB _) hb) (F.far_of (F.distD _) hd)
    (F.wide_of (F.distA _) hy F.ha)
  have hh : sqDiff (U x) (V x) (U y) (V y) ≤ 0.08 := by
    rw [h₀,h₃]
    unfold sqDiff
    linarith only [(sq_le_sq₀ (by linarith only [h₁,h₅]) (by norm_num)).mpr
      (show V x-V y ≤ 0.28 by linarith only [h₂,h₄])]
  have hk : 0.08 < flatA R (U y) (V y) ∧ flatA R (U y) (V y) < 0.22 := by
    rw [h₃]
    unfold flatA
    have hv : (V y)^2 ≤ 0.22^2 := by
      linarith only [(sq_le_sq₀ (by linarith only [h₅]) (by norm_num)).mpr
        (show -V y ≤ 0.22 by linarith only [h₄])]
    constructor <;> linarith only [hv,F.shape.R₂.1,F.shape.R₂.2,sq_nonneg (V y)]
  have hj : 0.22 < sqDiff (U b) (V b) (U d) (V d) := by
    rw [F.ub,F.ud,F.vbH,F.vdH]
    unfold sqDiff
    linarith only [F.shape.lowM,sq_nonneg (M-0.2375)]
  have hi : dist x y < dist y a := by
    apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    rw [← F.distance,← F.distA]
    exact mul_lt_mul_of_pos_right (hh.trans_lt hk.1) (sq_pos_of_pos F.pos)
  have ho : dist y a < dist b d := by
    apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    rw [← F.distA,← F.distance]
    exact mul_lt_mul_of_pos_right (hk.2.trans hj) (sq_pos_of_pos F.pos)
  have hxy : x ≠ y := by rintro rfl;linarith only [h₁,h₅]
  have hya := dist_pos.mp (dist_nonneg.trans_lt hi)
  have hs : s ∈ distSet X := F.main ▸ realize F.ha F.hc F.ac
  have := five_lengths hi ho (F.short.trans_lt F.lt) F.gap
    (realize (rim_subset (flatDual_sub hx)) hy hxy) (realize hy F.ha hya)
    (realize F.hb F.hd F.bd) hs F.mem
  have := F.palette
  have := F.small_card
  omega

theorem HighThird.t_floor (G : HighThird X D s t) : 0.58*D < t := by
  by_contra! h
  obtain ⟨_,_,_,_,F⟩ := (show ShortThird X D s t from ⟨G,h⟩).form
  obtain ⟨_,_,_,_,_,H⟩ := F.plane
  exact H.impossible

theorem HighThird.weak_min (G : HighThird X D s t) (N : Minimal X l) :
    s^2-t^2 ≤ Real.sqrt 3*t*l+l^2 := by
  by_contra! h
  exact Pocket.impossible (X:=X) (D:=D) (s:=s) (t:=t) (l:=l) ⟨G,N,h,.inl G.t_floor.le⟩
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- PinSquare
section
namespace Loose
variable (F : Loose X D s a b c d)
include F

lemma aV : a ∈ active X D := mem_pin F.ha F.hb F.ab

lemma bV : b ∈ active X D := mem_pin' F.ha F.hb F.ab

lemma cV : c ∈ active X D := mem_pin F.hc F.hd F.cd

lemma dV : d ∈ active X D := mem_pin' F.hc F.hd F.cd

lemma base_sub : quadPts a b c d ⊆ active X D :=
  insert_subset F.aV (insert_subset F.bV (insert_subset F.cV (singleton_subset_iff.mpr F.dV)))

lemma base_size : (quadPts a b c d).card = 4 := by
  have h₁ := ne_of_length F.ab F.pos
  have h₂ := ne_of_length F.cd F.pos
  simp [quadPts,h₁,h₂,F.ac,F.ad,F.bc,F.bd]

lemma all_four (h : (active X D).card ≤ 4) : active X D = quadPts a b c d :=
  (eq_of_subset_of_card_le F.base_sub (h.trans_eq F.base_size.symm)).symm

lemma base_mult (r : ℝ) (hr : 0 < r) :
    distMult (quadPts a b c d) r =
    (if D=r then 2 else 0) + (if dist a c=r then 1 else 0) +
      (if dist a d=r then 1 else 0) + (if dist b c=r then 1 else 0) +
      (if dist b d=r then 1 else 0) := by
  have hn : a ∉ ({b,c,d} : Finset Pt) := by simp [ne_of_length F.ab F.pos,F.ac,F.ad]
  have hm : b ∉ ({c,d} : Finset Pt) := by simp [F.bc,F.bd]
  have hk : c ∉ ({d} : Finset Pt) := by simp [ne_of_length F.cd F.pos]
  have h : distMult {d} r = 0 := empty_mult hr (by simp [hr.ne])
  unfold quadPts
  rw [mult_insert_sum hn hr,mult_insert_sum hm hr,mult_insert_sum hk hr,h]
  simp only [sum_insert hm,sum_insert hk,sum_singleton,F.ab,F.cd]
  by_cases he : D=r <;> simp only [he,↓reduceIte] <;> omega

lemma one_short :
    dist a c < s ∨ dist a d < s ∨ dist b c < s ∨ dist b d < s := by
  by_contra! h
  have he := rhombus (D:=s) (ne_of_length F.ab F.pos) (ne_of_length F.cd F.pos)
    (F.ac_le.antisymm h.1) (F.ad_le.antisymm h.2.1)
    (F.bc_le.antisymm h.2.2.1) (F.bd_le.antisymm h.2.2.2)
  rw [F.ab,F.cd] at he
  linarith only [he,F.strong_ratio]

lemma three_s (h : (active X D).card ≤ 4) : distMult (active X D) s ≤ 3 := by
  rw [F.all_four h,F.base_mult s F.positive,if_neg F.gap.ne']
  have he (r : ℝ) : (if r=s then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
  have := he (dist a c)
  have := he (dist a d)
  have := he (dist b c)
  have := he (dist b d)
  rcases F.one_short with h|h|h|h <;> rw [if_neg h.ne] <;> omega

end Loose

lemma Top.four_dry (T : Top X D s) (hv : (active X D).card ≤ 4) (h : Dry X D s) :
    distMult (active X D) s = 3 ∧ (centers X D s).card = 4 ∧
    (rim X D s).card + 6 = X.card ∧ (corners X D s).card = 4 := by
  obtain ⟨a,b,c,d,L⟩ := T.loose
  have := L.three_s hv
  have := (card_le_card (show centers X D s ⊆ active X D from centers_sub)).trans hv
  have := T.nine
  have := T.no_inner_budget h
  have := T.rim_altman h
  have := T.smaller_card
  have := T.palette
  have hh := T.rim_degree h
  rw [between_comm] at hh
  have hcap (x) (hx : x ∈ rim X D s) : (shell (centers X D s) x s).card ≤ 2 :=
    (card_le_card (shell_mono centers_sub)).trans (T.rest_two (rim_sub hx))
  have hn : 11 ≤ X.card := by
    by_contra! hn
    have := T.four_colors
    have := bound_between hcap
    obtain ⟨_,H⟩ := T.third_top
    obtain ⟨_,Q⟩ := H.quartet (by omega)
    have hk := Q.few_contacts h (by omega)
    rw [between_comm] at hk
    omega
  have h' : betweenCount (rim X D s) (centers X D s) s ≤
      (rim X D s).card + (corners X D s).card := two_between hcap
  have := T.corner_count
  have := T.inner_six h (by omega)
  omega
end

-- TrioPins
section
structure TrioPins (X : Finset Pt) (D s : ℝ) (a b c d : Pt) : Prop extends Loose X D s a b c d where
  main : dist a c = s
  left : dist a d = s
  right : dist b c = s
  short : dist b d < s

lemma Loose.sorted (F : Loose X D s a b c d) :
    ∃ a b c d, Loose X D s a b c d ∧ dist b d < s := by
  rcases F.one_short with h|h|h|h
  · exact ⟨b,a,d,c,⟨F.toTop,⟨F.hb,F.ha,F.hd,F.hc,(dist_comm _ _).trans F.ab,
      (dist_comm _ _).trans F.cd,F.bd,F.bc,F.ad,F.ac⟩,F.bd_le,F.bc_le,F.ad_le,F.ac_le⟩,h⟩
  · exact ⟨b,a,c,d,⟨F.toTop,⟨F.hb,F.ha,F.hc,F.hd,(dist_comm _ _).trans F.ab,
      F.cd,F.bc,F.bd,F.ac,F.ad⟩,F.bc_le,F.bd_le,F.ac_le,F.ad_le⟩,h⟩
  · exact ⟨a,b,d,c,⟨F.toTop,⟨F.ha,F.hb,F.hd,F.hc,F.ab,
      (dist_comm _ _).trans F.cd,F.ad,F.ac,F.bd,F.bc⟩,F.ad_le,F.ac_le,F.bd_le,F.bc_le⟩,h⟩
  exact ⟨a,b,c,d,F,h⟩

lemma Top.trio (G : Top X D s) (h : (active X D).card ≤ 4) (k : Dry X D s) :
    ∃ a b c d, TrioPins X D s a b c d := by
  obtain ⟨_,_,_,_,L⟩ := G.loose
  obtain ⟨a,b,c,d,F,hbd⟩ := L.sorted
  have hm := (G.four_dry h k).1
  rw [F.all_four h,F.base_mult s F.positive,if_neg G.gap.ne',if_neg hbd.ne] at hm
  split_ifs at hm <;> first | omega | exact ⟨a,b,c,d,F,by assumption,by assumption,by assumption,hbd⟩

namespace TrioPins
variable (F : TrioPins X D s a b c d)
include F

lemma gap_pair : PairedGap D s a c b d :=
  ⟨F.positive,F.gap,F.ac,F.ab,F.cd,F.left,(dist_comm _ _).trans F.right,F.main.le,
    F.short.le⟩

lemma flip : TrioPins X D s c d a b :=
  ⟨⟨F.toTop,⟨F.hc,F.hd,F.ha,F.hb,F.cd,F.ab,F.ac.symm,F.bc.symm,F.ad.symm,F.bd.symm⟩,
    (dist_comm _ _).trans_le F.ac_le,(dist_comm _ _).trans_le F.bc_le,
    (dist_comm _ _).trans_le F.ad_le,(dist_comm _ _).trans_le F.bd_le⟩,
    (dist_comm _ _).trans F.main,(dist_comm _ _).trans F.right,(dist_comm _ _).trans F.left,
    (dist_comm _ _).trans_lt F.short⟩

lemma contacts (hv : (active X D).card ≤ 4) (hx : x ∈ corners X D s) :
    dist x a = s ∨ dist x b = s := by
  by_contra! h
  obtain ⟨u,hu,v,hv',hne⟩ := one_lt_card.mp (show 1 < (shell (centers X D s) x s).card
    from (mem_heavy.mp hx).2)
  have m (z) (hz : z ∈ shell (centers X D s) x s) : z = c ∨ z = d := by
    have hh := centers_sub (shell_sub hz)
    rw [F.all_four hv] at hh
    simp only [quadPts,mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl|k
    · exact (h.1 (mem_shell.mp hz).2).elim
    · exact (h.2 (mem_shell.mp hz).2).elim
    exact k
  have k := F.no_both (rim_sub (corner_sub hx)) F.hc F.hd F.cd
  have m₁ := (mem_shell.mp hu).2
  have m₂ := (mem_shell.mp hv').2
  rcases m _ hu with rfl|rfl <;> rcases m _ hv' with rfl|rfl <;> first
    | exact hne rfl
    | exact k m₁ m₂
    | exact k m₂ m₁

end TrioPins
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
variable {g H M K i' j' : ℝ} {U V : Pt → ℝ}
-- TrioPlane
section
structure TrioShape (g H M K : ℝ) : Prop where
  root : g^2 = 3/4
  high : 0 ≤ H
  thin : 0 < M
  lower : M < 1/2
  expr : H^2+(1/2-M)^2=1
  comp : K^2+M^2=1
  gp : 0 ≤ g
  kp : 0 ≤ K

structure TrioPlane (X : Finset Pt) (D s : ℝ) (a b c d : Pt)
    (g H M K : ℝ) (U V : Pt → ℝ) : Prop extends TrioPins X D s a b c d where
  shape : TrioShape g H M K
  distance : ∀ x y, sqDiff (U x) (V x) (U y) (V y) * s^2 = dist x y^2
  ua : U a = -(1/2)
  uc : U c = 1/2
  ub : U b = M
  ud : U d = -M
  va0 : V a = 0
  vc0 : V c = 0
  vbH : V b = H
  vdH : V d = H

lemma TrioPins.plane (F : TrioPins X D s a b c d) :
    ∃ g H M K U V, TrioPlane X D s a b c d g H M K U V := by
  obtain ⟨T,ht⟩ := positive_axis F.ac b
  obtain ⟨hu,h₁,h₂,_,hu',h₃,_⟩ := F.gap_pair.coordinates T
  rw [F.main] at h₃
  have hp := F.positive
  have hm := div_pos hu hp
  have hn : T.u b/s < 1/2 := (div_lt_iff₀ hp).mpr (by linarith only [hu',F.short])
  refine ⟨√(3/4),T.v b/s,T.u b/s,√(1-(T.u b/s)^2),fun x => T.u x/s,fun x => T.v x/s,F,
    ⟨sq_sqrt (by norm_num),div_nonneg ht hp.le,hm,hn,?_,?_,sqrt_nonneg _,sqrt_nonneg _⟩,
    ?_,?_,?_,rfl,?_,?_,?_,rfl,?_⟩
  · field_simp
    linarith only [h₃]
  · rw [sq_sqrt (by nlinarith only [hm,hn])]
    ring
  · intro x y
    rw [T.metric]
    dsimp [sqDiff]
    field_simp
  · rw [T.left,F.main];field_simp
  · rw [T.right,F.main];field_simp
  · rw [h₁,neg_div]
  · rw [T.start,zero_div]
  · rw [T.finish,zero_div]
  · rw [h₂]

namespace TrioPlane
variable (F : TrioPlane X D s a b c d g H M K U V)
include F

lemma flip : TrioPlane X D s c d a b g H M K (fun x => -U x) V :=
  ⟨F.toTrioPins.flip,F.shape,fun x y => by rw [← F.distance];unfold sqDiff;ring,
    by rw [F.uc],by rw [F.ua,neg_neg],by rw [F.ud,neg_neg],by rw [F.ub],
    F.vc0,F.va0,F.vdH,F.vbH⟩

lemma distA (x : Pt) : flatA 1 (U x) (V x)*s^2 = dist x a^2 := by
  rw [← F.distance,F.ua,F.va0]; unfold sqDiff flatA;ring

lemma distC (x : Pt) : flatA 1 (-U x) (V x)*s^2 = dist x c^2 := by
  rw [← F.distance,F.uc,F.vc0]; unfold sqDiff flatA;ring

lemma distD (x : Pt) : flatD M H (U x) (V x)*s^2 = dist x d^2 := by
  rw [← F.distance,F.ud,F.vdH]; unfold sqDiff flatD;ring

lemma distB (x : Pt) : flatD M H (-U x) (V x)*s^2 = dist x b^2 := by
  rw [← F.distance,F.ub,F.vbH]; unfold sqDiff flatD;ring

lemma mid_of {k : ℝ} (h : k * s^2 = dist x y^2) (hk : dist x y = s) :
    k = 1 := by
  apply mul_right_cancel₀ (sq_pos_of_pos F.positive).ne'
  rw [h,hk,one_mul]

lemma near_of {k : ℝ} (h : k * s^2 = dist x y^2) (hx : x ∈ rim X D s) (hy : y ∈ X) :
    k ≤ 1 := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos F.positive)
  rw [h,one_mul]
  exact sq_cap (F.rest_limit (rim_sub hx) hy)

end TrioPlane
end

-- TrioShape
section
namespace TrioShape
variable (F : TrioShape g H M K)
include F

lemma g_bounds : 0.86 < g ∧ g < 0.87 := by
  constructor <;> nlinarith only [F.root,F.gp]

lemma height : g < H ∧ H < 1 := by
  have h := F.thin
  have k := F.lower
  exact ⟨(sq_lt_sq₀ F.gp F.high).mp (by nlinarith only [F.root,F.expr,h,k]),
    (sq_lt_sq₀ F.high (by norm_num)).mp (by linarith only [F.expr,sq_pos_of_pos (sub_pos.mpr k)])⟩

lemma depth : g < K ∧ K < 1 := by
  have h := F.thin
  have k := F.lower
  exact ⟨(sq_lt_sq₀ F.gp F.kp).mp (by nlinarith only [F.root,F.comp,h,k]),
    (sq_lt_sq₀ F.kp (by norm_num)).mp (by linarith only [F.comp,sq_pos_of_pos h])⟩

lemma orth : 0 < g+K-H := by linarith only [F.g_bounds.1,F.height.2,F.depth.1]

lemma long : g+K-H < 2*g*H-1/2-M := by
  let i := g+2*(1-g)*M
  let j := 1-2*(1-g)*M
  have hi : g < i ∧ i < 1 := by
    unfold i
    constructor <;> nlinarith only [F.g_bounds.2,F.thin,F.lower]
  have hj : g < j := by unfold j; nlinarith only [F.g_bounds.2,F.lower]
  have ha : 0 < H^2-i^2 := by
    have hk := mul_pos (sub_pos.mpr (show g < 1 from by linarith only [F.g_bounds.2]))
      (mul_pos F.thin (sub_pos.mpr F.lower))
    unfold i
    linarith only [F.expr,F.root,hk,congrArg (fun v => v*M) F.root,
      congrArg (fun v => v*M^2) F.root]
  have hb : i < H := (sq_lt_sq₀ (F.gp.trans hi.1.le) F.high).mp (by linarith only [ha])
  have hh : H^2-i^2 = K^2-j^2 := by
    unfold i j
    linarith only [F.comp,F.expr,F.root,congrArg (fun v => v*M) F.root]
  have hkj : j < K := (sq_lt_sq₀ (F.gp.trans hj.le) F.kp).mp (by linarith only [ha,hh])
  have h₁ := mul_lt_mul_of_pos_right (show H+i < 2 by linarith only [F.height.2,hi.2])
    (sub_pos.mpr hb)
  have h₂ := mul_lt_mul_of_pos_right (show 1 < K+j by linarith only [F.depth.1,F.g_bounds.1,hj])
    (sub_pos.mpr hkj)
  have h₃ := mul_lt_mul_of_pos_right (show 2 < 1+2*g by linarith only [F.g_bounds.1]) (sub_pos.mpr hb)
  have h₄ : K-j < (1+2*g)*(H-i) := by linarith only [h₁,h₂,hh,h₃]
  unfold i j at h₄
  linarith only [h₄,F.root,congrArg (fun v => v*M) F.root]

end TrioShape
end

-- TrioLegs
section
def trioX (g H M : ℝ) := g*H-1/4-M/2
def trioY (g H M : ℝ) := H/2-g/2+g*M

namespace TrioShape
variable (F : TrioShape g H M K)
include F

lemma posX : 0 < trioX g H M := by unfold trioX;linarith only [F.orth,F.long]

lemma nearer :
    (trioY g H M - (H-K))^2 < (trioY g H M - g)^2 := by
  have hn : 0 < 1-M := by linarith only [F.lower]
  have h : K < 2*g*(1-M) := by
    apply (sq_lt_sq₀ F.kp (mul_nonneg (by linarith only [F.gp]) hn.le)).mp
    rw [mul_pow,mul_pow,F.root]
    linarith only [F.comp,mul_pos hn (sub_pos.mpr F.lower)]
  unfold trioY
  linarith only [mul_pos F.orth (sub_pos.mpr h)]

lemma side : (trioX g H M)^2 + (trioY g H M - g)^2 < (g+K-H)^2 := by
  have hh : (trioX g H M)^2 + (trioY g H M - g)^2 = 2+1/2-M-2*g*H := by
    unfold trioX trioY
    linarith only [F.expr,F.root,congrArg (fun v => v*H^2) F.root,
      congrArg (fun v => v*M) F.root,congrArg (fun v => v*M^2) F.root]
  have h := mul_pos (sub_pos.mpr F.height.1) (show 0 < H+g-K by
    linarith only [F.height.1,F.g_bounds.1,F.depth.2])
  linarith only [F.comp,F.root,F.expr,hh,h]

lemma both (ha : flatA 1 i' j' = 1) (hd : flatD M H i' j' = 1)
    (hc : flatA 1 (-i') j' ≤ 1) : i' = trioX g H M ∧ j' = trioY g H M := by
  unfold flatA at ha hc
  unfold flatD at hd
  have hi : 0 ≤ i' := by linarith only [ha,hc]
  have he := equal_triangle_x (R:=1) (by norm_num) (x:=i'+1/2) (y:=j') (a:=1/2-M) (b:=H)
    (by linarith only [F.expr]) (by linarith only [ha]) (by linarith only [hd])
  have hx : 2*(i'+1/2)-(1/2-M) = 2*g*H := by
    apply (sq_eq_sq₀ (by linarith only [F.thin,hi]) (mul_nonneg (by linarith only [F.gp]) F.high)).mp
    rw [mul_pow,mul_pow,F.root]
    linarith only [he]
  refine ⟨by unfold trioX;linarith only [hx],?_⟩
  apply mul_left_cancel₀ (F.gp.trans_lt F.height.1).ne'
  unfold trioY
  linarith only [hx,congrArg (fun u => u*M) hx,ha,hd,F.expr]

end TrioShape
namespace TrioPlane
variable (F : TrioPlane X D s a b c d g H M K U V)
include F

lemma top_point (hx : x ∈ flatDual X D s a c) : U x = 0 ∧ V x = g := by
  obtain ⟨hw,ha,hc⟩ := mem_filter.mp hx
  have h₁ := F.mid_of (F.distA _) ha
  have h₂ := F.mid_of (F.distC _) hc
  have h₃ := F.near_of (F.distD _) hw F.hd
  unfold flatA at h₁ h₂
  unfold flatD at h₃
  have hu : U x = 0 := by linarith only [h₁,h₂]
  rw [hu] at h₁ h₃
  have k : 0 < H*V x := by linarith only [h₁,h₃,F.shape.expr,F.shape.thin]
  have hv := pos_of_mul_pos_right k F.shape.high
  exact ⟨hu,(sq_eq_sq₀ hv.le F.shape.gp).mp (by linarith only [h₁,F.shape.root])⟩

lemma bottom_point (hx : x ∈ flatDual X D s b d) : U x = 0 ∧ V x = H-K := by
  obtain ⟨hw,hb,hd⟩ := mem_filter.mp hx
  have h₁ := F.mid_of (F.distB _) hb
  have h₂ := F.mid_of (F.distD _) hd
  have h₃ := F.near_of (F.distA _) hw F.ha
  unfold flatD at h₁ h₂
  unfold flatA at h₃
  have hu : U x = 0 := by
    apply mul_left_cancel₀ F.shape.thin.ne'
    linarith only [h₁,h₂]
  rw [hu] at h₂ h₃
  have h : H - V x = K := by
    apply (sq_eq_sq₀ (sub_nonneg.mpr ?_) F.shape.kp).mp
    · linarith only [h₂,F.shape.comp]
    exact le_trans (le_of_sq_le_sq (by linarith only [h₃,F.shape.root]) F.shape.gp) F.shape.height.1.le
  exact ⟨hu,by linarith only [h]⟩

lemma side_point (hx : x ∈ flatDual X D s a d) : U x = trioX g H M ∧ V x = trioY g H M := by
  obtain ⟨hw,ha,hd⟩ := mem_filter.mp hx
  exact F.shape.both (F.mid_of (F.distA _) ha) (F.mid_of (F.distD _) hd) (F.near_of (F.distC _) hw F.hc)

end TrioPlane
end

-- TrioSet
section
structure TrioSet (X : Finset Pt) (D s : ℝ) (x y z w : Pt) : Prop where
  hx : x ∈ corners X D s
  hy : y ∈ corners X D s
  hz : z ∈ corners X D s
  hw : w ∈ corners X D s
  cover : ∀ p ∈ corners X D s, p = x ∨ p = y ∨ p = z ∨ p = w
  pos : 0 < dist z y
  below : dist z y < dist z x
  higher : dist z x < dist x y
  top : dist x y < dist z w
  mirror : dist w y = dist z y
  mirror' : dist w x = dist z x

lemma TrioPins.pick (F : TrioPins X D s a b c d) (hv : (active X D).card ≤ 4) (h : Dry X D s) :
    ∃ x y z w, x ∈ flatDual X D s a c ∧ y ∈ flatDual X D s b d ∧ z ∈ flatDual X D s a d ∧
      w ∈ flatDual X D s c b ∧ corners X D s = ({x,y,z,w} : Finset Pt) := by
  let I := flatDual X D s a c
  let J := flatDual X D s b d
  let K := flatDual X D s a d
  let L := flatDual X D s c b
  have hI : I.card ≤ 1 := F.flatDual_unique F.ha F.hc F.ac
  have hJ : J.card ≤ 1 := F.flatDual_unique F.hb F.hd F.bd
  have hK : K.card ≤ 1 := F.flatDual_unique F.ha F.hd F.ad
  have hL : L.card ≤ 1 := F.flatDual_unique F.hc F.hb F.bc.symm
  have h' : corners X D s ⊆ (I ∪ J) ∪ (K ∪ L) := by
    intro x hx
    have hx' := corner_sub hx
    simp only [I,J,K,L,mem_union,flatDual,mem_filter,hx',true_and]
    rcases F.contacts hv hx with he|he <;> rcases F.flip.contacts hv hx with hf|hf <;> tauto
  have hm := (F.four_dry hv h).2.2.2
  have := card_union_le I J
  have := card_union_le K L
  have := card_union_le (I ∪ J) (K ∪ L)
  have := card_le_card h'
  have he := eq_of_subset_of_card_le h' (by omega)
  obtain ⟨x,hx⟩ := card_eq_one.mp (show I.card=1 by omega)
  obtain ⟨y,hy⟩ := card_eq_one.mp (show J.card=1 by omega)
  obtain ⟨z,hz⟩ := card_eq_one.mp (show K.card=1 by omega)
  obtain ⟨w,hw⟩ := card_eq_one.mp (show L.card=1 by omega)
  exact ⟨x,y,z,w,show x ∈ I by simp [hx],show y ∈ J by simp [hy],
    show z ∈ K by simp [hz],show w ∈ L by simp [hw],by ext; simp only [he,hx,hy,hz,hw,mem_union,mem_insert,mem_singleton];tauto⟩

namespace TrioPlane
variable (F : TrioPlane X D s a b c d g H M K U V)
include F

lemma points (hv : (active X D).card ≤ 4) (h : Dry X D s) :
    ∃ x y z w, TrioSet X D s x y z w := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,he⟩ := F.pick hv h
  obtain ⟨x₁,x₂⟩ := F.top_point hx
  obtain ⟨y₁,y₂⟩ := F.bottom_point hy
  obtain ⟨z₁,z₂⟩ := F.side_point hz
  obtain ⟨w₁,w₂⟩ := F.flip.side_point hw
  change -U w = _ at w₁
  have w₁' := neg_eq_iff_eq_neg.mp w₁
  have hzy : dist z y ^ 2 = (trioX g H M ^ 2 + (trioY g H M - (H-K))^2) * s^2 := by
    rw [← F.distance,z₁,z₂,y₁,y₂];unfold sqDiff;ring
  have hzx : dist z x ^ 2 = (trioX g H M ^ 2 + (trioY g H M - g)^2) * s^2 := by
    rw [← F.distance,z₁,z₂,x₁,x₂];unfold sqDiff;ring
  have hxy : dist x y ^ 2 = (g+K-H)^2 * s^2 := by
    rw [← F.distance,x₁,x₂,y₁,y₂];unfold sqDiff;ring
  have hzw : dist z w ^ 2 = (2*g*H-1/2-M)^2 * s^2 := by
    rw [← F.distance,z₁,z₂,w₁',w₂];unfold sqDiff trioX;ring
  refine ⟨x,y,z,w,by simp [he],by simp [he],by simp [he],by simp [he],
    fun p hp => by simpa only [he,mem_insert,mem_singleton] using hp,?_,?_,?_,?_,?_,?_⟩
  · apply dist_pos.mpr
    rintro rfl
    linarith only [y₁,z₁,F.shape.posX]
  · apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    rw [hzy,hzx]
    exact mul_lt_mul_of_pos_right (add_lt_add_right F.shape.nearer _) (sq_pos_of_pos F.positive)
  · apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    rw [hzx,hxy]
    exact mul_lt_mul_of_pos_right F.shape.side (sq_pos_of_pos F.positive)
  · apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    rw [hxy,hzw]
    exact mul_lt_mul_of_pos_right ((sq_lt_sq₀ F.shape.orth.le
      (F.shape.orth.trans F.shape.long).le).mpr F.shape.long) (sq_pos_of_pos F.positive)
  · apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [hzy,← F.distance,w₁',w₂,y₁,y₂];unfold sqDiff;ring
  · apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [hzx,← F.distance,w₁',w₂,x₁,x₂];unfold sqDiff;ring

end TrioPlane
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- TrioEnd
section
lemma TrioSet.lower (K : TrioSet X D s x y z w) (A : Top X D s) (h : Dry X D s) : 13 ≤ X.card := by
  have hx := corner_sub K.hx
  have hy := corner_sub K.hy
  have hz := corner_sub K.hz
  have hw := corner_sub K.hw
  exact A.four_short h ⟨z,hz,y,hy,rfl⟩ ⟨z,hz,x,hx,rfl⟩ ⟨x,hx,y,hy,rfl⟩ ⟨z,hz,w,hw,rfl⟩
    K.pos K.below K.higher K.top

lemma TrioSet.cut (K : TrioSet X D s x y z w) (A : Third X D s t)
    (h : Dry X D s) (hp : p ∈ (corners X D s).erase z) (hq : q ∈ (corners X D s).erase z) :
    dist p q < t := by
  have hz := corner_sub K.hz
  have hw := corner_sub K.hw
  have ht := A.cap_t (rim_subset hz) (rim_subset hw)
    (lt_of_le_of_ne (A.rest_limit (rim_sub hz) (rim_subset hw)) (h _ (rim_sub hz) _ (rim_sub hw)))
  have h₁ := K.top.trans_le ht
  have h₂ := K.mirror.trans_lt (K.below.trans (K.higher.trans h₁))
  have h₃ := K.mirror'.trans_lt (K.higher.trans h₁)
  have h₄ := A.tpos
  have hc (a) (ha : a ∈ (corners X D s).erase z) : a = x ∨ a = y ∨ a = w := by
    have := K.cover _ (mem_erase.mp ha).2
    have := (mem_erase.mp ha).1
    tauto
  rcases hc _ hp with rfl|rfl|rfl <;> rcases hc _ hq with rfl|rfl|rfl <;>
    first | simpa only [dist_self] using h₄ | assumption | rw [dist_comm];assumption

theorem Top.four_wet (G : Top X D s) (hv : (active X D).card ≤ 4) : ¬ Dry X D s := by
  intro h
  obtain ⟨_,_,_,_,F⟩ := G.trio hv h
  obtain ⟨_,_,_,_,_,_,P⟩ := F.plane
  obtain ⟨x,y,z,w,K⟩ := P.points hv h
  obtain ⟨t,A⟩ := G.third_top
  obtain ⟨hs,hc,hn,hd⟩ := G.four_dry hv h
  have := K.lower G h
  have := (card_le_card (shell_mono (centers_sub (s:=s)))).trans (G.rest_two (rim_sub (corner_sub K.hz)))
  have := A.cut h (by omega) (by omega) (corner_sub K.hz) fun _ hp _ hq => K.cut A h hp hq
  omega
end

-- WideRay
section
/-- A sector of at most 120 degrees with an interior ray. -/
structure WideRay (e : ℝ) (z a x b : Pt) : Prop where
  sign : e^2=1
  left : Spin e z a x
  right : Spin e z x b
  span : Spin e z a b
  angle : 0 ≤ 2*along z a b + dist z a*dist z b

namespace WideRay
variable (H : WideRay e z a x b)
include H

lemma weights :
    e*turn z a b*dist z x < e*turn z a x*dist z b + e*turn z x b*dist z a := by
  have h := spin_dot e z x a x b
  rw [along_last,along_commute z x a] at h
  apply lt_of_mul_lt_mul_right _ (dist_nonneg (x:=z) (y:=x))
  linarith only [h,mul_lt_mul_of_pos_left H.right.strict_along (show 0 < e*turn z a x from H.left),
    mul_lt_mul_of_pos_left H.left.strict_along (show 0 < e*turn z x b from H.right)]

lemma balance (u : Pt) :
    e*turn z a x*dist z b*rayProj z u b + e*turn z x b*dist z a*rayProj z u a =
      e*turn z a b*dist z x*rayProj z u x := by
  rw [mul_assoc _ (dist z b),mul_assoc _ (dist z a),mul_assoc _ (dist z x),
    rayProj_eq H.span.ac,rayProj_eq H.span.ab,rayProj_eq H.left.ac]
  exact spin_dot e z u a x b

lemma weights_sq :
    (e*turn z a x*dist z b + e*turn z x b*dist z a)^2 ≤ 4*(e*turn z a b*dist z x)^2 := by
  have h₁ := spin_dot e z a a x b
  have h₂ := spin_dot e z b a x b
  have h₃ := spin_dot e z x a x b
  rw [along_last] at h₁
  rw [along_last,along_commute z b a] at h₂
  rw [along_last,along_commute z x a,along_commute z x b] at h₃
  have hp := mul_nonneg (mul_nonneg (le_of_lt H.left) (le_of_lt H.right)) H.angle
  linarith only [congrArg (fun u => u*(e*turn z x b)) h₁,
    congrArg (fun u => u*(e*turn z a x)) h₂,congrArg (fun u => u*(e*turn z a b)) h₃,
    sq_nonneg (e*turn z a x*dist z b-e*turn z x b*dist z a),hp]

lemma limit :
    e*turn z a x*dist z b + e*turn z x b*dist z a ≤ 2*(e*turn z a b*dist z x) := by
  have hu : 0 < e*turn z a b*dist z x := mul_pos H.span (dist_pos.mpr H.left.ac)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [H.weights_sq]

end WideRay

lemma Third.wide (G : Third X D s t) (hs : D^2 ≤ 3*t^2)
    (ha : a ∈ X) (hb : b ∈ X) (hza : t ≤ dist z a) (hzb : t ≤ dist z b)
    (he : e^2=1) (h₁ : Spin e z a x) (h₂ : Spin e z x b) (h₃ : Spin e z a b) :
    WideRay e z a x b := by
  refine ⟨he,h₁,h₂,h₃,?_⟩
  linarith only [along_eq z a b,hs,sq_cap (G.bound _ ha _ hb),
    (sq_le_sq₀ G.tpos.le dist_nonneg).mpr hza,(sq_le_sq₀ G.tpos.le dist_nonneg).mpr hzb,
    mul_le_mul hza hzb G.tpos.le dist_nonneg]

lemma HighThird.wide_block (G : HighThird X D s t) (H : WideRay e z a x b)
    (ha : t ≤ dist z a) (hb : t ≤ dist z b) (hx : dist z x ≤ t)
    (hz : dist z u ≤ s) (hux : dist u x = D)
    (hua : dist u a ≤ s) (hub : dist u b ≤ s) : False := by
  have h₁ := ray_above G.tpos ha hz hua
  have h₂ := ray_above G.tpos hb hz hub
  have h₃ := ray_below G.tpos H.left.ac hx (hz.trans G.gap.le) hux.ge
  have hp : 0 < e*turn z a b*dist z x := mul_pos H.span (dist_pos.mpr H.left.ac)
  have h : (e*turn z a x*dist z b + e*turn z x b*dist z a) * (dist z u^2+t^2-s^2) ≤
      e*turn z a b*dist z x * (dist z u^2+t^2-D^2) := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg (le_of_lt H.right) (dist_nonneg (x:=z) (y:=a))),
      mul_le_mul_of_nonneg_left h₂ (mul_nonneg (le_of_lt H.left) (dist_nonneg (x:=z) (y:=b))),
      mul_le_mul_of_nonneg_left h₃ hp.le,congrArg (fun v => t*v) (H.balance u)]
  have hn : dist z u^2+t^2-s^2 ≤ 0 := by
    by_contra! hh
    linarith only [h,mul_lt_mul_of_pos_right H.weights hh,
      mul_lt_mul_of_pos_left ((sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap) hp]
  have hl : D^2 + t^2 + dist z u^2 ≤ 2*s^2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h,mul_le_mul_of_nonpos_right H.limit hn]
  have hf : (2*s)^2 ≤ (D+t)^2 := (sq_le_sq₀ (by have := G.positive;positivity)
    (by have := G.pos;have := G.tpos;positivity)).mpr (by linarith only [G.height])
  linarith only [hl,hf,sq_nonneg (dist z u),sq_pos_of_pos (sub_pos.mpr (G.lt.trans G.gap))]
end

-- WideSine
section
lemma Third.turn_drop (G : Third X D s t) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = t) (hzb : dist z b = t)
    (h : along z a b < 0) (he : e^2=1) (H : Spin e z a b)
    (hs : 3*D ≤ 5*t) : 0.92*t^2 ≤ e*turn z a b := by
  have hl := along_eq z a b
  have hc := coords z a b
  rw [hza,hzb] at hl hc
  have k : -along z a b ≤ 0.39*t^2 := by
    linarith only [hl,sq_cap (G.bound _ ha _ hb),
      (sq_le_sq₀ (by have := G.pos;positivity) (by have := G.tpos; positivity)).mpr hs,
      sq_nonneg t]
  apply (sq_le_sq₀ (by positivity) (le_of_lt H)).mp
  rw [mul_pow e,he,one_mul]
  linarith only [hc,(sq_le_sq₀ (neg_nonneg.mpr h.le) (by positivity)).mpr k,
    sq_nonneg (t^2)]

lemma Third.turn_small (G : Third X D s t) (hza : dist z a = t) (hzx : dist z x = s)
    (hax : dist a x ≤ s) (he : e^2=1) (hs : 3*s ≤ 4*t) :
    0.375*(s*t) ≤ along z a x ∧ e*turn z a x ≤ 0.93*(s*t) := by
  have hl := along_eq z a x
  have hc := coords z a x
  rw [hza,hzx] at hl hc
  have h : 0.375*(s*t) ≤ along z a x := by
    linarith only [hl,sq_cap hax,mul_le_mul_of_nonneg_right hs G.tpos.le]
  have ht := G.tpos
  have hh := G.positive
  refine ⟨h,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow e,he,one_mul]
  linarith only [hc,(sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ 0.375*(s*t)).trans h)).mpr h,
    sq_nonneg (s*t)]

lemma HighThird.skew_balance (G : HighThird X D s t) (H : WideRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hza : dist z a = t) (hzb : dist z b = t)
    (hzx : dist z x = s) (hax : dist a x ≤ s) (h : along z a b < 0)
    (hs : 3*D ≤ 5*t) :
    e*turn z a x*t ≤ e*turn z a b*s + 0.04*(e*turn z x b*t) := by
  have ht := G.tpos
  have hh := G.positive
  have k := G.turn_drop ha hb hza hzb h H.sign H.span hs
  obtain ⟨l,m⟩ := G.turn_small hza hzx hax H.sign (by linarith only [G.height,hs])
  have n : 0.34*(s*t) ≤ e*turn z x b := by
    have h₁ := spin_dot e z a a x b
    rw [along_last,hza] at h₁
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
    linarith only [h₁,mul_le_mul k l (by positivity) (le_of_lt H.span),
      mul_neg_of_pos_of_neg (show 0 < e*turn z a x from H.left) h,
      mul_pos hh (pow_pos ht 3)]
  linarith only [mul_le_mul_of_nonneg_right k hh.le,mul_le_mul_of_nonneg_right m ht.le,
    mul_le_mul_of_nonneg_right n ht.le,mul_pos hh (sq_pos_of_pos ht)]
end

-- WideTangent
section
lemma WideRay.rev (H : WideRay e z a x b) : WideRay (-e) z b x a :=
  ⟨sign_neg H.sign,H.right.rev,H.left.rev,H.span.rev,by
    rw [along_commute z b a,mul_comm (dist z b)];exact H.angle⟩

lemma WideRay.lower (H : WideRay e z a x b) (hu : 0 < rayProj z u a)
    (ha : rayProj z u x ≤ rayProj z u a) (hb : rayProj z u x ≤ rayProj z u b) :
    rayProj z u x < 0 := by
  have hp := mul_pos (show 0 < e*turn z x b from H.right) (dist_pos.mpr H.span.ab)
  have hq := mul_pos (show 0 < e*turn z a x from H.left) (dist_pos.mpr H.span.ac)
  by_contra! h
  rcases h.eq_or_lt with h|h
  · have he := H.balance u
    rw [← h,mul_zero] at he
    linarith only [he,mul_pos hp hu,mul_nonneg hq.le (h.le.trans hb)]
  linarith only [H.balance u,mul_lt_mul_of_pos_right H.weights h,mul_le_mul_of_nonneg_left ha hp.le,
    mul_le_mul_of_nonneg_left hb hq.le]

lemma HighThird.obtuse_pin (G : HighThird X D s t) (H : WideRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hza : dist z a = t) (hzb : dist z b = t)
    (hzx : dist z x = s) (hax : dist a x ≤ s) (h : along z a b < 0)
    (hs : 3*D ≤ 5*t) (hzu : dist z u ≤ s) (hux : dist u x = D)
    (hua : dist u a ≤ t) (hub : dist u b ≤ s) : False := by
  have ht := G.tpos
  have h₁ := G.skew_balance H ha hb hza hzb hzx hax h hs
  have h₀ := along_eq z a b
  rw [hza,hzb] at h₀
  have hf : t < 0.8*D := by
    apply (sq_lt_sq₀ ht.le (by have := G.pos;positivity)).mp
    linarith only [h₀,h,sq_cap (G.bound _ ha _ hb),sq_nonneg D]
  have hd : 0.08*t < dist z u := by
    linarith only [dist_triangle u z x,dist_comm z u,hux,hzx,hf,G.height,ht]
  have hp := lt_trans (show 0 < 0.08*t by positivity) hd
  have h₂ := G.s_proj hzx hux hza.ge (hua.trans G.lt.le) hzu
  have h₃ := G.s_proj hzx hux hzb.ge hub hzu
  have hh : 0.04*dist z u < rayProj z u a := by
    have hl := along_eq z u a
    have hk := rayProj_eq (u:=u) H.span.ab
    rw [hza] at hl hk
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [hl,hk,sq_cap hua,mul_lt_mul_of_pos_right hd hp]
  have hn := H.lower ((show 0 < 0.04*dist z u by positivity).trans hh) h₂ h₃
  have hb' : -(dist z u) ≤ rayProj z u x := by
    apply le_of_mul_le_mul_left _ (dist_pos.mpr H.left.ac)
    rw [rayProj_eq H.left.ac]
    linarith only [along_lower z u x]
  have he := H.balance u
  rw [hza,hzb,hzx] at he
  have hc : -0.04*rayProj z u x < rayProj z u a := by linarith only [hh,hb']
  linarith only [he,mul_le_mul_of_nonpos_right h₁ hn.le,
    mul_lt_mul_of_pos_left hc (mul_pos (show 0 < e*turn z x b from H.right) ht),
    mul_le_mul_of_nonneg_left h₃ (mul_pos (show 0 < e*turn z a x from H.left) ht).le]
end

-- WetField
section
lemma Third.wet_pair (G : Third X D s t) (h : ¬ Dry X D s)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ active X D) (hab : dist a b = D) :
    dist a x ≤ t ∨ dist b x ≤ t := by
  by_contra! k
  have p (u) (hu : u ∈ X) (hux : t < dist u x) : s ≤ dist u x :=
    le_of_not_gt fun hh => hux.not_ge (G.cap_t hu (active_sub hx) hh)
  obtain ⟨y,hy,z,hz,hyz⟩ := G.has_inside h
  have L := G.rim_lens hy hz hyz
  have hk (u v) (hu : u ∈ active X D) (hv : v ∈ active X D) (huv : s ≤ dist u v) :=
    L.cut (by norm_num : (1:ℝ)^2=1) (active_sub hu) (active_sub hv) (active_ne_rest hu hy)
      (active_ne_rest hu hz) (active_ne_rest hv hy) (active_ne_rest hv hz) huv
  have va := mem_pin ha hb hab
  have vb := mem_pin' ha hb hab
  have h₁ := hk _ _ va vb (G.gap.le.trans_eq hab.symm)
  have h₂ := hk _ _ va hx (p _ ha k.1)
  have h₃ := hk _ _ vb hx (p _ hb k.2)
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rcases h₃ with h₃|h₃ <;>
    linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

lemma Third.wet_mixed (G : Third X D s t) (h : ¬ Dry X D s)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hab : dist a b = D)
    (hax : dist a x = s) : dist b x ≤ t := by
  by_cases hz : x ∈ active X D
  · exact (G.wet_pair h ha hb hz hab).resolve_left (by rw [hax];exact G.lt.not_ge)
  have hr := mem_rest.mpr ⟨hx,hz⟩
  rw [dist_comm]
  exact G.cap_t hx hb ((G.rest_limit hr hb).lt_of_ne
    (G.no_both hr ha hb hab ((dist_comm _ _).trans hax)))

lemma Third.wet_length (G : Third X D s t) (h : ¬ Dry X D s) :
    D^2 ≤ s^2+t^2 := by
  obtain ⟨a,b,c,d,F⟩ := G.loose
  have hl := four_le a b c d
  rw [F.ab,F.cd] at hl
  rcases G.wet_pair h F.ha F.hb F.cV F.ab with h₁|h₁ <;>
    rcases G.wet_pair h F.ha F.hb F.dV F.ab with h₂|h₂ <;>
      linarith only [hl,sq_cap h₁,sq_cap h₂,sq_cap F.ac_le,sq_cap F.bc_le,
        sq_cap F.ad_le,sq_cap F.bd_le]

lemma Top.wet_size (T : Top X D s) (h : ¬ Dry X D s) : 4*D < 5*s := by
  obtain ⟨_,hx,_,hy,hh⟩ := T.has_inside h
  by_contra! k
  exact T.no_small_inner (by linarith only [k]) hx hy hh

lemma HighThird.wet_scale (G : HighThird X D s t) (h : ¬ Dry X D s) :
    3*D < 5*t ∧ 3*s < 4*t := by
  constructor <;> linarith only [G.wet_size h,G.height]
end

-- FarEdge
section
lemma Bad.free_edge (G : Bad X D) (hs : A ⊆ active X D)
    (hn : A.card < components X D + distMult A D) :
    ∃ x ∈ active X D, ∃ y ∈ active X D, dist x y = D ∧
      (∀ a ∈ A, dist a x ≠ D) ∧ (∀ a ∈ A, dist a y ≠ D) := by
  let W := active X D \ A
  let L := linked W A D
  have l : L ⊆ W := linked_sub
  have hw : W.card + A.card = (active X D).card := card_sdiff_add_card_eq_card hs
  have hl : (W \ L).card + L.card = W.card := card_sdiff_add_card_eq_card l
  have hc : L.card ≤ betweenCount A W D := by
    rw [between_comm,between_restrict]
    exact links_one (fun _ h => (mem_linked.mp h).2)
  have hr (x) (hx : x ∈ W \ L) : ∀ a ∈ A, dist a x ≠ D := by
    intro a ha h
    exact (mem_sdiff.mp hx).2 (mem_linked.mpr ⟨(mem_sdiff.mp hx).1,a,ha,(dist_comm _ _).trans h⟩)
  have sub : W \ L ⊆ active X D := sdiff_subset.trans sdiff_subset
  by_contra h
  have hf : (W \ L).card ≤ betweenCount (W \ L) L D := by
    apply links_one
    intro x hx
    obtain ⟨y,hy,hxy⟩ := active_support (sub hx)
    have hy' : y ∈ W := mem_sdiff.mpr ⟨hy,fun k => hr _ hx _ k ((dist_comm _ _).trans hxy)⟩
    exact ⟨y,Classical.byContradiction (fun k => h ⟨x,sub hx,y,hy,hxy,hr _ hx,hr _ (mem_sdiff.mpr
      ⟨hy',k⟩)⟩),hxy⟩
  have hk : distMult X D = distMult A D + distMult W D + betweenCount A W D :=
    (active_eq X D).symm.trans (split_mult hs G.pos)
  rw [split_mult l G.pos,between_comm L] at hk
  have := G.component_edges
  omega

lemma Top.disjoint_base (G : Top X D s) (hj : 2 ≤ components X D)
    (B : Base (active X D) a b) :
    ∃ x y, Loose X D s a b x y := by
  have h : ({a,b} : Finset Pt) ⊆ active X D :=
    insert_subset B.left (singleton_subset_iff.mpr B.right)
  have hp : 1 ≤ distMult {a,b} D := by
    rw [mult_insert_sum (by simpa using B.ne : a ∉ ({b} : Finset Pt)) G.pos,sum_singleton,
      G.base_pin B,if_pos rfl]
    omega
  obtain ⟨x,hx,y,hy,hxy,hl,hr⟩ := G.free_edge h (by rw [card_pair B.ne];omega)
  have ax := hl a (by simp)
  have bx := hl b (by simp)
  have ay := hr a (by simp)
  have by' := hr b (by simp)
  have n (p q : Pt) (pq : dist p q ≠ D) (a : Pt) (hp : dist p a = D) : a ≠ q :=
    fun h => pq (h ▸ hp)
  have ha := active_sub B.left
  have hb := active_sub B.right
  have h₁ := G.base_pin B
  have h₂ := G.base_pin B.flip
  exact ⟨x,y,G,⟨ha,hb,active_sub hx,active_sub hy,h₁,hxy,n _ _ bx _ h₂,n _ _ by' _ h₂,
    n _ _ ax _ h₁,n _ _ ay _ h₁⟩,G.cap _ ha _ (active_sub hx) ax,G.cap _ ha _ (active_sub hy) ay,
    G.cap _ hb _ (active_sub hx) bx,G.cap _ hb _ (active_sub hy) by'⟩

lemma Top.free_side (G : Top X D s) (hj : 2 ≤ components X D)
    (B : Base (active X D) a b) (he : e^2=1) :
    ∃ x u, Loose X D s a b x u ∧ Spin e a x b := by
  obtain ⟨x,u,F⟩ := G.disjoint_base hj B
  rcases (G.lens F.ha F.hb F.ab).cut he F.hc F.hd F.ac.symm F.bc.symm F.ad.symm F.bd.symm
      F.cd.ge with h|h
  · exact ⟨u,x,⟨G,⟨F.ha,F.hb,F.hd,F.hc,F.ab,(dist_comm _ _).trans F.cd,F.ad,F.ac,F.bd,F.bc⟩,
      F.ad_le,F.ac_le,F.bd_le,F.bc_le⟩,by rw [Spin,turn_swap,mul_neg,neg_pos];exact h.2⟩
  exact ⟨x,u,F,by rw [Spin,turn_swap,mul_neg,neg_pos];exact h.1⟩
end

-- WetOrder
section
lemma HighThird.wet_side (G : HighThird X D s t) (hr : ¬ Dry X D s) (hj : 2 ≤ components X D)
    (hz : z ∈ lastLayer X D s) (B : Base (active X D) a b)
    (ha : t ≤ dist z a) (hb : t ≤ dist z b)
    (he : e^2=1) (hs : Spin e z a b) : False := by
  obtain ⟨x,u,F,h⟩ := G.free_side hj B he
  obtain ⟨h₁,h₂⟩ := G.arc_split (pin_outer B.left) (pin_outer B.right) (last_X hz) F.hc hs h
  have k := (G.wet_scale hr).1
  have kr : D^2 ≤ 3*t^2 := by
    linarith only [(sq_le_sq₀ (by have := G.pos;positivity) (by have := G.tpos;positivity)).mpr k.le,
      sq_nonneg t]
  have H := G.wide kr F.ha F.hb ha hb he h₁ h₂ hs
  have hzu := G.rest_limit (last_rest hz) F.hd
  have hua := (dist_comm _ _).trans_le F.ad_le
  have hub := (dist_comm _ _).trans_le F.bd_le
  have hux := (dist_comm _ _).trans F.cd
  have hx := G.next (last_X hz) F.hc (G.rest_limit (last_rest hz) F.hc)
    (lt_of_not_ge (fun k => G.wide_block H ha hb k hzu hux hua hub))
  rcases le_or_gt 0 (along z a b) with ht|ht
  · have M : MidRay e z a x b := ⟨he,h₁,h₂,hs,ht⟩
    have hsa := (G.s_center M F.hd F.ha hx hux ha hb hua hub hzu).1
    have hsb := (G.s_center M.rev F.hd F.hb hx hux hb ha hub hua hzu).1
    rw [dist_comm] at hsa hsb
    exact G.lt.not_ge (hsb.symm.trans_le (G.wet_mixed hr F.ha F.hb F.hd F.ab hsa))
  have hl := along_eq z a b
  rw [F.ab] at hl
  have hk {x y : Pt} (xx : x ∈ X) (yy : t ≤ dist z y)
      (hi : dist z x^2 + dist z y^2 < D^2) : dist z x ≤ t := by
    apply G.cap_t (last_X hz) xx
    apply (sq_lt_sq₀ dist_nonneg G.positive.le).mp
    linarith only [hi,G.wet_length hr,(sq_le_sq₀ G.tpos.le dist_nonneg).mpr yy]
  have haz := (hk F.ha hb (by linarith only [hl,ht])).antisymm ha
  have hbz := (hk F.hb ha (by linarith only [hl,ht])).antisymm hb
  rcases G.wet_pair hr F.ha F.hb F.dV F.ab with h|h
  · exact G.obtuse_pin H F.ha F.hb haz hbz hx F.ac_le ht k.le hzu hux
      ((dist_comm _ _).trans_le h) hub
  exact G.obtuse_pin H.rev F.hb F.ha hbz haz hx F.bc_le (by rwa [along_commute]) k.le hzu hux
    ((dist_comm _ _).trans_le h) hua

lemma HighThird.wet_ends (G : HighThird X D s t) (hr : ¬ Dry X D s) (hj : 2 ≤ components X D)
    (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hb : b ∈ X)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) : dist a b ≤ s := by
  apply G.cap _ ha _ hb
  intro hab
  have B := G.pin_base ha hb hab
  have h : 0.6*D < t := by linarith only [(G.wet_scale hr).1]
  have hn : turn z a b ≠ 0 := by
    rcases (G.rest_limit (last_rest hz) ha).eq_or_lt with h₁|h₁
    · have hm := G.wet_mixed hr ha hb (last_X hz) hab ((dist_comm _ _).trans h₁)
      rw [dist_comm] at hm
      exact G.not_turned hz ha hb hab h₁ (hm.antisymm hzb)
    have ea := (G.cap_t (last_X hz) ha h₁).antisymm hza
    rcases (G.rest_limit (last_rest hz) hb).eq_or_lt with h₂|h₂
    · rw [turn_swap,neg_ne_zero]
      exact G.not_turned hz hb ha ((dist_comm _ _).trans hab) h₂ ea
    exact cone_ne ea ((G.cap_t (last_X hz) hb h₂).antisymm hzb) B.ne
      (by linarith only [h,G.pos,hab])
  obtain ⟨_,he,hs⟩ := dir_of_ne hn
  exact G.wet_side hr hj hz B hza hzb he hs
end

-- TightPeak
section
lemma MidRay.tight_weight (H : MidRay e z a x b) :
    7*(e*turn z a x*dist z b + e*turn z x b*dist z a) ≤ 10*(e*turn z a b*dist z x) := by
  have hu : 0 < e*turn z a b*dist z x := mul_pos H.span (dist_pos.mpr H.left.ac)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [H.weights_sq,sq_nonneg (e*turn z a b*dist z x)]

lemma MidRay.tight_peak (H : MidRay e z a u b)
    (ha : rayProj z u a ≤ r) (hb : rayProj z u b ≤ r) (hr : 0 ≤ r) :
    7*dist z u ≤ 10*r := by
  have h := H.balance u
  have hp := dist_pos.mpr H.left.ac
  rw [show rayProj z u u = dist z u by
    rw [rayProj,along_last,sq,mul_div_cancel_right₀ _ hp.ne']] at h
  apply le_of_mul_le_mul_left _ (show 0 < e*turn z a b*dist z u from mul_pos H.span hp)
  linarith only [h,mul_le_mul_of_nonneg_right H.tight_weight hr,
    mul_le_mul_of_nonneg_left ha (mul_nonneg (le_of_lt H.right) (dist_nonneg (x:=z) (y:=a))),
    mul_le_mul_of_nonneg_left hb (mul_nonneg (le_of_lt H.left) (dist_nonneg (x:=z) (y:=b)))]

lemma MidRay.tight_barrier (H : MidRay e z a x b)
    (ht : 0 < t) (ha : dist z a ≤ t) (hb : dist z b ≤ t) (hx : t ≤ dist z x)
    (hu : z ≠ u) (hd : dist z u ≤ r) (h₀ : 5*dist z u < 7*t) (hr : t ≤ r)
    (hua : r ≤ dist u a) (hub : r ≤ dist u b) : r < dist u x := by
  by_contra! hn
  have h₁ := ray_below ht H.span.ab ha hd hua
  have h₂ := ray_below ht H.span.ac hb hd hub
  have h₃ := ray_above ht hx hd hn
  have hp := H.peak (le_of_mul_le_mul_left (h₁.trans h₃) (by positivity : 0 < 2*t))
    (le_of_mul_le_mul_left (h₂.trans h₃) (by positivity : 0 < 2*t)) hu
  have hf := (sq_le_sq₀ ht.le (ht.le.trans hr)).mpr hr
  have h := hp.tight_peak (r:=dist z u^2/(2*t))
    ((le_div_iff₀ (by positivity)).mpr (by linarith only [hf,h₁]))
    ((le_div_iff₀ (by positivity)).mpr (by linarith only [hf,h₂])) (by positivity)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at h
  linarith only [h,mul_lt_mul_of_pos_right h₀ (dist_pos.mpr hu)]

lemma MidRay.no_tight_peak (H : MidRay e z a u b) (ht : 0 < t) (h₀ : 5*dist z u < 7*t)
    (ha : 2*t*rayProj z u a ≤ dist z u^2)
    (hb : 2*t*rayProj z u b ≤ dist z u^2) : False := by
  have h := H.tight_peak (r:=dist z u^2/(2*t))
    ((le_div_iff₀ (by positivity)).mpr (by linarith only [ha]))
    ((le_div_iff₀ (by positivity)).mpr (by linarith only [hb])) (by positivity)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at h
  linarith only [h,mul_lt_mul_of_pos_right h₀ (dist_pos.mpr H.left.ac)]

lemma MidRay.tight_force (H : MidRay e z a x b) (ht : 0 < t) (h₀ : 5*dist z u < 7*t)
    (ha : 2*t*rayProj z u a ≤ dist z u^2 + t^2 - r^2)
    (hb : 2*t*rayProj z u b ≤ dist z u^2 + t^2 - r^2)
    (hx : t ≤ dist z x) (hu : z ≠ u) (hd : dist z u ≤ r) (hr : t ≤ r) :
    r < dist u x := by
  by_contra! hn
  have h₃ := ray_above ht hx hd hn
  have hp := H.peak (le_of_mul_le_mul_left (ha.trans h₃) (by positivity : 0 < 2*t))
    (le_of_mul_le_mul_left (hb.trans h₃) (by positivity : 0 < 2*t)) hu
  have hf := (sq_le_sq₀ ht.le (ht.le.trans hr)).mpr hr
  exact hp.no_tight_peak ht h₀ (by linarith only [ha,hf]) (by linarith only [hb,hf])

lemma HighThird.tight_t (G : HighThird X D s t) : 5*s < 7*t := by
  linarith only [G.height,G.t_floor,G.pos]

lemma HighThird.tight_ratio (G : HighThird X D s t) (hab : a ≠ b)
    (hua : dist u a = s) (hub : dist u b = s) (hza : dist z a = t) (hzb : dist z b = t)
    (hc : 0 ≤ along z a b)
    (hl : D-s ≤ dist u z) (hh : dist u z ≤ s) : 7*(D^2-s^2) < 12*(s^2-t^2) := by
  have hd := G.pos
  have hs := G.positive
  have h₀ := sub_pos.mpr G.gap
  have h₁ := rim_equation hab (dist_pos.mp (h₀.trans_le hl)) hua hub hza hzb
  have h₂ := along_eq z a b
  rw [hza,hzb] at h₂
  have h₃ : (dist u z)^2*(2*s^2-dist u z^2) ≤ (s^2-t^2)^2 := by
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂.le (sq_nonneg (dist u z)),
      mul_nonneg hc (sq_nonneg (dist u z))]
  have h₄ : (D-s)^2*(2*s^2-(D-s)^2) ≤ (s^2-t^2)^2 := by
    have hm := (sq_le_sq₀ h₀.le dist_nonneg).mpr hl
    linarith only [h₃,mul_nonneg (sub_nonneg.mpr hm)
      (show 0 ≤ 2*s^2-dist u z^2-(D-s)^2 by linarith only [hm,sq_cap hh])]
  have hq : 0 < s^2-t^2 := sub_pos.mpr ((sq_lt_sq₀ G.tpos.le hs.le).mpr G.lt)
  by_cases h : 3*D ≤ 4*s
  · have hk : (7*(D+s))^2 < 12^2*(2*s^2-(D-s)^2) := by
      linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 95*s+260*D by positivity),
        sq_pos_of_pos hd,mul_pos hd hs]
    apply (sq_lt_sq₀ (by have := (sq_lt_sq₀ hs.le hd.le).mpr G.gap; linarith) (by positivity)).mp
    linarith only [h₄,mul_lt_mul_of_pos_left hk (sq_pos_of_pos h₀)]
  have hh' : 0.93*D*(D-s) < s^2-t^2 := by
    apply (sq_lt_sq₀ (by positivity) hq.le).mp
    have hk : (0.93*D)^2 < 2*s^2-(D-s)^2 := by
      linarith only [G.strong_ratio,mul_pos hd (show 0 < s-0.70*D by
        nlinarith only [G.strong_ratio,hs,hd]),sq_pos_of_pos hd]
    linarith only [h₄,mul_lt_mul_of_pos_left hk (sq_pos_of_pos h₀)]
  have hk := lt_of_not_ge h
  linarith only [hh',(sq_lt_sq₀ (by positivity) G.tpos.le).mpr G.t_floor,
    (sq_lt_sq₀ hs.le (by positivity)).mpr (show s < 3*D/4 by linarith only [hk]),
    mul_lt_mul_of_pos_left hk hd,sq_pos_of_pos hd]
end

-- TwoSide
section
lemma WideRay.small_left (H : WideRay e z a x b) (h : along z a b < 0)
    (l : dist a x ≤ s) (ha : dist z a = s) (hx : dist z x = s) :
    e*turn z a x*dist z b ≤ e*turn z a b*dist z x := by
  have hs := (dist_pos.mpr H.span.ab).trans_eq ha
  have hd := dist_pos.mpr H.span.ac
  have he := H.angle
  have k₁ := along_eq z a x
  have k₂ := coords z a x
  have k₃ := coords z a b
  rw [ha] at he k₃
  rw [ha,hx] at k₁ k₂
  have h₁ : 0 ≤ s^2/2 := by positivity
  have h₂ : s^2/2 ≤ along z a x := by linarith only [k₁,sq_cap l]
  have h₃ : 4*turn z a x^2 ≤ 3*s^4 := by
    linarith only [k₂,(sq_le_sq₀ h₁ (h₁.trans h₂)).mpr h₂]
  have h₄ : 3*s^2*dist z b^2 ≤ 4*turn z a b^2 := by
    linarith only [k₃,(sq_le_sq₀ (neg_nonneg.mpr h.le)
      (show 0 ≤ s*dist z b/2 by positivity)).mpr (show -along z a b ≤ s*dist z b/2 by
        linarith only [he])]
  rw [hx]
  apply le_of_sq_le_sq _ (mul_pos (show 0 < e*turn z a b from H.span) hs).le
  rw [mul_pow,mul_pow,mul_pow,mul_pow,H.sign]
  linarith only [mul_le_mul_of_nonneg_right h₃ (sq_nonneg (dist z b)),
    mul_le_mul_of_nonneg_right h₄ (sq_nonneg s)]

lemma HighThird.small_center (G : HighThird X D s t) (H : WideRay e z a x b)
    (ha : a ∈ X) (hu : u ∈ X) (hza : dist z a = s) (hzx : dist z x = s)
    (hb : t ≤ dist z b) (hax : dist a x ≤ s) (hzu : dist z u ≤ s)
    (hux : dist u x = D) (hua : dist u a ≤ s) (hub : dist u b ≤ s) : False := by
  have h₀ := G.lt.le.trans_eq hza.symm
  rcases le_or_gt 0 (along z a b) with h|h
  · have M : MidRay e z a x b := ⟨H.sign,H.left,H.right,H.span,h⟩
    exact (G.s_center M hu ha hzx hux h₀ hb hua hub hzu).2.ne hza
  have hn : z ≠ u := by rintro rfl; exact G.gap.ne (hzx.symm.trans hux)
  have k := H.small_left h hax hza hzx
  have h₁ := ray_pos hn (hua.trans_eq hza.symm)
  have h₂ := G.s_proj hzx hux hb hub hzu
  have h₃ := G.s_proj hzx hux h₀ hua hzu
  have h₄ := H.lower h₁ h₃ h₂
  linarith only [H.balance u,mul_le_mul_of_nonpos_right k h₄.le,
    mul_le_mul_of_nonneg_left h₂ (mul_pos (show 0 < e*turn z a x from H.left) (dist_pos.mpr H.span.ac)).le,
    mul_pos (mul_pos (show 0 < e*turn z x b from H.right) (dist_pos.mpr H.span.ab)) h₁]

namespace HighThird
variable (G : HighThird X D s t)
include G

lemma wide_t_sq : D^2 ≤ 3*t^2 := by
  have hd := G.pos
  linarith only [(sq_lt_sq₀ (by positivity) G.tpos.le).mpr G.t_floor,sq_nonneg D]

lemma two_side (hj : 2 ≤ components X D) (hz : z ∈ lastLayer X D s)
    (B : Base (active X D) a b) (hza : dist z a = s) : dist z b < t := by
  by_contra! hb
  have hzb := (G.cap_t (last_X hz) (active_sub B.right)
    ((G.rest_limit (last_rest hz) (active_sub B.right)).lt_of_ne
      (G.no_both (last_rest hz) (active_sub B.left) (active_sub B.right) (G.base_pin B) hza))).antisymm hb
  obtain ⟨e,he,hs⟩ := dir_of_ne (G.not_turned hz (active_sub B.left) (active_sub B.right)
    (G.base_pin B) hza hzb)
  obtain ⟨x,u,F,h⟩ := G.free_side hj B he
  obtain ⟨h₁,h₂⟩ := G.arc_split (pin_outer B.left) (pin_outer B.right) (last_X hz) F.hc hs h
  have ha := G.lt.le.trans_eq hza.symm
  have H := G.wide G.wide_t_sq F.ha F.hb ha hb he h₁ h₂ hs
  have hzu := G.rest_limit (last_rest hz) F.hd
  have hua := (dist_comm _ _).trans_le F.ad_le
  have hub := (dist_comm _ _).trans_le F.bd_le
  have hux := (dist_comm _ _).trans F.cd
  have hx := G.next (last_X hz) F.hc (G.rest_limit (last_rest hz) F.hc)
    (lt_of_not_ge (fun k => G.wide_block H ha hb k hzu hux hua hub))
  exact G.small_center H F.ha F.hd hza hx hb F.ac_le hzu hux hua hub

end HighThird
end

-- TwoFans
section
lemma Top.no_equal_spokes (G : Top X D s) (hj : 2 ≤ components X D)
    (hu : u ∈ X) (ha : a ∈ X) (hb : b ∈ X) (hua : dist u a = D)
    (hub : dist u b = D) (hab : s ≤ dist a b) : False := by
  obtain ⟨x,y,F⟩ := G.disjoint_base hj (G.pin_base hu ha hua)
  have aux {z} (hz : z ∈ active X D) (h₁ : dist u z ≤ s) (h₂ : dist a z ≤ s) :
      dist b z = D := by
    have hn : z ≠ b := by rintro rfl;exact G.gap.not_ge (hub.symm.trans_le h₁)
    have h := G.triangle_cover F.aV F.bV (mem_pin' hu hb hub) hua
      (G.gap.le.trans_eq hub.symm) hab hz hn
    exact (h.resolve_left (h₁.trans_lt G.gap).ne).resolve_left (h₂.trans_lt G.gap).ne
  exact G.no_triangle hb F.hc F.hd (aux F.cV F.ac_le F.bc_le) (aux F.dV F.ad_le F.bd_le) F.cd

lemma Third.two_fan_short (G : Third X D s t) (hj : 2 ≤ components X D)
    (hu : u ∈ X) (ha : a ∈ X) (hb : b ∈ X) (hua : dist u a = D)
    (hub : dist u b = D) : dist a b ≤ t :=
  G.cap_t ha hb (lt_of_not_ge (G.no_equal_spokes hj hu ha hb hua hub))

/-- Bound on chords between diameter partners. -/
def ShortFan (X : Finset Pt) (D t : ℝ) : Prop :=
  ∀ ⦃u a b : Pt⦄, u ∈ X → a ∈ X → b ∈ X → dist u a = D → dist u b = D → dist a b ≤ t

def OppositeShort (X : Finset Pt) (D s t : ℝ) : Prop :=
  ∀ ⦃z a b : Pt⦄, z ∈ lastLayer X D s → Base (active X D) a b → dist z a = s → dist z b < t

lemma Third.two_spread (G : Third X D s t) (S : ShortFan X D t)
    (hu : u ∈ X) (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hn : a ≠ x)
    (hua : dist u a = D) (hux : dist u x = D) (hub : dist u b = s)
    (hab : dist a b = s) : dist x b ≤ t := by
  have hv : b ∈ active X D := by
    by_contra h
    exact G.no_both (mem_rest.mpr ⟨hb,h⟩) hu ha hua ((dist_comm _ _).trans hub)
      ((dist_comm _ _).trans hab)
  have h₁ := G.unequal_partners hu ha hx hn hua hux (pin_outer hv) (ne_of_length hub G.positive) hub.le
  refine G.cap_t hx hb (lt_of_le_of_ne (G.cap _ hx _ hb ?_) ?_)
  · intro h
    exact G.lt.not_ge (hub.symm.trans_le (S hx hu hb ((dist_comm _ _).trans hux) h))
  intro h
  exact h₁ (by rw [dist_comm b a,dist_comm b x,hab,h])
end

-- TwoCast
section
lemma perpendicular_move (hu : dist u a = D) (hv : dist u x = D)
    (hz : dist z x ≤ dist z a) (ha : 0 ≤ along u a z) (he : e^2=1)
    (hm : Spin e u a z) :
    dist a x*dist u z ≤ 2*(e*turn u a z) := by
  have h₁ := along_eq u a z
  have h₂ := along_eq u x z
  rw [hu,dist_comm a z] at h₁
  rw [hv,dist_comm x z] at h₂
  have h₃ := along_eq u a x
  rw [hu,hv] at h₃
  have k := coord_dot u z a x
  have ka := coords u z a
  have kx := coords u z x
  rw [along_commute u z a,along_commute u z x] at k
  rw [along_commute u z a,hu] at ka
  rw [along_commute u z x,hv] at kx
  have h₄ := coords u a z
  rw [hu] at h₄
  have h₅ : 2*along u a z ≤ along u a z + along u x z := by
    linarith only [h₁,h₂,sq_cap hz]
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (le_of_lt hm))
  rw [mul_pow,mul_pow,mul_pow,he]
  linarith only [k,ka,kx,h₄,sq_nonneg (turn u z a+turn u z x),
    congrArg (fun y => dist u z^2*y) h₃,
    (sq_le_sq₀ (by positivity) (show 0 ≤ along u a z + along u x z by linarith only [ha,h₅])).mpr h₅]

lemma cast_sum {A M L : ℝ} (hL : 0 < L) (hA : L ≤ 2*A) (hM : 0 < M)
    (hc : A^2+M^2=L^2) (h₁ : r*L ≤ 2*M*D) (hd : 0 < D) (hr : r ≤ 0.21*D) :
    L*(2*D+r) < 2*D*(A+1.14*M) := by
  have hp : 0 < A := by linarith only [hL,hA]
  by_cases h : 5*M ≤ L
  · have ha : M ≤ 0.21*A := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [hc,(sq_le_sq₀ (by positivity) hL.le).mpr h,sq_nonneg M]
    have hk : L < A+0.14*M := by
      apply (sq_lt_sq₀ hL.le (by positivity)).mp
      linarith only [hc,mul_le_mul_of_nonneg_right ha hM.le,sq_pos_of_pos hM]
    linarith only [mul_lt_mul_of_pos_left hk hd,h₁]
  have hm : M ≤ 1.74*A := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hc,(sq_le_sq₀ hL.le (by positivity)).mpr hA,sq_nonneg A]
  have hk : L < A+0.59*M := by
    apply (sq_lt_sq₀ hL.le (by positivity)).mp
    linarith only [hc,mul_le_mul_of_nonneg_right hm hM.le,sq_pos_of_pos hM]
  linarith only [mul_lt_mul_of_pos_left hk hd,mul_lt_mul_of_pos_left (lt_of_not_ge h) hd,
    mul_le_mul_of_nonneg_left hr hL.le,mul_pos hd hL]
end

-- TwoDot
section
lemma HighThird.cast_bound (G : HighThird X D s t) (H : MidRay e u a z b)
    (hua : dist u a = D) (hub : dist u b = s) (hab : dist a b = s) (hux : dist u x = D)
    (hax : s-t ≤ dist a x) (hz : dist z x ≤ dist z a) (h : D*t < s^2) :
    (D+(s-t)/2)*dist u z < 2*along u b z := by
  have hd := G.pos
  have hs := G.positive
  have hp := dist_pos.mpr H.left.ac
  have ha := along_eq u a b
  rw [hua,hub,hab] at ha
  have hw : 2*along u a b = D^2 := by linarith only [ha]
  have hh := H.rev.farther
  rw [rayProj,rayProj,hub,div_lt_div_iff₀ hs hp] at hh
  have h₁ : D*dist u z ≤ 2*along u a z := by
    apply le_of_mul_le_mul_left _ hd
    have hl : 0 < along u a z := pos_of_mul_pos_right
      (by rw [mul_comm];exact lt_trans (mul_pos (by linarith only [hw,sq_pos_of_pos hd]) hp) hh) hs.le
    linarith only [hh,congrArg (fun w => w*dist u z) hw,mul_lt_mul_of_pos_right G.gap hl]
  have h₂ := perpendicular_move hua hux hz
    (by linarith only [h₁,mul_pos hd hp]) H.sign H.left
  have h₃ := coords u a z
  have h₄ := coords u a b
  rw [hua] at h₃
  rw [hua,hub] at h₄
  have h₅ : 0.57*D^2 ≤ e*turn u a b := by
    apply (sq_le_sq₀ (by positivity) (le_of_lt H.span)).mp
    rw [mul_pow e,H.sign]
    linarith only [h₄,congrArg (fun w => w^2) hw,
      mul_lt_mul_of_pos_left (show 0.58*D^2 < s^2 by
        linarith only [h,mul_lt_mul_of_pos_left G.t_floor hd]) (sq_pos_of_pos hd),sq_nonneg (D^2)]
  have h₆ := cast_sum (r:=s-t) (mul_pos hd hp) h₁ (show 0 < e*turn u a z from H.left)
    (by rw [mul_pow,mul_pow,H.sign];linarith only [h₃])
    (by linarith only [mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right hax hp.le) h₂) hd.le])
    hd (by linarith only [G.height,G.t_floor])
  have h₇ := coord_dot u a b z
  rw [hua] at h₇
  have h₈ := mul_le_mul_of_nonneg_right h₅ (le_of_lt H.left)
  rw [mul_mul_mul_comm e,← sq,H.sign] at h₈
  apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
  linarith only [h₇,h₈,congrArg (fun v => v*along u a z) hw,mul_lt_mul_of_pos_left h₆ hd]
end

-- TwoMixed
section
lemma HighThird.two_mixed (G : HighThird X D s t) (S : ShortFan X D t) (R : OppositeShort X D s t)
    (hz : z ∈ lastLayer X D s) (H : MidRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hu : u ∈ X)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) (hzx : dist z x ≤ t)
    (hzu : dist z u ≤ s) (hua : dist u a = D) (hub : dist u b = s)
    (hux : dist u x = D) : False := by
  have hd₁ : D-t ≤ dist z u := by linarith only [hux,hzx,dist_triangle u z x,dist_comm z u]
  have hd₂ : dist z u ≤ t := G.cap_t (last_X hz) hu (hzu.lt_of_ne fun h =>
    (R hz (G.pin_base hu ha hua) h).not_ge hza)
  have hn : z ≠ u := dist_pos.mp ((sub_pos.mpr (G.lt.trans G.gap)).trans_le hd₁)
  have hab : dist a b = s := by
    apply G.next ha hb (G.cap _ ha _ hb ?_)
    · exact lt_of_not_ge fun h => (G.across_gap hd₁).asymm
        (H.mixed hza hzb hzx G.tpos G.lt G.gap hzu hua hub hux h)
    intro h
    exact G.lt.not_ge (hub.symm.trans_le (S ha hu hb ((dist_comm _ _).trans hua) h))
  have hax : s-t ≤ dist a x := by
    linarith only [dist_triangle a x b,hab,G.two_spread S hu ha hb hx H.left.bc hua hux hub hab]
  have hh := ray_below G.tpos H.left.ac hzx (hzu.trans G.gap.le) hux.ge
  have h₁ := le_of_mul_le_mul_left (hh.trans (ray_above G.tpos hza (hzu.trans G.gap.le) hua.le))
    (mul_pos zero_lt_two G.tpos)
  have h₂ := le_of_mul_le_mul_left (hh.trans (ray_above G.tpos hzb (hzu.trans G.gap.le) (hub.le.trans G.gap.le)))
    (mul_pos zero_lt_two G.tpos)
  have h₃ := along_eq u a b
  rw [hua,hub,hab] at h₃
  have F := H.focus h₁ h₂ hn (by linarith only [h₃,sq_nonneg D])
  have hk := along_eq u b z
  rw [hub,dist_comm u z,dist_comm b z] at hk
  have hl := mul_nonneg (sub_nonneg.mpr hd₁) (sub_nonneg.mpr hd₂)
  have hm := (sq_le_sq₀ G.tpos.le dist_nonneg).mpr hzb
  rcases lt_or_ge (D*t) (s^2) with h|h
  · have hh' := G.cast_bound F hua hub hab hux hax (hzx.trans hza) h
    rw [dist_comm u z] at hh'
    linarith only [hh',hk,hl,hm,mul_le_mul_of_nonneg_right hd₁ (sub_pos.mpr G.lt).le,
      mul_le_mul_of_nonneg_right G.height (add_pos G.positive G.tpos).le]
  have hp := F.farther
  rw [rayProj,rayProj,hua,dist_comm u z,div_lt_div_iff₀ G.pos (dist_pos.mpr hn),
    along_commute u b a] at hp
  apply lt_irrefl (D*(t^2))
  linarith only [hp,congrArg (fun v => dist z u*v) h₃,congrArg (fun v => D*v) hk,
    mul_le_mul_of_nonneg_left hl G.pos.le,mul_le_mul_of_nonneg_left hm G.pos.le,
    mul_le_mul_of_nonneg_left h G.pos.le]
end

-- TwoPartner
section
lemma HighThird.two_partner (G : HighThird X D s t)
    (S : ShortFan X D t) (R : OppositeShort X D s t) (hz : z ∈ lastLayer X D s) (hx : x ∈ X)
    (H : MidRay e z a x b) (ha : a ∈ X) (hb : b ∈ X) (hu : u ∈ X)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) (hzx : dist z x ≤ t)
    (hzu : dist z u ≤ s) (hux : dist u x = D) :
    dist u a = D ∧ dist u b = D := by
  have hn : z ≠ u := by rintro rfl;linarith only [hzx,hux,G.lt,G.gap]
  have h₀ := H.support G.tpos hza hzb hzx hn (hzu.trans G.gap.le) hux.ge
    (G.bound _ hu _ ha) (G.bound _ hu _ hb)
  by_cases h : dist u a = D
  · refine ⟨h,?_⟩
    by_contra h'
    have k := G.next hu hb (G.cap _ hu _ hb h') h₀.2
    exact G.two_mixed S R hz H ha hb hx hu hza hzb hzx hzu h k hux
  have k := G.next hu ha (G.cap _ hu _ ha h) h₀.1
  by_cases h' : dist u b = D
  · exact (G.two_mixed S R hz H.rev hb ha hx hu hzb hza hzx hzu h' k hux).elim
  exact (G.middle_bound H hza hzb hzx hzu hux k.le (G.cap _ hu _ hb h')).elim
end

-- TwoShape
section
structure TwoShape (X : Finset Pt) (D : ℝ) : Prop where
  pair : 2 ≤ components X D
  few : distMult (hubs X D) D ≤ 1
  lone : isolatedD X D ≤ 1

lemma TwoShape.short_chain (H : TwoShape X D) (hd : 0 < D)
    (hu : u ∈ hubs X D) (ha : a ∈ hubs X D) (hb : b ∈ hubs X D)
    (hn : a ≠ b) (hua : dist u a = D) (hub : dist u b = D) : False := by
  have k := between_double_le (singleton_subset_iff.mpr hu) hd
  rw [betweenCount,sum_singleton] at k
  have : distMult ({u} : Finset Pt) D = 0 := by
    apply empty_mult hd
    simp [hd.ne]
  have : 1 < (shell (hubs X D) u D).card := one_lt_card.mpr
    ⟨a,mem_shell.mpr ⟨ha,hua⟩,b,mem_shell.mpr ⟨hb,hub⟩,hn⟩
  have := H.few
  omega

lemma HighThird.close_acute (G : HighThird X D s t) (ha : t ≤ dist z a) (hb : t ≤ dist z b)
    (hab : dist a b ≤ s) : 0 ≤ along z a b := by
  refine ray_acute ha hb ?_ G.tpos
  linarith only [sq_cap hab,(sq_lt_sq₀ (by have := G.positive;positivity)
    (by have := G.tpos;positivity)).mpr G.tight_t,sq_nonneg t]

lemma HighThird.angled_support (G : HighThird X D s t) (hj : 2 ≤ components X D)
    (hz : z ∈ lastLayer X D s) (B : Base (active X D) a b)
    (ha : t ≤ dist z a) (hb : t ≤ dist z b)
    (he : e^2=1) (hs : Spin e z a b) : ∃ x u, Loose X D s a b x u ∧ dist z x = s := by
  obtain ⟨x,u,F,h⟩ := G.free_side hj B he
  obtain ⟨h₁,h₂⟩ := G.arc_split (pin_outer B.left) (pin_outer B.right) (last_X hz) F.hc hs h
  have H := G.wide G.wide_t_sq F.ha F.hb ha hb he h₁ h₂ hs
  have hzu := G.rest_limit (last_rest hz) F.hd
  have hua := (dist_comm _ _).trans_le F.ad_le
  have hub := (dist_comm _ _).trans_le F.bd_le
  have hux := (dist_comm _ _).trans F.cd
  have hx := G.next (last_X hz) F.hc (G.rest_limit (last_rest hz) F.hc)
    (lt_of_not_ge (fun k => G.wide_block H ha hb k hzu hux hua hub))
  exact ⟨x,u,F,hx⟩
end

-- TwoSine
section
lemma HighThird.low_turn_drop (G : HighThird X D s t) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = t) (hzb : dist z b = t)
    (h : along z a b < 0) (he : e^2=1) (H : Spin e z a b)
    : 0.87*t^2 ≤ e*turn z a b := by
  have hl := along_eq z a b
  have hc := coords z a b
  rw [hza,hzb] at hl hc
  have k : -along z a b ≤ 0.487*t^2 := by
    linarith only [hl,sq_cap (G.bound _ ha _ hb),
      (sq_le_sq₀ (by have := G.pos;positivity) (by have := G.tpos; positivity)).mpr G.t_floor.le,
      sq_nonneg t]
  apply (sq_le_sq₀ (by positivity) (le_of_lt H)).mp
  rw [mul_pow e,he,one_mul]
  linarith only [hc,(sq_le_sq₀ (neg_nonneg.mpr h.le) (by positivity)).mpr k,
    sq_nonneg (t^2)]

lemma Third.low_turn_small (G : Third X D s t) (hza : dist z a = t) (hzx : dist z x = s)
    (hax : dist a x ≤ s) (he : e^2=1) (hs : 0.72*s ≤ t) :
    0.36*(s*t) ≤ along z a x ∧ e*turn z a x ≤ 0.935*(s*t) := by
  have hl := along_eq z a x
  have hc := coords z a x
  rw [hza,hzx] at hl hc
  have h : 0.36*(s*t) ≤ along z a x := by
    linarith only [hl,sq_cap hax,mul_le_mul_of_nonneg_right hs G.tpos.le]
  have ht := G.tpos
  have hh := G.positive
  refine ⟨h,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow e,he,one_mul]
  linarith only [hc,(sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ 0.36*(s*t)).trans h)).mpr h,
    sq_nonneg (s*t)]

lemma HighThird.low_skew (G : HighThird X D s t) (H : WideRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hza : dist z a = t) (hzb : dist z b = t)
    (hzx : dist z x = s) (hax : dist a x ≤ s) (h : along z a b < 0)
    :
    e*turn z a x*t ≤ e*turn z a b*s + 0.12*(e*turn z x b*t) := by
  have ht := G.tpos
  have hh := G.positive
  have k := G.low_turn_drop ha hb hza hzb h H.sign H.span
  obtain ⟨l,m⟩ := G.low_turn_small hza hzx hax H.sign (by linarith only [G.height,G.t_floor,ht])
  have pos := mul_pos (show 0 < e*turn z x b from H.right) ht
  by_cases h₀ : -along z a b ≤ 0.33*t^2
  · have k' : 0.94*t^2 ≤ e*turn z a b := by
      apply (sq_le_sq₀ (by positivity) (le_of_lt H.span)).mp
      rw [mul_pow e,H.sign]
      have hc := coords z a b
      rw [hza,hzb] at hc
      linarith only [hc,(sq_le_sq₀ (neg_nonneg.mpr h.le) (by positivity)).mpr h₀,sq_nonneg (t^2)]
    linarith only [mul_le_mul_of_nonneg_right k' hh.le,mul_le_mul_of_nonneg_right m ht.le,
      pos,mul_pos hh (sq_pos_of_pos ht)]
  by_cases h' : e*turn z a x ≤ 0.87*(s*t)
  · linarith only [mul_le_mul_of_nonneg_right k hh.le,mul_le_mul_of_nonneg_right h' ht.le,pos]
  have n : 0.59*(s*t) ≤ e*turn z x b := by
    have h₁ := spin_dot e z a a x b
    rw [along_last,hza] at h₁
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
    linarith only [h₁,mul_le_mul k l (by positivity) (le_of_lt H.span),
      mul_le_mul (lt_of_not_ge h').le (lt_of_not_ge h₀).le (by positivity) (le_of_lt H.left),
      mul_pos hh (pow_pos ht 3)]
  linarith only [mul_le_mul_of_nonneg_right k hh.le,mul_le_mul_of_nonneg_right m ht.le,
    mul_le_mul_of_nonneg_right n ht.le,mul_pos hh (sq_pos_of_pos ht)]
end

-- TwoTangent
section
lemma HighThird.all_obtuse_pin (G : HighThird X D s t) (H : WideRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hza : dist z a = t) (hzb : dist z b = t)
    (hzx : dist z x = s) (hax : dist a x ≤ s) (h : along z a b < 0)
    (hzu : dist z u ≤ s) (hux : dist u x = D)
    (hua : dist u a ≤ t) (hub : dist u b ≤ s) : False := by
  rcases le_or_gt (3*D) (5*t) with hs|hs
  · exact G.obtuse_pin H ha hb hza hzb hzx hax h hs hzu hux hua hub
  have ht := G.tpos
  have h₁ := G.low_skew H ha hb hza hzb hzx hax h
  have hd : 0.24*t < dist z u := by
    linarith only [dist_triangle u z x,dist_comm z u,hux,hzx,hs,G.height,ht]
  have hp := lt_trans (show 0 < 0.24*t by positivity) hd
  have h₂ := G.s_proj hzx hux hza.ge (hua.trans G.lt.le) hzu
  have h₃ := G.s_proj hzx hux hzb.ge hub hzu
  have hh : 0.12*dist z u < rayProj z u a := by
    have hl := along_eq z u a
    have hk := rayProj_eq (u:=u) H.span.ab
    rw [hza] at hl hk
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [hl,hk,sq_cap hua,mul_lt_mul_of_pos_right hd hp]
  have hn := H.lower ((show 0 < 0.12*dist z u by positivity).trans hh) h₂ h₃
  have hb' : -(dist z u) ≤ rayProj z u x := by
    apply le_of_mul_le_mul_left _ (dist_pos.mpr H.left.ac)
    rw [rayProj_eq H.left.ac]
    linarith only [along_lower z u x]
  have he := H.balance u
  rw [hza,hzb,hzx] at he
  have hc : -0.12*rayProj z u x < rayProj z u a := by linarith only [hh,hb']
  linarith only [he,mul_le_mul_of_nonpos_right h₁ hn.le,
    mul_lt_mul_of_pos_left hc (mul_pos (show 0 < e*turn z x b from H.right) ht),
    mul_le_mul_of_nonneg_left h₃ (mul_pos (show 0 < e*turn z a x from H.left) ht).le]
end

-- PathShort
section
lemma Third.short_fans (G : Third X D s t) (h : 6 ≤ (spine X D).card) : ShortFan X D t := by
  intro u a b hu ha hb hua hub
  apply G.cap_t ha hb
  by_contra! hab
  have vu := mem_pin hu ha hua
  have va := mem_pin' hu ha hua
  have vb := mem_pin' hu hb hub
  let H := shell (spine X D) u D
  let A := shell (spine X D) a D
  let B := shell (spine X D) b D
  have sub : spine X D ⊆ H ∪ (A ∪ B) := by
    intro x hx
    by_cases h : x = b
    · subst x
      exact mem_union_left _ (mem_shell.mpr ⟨hx,hub⟩)
    have k := G.triangle_cover vu va vb hua (G.gap.le.trans_eq hub.symm) hab (spine_sub hx) h
    simpa only [H,A,B,mem_union,mem_shell,hx,true_and] using k
  have uu := G.hubs_spine (hub_of hu ha hb (dist_pos.mp (G.positive.trans_le hab)) hua hub)
  have k : 1 ≤ (A ∩ B).card := card_pos.mpr ⟨u,mem_inter.mpr
    ⟨mem_shell.mpr ⟨uu,(dist_comm _ _).trans hua⟩,mem_shell.mpr ⟨uu,(dist_comm _ _).trans hub⟩⟩⟩
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_add_card_inter A B
  have : H.card ≤ 2 := G.spine_two hu
  have : A.card ≤ 2 := G.spine_two ha
  have : B.card ≤ 2 := G.spine_two hb
  omega

lemma HighThird.short_dot (G : HighThird X D s t) (hub : dist u b ≤ t)
    (hzb : t ≤ dist z b)
    (h₁ : Spin e z u a) (h₂ : Spin e z a b) (he : e^2=1)
    (hn : along z a u < 0) :
    2*along z a b < -dist z u*dist z a := by
  have hr : 0 < dist z u := dist_pos.mpr h₁.ab
  have hp : 0 < dist z a := dist_pos.mpr h₂.ab
  have h₃ := coord_dot z a u b
  have h₄ := along_eq z u b
  have h₅ : dist z u^2 ≤ 2*along z u b := by
    linarith only [h₄,sq_cap hub,(sq_le_sq₀ G.tpos.le dist_nonneg).mpr hzb]
  have h₆ : turn z a u*turn z a b < 0 := by
    have hk := mul_pos (show 0 < e*turn z u a from h₁) (show 0 < e*turn z a b from h₂)
    rw [mul_mul_mul_comm,← sq,he,one_mul,turn_swap z u a,neg_mul] at hk
    linarith only [hk]
  by_contra! k
  linarith only [h₃,h₆,mul_le_mul_of_nonneg_left h₅ (sq_nonneg (dist z a)),
    mul_le_mul_of_nonpos_left k hn.le,mul_le_mul_of_nonneg_right (along_lower z a u)
      (mul_nonneg hr.le hp.le)]
end

-- PathTangent
section
lemma WideRay.tilt (H : WideRay e z a x b)
    (ht : 0 < t) (h₁ : t ≤ dist z a) (h₂ : t ≤ dist z b) (h₃ : dist z x ≤ t)
    (hd : dist z u ≤ D) (hn : z ≠ u) (hux : dist u x = D)
    (hua : dist u a ≤ D) (hub : dist u b ≤ t) (hub' : dist u b ≤ D) :
    Spin e z u a ∧ along z a u < 0 := by
  have h := ray_below ht H.left.ac h₃ hd hux.ge
  have p := le_of_mul_le_mul_left (h.trans (ray_above ht h₁ hd hua)) (mul_pos zero_lt_two ht)
  have q := le_of_mul_le_mul_left (h.trans (ray_above ht h₂ hd hub')) (mul_pos zero_lt_two ht)
  have h' := ray_pos hn (hub.trans h₂)
  have r := H.rev.lower h' q p
  have k : rayProj z u a < 0 := by
    by_contra! hk
    linarith only [H.balance u,mul_nonneg
        (mul_nonneg (le_of_lt H.right) (dist_nonneg (x:=z) (y:=a))) hk,
      mul_pos (mul_pos (show 0 < e*turn z a x from H.left) (dist_pos.mpr H.span.ac)) h',
      mul_neg_of_pos_of_neg (mul_pos (show 0 < e*turn z a b from H.span) (dist_pos.mpr H.left.ac)) r]
  exact ⟨spin_negative H.sign H.left k p,by
    rw [along_commute,← rayProj_eq H.span.ab]
    exact mul_neg_of_pos_of_neg (dist_pos.mpr H.span.ab) k⟩

lemma HighThird.no_span_tt (G : HighThird X D s t) (ha : a ∈ X) (hb : b ∈ X)
    (hua : dist u a = D) (hub : dist u b ≤ t) (hux : dist u x = D)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x ≤ t)
    (he : e^2=1) (h : Spin e z a b) (h₁ : Spin e z u a)
    (h₂ : along z a b < 0) (hax : D-s ≤ dist a x) : False := by
  have ht := G.tpos
  have hD := G.pos
  have h₃ : D-t ≤ dist z u := by linarith only [dist_triangle u z x,dist_comm z u,hux,hzx]
  have h₄ := dist_pos.mpr h₁.ab
  have h₅ := along_eq u a z
  rw [hua,dist_comm a z,hza] at h₅
  have low := perpendicular_move hua hux (hzx.trans_eq hza.symm)
    (by linarith only [h₅,sq_nonneg (dist u z),
      (sq_lt_sq₀ ht.le hD.le).mpr (G.lt.trans G.gap)]) he h₁.rot
  rw [dist_comm u z,← turn_cycle z u a] at low
  have h₆ := G.low_turn_drop ha hb hza hzb h₂ he h
  have hv := mul_le_mul (le_trans (mul_le_mul_of_nonneg_right hax h₄.le) low)
    h₆ (by positivity) (mul_nonneg (by norm_num) (le_of_lt h₁))
  rw [mul_assoc 2,mul_mul_mul_comm e,← sq,he] at hv
  have hx := coord_dot z a u b
  have hy := along_eq z u b
  have hz := along_eq z a b
  have hl := along_lower z a u
  rw [hza,turn_swap z a u] at hx
  rw [hzb] at hy
  rw [hza,hzb] at hz
  rw [hza] at hl
  have hp : dist z u^2 ≤ 2*along z u b := by linarith only [hy,sq_cap hub]
  have hk : t*(dist z u+0.87*(D-s)) ≤ D^2-2*t^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos ht h₄)
    linarith only [hx,hv,mul_le_mul_of_nonpos_right hl h₂.le,
      mul_le_mul_of_nonneg_left hp (sq_nonneg t),
      mul_le_mul_of_nonneg_left (sq_cap (G.bound _ ha _ hb)) (mul_pos ht h₄).le,
      congrArg (fun w => t*dist z u*w) hz]
  linarith only [hk,mul_le_mul_of_nonneg_left h₃ ht.le,mul_le_mul_of_nonneg_left G.height ht.le,
    mul_lt_mul_of_pos_left G.t_floor hD,(sq_lt_sq₀ (by positivity) ht.le).mpr G.t_floor,sq_pos_of_pos hD]
end

-- PathBlock
section
namespace HighThird
variable (G : HighThird X D s t)
include G

lemma tangent_far (H : WideRay e z a x b) (hz : z ∈ lastLayer X D s)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hu : u ∈ X) (hab : dist a b = D)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) (hzx : dist z x ≤ t)
    (hux : dist u x = D) (hua : dist u a = D) (hub : dist u b ≤ t) : False := by
  have hn : z ≠ u := by rintro rfl; linarith only [hux,hzx,G.lt,G.gap]
  have hzu := G.rest_limit (last_rest hz) hu
  obtain ⟨h₁,h₂⟩ := H.tilt G.tpos hza hzb hzx (hzu.trans G.gap.le) hn hux hua.le hub
    (hub.trans (G.lt.trans G.gap).le)
  have h₃ := G.short_dot hub hzb h₁ H.span H.sign h₂
  have h₄ : D-t ≤ dist z u := by linarith only [dist_triangle u z x,hux,hzx,dist_comm z u]
  have h₅ := along_eq z a b
  rw [hab] at h₅
  have hh : dist z a^2 + dist z b^2 < s^2+t^2 := by
    linarith only [h₃,h₄,h₅,mul_le_mul h₄ hza G.tpos.le dist_nonneg,G.strong_ratio,
      mul_lt_mul_of_pos_left G.t_floor G.pos,sq_pos_of_pos G.pos]
  have h₆ := (G.cap_t (last_X hz) ha ((sq_lt_sq₀ dist_nonneg G.positive.le).mp (by
    linarith only [hh,(sq_le_sq₀ G.tpos.le dist_nonneg).mpr hzb]))).antisymm hza
  have h₇ := (G.cap_t (last_X hz) hb ((sq_lt_sq₀ dist_nonneg G.positive.le).mp (by
    linarith only [hh,(sq_le_sq₀ G.tpos.le dist_nonneg).mpr hza]))).antisymm hzb
  have h₈ : dist x b ≤ s := G.cap _ hx _ hb fun h =>
    G.no_four hu hb ha hx (by rintro rfl; exact H.span.skew h₁)
      H.left.bc hua hux ((dist_comm _ _).trans hab) ((dist_comm _ _).trans h)
  exact G.no_span_tt ha hb hua hub hux h₆ h₇ hzx H.sign H.span h₁
    (by linarith only [h₃,mul_pos (dist_pos.mpr hn) (dist_pos.mpr H.span.ab)])
    (by linarith only [dist_triangle a x b,hab,h₈])

lemma wide_obstacle (S : ShortFan X D t) (H : WideRay e z a x b)
    (hz : z ∈ lastLayer X D s) (B : Base (active X D) a b)
    (hx : x ∈ active X D) (hza : t ≤ dist z a) (hzb : t ≤ dist z b) :
    dist z x = s := by
  obtain ⟨u,hu,hxu⟩ := active_support hx
  have hux := (dist_comm u x).trans hxu
  have ha := active_sub B.left
  have hb := active_sub B.right
  have V := active_sub hu
  apply G.next (last_X hz) (active_sub hx) (G.rest_limit (last_rest hz) (active_sub hx))
  by_contra! h
  by_cases ha' : dist u a = D
  · exact G.tangent_far H hz ha hb (active_sub hx) V (G.base_pin B) hza hzb h hux ha'
      (S ha V hb ((dist_comm _ _).trans ha') (G.base_pin B))
  by_cases hb' : dist u b = D
  · exact G.tangent_far H.rev hz hb ha (active_sub hx) V (G.base_pin B.flip) hzb hza h hux hb'
      (S hb V ha ((dist_comm _ _).trans hb') (G.base_pin B.flip))
  exact G.wide_block H hza hzb h (G.rest_limit (last_rest hz) V) hux
    (G.cap _ V _ ha ha') (G.cap _ V _ hb hb')

end HighThird
end

-- PathTriple
section
namespace HighThird
variable (G : HighThird X D s t)
include G

lemma obstacle_pin (S : ShortFan X D t) (hz : z ∈ lastLayer X D s)
    (B : Base (active X D) a b) (ha : t ≤ dist z a) (hb : t ≤ dist z b)
    (he : e^2=1) (hs : Spin e z a b)
    (hx : x ∈ active X D) (h : Spin e a x b) : dist z x = s := by
  obtain ⟨h₁,h₂⟩ := G.arc_split (pin_outer B.left) (pin_outer B.right) (last_X hz) (active_sub hx) hs h
  exact G.wide_obstacle S
    (G.wide G.wide_t_sq (active_sub B.left) (active_sub B.right) ha hb he h₁ h₂ hs)
    hz B hx ha hb

lemma has_obstacle (S : ShortFan X D t) (hz : z ∈ lastLayer X D s)
    (B : Base (active X D) a b) (ha : t ≤ dist z a) (hb : t ≤ dist z b)
    (he : e^2=1) (hs : Spin e z a b) :
    ∃ x ∈ active X D, Spin e a x b ∧ dist z x = s := by
  by_contra! h
  refine G.pins_paired.no_side (e:=e) ⟨G.held,he,B.left,B.right,B.ne,?_⟩ B
  intro x hx hax hbx
  exact (G.held.spin_or he B.left B.right hx B.ne hax hbx).resolve_right
    fun k => h x hx k (G.obstacle_pin S hz B ha hb he hs hx k)

lemma triple_turn (S : ShortFan X D t) (hz : z ∈ lastLayer X D s)
    (U : Base (active X D) u a) (V : Base (active X D) u c) (B : Base (active X D) a b)
    (hac : a ≠ c) (hza : dist z a = t) (hzb : dist z b = t)
    (hzc : dist z c = t) (hzu : dist z u ≤ t) (ht : along z a b < 0) : False := by
  have hu := active_sub U.left
  have ha := active_sub B.left
  have hb := active_sub B.right
  have hc := active_sub V.right
  have hn := (active_ne_rest U.left (last_rest hz)).symm
  have hua := G.base_pin U
  have hub := S ha hu hb (G.base_pin U.flip) (G.base_pin B)
  have hne : u ≠ b := by
    intro hu'
    have h₁ := along_eq z a b
    rw [hza,hzb,G.base_pin B] at h₁
    have h₂ := corner_sq hac hn hza hzc hua (G.base_pin V)
    rw [hu',hzb] at h₂
    have he := mul_le_mul_of_nonneg_right (sq_cap (G.bound _ ha _ hc)) (sq_nonneg t)
    linarith only [h₂,he,mul_lt_mul_of_pos_right (show D^2 < 3*t^2 by
      linarith only [(sq_lt_sq₀ (by have := G.pos;positivity) G.tpos.le).mpr G.t_floor,sq_pos_of_pos G.pos]) (sq_pos_of_pos G.pos)]
  have hcb : dist c b ≤ s := G.cap _ hc _ hb fun k =>
    G.no_four hu hb ha hc hne
      hac hua (G.base_pin V) (G.base_pin B.flip) ((dist_comm _ _).trans k)
  obtain ⟨he,hf⟩ := diam_side hac hn hza hzc hua (G.base_pin V)
  have hk := coord_dot z u a b
  have hm := coord_dot z u c b
  have hf' : turn z u c = -turn z u a := by linarith only [hf]
  rw [← he,hf'] at hm
  have h₁ := along_eq z u a
  have h₂ := along_eq z u b
  have h₃ := along_eq z a b
  have h₄ := along_eq z c b
  rw [hza,hua] at h₁
  rw [hzb] at h₂
  rw [hza,hzb,G.base_pin B] at h₃
  rw [hzc,hzb] at h₄
  have hr := sq_pos_of_pos (dist_pos.mpr hn)
  have hx : 0 ≤ along z u b-dist z u^2/2 := by linarith only [h₂,sq_cap hub]
  have hy : along z u a < 0 := by linarith only [sq_cap hzu,ht,h₁,h₃]
  have hv : along z u a < along z a b + along z c b := by
    linarith only [h₁,h₃,h₄,sq_cap hcb,sq_cap hzu,
      (sq_lt_sq₀ (by have := G.positive;positivity) (by have := G.tpos; positivity)).mpr G.tight_t,
      sq_nonneg t]
  linarith only [hk,hm,mul_nonpos_of_nonpos_of_nonneg hy.le hx,mul_lt_mul_of_pos_left hv hr]

end HighThird
end

-- LocalRay
section
lemma HighThird.inner_partner (G : HighThird X D s t)
    (mix : ∀ ⦃a b z⦄, a ∈ X → b ∈ X → z ∈ X → dist a b = D → dist a z = s → dist b z ≤ t)
    (H : MidRay e z a x b) (ha : a ∈ X) (hb : b ∈ X) (hu : u ∈ X)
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
    exact hd.asymm (H.mixed hza hzb hzx G.tpos G.lt G.gap hzu h k hux (mix hu ha hb h k))
  have k := G.next hu ha (G.cap _ hu _ ha h) h₀.1
  by_cases h' : dist u b = D
  · exact (hd.asymm (H.rev.mixed hzb hza hzx G.tpos G.lt G.gap hzu h' k hux (mix hu hb ha h' k))).elim
  exact (G.middle_bound H hza hzb hzx hzu hux k.le (G.cap _ hu _ hb h')).elim

/-- Geometric hypotheses used by the budget of contacts at the last layer. -/
structure LocalRay (X : Finset Pt) (D s t : ℝ) : Prop extends HighThird X D s t where
  shape : ∀ ⦃z a b⦄, z ∈ lastLayer X D s → Base (active X D) a b →
    dist z a = t → dist z b = t → along z a b < 0 →
    ShortFan X D t ∧ (Dry X D s → TwoShape X D ∨ (components X D = 1 ∧ 0.775*D ≤ s))
  s_other : ∀ ⦃z a b⦄, z ∈ lastLayer X D s → Base (active X D) a b →
    dist z a = s → dist z b < t
  middle_partner : ∀ ⦃z a b x u e⦄, z ∈ lastLayer X D s → x ∈ X → MidRay e z a x b → a ∈ X → b ∈ X → u ∈ X →
    t ≤ dist z a → t ≤ dist z b → dist z x ≤ t → dist z u ≤ s → dist u x = D →
    dist u a = D ∧ dist u b = D

lemma HighThird.wet_ray (G : HighThird X D s t) (hr : ¬ Dry X D s)
    (hj : 2 ≤ components X D) : LocalRay X D s t := by
  refine ⟨G,?_,?_,fun _ _ _ _ _ _ _ _ => G.inner_partner (fun _ _ _ => G.wet_mixed hr)⟩
  · intro z a b hz B hza hzb h
    exact (G.gap.not_ge ((G.base_pin B).symm.trans_le (G.wet_ends hr hj hz (active_sub B.left)
      (active_sub B.right) hza.ge hzb.ge))).elim
  intro z a b hz B hza
  by_contra! hzb
  exact G.gap.not_ge ((G.base_pin B).symm.trans_le (G.wet_ends hr hj hz (active_sub B.left)
    (active_sub B.right) (G.lt.le.trans_eq hza.symm) hzb))

lemma HighField.local_ray (G : HighField X D s t) : LocalRay X D s t :=
  ⟨G.toHighThird,fun _ _ _ _ B ha hb h => (h.not_ge (G.acute (active_sub B.left)
    (active_sub B.right) ha.ge hb.ge)).elim,fun _ _ _ => G.s_other,fun _ _ _ _ _ _ _ _ => G.middle_partner⟩

lemma HighThird.ray_of_two (G : HighThird X D s t) (K : TwoShape X D) : LocalRay X D s t := by
  have S : ShortFan X D t := fun _ _ _ => G.two_fan_short K.pair
  have R : OppositeShort X D s t := fun _ _ _ => G.two_side K.pair
  exact ⟨G,fun _ _ _ _ _ _ _ _ => ⟨S,fun _ => .inl K⟩,R,fun _ _ _ _ _ _ hz hx => G.two_partner S R hz hx⟩

namespace LocalRay
variable (G : LocalRay X D s t)
include G

lemma s_angle (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = s) (hzb : t ≤ dist z b) : 0 ≤ along z a b :=
  G.close_acute (G.lt.le.trans_eq hza.symm) hzb
    (G.cap _ ha _ hb fun h => (G.s_other hz (G.pin_base ha hb h) hza).not_ge hzb)

lemma s_angle' (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hb : b ∈ X)
    (hza : t ≤ dist z a) (hzb : dist z b = s) : 0 ≤ along z a b := by
  rw [along_commute]
  exact G.s_angle hz hb ha hzb hza

lemma skew_diameter (ha : a ∈ X) (hb : b ∈ X)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) (h : along z a b < 0) :
    Base (active X D) a b :=
  G.pin_base ha hb (Classical.byContradiction fun k => h.not_ge (G.close_acute hza hzb (G.cap _ ha _ hb k)))

lemma no_middle (H : MidRay e z a x b) (ha : a ∈ X) (hb : b ∈ X)
    (hz : z ∈ lastLayer X D s) (hx : x ∈ outer X D s)
    (hza : dist z a = t) (hzx : dist z x = t) (hzb : dist z b = t) : False := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨u,hu,hxu⟩ := active_support h
    have hn : z ≠ u := by rintro rfl;exact (mem_sdiff.mp (last_rest hz)).2 hu
    have hux := (dist_comm u x).trans hxu
    have hzu := G.rest_limit (last_rest hz) (active_sub hu)
    have hh := G.middle_partner hz (outer_X hx) H ha hb (active_sub hu) hza.ge hzb.ge hzx.le hzu hux
    exact H.circle G.tpos hza hzb hzx hn (hzu.trans G.gap.le) hux hh.1 hh.2
  exact G.inner_three H ha hb hz h hza hzx hzb

lemma two_dirs (ha : a ∈ X) (hb : b ∈ X) (hza : dist z a = t) (hzb : dist z b = t)
    (hn : a ≠ b) : turn z a b ≠ 0 :=
  cone_ne hza hzb hn ((sq_lt_sq₀ dist_nonneg (by have := G.tpos; positivity)).mp (by
    linarith only [sq_cap (G.bound _ ha _ hb),(sq_le_sq₀ (by have := G.pos;positivity) (by have := G.tpos;positivity)).mpr G.t_floor.le,sq_pos_of_pos G.tpos]))

lemma unused_angle (hz : z ∈ unused X D s) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = t) (hzb : dist z b = t) : 0 ≤ along z a b := by
  by_contra! h
  have B := G.skew_diameter ha hb hza.ge hzb.ge h
  have k := G.shape (unused_last hz) B hza hzb h
  obtain ⟨_,he,hs⟩ := dir_of_ne (G.two_dirs ha hb hza hzb B.ne)
  obtain ⟨_,hv,_,hx⟩ := G.has_obstacle k.1 (unused_last hz) B hza.ge hzb.ge he hs
  exact (G.unused_lt hz (active_sub hv)).ne hx

lemma bracket (hz : z ∈ unused X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ lastLayer X D s) (hn : a ≠ b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t) :
    ∃ e, MidRay e z a x b := by
  have aa := outer_X ha
  have bb := outer_X hb
  have xx := last_X hx
  obtain ⟨e,H|H|H⟩ := middle_three (G.two_dirs aa xx hza hzx (outer_ne_last ha hx))
    (G.two_dirs aa bb hza hzb hn) (G.two_dirs xx bb hzx hzb (outer_ne_last hb hx).symm)
    (G.unused_angle hz aa xx hza hzx) (G.unused_angle hz aa bb hza hzb) (G.unused_angle hz xx bb hzx hzb)
  · exact ⟨e,H⟩
  · exact (G.no_middle H xx aa (unused_last hz) hb hzx hzb hza).elim
  exact (G.no_middle H bb xx (unused_last hz) ha hzb hza hzx).elim

lemma between_ne (hz : z ∈ unused X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ lastLayer X D s) (hn : a ≠ b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t)
    (hy : y ∈ lastLayer X D s) (hne : z ≠ y) (hya : t ≤ dist y a) (hyb : t ≤ dist y b) :
    False := by
  obtain ⟨e,H⟩ := G.bracket hz ha hb hx hn hza hzb hzx
  have hl := G.last_diam (unused_last hz) hy
  exact (H.barrier G.tpos hza.le hzb.le hzx.ge hne hl (by linarith only [hl,G.tpos])
    le_rfl hya hyb).not_ge (G.last_diam hy hx)

end LocalRay
end

-- LocalMark
section
structure LocalThirdMark (X : Finset Pt) (D s t e : ℝ) (z a b : Pt) : Prop extends LocalRay X D s t where
  hz : z ∈ unused X D s
  ha : a ∈ outer X D s
  hb : b ∈ outer X D s
  za : dist z a = t
  zb : dist z b = t
  face : Spin e z a b
  sign : e^2=1
  extra : ∃ x ∈ lastLayer X D s, dist z x = t

namespace LocalRay
variable (G : LocalRay X D s t)
include G

lemma clear_s (hz : z ∈ unused X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ lastLayer X D s) (hn : a ≠ b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t)
    (hu : u ∈ outer X D s) (hua : s ≤ dist u a) (hub : s ≤ dist u b) : False := by
  obtain ⟨e,H⟩ := G.bracket hz ha hb hx hn hza hzb hzx
  have hl := G.rest_limit (last_rest (unused_last hz)) (outer_X hu)
  have hu' := G.rest_limit (last_rest hx) (outer_X hu)
  rw [dist_comm] at hu'
  exact (H.tight_barrier G.tpos hza.le hzb.le hzx.ge (outer_ne_last hu (unused_last hz)).symm hl
    (by linarith only [hl,G.tight_t]) G.lt.le hua hub).not_ge hu'

lemma clear_t (hz : z ∈ unused X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ lastLayer X D s) (hn : a ≠ b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t)
    (hu : u ∈ innerEnds X D s) (hua : t ≤ dist u a) (hub : t ≤ dist u b) : False := by
  obtain ⟨e,H⟩ := G.bracket hz ha hb hx hn hza hzb hzx
  have hl := G.last_limit (unused_last hz) (inner_rest hu)
  have hu' := G.last_limit hx (inner_rest hu)
  rw [dist_comm] at hu'
  exact (H.tight_barrier G.tpos hza.le hzb.le hzx.ge (outer_ne_last (inner_outer hu) (unused_last hz)).symm hl
    (by linarith only [hl,G.tpos]) le_rfl hua hub).not_ge hu'

lemma outer_focus (H : MidRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hz : z ∈ lastLayer X D s) (hx : x ∈ outer X D s)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) (hzx : dist z x ≤ t) :
    ∃ u ∈ outer X D s, s ≤ dist u a ∧ s ≤ dist u b := by
  rcases mem_union.mp hx with hv|hr
  · obtain ⟨u,hu,hxu⟩ := active_support hv
    obtain ⟨hua,hub⟩ := G.middle_partner hz (outer_X hx) H ha hb (active_sub hu) hza hzb hzx
      (G.rest_limit (last_rest hz) (active_sub hu)) ((dist_comm _ _).trans hxu)
    exact ⟨u,pin_outer hu,G.gap.le.trans_eq hua.symm,G.gap.le.trans_eq hub.symm⟩
  obtain ⟨u,hu,_,hua,hub⟩ := G.inner_focus H ha hb hz hr hza hzb
  exact ⟨u,inner_outer hu,hua.ge,hub.ge⟩

end LocalRay

namespace LocalThirdMark
variable (H : LocalThirdMark X D s t e z a b)
include H

lemma rev : LocalThirdMark X D s t (-e) z b a :=
  ⟨H.toLocalRay,H.hz,H.hb,H.ha,H.zb,H.za,H.face.rev,sign_neg H.sign,H.extra⟩

lemma clean (hu : u ∈ outer X D s) (hua : s ≤ dist u a) (hub : s ≤ dist u b) : False := by
  obtain ⟨x,hx,h⟩ := H.extra
  exact H.clear_s H.hz H.ha H.hb hx H.face.bc H.za H.zb h hu hua hub

lemma step : Step (outer X D s) e a b := by
  refine ⟨H.outer_held,H.sign,H.ha,H.hb,H.face.bc,?_⟩
  intro x hx hax hbx
  apply (H.outer_held.spin_or H.sign H.ha H.hb hx H.face.bc hax hbx).resolve_right
  intro h
  have hl := H.unused_le H.hz (outer_X hx)
  have F : DiskCap z t e a b x := ⟨H.tpos,H.za,H.zb,hl,H.face,h⟩
  have G : MidRay e z a x b := ⟨H.sign,F.left,F.right,H.face,
    H.unused_angle H.hz (outer_X H.ha) (outer_X H.hb) H.za H.zb⟩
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
    H.clear_t H.hz H.ha H.hb hx H.face.bc H.za H.zb h hu hua h'

lemma unique (hy : y ∈ lastLayer X D s) (hya : t ≤ dist y a) (hyb : t ≤ dist y b) :
    z = y := by
  obtain ⟨x,hx,h⟩ := H.extra
  by_contra hn
  exact H.between_ne H.hz H.ha H.hb hx H.face.bc H.za H.zb h hy hn hya hyb

end LocalThirdMark
end

-- LocalReach
section
/-- Two contacts of an inner point. -/
structure LocalReach (X : Finset Pt) (D s t e : ℝ) (z a b : Pt) : Prop extends LocalRay X D s t where
  hz : z ∈ lastLayer X D s
  va : a ∈ active X D
  hb : b ∈ outer X D s
  za : dist z a = s
  zb : dist z b = t
  face : Spin e z a b
  sign : e^2=1

lemma LocalRay.reach (G : LocalRay X D s t)
    (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hb : b ∈ outer X D s)
    (hza : dist z a = s) (hzb : dist z b = t) :
    ∃ e, LocalReach X D s t e z a b := by
  have h : dist a b ≤ s := by
    apply G.cap _ ha _ (outer_X hb)
    intro hd
    exact (G.s_other hz (G.pin_base ha (outer_X hb) hd) hza).ne hzb
  have hn : a ≠ b := by rintro rfl;exact G.lt.ne (hzb.symm.trans hza)
  obtain ⟨e,he,h⟩ := dir_of_ne (G.outer_insert hz ha hza hb h hn)
  exact ⟨e,G,hz,last_pin hz ha hza,hb,hza,hzb,h,he⟩

namespace LocalReach
variable (F : LocalReach X D s t e z a b)
include F

lemma ha : a ∈ outer X D s := pin_outer F.va
lemma xa : a ∈ X := active_sub F.va
lemma xb : b ∈ X := outer_X F.hb
lemma xz : z ∈ X := last_X F.hz

lemma ab : dist a b ≤ s :=
  F.cap _ F.xa _ F.xb fun h => (F.s_other F.hz (F.pin_base F.xa F.xb h) F.za).ne F.zb

lemma middle (hx : x ∈ outer X D s) (h : Spin e a x b) : MidRay e z a x b := by
  obtain ⟨h₁,h₂⟩ := F.arc_split F.ha F.hb F.xz (outer_X hx) F.face h
  exact ⟨F.sign,h₁,h₂,F.face,F.s_angle F.hz F.xa F.xb F.za F.zb.ge⟩

lemma sweep (hx : x ∈ outer X D s) (h : Spin e a x b) (hxs : dist z x ≠ s) :
    ∃ u, Base (active X D) u a ∧ Base (active X D) u x ∧ Base (active X D) u b := by
  have H := F.middle hx h
  rcases mem_union.mp hx with hv|hr
  · obtain ⟨u,hu,hxu⟩ := active_support hv
    have hux := (dist_comm _ _).trans hxu
    have ht := F.cap_t F.xz (outer_X hx)
      ((F.rest_limit (last_rest F.hz) (outer_X hx)).lt_of_ne hxs)
    obtain ⟨hua,hub⟩ := F.middle_partner F.hz (outer_X hx) H F.xa F.xb (active_sub hu)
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

end LocalReach
end

-- LocalCross
section
namespace LocalReach
variable (F : LocalReach X D s t e z a b)
include F

lemma same_side (K : LocalReach X D s t e z a c) (hbc : b ≠ c) :
    ∃ u, Base (active X D) u a ∧ Base (active X D) u b ∧ Base (active X D) u c := by
  rcases spin_cases F.sign (F.two_dirs F.xb K.xb F.zb K.zb hbc) with h|h
  · have hk := F.outer_trans F.hb K.xb F.xz F.xa h.rot F.face.rot.rot
    exact K.sweep F.hb hk.rot.rot (F.zb.trans_lt F.lt).ne
  have hk := F.outer_trans K.hb F.xb F.xz F.xa h.rot K.face.rot.rot
  obtain ⟨u,U,C,B⟩ := F.sweep K.hb hk.rot.rot (K.zb.trans_lt F.lt).ne
  exact ⟨u,U,B,C⟩

end LocalReach

namespace LocalRay
variable (G : LocalRay X D s t)
include G

lemma skew_pair (hz : z ∈ lastLayer X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hc : c ∈ outer X D s) (hza : dist z a = t) (hzb : dist z b = t) (hzc : dist z c = t)
    (hac : a ≠ c) (hbc : b ≠ c) : 0 ≤ along z a b := by
  by_contra! h
  have B := G.skew_diameter (outer_X ha) (outer_X hb) hza.ge hzb.ge h
  have S := G.shape hz B hza hzb h
  obtain ⟨_,he,hs⟩ := dir_of_ne (G.two_dirs (outer_X ha) (outer_X hb) hza hzb B.ne)
  obtain ⟨x,hx,_,h₀⟩ := G.has_obstacle S.1 hz B hza.ge hzb.ge he hs
  obtain ⟨i,F⟩ := G.reach hz (active_sub hx) ha h₀ hza
  obtain ⟨j,K⟩ := G.reach hz (active_sub hx) hb h₀ hzb
  obtain ⟨k,L⟩ := G.reach hz (active_sub hx) hc h₀ hzc
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (F.sign.trans L.sign.symm) with rfl|hi
  · obtain ⟨u,_,A,C⟩ := F.same_side L hac
    have hzu := G.cap_t (last_X hz) (active_sub A.left)
      ((G.rest_limit (last_rest hz) (active_sub A.left)).lt_of_ne fun k => (G.s_other hz A k).ne hza)
    exact G.triple_turn S.1 hz A C B hac hza hzb hzc hzu h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (K.sign.trans L.sign.symm) with rfl|hj
  · obtain ⟨u,_,A,C⟩ := K.same_side L hbc
    have hzu := G.cap_t (last_X hz) (active_sub A.left)
      ((G.rest_limit (last_rest hz) (active_sub A.left)).lt_of_ne fun k => (G.s_other hz A k).ne hzb)
    rw [along_commute] at h
    exact G.triple_turn S.1 hz A C B.flip hbc hzb hza hzc hzu h
  obtain rfl := hi.trans hj.symm
  obtain ⟨u,_,A,C⟩ := F.same_side K B.ne
  exact G.no_triangle (active_sub A.left) (outer_X ha) (outer_X hb)
    (G.base_pin A) (G.base_pin C) (G.base_pin B)

lemma outer_t (hz : z ∈ lastLayer X D s) : (shell (outer X D s) z t).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := choose_three h
  obtain ⟨ha,hza⟩ := mem_shell.mp ha
  obtain ⟨hb,hzb⟩ := mem_shell.mp hb
  obtain ⟨hc,hzc⟩ := mem_shell.mp hc
  obtain ⟨e,H|H|H⟩ := middle_three (G.two_dirs (outer_X ha) (outer_X hb) hza hzb ab)
    (G.two_dirs (outer_X ha) (outer_X hc) hza hzc ac)
    (G.two_dirs (outer_X hb) (outer_X hc) hzb hzc bc)
    (G.skew_pair hz ha hb hc hza hzb hzc ac bc)
    (G.skew_pair hz ha hc hb hza hzc hzb ab bc.symm)
    (G.skew_pair hz hb hc ha hzb hzc hza ab.symm ac.symm)
  · exact G.no_middle H (outer_X ha) (outer_X hc) hz hb hza hzb hzc
  · exact G.no_middle H (outer_X hb) (outer_X ha) hz hc hzb hzc hza
  exact G.no_middle H (outer_X hc) (outer_X hb) hz ha hzc hza hzb

end LocalRay
end

-- TwoCenter
section
lemma HighThird.wide_center (G : HighThird X D s t) (H : WideRay e z x a b)
    (hu : u ∈ X) (hx : x ∈ X) (hb : b ∈ X)
    (hza : dist z a = s) (hua : dist u a = D) (hzx : dist z x = t) (hzb : dist z b = t)
    (hax : dist a x ≤ s) (hux : dist u x ≤ s) (hub : dist u b ≤ s) (hzu : dist z u ≤ s) :
    dist u x = s := by
  rcases le_or_gt 0 (along z x b) with h|h
  · exact (G.s_center (show MidRay e z x a b from ⟨H.sign,H.left,H.right,H.span,h⟩)
      hu hx hza hua hzx.ge hzb.ge hux hub hzu).1
  exact G.next hu hx hux (lt_of_not_ge fun k =>
    G.all_obtuse_pin H hx hb hzx hzb hza ((dist_comm _ _).trans_le hax) h hzu hua k hub)

lemma MidRay.widen (H : MidRay e z a x b) :
    WideRay e z a x b := ⟨H.sign,H.left,H.right,H.span,
      by linarith only [H.acute,mul_nonneg (dist_nonneg (x:=z) (y:=a)) (dist_nonneg (x:=z) (y:=b))]⟩

lemma LocalReach.other_side (F : LocalReach X D s t e z a b)
    (K : LocalReach X D s t (-e) z a c) : WideRay e z c a b := by
  apply F.wide F.wide_t_sq K.xb F.xb K.zb.ge F.zb.ge F.sign (spin_neg.mp K.face) F.face
  have h := spin_dot e z a c a b
  rw [along_last] at h
  have h₁ : 0 < along z a b := by
    have he := along_eq z a b
    rw [F.za,F.zb] at he
    linarith only [he,sq_cap F.ab,sq_pos_of_pos F.tpos]
  have h₂ : 0 ≤ along z a c := K.s_angle K.hz K.xa K.xb K.za K.zb.ge
  exact pos_of_mul_pos_left (show 0 < e*turn z c b*dist z a^2 by
    rw [← h]
    exact add_pos_of_pos_of_nonneg (mul_pos (spin_neg.mp K.face) h₁) (mul_nonneg (le_of_lt F.face) h₂))
    (sq_nonneg _)
end

-- LocalArc
section
namespace LocalReach
variable (F : LocalReach X D s t e z a b)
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
  exact (H.tight_force F.tpos (by linarith only [hl,F.tpos]) hk h₂ hzx.ge hn hl le_rfl).not_ge
    (F.last_diam hy hx)

lemma escape (H : MidRay e z a x b) (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) : dist u b < s := by
  have hl := F.rest_limit (last_rest F.hz) (active_sub B.left)
  by_contra! h
  have h₁ := F.s_cast F.za (F.base_pin B)
  have h₂ := ray_below F.tpos F.face.ac F.zb.le hl h
  have hn := (outer_ne_last (pin_outer B.left) F.hz).symm
  have he := H.tight_force F.tpos (by linarith only [hl,F.tight_t]) h₁ h₂ hzx.ge hn hl F.lt.le
  rw [dist_comm] at he
  exact he.not_ge (F.rest_limit (last_rest hx) (active_sub B.left))

lemma inner_s (H : MidRay e z a x b) (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : t ≤ dist u b) : dist u x = s := by
  have hl := (F.s_other F.hz B.flip F.za).le
  have h₁ := F.s_cast F.za (F.base_pin B)
  have h₂ := ray_below F.tpos F.face.ac F.zb.le hl hub
  have hn := (outer_ne_last (pin_outer B.left) F.hz).symm
  refine F.next (active_sub B.left) (last_X hx) ((dist_comm _ _).trans_le
    (F.rest_limit (last_rest hx) (active_sub B.left))) (H.tight_force F.tpos
    (by linarith only [hl,F.tpos]) ?_ h₂ hzx.ge hn hl le_rfl)
  linarith only [h₁,(sq_le_sq₀ F.tpos.le F.positive.le).mpr F.lt.le]

lemma side (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) : turn z a x ≠ 0 := by
  intro h
  obtain ⟨u,hu,hau⟩ := active_support F.va
  have hua := (dist_comm _ _).trans hau
  have hux := (dist_comm _ _).trans_le (F.rest_limit (last_rest hx) (active_sub hu))
  obtain ⟨hd,he⟩ := F.collapse F.za hzx hua hux h
    (F.s_angle F.hz F.xa (last_X hx) F.za hzx.ge)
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
      (F.s_angle F.hz F.xa F.xb F.za F.zb.ge)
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

lemma partner (B : Base (active X D) a u) : Spin e a b u := by
  have hn : b ≠ u := by rintro rfl;exact F.gap.not_ge ((F.base_pin B).symm.trans_le F.ab)
  refine (F.outer_held.spin_or F.sign F.ha F.hb (pin_outer B.right) F.face.bc B.ne hn).resolve_right ?_
  intro h
  obtain ⟨v,A,H,_⟩ := F.sweep (pin_outer B.right) h ((F.s_other F.hz B F.za).trans F.lt).ne
  exact F.no_triangle (active_sub A.left) F.xa (active_sub B.right)
    (F.base_pin A) (F.base_pin H) (F.base_pin B)

lemma unique (H : LocalReach X D s t f y a b) : z = y := by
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
  have H := MidRay.of F.sign F.face h (F.s_angle F.hz F.xa F.xb F.za F.zb.ge)
    (F.s_angle F.hz F.xa (last_X hx) F.za hzx.ge)
  rcases mem_union.mp F.hb with hv|hr
  · obtain ⟨u,hu,hbu⟩ := active_support hv
    have hux := (F.middle_partner F.hz F.xb H F.xa (last_X hx) (active_sub hu) F.za' hzx.ge F.zb.le
      (F.rest_limit (last_rest F.hz) (active_sub hu)) ((dist_comm _ _).trans hbu)).2
    exact (mem_sdiff.mp (last_rest hx)).2 (mem_pin' (active_sub hu) (last_X hx) hux)
  obtain ⟨u,hu,_,_,hux⟩ := F.inner_focus H F.xa (last_X hx) F.hz hr F.za' hzx.ge
  exact F.lt.not_ge (hux.symm.trans_le ((dist_comm _ _).trans_le (F.last_limit hx (inner_rest hu))))

lemma division (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) :
    MidRay e z a x b ∨ MidRay e z x a b := by
  have h := F.inside hx hzx
  rcases spin_cases F.sign (F.side hx hzx) with k|k
  · exact .inl ⟨F.sign,k,h,F.face,F.s_angle F.hz F.xa F.xb F.za F.zb.ge⟩
  exact .inr ⟨F.sign,k,F.face,h,F.close_acute hzx.ge F.zb.ge (F.rest_limit (last_rest hx) F.xb)⟩

lemma outside (H : MidRay e z x a b) (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) : dist u x = s ∧ dist u b = s := by
  have hu := active_sub B.left
  have hux := (dist_comm _ _).trans_le (F.rest_limit (last_rest hx) hu)
  have hl := F.rest_limit (last_rest F.hz) hu
  exact ⟨(F.s_center H hu (last_X hx) F.za (F.base_pin B) hzx.ge F.zb.ge hux hub hl).1,
    (F.s_center H.rev hu F.xb F.za (F.base_pin B) F.zb.ge hzx.ge hub hux hl).1⟩

end LocalReach
end

-- LocalLeaf
section
namespace LocalRay
variable (G : LocalRay X D s t)
include G

lemma shadow (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hx : x ∈ lastLayer X D s)
    (hy : y ∈ lastLayer X D s) (hza : dist z a = s)
    (hzx : dist z x = t) (hzy : dist z y = t)
    (B : Base (active X D) u a) (huy : dist u y = s)
    (hl : Spin e z a x) (hr : Spin e z x y) (he : e^2=1) : False := by
  have H := MidRay.of he hl hr (G.s_angle hz ha (last_X hx) hza hzx.ge) (G.s_angle hz ha (last_X hy) hza hzy.ge)
  have hzu := G.rest_limit (last_rest hz) (active_sub B.left)
  have hn := (active_ne_rest B.left (last_rest hz)).symm
  have h₁ := G.s_cast hza (G.base_pin B)
  have h₂ := ray_below G.tpos H.span.ac hzy.le hzu huy.ge
  exact (H.tight_force G.tpos (by linarith only [G.tight_t,hzu]) h₁ h₂ hzx.ge hn hzu G.lt.le).not_ge
    ((dist_comm _ _).trans_le (G.rest_limit (last_rest hx) (active_sub B.left)))

end LocalRay

namespace LocalReach
variable (F : LocalReach X D s t e z a b)
include F

lemma leaf_shape (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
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
  obtain ⟨hux,h₁⟩ := F.leaf_shape hx hzx B hub hub'
  obtain ⟨huy,h₂⟩ := F.leaf_shape hy hzy B hub hub'
  rcases hub'.eq_or_lt with h|h
  · exact HighRay.three_eq F.hz B.left (outer_ne_last F.hb hx) (outer_ne_last F.hb hy)
      F.zb hzx hzy h hux huy
  by_contra hn
  rcases spin_cases F.sign (F.two_dirs (last_X hx) (last_X hy) hzx hzy hn) with k|k
  · exact F.shadow F.hz F.xa hx hy F.za hzx hzy B huy (h₁ h) k F.sign
  exact F.shadow F.hz F.xa hy hx F.za hzy hzx B hux (h₂ h) k F.sign

end LocalReach

lemma LocalReach.ratio (F : LocalReach X D s t e z a b) (hx : x ∈ X)
    (hxz : dist z x = t) (h : MidRay e z x a b)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) (hux : dist u x ≤ s) :
    7*(D^2-s^2) < 12*(s^2-t^2) := by
  have hu := active_sub B.left
  have hl := F.rest_limit (last_rest F.hz) hu
  have hd := F.base_pin B
  have h₁ := (F.s_center h hu hx F.za hd hxz.ge F.zb.ge hux hub hl).1
  have h₂ := (F.s_center h.rev hu F.xb F.za hd F.zb.ge hxz.ge hub hux hl).1
  refine F.tight_ratio h.span.bc h₁ h₂ hxz F.zb h.acute ?_ ((dist_comm _ _).trans_le hl)
  linarith only [dist_triangle u z a,F.za,hd]
end

-- LocalSlot
section
namespace JoinS
variable (J : JoinS X D s e z a b) (G : LocalRay X D s t)
variable (hl : z ∈ lastLayer X D s)
include J G hl

lemma small_angled (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) : turn z a x ≠ 0 := by
  intro h
  have hua := G.base_pin B
  have hux := (dist_comm _ _).trans_le (G.rest_limit (last_rest hx) (active_sub B.left))
  obtain ⟨hd,_⟩ := G.collapse J.za hzx hua hux h
    (G.s_angle hl J.ha (last_X hx) J.za hzx.ge)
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
      (G.s_angle hl J.ha J.hb J.za (G.lt.le.trans_eq J.zb.symm))
  have hr := along_eq z u b
  rw [J.zb,hd] at hr
  linarith only [hr,hp,sq_cap hub,sq_pos_of_pos (sub_pos.mpr G.gap)]

lemma small_toward (hx : x ∈ X) (hzx : dist z x = t) (hn : turn z a x ≠ 0)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) (hux : dist u x ≤ s) :
    Spin e z a x := by
  refine (spin_cases J.sign hn).resolve_right ?_
  intro h
  have H := MidRay.of J.sign h J.front (G.s_angle' hl hx J.ha hzx.ge J.za)
    (G.s_angle' hl hx J.hb hzx.ge J.zb)
  exact (G.s_center H.rev (active_sub B.left) J.hb J.za (G.base_pin B)
    (G.lt.le.trans_eq J.zb.symm) hzx.ge hub hux (G.rest_limit J.hz (active_sub B.left))).2.ne J.zb

lemma small_aim (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) : Spin e z a x :=
  J.small_toward G hl (last_X hx) hzx (J.small_angled G hl hx hzx B hub) B hub
    ((dist_comm _ _).trans_le (G.rest_limit (last_rest hx) (active_sub B.left)))

end JoinS

structure LocalSlot (X : Finset Pt) (D s t e : ℝ) (z a b p q : Pt) : Prop
    extends LocalRay X D s t where
  hz : z ∈ lastLayer X D s
  joined : JoinS X D s e z a b
  skip : Jump (outer X D s) e a b p q

namespace LocalSlot
variable (J : LocalSlot X D s t e z a b p q)
include J

lemma rev : LocalSlot X D s t (-e) z b a q p :=
  ⟨J.toLocalRay,J.hz,J.joined.rev,J.skip.rev⟩

lemma pin : Base (active X D) p a :=
  ((J.base_outer J.joined.va).mp J.skip.start.toBase).flip

lemma edge_cap : dist p b ≤ s := by
  apply J.cap _ (active_sub J.pin.left) _ J.joined.hb
  intro h
  exact J.skip.not_bp ((J.base_outer J.pin.left).mpr
    (J.pin_base (active_sub J.pin.left) J.joined.hb h))

lemma aim (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) : Spin e z a x :=
  J.joined.small_aim J.toLocalRay J.hz hx hzx J.pin J.edge_cap

lemma inward (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) : MidRay e z a x b :=
  ⟨J.joined.sign,J.aim hx hzx,spin_neg.mp (J.rev.aim hx hzx),J.joined.front,
    J.s_angle J.hz J.joined.ha J.joined.hb J.joined.za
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
  have hl := (J.s_other J.hz J.pin.flip J.joined.za).le
  have hn := (active_ne_rest J.pin.left J.joined.hz).symm
  have h₁ := J.s_cast J.joined.za (J.base_pin J.pin)
  have h₂ := ray_below J.positive H.span.ac J.joined.zb.le (hl.trans J.lt.le) hpb.ge
  refine J.next (active_sub J.pin.left) (last_X hx)
    ((dist_comm _ _).trans_le (J.rest_limit (last_rest hx) (active_sub J.pin.left)))
    (H.tight_force J.tpos (by linarith only [hl,J.tpos]) ?_ ?_ hzx.ge hn hl le_rfl)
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

end LocalSlot
end
end

end

end Erdos132.First
