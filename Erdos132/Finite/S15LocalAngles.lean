module

public import Erdos132.Finite.S14TwoHeight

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
-- LocalAngles
section
namespace FullClaim
variable (F : FullClaim X D s t a u v b c z w) (G : LocalRay X D s t)
include F G

lemma local_zc : dist z c = t := by
  obtain ⟨x,hx,hvx,hzx⟩ := F.M.exists_t
  rcases G.no_extra F.R hx hvx with rfl|rfl
  · exact (G.lt.ne (hzx.symm.trans F.L.zb)).elim
  exact hzx

lemma local_uc : dist u c = s :=
  F.L.local_forward G F.M F.ne F.R.xc F.R.ac (F.local_zc G)

lemma local_edge : FanEdge X D s a u v b :=
  ⟨F.xu,F.xa,F.xc,F.L.xc,F.ua,F.uc,F.L.ac,F.swap.local_uc G,F.ne.symm,F.L.ne.symm⟩

lemma local_chords : dist a c = dist a b := by
  have hbc : dist b c ≤ s := F.cap _ F.L.xc _ F.R.xc
    (G.no_pentagon F.L.xc F.R.xc F.xc F.xu F.xa ·
      ((dist_comm _ _).trans F.R.ac) F.R.ab F.ua F.L.ac)
  have hn : b ≠ c := fun h => G.lt.ne ((F.local_zc G).symm.trans (h ▸ F.L.zc))
  have h := equal_cross_axis hbc (G.rest_limit F.L.hz F.R.xz)
    G.tpos G.lt hn ((dist_comm _ _).trans F.L.zc) ((dist_comm _ _).trans F.R.zc)
    ((dist_comm _ _).trans (F.swap.local_zc G)) ((dist_comm _ _).trans (F.local_zc G))
    (F.L.zb.trans F.R.zb.symm)
  rw [dist_comm a c,dist_comm a b,h]

lemma local_equation : D^2*deficit (fanAngle (active X D) a) (fanAngle (active X D) u) = D^2-s^2 := by
  have h := (F.local_edge G).length G.toTop
  rw [F.angle,F.L.ends.angle,deficit]
  linarith only [h]

lemma local_angles : fanAngle (active X D) u = fanAngle (active X D) v :=
  F.L.ends.angle_eq F.R.ends (F.local_chords G).symm

lemma local_span (hr : 0 ≤ r) (hr' : r ≤ π) (hh : s < D*cos r) :
    fanAngle (active X D) a + 2*fanAngle (active X D) u + 2*(components X D:ℝ)*r ≤ π := by
  have h₀ : ({a,u,v} : Finset Pt) ⊆ hubs X D := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨F.vu,F.L.hub,F.R.hub⟩
  have h := sum_le_sum_of_subset_of_nonneg h₀ (f:=widthD X D)
    (fun a _ _ => widthD_nonneg a G.pos)
  rw [sum_insert (by simp [F.U.ne,F.V.ne]),sum_insert (by simp [F.ne]),sum_singleton] at h
  have hk := h.trans (le_sub_iff_add_le.mpr (G.span_floor hr hr' hh))
  unfold widthD at hk
  rw [← F.local_angles G] at hk
  apply le_of_mul_le_mul_left _ G.pos
  linarith only [hk]

end FullClaim

lemma deficit_peak {α β : ℝ} : deficit β α ≤ sin (β/2+α)^2 := by
  have h := cos_two_mul' (β/2)
  rw [show 2*(β/2) = β by ring] at h
  rw [deficit_sin]
  linarith only [h,sin_sq_add_cos_sq (β/2),sq_nonneg (sin (β/2+α)-2*sin (β/2))]

lemma FullClaim.major (F : FullClaim X D s t a u v b c z w) (G : LocalRay X D s t)
    (hj : 2 ≤ components X D) : 3*D^2 ≤ 4*s^2 := by
  by_contra! h
  have hd := G.pos
  have h₀ : s < D*cos (π/6) := by
    rw [cos_pi_div_six]
    apply (sq_lt_sq₀ G.positive.le (by positivity)).mp
    rw [mul_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [h]
  have hh := F.local_span G (by positivity) (by linarith only [pi_pos]) h₀
  have h₁ : fanAngle (active X D) a/2 + fanAngle (active X D) u ≤ π/6 := by
    have hj' : (2:ℝ) ≤ components X D := by exact_mod_cast hj
    linarith only [hh,mul_le_mul_of_nonneg_right hj' pi_pos.le]
  have h₂ := sin_le_sin_of_le_of_le_pi_div_two (by
    linarith only [pi_pos,F.toFanEnds.angles.1,F.L.ends.angles.1]) (by linarith only [pi_pos]) h₁
  rw [sin_pi_div_six] at h₂
  have h₃ : 0 ≤ sin (fanAngle (active X D) a/2 + fanAngle (active X D) u) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith only [F.toFanEnds.angles.1,F.L.ends.angles.1])
      (by linarith only [h₁,pi_pos])
  have hk := deficit_peak.trans ((sq_le_sq₀ h₃ (by norm_num)).mpr h₂)
  linarith only [h,F.local_equation G,mul_le_mul_of_nonneg_left hk (sq_nonneg D)]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- SixTriangle
section
namespace Top
variable (T : Top X D s)
include T

lemma six_triangle (hj : components X D = 2) (hs : (hubs X D).card + isolatedD X D = 4) (hi : isolatedD X D ≤ 1) (ha : a ∈ active X D) (hb : b ∈ active X D) (hc : c ∈ active X D)
    (hab : dist a b = D) (hac : s ≤ dist a c) (hbc : s ≤ dist b c) :
    False := by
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
  have h₀ := (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) le_rfl))))
  have h₁ := T.spine_size
  rw [T.spine_degree ha,T.spine_degree hb,T.spine_degree hc] at h₀
  have H : a ∈ hubs X D ∧ b ∈ hubs X D ∧ c ∈ hubs X D ∧ isolatedD X D = 1 := by
    split at h₀ <;> split at h₀ <;> split at h₀ <;> simp_all only [true_and] <;> omega
  have hh : isolatedD X D = 0 := by
    apply empty_mult T.pos
    intro u hu v hv huv
    have h : u ∈ spine X D := T.leaf_neighbor hv (active_sub (tipsD_sub hu)) ((dist_comm _ _).trans huv)
    have k {p : Pt} (hp : p ∈ hubs X D) (hpu : dist p u = D) : False :=
      (mem_sdiff.mp hv).2 ((tipsD_unique hu (hubs_X hp) (active_sub (tipsD_sub hv))
        ((dist_comm _ _).trans hpu) huv) ▸ hp)
    have h' := sub h
    simp only [S,mem_insert,mem_union,mem_shell,h,true_and] at h'
    rcases h' with rfl|(ha'|hb')|hc'
    · exact (mem_sdiff.mp hu).2 H.2.2.1
    · exact k H.1 ha'
    · exact k H.2.1 hb'
    exact k H.2.2.1 hc'
  omega

end Top

lemma Third.six_mixed (G : Third X D s t) (hj : components X D = 2)
    (hs : (hubs X D).card + isolatedD X D = 4) (hi : isolatedD X D ≤ 1)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : dist a b = D) (hac : dist a c = s) : dist b c ≤ t := by
  apply G.cap_t hb hc
  by_contra! hbc
  by_cases hv : c ∈ active X D
  · exact G.six_triangle hj hs hi (mem_pin ha hb hab) (mem_pin' ha hb hab) hv hab hac.ge hbc
  have h' := mem_rest.mpr ⟨hc,hv⟩
  exact G.no_both h' ha hb hab ((dist_comm _ _).trans hac)
    ((G.rest_limit h' hb).antisymm (hbc.trans_eq (dist_comm _ _)))
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

open Real
-- SixAngles
section
lemma FanEnds.pair_deficit (F : FanEnds X D s a b c) (K : FanEnds X D s b a d) :
    D^2-s^2 ≤ D^2*deficit (fanAngle (active X D) a) (fanAngle (active X D) b) := by
  have L : FanEdge X D (dist c d) a b c d :=
    ⟨F.xu,F.xa,F.xc,K.xc,F.ua,F.uc,K.uc,rfl,F.ne.symm,K.ne.symm⟩
  have h : dist c d^2 = D^2*(3 - 2*cos (fanAngle (active X D) a) -
      2*cos (fanAngle (active X D) b) +
      2*cos (fanAngle (active X D) a+fanAngle (active X D) b)) := by
    rw [F.angle,K.angle]
    exact L.length F.toTop
  unfold deficit
  linarith only [h,sq_cap (F.diagonal K)]

lemma Top.three_span (G : Top X D s) (F : FanEnds X D s a u v)
    (hu : u ∈ hubs X D) (hv : v ∈ hubs X D) (hr : 0 ≤ r) (hr' : r ≤ π) (hh : s < D*cos r) :
    fanAngle (active X D) a + fanAngle (active X D) u + fanAngle (active X D) v +
      2*(components X D:ℝ)*r ≤ π := by
  have h₀ : ({a,u,v} : Finset Pt) ⊆ hubs X D := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨F.vu,hu,hv⟩
  have h := sum_le_sum_of_subset_of_nonneg h₀ (f:=widthD X D)
    (fun a _ _ => widthD_nonneg a G.pos)
  rw [sum_insert (by simp [F.U.ne,F.V.ne]),sum_insert (by simp [F.ne]),sum_singleton] at h
  have hk := h.trans (le_sub_iff_add_le.mpr (G.span_floor hr hr' hh))
  unfold widthD at hk
  apply le_of_mul_le_mul_left _ G.pos
  linarith only [hk]

lemma Top.major_of_three (G : Top X D s) (F : FanEnds X D s a u v)
    (hu : u ∈ hubs X D) (hv : v ∈ hubs X D) (hj : 2 ≤ components X D)
    (hα : fanAngle (active X D) u ≤ fanAngle (active X D) v) : 3*D^2 ≤ 4*s^2 := by
  obtain ⟨b,K⟩ := G.another_end hu (G.hub_visible F.vu ((dist_comm _ _).trans F.ua))
  by_contra! h
  have hd := G.pos
  have h₀ : s < D*cos (π/6) := by
    rw [cos_pi_div_six]
    apply (sq_lt_sq₀ G.positive.le (by positivity)).mp
    rw [mul_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [h]
  have hh := G.three_span F hu hv (by positivity) (by linarith only [pi_pos]) h₀
  have h₁ : fanAngle (active X D) a/2 + fanAngle (active X D) u ≤ π/6 := by
    have hj' : (2:ℝ) ≤ components X D := by exact_mod_cast hj
    linarith only [hh,hα,mul_le_mul_of_nonneg_right hj' pi_pos.le]
  have h₂ := sin_le_sin_of_le_of_le_pi_div_two (by
    linarith only [pi_pos,F.angles.1,K.angles.1]) (by linarith only [pi_pos]) h₁
  rw [sin_pi_div_six] at h₂
  have h₃ : 0 ≤ sin (fanAngle (active X D) a/2 + fanAngle (active X D) u) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith only [F.angles.1,K.angles.1])
      (by linarith only [h₁,pi_pos])
  have hk := deficit_peak.trans ((sq_le_sq₀ h₃ (by norm_num)).mpr h₂)
  linarith only [h,F.pair_deficit K,mul_le_mul_of_nonneg_left hk (sq_nonneg D)]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- SixField
section
namespace HighThird
variable (G : HighThird X D s t) (hj : 2 ≤ components X D)
  (hs : 6 ≤ (hubs X D).card + components X D + isolatedD X D)
include G hj hs

lemma hub_total_two : distMult (hubs X D) D = 2 := by
  have := G.few_components
  have := G.hub_edges
  have := G.six_edges
  omega

lemma three_hubs : ∃ a u v, FanEnds X D s a u v ∧ u ∈ hubs X D ∧ v ∈ hubs X D := by
  obtain ⟨a,H⟩ := G.hub_center hj
  have k := G.hub_total_two hj hs
  have ha : a ∈ hubs X D := by
    by_contra hn
    have h₀ : distMult (hubs X D) D = 0 := by
      apply empty_mult G.pos
      intro u hu v hv huv
      exact (H hu hv huv).elim (fun h => hn (h ▸ hu)) (fun h => hn (h ▸ hv))
    omega
  have H' : VertexCoverD (hubs X D) D {a} := fun _ _ hu hv huv => by
    simp only [mem_singleton];exact H hu hv huv
  have h := H'.edge_count G.pos (singleton_subset_iff.mpr ha)
  rw [betweenCount,sum_singleton] at h
  obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp (show 1 < (shell (hubs X D) a D).card by omega)
  obtain ⟨hu,hau⟩ := mem_shell.mp hu
  obtain ⟨hv,hav⟩ := mem_shell.mp hv
  exact ⟨a,u,v,G.fan_hubs hu hv (hubs_X ha) hau hav hn,hu,hv⟩

lemma six_major : 3*D^2 ≤ 4*s^2 := by
  obtain ⟨a,u,v,F,hu,hv⟩ := G.three_hubs hj hs
  rcases le_total (fanAngle (active X D) u) (fanAngle (active X D) v) with h|h
  · exact G.major_of_three F hu hv hj h
  exact G.major_of_three F.rev hv hu hj h

lemma six_field : HighField X D s t := by
  have h := G.six_major hj hs
  have hj' := G.few_components
  have hk := G.six_edges
  have hi := G.isolated_lt G.has_hub
  have hd := G.pos
  have hh : 0.866*D ≤ s := (sq_le_sq₀ (by positivity) G.positive.le).mp
    (by linarith only [h,sq_nonneg D])
  have hw : D^2 ≤ 2*t^2 := by
    have h₁ : 0.732*D ≤ t := by linarith only [hh,G.height]
    linarith only [(sq_le_sq₀ (by positivity) G.tpos.le).mpr h₁,sq_nonneg D]
  exact ⟨⟨G,h,hw,fun _ _ _ => G.six_mixed (by omega) (by omega) (by omega)⟩,
    fun _ _ _ => G.room_six hs⟩

lemma six_weak (M : Minimal X l) : WeakField X D s t l :=
  ⟨⟨G.six_field hj hs,M⟩,G.weak_min M,(G.six_field hj hs).sparse_six hj hs⟩

end HighThird
end

-- SharpLayers
section
structure WeakSharp (X : Finset Pt) (D s t l : ℝ) : Prop extends WeakField X D s t l where
  scale : D^2 < 2*t^2-t*l

namespace WeakSharp
variable (L : WeakSharp X D s t l)
include L

lemma scale_at {w : ℝ} (hr : t ≤ r) (hw : t ≤ w) : D^2 < r^2+w^2-r*l := by
  have h₁ := (sq_le_sq₀ L.tpos.le (L.tpos.le.trans hw)).mpr hw
  linarith only [L.scale,h₁,mul_nonneg (sub_nonneg.mpr hr)
    (show 0 ≤ r+t-l by linarith only [L.lengths,L.tpos,hr])]

lemma dot {w : ℝ} (hr : t ≤ r) (hw : t ≤ w)
    (hp : p ∈ X) (ha : a ∈ X) (hxy : dist x y = l) (hxp : dist x p = r)
    (hyp : dist y p ≤ r) (hxa : dist x a ≤ w) (hya : dist y a = w) :
    0 < turn x y p * turn x y a :=
  contact_dot L.M.pos (L.lengths.trans_le hr) (L.lengths.le.trans hw)
    (L.scale_at hr hw) (by linarith only [L.scale_at hw hr]) hxy hxp hyp hxa hya
    (L.bound _ hp _ ha)

lemma available (hx : x ∈ rest X D) (hy : y ∈ rest X D) (ha : a ∈ X) (hb : b ∈ X)
    (hn : a ≠ b) (hya : dist y a = t) (hyb : dist y b = t) :
    dist x a ≤ t ∨ dist x b ≤ t := by
  by_contra! hh
  exact L.no_shared hx hy ha hb hn hya hyb
    (L.next (rest_sub hx) ha (L.rest_limit hx ha) hh.1)
    (L.next (rest_sub hx) hb (L.rest_limit hx hb) hh.2)

lemma dot_both (hx : x ∈ rest X D) (hy : y ∈ rest X D) (hp : p ∈ X)
    (ha : a ∈ X) (hb : b ∈ X) (hn : a ≠ b)
    (hxp : t ≤ dist x p) (_hx' : InDisks X (dist x p) x)
    (hyp : dist y p ≤ dist x p) (hya : dist y a = t) (hyb : dist y b = t)
    (hxy : dist x y = l) :
    0 < turn x y p * turn x y a := by
  by_cases h : dist x a ≤ t
  · exact L.dot hxp le_rfl hp ha hxy rfl hyp h hya
  have hxa := L.next (rest_sub hx) ha (L.rest_limit hx ha) (lt_of_not_ge h)
  have hxb := (L.available hx hy ha hb hn hya hyb).resolve_left h
  have hyx := (dist_comm _ _).trans hxy
  have h₁ := L.dot le_rfl hxp hb hp hyx hyb hxb hyp rfl
  have h₂ := L.dot le_rfl L.lt.le hb ha hyx hyb hxb (hya.trans_le L.lt.le) hxa
  rw [turn_rev y x b,turn_rev y x p,neg_mul_neg] at h₁
  rw [turn_rev y x b,turn_rev y x a,neg_mul_neg] at h₂
  obtain ⟨e,he,hb'⟩ := dir_of_ne (left_ne_zero_of_mul h₁.ne')
  exact signed_product he (transfer_sign he hb' h₁) (transfer_sign he hb' h₂)

omit L in
lemma point_contact (hy : y ∈ boundaryPts X X D s t) :
    (∃ a ∈ X, dist y a = s) ∨
    ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ dist y a = t ∧ dist y b = t := by
  rcases mem_union.mp hy with h|h
  · exact Or.inl (mem_active.mp (mem_rim.mp h).2).2
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp (mem_heavy.mp h).2
  exact Or.inr ⟨a,shell_sub ha,b,shell_sub hb,hne,(mem_shell.mp ha).2,(mem_shell.mp hb).2⟩

lemma support_side (hx : x ∈ rest X D) (hy : y ∈ boundaryPts X X D s t) (hp : p ∈ X)
    (hxp : t ≤ dist x p) (hx' : InDisks X (dist x p) x)
    (hyp : dist y p ≤ dist x p) (hxy : dist x y = l) : turn x y p ≠ 0 := by
  rcases point_contact hy with ⟨a,ha,e⟩|⟨a,ha,b,hb,hn,hya,hyb⟩
  · exact left_ne_zero_of_mul
      (L.dot hxp L.lt.le hp ha hxy rfl hyp (L.rest_limit hx ha) e).ne'
  exact left_ne_zero_of_mul
    (L.dot_both hx (boundary_sub hy) hp ha hb hn hxp hx' hyp hya hyb hxy).ne'

lemma far_contact {w : ℝ} (he : e^2 = 1) (hp : p ∈ X) (ha : a ∈ X)
    (hr : t ≤ dist x p) (hw : t ≤ w) (hya : dist y a = w)
    (hxy : dist x y = l) (hxz : dist x z = l)
    (hyp : dist y p ≤ dist x p) (hzp : dist z p ≤ dist x p)
    (h : 0 < turn x y p*turn x y a) (h₁ : 0 < e*turn x y p)
    (h₂ : 0 < e*turn x z y) : w < dist z a := by
  have hh := ray_weight_pos L.M.pos (L.lengths.trans_le hw) rfl (L.bound _ hp _ ha)
    (show w-l ≤ dist x a by linarith only [hya,dist_triangle y x a,hxy,dist_comm y x])
    (by linarith only [L.scale_at hw hr])
  exact hya.symm.trans_lt (ray_farther L.M.pos he hxy hxz hyp hzp hh h₂ (transfer_sign he h₁ h))

lemma extreme (he : e^2 = 1) (hx : x ∈ rest X D) (hy : y ∈ boundaryPts X X D s t)
    (hz : z ∈ rest X D) (hp : p ∈ X)
    (hxp : t ≤ dist x p) (hx' : InDisks X (dist x p) x)
    (hxy : dist x y = l) (hxz : dist x z = l)
    (hyp : dist y p ≤ dist x p) (hzp : dist z p ≤ dist x p)
    (h₁ : 0 < e*turn x y p) (h₂ : 0 < e*turn x z y) : False := by
  rcases point_contact hy with ⟨a,ha,e⟩|⟨a,ha,b,hb,hn,hya,hyb⟩
  · exact (L.rest_limit hz ha).not_gt
      (L.far_contact he hp ha hxp L.lt.le e hxy hxz hyp hzp
        (L.dot hxp L.lt.le hp ha hxy rfl hyp (L.rest_limit hx ha) e) h₁ h₂)
  have hu := boundary_sub hy
  have h₃ := L.far_contact he hp ha hxp le_rfl hya hxy hxz hyp hzp
    (L.dot_both hx hu hp ha hb hn hxp hx' hyp hya hyb hxy) h₁ h₂
  have h₄ := L.far_contact he hp hb hxp le_rfl hyb hxy hxz hyp hzp
    (L.dot_both hx hu hp hb ha hn.symm hxp hx' hyp hyb hya hxy) h₁ h₂
  exact (L.available hz hu ha hb hn hya hyb).elim h₃.not_ge h₄.not_ge

lemma single_side (he : e^2 = 1) (hx : x ∈ rest X D) (hp : p ∈ X)
    (hxp : t ≤ dist x p) (hx' : InDisks X (dist x p) x)
    (hy : y ∈ shell (boundaryPts X X D s t) x l)
    (hz : z ∈ shell (boundaryPts X X D s t) x l)
    (hyp : dist y p ≤ dist x p) (hzp : dist z p ≤ dist x p)
    (h : 0 < e*turn x y p) (k : 0 < e*turn x z p) : y = z := by
  by_contra hn
  obtain ⟨hy,hxy⟩ := mem_shell.mp hy
  obtain ⟨hz,hxz⟩ := mem_shell.mp hz
  have hh := same_side_ne L.M.pos hxy hxz (signed_product he h k) hn
  rcases (mul_ne_zero (show e ≠ 0 by rintro rfl;norm_num at he) hh).lt_or_gt with hu|hu
  · exact L.extreme he hx hy (boundary_sub hz) hp hxp hx' hxy hxz hyp hzp h
      (by rwa [turn_swap,mul_neg,neg_pos])
  exact L.extreme he hx hz (boundary_sub hy) hp hxp hx' hxz hxy hzp hyp k hu

lemma first_two {W : Finset Pt} (hx : x ∈ rest X D) (hp : p ∈ X)
    (hxp : t ≤ dist x p) (hx' : InDisks X (dist x p) x)
    (hs : W ⊆ shell (boundaryPts X X D s t) x l)
    (hd : ∀ y ∈ W, dist y p ≤ dist x p) : W.card ≤ 2 := by
  apply two_signed (fun y e => 0 < e*turn x y p)
  · intro y hy
    obtain ⟨hy',hxy⟩ := mem_shell.mp (hs hy)
    exact dir_of_ne (L.support_side hx hy' hp hxp hx' (hd _ hy) hxy)
  intro y hy z hz e he h k
  exact L.single_side he hx hp hxp hx' (hs hy) (hs hz) (hd _ hy) (hd _ hz) h k

lemma rim_two (hx : x ∈ rim X D s) :
    (shell (boundaryPts X X D s t) x l).card ≤ 2 := by
  obtain ⟨p,hp,hxp⟩ := (mem_active.mp (mem_rim.mp hx).2).2
  exact L.first_two (rim_sub hx) hp (L.lt.le.trans_eq hxp.symm)
    (by rw [hxp];exact fun _ ha => L.rest_limit (rim_sub hx) ha) (Subset.refl _)
    (fun _ hy => (L.rest_limit (boundary_sub (shell_sub hy))
      hp).trans_eq hxp.symm)

lemma side_contacts (hx : x ∈ unused X D s) (hy : y ∈ boundaryPts X X D s t)
    (hp : p ∈ X) (hq : q ∈ X) (hxp : dist x p = t) (hxq : dist x q = t)
    (hyp : dist y p ≤ t) (hxy : dist x y = l) : 0 < turn x y p * turn x y q := by
  have hq' := L.unused_le hx hq
  by_cases h : dist y q ≤ t
  · obtain ⟨a,ha,hya⟩ : ∃ a ∈ X, t ≤ dist y a := by
      rcases point_contact hy with ⟨a,ha,e⟩|⟨a,ha,b,_,_,e,_⟩
      · exact ⟨a,ha,L.lt.le.trans_eq e.symm⟩
      exact ⟨a,ha,e.ge⟩
    have hh := (L.unused_le hx ha).trans hya
    have h₁ := L.dot le_rfl hya hp ha hxy hxp hyp hh rfl
    have h₂ := L.dot le_rfl hya hq ha hxy hxq h hh rfl
    obtain ⟨e,he,h'⟩ := dir_of_ne (left_ne_zero_of_mul h₁.ne')
    exact signed_product he h' (transfer_sign he (transfer_sign he h' h₁) (by rw [mul_comm]; exact h₂))
  have he := L.next (rest_sub (boundary_sub hy)) hq
    (L.rest_limit (boundary_sub hy) hq) (lt_of_not_ge h)
  exact L.dot le_rfl L.lt.le hp hq hxy hxp hyp (hq'.trans L.lt.le) he

lemma nearest_one (hx : x ∈ unused X D s) (hp : p ∈ X) (hq : q ∈ X)
    (hn : p ≠ q) (hxp : dist x p = t) (hxq : dist x q = t) :
    ((shell (boundaryPts X X D s t) x l).filter (fun y => dist y p ≤ dist y q)).card ≤ 1 := by
  have ht : turn x p q ≠ 0 := by
    intro h
    have hh := coords x p q
    have he := along_eq x p q
    rw [hxp,hxq,h] at hh
    rw [hxp,hxq] at he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show along x p q^2 = (t^2)^2 by
      linarith only [hh]) with h|h
    · linarith only [he,h,sq_pos_of_pos (dist_pos.mpr hn)]
    linarith only [he,h,L.scale,sq_cap (L.bound _ hp _ hq),
      mul_pos L.tpos L.M.pos,sq_nonneg t]
  obtain ⟨e,he,ht⟩ := dir_of_ne ht
  have get {y : Pt} (hy : y ∈ shell (boundaryPts X X D s t) x l) (h : dist y p ≤ dist y q) :
      dist y p ≤ dist x p ∧ 0 < e*turn x y p := by
    obtain ⟨hy,hxy⟩ := mem_shell.mp hy
    have hh := L.available (boundary_sub hy) (unused_sub hx) hp hq hn hxp hxq
    have h' : dist y p ≤ t := hh.elim id (fun h' => h.trans h')
    exact ⟨h'.trans_eq hxp.symm,closer_signed L.tpos hxp hxq hn he ht
      (L.side_contacts hx hy hp hq hxp hxq h' hxy) h⟩
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  exact L.single_side he (unused_sub hx) hp hxp.ge (by rw [hxp];exact fun _ ha => L.unused_le hx ha)
    hy hz (get hy hy').1 (get hz hz').1 (get hy hy').2 (get hz hz').2

lemma boundary_two (hx : x ∈ boundaryPts X X D s t) :
    (shell (boundaryPts X X D s t) x l).card ≤ 2 := by
  rcases mem_union.mp hx with hx|hx
  · exact L.rim_two hx
  obtain ⟨hu,h⟩ := mem_heavy.mp hx
  obtain ⟨p,hp,q,hq,hn⟩ := one_lt_card.mp h
  obtain ⟨hp,hxp⟩ := mem_shell.mp hp
  obtain ⟨hq,hxq⟩ := mem_shell.mp hq
  let W := shell (boundaryPts X X D s t) x l
  have hh : W ⊆ (W.filter fun y => dist y p ≤ dist y q) ∪ (W.filter fun y => dist y q ≤ dist y p) :=
    fun y hy => mem_union.mpr ((le_total (dist y p) (dist y q)).imp
      (fun h => mem_filter.mpr ⟨hy,h⟩) (fun h => mem_filter.mpr ⟨hy,h⟩))
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add
    (L.nearest_one hu hp hq hn hxp hxq) (L.nearest_one hu hq hp hn.symm hxq hxp)))

lemma boundary_edges : distMult (boundaryPts X X D s t) l ≤ (boundaryPts X X D s t).card := by
  have := cap_mult L.M.pos (fun _ hx => L.boundary_two hx)
  omega

lemma single_four (hx : x ∈ oneT X X D s t) : (shell (boundaryPts X X D s t) x l).card ≤ 4 := by
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (shell X x t).card by omega)
  obtain ⟨hp,hxp⟩ := mem_shell.mp hp
  let W := shell (boundaryPts X X D s t) x l
  have h₁ : (W.filter (fun y => dist y p ≤ t)).card ≤ 2 :=
    L.first_two (unused_sub hx) hp hxp.ge (by rw [hxp];exact fun _ ha => L.unused_le hx ha)
      (filter_subset _ _) (fun _ hy => (mem_filter.mp hy).2.trans_eq hxp.symm)
  have h₂ : (W.filter (fun y => ¬ dist y p ≤ t)).card ≤ 2 := by
    apply circles_bound (ne_of_length hxp L.tpos) (r:=l) (s:=s)
    · exact fun _ hy => (mem_shell.mp (mem_filter.mp hy).1).2
    intro y hy
    obtain ⟨hy,hh⟩ := mem_filter.mp hy
    have hr := boundary_sub (shell_sub hy)
    exact (dist_comm _ _).trans (L.next (rest_sub hr) hp
      (L.rest_limit hr hp) (lt_of_not_ge hh))
  have := card_filter_add_card_filter_not (s:=W) (fun y => dist y p ≤ t)
  change W.card ≤ 4
  omega

lemma short_with_loss :
    distMult (rest X D) l + (boundaryPts X X D s t).card ≤ distMult (boundaryPts X X D s t) l +
      (rest X D).card + 3*(oneT X X D s t).card +
      (oneT X X D s t).card.choose 2 + 5*(zeroT X X D s t).card := by
  have h := erase_short L.M
    (zero_sub.trans unused_sub : zeroT X X D s t ⊆ rest X D) rest_sub
  have hh := split_mult (first_sub (X:=X) (C:=X) (D:=D) (s:=s) (t:=t)) L.M.pos
  rw [remainder_eq] at hh
  have := bound_between (fun _ hx => L.single_four hx)
  have := mult_all (W:=oneT X X D s t) l
  have := boundary_size (X:=X) (C:=X) (D:=D) (s:=s) (t:=t)
  omega

lemma no_loss (hz : (zeroT X X D s t).card = 0) (ho : (oneT X X D s t).card = 0) :
    distMult (rest X D) l ≤ (rest X D).card := by
  have h := L.short_with_loss
  rw [hz,ho,show Nat.choose 0 2 = 0 by decide] at h
  have := L.boundary_edges
  omega

end WeakSharp
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- SixScale
section
namespace FullClaim
variable (F : FullClaim X D s t a u v b c z w) (G : HighField X D s t)
  (hj : 2 ≤ components X D) (hs : s ≤ 0.875*D)
include F G hj hs

lemma angle_six : widthD X D u < 0.43*D := by
  have h₀ : (0.875:ℝ) < cos 0.505 := by
    linarith only [cos_quarter_est (by norm_num : (0:ℝ) ≤ 0.505) (by norm_num)]
  have h := F.local_span G.local_ray (by norm_num : (0:ℝ) ≤ 0.505)
    (by linarith only [pi_gt_three]) (by linarith only [hs,mul_lt_mul_of_pos_left h₀ G.pos])
  have hj' : (2:ℝ) ≤ components X D := by exact_mod_cast hj
  have hua := F.L.ends.angles
  have hh : fanAngle (active X D) a + 2*fanAngle (active X D) u ≤ 1.122 := by
    linarith only [h,hj',pi_lt_d20]
  have hl : 0.234375 ≤ deficit (fanAngle (active X D) a) (fanAngle (active X D) u) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos G.pos)
    linarith only [F.local_equation G.local_ray,(sq_le_sq₀ G.positive.le
      (G.positive.le.trans hs)).mpr hs]
  have hk := hl.trans (deficit_upper F.toFanEnds.angles.1.le hua.1.le
    (by linarith only [hua.2,pi_pos]))
  have hu : fanAngle (active X D) u < 0.43 := by
    by_contra! hn
    linarith only [hk,mul_le_mul_of_nonneg_right hh hua.1.le,
      sq_nonneg (fanAngle (active X D) u-0.43),hn]
  unfold widthD
  linarith only [mul_lt_mul_of_pos_left hu G.pos]

lemma six_ratio : 7*(D^2-s^2) < 12*(s^2-t^2) := by
  by_contra! h
  have hh := G.profile_width (F.left_profile G) h
  unfold broadWidth at hh
  linarith only [F.angle_six G hj hs,hh,G.slant,G.pos]

lemma small_length : dist u z < 0.138*D := by
  obtain ⟨p,hp,_,h₁,h₂,_⟩ := F.L.height_param
  have hd := G.pos
  have hd' := dist_nonneg (x:=u) (y:=z)
  have hc := (sq_lt_sq₀ dist_nonneg (show 0 ≤ 0.43*D by positivity)).mpr
    (F.L.ends.chord.trans_lt (F.angle_six G hj hs))
  have hp' : 1.953*D ≤ 2*p := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [h₁,hc,sq_nonneg D]
  have hu : dist u z < 0.157*D := by linarith only [F.L.thin.fraction,G.lower,G.pos]
  by_contra! hn
  linarith only [h₂,G.major,mul_le_mul_of_nonneg_right hp' hd',
    mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hu.le),
    mul_le_mul_of_nonneg_right hn hd.le,sq_pos_of_pos hd]

end FullClaim

lemma WeakField.claim_scale (G : WeakField X D s t l) (hj : 2 ≤ components X D)
    (hc : (claims X D s t).Nonempty) : D^2 < 2*t^2-t*l := by
  by_cases hs : 0.875*D < s
  · exact G.scale_above (by linarith only [hs,G.height])
  obtain ⟨a,ha⟩ := hc
  obtain ⟨u,v,b,c,z,w,F⟩ := G.full_claim ha
  have hl := (G.M.le F.L.xa F.L.xz F.L.az).trans_lt (F.small_length G.toHighField hj (le_of_not_gt hs))
  have hd := G.pos
  have ht : 0.7432*D < t := by
    have hr : √3 ≤ 1.733 := by
      nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3]
    by_contra! hn
    have h₁ := mul_le_mul (mul_le_mul hr hn G.tpos.le (by norm_num)) hl.le G.M.pos.le
      (by positivity)
    linarith only [h₁,G.major,G.weak,(sq_le_sq₀ G.tpos.le (by positivity)).mpr hn,
      (sq_le_sq₀ G.M.pos.le (by positivity)).mpr hl.le,sq_pos_of_pos hd]
  linarith only [mul_lt_mul_of_pos_left hl G.tpos,
    mul_pos (sub_pos.mpr ht) (show 0 < t+0.7432*D-0.069*D by linarith only [ht,hd]),sq_pos_of_pos hd]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- LinkedTerminals
section
def linkedEnds (X : Finset Pt) (D : ℝ) :=
  (terminalDirs X D).filter fun o => o.1 ∈ active (hubs X D) D

lemma linkedEnds_sub : linkedEnds X D ⊆ terminalDirs X D := filter_subset _ _

lemma Top.linked_count (T : Top X D s) :
    (linkedEnds X D).card + 2*distMult (hubs X D) D = 2*(active (hubs X D) D).card := by
  have h := sum_fanDirs X D (fun o => flagN (o.1 ∈ active (hubs X D) D))
  have h₁ : ((fanDirs X D).filter fun o => o.1 ∈ active (hubs X D) D) =
      linkedEnds X D ∪ links (hubs X D) (hubs X D) D := by
    rw [T.fanDirs_split,filter_union,linkedEnds]
    congr 1
    apply filter_eq_self.mpr
    intro o ho
    obtain ⟨ha,hb,hab⟩ := mem_links.mp ho
    exact mem_pin ha hb hab
  have h₂ : Disjoint (linkedEnds X D) (links (hubs X D) (hubs X D) D) :=
    (fanDirs_disjoint X D).mono_left linkedEnds_sub
  rw [flags_card,h₁,card_union_of_disjoint h₂,links_twice _ T.pos] at h
  simp only [sum_const,smul_eq_mul] at h
  rw [sum_congr rfl (fun u hu => congrArg (fun n => n * flagN (u ∈ active (hubs X D) D))
    (T.ends_card hu)),← mul_sum,flags_card,filter_mem_eq_inter,inter_eq_right.mpr active_sub] at h
  exact h

lemma HighThird.linked_two (G : HighThird X D s t) (hj : 2 ≤ components X D) :
    (linkedEnds X D).card ≤ 2 := by
  obtain ⟨x,H⟩ := G.hub_center hj
  have h := G.linked_count
  by_cases hx : x ∈ hubs X D
  · have hc : active (hubs X D) D ⊆ insert x (shell (hubs X D) x D) := by
      intro a ha
      obtain ⟨b,hb,hab⟩ := active_support ha
      rcases H (active_sub ha) (active_sub hb) hab with rfl|rfl
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_shell.mpr ⟨active_sub ha,(dist_comm _ _).trans hab⟩)
    have hk := between_double_le (singleton_subset_iff.mpr hx) G.pos
    rw [betweenCount,sum_singleton] at hk
    have : distMult ({x} : Finset Pt) D = 0 := by
      apply empty_mult G.pos
      simp [G.pos.ne]
    have := (card_le_card hc).trans (card_insert_le _ _)
    omega
  have hc : active (hubs X D) D = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨b,hb,hab⟩ := active_support ha
    exact (H (active_sub ha) (active_sub hb) hab).elim
      (fun k => hx (k ▸ active_sub ha)) (fun k => hx (k ▸ active_sub hb))
  rw [hc,card_empty] at h
  omega

lemma CenterEnd.linked (H : CenterEnd X D s t a b) (G : Top X D s)
    (hi : isolatedD X D = 0) (S : Seam (outer X D s) e a b) : (a,b) ∈ linkedEnds X D := by
  have K := (G.seam_outer H.pins.1).mp S
  have hh : a ∈ hubs X D := by
    by_contra hn
    have h := mult_nonzero G.pos (show a ∈ tipsD X D from mem_sdiff.mpr ⟨H.pins.1,hn⟩)
      H.pins.2 (G.base_pin K.toBase)
    unfold isolatedD at hi
    omega
  obtain ⟨c,L⟩ := G.pins_paired.tip (sign_neg S.sign) H.pins.1
  exact mem_filter.mpr ⟨mem_terminalDirs.mpr
    ⟨mem_fanDirs.mpr ⟨hh,G.tip_visible K.toTip L⟩,H.pins.2⟩,H.link hh⟩
end

-- LinkPaid
section
def linkFee (X : Finset Pt) (D : ℝ) (a b : Pt) :=
  flagN ((a,b) ∈ linkedEnds X D) + flagN ((b,a) ∈ linkedEnds X D)

lemma linkFee_swap (X : Finset Pt) (D : ℝ) (a b : Pt) : linkFee X D a b = linkFee X D b a :=
  Nat.add_comm _ _

lemma CenterEnd.pays (H : CenterEnd X D s t a b) (G : Top X D s)
    (hi : isolatedD X D = 0) (S : Seam (outer X D s) e a b) : linkFee X D a b = 1 := by
  have h := H.linked G hi S
  have k : (b,a) ∉ linkedEnds X D := fun hb => (mem_sdiff.mp H.pins.2).2
    (mem_fanDirs.mp (mem_terminalDirs.mp (linkedEnds_sub hb)).1).1
  rw [linkFee,flagN_of h,flagN_off k,add_zero]

def LinkPaid (X : Finset Pt) (D s t e : ℝ) (a p b q : Pt) : Prop :=
  localSlotCost X D s t e a p + localSlotCost X D s t e b q +
    endCost X D s t a b + endCost X D s t p q ≤
  flagN (a ∈ active X D) + flagN (p ∈ active X D) + flagN (b ∈ active X D) + flagN (q ∈ active X D) +
    2*flagN (dist b p < t) + 2*flagN (dist a q < t) + linkFee X D a b + linkFee X D p q

lemma LinkPaid.swap (H : LinkPaid X D s t e a p b q) : LinkPaid X D s t e b q a p := by
  unfold LinkPaid at *
  rw [endCost_swap X D s t b,endCost_swap X D s t q,linkFee_swap X D b,linkFee_swap X D q]
  omega

lemma center_link_cap (G : Top X D s) (hi : isolatedD X D = 0) (S : Seam (outer X D s) e a b) (t : ℝ) :
    flagN (CenterEnd X D s t a b) + flagN (CenterEnd X D s t b a) + endCost X D s t a b ≤
      flagN (a ∈ active X D) + flagN (b ∈ active X D) + linkFee X D a b := by
  have ha := flagN_le (CenterEnd X D s t a b)
  have hb := flagN_le (CenterEnd X D s t b a)
  by_cases k : 0 < endCost X D s t a b
  · rw [flagN_of (endCost_pins k).1,flagN_of (endCost_pins k).2]
    have h₀ := endCost_cap X D s t a b
    by_cases h : CenterEnd X D s t a b
    · have hn : ¬CenterEnd X D s t b a := by
        intro H
        rw [endCost,h.free,H.free] at k
        omega
      rw [h.pays G hi S,flagN_off hn]
      omega
    rw [flagN_off h]
    by_cases hh : CenterEnd X D s t b a
    · rw [linkFee_swap,hh.pays G hi S.swap]
      omega
    rw [flagN_off hh];omega
  have := flagN_mono (fun h : CenterEnd X D s t a b => h.pins.1)
  have := flagN_mono (fun h : CenterEnd X D s t b a => h.pins.1)
  omega

structure ClearGaps (X : Finset Pt) (D s t : ℝ) : Prop extends LocalRay X D s t where
  no_shift : ∀ ⦃e a p b q⦄, Jump (outer X D s) e a p b q → dist b p = s → dist a q ≠ s →
    HasSlot X D s a p → HasSlot X D s b q → dist a q < t
  no_pair : ∀ ⦃e a p b q⦄, Jump (outer X D s) e a p b q → dist b p = s → dist a q = s →
    ¬(pairedSlots X D s t a p b q ∧ 12*(s^2-t^2) ≤ 7*(D^2-s^2))

lemma WeakField.clear_gaps (G : WeakField X D s t l) (hr : 7*(D^2-s^2) < 12*(s^2-t^2)) :
    ClearGaps X D s t :=
  ⟨G.local_ray,fun _ _ _ _ _ => G.skew_short,fun _ _ _ _ _ _ _ _ h => hr.not_ge h.2⟩

namespace ClearGaps
variable (G : ClearGaps X D s t) (hi : isolatedD X D = 0)
include G hi

lemma link_double
    (J : Jump (outer X D s) e a p b q) (h : dist b p = s) (k : dist a q = s) :
    LinkPaid X D s t e a p b q := by
  have h₁ := G.double_slot J h k
  have h₂ := G.double_slot J.swap k h
  rw [flagN_off (G.no_pair J h k)] at h₁
  rw [flagN_off (G.no_pair J.swap k h)] at h₂
  have := center_link_cap G.toTop hi J.seam t
  have := center_link_cap G.toTop hi J.rev.seam t
  unfold LinkPaid
  omega

lemma link_single
    (J : Jump (outer X D s) e a p b q) (h : dist b p = s) (k : dist a q ≠ s)
    (hc : 0 < endCost X D s t a b + endCost X D s t p q) :
    LinkPaid X D s t e a p b q := by
  obtain ⟨ha,hb,hp,hq⟩ := G.single_pins J k hc
  have h₁ := G.single_slot J h k
  have h₂ := G.single_slot J.rev.swap ((dist_comm _ _).trans h) (by rwa [dist_comm])
  rw [localSlotCost_rev,dist_comm q a,slot_flip] at h₂
  have h₃ := G.single_fee J k
  have h₄ := G.single_fee J.rev.swap (by rwa [dist_comm])
  rw [endCost_swap X D s t q p] at h₄
  unfold LinkPaid
  rw [flagN_of ha,flagN_of hb,flagN_of hp,flagN_of hq]
  have h₅ := flagN_mono (fun h : dist a q < t ∧ ¬HasSlot X D s a p => h.1)
  have h₆ := flagN_mono (fun h : dist a q < t ∧ ¬HasSlot X D s b q => h.1)
  have h₇ := flagN_le (CenterEnd X D s t a b)
  have h₈ := flagN_le (CenterEnd X D s t q p)
  by_cases H : 0 < endCost X D s t a b
  · by_cases K : 0 < endCost X D s t p q
    · have L := (G.one_side J k H).2
      have R := slot_flip.mp (G.one_side J.rev.swap (by rwa [dist_comm])
        (by rw [endCost_swap];exact K)).2
      rw [flagN_off (fun u : dist a q < t ∧ ¬HasSlot X D s a p => u.2 L)] at h₁
      rw [flagN_off (fun u : dist a q < t ∧ ¬HasSlot X D s b q => u.2 R)] at h₂
      rw [flagN_of (G.no_shift J h k L R)]
      omega
    by_cases m : CenterEnd X D s t q p
    · rw [linkFee_swap X D p,m.pays G.toTop hi J.rev.seam.swap]
      omega
    rw [flagN_off m] at h₂
    omega
  by_cases m : CenterEnd X D s t a b
  · rw [m.pays G.toTop hi J.seam]
    omega
  rw [flagN_off m] at h₁
  omega

end ClearGaps
end

-- LinkGaps
section
lemma link_inactive (J : Jump (outer X D s) e a p b q)
    (h : endCost X D s t a b + endCost X D s t p q = 0) :
    LinkPaid X D s t e a p b q := by
  have h₁ := localSlotCost_le (t:=t) J
  have h₂ := localSlotCost_le (t:=t) J.swap
  rw [dist_comm q a] at h₁
  rw [dist_comm p b] at h₂
  unfold LinkPaid;omega

namespace ClearGaps
variable (G : ClearGaps X D s t) (hi : isolatedD X D = 0)
include G hi

lemma link_paid
    (J : Jump (outer X D s) e a p b q) : LinkPaid X D s t e a p b q := by
  rcases eq_or_ne (endCost X D s t a b + endCost X D s t p q) 0 with hh|hh
  · exact link_inactive J hh
  have hc := Nat.pos_of_ne_zero hh
  by_cases h : dist b p = s
  · by_cases k : dist a q = s
    · exact G.link_double hi J h k
    exact G.link_single hi J h k hc
  have k : dist a q = s := by
    rcases cost_split hc with L|L
    · rcases G.with_end J L with R|R|R
      · exact R.1
      · exact R.1
      exact (h R.1).elim
    have h' : dist p b ≠ s := by rwa [dist_comm]
    exact (dist_comm _ _).trans (G.one_side J.rev h' L).1
  rw [endCost_swap X D s t a b,endCost_swap X D s t p q] at hc
  exact (G.link_single hi J.swap k h hc).swap

end ClearGaps

def payLink (X : Finset Pt) (D s e : ℝ) (m : Pt × Pt) :=
  linkFee X D m.1 (facing (outer X D s) e m.1) +
  linkFee X D m.2 (facing (outer X D s) (-e) m.2)

lemma Top.payLink_total (T : Top X D s) (he : e^2=1) :
    (∑ m ∈ allJumps X D s e, payLink X D s e m) = 2*(linkedEnds X D).card := by
  unfold payLink
  rw [T.both_sum e (linkFee X D)]
  simp only [linkFee]
  rw [sum_add_distrib,sum_add_distrib (s:=seams _ (-e)),
    seam_flip_sum _ e (fun a b => flagN ((a,b) ∈ linkedEnds X D)),
    seam_flip_sum _ (-e) (fun a b => flagN ((a,b) ∈ linkedEnds X D))]
  simp only [Prod.mk.eta]
  have := T.seams_cover he (linkedEnds_sub (X:=X) (D:=D))
  omega

namespace ClearGaps
variable (G : ClearGaps X D s t) (hi : isolatedD X D = 0)
include G hi

lemma link_total_gaps (he : e^2=1) :
    2*((∑ z ∈ lastLayer X D s, localCleanTotal X D s t e z) +
      ((clashes X X D s t).card + (clashes X (outer X D s) D s t).card)) ≤
    2*(4*components X D+2*(shortJumps (outer X D s) e t).card) +
      2*(linkedEnds X D).card := by
  let f := fun m : Pt × Pt => localSlotCost X D s t e m.1 m.2
  let g := jumpBase X D s t e
  let m' := mates (outer X D s) e
  have h : ∀ m ∈ allJumps X D s e, f m + f (m' m) + payEnds X D s t e m ≤
      g m + g (m' m) + payLink X D s e m := by
    rintro ⟨a,p⟩ hm
    obtain ⟨_,_,b,q,J⟩ := mem_jumps.mp hm
    have F : Jump (outer X D s) e a p b q := J
    have H := G.link_paid hi F
    have h' := facing_eq F.end_right
    simp only [f,g,m',jumpBase,payEnds,payLink,mates_eq F,
      facing_eq F.start,facing_eq F.finish,h']
    unfold LinkPaid at H
    omega
  have hk := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,G.end_total he,G.payLink_total he] at hk
  unfold m' at hk
  rw [sum_mates _ _ _ _ f,sum_mates _ _ _ _ g] at hk
  change (∑ m ∈ allJumps X D s e, f m) + (∑ m ∈ allJumps X D s e, f m) + _ ≤
    (∑ m ∈ allJumps X D s e, g m) + (∑ m ∈ allJumps X D s e, g m) +
      2*(linkedEnds X D).card at hk
  have hf : (∑ m ∈ allJumps X D s e, f m) = ∑ z ∈ lastLayer X D s, localCleanTotal X D s t e z :=
    Top.localSum_slots _ _ _ _ _
  have hg : (∑ m ∈ allJumps X D s e, g m) ≤ 4*components X D+2*(shortJumps (outer X D s) e t).card :=
    G.jumpBase_sum he t
  omega

end ClearGaps
end

-- LinkEstimate
section
namespace ClearGaps
variable (G : ClearGaps X D s t) (hi : isolatedD X D = 0)
include G hi

set_option maxHeartbeats 600000 in
lemma link_raw (he : e^2=1) :
    2*(2*(distMult X s + distMult X t) + 4*(zeroT X X D s t).card+2*(oneT X X D s t).card+
        (vacantFrames X D s t e).card + localLayerRemainder X D s t e +
        ((clashes X X D s t).card + (clashes X (outer X D s) D s t).card)) ≤
    2*(4*(lastLayer X D s).card + 8*components X D + 4*(innerEnds X D s).card +
        2*(pinFrames X D s t e).card + (∑ z ∈ singleEnd X D s, seatSum X D s t z) +
        2*middleTotal X D s t + (wayDirs X X D s t).card + (wayDirs X (outer X D s) D s t).card) +
      2*(linkedEnds X D).card := by
  have k := sum_le_sum (fun _ hz => G.local_price he hz)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_rebates] at k
  have hh := G.outer_budget he
  rw [G.no_double G.height,card_empty] at hh
  have := G.sum_demand
  have := G.link_total_gaps hi he
  have := G.price_total
  unfold localLayerRemainder
  omega

set_option maxHeartbeats 600000 in
lemma link_weak (he : e^2=1) :
    2*(4 + 4*(zeroT X X D s t).card + 2*(oneT X X D s t).card +
        (vacantFrames X D s t e).card + 2*lostMiddle X D s t +
        localLayerRemainder X D s t e + hubRemainder X D s t) ≤
      4*(claims X D s t).card + 2*(linkedEnds X D).card := by
  have := G.link_raw hi he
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

lemma link_improved (he : e^2=1) :
    4 + 4*(zeroT X X D s t).card + 2*(oneT X X D s t).card +
        (vacantFrames X D s t e).card + 2*lostMiddle X D s t +
        localLayerRemainder X D s t e + hubRemainder X D s t ≤
      2*(claims X D s t).card + (linkedEnds X D).card := by
  have := G.link_weak hi he
  omega

end ClearGaps
end

-- SixEnd
section
lemma local_bare_save (hw : w ∈ bareLayer X D s t) (e : ℝ) : 2 ≤ localLayerSlack X D s t e w := by
  obtain ⟨hz,hs,_⟩ := mem_filter.mp hw
  have hk := single_charge hz t
  rw [bare_no_t hw outer_X,card_empty,nodes,tDegree,bare_no_t hw last_X,card_empty] at hk
  have := (card_le_card (shell_mono (x:=w) (l:=s) (outer_X (X:=X) (D:=D) (s:=s)))).trans hs
  unfold localLayerSlack
  omega

lemma WeakField.local_star_save (G : WeakField X D s t l) (e : ℝ) : 2*(starExceptions X D s l).card ≤ localLayerRemainder X D s t e := by
  have he := sum_le_sum (fun w hw => local_bare_save (X:=X) (D:=D) (s:=s) (t:=t) (w:=w) hw e)
  rw [sum_const,smul_eq_mul,mul_comm] at he
  exact le_trans (Nat.mul_le_mul_left 2 G.star_bound) (he.trans (sum_le_sum_of_subset bare_sub))

namespace WeakField
variable (G : WeakField X D s t l) (hj : 2 ≤ components X D)
include G hj

lemma large_loss (hr : 7*(D^2-s^2) < 12*(s^2-t^2)) :
    4+2*(zeroT X X D s t).card + 2*(oneT X X D s t).card + 2*lostMiddle X D s t +
      2*(starExceptions X D s l).card ≤ 2*(claims X D s t).card + 2 := by
  have := G.local_star_save 1
  by_cases hi : isolatedD X D = 0
  · have := (G.clear_gaps hr).link_improved hi (by norm_num : (1:ℝ)^2=1)
    have := G.linked_two hj
    omega
  have := G.local_ray.improved (by norm_num : (1:ℝ)^2=1)
  have := G.few_components
  have := G.terminal_count
  have := card_le_card (billed_sub (X:=X) (D:=D) (s:=s) (t:=t))
  omega

lemma weak_two : False := by
  have h₁ := G.local_ray.two_claim hj
  have h₂ := G.star_need
  have hk : (claims X D s t).Nonempty := by
    by_contra k
    have k' := not_nonempty_iff_eq_empty.mp k
    have hv := G.local_ray.no_claim k'
    have := G.local_star_save 1
    by_cases hr : 7*(D^2-s^2) < 12*(s^2-t^2)
    · have := G.large_loss hj hr
      rw [k',card_empty] at h₁ this
      omega
    have hs : 0.75*D < t := by
      apply (sq_lt_sq₀ (show 0 ≤ 0.75*D from mul_nonneg (by norm_num) G.pos.le) G.tpos.le).mp
      linarith only [G.major,not_lt.mp hr,sq_pos_of_pos G.pos]
    have L : WeakSharp X D s t l := ⟨G,G.scale_above hs⟩
    have := L.no_loss (by omega) (by omega)
    omega
  have L : WeakSharp X D s t l := ⟨G,G.claim_scale hj hk⟩
  by_cases hr : 7*(D^2-s^2) < 12*(s^2-t^2)
  · have := G.large_loss hj hr
    have := L.no_loss (by omega) (by omega)
    omega
  have hm : NoMarker X D s t := fun _ _ _ _ _ _ F => (hr F.large).elim
  have hh := G.improved (.inr hm) (by norm_num : (1:ℝ)^2=1)
  have hd : (dualJumps X D s t 1).card < 4 := by
    rcases (dualJumps X D s t 1).eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨a,ha⟩ := hk
    obtain ⟨u,v,b,c,z,w,F⟩ := G.full_claim ha
    exact G.no_sharp_four (lt_of_not_ge fun k => hr (F.six_ratio G.toHighField hj k)) h
  have := G.star_save 1
  have := L.no_loss (by omega) (by omega)
  omega

end WeakField

lemma HighThird.not_six (G : HighThird X D s t) (hj : 2 ≤ components X D) :
    (hubs X D).card + components X D + isolatedD X D < 6 := by
  obtain ⟨l,M⟩ := G.minimal
  exact lt_of_not_ge fun hs => (G.six_weak hj hs M).weak_two hj

lemma HighThird.dry_two (G : HighThird X D s t) (hj : 2 ≤ components X D) :
    Dry X D s := by
  by_contra h
  have := G.wet_hub_count h hj
  have := G.not_six hj
  omega

lemma HighThird.two_clear (G : HighThird X D s t) (hj : 2 ≤ components X D) :
    claims X D s t = ∅ := by
  by_contra! h
  have hh := card_pos.mpr h
  have hl : 2 ≤ distMult (hubs X D) D := by
    obtain ⟨a,ha⟩ := h
    obtain ⟨_,hk⟩ := mem_filter.mp ha
    obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp hk
    obtain ⟨hu,ha'⟩ := mem_filter.mp hu
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    have k := between_double_le (singleton_subset_iff.mpr (mem_filter.mp ha).1) G.pos
    rw [betweenCount,sum_singleton] at k
    have : distMult ({a} : Finset Pt) D = 0 := by
      apply empty_mult G.pos
      simp [G.pos.ne]
    have := one_lt_card.mpr ⟨u,hu,v,hv,hn⟩
    omega
  have := G.not_six hj
  have := G.hub_edges
  omega
end

-- LoneStar
section
lemma Way.strict_side (F : Way X D s t a b c z y) (G : HighThird X D s t) :
    dist b y < dist c y := by
  apply F.near.lt_of_ne
  intro hh
  have hb := along_eq a b y
  have hc := along_eq a c y
  rw [F.ab,hh] at hb
  rw [F.ac] at hc
  have he : along a b y = along a c y := by linarith only [hb,hc]
  have hd := coord_dot a z b y
  rw [along_commute a z b] at hd
  have hz := F.proj_both y
  rw [← he] at hz
  have h : turn a z y = 0 := (mul_eq_zero.mp (show turn a z b*turn a z y=0 by
    linarith only [hd,hz])).resolve_left F.off_axis
  have h₁ := coords a z y
  have h₂ := along_eq a z y
  rw [F.ay,h] at h₁
  rw [F.ay,F.zy] at h₂
  have k : along a z y = dist a z*s := (sq_eq_sq₀
    (show 0 ≤ along a z y by linarith only [h₂,sq_nonneg (dist a z),
      (sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt])
    (mul_nonneg dist_nonneg G.positive.le)).mp (by linarith only [h₁])
  have hl : 0 ≤ s - dist a z :=
    sub_nonneg.mpr ((dist_comm _ _).trans_le (F.rest_limit F.hz F.xa))
  have ht : s - dist a z = t := (sq_eq_sq₀ hl G.tpos.le).mp (by linarith only [h₂,k])
  linarith only [F.radial,G.height,ht]

namespace LocalRay
variable (G : LocalRay X D s t) (hj : 2 ≤ components X D)
include G hj

lemma all_clash : terminalDirs X D ⊆ clashes X X D s t :=
  (G.no_claim (G.two_clear hj)).2.2.1 ▸ (billed_clash (X:=X) (D:=D) (s:=s) (t:=t))

lemma has_star : ∃ a ∈ hubs X D, a ∉ active (hubs X D) D := by
  by_contra! h
  have hv := card_le_card (show hubs X D ⊆ active (hubs X D) D from fun a ha => h a ha)
  have ha : (active (hubs X D) D).card ≤ 2*distMult (hubs X D) D := by
    have hh := links_one (A:=active (hubs X D) D) (B:=hubs X D) (D:=D) (fun _ hx => by
      obtain ⟨b,hb,hab⟩ := active_support hx
      exact ⟨b,active_sub hb,hab⟩)
    exact hh.trans ((between_mono_left active_sub).trans_eq (between_self _ G.pos))
  have := G.not_six hj
  have := G.hub_edges
  have := (G.no_claim (G.two_clear hj)).2.1
  omega

lemma opposite_ways : ∃ a b c z x y, Way X D s t a b c z x ∧ Way X D s t a c b z y ∧ x ≠ y := by
  obtain ⟨a,ha,hn⟩ := G.has_star hj
  obtain ⟨b,c,_,_,H⟩ := G.fan_ends ha (by norm_num : (1:ℝ)^2=1)
  have h (b) (hb : b ∈ visible X a D) : (a,b) ∈ clashes X X D s t := by
    obtain ⟨hb',hab⟩ := mem_shell.mp (visible_sub hb)
    exact G.all_clash hj (mem_terminalDirs.mpr ⟨mem_fanDirs.mpr ⟨ha,hb⟩,
      mem_sdiff.mpr ⟨mem_pin' (hubs_X ha) hb' hab,fun k => hn (mem_pin ha k hab)⟩⟩)
  obtain ⟨u,z,x,_,F,_⟩ := clash_witness (h b H.ha)
  obtain ⟨v,w,y,_,K,_⟩ := clash_witness (h c H.hc)
  have hu := (H.cases F.swap.visible_b).resolve_left F.ne.symm
  have hv := (H.cases K.swap.visible_b).resolve_right K.ne.symm
  subst u v
  obtain rfl := F.unique K.swap
  exact ⟨a,b,c,z,x,y,F,K,fun e => (F.strict_side G.toHighThird).not_ge (e.symm ▸ K.near)⟩

end LocalRay
end

-- StarRadius
section
namespace Way
variable (F : Way X D s t a b c z x) (K : Way X D s t a c b z y) (h : x ≠ y)
include F K h

lemma double_radius (hr : 0 ≤ r) (hr' : r^2 ≤ 4*s^2-dist x y^2) :
    r*dist a z ≤ s^2-t^2+dist a z^2 := by
  have hz := dist_pos.mpr F.az
  have h₁ := corner_sq h F.az F.ay K.ay F.zy K.zy
  have hp : 0 ≤ t := F.zy ▸ dist_nonneg
  have ht : t ≤ s := F.zy.symm.trans_le (F.rest_limit F.hz F.hy)
  apply (sq_le_sq₀ (mul_nonneg hr hz.le)
    (by linarith only [(sq_le_sq₀ hp F.positive.le).mpr ht,sq_nonneg (dist a z)])).mp
  linarith only [h₁,mul_le_mul_of_nonneg_right hr' (sq_nonneg (dist a z))]

lemma wide_star (hs : 0.81*D ≤ s) : 7*(D^2-s^2) < 12*(s^2-t^2) := by
  have hd := F.pos
  have hr := dist_pos.mpr F.az
  have hh := F.double_radius K h (show 0 ≤ 1.27*D by positivity) (by
    linarith only [(sq_le_sq₀ (by positivity) F.positive.le).mpr hs,
      sq_cap (F.bound _ F.hy _ K.hy),sq_nonneg D])
  obtain ⟨p,hp,_,he,hu,_⟩ := F.height_param
  have hp' : p ≤ D := (sq_le_sq₀ hp.le hd.le).mp (by linarith only [he,sq_nonneg (dist b c)])
  linarith only [hu,hh,mul_le_mul_of_nonneg_right hp' hr.le,
    mul_lt_mul_of_pos_right (show dist a z < 0.23*D by
      linarith only [F.thin.fraction,hs,hd]) hr,mul_pos hd hr]

lemma half_star (hs : dist x y ≤ s) : D^2-s^2 < 2*(s^2-t^2) := by
  have hd := F.pos
  have hr := dist_pos.mpr F.az
  have hh := F.double_radius K h (show 0 ≤ 1.22*D by positivity) (by
    linarith only [F.strong_ratio,sq_cap hs,sq_nonneg D])
  obtain ⟨p,hp,_,he,hu,_⟩ := F.height_param
  have hp' : p ≤ D := (sq_le_sq₀ hp.le hd.le).mp (by linarith only [he,sq_nonneg (dist b c)])
  linarith only [hu,hh,mul_le_mul_of_nonneg_right hp' hr.le,
    mul_lt_mul_of_pos_right (show dist a z < 0.4*D by
      linarith only [F.thin.fraction,F.high,hd]) hr,mul_pos hd hr]

end Way

lemma LocalRay.wide_star (G : LocalRay X D s t) (hj : 2 ≤ components X D)
    (hs : 0.81*D ≤ s) : 7*(D^2-s^2) < 12*(s^2-t^2) := by
  obtain ⟨_,_,_,_,_,_,F,K,h⟩ := G.opposite_ways hj
  exact F.wide_star K h hs
end
end

section
variable {D s t P Q H k x y U V Z W : ℝ}
-- ShiftHeight
section
/-- The two perpendicular coordinates of each half chord are (x,k) and (y,-k). -/
structure ShiftHeight (D s t P Q H k x y : ℝ) : Prop where
  hs : 0 < s
  ht : 0 < t
  hg : s < D
  p : P = D^2-s^2
  q : Q = s^2-t^2
  half : D^2 ≤ 2*H^2
  smallQ : 3*Q ≤ D^2
  lo : P ≤ 2*Q
  hi : Q ≤ P
  pos : 0 < H
  left : 0 ≤ x
  right : 0 ≤ y
  side : 8*H*k = Q
  level : H^2+(x+y)^2 = D^2
  cross : 8*x*y = 2*P+Q+8*k^2
  small : 4*(x^2+k^2) ≤ s^2
  small' : 4*(y^2+k^2) ≤ s^2

namespace ShiftHeight
variable (F : ShiftHeight D s t P Q H k x y)
include F

lemma rev : ShiftHeight D s t P Q H k y x :=
  ⟨F.hs,F.ht,F.hg,F.p,F.q,F.half,F.smallQ,F.lo,F.hi,F.pos,F.right,F.left,F.side,
    by rw [add_comm y x];exact F.level,by linarith only [F.cross],F.small',F.small⟩

lemma pd : 0 < D := F.hs.trans F.hg

lemma pp : 0 < P := F.p.symm ▸ sub_pos.mpr ((sq_lt_sq₀ F.hs.le F.pd.le).mpr F.hg)

lemma qp : 0 < Q := by linarith only [F.pp,F.lo]

lemma kp : 0 < k := pos_of_mul_pos_right (F.side.symm ▸ F.qp) (by have := F.pos;positivity)

lemma xp : 0 < x := pos_of_mul_pos_left
  (show 0 < x*y by linarith only [F.cross,F.pp,F.qp,sq_nonneg k]) F.right

lemma xs : 2*x ≤ s := (sq_le_sq₀ (by have := F.left;positivity) F.hs.le).mp
  (by linarith only [F.small,sq_nonneg k])

lemma k_small : 96*k^2 ≤ P := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos F.pd)
  linarith only [mul_le_mul_of_nonneg_right F.half (sq_nonneg k),
    congrArg (fun m => m^2) F.side,mul_le_mul_of_nonneg_right F.smallQ F.qp.le,
    mul_le_mul_of_nonneg_left F.hi (sq_nonneg D)]

lemma span : 2*s*(x+y) ≤ D^2+0.55*P := by
  linarith only [F.cross,F.p,F.k_small,F.hi,F.pp,
    mul_nonneg (sub_nonneg.mpr F.xs) (sub_nonneg.mpr F.rev.xs)]

lemma height : 2*s^2 ≤ 3*H^2 := by
  by_cases h : D^2 ≤ 4*P
  · linarith only [F.p,F.half,h]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos F.hs)
  have h₁ := (sq_le_sq₀ (mul_nonneg (by have := F.hs;positivity) (add_nonneg F.left F.right))
    (show 0 ≤ D^2+0.55*P by have := F.pp; positivity)).mpr F.span
  have k := sub_nonneg.mpr (le_of_not_ge h)
  linarith only [h₁,congrArg (fun m => s^2*m) F.level,congrArg (fun m => s^2*m) F.p,
    congrArg (fun m => D^2*m) F.p,congrArg (fun m => P*m) F.p,
    mul_nonneg k F.pp.le,mul_nonneg k (sq_nonneg D),sq_nonneg P]

lemma tilt : 18*k^2 ≤ x^2 := by
  have h : 3*H*k ≤ x*y := by linarith only [F.side,F.cross,F.hi,sq_nonneg k]
  have k₁ := (sq_le_sq₀ (by have := F.pos;have := F.kp;positivity)
    (mul_nonneg F.left F.right)).mpr h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos F.pd)
  linarith only [k₁,mul_le_mul_of_nonneg_right F.half (sq_nonneg k),
    mul_le_mul_of_nonneg_left (show 4*y^2 ≤ D^2 by
      linarith only [F.small',F.p,F.q,F.pp,F.qp,sq_nonneg k]) (sq_nonneg x)]

end ShiftHeight
end

-- ShiftCaps
section
namespace ShiftHeight
variable (F : ShiftHeight D s t P Q H k x y)
    (A : SkewCap s H k x y U Z) (B : SkewCap s H k y x V W)
include F A

lemma vertical : 1.64*s ≤ U+H := by
  have h : 0 < H*U := by
    linarith only [F.height,A.radius,A.side,F.small,sq_nonneg y,sq_nonneg k,sq_pos_of_pos F.hs]
  have hu : 0 < U := pos_of_mul_pos_right h F.pos.le
  have h₁ : 18*Z^2 ≤ s^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos F.kp)
    linarith only [mul_le_mul_of_nonneg_right F.tilt (sq_nonneg Z),A.axis,
      mul_le_mul_of_nonneg_left (show U^2 ≤ s^2 by
        linarith only [A.radius,sq_nonneg x,sq_nonneg k,sq_nonneg Z]) (sq_nonneg k)]
  have h₂ : 0.83*s ≤ U := (sq_le_sq₀ (by have := F.hs;positivity) hu.le).mp (by
    linarith only [h₁,A.radius,F.small,sq_nonneg s])
  have h₃ : 0.81*s ≤ H := (sq_le_sq₀ (by have := F.hs;positivity) F.pos.le).mp (by
    linarith only [F.height,sq_nonneg s])
  linarith only [h₂,h₃]

include B

lemma cross_cap : -2*(Z*W) ≤ 0.375*(Q-0.4*P) := by
  have h₁ : U^2 ≤ s^2 := by linarith only [A.radius,sq_nonneg x,sq_nonneg k,sq_nonneg Z]
  have h₂ : V^2 ≤ s^2 := by linarith only [B.radius,sq_nonneg y,sq_nonneg k,sq_nonneg W]
  have h₃ : -(x*y)*(Z*W) ≤ k^2*s^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [congrArg (fun m => m*(y^2*W^2)) A.axis,
      congrArg (fun m => k^2*U^2*m) B.axis,
      mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (sq_nonneg V) (sq_nonneg s)) (sq_nonneg (k^2))]
  have h₄ : Q^2 ≤ (2*P+Q)*(Q-0.4*P) := by
    linarith only [mul_le_mul_of_nonneg_left F.lo F.pp.le]
  apply le_of_mul_le_mul_left _ (mul_pos F.xp F.rev.xp)
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_right F.height (sq_nonneg k),
    congrArg (fun m => m^2) F.side,congrArg (fun m => (Q-0.4*P)*m) F.cross,
    mul_nonneg (sq_nonneg k) (show 0 ≤ Q-0.4*P by linarith only [F.lo,F.pp])]

lemma cap_ordered (h : H ≤ U) (h' : V ≤ H) :
    2*(U-H)*(H-V) ≤ 0.08*P := by
  have h₁ : (U-H)*(1.64*s) ≤ y^2 := by
    linarith only [A.radius,F.level,F.p,F.cross,F.hi,F.k_small,F.pp,sq_nonneg Z,
      mul_le_mul_of_nonneg_left (F.vertical A) (sub_nonneg.mpr h)]
  have h₂ : (H-V)*(1.64*s) ≤ 0.375*P+W^2 := by
    linarith only [B.radius,F.level,F.p,F.cross,F.lo,sq_nonneg x,sq_nonneg k,
      mul_le_mul_of_nonneg_left (F.rev.vertical B) (sub_nonneg.mpr h')]
  have hk := mul_le_mul h₁ h₂ (mul_nonneg (sub_nonneg.mpr h')
    (by have := F.hs;positivity)) (sq_nonneg y)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < 1.64*s by have := F.hs;positivity))
  linarith only [hk,B.axis,mul_le_mul_of_nonneg_left
      (show 4*y^2 ≤ s^2 by linarith only [F.small',sq_nonneg k]) F.pp.le,
    mul_le_mul_of_nonneg_left (show V^2 ≤ s^2 by
      linarith only [B.radius,sq_nonneg W,sq_nonneg y,sq_nonneg k]) (sq_nonneg k),
    mul_le_mul_of_nonneg_right F.k_small (sq_nonneg s),mul_nonneg F.pp.le (sq_nonneg s)]

lemma cap_prod : 2*(U-H)*(H-V) ≤ 0.08*P := by
  have h : 0 ≤ 0.08*P := by have := F.pp;positivity
  rcases le_total U H with hu|hu <;> rcases le_total V H with hv|hv
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [hu] : 2*(U-H) ≤ 0) (sub_nonneg.mpr hv)) h
  · linarith only [F.rev.cap_ordered B A hv hu]
  · exact F.cap_ordered A B hu hv
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos
    (by linarith only [hu] : 0 ≤ 2*(U-H)) (sub_nonpos.mpr hv)) h

lemma separation : t^2 < (U+V-H)^2+(Z+W)^2 := by
  linarith only [A.radius,B.radius,F.p,F.q,F.level,F.cross,F.cap_prod A B,F.cross_cap A B,F.lo,F.pp]

end ShiftHeight
end
end

section
variable {D s t H k x y : ℝ}
-- ShiftEnd
section
lemma HighThird.shift_frame {X : Finset Pt} (G : HighThird X D s t)
    (hg : D^2-s^2 ≤ 2*(s^2-t^2))
    (h : 0 < H) (h₀ : 0 ≤ x) (h₁ : H^2+(x+y)^2 = D^2)
    (h₂ : (H+2*k)^2+(x-y)^2 = s^2) (h₃ : (H-2*k)^2+(x-y)^2 = t^2)
    (h₄ : 4*(x^2+k^2) ≤ s^2) (h₅ : 4*(y^2+k^2) ≤ s^2)
    (h₆ : 4*(x^2+y^2+2*k^2) ≤ s^2+t^2) :
    ShiftHeight D s t (D^2-s^2) (s^2-t^2) H k x y := by
  have hp := (sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap
  have hq := (sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt
  have hxy : 0 < x*y := by linarith only [h₁,h₂,h₃,hp,hq,sq_nonneg k]
  exact ⟨G.positive,G.tpos,G.gap,rfl,rfl,(by linarith only [h₁,h₂,h₃,h₆]),
    (by linarith only [sq_nonneg (3*s-2*D),(sq_le_sq₀
      (show 0 ≤ 2*s-D by linarith only [G.high,G.pos]) G.tpos.le).mpr G.height]),hg,G.q_limit.le,h,h₀,
    (pos_of_mul_pos_right hxy h₀).le,by linarith only [h₂,h₃],h₁,
    by linarith only [h₁,h₂,h₃],h₄,h₅⟩

variable {X C : Finset Pt} {l r e : ℝ} {a b c d p q z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

set_option maxHeartbeats 600000 in
lemma HighThird.shift_avoid (G : HighThird X D s t)
    (hg : D^2-s^2 ≤ 2*(s^2-t^2))
    (ha : a ∈ X) (hp : p ∈ X) (hb : b ∈ X) (hq : q ∈ X)
    (hab : dist a b = D) (hpq : dist p q = D)
    (haq : dist a q = s) (hbp : dist b p = t)
    (hap : dist a p ≤ s) (hbq : dist b q ≤ s)
    (hs : dist a p ≤ t ∨ dist b q ≤ t)
    (L : inSlot X D s z a p) (R : inSlot X D s w b q) : False := by
  have hn := mids_apart G.gap hap hbq hab
  obtain ⟨F,hx⟩ := positive_axis hn p
  let H := dist (blend a p (1/2)) (blend b q (1/2))
  let k := F.u p + H/2
  let r := F.u b - H/2
  let x := F.v p
  let y := F.v b
  have hH : 0 < H := dist_pos.mpr hn
  obtain ⟨hu,hv⟩ := F.middle_pair a p
  obtain ⟨hu',hv'⟩ := F.middle_pair b q
  rw [F.left] at hu
  rw [F.right] at hu'
  rw [F.start] at hv
  rw [F.finish] at hv'
  have ua : F.u a = -H/2-k := by unfold k H;linarith only [hu]
  have up : F.u p = -H/2+k := by unfold k;ring
  have ub : F.u b = H/2+r := by unfold r;ring
  have uq : F.u q = H/2-r := by unfold r H;linarith only [hu']
  have va : F.v a = -x := by unfold x;linarith only [hv]
  have vq : F.v q = -y := by unfold y;linarith only [hv']
  have vb : F.v b = y := rfl
  have vp : F.v p = x := rfl
  have h₁ := F.metric a b
  have h₂ := F.metric p q
  rw [hab,ua,ub,va,vb] at h₁
  rw [hpq,up,uq,vp,vq] at h₂
  have hr : r = -k := skew_bars (x:=x) (y:=y) (D:=D) hH
    (by linarith only [h₁]) (by linarith only [h₂])
  rw [hr] at h₁ ub uq
  have h₃ := F.metric a q
  have h₄ := F.metric b p
  have h₅ := F.metric a p
  have h₆ := F.metric b q
  rw [haq,ua,uq,va,vq] at h₃
  rw [hbp,ub,up,vb,vp] at h₄
  rw [ua,up,va,vp] at h₅
  rw [ub,uq,vb,vq] at h₆
  have S := G.shift_frame hg (k:=k) (x:=x) (y:=y) hH hx (by linarith only [h₁])
    (by linarith only [h₃]) (by linarith only [h₄]) (by linarith only [h₅,sq_cap hap])
    (by linarith only [h₆,sq_cap hbq]) (by
      rcases hs with k|k <;> linarith only [h₅,h₆,sq_cap k,sq_cap hap,sq_cap hbq])
  let U := F.u z + H/2
  let V := H/2 - F.u w
  have A : SkewCap s H k x y U (F.v z) := by
    have h₁ := F.metric z a
    have h₂ := F.metric z p
    have h₃ := F.metric z b
    have h₄ := F.metric z q
    rw [L.2.1,ua,va] at h₁
    rw [L.2.2,up,vp] at h₂
    rw [ub,vb] at h₃
    rw [uq,vq] at h₄
    apply skew_wing <;> unfold U
    · linarith only [h₁]
    · linarith only [h₂]
    · linarith only [h₃,sq_cap (G.rest_limit (last_rest L.1) hb)]
    linarith only [h₄,sq_cap (G.rest_limit (last_rest L.1) hq)]
  have B : SkewCap s H k y x V (F.v w) := by
    have h₁ := F.metric w q
    have h₂ := F.metric w b
    have h₃ := F.metric w p
    have h₄ := F.metric w a
    rw [R.2.2,uq,vq] at h₁
    rw [R.2.1,ub,vb] at h₂
    rw [up,vp] at h₃
    rw [ua,va] at h₄
    apply skew_wing <;> unfold V
    · linarith only [h₁]
    · linarith only [h₂]
    · linarith only [h₃,sq_cap (G.rest_limit (last_rest R.1) hp)]
    linarith only [h₄,sq_cap (G.rest_limit (last_rest R.1) ha)]
  have B' : SkewCap s H k y x V (-F.v w) :=
    ⟨by rw [neg_sq];exact B.axis,by rw [neg_sq];exact B.radius,by rw [neg_sq];exact B.side⟩
  have hsep := S.separation A B'
  unfold U V at hsep
  linarith only [hsep,F.metric z w,sq_cap (G.last_diam L.1 R.1)]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- BalancedGap
section
lemma ClearGaps.not_two (G : ClearGaps X D s t) (hj : 2 ≤ components X D) : False := by
  have hc := G.two_clear hj
  have hi := (G.no_claim hc).2.1
  have hh := G.link_improved hi (by norm_num : (1:ℝ)^2=1)
  have := G.linked_two hj
  rw [hc,card_empty] at hh
  omega

lemma LocalRay.no_balanced (G : LocalRay X D s t) (hj : 2 ≤ components X D)
    (hr : D^2-s^2 < 2*(s^2-t^2)) (J : Jump (outer X D s) e a p b q)
    (h : dist b p = s) (k : dist a q = s) :
    ¬(pairedSlots X D s t a p b q ∧ 12*(s^2-t^2) ≤ 7*(D^2-s^2)) := by
  rintro ⟨⟨z,w,L,R,H⟩,hu⟩
  have hs : s < 0.81*D := lt_of_not_ge fun h => (G.wide_star hj h).not_ge hu
  have K := (L.local_joined G J).paired h ((dist_comm _ _).trans k)
  have he := K.balanced (by linarith only [(sq_lt_sq₀ G.positive.le
    (G.positive.le.trans hs.le)).mpr hs,sq_nonneg D]) L.2.1 L.2.2 R.2.1 R.2.2
  rw [H] at he
  exact hr.not_ge he
end

-- ShiftGap
section
def MixedBound (X : Finset Pt) (D s t : ℝ) : Prop :=
  ∀ ⦃a b z : Pt⦄, a ∈ X → b ∈ X → z ∈ X → dist a b = D → dist a z = s → dist b z ≤ t

lemma HighThird.three_short (G : HighThird X D s t) (hs : 0.775*D ≤ s)
    (hab : dist a b = D) (hpq : dist p q = D) (hap : dist a p = s)
    (hbq : dist b q = s) (hbp : dist b p = s) (haq : dist a q = t) : False := by
  have J : PairedGap D s a q b p :=
    ⟨G.positive,G.gap,ne_of_length haq G.tpos,hab,(dist_comm _ _).trans hpq,hap,
      (dist_comm _ _).trans hbq,haq.le.trans G.lt.le,hbp.le⟩
  have he := J.product
  rw [hbp,haq] at he
  linarith only [he,mul_le_mul_of_nonneg_right G.height G.positive.le,
    mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 3*s+1.325*D by linarith only [G.positive,G.pos]),
    sq_pos_of_pos G.pos]

namespace LocalRay
variable (G : LocalRay X D s t) (hj : 2 ≤ components X D)
include G hj

lemma shift_gap (hs : 0.775*D ≤ s ∨ MixedBound X D s t)
    (hr : D^2-s^2 < 2*(s^2-t^2)) : False := by
  apply ClearGaps.not_two _ hj (X:=X) (D:=D) (s:=s) (t:=t)
  refine ⟨G,?_,fun _ _ _ _ _ => G.no_balanced hj hr⟩
  intro e a p b q J h k H K
  obtain ⟨z,L⟩ := H
  obtain ⟨w,R⟩ := K
  have ha := outer_X J.edge.left
  have hp := outer_X J.edge.right
  have hb := outer_X J.other.left
  have hq := outer_X J.other.right
  have hab := G.outer_D (L.pins ha hp).1 J.start.toBase
  have hpq := G.outer_D (L.pins ha hp).2 J.finish.toBase
  have hl : dist a p ≤ s := G.cap _ ha _ hp fun h =>
    G.outer_paired.no_side J.edge (G.bar_base G.outer_held outer_X J.edge.left J.edge.right h)
  have hm : dist b q ≤ s := G.cap _ hb _ hq fun h =>
    G.outer_paired.no_side J.other (G.bar_base G.outer_held outer_X J.other.left J.other.right h)
  have ht := G.cap_t ha hq (lt_of_le_of_ne (G.jump_cap J.swap) k)
  refine ht.lt_of_ne fun he => G.shift_avoid hr.le hb hq ha hp
    ((dist_comm _ _).trans hab) ((dist_comm _ _).trans hpq) h he hm hl ?_ R L
  rcases hs with hs|hs
  · by_contra! h'
    exact G.three_short hs hab hpq (G.next ha hp hl h'.2) (G.next hb hq hm h'.1) h he
  exact .inr (hs hb ha hp ((dist_comm _ _).trans hab) h)

lemma strong_scale : s < 0.81*D := by
  by_contra! hs
  exact G.shift_gap hj (.inl (by linarith only [G.pos,hs])) (by linarith only [G.wide_star hj hs,(sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap])

lemma triangle_needed : ¬MixedBound X D s t := by
  intro h
  obtain ⟨a,b,c,z,x,y,F,K,hn⟩ := G.opposite_ways hj
  have hs : dist x y ≤ s := G.cap _ F.hy _ K.hy fun k => G.lt.not_ge
    (K.ay.symm.trans_le ((dist_comm _ _).trans_le (h F.hy K.hy F.xa k ((dist_comm _ _).trans F.ay))))
  exact G.shift_gap hj (.inr h) (F.half_star K hn hs)

end LocalRay
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

open Real
-- StarSpan
section
namespace LocalRay
variable (G : LocalRay X D s t) (hj : 2 ≤ components X D)
include G hj

lemma no_inner_hub (ha : a ∈ hubs X D) (hb : b ∈ hubs X D) (hab : dist a b = D) : False := by
  have hs := G.strong_scale hj
  have hc : 0.81 < cos 0.615 := by
    linarith only [cos_quarter_est (by norm_num : (0:ℝ) ≤ 0.615) (by norm_num)]
  have h₁ := G.pair_floor (by linarith only [hs,G.pos]) ha hb hab
  have h₂ := G.stars_span hj (by norm_num : (0:ℝ) ≤ 0.615)
    (by linarith only [pi_gt_three]) (hs.trans (by linarith only [mul_lt_mul_of_pos_left hc G.pos]))
  have h₃ := sum_le_sum_of_subset_of_nonneg (show ({a,b} : Finset Pt) ⊆ hubs X D from
    insert_subset ha (singleton_subset_iff.mpr hb)) (f:=widthD X D)
    (fun u _ _ => widthD_nonneg _ G.pos)
  rw [sum_pair (ne_of_length hab G.pos)] at h₃
  linarith only [h₁,h₂,h₃,mul_lt_mul_of_pos_right pi_lt_d20 G.pos,G.pos]

lemma no_mark_end (S : Seam (outer X D s) e a b) : ¬ MarkEnd X D s t a b := by
  have hi := (G.no_claim (G.two_clear hj)).2.1
  have hn {u v} (K : Seam (outer X D s) e u v) (h : CenterEnd X D s t u v) : False := by
    have h' := (mem_filter.mp (h.linked G.toTop hi K)).2
    obtain ⟨x,hx,H⟩ := active_support h'
    exact G.no_inner_hub hj (active_sub h') (active_sub hx) H
  exact fun h => h.elim (hn S) (hn S.swap)

lemma paired_bills (ha : a ∈ hubs X D) (J : Jump (outer X D s) e a p b q) :
    BothSlots X D s t a p b q := by
  have ht := G.on_seam J.seam ha
  have hb := (G.no_claim (G.two_clear hj)).2.2.1
  have hd := (mem_filter.mp (show (a,b) ∈ billed X D s t from hb.symm ▸ ht)).2
  obtain ⟨f,u,v,K,hk⟩ := hd.2.resolve_left (G.no_mark_end hj J.seam)
  have H := (hk.resolve_left (G.no_mark_end hj K.rev.seam)).2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (K.edge.sign.trans J.edge.sign.symm) with rfl|rfl
  · obtain rfl := K.edge.unique J.edge
    obtain rfl := K.other.unique J.other
    exact H
  exact (G.one_seam ht (mem_seams.mpr J.seam) (mem_seams.mpr K.seam)).elim

end LocalRay
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- StarShift
section
namespace LocalRay
variable (G : LocalRay X D s t) (hj : 2 ≤ components X D)
include G hj

lemma star_low : s < 0.775*D := by
  by_contra! hs
  apply G.shift_gap hj (.inl hs)
  obtain ⟨a,b,c,z,x,y,F,K,h⟩ := G.opposite_ways hj
  have hd := G.pos
  have hr := dist_pos.mpr F.az
  have hh := F.double_radius K h (show 0 ≤ 1.18*D by positivity) (by
    linarith only [(sq_le_sq₀ (by positivity) G.positive.le).mpr hs,
      sq_cap (G.bound _ F.hy _ K.hy),sq_nonneg D])
  obtain ⟨p,hp,_,he,hu,_⟩ := F.height_param
  have hp' : p ≤ D := (sq_le_sq₀ hp.le hd.le).mp (by linarith only [he,sq_nonneg (dist b c)])
  linarith only [hu,hh,mul_le_mul_of_nonneg_right hp' hr.le,
    mul_lt_mul_of_pos_right (show dist a z < 0.27*D by
      linarith only [F.thin.fraction,hs,hd]) hr,mul_pos hd hr]

lemma other_pin (F : Way X D s t a b c z x) (K : Way X D s t a c b z y) (hne : x ≠ y)
    (W : FanSeat X D s t a b w) (J : Jump (outer X D s) e a p b q) : dist a q = s := by
  by_contra hn
  have hu : dist x y ≤ s := G.cap _ F.hy _ K.hy fun hk =>
    hn (F.local_out G W J (pin_outer (mem_pin F.hy K.hy hk))).2.1
  have hr := F.half_star K hne hu
  have B := G.paired_bills hj F.hub J
  have h₁ : dist b p = s ∧ dist a q = t :=
    B.2.resolve_right (fun h => hn (h.elim And.right (fun k => k.2.1)))
  obtain ⟨H,K'⟩ := B.1
  obtain ⟨v,L⟩ := H
  obtain ⟨u,R⟩ := K'
  have ha := outer_X J.edge.left
  have hp := outer_X J.edge.right
  have hb := outer_X J.other.left
  have hq := outer_X J.other.right
  have hab := G.outer_D (L.pins ha hp).1 J.start.toBase
  have hpq := G.outer_D (L.pins ha hp).2 J.finish.toBase
  have hl : dist a p ≤ s := G.cap _ ha _ hp fun h =>
    G.outer_paired.no_side J.edge (G.bar_base G.outer_held outer_X J.edge.left J.edge.right h)
  have hm : dist b q ≤ s := G.cap _ hb _ hq fun h =>
    G.outer_paired.no_side J.other (G.bar_base G.outer_held outer_X J.other.left J.other.right h)
  have h₂ : dist b q = s := by
    apply G.next hb hq hm
    exact lt_of_not_ge fun h => G.shift_avoid hr.le hb hq ha hp
      ((dist_comm _ _).trans hab) ((dist_comm _ _).trans hpq) h₁.1 h₁.2 hm hl (.inl h) R L
  have hh := G.triangle_cover (L.pins ha hp).2 (R.pins hb hq).2 F.vb hpq
    (h₁.1.ge.trans_eq (dist_comm _ _)) (h₂.ge.trans_eq (dist_comm _ _)) F.vc F.ne.symm
  rcases hh with k|k|k
  · exact J.edge.ne (tipsD_unique K.leaf ha hp ((dist_comm _ _).trans F.ac) ((dist_comm _ _).trans k))
  · exact J.across.ac (tipsD_unique K.leaf ha hq ((dist_comm _ _).trans F.ac) ((dist_comm _ _).trans k))
  exact G.no_triangle F.xa F.xb F.xc F.ab F.ac k

end LocalRay
end

-- StarEnd
section
lemma LocalRay.star_fail (G : LocalRay X D s t) (hj : 2 ≤ components X D)
    (F : Way X D s t a b c z x) (K : Way X D s t a c b z y) (hn : x ≠ y)
    (S : Seam (outer X D s) e a b) : False := by
  obtain ⟨p,H⟩ := G.outer_paired.advance S.sign S.left
  obtain ⟨q,J⟩ := S.next_jump G.outer_paired H
  obtain ⟨_,_,_,w,F',W,_⟩ := clash_witness (G.all_clash hj F.dir)
  have he := G.other_pin hj F K hn W J
  have B := G.paired_bills hj F.hub J
  have h₁ := (F.local_center_length G W J he B.1.2).1
  have h₂ := F.ends.chord.trans_lt (G.little_star hj (G.star_low hj).le F.hub)
  rw [← h₁] at h₂
  obtain ⟨v,L⟩ := B.1.1
  have ha := outer_X J.edge.left
  have hp := outer_X J.edge.right
  have hpq := G.outer_D (L.pins ha hp).2 J.finish.toBase
  have hl : dist a p ≤ s := G.cap _ ha _ hp fun h =>
    G.outer_paired.no_side J.edge (G.bar_base G.outer_held outer_X J.edge.left J.edge.right h)
  have hr := cross_product_lower rfl F.ab hpq he.le ((dist_comm _ _).trans_le (G.jump_cap J))
  have hd := G.pos
  linarith only [hr,mul_le_mul hl h₂.le dist_nonneg G.positive.le,
    mul_le_mul_of_nonneg_right (G.star_low hj).le hd.le,
    (sq_le_sq₀ G.positive.le (by positivity)).mpr (G.star_low hj).le,sq_pos_of_pos hd]

theorem LocalRay.one_component (G : LocalRay X D s t) : components X D = 1 := by
  have := G.positive_components
  by_contra h
  have hj : 2 ≤ components X D := by omega
  obtain ⟨_,_,_,_,_,_,F,K,h⟩ := G.opposite_ways hj
  rcases G.to_seam (by norm_num : (1:ℝ)^2=1) F.dir with H|H <;>
    exact G.star_fail hj F K h (mem_seams.mp H)
end

-- TwoEnd
section
/-- Only a connected nontrivial diameter graph could survive in the high range. -/
theorem HighThird.connected (G : HighThird X D s t) : components X D = 1 := by
  have := G.positive_components
  by_contra hn
  have hj : 2 ≤ components X D := by omega
  have := G.few_components
  have := G.isolated_lt G.has_hub
  have := G.not_six hj
  have := G.hub_edges
  exact hn (G.ray_of_two ⟨hj,by omega,by omega⟩).one_component
end

-- PathCover
section
lemma Top.cover_free (G : Top X D s) (hh : 4 ≤ (hubs X D).card)
    (B : Base (active X D) a b) (h : Spin e a x b)
    (H : VertexCoverD (spine X D) D {x,a,b}) :
    ∃ u ∈ tipsD X D, dist u x = D ∧ dist u a ≤ s ∧ dist u b ≤ s ∧ dist a x ≤ s := by
  let A : Finset Pt := {x,a,b}
  have hc : A.card = 3 := by simp [A,h.ab.symm,h.bc,h.ac]
  have hj := G.positive_components
  have sub : A ⊆ spine X D := by
    have h₁ : VertexCoverD (spine X D) D (A ∩ spine X D) := by
      intro u v hu hv huv
      exact (H hu hv huv).imp (fun k => mem_inter.mpr ⟨k,hu⟩) (fun k => mem_inter.mpr ⟨k,hv⟩)
    have := G.spine_cover inter_subset_right h₁
    have he := eq_of_subset_of_card_le (inter_subset_left (s₁:=A) (s₂:=spine X D)) (by omega)
    exact inter_eq_left.mp he
  have h₀ := G.missed_hubs sub H
  have h₁ := G.spine_cover sub H
  have hm := mult_nonzero G.pos (show a ∈ ({a,b} : Finset Pt) by simp)
    (show b ∈ ({a,b} : Finset Pt) by simp) (G.base_pin B)
  have hn : distMult A D = distMult {a,b} D +
      ((if dist x a = D then 1 else 0) + if dist x b = D then 1 else 0) := by
    unfold A
    rw [mult_insert_sum (by simp [h.ab.symm,h.bc]) G.pos]
    rw [sum_insert (by simp [h.ac]),sum_singleton]
  have h₂ := card_sdiff_add_card_inter (hubs X D) A
  have h₃ : hubs X D ∩ A = A := eq_of_subset_of_card_le inter_subset_right (by omega)
  have hx : x ∈ hubs X D :=
    (mem_inter.mp (h₃.symm ▸ (show x ∈ A by simp [A]) : x ∈ hubs X D ∩ A)).1
  have hxa : dist x a ≠ D := by intro k;rw [if_pos k] at hn;omega
  have hxb : dist x b ≠ D := by intro k;rw [if_pos k] at hn;omega
  have hsub : ¬ shell X x D ⊆ hubs X D \ A := fun k => by
    have := card_le_card k
    have := (mem_heavy.mp hx).2
    omega
  obtain ⟨u,hu,hnu⟩ := not_subset.mp hsub
  obtain ⟨hu,hxu⟩ := mem_shell.mp hu
  have xf := active_sub (hubs_pin hx)
  have hux := (dist_comm _ _).trans hxu
  have ht : u ∈ tipsD X D := by
    refine mem_sdiff.mpr ⟨mem_pin hu xf hux,fun k => hnu (mem_sdiff.mpr ⟨k,?_⟩)⟩
    simp only [A,mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact (ne_of_length hxu G.pos) rfl
    · exact hxa hxu
    exact hxb hxu
  exact ⟨u,ht,hux,G.cap _ hu _ (active_sub B.left) fun k =>
    h.ab.symm (tipsD_unique ht xf (active_sub B.left) hux k),
    G.cap _ hu _ (active_sub B.right) fun k =>
      h.bc (tipsD_unique ht xf (active_sub B.right) hux k),
    G.cap _ (active_sub B.left) _ xf fun k => hxa ((dist_comm _ _).trans k)⟩
end

-- PathSide
section
namespace HighThird
variable (G : HighThird X D s t)
include G

lemma obstacle_cover (S : ShortFan X D t) (hz : z ∈ lastLayer X D s)
    (B : Base (active X D) a b) (hza : dist z a = s) (hb : t ≤ dist z b)
    (he : e^2=1) (hs : Spin e z a b) (hx : x ∈ active X D) (h : Spin e a x b)
    (hzx : dist z x = s) :
    VertexCoverD (spine X D) D {x,a,b} := by
  have aux {u : Pt} (hu : u ∈ spine X D) (hk : Spin e a u b) : u = x := by
    by_contra hn
    have hzu := G.obstacle_pin S hz B (G.lt.le.trans_eq hza.symm) hb he hs (spine_sub hu) hk
    have hh : ({a,u,x} : Finset Pt) ⊆ shell (active X D) z s := by
      rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_shell.mpr ⟨B.left,hza⟩,mem_shell.mpr ⟨spine_sub hu,hzu⟩,mem_shell.mpr ⟨hx,hzx⟩⟩
    have hi := (card_le_card hh).trans (G.rest_two (last_rest hz))
    simp [hn,h.ab,hk.ab] at hi
  intro u v hu hv huv
  by_contra! hn
  simp only [mem_insert,mem_singleton,not_or] at hn
  rcases G.held.spin_or he B.left B.right (spine_sub hu) B.ne (Ne.symm hn.1.2.1) (Ne.symm hn.1.2.2) with k|k
  · exact hn.2.1 (aux hv (spin_neg.mp (B.cross (G.pin_base (spine_X hu) (spine_X hv) huv)
      (by simpa using he : (-e)^2=1) k.rev (Ne.symm hn.2.2.1) (Ne.symm hn.2.2.2))))
  exact hn.1.1 (aux hu k)

lemma path_opposite (S : ShortFan X D t) (hh : 4 ≤ (hubs X D).card) :
    OppositeShort X D s t := by
  intro z a b hz B hza
  by_contra! hb
  have hzb := (G.cap_t (last_X hz) (active_sub B.right)
    ((G.rest_limit (last_rest hz) (active_sub B.right)).lt_of_ne
      (G.no_both (last_rest hz) (active_sub B.left) (active_sub B.right) (G.base_pin B) hza))).antisymm hb
  obtain ⟨e,he,hs⟩ := dir_of_ne (G.not_turned hz (active_sub B.left) (active_sub B.right)
    (G.base_pin B) hza hzb)
  have ha := G.lt.le.trans_eq hza.symm
  obtain ⟨x,hx,h,hzx⟩ := G.has_obstacle S hz B ha hb he hs
  obtain ⟨u,hu,hux,hua,hub,hax⟩ := G.cover_free hh B h (G.obstacle_cover S hz B hza hb he hs hx h hzx)
  obtain ⟨h₁,h₂⟩ := G.arc_split (pin_outer B.left) (pin_outer B.right) (last_X hz) (active_sub hx) hs h
  have H := G.wide G.wide_t_sq (active_sub B.left) (active_sub B.right) ha hb he h₁ h₂ hs
  have h₀ := active_sub (sdiff_subset hu)
  exact G.small_center H (active_sub B.left) h₀ hza hzx hb hax
    (G.rest_limit (last_rest hz) h₀) hux hua hub

end HighThird
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- PathFloor
section
lemma Top.path_pair (T : Top X D s) (hs : s ≤ 0.793*D)
    (ha : a ∈ hubs X D) (hb : b ∈ hubs X D) (hab : dist a b = D) :
    0.917*D ≤ widthD X D a + widthD X D b := by
  obtain ⟨c,F⟩ := T.another_end ha (T.hub_visible hb hab)
  obtain ⟨d,K⟩ := T.another_end hb (T.hub_visible ha ((dist_comm _ _).trans hab))
  have h : 0.8965 < cos 0.4585 := by
    linarith only [cos_quarter_est (by norm_num : (0:ℝ) ≤ 0.4585) (by norm_num)]
  have hh : 0.4585 ≤ (fanAngle (active X D) a+fanAngle (active X D) b)/2 := by
    by_contra! k
    have hc := cos_le_cos_of_nonneg_of_le_pi (by linarith only [F.angles.1,K.angles.1])
      (by linarith only [pi_gt_three]) k.le
    linarith only [F.pair_ratio K,mul_lt_mul_of_pos_left (h.trans_le hc) T.pos,hs]
  unfold widthD
  linarith only [mul_le_mul_of_nonneg_left hh T.pos.le]

namespace HighThird
variable (G : HighThird X D s t)
include G

lemma hub_leaf (hh : 4 ≤ (hubs X D).card) (ha : a ∈ hubs X D) : (shell (hubs X D) a D).Nonempty := by
  have hj := G.connected
  have he := mult_add ha G.pos
  rw [shell_erase G.pos] at he
  have hi := G.hub_edges
  by_cases h : ((hubs X D).erase a).Nonempty
  · have := G.toBad.forest.strict G.pos ((erase_subset _ _).trans hubs_X) h
    have := card_erase_add_one ha
    exact card_pos.mp (by omega)
  have hs := card_erase_add_one ha
  rw [not_nonempty_iff_eq_empty.mp h,card_empty] at hs
  omega

lemma path_ends (hh : 4 ≤ (hubs X D).card) :
    ∃ a ∈ hubs X D, ∃ b ∈ (hubs X D).erase a, dist a b = D ∧
      0 < distMult (((hubs X D).erase a).erase b) D := by
  obtain ⟨a,ha,hs⟩ := G.toBad.forest _ hubs_X G.has_hub
  obtain ⟨b,hb⟩ := G.hub_leaf hh ha
  obtain ⟨hb,hab⟩ := mem_shell.mp hb
  have h₀ := ne_of_length hab G.pos
  have h₁ := mem_erase.mpr ⟨h₀.symm,hb⟩
  refine ⟨a,ha,b,h₁,hab,?_⟩
  have e := mult_add ha G.pos
  have e' := mult_add h₁ G.pos
  rw [shell_erase G.pos] at e e'
  have k : shell ((hubs X D).erase a) b D ⊆ (shell (hubs X D) b D).erase a := by
    intro x hx
    exact mem_erase.mpr ⟨(mem_erase.mp (shell_sub hx)).1,shell_mono (erase_subset _ _) hx⟩
  have := card_le_card k
  have := card_erase_add_one (show a ∈ shell (hubs X D) b D from
    mem_shell.mpr ⟨ha,(dist_comm _ _).trans hab⟩)
  have := G.hubs_two b
  have := G.connected
  have := G.hub_edges
  omega

lemma path_floor (hh : 4 ≤ (hubs X D).card) : 0.793*D < s := by
  by_contra! hs
  obtain ⟨a,ha,b,hb,hab,k⟩ := G.path_ends hh
  have h₁ := G.path_pair hs ha (mem_erase.mp hb).2 hab
  have h₂ : 0.917*D ≤ ∑ x ∈ ((hubs X D).erase a).erase b, widthD X D x := by
    by_contra! hn
    apply k.ne'
    apply empty_mult G.pos
    intro u hu v hv huv
    have he := G.path_pair hs (mem_erase.mp (mem_erase.mp hu).2).2
      (mem_erase.mp (mem_erase.mp hv).2).2 huv
    have hk := single_le_sum (f:=widthD X D) (fun x _ => widthD_nonneg x G.pos)
      (mem_erase.mpr ⟨(ne_of_length huv G.pos).symm,hv⟩)
    rw [← sum_erase_add _ _ hu] at hn
    linarith only [he,hk,hn]
  have hc : 0.793 < cos 0.654 := by
    linarith only [cos_quarter_est (by norm_num : (0:ℝ) ≤ 0.654) (by norm_num)]
  have h := G.span_floor (by norm_num : (0:ℝ) ≤ 0.654) (by linarith only [pi_gt_three])
    (by linarith only [hs,mul_lt_mul_of_pos_left hc G.pos])
  rw [G.connected,Nat.cast_one,← sum_erase_add _ _ ha,← sum_erase_add _ _ hb] at h
  linarith only [h,h₁,h₂,mul_lt_mul_of_pos_right pi_lt_d20 G.pos,G.pos]

end HighThird
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- PathRay
section
lemma HighThird.path_ray (G : HighThird X D s t) (hh : 4 ≤ (hubs X D).card) :
    LocalRay X D s t := by
  have S := G.short_fans (by rw [G.spine_size,G.connected];omega)
  have R := G.path_opposite S hh
  exact ⟨G,fun _ _ _ _ _ _ _ _ => ⟨S,fun _ => .inr ⟨G.connected,by
    linarith only [G.path_floor hh,G.pos]⟩⟩,R,fun _ _ _ _ _ _ hz hx => G.two_partner S R hz hx⟩

namespace LocalRay
variable (G : LocalRay X D s t)
include G

lemma needs_claim : (claims X D s t).Nonempty := by
  have := G.basic
  have := G.connected
  exact card_pos.mp (by omega)

lemma path_count :
    1 + 2*(zeroT X X D s t).card + (oneT X X D s t).card + lostMiddle X D s t ≤
        (claims X D s t).card ∧
    (claims X D s t).card + 2 ≤ (hubs X D).card ∧ (hubs X D).card ≤ 5 := by
  have := G.connected
  have := G.basic
  have := G.claim_small G.needs_claim
  have := G.hub_edges
  have := G.isolated_lt G.has_hub
  obtain ⟨A,ha,hc,H⟩ := G.three_cover
  have := G.spine_cover ha H
  omega

end LocalRay
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- PathChord
section
lemma PairedGap.apex (J : PairedGap D s b c u v) (h : dist a b = dist a c)
    (ha : dist a b ≤ s) (hu : dist a u = D)
    (hs : 0.793*D ≤ s) (ht : 0.58*D ≤ t) (hk : 5*s < 7*t) :
    dist a b < t := by
  obtain ⟨F,hp⟩ := positive_axis J.ne u
  obtain ⟨k,_,_,_,h₀,h₁,h₂⟩ := J.coordinates F
  have h₃ := F.metric a b
  have h₄ := F.metric a u
  rw [F.midpoint J.ne h,F.left,F.start] at h₃
  rw [hu,F.midpoint J.ne h] at h₄
  have hd := J.pos.trans J.gap
  have hy : 0.68*D ≤ F.v u := le_of_sq_le_sq (by
    linarith only [h₂,(sq_le_sq₀ (by positivity) J.pos.le).mpr hs,sq_nonneg D]) hp
  have hz : F.v a ≤ D := le_of_sq_le_sq (by
    linarith only [h₃,sq_cap (ha.trans J.gap.le),sq_nonneg (dist b c)]) hd.le
  have hv : -0.32*D ≤ F.v a := by
    have h' : F.v u - F.v a ≤ D := le_of_sq_le_sq
      (by linarith only [h₄,sq_nonneg (F.u u)]) hd.le
    linarith only [h',hy]
  have hw : F.v a ≤ 0.32*D := by
    by_contra! hm
    have hv' : 0.75*D^2 ≤ (F.v u - F.v a)^2 := by
      linarith only [h₄,sq_cap (J.pq.trans J.gap.le),congrArg (fun w : ℝ => w^2) h₀]
    have hu' : F.v u ≤ D := le_of_sq_le_sq (by
      linarith only [h₁,(sq_lt_sq₀ J.pos.le hd.le).mpr J.gap,sq_nonneg (dist b c/2-F.u u)]) hd.le
    by_cases hh : F.v u ≤ F.v a
    · linarith only [hv',mul_nonneg (sub_nonneg.mpr hh)
        (show 0 ≤ 0.32*D-(F.v a-F.v u) by linarith only [hy,hz]),
        mul_le_mul_of_nonneg_right (show F.v a - F.v u ≤ 0.32*D by linarith only [hy,hz]) hd.le,
        sq_pos_of_pos hd]
    have hh' : 0.86*D ≤ F.v u-F.v a := le_of_sq_le_sq
      (by linarith only [hv',sq_nonneg D]) (sub_nonneg.mpr (le_of_not_ge hh))
    linarith only [hh',hu',hm,hd]
  have he : 0 < t := by linarith only [ht,hd]
  apply (sq_lt_sq₀ dist_nonneg he.le).mp
  linarith only [h₃,sq_cap J.ab,(sq_lt_sq₀ (by have := J.pos;positivity) (by positivity)).mpr hk,
    mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ 0.32*D+F.v a by linarith only [hv]),
    (sq_le_sq₀ (by positivity) he.le).mpr ht,sq_pos_of_pos hd]

namespace FullClaim
variable (F : FullClaim X D s t a u v b c z w) (G : LocalRay X D s t)
include F G

lemma trapezoid_path : PairedGap D s b c u v := by
  have hbc : dist b c ≤ s := F.cap _ F.L.xc _ F.R.xc
    (G.no_pentagon F.L.xc F.R.xc F.xc F.xu F.xa ·
      ((dist_comm _ _).trans F.R.ac) F.R.ab F.ua F.L.ac)
  exact ⟨G.positive,G.gap,fun h => G.lt.ne ((F.local_zc G).symm.trans (h ▸ F.L.zc)),
    (dist_comm _ _).trans F.L.ac,(dist_comm _ _).trans F.R.ac,
    (dist_comm _ _).trans (F.swap.local_uc G),(dist_comm _ _).trans (F.local_uc G),hbc,F.ac⟩

lemma small_apex (hh : 4 ≤ (hubs X D).card) : dist a b < t :=
  (F.trapezoid_path G).apex (F.local_chords G).symm F.L.cap_bc F.ua
    (G.path_floor hh).le G.t_floor.le G.tight_t

end FullClaim
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- PathFour
section
/-- The six vertices of the reduced path, named in the order b,u,a,v,c,d. -/
structure PathFour (X : Finset Pt) (D s t : ℝ) (a u v b c d z w : Pt) : Prop
    extends FullClaim X D s t a u v b c z w, LocalRay X D s t where
  count : (hubs X D).card = 4
  right : FanEnds X D s c v d
  hb : b ∈ tipsD X D
  hd : d ∈ tipsD X D

namespace FullClaim
variable (F : FullClaim X D s t a u v b c z w) (G : LocalRay X D s t)
include F G

lemma fourth (hh : (hubs X D).card = 4) : c ∈ hubs X D ∨ b ∈ hubs X D := by
  have sub : ({a,u,v} : Finset Pt) ⊆ hubs X D :=
    insert_subset F.vu (insert_subset F.L.hub (singleton_subset_iff.mpr F.R.hub))
  obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,u,v} : Finset Pt).card < (hubs X D).card by
      simp [hh,F.U.ne,F.V.ne,F.ne])
  have h : hubs X D = {x,a,u,v} := by
    refine (eq_of_subset_of_card_le (insert_subset hx sub) ?_).symm
    rw [card_insert_of_notMem hn]
    simp [hh,F.U.ne,F.V.ne,F.ne]
  simp only [mem_insert,mem_singleton,not_or] at hn
  obtain ⟨p,hp⟩ := G.hub_leaf hh.ge hx
  obtain ⟨hp,hxp⟩ := mem_shell.mp hp
  have k := G.hub_visible hx ((dist_comm _ _).trans hxp)
  rw [h] at hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact ((ne_of_length hxp G.pos) rfl).elim
  · exact ((F.cases k).elim hn.2.1 hn.2.2).elim
  · exact .inr ((F.L.ends.cases k).resolve_left hn.1 ▸ hx)
  exact .inl ((F.R.ends.cases k).resolve_left hn.1 ▸ hx)

lemma fourth_set (hh : (hubs X D).card = 4) (hc : c ∈ hubs X D) :
    hubs X D = {c,a,u,v} := by
  have hcu := (ne_of_length (F.local_uc G) G.positive).symm
  have hcv := (ne_of_length F.R.ac G.pos).symm
  refine (eq_of_subset_of_card_le (insert_subset hc (insert_subset F.vu
    (insert_subset F.L.hub (singleton_subset_iff.mpr F.R.hub)))) ?_).symm
  simp [hh,hcu,hcv,F.R.ne.symm,F.U.ne,F.V.ne,F.ne]

lemma extend_four (hh : (hubs X D).card = 4) (hc : c ∈ hubs X D) :
    ∃ d, PathFour X D s t a u v b c d z w := by
  obtain ⟨d,K⟩ := G.another_end hc (G.hub_visible F.R.hub ((dist_comm _ _).trans F.R.ac))
  have h := F.fourth_set G hh hc
  have hbu := (ne_of_length F.L.ac G.pos).symm
  have hbv := (ne_of_length (F.swap.local_uc G) G.positive).symm
  have hbc := (F.trapezoid_path G).ne
  have hb : b ∈ tipsD X D := mem_sdiff.mpr ⟨F.L.vc,by
    simp [h,hbc,F.L.ne.symm,hbu,hbv]⟩
  have hdu : d ≠ u := fun k => G.gap.ne ((F.local_uc G).symm.trans
    ((dist_comm _ _).trans (k ▸ K.uc)))
  have hda : d ≠ a := fun k => (F.R.cap_bc.trans_lt G.gap).ne
    ((dist_comm _ _).trans (k ▸ K.uc))
  have hd : d ∈ tipsD X D := mem_sdiff.mpr ⟨K.V.right,by
    simp [h,K.V.ne.symm,hdu,hda,K.ne.symm]⟩
  exact ⟨d,{ F, G with count := hh, right := K, hb := hb, hd := hd }⟩

end FullClaim

lemma HighThird.path_four (G : HighThird X D s t) (hh : (hubs X D).card = 4) :
    ∃ a u v b c d z w, PathFour X D s t a u v b c d z w := by
  have L := G.path_ray hh.ge
  obtain ⟨a,ha⟩ := L.needs_claim
  obtain ⟨u,v,b,c,z,w,F⟩ := L.full_claim ha
  rcases F.fourth L hh with h|h
  · obtain ⟨d,K⟩ := F.extend_four L hh h
    exact ⟨a,u,v,b,c,d,z,w,K⟩
  obtain ⟨d,K⟩ := F.swap.extend_four L hh h
  exact ⟨a,v,u,c,b,d,w,z,K⟩
end

-- PathEnds
section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma uc_s : dist u c = s := F.local_uc F.toLocalRay
lemma vb_s : dist v b = s := F.toFullClaim.swap.local_uc F.toLocalRay
lemma ac_eq : dist a c = dist a b := F.local_chords F.toLocalRay
lemma ab_t : dist a b < t := F.small_apex F.toLocalRay F.count.ge
lemma bc_s : dist b c ≤ s := (F.trapezoid_path F.toLocalRay).ab
lemma uv_ne : u ≠ v := F.ne
lemma uc_ne : u ≠ c := ne_of_length F.uc_s F.positive
lemma bd_ne : b ≠ d := by
  intro h
  exact F.uc_ne (tipsD_unique F.hb F.xa F.R.xc
    ((dist_comm _ _).trans F.L.ac) ((dist_comm _ _).trans (h.symm ▸ F.right.uc)))

lemma left_dir : (u,b) ∈ terminalDirs X D :=
  mem_terminalDirs.mpr ⟨mem_fanDirs.mpr ⟨F.L.hub,F.L.ends.hc⟩,F.hb⟩
lemma right_dir : (c,d) ∈ terminalDirs X D :=
  mem_terminalDirs.mpr ⟨mem_fanDirs.mpr ⟨F.right.vu,F.right.hc⟩,F.hd⟩

lemma ends : terminalDirs X D = {(u,b),(c,d)} := by
  have := F.terminal_count
  have := F.connected
  refine (eq_of_subset_of_card_le (insert_subset F.left_dir
    (singleton_subset_iff.mpr F.right_dir)) ?_).symm
  rw [card_pair (by simp [F.uc_ne])]
  omega

lemma next_d (S : Seam (active X D) e u b) : Spin e u b d := by
  have h₁ := S.last F.L.ends.U F.L.ne
  have h₂ := S.toBase.cross F.V S.sign h₁ F.ne (ne_of_length F.vb_s F.positive).symm
  have h₃ := S.toBase.cross F.R.ends.V (sign_neg S.sign) h₂.rev
    F.uc_ne (F.trapezoid_path F.toLocalRay).ne
  exact S.toBase.cross F.right.V S.sign (spin_neg.mp h₃)
    (show u ≠ d from fun h => (mem_sdiff.mp F.hd).2 (h ▸ F.L.hub)) F.bd_ne

lemma facing (J : Jump (outer X D s) e u p b q) (hp : p ∈ active X D) :
    p = c ∧ q = d := by
  have S := (F.seam_outer F.L.va).mp J.seam
  have k := F.hub_or hp J.finish.toBase
    (by have := F.isolated_lt F.has_hub;rw [F.connected] at this;omega)
  rcases k with k|k
  · have h := F.on_seam J.rev.seam k
    rw [F.ends] at h
    simp [J.edge.ne.symm] at h
    exact h
  have h := F.on_seam J.rev.swap.seam k
  rw [F.ends] at h
  simp [J.across.ac.symm] at h
  exact (J.front.skew (h.2.symm ▸ F.next_d S)).elim

lemma jump : ∃ e p q, Jump (outer X D s) e u p b q := by
  obtain ⟨e,S⟩ : ∃ e, Seam (outer X D s) e u b := by
    rcases F.to_seam (by norm_num : (1:ℝ)^2=1) F.left_dir with h|h <;>
      exact ⟨_,mem_seams.mp h⟩
  obtain ⟨p,L⟩ := F.outer_paired.advance S.sign S.left
  exact ⟨e,p,S.next_jump F.outer_paired L⟩

end PathFour
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- PathEqual
section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma first_way (h : (u,b) ∈ billed X D s t) :
    ∃ y x, Way X D s t u b a z y ∧ FanSeat X D s t u b x := by
  obtain ⟨p,i,y,x,L,H,_⟩ := clash_witness (billed_clash h)
  have h₁ : p = a := (F.L.ends.cases L.ends.hc).resolve_right L.ne.symm
  subst p
  have h₂ := F.long_unique F.strong_ratio F.L.xb F.L.xc L.xz F.L.xz F.L.ne
    L.zc L.zb F.L.zb F.L.zc
  subst i
  exact ⟨y,x,L,H⟩

lemma next_way (h : (c,d) ∈ billed X D s t) :
    ∃ i y x, Way X D s t c d v i y ∧ FanSeat X D s t c d x := by
  obtain ⟨p,i,y,x,L,H,_⟩ := clash_witness (billed_clash h)
  have h₁ : p = v := (F.right.cases L.ends.hc).resolve_right L.ne.symm
  subst p
  exact ⟨i,y,x,L,H⟩

lemma reflected (L : Way X D s t u b a z y) (hy : c ≠ y) :
    dist b y = dist a b ∧ dist a y = dist b c ∧
      dist b c ^ 2 = dist a b ^ 2 + dist a b * dist c y := by
  let H := ruler F.L.ne
  have hu := H.midpoint F.L.ne (F.L.ab.trans F.L.ac.symm)
  have hz := H.midpoint F.L.ne (F.L.zb.trans F.L.zc.symm)
  have h₁ := H.metric u c
  have h₂ := H.metric u y
  have h₃ := H.metric z c
  have h₄ := H.metric z y
  rw [F.uc_s,hu] at h₁
  rw [L.ay,hu] at h₂
  rw [F.local_zc F.toLocalRay,hz] at h₃
  rw [L.zy,hz] at h₄
  have h₅ := H.metric u z
  rw [hu,hz] at h₅
  have hv : H.v c = H.v y := sub_eq_zero.mp
    ((mul_eq_zero.mp (show (H.v u-H.v z)*(H.v c-H.v y)=0 by linarith only [h₁,h₂,h₃,h₄])).resolve_left
      (by intro k;rw [k] at h₅;linarith only [h₅,sq_pos_of_pos (dist_pos.mpr F.L.az)]))
  rw [hv] at h₁
  have h₆ := H.metric c y
  rw [hv] at h₆
  have h₇ : (H.u c)^2 = (H.u y)^2 := by linarith only [h₁,h₂]
  have hk : H.u c = - H.u y :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp h₇).resolve_left fun k => by
      rw [k] at h₆
      linarith only [h₆,sq_pos_of_pos (dist_pos.mpr hy)]
  have h₈ := H.metric a c
  have h₉ := H.metric b c
  have h₁₀ := H.metric a y
  have h₁₁ := H.metric b y
  rw [F.ac_eq,H.left,H.start,hv,hk] at h₈
  rw [H.right,H.finish,hv,hk] at h₉
  rw [H.left,H.start] at h₁₀
  rw [H.right,H.finish] at h₁₁
  refine ⟨(sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [h₈,h₁₁]),
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [h₉,h₁₀]),?_⟩
  have he : 2*H.u y = dist c y ∨ 2*H.u y = -dist c y := by
    rw [hk] at h₆
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith only [h₆])
  rcases he with he|he
  · linarith only [h₈,h₉,congrArg (fun w => dist a b * w) he]
  have hl : dist a b ≤ dist b c := calc
    _ = dist b y := (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [h₈,h₁₁])
    _ ≤ dist a y := L.near
    _ = _ := (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [h₉,h₁₀])
  linarith only [h₈,h₉,congrArg (fun w => dist a b * w) he,sq_cap hl,
    mul_pos (dist_pos.mpr F.L.ne) (dist_pos.mpr hy)]

end PathFour
end

-- PathClosed
section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma slot_left (J : Jump (outer X D s) e u c b d) (h : (u,b) ∈ billed X D s t) :
    dist u d = s ∧ dist b d = dist a b ∧ dist a d = dist b c ∧ HasSlot X D s b d ∧
      dist b c ^ 2 = dist a b ^ 2 + dist a b * D := by
  obtain ⟨y,x,L,W⟩ := F.first_way h
  have hn : x ≠ c := by
    rintro rfl
    exact (F.ac_eq.trans_lt F.ab_t).ne ((dist_comm _ _).trans (L.local_other_t F.toLocalRay W))
  obtain ⟨rfl,hx⟩ := ((L.local_places F.toLocalRay W J).resolve_left
    (fun k => hn k.2)).resolve_right (fun k => hn k.1)
  obtain ⟨h₁,h₂,h₃⟩ := F.reflected L F.right.V.ne
  rw [F.right.uc] at h₃
  exact ⟨L.ay,h₁,h₂,⟨x,hx⟩,h₃⟩

lemma inside_small (J : Jump (outer X D s) e u c b d) (h : (u,b) ∈ billed X D s t) :
    dist u v < t := by
  obtain ⟨_,h₁,_,_,h₂⟩ := F.slot_left J h
  have h₃ : 2*D ≤ 3*dist b c := by
    by_contra! hn
    have h₄ : D ≤ dist b c + dist a b := by
      linarith only [F.right.uc,dist_triangle c b d,h₁,dist_comm c b]
    have h₅ : D ≤ 3*dist a b := by linarith only [hn,h₄]
    have hd := F.pos
    have ha : 0 ≤ dist a b := dist_nonneg
    linarith only [h₂,(sq_lt_sq₀ (by positivity) (by positivity)).mpr hn,
      (sq_le_sq₀ hd.le (by positivity)).mpr h₅,mul_le_mul_of_nonneg_right h₅ hd.le]
  have hd := F.pos
  have hbc := dist_pos.mpr (F.trapezoid_path F.toLocalRay).ne
  apply lt_of_mul_lt_mul_left _ hbc.le
  linarith only [(F.trapezoid_path F.toLocalRay).product,
    (sq_lt_sq₀ (by positivity) F.positive.le).mpr (F.path_floor F.count.ge),
    mul_lt_mul_of_pos_left F.t_floor hbc,mul_le_mul_of_nonneg_right h₃ hd.le,sq_pos_of_pos hd]

lemma slot_right (J : Jump (outer X D s) e u c b d) (h : (u,b) ∈ billed X D s t)
    (k : (c,d) ∈ billed X D s t) :
    dist c b = s ∧ dist d v = dist a b ∧ dist u v = dist a b := by
  obtain ⟨i,y,x,L,W⟩ := F.next_way k
  have hn : x ≠ u := by
    rintro rfl
    exact (F.inside_small J h).ne (L.local_other_t F.toLocalRay W)
  obtain ⟨hy,_⟩ := ((L.local_places F.toLocalRay W J.rev).resolve_left
    (fun m => hn m.2)).resolve_right (fun m => hn m.1)
  subst y
  obtain ⟨hud,hbd,_,H,_⟩ := F.slot_left J h
  have hl := (L.local_center_length F.toLocalRay W J.rev L.ay (slot_flip.mp H)).1
  have P : PairedGap D s b d u c :=
    ⟨F.positive,F.gap,F.bd_ne,(dist_comm _ _).trans F.L.ac,(dist_comm _ _).trans F.right.uc,
      (dist_comm _ _).trans L.ay,(dist_comm _ _).trans hud,hbd.trans_le (F.ab_t.le.trans F.lt.le),F.uc_s.le⟩
  have he := (F.trapezoid_path F.toLocalRay).product.trans P.product.symm
  rw [F.uc_s,hbd,dist_comm b c,L.ay,mul_comm (dist a b)] at he
  exact ⟨L.ay,hl.symm.trans ((dist_comm _ _).trans hbd),mul_left_cancel₀ F.positive.ne' he⟩

end PathFour
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- PathProfile
section
/-- A profile without any lower bound on s beyond what is needed for the corner. -/
def PathProfile (D s t r : ℝ) : Prop :=
  0 < s ∧ s < D ∧ 0 < r ∧ r ≤ s ∧
  ∃ p d g : ℝ, 0 < d ∧ d ≤ p ∧ 0 < g ∧ p^2 = D^2-r^2/4 ∧
    2*p*d=D^2-s^2+d^2 ∧ g^2=D^2*r^2-(D^2-s^2+r^2)^2/4 ∧
    D^2*(D^2-2*s^2+t^2) = p*d*(D^2-s^2+r^2)+d*r*g

lemma PathProfile.not_lt (A : PathProfile D s t r) (B : PathProfile D s t l) : ¬ r < l := by
  intro hh
  obtain ⟨hs,hd,hr,h,p,d,g,hp,hpd,hg,ho,he,hy,hz⟩ := A
  obtain ⟨_,_,hl,k,u,f,m,hu,huf,hm,ho',he',hy',hz'⟩ := B
  have h₀ := (sq_lt_sq₀ hr.le hl.le).mpr hh
  have h₁ : d < f := by
    have h' : u < p := (sq_lt_sq₀ (hu.le.trans huf) (hp.le.trans hpd)).mp (by
      linarith only [ho,ho',h₀])
    by_contra! hf
    linarith only [he,he',mul_pos (sub_pos.mpr h') hp,
      mul_nonneg (sub_nonneg.mpr hf) (show 0 ≤ p+u-d-f by linarith only [hpd,huf]),
      mul_pos (sub_pos.mpr h') hu]
  have h₂ : g < m := by
    have hv : 0 < 2*D^2+2*s^2-l^2-r^2 := by
      linarith only [(sq_le_sq₀ hl.le hs.le).mpr k,h₀,sq_pos_of_pos (hs.trans hd)]
    apply (sq_lt_sq₀ hg.le hm.le).mp
    linarith only [hy,hy',mul_pos (sub_pos.mpr h₀) hv]
  have h₃ : p*d < u*f := by
    linarith only [he,he',(sq_lt_sq₀ hp.le hu.le).mpr h₁]
  have ha : 0 < D^2-s^2+r^2 :=
    add_pos (sub_pos.mpr ((sq_lt_sq₀ hs.le (hs.trans hd).le).mpr hd)) (sq_pos_of_pos hr)
  have h₄ := mul_lt_mul h₃ (add_le_add_right h₀.le (D^2-s^2)) ha (mul_nonneg (hu.le.trans huf) hu.le)
  have h₅ := mul_lt_mul (mul_lt_mul h₁ hh.le hr hu.le) h₂.le hg (mul_nonneg hu.le hl.le)
  linarith only [hz,hz',h₄,h₅]

lemma PathProfile.unique (A : PathProfile D s t r) (B : PathProfile D s t l) : r = l :=
  le_antisymm (le_of_not_gt (B.not_lt A)) (le_of_not_gt (A.not_lt B))

lemma FixedCorner.path_profile (F : FixedCorner X D s a b c z) (hay : dist a y = s)
    (hby : dist b y = dist b c) (hzy : dist z y = t) (ht : turn b a c * turn b a y < 0) :
    PathProfile D s t (dist b c) := by
  obtain ⟨p,hp,hp',ho,he,hp₁⟩ := F.height_param
  obtain ⟨g,hg,hg',he'⟩ := F.profile_aux hp ho hay hby ht
  have hr := dist_pos.mpr F.az
  have h₁ := along_eq a z y
  have h₂ := along_eq a b y
  have h₃ := along_eq a c y
  rw [hay,hzy] at h₁
  rw [F.ab,hay,hby] at h₂
  rw [F.ac,hay] at h₃
  have h₄ : 2*p*along a z y = dist a z*(along a b y+along a c y) := by
    apply mul_left_cancel₀ hr.ne'
    have h₅ := F.proj_both y
    rw [← hp₁] at h₅
    linarith only [h₅]
  have hu : p*(D^2-2*s^2+t^2) = dist a z*(D^2-s^2+dist c y^2/2) := by
    linarith only [congrArg (fun r => p*r) h₁,h₄,congrArg (fun r => dist a z*r) h₂,
      congrArg (fun r => dist a z*r) h₃,congrArg (fun r => dist a z*r) ho,
      congrArg (fun r => p*r) he]
  have hf : D^2*(D^2-2*s^2+t^2) =
      p*dist a z*(D^2-s^2+dist b c^2)+dist a z*dist b c*g := by
    apply mul_left_cancel₀ hp.ne'
    linarith only [congrArg (fun r => D^2*r) hu,congrArg (fun r => dist a z*r) he']
  exact ⟨F.positive,F.gap,dist_pos.mpr F.ne,F.cap_bc,p,dist a z,g,hr,hp',hg,ho,he,hg',hf⟩
end

-- PathJoint
section
namespace FullClaim
variable (F : FullClaim X D s t a u v b c z w) (G : LocalRay X D s t)
include F G

lemma path_profile : PathProfile D s t (dist a b) := by
  have H := F.local_edge G
  have K := F.swap.local_edge G
  obtain ⟨e,he,h,k⟩ := H.orientation G.toTop
  have hh := K.next_r G.toTop G.positive (sign_neg he)
    (by rwa [turn_swap,neg_mul,mul_neg,neg_neg])
  apply F.L.path_profile (F.local_uc G) (F.local_chords G) (F.local_zc G)
  exact Spin.opposed k (spin_neg.mp hh) he

lemma local_clear : ∀ x ∈ X, dist a x = D → x = u ∨ x = v := by
  intro x hx h
  by_cases k : x ∈ visible X a D
  · exact F.cases k
  have hh := mem_middleD.mpr (show x ∈ X ∧ dist a x = D ∧ x ∉ visible X a D from ⟨hx,h,k⟩)
  rw [(G.claim_clear F.marked).1] at hh
  exact (notMem_empty _ hh).elim

lemma local_adjacent (h : Spin e a u v) (he : e^2=1) : Step (active X D) e u v := by
  obtain ⟨p,L⟩ := F.pins_paired.advance he F.U.right
  have B := F.U.after F.pins_paired L (fun K => F.ne (K.unique (F.orient h he).2))
  obtain rfl := (F.local_clear G p (active_sub B.right) (F.base_pin B)).resolve_left L.ne.symm
  exact L

end FullClaim

lemma LocalRay.claim_ends (G : LocalRay X D s t) (h : a ∈ claims X D s t) (hu : u ∈ X) (hau : dist a u = D) :
    ∃ v b c z w, FullClaim X D s t a u v b c z w := by
  obtain ⟨i,j,b,c,z,w,F⟩ := G.full_claim h
  rcases F.local_clear G _ hu hau with rfl|rfl
  · exact ⟨_,_,_,_,_,F⟩
  exact ⟨_,_,_,_,_,F.swap⟩
end

-- PathExtra
section
lemma LocalRay.never_tip (G : LocalRay X D s t) (ha : a ∈ claims X D s t)
    (B : Base (active X D) a b) (hb : b ∈ tipsD X D) : False := by
  obtain ⟨u,v,p,q,z,w,K⟩ := G.full_claim ha
  rcases K.local_clear G _ (active_sub B.right) (G.base_pin B) with h|h
  · exact (mem_sdiff.mp hb).2 (h.symm ▸ K.L.hub)
  exact (mem_sdiff.mp hb).2 (h.symm ▸ K.R.hub)

lemma LocalRay.once (G : LocalRay X D s t) (hc : (claims X D s t).card = 1) :
    billed X D s t = terminalDirs X D ∧ hubRemainder X D s t = 0 ∧
    localLayerRemainder X D s t 1 = 0 := by
  have hi := G.improved (by norm_num : (1:ℝ)^2=1)
  have h := G.terminal_count
  have := G.connected
  have hb := card_le_card (billed_sub (X:=X) (D:=D) (s:=s) (t:=t))
  exact ⟨eq_of_subset_of_card_le billed_sub (by omega),by omega,by omega⟩

namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma second (h : v ∈ claims X D s t) :
    ∃ i j, FullClaim X D s t v a c u d i j := by
  obtain ⟨m,p,q,i,j,K⟩ := F.toLocalRay.claim_ends h F.xu F.R.ab
  have h₁ : m = c := (F.R.ends.cases K.hc).resolve_left K.ne.symm
  subst m
  have h₂ : p = u := (F.cases K.L.ends.hc).resolve_right K.L.ne.symm
  subst p
  have h₃ : q = d := (F.right.cases K.R.ends.hc).resolve_left K.R.ne.symm
  subst q
  exact ⟨i,j,K⟩

lemma one (h : v ∉ claims X D s t) : (claims X D s t).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨a,Subset.antisymm ?_ (singleton_subset_iff.mpr F.marked)⟩
  intro x hx
  have hh := claims_sub hx
  rw [F.fourth_set F.toLocalRay F.count F.right.vu] at hh
  simp only [mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl|rfl|rfl
  · exact (F.never_tip hx F.right.V F.hd).elim
  · exact mem_singleton_self _
  · exact (F.never_tip hx F.L.ends.V F.hb).elim
  exact (h hx).elim

lemma joint (h : v ∈ claims X D s t) :
    dist u v = dist a b ∧ dist d v = dist a b ∧ dist a d = s := by
  obtain ⟨i,j,K⟩ := F.second h
  have H := F.toLocalRay
  have hh := (K.path_profile H).unique (F.path_profile H)
  exact ⟨(dist_comm _ _).trans hh,(dist_comm _ _).trans ((K.local_chords H).trans hh),K.local_uc H⟩

end PathFour
end

-- PathSeparation
section
lemma HighThird.short_observers (G : HighThird X D s t)
    (hx : x ∈ X) (hy : y ∈ X) (hw : dist x y < D-t)
    (hn : p ≠ q) (hyp : dist y p = t) (hyq : dist y q = t)
    (hxp : dist x p = s) (hxq : dist x q = s) : t ≤ dist p q := by
  by_contra! hd
  obtain ⟨l,M⟩ := G.minimal
  have he : x ≠ y := by rintro rfl;exact G.lt.ne (hyp.symm.trans hxp)
  have hm := M.le hx hy he
  have h := corner_sq hn he hxp hxq hyp hyq
  have h₀ := M.pos
  have h₁ := G.positive
  have h₂ := G.tpos
  have hr : 0 ≤ 4*s^2-t^2 := by linarith only [(sq_lt_sq₀ h₂.le h₁.le).mpr G.lt,sq_nonneg s]
  have hs : 1.5*s ≤ Real.sqrt (4*s^2-t^2) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt hr]
    linarith only [(sq_lt_sq₀ h₂.le h₁.le).mpr G.lt,sq_nonneg s]
  have hu : s^2-t^2+l^2 ≤ Real.sqrt (4*s^2-t^2)*l := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hr]
    exact weak_chord h₂ h₀ G.lt (by linarith only [hm,hw,G.t_floor,G.pos]) (G.weak_min M)
  have hk : s^2-t^2+dist x y^2 ≤ Real.sqrt (4*s^2-t^2)*dist x y := by
    linarith only [hu,mul_nonneg (sub_nonneg.mpr hm)
      (show 0 ≤ Real.sqrt (4*s^2-t^2)-(dist x y+l) by linarith only [hs,hw,hm,G.high,G.t_floor,G.pos])]
  have hp' : 0 ≤ s^2-t^2+dist x y^2 := by
    linarith only [(sq_lt_sq₀ h₂.le h₁.le).mpr G.lt,sq_nonneg (dist x y)]
  have hh := (sq_le_sq₀ hp' (by positivity)).mpr hk
  rw [mul_pow,Real.sq_sqrt hr] at hh
  linarith only [h,hh,mul_lt_mul_of_pos_right ((sq_lt_sq₀ dist_nonneg h₂.le).mpr hd)
    (sq_pos_of_pos (dist_pos.mpr he))]

lemma LocalCenter.spread (L : LocalCenter X D s t e z a b p x) : t ≤ dist b x :=
  L.short_observers L.xp L.xz L.chord_small L.neq.symm L.zb L.hzx L.pb L.px

lemma Top.matched_jump (T : Top X D s)
    (J : Jump (outer X D s) e u p b q) (hu : u ∈ hubs X D)
    (K : Jump (outer X D s) f u x b y) : x = p ∧ y = q := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (K.edge.sign.trans J.edge.sign.symm) with rfl|rfl
  · exact ⟨K.edge.unique J.edge,K.other.unique J.other⟩
  exact (T.one_seam (T.on_seam J.seam hu) (mem_seams.mpr J.seam) (mem_seams.mpr K.seam)).elim

lemma CenterEnd.side (H : CenterEnd X D s t u b) (hu : u ∈ hubs X D)
    (J : Jump (outer X D s) e u p b q) (ha : a ∈ X) (hua : dist u a = D) (hn : a ≠ b) :
    dist b p = s ∧ ∃ x ∈ X, dist a p = D ∨ (dist a x = D ∧ dist b x = s ∧ t ≤ dist p x ∧ x ≠ u) := by
  obtain ⟨f,z,i,x,L,hz⟩ := H
  obtain ⟨b',q',K⟩ := L.jump
  have h₀ := L.anchor_hub (outer_X K.start.right) (L.outer_D L.va K.start.toBase)
  have he : b' = b := by
    by_contra hh
    exact (mem_sdiff.mp (L.seam_leaf ((L.seam_outer L.va).mp K.seam) hu)).2 (h₀ hh)
  subst b'
  obtain ⟨hp,_⟩ := L.matched_jump J hu K
  subst i
  refine ⟨L.pb,x,L.hx,?_⟩
  exact (L.anchor ha hua hn).imp_right fun k =>
    ⟨k,L.px,L.spread,L.axis.left.bc⟩

lemma CenterEnd.wet (H : CenterEnd X D s t u b) (hu : u ∈ hubs X D)
    (J : Jump (outer X D s) e u p b q) (hp : p ∈ innerEnds X D s)
    (ha : a ∈ X) (hua : dist u a = D) (hn : a ≠ b)
    (h : ∀ x ∈ X, dist a x = D → x = u ∨ x = v) :
    dist b p = s ∧ dist b v = s ∧ t ≤ dist p v := by
  obtain ⟨h₁,x,hx,H⟩ := H.side hu J ha hua hn
  obtain ⟨hax,hbx,hpx,hn⟩ := H.resolve_left (fun k =>
    active_ne_inner (mem_pin' ha (outer_X J.edge.right) k) hp rfl)
  obtain rfl := (h _ hx hax).resolve_left hn
  exact ⟨h₁,hbx,hpx⟩
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- PathOrder
section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma pins_facing (J : Jump (active X D) e u p b q) :
    p = c ∧ q = d := by
  have S := J.seam
  have hp := J.edge.right
  have k := F.hub_or hp ((F.base_outer hp).mpr J.finish.toBase)
    (by have := F.isolated_lt F.has_hub;rw [F.connected] at this;omega)
  rcases k with k|k
  · have h := F.on_seam ((F.seam_outer hp).mpr J.rev.seam) k
    rw [F.ends] at h
    simp [J.edge.ne.symm] at h
    exact h
  have h := F.on_seam ((F.seam_outer J.finish.right).mpr J.rev.swap.seam) k
  rw [F.ends] at h
  simp [J.across.ac.symm] at h
  exact (J.front.skew (h.2.symm ▸ F.next_d S)).elim

lemma wet_order (J : Jump (outer X D s) e u x b y) (K : Jump (active X D) e u c b d)
    (hx : x ∈ innerEnds X D s) :
    Spin e x a d ∧ Spin e x b v ∧ dist x v < dist x d := by
  have S := K.seam
  have h₁ := S.last F.L.ends.U F.L.ne
  have h₂ := S.toBase.cross F.V S.sign h₁ F.ne (ne_of_length F.vb_s F.positive).symm
  have h₃ := F.held.spin F.L.va F.L.vb F.L.vc F.right.V.right h₁ K.across
  have h₄ := K.other.side F.V.right h₂.bc F.right.ne.symm
  have h₅ : Spin e u d v := (F.held.mid_spin F.L.vc F.right.V.right F.V.right F.L.va h₄ h₂.rot).rot.rot
  have O := F.outer_held
  have hu := pin_outer (s:=s) F.L.va
  have ha := pin_outer (s:=s) F.L.vb
  have hb := pin_outer (s:=s) F.L.vc
  have hc := pin_outer (s:=s) F.R.vc
  have hv := pin_outer (s:=s) F.V.right
  have hd := pin_outer (s:=s) F.right.V.right
  have hx' := inner_outer hx
  have hxa := J.edge.side ha F.U.ne.symm (active_ne_inner F.L.vb hx).symm
  have hxc := J.edge.side hc F.uc_ne (active_ne_inner F.R.vc hx).symm
  have hxd := J.edge.side hd K.back.ac (active_ne_inner F.right.V.right hx).symm
  have h₆ := F.held.spin K.edge.left K.edge.right K.start.right K.finish.right K.front K.across
  have h₇ := O.mid_spin hu hx' hc hd hxc h₆
  have h₈ := O.mid_spin hu hx' hd hv hxd h₅
  have hk := O.outer_cost hx' hc hd hv h₇ h₈
  exact ⟨O.mid_spin hu hx' ha hd hxa h₃,O.mid_spin hu hx' hb hv J.front h₂,by
    linarith only [hk,F.right.uc,F.right.ua]⟩

end PathFour

lemma symmetric_radii (ht : 0 < t) (h : Spin e x a d)
    (k : Spin e x b v) (hxa : dist x a = t) (hxv : dist x v = t)
    (hxb : dist x b = s) (hxd : dist x d = s)
    (had : dist a d = s) (hvb : dist v b = s) :
    dist d v = dist a b := by
  have h₁ := along_eq x a d
  have h₂ := along_eq x v b
  have h₃ := coords x a d
  have h₄ := coords x v b
  rw [hxa,hxd,had] at h₁
  rw [hxv,hxb,hvb] at h₂
  rw [hxa,hxd] at h₃
  rw [hxv,hxb] at h₄
  have hl : along x v b = along x a d := by linarith only [h₁,h₂]
  rw [hl] at h₄
  have hr : turn x v b = -turn x a d :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (show turn x v b ^ 2 = turn x a d ^ 2 by
      linarith only [h₃,h₄])).resolve_left fun hk => by
        have hh : 0 < e*turn x v b := hk.symm ▸ (show 0 < e*turn x a d from h)
        exact k.skew hh
  have hu := coord_dot x v b a
  have hw := coord_dot x a d v
  rw [hxv,hl,hr,along_commute x v a,turn_swap x v a] at hu
  rw [hxa] at hw
  have hf : along x b a = along x d v := mul_left_cancel₀ (sq_pos_of_pos ht).ne'
    (by linarith only [hu,hw])
  have h₅ := along_eq x b a
  have h₆ := along_eq x d v
  rw [hxa,hxb,hf,dist_comm b a] at h₅
  rw [hxv,hxd] at h₆
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  linarith only [h₅,h₆]
end

-- PathWet
section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma other_offset (J : Jump (outer X D s) e u x b y) (hx : x ∈ innerEnds X D s)
    (h : (u,b) ∈ billed X D s t) :
    dist b x = s ∧ t ≤ dist x v ∧ dist x a = t := by
  obtain ⟨hb,_,hv⟩ := (F.border_mark J hx F.L.hub h).wet F.L.hub J hx
    F.xu F.L.ab F.L.ne (F.local_clear F.toLocalRay)
  obtain ⟨m,n,H,W⟩ := F.first_way h
  have he : n = x := by
    rcases H.local_places F.toLocalRay W J with k|k|k
    · exact k.2
    · exact (active_ne_inner (k.2.pins (outer_X J.other.left) (outer_X J.other.right)).2
        (F.inner_mate hx J.finish.toBase).1 rfl).elim
    exact k.1
  subst n
  exact ⟨hb,hv,H.local_other_t F.toLocalRay W⟩

lemma wet_chord (J : Jump (outer X D s) e u x b y) (hx : x ∈ innerEnds X D s)
    (h : (u,b) ∈ billed X D s t) (k : (c,d) ∈ billed X D s t) :
    dist d v = dist a b ∧ dist a d = s := by
  obtain ⟨p,q,i,j,K,H,hi⟩ := F.other_border J F.L.va hx
  obtain ⟨hp,hq⟩ := F.pins_facing K
  subst p q
  obtain ⟨_,hd,_⟩ := (F.border_mark H hi F.right.vu k).wet F.right.vu H hi
    F.xc F.right.ua F.right.ne (fun _ hh h => (F.no_extra F.R hh h).symm)
  have had := (dist_comm _ _).trans hd
  obtain ⟨h₁,h₂,h₃⟩ := F.wet_order J K hx
  obtain ⟨hb,hv,ha⟩ := F.other_offset J hx h
  have hd' := F.next (inner_X hx) F.right.xc (F.rest_limit (inner_rest hx) F.right.xc) (hv.trans_lt h₃)
  have hv' := (F.cap_t (inner_X hx) F.xc (h₃.trans_eq hd')).antisymm hv
  exact ⟨symmetric_radii F.tpos h₁ h₂ ha hv' ((dist_comm _ _).trans hb) hd' had F.vb_s,had⟩

lemma middle_angle (hd : dist d v = dist a b) (h : dist a d = s) :
    dist u v = dist a b := by
  have G := F.toLocalRay
  have K : FanEdge X D s v c a d := ⟨F.xc,F.right.xu,F.xu,F.right.xc,F.R.ac,F.R.ab,
    F.right.uc,h,F.R.ne,F.right.ne.symm⟩
  have hh : D^2*deficit (fanAngle (active X D) v) (fanAngle (active X D) c) = D^2-s^2 := by
    rw [F.R.ends.rev.angle,F.right.angle,deficit]
    linarith only [K.length F.toTop]
  rw [← F.local_angles G] at hh
  have hk := F.local_equation G
  rw [deficit_symm] at hk
  have he := deficit_inj F.L.ends.angles F.toFanEnds.angles F.right.angles
    (mul_left_cancel₀ (sq_pos_of_pos F.pos).ne' (hk.trans hh.symm))
  rw [F.toFanEnds.chord_eq,he,← F.right.chord_eq,dist_comm v d,hd]

lemma equal_chords : dist u v = dist a b ∧ dist d v = dist a b ∧ dist a d = s := by
  by_cases h : v ∈ claims X D s t
  · exact F.joint h
  have he := (F.once (F.one h)).1
  have h : (u,b) ∈ billed X D s t := he.symm ▸ F.left_dir
  have k : (c,d) ∈ billed X D s t := he.symm ▸ F.right_dir
  obtain ⟨_,x,y,J⟩ := F.jump
  rcases mem_union.mp J.edge.right with hx|hx
  · obtain ⟨hp,hq⟩ := F.facing J hx
    subst x y
    obtain ⟨hc,hd,hu⟩ := F.slot_right J h k
    exact ⟨hu,hd,(F.slot_left J h).2.2.1.trans ((dist_comm _ _).trans hc)⟩
  obtain ⟨hd,ha⟩ := F.wet_chord J hx h k
  exact ⟨F.middle_angle hd ha,hd,ha⟩

end PathFour
end

-- PathRatio
section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma uv_eq : dist u v = dist a b := F.equal_chords.1
lemma vd_eq : dist v d = dist a b := (dist_comm _ _).trans F.equal_chords.2.1
lemma ad_s : dist a d = s := F.equal_chords.2.2

lemma shifted : PairedGap D s u d a c :=
  ⟨F.positive,F.gap,fun h => (mem_sdiff.mp F.hd).2 (h ▸ F.L.hub),
    F.L.ab,(dist_comm _ _).trans F.right.uc,F.uc_s,(dist_comm _ _).trans F.ad_s,
    F.cap _ F.xa _ F.right.xc (fun k => F.uc_ne (tipsD_unique F.hd F.xa F.R.xc
      ((dist_comm _ _).trans k) ((dist_comm _ _).trans F.right.uc))),F.R.cap_bc⟩

lemma gap_eq : dist u d = dist b c := by
  apply mul_right_cancel₀ (dist_pos.mpr F.L.ne).ne'
  rw [← F.ac_eq,F.shifted.product,← (F.trapezoid_path F.toLocalRay).product,F.ac_eq,F.uv_eq]

lemma slope : s = D*(2*cos (fanAngle (active X D) a)-1) := by
  have he := F.toFanEnds.angle_eq F.L.ends F.uv_eq
  have h := F.local_equation F.toLocalRay
  rw [← he,deficit,← two_mul (fanAngle (active X D) a),cos_two_mul] at h
  have hc := cos_lt_cos_of_nonneg_of_le_pi F.toFanEnds.angles.1.le
    (show π/3 ≤ π by linarith only [pi_pos]) F.toFanEnds.angles.2
  rw [cos_pi_div_three] at hc
  apply (sq_eq_sq₀ F.positive.le (mul_pos F.pos (by linarith only [hc])).le).mp
  linarith only [h]

lemma chord : dist a b ^ 2 = D*(D-s) := by
  have h := F.toFanEnds.chord_sq
  rw [F.uv_eq] at h
  linarith only [h,congrArg (fun r => D*r) F.slope]

lemma long_eq (hr : s = r*D) : dist b c = (1+r)*dist a b := by
  have h := (F.trapezoid_path F.toLocalRay).product
  rw [F.uv_eq] at h
  apply mul_right_cancel₀ (dist_pos.mpr F.L.ne).ne'
  rw [mul_assoc,← sq,h,F.chord,hr]
  ring

lemma frac (hr : s = r*D) : 0.793 < r ∧ r < 1 := by
  constructor <;> apply lt_of_mul_lt_mul_right _ F.pos.le
  · exact (F.path_floor F.count.ge).trans_eq hr
  rw [one_mul,← hr];exact F.gap

lemma range (hr : s = r*D) : 0.8 < r := by
  have hh := sq_cap F.bc_s
  rw [F.long_eq hr,mul_pow,F.chord,hr, mul_pow] at hh
  have hk := le_of_mul_le_mul_right
    (show (1+r)^2*(1-r)*D^2 ≤ r^2*D^2 by linarith only [hh]) (sq_pos_of_pos F.pos)
  have h₀ := F.frac hr
  by_contra! hn
  have hp : 1.793^2 ≤ (1+r)^2 :=
    (sq_le_sq₀ (by norm_num) (by linarith only [h₀.1])).mpr (by linarith only [h₀.1])
  linarith only [hk,(sq_le_sq₀ (by linarith only [h₀.1]) (by norm_num)).mpr hn,
    mul_le_mul hp (show 0.2 ≤ 1-r by linarith only [hn]) (by norm_num) (sq_nonneg (1+r))]

lemma signs (J : Jump (active X D) e u c b d) :
    Spin e u b v ∧ Spin e u d v := by
  have h₁ := J.seam.last F.L.ends.U F.L.ne
  have h₂ := J.seam.toBase.cross F.V J.edge.sign h₁ F.ne (ne_of_length F.vb_s F.positive).symm
  have h₄ := J.other.side F.V.right h₂.bc F.right.ne.symm
  exact ⟨h₂,(F.held.mid_spin F.L.vc F.right.V.right F.V.right F.L.va h₄ h₂.rot).rot.rot⟩

lemma oriented : ∃ e, e^2=1 ∧ Spin e u b v ∧ Spin e u d v := by
  obtain ⟨e,x,y,H⟩ := F.jump
  have S := (F.seam_outer F.L.va).mp H.seam
  obtain ⟨p,L⟩ := F.pins_paired.advance S.sign F.L.va
  obtain ⟨q,K⟩ := S.next_jump F.pins_paired L
  obtain ⟨hp,hq⟩ := F.pins_facing K
  subst p q
  exact ⟨e,S.sign,F.signs K⟩

end PathFour
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- PathMirror
section
lemma same_foot (ht : 0 < D) (h₀ : 0 < l) (hd : D^2-s^2+l^2 ≤ 3*l^2)
    (hs : s ≤ D) (hl : 5*l^2 ≤ D^2) (ht' : 0.58*D < t)
    (hab : dist a b = l) (hau : dist a u = D) (hbu : dist b u = s)
    (hux : dist u x < D-t) :
    0 < turn a b u * turn a b x := by
  have h₁ := along_eq a b u
  have h₂ := coords a b u
  have h₃ := coords_dist a b u x
  rw [hab,hau,hbu] at h₁
  rw [hab,hau] at h₂
  rw [hab] at h₃
  have h₄ : 0 ≤ along a b u := by
    have h := sq_cap (hbu.trans_le hs)
    rw [hbu] at h
    linarith only [h₁,h,sq_nonneg l]
  have h₅ : (2*along a b u)^2 ≤ (3*l^2)^2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr (by linarith only [hd,h₁])
  have h₆ := sq_cap (show dist u x ≤ 0.42*D by linarith only [hux,ht'])
  linarith only [h₂,h₃,h₅,mul_le_mul_of_nonneg_left h₆ (sq_nonneg l),
    mul_le_mul_of_nonneg_right hl (sq_nonneg l),
    sq_nonneg (along a b u-along a b x),sq_nonneg (turn a b x),mul_pos (sq_pos_of_pos h₀) (sq_pos_of_pos ht)]

lemma feet_equal (h₀ : 0 < l)
    (hab : dist a b = l) (hau : dist a u = D) (hbu : dist b u = s)
    (hax : dist a x = s) (hbx : dist b x = t) (hx : 0 < turn a b u * turn a b x)
    (hcd : dist c d = l) (hcv : dist c v = D) (hdv : dist d v = s)
    (hcy : dist c y = s) (hdy : dist d y = t) (hy : 0 < turn c d v * turn c d y) :
    dist u x = dist v y := by
  have h₁ := along_eq a b u
  have h₂ := along_eq a b x
  have h₃ := along_eq c d v
  have h₄ := along_eq c d y
  rw [hab,hau,hbu] at h₁
  rw [hab,hax,hbx] at h₂
  rw [hcd,hcv,hdv] at h₃
  rw [hcd,hcy,hdy] at h₄
  have e₁ : along c d v = along a b u := by linarith only [h₁,h₃]
  have e₂ : along c d y = along a b x := by linarith only [h₂,h₄]
  have k₁ := coords a b u
  have k₂ := coords a b x
  have k₃ := coords c d v
  have k₄ := coords c d y
  rw [hab,hau] at k₁
  rw [hab,hax] at k₂
  rw [hcd,hcv,e₁] at k₃
  rw [hcd,hcy,e₂] at k₄
  have he := (sq_eq_sq₀ hx.le hy.le).mp (by
    rw [mul_pow,mul_pow,
      show turn a b u ^ 2 = turn c d v ^ 2 by linarith only [k₁,k₃],
      show turn a b x ^ 2 = turn c d y ^ 2 by linarith only [k₂,k₄]])
  have hh := coord_dot a b u x
  have hk := coord_dot c d v y
  rw [hab,he] at hh
  rw [hcd,e₁,e₂] at hk
  have hf := mul_left_cancel₀ (sq_pos_of_pos h₀).ne'
    (show l^2*along a u x = l^2*along c v y by linarith only [hh,hk])
  have h := along_eq a u x
  have k := along_eq c v y
  rw [hf,hau,hax] at h
  rw [hcv,hcy] at k
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [h,k])
end

-- PathFoot
section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma foot_short : dist v w < D-t := by
  linarith only [F.wide_gap,F.R.thin.slim F.high]

lemma foot_equal (hy : dist y u = s) (hv : dist y v = t) (hb : dist b y < D-t) :
    dist b y = dist v w := by
  have hl := F.chord
  have hq : D^2-s^2+dist a b ^ 2 ≤ 3*dist a b ^ 2 := by
    linarith only [hl,sq_nonneg (D-s)]
  have hr : 5*dist a b ^ 2 ≤ D^2 := by
    obtain ⟨r,hr⟩ : ∃ r, s = r*D := ⟨s/D,(div_mul_cancel₀ _ F.pos.ne').symm⟩
    have he := F.range hr
    linarith only [hl,congrArg (fun q => D*q) hr,mul_lt_mul_of_pos_right he (sq_pos_of_pos F.pos)]
  have ha := dist_pos.mpr F.L.ne
  have hi := (dist_comm _ _).trans F.vb_s
  exact feet_equal ha F.uv_eq F.L.ac F.vb_s ((dist_comm _ _).trans hy) ((dist_comm _ _).trans hv)
    (same_foot F.pos ha hq F.gap.le hr F.t_floor F.uv_eq F.L.ac F.vb_s hb) rfl F.uc hi ((dist_comm _ _).trans F.R.zb)
    ((dist_comm _ _).trans (F.toFullClaim.swap.local_zc F.toLocalRay)) (same_foot F.pos ha hq F.gap.le hr F.t_floor rfl F.uc hi F.foot_short)

end PathFour
end

-- PathShadow
section
lemma mirrored_distance_sum (h : b ≠ c) (hn : a ≠ z)
    (hb : dist a b = D) (hc : dist a c = D)
    (hb' : dist z b = t) (hc' : dist z c = t)
    (hx : dist a x = s) (hx' : dist z x = r) :
    dist a z^2*(2*(D^2+s^2)-dist b x^2-dist c x^2) =
      (D^2-t^2+dist a z^2)*(s^2-r^2+dist a z^2) := by
  have h₁ := equal_projection h hn hb hc hb' hc' x
  have h₂ := along_eq a z x
  have h₃ := along_eq a b x
  have h₄ := along_eq a c x
  rw [hb,hx] at h₃
  rw [hc,hx] at h₄
  rw [hx,hx'] at h₂
  linarith only [h₁,congrArg (fun y => (D^2-t^2+dist a z^2)*y) h₂,
    congrArg (fun y => dist a z^2*y) h₃,congrArg (fun y => dist a z^2*y) h₄]

lemma mirrored_distance_diff (h : b ≠ c) (hn : a ≠ z)
    (hb : dist a b = D) (hc : dist a c = D)
    (hb' : dist z b = t) (hc' : dist z c = t)
    (hx : dist a x = s) :
    dist a z^2*(dist b x^2-dist c x^2)^2 =
      4*dist b c^2*turn a z x^2 := by
  obtain ⟨h₁,h₂⟩ := diam_side h hn hb hc hb' hc'
  have h₃ := along_eq a b x
  have h₄ := along_eq a c x
  have h₅ := coord_dot a z b x
  have h₆ := coord_dot a z c x
  rw [hb,hx] at h₃
  rw [hc,hx] at h₄
  rw [h₁,h₂] at h₅
  have he : dist a z^2*(dist b x^2-dist c x^2) = 4*turn a z c*turn a z x := by
    linarith only [h₅,h₆,congrArg (fun y => dist a z^2*y) h₃,congrArg (fun y => dist a z^2*y) h₄]
  have hk := symmetric_chord h hn hb hc hb' hc'
  rw [h₂,neg_sq] at hk
  apply mul_left_cancel₀ (sq_pos_of_pos (dist_pos.mpr hn)).ne'
  linarith only [congrArg (fun y : ℝ => y^2) he,
    congrArg (fun y : ℝ => y*turn a z x^2) hk]
end

-- PathLong
section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma shadow (hy : dist y u = s) (hv : dist y v = t) (hb : dist b y < D-t)
    (hx : dist b x = s) (hyx : dist y x = t) (hn : v ≠ x) :
    dist u x = dist b c ∧ dist v x * dist a b = dist b c ^ 2 - dist a b ^ 2 := by
  have hf := F.foot_equal hy hv hb
  have hne := ne_of_length hf (dist_pos.mpr F.R.az)
  have h₀ := (dist_comm _ _).trans F.vb_s
  have h₁ := mirrored_distance_sum hn hne h₀ hx hv hyx
    ((dist_comm _ _).trans F.L.ac) hy
  have h₂ := mirrored_distance_sum F.R.ne F.R.az F.R.ab F.R.ac F.R.zb F.R.zc F.vb_s
    (F.toFullClaim.swap.local_zc F.toLocalRay)
  rw [hf,dist_comm v u,F.uv_eq,dist_comm x u] at h₁
  rw [dist_comm c b] at h₂
  have h₃ : dist u x = dist b c := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    apply mul_left_cancel₀ (sq_pos_of_pos (dist_pos.mpr F.R.az)).ne'
    linarith only [h₁,h₂]
  have h₄ := mirrored_distance_diff F.R.ne F.R.az F.R.ab F.R.ac F.R.zb F.R.zc F.vb_s
  rw [F.ac_eq,dist_comm c b] at h₄
  have hk := symmetric_chord hn hne h₀ hx hv hyx
  have ht := along_eq b y v
  have hu := along_eq v w b
  rw [hf,h₀,hv] at ht
  rw [F.vb_s,F.toFullClaim.swap.local_zc F.toLocalRay] at hu
  have hm := coords b y v
  have hl := coords v w b
  rw [hf,h₀,show along b y v = along v w b by linarith only [ht,hu]] at hm
  rw [F.vb_s] at hl
  rw [hf,show turn b y v^2 = turn v w b^2 by linarith only [hm,hl]] at hk
  have ha := dist_pos.mpr F.L.ne
  have hh : dist a b ≤ dist b c := by
    obtain ⟨r,hr⟩ : ∃ r, s = r*D := ⟨s/D,(div_mul_cancel₀ _ F.pos.ne').symm⟩
    rw [F.long_eq hr]
    linarith only [mul_pos (show 0 < r by linarith only [F.range hr]) ha]
  refine ⟨h₃,(sq_eq_sq₀ (mul_nonneg dist_nonneg ha.le) (sub_nonneg.mpr (sq_cap hh))).mp ?_⟩
  apply mul_left_cancel₀ (sq_pos_of_pos (dist_pos.mpr F.R.az)).ne'
  linarith only [h₄,congrArg (fun y : ℝ => y*dist a b^2) hk]

end PathFour
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- PathParam
section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma hsq (hr : s = r*D) : dist a b^2 = (1-r)*D^2 := by
  rw [F.chord,hr];ring

lemma proj_left (hr : s = r*D) :
    along u v b = (2+r)/2*(1-r)*D^2 ∧
    turn u v b ^ 2 = (1-r)*D^4*r^2*(3+r)/4 := by
  have h := along_eq u v b
  rw [F.uv_eq,F.L.ac,F.vb_s,F.hsq hr,hr] at h
  have hh : along u v b = (2+r)/2*(1-r)*D^2 := by linarith only [h]
  have he := coords u v b
  rw [hh,F.uv_eq,F.hsq hr,F.L.ac] at he
  exact ⟨hh,by linarith only [he]⟩

lemma proj_right (hr : s = r*D) :
    along u v d = (1+r)^2/2*(1-r)*D^2 ∧
    turn u v d ^ 2 = (1-r)*D^4*(1-r^2)^2*(3+r)/4 := by
  have h := along_eq u v d
  rw [F.uv_eq,F.vd_eq,F.gap_eq,F.long_eq hr,mul_pow,F.hsq hr] at h
  have hh : along u v d = (1+r)^2/2*(1-r)*D^2 := by linarith only [h]
  have he := coords u v d
  rw [hh,F.uv_eq,F.gap_eq,F.long_eq hr,mul_pow (1+r),F.hsq hr] at he
  exact ⟨hh,by linarith only [he]⟩

lemma proj_cross (hr : s = r*D) :
    r * turn u v d = (1-r^2)*turn u v b := by
  obtain ⟨e,he,h,k⟩ := F.oriented
  have h₀ : 0 < r := by linarith only [F.range hr]
  have h₁ := (sq_lt_sq₀ h₀.le zero_le_one).mpr (F.frac hr).2
  rw [one_pow] at h₁
  apply mul_left_cancel₀ (show e ≠ 0 from fun m => by rw [m] at he;norm_num at he)
  rw [turn_swap u v d,turn_swap u v b,mul_neg,mul_neg,mul_neg,mul_neg,neg_inj,
    mul_left_comm e r,mul_left_comm e (1-r^2)]
  apply (sq_eq_sq₀ (mul_pos h₀ (show 0 < e*turn u d v from k)).le (mul_pos (sub_pos.mpr h₁) (show 0 < e*turn u b v from h)).le).mp
  rw [mul_pow,mul_pow,mul_pow,mul_pow,he,← neg_sq (turn u d v),← turn_swap u v d,
    ← neg_sq (turn u b v),← turn_swap u v b,(F.proj_left hr).2,(F.proj_right hr).2]
  ring

lemma proj_k (hr : s = r*D) :
    dist b d^2 = (r^2+r-1)^2*D^2 := by
  have h₀ : 0 < r := by linarith only [F.range hr]
  have hd := F.pos
  have hk := coord_dot u v d b
  rw [(F.proj_left hr).1,(F.proj_right hr).1,F.uv_eq,F.hsq hr] at hk
  have hc := F.proj_cross hr
  have hh := along_eq u d b
  rw [F.gap_eq,F.long_eq hr,mul_pow,F.hsq hr,F.L.ac,dist_comm d b] at hh
  apply mul_left_cancel₀ (show r*(1-r)*D^2 ≠ 0 by
    have := sub_pos.mpr (F.frac hr).2; positivity)
  linear_combination 2*r * hk - 2*turn u v b * hc -
    2*(1-r^2) * (F.proj_left hr).2 + r*(1-r)*D^2 * hh

end PathFour
end

-- PathVirtual
section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma shifted_scale (hr : s = r*D)
    (hy : dist y u = s) (hv : dist y v = t) (hb : dist b y < D-t)
    (hx : dist b x = s) (hyx : dist y x = t) (hn : v ≠ x) :
    dist u x = dist b c ∧ dist v x = (r^2+2*r)*dist a b := by
  obtain ⟨hu,h⟩ := F.shadow hy hv hb hx hyx hn
  rw [F.long_eq hr] at h
  refine ⟨hu,mul_right_cancel₀ (dist_pos.mpr F.L.ne).ne' ?_⟩
  linarith only [h]

set_option maxHeartbeats 600000 in
lemma shifted_tip (hr : s = r*D) (hx : dist b x = s)
    (hu : dist u x = dist b c) (hv : dist v x = (r^2+2*r)*dist a b) :
    dist d x^2 = (1+r)^2*(r^2+2*r-1)^2*(1-r)*D^2 := by
  have h₀ : 0 < r := by linarith only [F.range hr]
  have hd := F.pos
  have hh := along_eq u d x
  have hb := along_eq u b x
  have h := along_eq u v x
  rw [F.gap_eq,hu,F.long_eq hr,mul_pow,F.hsq hr] at hh
  rw [F.L.ac,hu,F.long_eq hr,hx,mul_pow,F.hsq hr,hr] at hb
  rw [F.uv_eq,hu,F.long_eq hr,hv,mul_pow,mul_pow (r^2+2*r),F.hsq hr] at h
  have ht : along u v x = (1+(1+r)^2-(r^2+2*r)^2)/2*(1-r)*D^2 := by linarith only [h]
  have hk := coord_dot u v d x
  have hp := coord_dot u v b x
  rw [ht,(F.proj_right hr).1,F.uv_eq,F.hsq hr] at hk
  rw [ht,(F.proj_left hr).1,F.uv_eq,F.hsq hr] at hp
  apply mul_left_cancel₀ (show r*(1-r)*D^2 ≠ 0 by
    have := sub_pos.mpr (F.frac hr).2; positivity)
  linear_combination 2*r * hk - 2*turn u v x * (F.proj_cross hr) -
    2*(1-r^2) * hp + r*(1-r)*D^2 * hh - (1-r^2)*(1-r)*D^2 * hb

end PathFour
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- PathPolynomial
section
lemma path_poly_high (h : 0.91 ≤ r) :
    (r^2+2*r)^2*(1-r) < (2*r-1)^2 := by
  have hh : 0 ≤ r-0.91 := sub_nonneg.mpr h
  have hk : 0 < (r-0.91)^5+7.55*(r-0.91)^4+19.201*(r-0.91)^3+
      22.44151*(r-0.91)^2 + 8.47160005*(r-0.91)+0.0412809751 := by positivity
  linarith only [hk]

lemma path_poly_mid (h : 0.8 < r) (k : r < 0.91) :
    r^2 < (1+r)^2*(r^2+2*r-1)^2*(1-r) := by
  have hh : 0 < r-0.8 := sub_pos.mpr h
  have hl : 0 < 0.91-r := sub_pos.mpr k
  have hk : 0 < 0.0863274149 + (0.91-r)*((r-0.8)^4+8.11*(r-0.8)^3+
      22.0921*(r-0.8)^2+22.710131*(r-0.8)+6.57811441) := by positivity
  have he : 0 < r^2+r-1 := by
    linarith only [h,(sq_lt_sq₀ (by norm_num) (by linarith only [h])).mpr h]
  linarith only [mul_pos he hk]
end

-- PathForce
section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma beyond (hy₀ : y ∈ X) (hy : dist y u = s) (hv : dist y v = t) (hb : dist b y < D-t)
    (hx : x ∈ X) (hk : dist b x = s) (hyx : dist y x = t)
    (hn : v ≠ x) : dist b c = s := by
  have hl := F.short_observers F.L.xc hy₀ hb hn hv hyx ((dist_comm _ _).trans F.vb_s) hk
  obtain ⟨r,hr⟩ : ∃ r, s = r*D := ⟨s/D,(div_mul_cancel₀ _ F.pos.ne').symm⟩
  obtain ⟨hu,hv'⟩ := F.shifted_scale hr hy hv hb hk hyx hn
  have hd := F.pos
  have h₀ := F.range hr
  have h₁ : r < 0.91 := by
    by_contra! h
    have ht : (2*r-1)*D ≤ dist v x := by linarith only [hr,F.height,hl]
    have ha := (sq_le_sq₀ (mul_nonneg (by linarith only [h]) hd.le) dist_nonneg).mpr ht
    rw [hv',mul_pow,mul_pow,F.hsq hr] at ha
    linarith only [ha,mul_lt_mul_of_pos_right (path_poly_high h) (sq_pos_of_pos hd)]
  have hx' : dist d x = D := by
    by_contra hk'
    have h := sq_cap (F.cap _ F.right.xc _ hx hk')
    rw [F.shifted_tip hr hk hu hv',hr,mul_pow (r:ℝ)] at h
    linarith only [h,mul_lt_mul_of_pos_right (path_poly_mid h₀ h₁) (sq_pos_of_pos hd)]
  exact (tipsD_unique F.hd hx F.R.xc hx' ((dist_comm _ _).trans F.right.uc)) ▸ hk

lemma no_ghost (hy : y ∈ lastLayer X D s) (hu : dist y u = s) (hv : dist y v = t)
    (hx : x ∈ X) (hk : dist b x = s) (hyx : dist y x = t)
    (hn : v ≠ x) : dist b c = s := by
  have h₁ := F.s_other hy F.L.ends.V hu
  have hb := (F.chord_height F.xc hx hn (active_ne_rest F.L.vc (last_rest hy))
    ((dist_comm _ _).trans F.vb_s) hk hv hyx (by
      linarith only [F.L.ac,dist_triangle b y u,dist_comm b u,hu])
    ((dist_comm _ _).trans_le h₁.le)).1
  exact F.beyond (last_X hy) hu hv hb hx hk hyx hn

end PathFour
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- PathSolo
section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma only_v (hc : dist b c ≠ s) (hy : y ∈ lastLayer X D s)
    (hu : dist y u = s) (hv : dist y v = t) (hx : x ∈ X) (hyx : dist y x = t) : v = x := by
  by_contra hn
  obtain ⟨e,L⟩ := F.reach hy F.xa (pin_outer F.V.right) hu hv
  apply hc
  refine F.no_ghost hy hu hv hx ?_ hyx hn
  rcases outer_or_last D s hx with h|h
  · obtain ⟨f,K⟩ := F.reach hy F.xa h hu hyx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (K.sign.trans L.sign.symm) with rfl|hi
    · obtain ⟨p,P,Q,B⟩ := L.same_side K hn
      have he := F.common_unique P Q F.U F.V F.ne
      subst p
      exact (hn (((F.local_clear F.toLocalRay _ hx (F.base_pin B)).resolve_left
        fun h => F.lt.ne (hyx.symm.trans (h ▸ hu))).symm)).elim
    subst f
    have hbx := F.cap _ F.L.xc _ hx fun k => F.lt.ne (hyx.symm.trans
      ((tipsD_unique F.hb hx F.xa k (F.base_pin F.L.ends.V.flip)).symm ▸ hu))
    exact (L.side_pins (L.other_side K) hx hyx K.ab F.L.ends.V.flip
      ((dist_comm _ _).trans_le F.vb_s.le) hbx).1
  exact (L.outside (L.reverse_side F.U F.V h hyx) h hyx F.L.ends.V.flip
    ((dist_comm _ _).trans_le F.vb_s.le)).1

lemma unmarked (hc : dist b c ≠ s) : ¬ CenterEnd X D s t u b := by
  rintro ⟨e,y,i,x,H,_⟩
  rcases H.anchor F.xu F.L.ab F.L.ne with h|h
  · have he := (F.local_clear F.toLocalRay _ H.xb h).resolve_left H.face.bc.symm
    subst i
    exact H.neq (F.only_v hc H.hz H.za H.zb H.hx H.hzx).symm
  have he := (F.local_clear F.toLocalRay _ H.hx h).resolve_left H.axis.left.bc
  subst x
  exact H.neq (F.only_v hc H.hz H.za H.hzx H.xb H.zb)

lemma never_front : ¬FrontSeat X D s t a u := by
  rintro ⟨y,hy,H⟩
  obtain ⟨p,q,K,hn⟩ := H.local_opposite F.toLocalRay F.L.hub hy
  have he := (F.L.ends.cases (F.hub_visible K.hub ((dist_comm _ _).trans K.ab))).resolve_left hn.symm
  exact (mem_sdiff.mp F.hb).2 (he ▸ K.hub)

lemma single_hub : shell (hubs X D) u D = {a} := by
  ext x
  rw [mem_shell,mem_singleton]
  refine ⟨fun k => ?_,fun h => h.symm ▸ And.intro F.vu F.L.ab⟩
  exact (F.L.ends.cases (F.hub_visible k.1 k.2)).resolve_right
    (fun h => (mem_sdiff.mp F.hb).2 (h ▸ k.1))

lemma must_seat (h : hubRemainder X D s t = 0) :
    ∃ y ∈ singleEnd X D s, FanSeat X D s t a u y := by
  have hs := single_le_sum (s:=hubs X D) (f:=insideSlack X D s t)
    (fun _ _ => Nat.zero_le _) F.L.hub
  unfold hubRemainder at h
  rw [h,insideSlack,F.single_hub,card_singleton,sum_singleton,insidePrice,if_neg F.never_front] at hs
  by_contra hn
  rw [flagN_off hn] at hs
  omega

end PathFour
end

-- PathGap
section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma spent (hc : dist b c ≠ s) (h : hubRemainder X D s t = 0) :
    0 < localLayerRemainder X D s t 1 := by
  obtain ⟨y,hy,H⟩ := F.must_seat h
  have hl := single_last hy
  obtain ⟨m,hm,ham,hym⟩ := H.exists_t
  have he := (F.local_clear F.toLocalRay m hm ham).resolve_left
    (fun h => F.lt.ne (hym.symm.trans (h.symm ▸ H.za)))
  subst m
  have h₁ : (shell (outer X D s) y s).card ≤ 1 := by
    by_contra! k
    have hk : shell (outer X D s) y s ⊆ shell (active X D) y s := by
      intro x hx
      obtain ⟨hx,h⟩ := mem_shell.mp hx
      exact mem_shell.mpr ⟨last_pin hl (outer_X hx) h,h⟩
    exact F.never_front ⟨y,mem_heavy.mpr ⟨hy,k.trans_le (card_le_card hk)⟩,H⟩
  have h₂ : (shell (outer X D s) y t).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    have h' {x : Pt} (hx : x ∈ X) := F.only_v hc hl H.za hym hx
    exact (h' (outer_X (shell_sub hp)) (mem_shell.mp hp).2).symm.trans
      (h' (outer_X (shell_sub hq)) (mem_shell.mp hq).2)
  have h₃ : tDegree X D s t y = 0 := by
    by_contra k
    obtain ⟨x,hx,h⟩ := tDegree_pos.mp (Nat.pos_of_ne_zero k)
    exact active_ne_rest F.V.right (last_rest hx) (F.only_v hc hl H.za hym (last_X hx) h)
  have h₄ := single_charge hy t
  rw [nodes,h₃] at h₄
  have hp : 1 ≤ layerPrice X D s t y := by
    rw [layerPrice,if_pos hy]
    exact H.paid_one.trans (Nat.le_add_right _ _)
  have hs : 0 < localLayerSlack X D s t 1 y := by
    unfold localLayerSlack
    omega
  exact lt_of_lt_of_le hs (single_le_sum (f:=localLayerSlack X D s t 1)
    (fun _ _ => Nat.zero_le _) hl)

lemma flip_path (h : v ∈ claims X D s t) :
    ∃ i j, PathFour X D s t v c a d u b j i := by
  obtain ⟨i,j,K⟩ := F.second h
  have H := K.swap
  have G := F.toLocalRay
  exact ⟨i,j,{H,G with count := F.count,right := F.L.ends,hb := F.hd,hd := F.hb}⟩

lemma no_mark (hc : dist b c ≠ s) : ¬ MarkEnd X D s t u b :=
  fun h => h.elim (F.unmarked hc) (fun k => (mem_sdiff.mp k.pins.2).2 F.L.hub)

lemma no_left_bill (hc : dist b c ≠ s) (h : v ∈ claims X D s t) :
    (u,b) ∉ billed X D s t := by
  intro hh
  obtain ⟨e,p,q,J,L⟩ := ((mem_filter.mp hh).2.2).resolve_left (F.no_mark hc)
  have hp : p ∈ active X D := (mem_union.mp J.edge.right).resolve_right
    fun hl => F.unmarked hc (F.border_mark J hl F.L.hub hh)
  obtain ⟨he,hq⟩ := F.facing J hp
  subst p q
  obtain ⟨i,j,K⟩ := F.flip_path h
  have hk : dist d u ≠ s := fun k => hc (F.gap_eq.symm.trans ((dist_comm _ _).trans k))
  have H := (L.resolve_left (K.no_mark hk)).2
  rcases H.2 with h|h|h
  · exact hc h.1
  · exact hk ((dist_comm _ _).trans h.2)
  exact hc h.1

lemma exact_boundary : dist b c = s := by
  by_contra hc
  by_cases h : v ∈ claims X D s t
  · obtain ⟨i,j,K⟩ := F.flip_path h
    have hk : dist d u ≠ s := fun k => hc (F.gap_eq.symm.trans ((dist_comm _ _).trans k))
    have he : billed X D s t = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      have ht := billed_sub hp
      rw [F.ends,mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact F.no_left_bill hc h hp
      exact K.no_left_bill hk F.marked hp
    have ht := F.improved (by norm_num : (1:ℝ)^2=1)
    rw [he,card_empty] at ht
    have := F.path_count.2.1
    have := F.count
    have := F.spent hc (by omega)
    omega
  obtain ⟨_,hh,hl⟩ := F.once (F.one h)
  exact (F.spent hc hh).ne hl.symm

end PathFour
end

-- PathSix
section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma bc_eq : dist b c = s := F.exact_boundary
lemma ud_eq : dist u d = s := F.gap_eq.trans F.bc_eq

lemma cubic (hr : s = r*D) : r^3 + 2*r^2 - r - 1 = 0 := by
  have h := congrArg (fun w : ℝ => w^2) (F.bc_eq.symm.trans (F.long_eq hr))
  change s^2 = ((1+r)*dist a b)^2 at h
  rw [hr,mul_pow,mul_pow,F.hsq hr] at h
  apply mul_left_cancel₀ (sq_pos_of_pos F.pos).ne'
  linarith only [h]

lemma tight (hr : s = r*D) : 0.80193 < r ∧ r < 0.80194 := by
  have hh := F.cubic hr
  have h := F.range hr
  have hp : 0 < r := by linarith only [h]
  constructor
  · by_contra! hn
    linarith only [hh,mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ r^2+2.80193*r+1.2469517249 by linarith only [hp,sq_nonneg r])]
  by_contra! hn
  linarith only [hh,mul_nonneg (sub_nonneg.mpr hn)
    (show 0 ≤ r^2+2.80194*r+1.2469877636 by linarith only [hp,sq_nonneg r])]

lemma bd_eq : dist b d = dist a b := by
  obtain ⟨r,hr⟩ : ∃ r, s = r*D := ⟨s/D,(div_mul_cancel₀ _ F.pos.ne').symm⟩
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [F.proj_k hr,F.hsq hr]
  linarith only [congrArg (fun m => r*D^2*m) (F.cubic hr)]

lemma dry_path : Dry X D s := by
  by_contra h
  have hh := F.wet_mixed h F.xa F.L.xc F.R.xc F.L.ac F.uc_s
  exact F.lt.not_ge (F.bc_eq.symm.trans_le hh)

lemma last_corner : ∃ i, FixedCorner X D s c v d i := by
  by_cases h : v ∈ claims X D s t
  · obtain ⟨i,j,K⟩ := F.second h
    exact ⟨j,K.R⟩
  have he := (F.once (F.one h)).1
  obtain ⟨i,_,_,L,_⟩ := F.next_way (he.symm ▸ F.right_dir)
  exact ⟨i,L.toFixedCorner.swap⟩

lemma pins : active X D ⊆ {b,u,a,v,c,d} := by
  obtain ⟨_,K⟩ := F.last_corner
  have aux {p q : Pt} (hp : p ∈ active X D) (hq : q ∈ hubs X D) (hpq : dist p q = D) :
      p ∈ ({b,u,a,v,c,d} : Finset Pt) := by
    rw [F.fourth_set F.toLocalRay F.count F.right.vu] at hq
    simp only [mem_insert,mem_singleton] at hq ⊢
    rw [dist_comm] at hpq
    rcases hq with rfl|rfl|rfl|rfl
    · rcases F.no_extra K (active_sub hp) hpq with h|h <;> tauto
    · rcases F.local_clear F.toLocalRay _ (active_sub hp) hpq with h|h <;> tauto
    · rcases F.no_extra F.L (active_sub hp) hpq with h|h <;> tauto
    rcases F.no_extra F.R (active_sub hp) hpq with h|h <;> tauto
  intro p hp
  by_cases h : p ∈ hubs X D
  · rw [F.fourth_set F.toLocalRay F.count F.right.vu] at h
    simp only [mem_insert,mem_singleton] at h ⊢
    tauto
  obtain ⟨q,hq,hpq⟩ := active_support hp
  have hk := F.hub_or hp ((F.base_outer hp).mpr (F.pin_base (active_sub hp) (active_sub hq) hpq))
    (by have := F.isolated_lt F.has_hub;rw [F.connected] at this;omega)
  exact aux hp (hk.resolve_left h) hpq

lemma six : (active X D).card = 6 := by
  have hi := F.hub_bound
  have := F.connected
  have := F.count
  have h : (active X D).card ≤ 6 := (card_le_card F.pins).trans (by
    iterate 5 (apply (card_insert_le _ _).trans; apply Nat.succ_le_succ)
    simp)
  omega

end PathFour
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- PathRanges
section
def InSquare (D x p q : ℝ) := p*D^2 ≤ x^2 ∧ x^2 ≤ q*D^2

lemma FixedCorner.weights (H : FixedCorner X D s a b c z)
    (hs : InSquare D s 0.64308 0.64312) (h : InSquare D (dist b c) 0.198 0.1981) :
    InSquare D (dist a z) 0.0417 0.0419 ∧
    ∃ k : ℝ, 0.1048 ≤ k ∧ k ≤ 0.105 ∧ ∀ x : Pt,
      dist z x^2 = dist a z^2+dist a x^2-k*(2*D^2+2*dist a x^2-dist b x^2-dist c x^2) := by
  obtain ⟨p,hp,hp',ho,he,hp₁⟩ := H.height_param
  have hd := H.pos
  have h₁ : 0.9749*D ≤ p := le_of_sq_le_sq
    (by linarith only [ho,h.2,sq_nonneg D]) hp.le
  have h₂ : p ≤ 0.97495*D := le_of_sq_le_sq
    (by linarith only [ho,h.1,sq_nonneg D]) (by positivity)
  have h₃ : 0.2044*D ≤ dist a z := by
    by_contra! hk
    linarith only [mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x:=a) (y:=z)),he,hs.2,
      mul_pos (sub_pos.mpr hk) (show 0 < 2*0.97495*D-0.2044*D-dist a z by linarith only [hk,hd]),
      sq_pos_of_pos hd]
  have h₄ : dist a z ≤ 0.2046*D := by
    by_contra! hk
    linarith only [mul_le_mul_of_nonneg_right h₁ (dist_nonneg (x:=a) (y:=z)),he,hs.1,
      mul_pos (sub_pos.mpr hk) (show 0 < 2*0.9749*D-0.2046*D-dist a z by linarith only [h₂,hp',hd]),
      sq_pos_of_pos hd]
  refine ⟨⟨by linarith only [(sq_le_sq₀ (by positivity) dist_nonneg).mpr h₃,sq_nonneg D],
    by linarith only [sq_cap h₄,sq_nonneg D]⟩,dist a z/(2*p),?_,?_,?_⟩
  · exact (le_div_iff₀ (by positivity)).mpr (by linarith only [h₃,h₂,hd])
  · exact (div_le_iff₀ (by positivity)).mpr (by linarith only [h₄,h₁,hd])
  intro x
  have h₅ := H.proj_both x
  rw [← hp₁] at h₅
  have h₆ : 2*p*along a z x = dist a z*(along a b x+along a c x) := by
    apply mul_left_cancel₀ (dist_pos.mpr H.az).ne'
    linarith only [h₅]
  have h₇ := along_eq a b x
  have h₈ := along_eq a c x
  rw [H.ab] at h₇
  rw [H.ac] at h₈
  field_simp
  linarith only [h₆,congrArg (fun w => p*w) (along_eq a z x),
    congrArg (fun w => dist a z*w) h₇,congrArg (fun w => dist a z*w) h₈]

namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma scale_s : InSquare D s 0.64308 0.64312 := by
  obtain ⟨r,hr⟩ : ∃ r, s = r*D := ⟨s/D,(div_mul_cancel₀ _ F.pos.ne').symm⟩
  obtain ⟨hl,hu⟩ := F.tight hr
  have hd := F.pos
  have hh := (sq_lt_sq₀ (by positivity : 0 ≤ 0.80193*D) F.positive.le).mpr
    ((mul_lt_mul_of_pos_right hl hd).trans_eq hr.symm)
  have hk := (sq_lt_sq₀ F.positive.le (by positivity : 0 ≤ 0.80194*D)).mpr
    (hr.trans_lt (mul_lt_mul_of_pos_right hu hd))
  exact ⟨by linarith only [hh,sq_nonneg D],by linarith only [hk,sq_nonneg D]⟩

lemma scale_l : InSquare D (dist a b) 0.198 0.1981 := by
  obtain ⟨r,hr⟩ : ∃ r, s = r*D := ⟨s/D,(div_mul_cancel₀ _ F.pos.ne').symm⟩
  obtain ⟨hl,hu⟩ := F.tight hr
  rw [InSquare,F.hsq hr]
  constructor <;> linarith only [mul_lt_mul_of_pos_right hl (sq_pos_of_pos F.pos),
    mul_lt_mul_of_pos_right hu (sq_pos_of_pos F.pos),sq_nonneg D]

end PathFour
end

-- PathBoxes
section
lemma FixedCorner.sq_box (H : FixedCorner X D s a b c z)
    (hs : InSquare D s 0.64308 0.64312) (h : InSquare D (dist b c) 0.198 0.1981)
    {i j k m n o : ℝ} (ha : InSquare D (dist a x) i j)
    (hb : InSquare D (dist b x) k m) (hc : InSquare D (dist c x) n o)
    (hpos : 0 ≤ 2 + 2*i - m - o)
    (hl : l ≤ 0.0417 + i - 0.105*(2+2*j-k-n))
    (hr : 0.0419 + j - 0.1048*(2+2*i-m-o) ≤ r) :
    InSquare D (dist z x) l r := by
  obtain ⟨hg,q,hq,hq',hh⟩ := H.weights hs h
  have hk : (2+2*i-m-o)*D^2 ≤ 2*D^2+2*dist a x^2-dist b x^2-dist c x^2 := by
    linarith only [ha.1,hb.2,hc.2]
  have hu : 2*D^2+2*dist a x^2-dist b x^2-dist c x^2 ≤ (2+2*j-k-n)*D^2 := by
    linarith only [ha.2,hb.1,hc.1]
  have h₀ := mul_nonneg hpos (sq_nonneg D)
  have h₁ := mul_le_mul hq hk h₀ (by linarith only [hq])
  have h₂ := mul_le_mul hq' hu (h₀.trans hk) (by norm_num)
  exact ⟨by linarith only [hh x,h₂,hg.1,ha.1,mul_le_mul_of_nonneg_right hl (sq_nonneg D)],
    by linarith only [hh x,h₁,hg.2,ha.2,mul_le_mul_of_nonneg_right hr (sq_nonneg D)]⟩

lemma InSquare.diam (D : ℝ) : InSquare D D 1 1 := by simp [InSquare]

lemma InSquare.pos (H : InSquare D (dist a b) l r) (hd : 0 < D) (hl : 0 < l) :
    0 < dist a b :=
  lt_of_not_ge fun h => by
    have he := le_antisymm h dist_nonneg
    have hh := H.1
    rw [he] at hh
    linarith only [hh,mul_pos hl (sq_pos_of_pos hd)]

lemma InSquare.lt (H : InSquare D s l r) {i j : ℝ} (K : InSquare D t i j)
    (hd : 0 < D) (ht : 0 ≤ t) (h : r < i) : s < t :=
  lt_of_pow_lt_pow_left₀ 2 ht (H.2.trans_lt ((mul_lt_mul_of_pos_right h (sq_pos_of_pos hd)).trans_le K.1))
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- PathMeasure
section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma scale_t : InSquare D t 0.428 0.429 := by
  rw [← F.local_zc F.toLocalRay]
  exact F.L.sq_box F.scale_s F.scale_l (by rw [F.uc_s];exact F.scale_s)
    (by rw [F.ac_eq];exact F.scale_l) (by rw [F.bc_eq];exact F.scale_s)
    (by norm_num) (by norm_num) (by norm_num)

lemma scale_zd : InSquare D (dist z d) 0.428 0.429 :=
  F.L.sq_box F.scale_s F.scale_l (by rw [F.ud_eq];exact F.scale_s)
    (by rw [F.ad_s];exact F.scale_s) (by rw [F.bd_eq];exact F.scale_l)
    (by norm_num) (by norm_num) (by norm_num)

lemma scale_zv : InSquare D (dist z v) 0.160 0.162 :=
  F.L.sq_box F.scale_s F.scale_l (by rw [F.uv_eq];exact F.scale_l)
    (by rw [F.uc];exact .diam _) (by rw [dist_comm,F.vb_s];exact F.scale_s)
    (by norm_num) (by norm_num) (by norm_num)

lemma scale_wu : InSquare D (dist w u) 0.160 0.162 :=
  F.R.sq_box F.scale_s (by rw [F.ac_eq];exact F.scale_l)
    (by rw [dist_comm,F.uv_eq];exact F.scale_l)
    (by rw [F.ua];exact .diam _) (by rw [dist_comm,F.uc_s];exact F.scale_s)
    (by norm_num) (by norm_num) (by norm_num)

lemma scale_wd : InSquare D (dist w d) 0.160 0.162 :=
  F.R.sq_box F.scale_s (by rw [F.ac_eq];exact F.scale_l)
    (by rw [F.vd_eq];exact F.scale_l)
    (by rw [F.ad_s];exact F.scale_s) (by rw [F.right.uc];exact .diam _)
    (by norm_num) (by norm_num) (by norm_num)

lemma scale_zw : InSquare D (dist z w) 0.069 0.075 :=
  F.L.sq_box F.scale_s F.scale_l (by rw [dist_comm];exact F.scale_wu)
    (by rw [dist_comm,F.R.zb];exact F.scale_s)
    (by rw [dist_comm,F.toFullClaim.swap.local_zc F.toLocalRay];exact F.scale_t)
    (by norm_num) (by norm_num) (by norm_num)

lemma scale_iz (K : FixedCorner X D s c v d i) : InSquare D (dist i z) 0.230 0.235 :=
  K.sq_box F.scale_s (by rw [F.vd_eq];exact F.scale_l)
    (by rw [dist_comm,F.local_zc F.toLocalRay];exact F.scale_t)
    (by rw [dist_comm];exact F.scale_zv) (by rw [dist_comm];exact F.scale_zd)
    (by norm_num) (by norm_num) (by norm_num)

lemma scale_iw (K : FixedCorner X D s c v d i) : InSquare D (dist i w) 0.360 0.364 :=
  K.sq_box F.scale_s (by rw [F.vd_eq];exact F.scale_l)
    (by rw [dist_comm,F.R.zc];exact F.scale_s)
    (F.R.weights F.scale_s (by rw [F.ac_eq];exact F.scale_l)).1
    (by rw [dist_comm];exact F.scale_wd)
    (by norm_num) (by norm_num) (by norm_num)

end PathFour
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- PathNine
section
set_option maxHeartbeats 500000 in
lemma nine_lengths {x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ}
    (h1 : x1 < x2) (h2 : x2 < x3) (h3 : x3 < x4) (h4 : x4 < x5)
    (h5 : x5 < x6) (h6 : x6 < x7) (h7 : x7 < x8) (h8 : x8 < x9)
    (m1 : x1 ∈ distSet X)
    (m2 : x2 ∈ distSet X)
    (m3 : x3 ∈ distSet X)
    (m4 : x4 ∈ distSet X)
    (m5 : x5 ∈ distSet X)
    (m6 : x6 ∈ distSet X)
    (m7 : x7 ∈ distSet X)
    (m8 : x8 ∈ distSet X)
    (m9 : x9 ∈ distSet X) : 9 ≤ (distSet X).card := by
  have h : ({x1,x2,x3,x4,x5,x6,x7,x8,x9} : Finset ℝ) ⊆ distSet X :=
    insert_subset m1 (
      insert_subset m2 (
      insert_subset m3 (
      insert_subset m4 (
      insert_subset m5 (
      insert_subset m6 (
      insert_subset m7 (
      insert_subset m8 (singleton_subset_iff.mpr m9))))))))
  simpa [h1.ne,
    (h1.trans h2).ne,
    ((h1.trans h2).trans h3).ne,
    (((h1.trans h2).trans h3).trans h4).ne,
    ((((h1.trans h2).trans h3).trans h4).trans h5).ne,
    (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).ne,
    ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).ne,
    (((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).ne,
    h2.ne,
    (h2.trans h3).ne,
    ((h2.trans h3).trans h4).ne,
    (((h2.trans h3).trans h4).trans h5).ne,
    ((((h2.trans h3).trans h4).trans h5).trans h6).ne,
    (((((h2.trans h3).trans h4).trans h5).trans h6).trans h7).ne,
    ((((((h2.trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).ne,
    h3.ne,
    (h3.trans h4).ne,
    ((h3.trans h4).trans h5).ne,
    (((h3.trans h4).trans h5).trans h6).ne,
    ((((h3.trans h4).trans h5).trans h6).trans h7).ne,
    (((((h3.trans h4).trans h5).trans h6).trans h7).trans h8).ne,
    h4.ne,
    (h4.trans h5).ne,
    ((h4.trans h5).trans h6).ne,
    (((h4.trans h5).trans h6).trans h7).ne,
    ((((h4.trans h5).trans h6).trans h7).trans h8).ne,
    h5.ne,
    (h5.trans h6).ne,
    ((h5.trans h6).trans h7).ne,
    (((h5.trans h6).trans h7).trans h8).ne,
    h6.ne,
    (h6.trans h7).ne,
    ((h6.trans h7).trans h8).ne,
    h7.ne,
    (h7.trans h8).ne,
    h8.ne] using card_le_card h

namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma nine : 9 ≤ (distSet X).card := by
  obtain ⟨i,K⟩ := F.last_corner
  have h := (F.L.weights F.scale_s F.scale_l).1
  have h₁ := F.scale_iz K
  have h₂ := F.scale_iw K
  have hd := F.pos
  refine nine_lengths (h.lt F.scale_zw hd dist_nonneg (by norm_num))
    (F.scale_zw.lt F.scale_zv hd dist_nonneg (by norm_num))
    (F.scale_zv.lt F.scale_l hd dist_nonneg (by norm_num))
    (F.scale_l.lt h₁ hd dist_nonneg (by norm_num))
    (h₁.lt h₂ hd dist_nonneg (by norm_num)) (h₂.lt F.scale_t hd F.tpos.le (by norm_num))
    F.lt F.gap ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact realize F.L.xa F.L.xz (dist_pos.mp (h.pos hd (by norm_num)))
  · exact realize F.L.xz F.R.xz (dist_pos.mp (F.scale_zw.pos hd (by norm_num)))
  · exact realize F.L.xz F.R.xa (dist_pos.mp (F.scale_zv.pos hd (by norm_num)))
  · exact realize F.L.xb F.L.xc F.L.ne
  · exact realize K.xz F.L.xz (dist_pos.mp (h₁.pos hd (by norm_num)))
  · exact realize K.xz F.R.xz (dist_pos.mp (h₂.pos hd (by norm_num)))
  · rw [← F.local_zc F.toLocalRay]
    exact realize F.L.xz F.R.xc (ne_of_length (F.local_zc F.toLocalRay) F.tpos)
  · rw [← F.uc_s]
    exact realize F.L.xa F.R.xc F.uc_ne
  exact F.mem

lemma nineteen : 19 ≤ X.card := by
  have := F.component_edges
  have := F.connected
  have := F.six
  have := F.strict_palette (by omega)
  have := F.nine
  omega

end PathFour
end
end

end

end Erdos132.First
