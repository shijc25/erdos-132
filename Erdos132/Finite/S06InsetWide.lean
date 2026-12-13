module

public import Erdos132.Finite.S05SixColors

@[expose] public section

/-! ## Part I. All finite sets of cardinality at least five -/
namespace Erdos132.First

open Finset Matematyka.Erdos132
open scoped Classical

noncomputable section

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
-- InsetWide
section
lemma coord_cross (a z b y : Pt) :
    along a z b * turn a z y - turn a z b * along a z y =
      dist a z^2 * turn a b y := by
  simp only [along,turn,det2,inner_pt,dist_sq_pt,PiLp.sub_apply]
  ring

namespace Inset
variable (F : Inset X C D s s a b c z)
include F

lemma dot_bound (hy : y ∈ active X D) (hay : dist a y = s) :
    D*along a z y < s*along a z b := by
  have hb := F.held.general (F.pin F.ha) (F.pin F.hb) hy (ne_of_length F.ab F.pos)
    (ne_of_length hay F.positive) (by rintro rfl;exact (hay.trans_lt F.gap).ne F.ab)
  obtain ⟨e,he,h₁⟩ := dir_of_ne hb
  have h₂ := F.outside F.xa F.xb F.xc hy F.ab F.ac
    (ne_of_length hay F.positive).symm (hay.trans_lt F.gap).ne he h₁
  have hp : 0 < turn a b y * turn a c y := by
    have hh := mul_pos h₁ h₂
    rwa [mul_mul_mul_comm,← sq,he,one_mul] at hh
  have hza := (F.out F.gap F.disks F.ha).symm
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

lemma wide (hy : y ∈ active X D) (hay : dist a y = s) :
    2*s-D < dist z y := by
  have hx := along_eq a z b
  have ht := along_eq a z y
  rw [F.ab,F.zb] at hx
  rw [hay] at ht
  have hp := (sq_le_sq₀ (sub_nonneg.mpr F.gap.le) dist_nonneg).mpr F.far
  by_contra! hh
  linarith only [congrArg (fun u => s*u) hx,congrArg (fun u => D*u) ht,F.dot_bound hy hay,
    mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr F.gap.le),
    mul_le_mul_of_nonneg_left (sq_cap hh) F.pos.le]

lemma top_third (H : Third X D s t) (hz : z ∈ rest X D)
    (hy : y ∈ active X D) (hay : dist a y = s) : 2*s-D < t :=
  (F.wide hy hay).trans_le (H.cap_t (rest_sub hz) (active_sub hy) (F.below hy hay.le))

end Inset
end

-- WheelMark
section
def wheelMarks (X C : Finset Pt) (D s : ℝ) :=
  C.filter (fun a => ∃ z ∈ rim X D s, ∃ b c, Inset X C D s s a b c z)

def leaves (X C : Finset Pt) (D : ℝ) := active X D \ C
def unused (X : Finset Pt) (D s : ℝ) := rest X D \ rim X D s

lemma leaf_sub : leaves X C D ⊆ active X D := sdiff_subset
lemma unused_sub : unused X D s ⊆ rest X D := sdiff_subset
lemma marks_sub : wheelMarks X C D s ⊆ C := filter_subset _ _

lemma between_mono_left {A B V : Finset Pt} (h : A ⊆ B) : betweenCount A V r ≤ betweenCount B V r := by
  rw [between_sum _ _ _ r h];omega

lemma between_mono_right {A B V : Finset Pt} (h : A ⊆ B) : betweenCount V A r ≤ betweenCount V B r := by
  rw [between_comm,between_comm V B]
  exact between_mono_left h

lemma Inset.unique (F : Inset X C D s r a b c x) (J : Inset X C D s r a p q y) : x = y := by
  have hby := (J.eq_iff F.hb).mpr F.ab
  have hcy := (J.eq_iff F.hc).mpr F.ac
  by_contra hn
  have he := rhombus hn F.ne F.zb F.zc hby hcy
  have hp := F.zone.pos
  have hh := F.zone.le.trans_lt F.gap
  have ht := F.toWheel.disks hh F.disks J.disks
  have hu := F.zone.sq F.toTop
  have hv := (sq_lt_sq₀ F.positive.le F.pos.le).mpr F.gap
  linarith only [he,sq_cap ht.le,sq_cap F.bc,hv,hu,sq_pos_of_pos hp]

lemma Inset.mark (F : Inset X C D s s a b c z) (hz : z ∈ rest X D) :
    a ∈ wheelMarks X C D s :=
  mem_filter.mpr ⟨F.ha,z,mem_rim.mpr ⟨hz,mem_pin (rest_sub hz) F.xb F.zb⟩,b,c,F⟩

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma sizes : X.card = C.card + (leaves X C D).card + (rim X D s).card + (unused X D s).card := by
  have := card_rest X D
  have := card_le_card (rim_sub (D:=D) (s:=s) (X:=X))
  have := card_le_card G.pin
  unfold leaves unused
  rw [card_sdiff_of_subset G.pin,card_sdiff_of_subset rim_sub]
  omega

lemma choice (hz : z ∈ heavy (rim X D s) C s) :
    ∃ a ∈ wheelMarks X C D s, ∃ b c, Inset X C D s s a b c z := by
  obtain ⟨hz,h⟩ := mem_heavy.mp hz
  obtain ⟨b,hb,c,hc,hn⟩ := one_lt_card.mp (show 1 < (shell C z s).card from h)
  obtain ⟨a,F⟩ := G.double G.close (G.rest_disks (rim_sub hz)) (shell_sub hb) (shell_sub hc)
    hn (mem_shell.mp hb).2 (mem_shell.mp hc).2
  exact ⟨a,F.mark (rim_sub hz),b,c,F⟩

lemma heavy_le : (heavy (rim X D s) C s).card ≤ (wheelMarks X C D s).card := by
  apply relation_bound (fun z a => ∃ b c, Inset X C D s s a b c z) (fun _ hz => G.choice hz)
  rintro _ _ _ _ _ _ ⟨_,_,F⟩ ⟨_,_,J⟩
  exact F.unique J

lemma edges : distMult X s ≤ distMult (active X D) s + (rim X D s).card +
    (heavy (rim X D s) C s).card := by
  have hh := two_between (W:=rim X D s)
    (fun _ hz => G.two_contacts G.close (G.rest_disks (rim_sub hz)))
  rw [G.split_s,empty_mult G.positive G.dry,between_comm]
  have hl : betweenCount (rim X D s) (centers X D s) s ≤ betweenCount (rim X D s) C s :=
    between_mono_right G.center_sub
  omega

lemma budget_s : C.card + (leaves X C D).card + (unused X D s).card + 1 ≤
    distMult (active X D) s + (wheelMarks X C D s).card := by
  have := G.many
  have := G.edges
  have := G.heavy_le
  have := G.sizes
  omega

lemma marked : (leaves X C D).card + (unused X D s).card < (wheelMarks X C D s).card := by
  have := G.budget_s
  have := G.internal
  omega

end Wheel
end

-- WheelThird
section
lemma Top.unused_lt (T : Top X D s) (hz : z ∈ unused X D s) (hx : x ∈ X) :
    dist z x < s := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hz
  exact lt_of_le_of_ne (T.rest_limit h hx)
    (fun he => h' (mem_rim.mpr ⟨h,mem_pin (rest_sub h) hx he⟩))

lemma Third.unused_le (T : Third X D s t) (hz : z ∈ unused X D s) (hx : x ∈ X) :
    dist z x ≤ t :=
  T.cap_t (rest_sub (unused_sub hz)) hx (T.unused_lt hz hx)

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma at_mark :
    ∃ a ∈ wheelMarks X C D s, ∃ y ∈ active X D, dist a y = s := by
  let V := active X D
  let S := wheelMarks X C D s
  have sub : S ⊆ V := marks_sub.trans G.pin
  have he := card_sdiff_of_subset sub
  have hm : distMult (active X D) s ≤ (active V s).card := by
    rw [← active_eq V s]
    have hh := cap_mult G.positive (V:=active V s)
      (k:=2) (fun z hz => le_trans (card_le_card (show shell (active V s) z s ⊆ shell V z s from
        fun _ hw => mem_shell.mpr ⟨active_sub (shell_sub hw),(mem_shell.mp hw).2⟩))
        (G.two G.positive G.gap (active_sub hz)))
    omega
  by_contra! hn
  have hs : active V s ⊆ V \ S := by
    intro a ha
    obtain ⟨ha,y,hy,h⟩ := mem_active.mp ha
    exact mem_sdiff.mpr ⟨ha,fun h' => hn _ h' _ hy h⟩
  have hL : (leaves X C D).card = V.card-C.card := card_sdiff_of_subset G.pin
  have hk : C.card ≤ V.card := card_le_card G.pin
  have h₁ := card_le_card sub
  have h₂ := card_le_card hs
  have h₃ := G.budget_s
  unfold S at *
  omega

lemma marked_edge :
    ∃ a b c z y, Inset X C D s s a b c z ∧ z ∈ rest X D ∧ y ∈ active X D ∧ dist a y = s := by
  obtain ⟨a,ha,y,hy,h⟩ := G.at_mark
  obtain ⟨_,z,hz,b,c,F⟩ := mem_filter.mp ha
  exact ⟨a,b,c,z,y,F,rim_sub hz,hy,h⟩

lemma third_lower (H : Third X D s t) : 2*s-D < t := by
  obtain ⟨_,_,_,_,_,F,hz,hy,h⟩ := G.marked_edge
  exact F.top_third H hz hy h

lemma below_third (H : Third X D s t) (hx : x ∈ rest X D) (hy : y ∈ rest X D) :
    dist x y < t :=
  (G.total_odd.width G.toTop hx hy).trans_lt (G.third_lower H)

lemma third_inside (H : Third X D s t) (hx : x ∈ unused X D s) :
    InDisks C t x := fun _ hy => H.unused_le hx (G.sub hy)

lemma third_eq (H : Third X D s t) :
    distMult X t = distMult (active X D) t + betweenCount (unused X D s) C t +
      betweenCount (rim X D s) C t + betweenCount (rim X D s) (leaves X C D) t := by
  have he : distMult (rest X D) t = 0 := empty_mult H.tpos (fun _ hx _ hy =>
    (G.below_third H hx hy).ne)
  have hu : betweenCount (unused X D s) (active X D) t = betweenCount (unused X D s) C t := by
    apply sum_congr rfl
    intro z hz
    congr 1
    ext a
    simp only [mem_shell]
    refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨G.pin h.1,h.2⟩⟩
    exact Classical.byContradiction (fun hn =>
      (G.interior (H.lt.trans H.gap) (G.third_inside H hz) h.1 hn).ne h.2)
  rw [split_mult (active_sub (X:=X) (d:=D)) H.tpos]
  change distMult (active X D) t + distMult (rest X D) t + betweenCount _ (rest X D) t = _
  rw [he,between_comm,between_sum _ _ _ _ rim_sub]
  change _ + (betweenCount (unused X D s) _ _ + _) = _
  rw [hu,between_comm (rim X D s) (active X D),between_sum _ _ _ _ G.pin,
    between_comm C,between_comm (active X D \ C)]
  unfold leaves
  omega

end Wheel
end

-- NearSide
section
lemma Inset.half (F : Inset X C D s s a b c z) (H : CloseGap D s t)
    (hy : y ∈ active X D) (h : dist a y ≠ D) :
    2*(s^2-t^2) < s^2-dist z y^2 := by
  have hh := F.clear hy (F.cap _ F.xa _ (active_sub hy) h)
  apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
  linarith only [hh,H.close]

lemma Inset.near (F : Inset X C D s s a b c z) (H : CloseGap D s t)
    (hy : y ∈ active X D) (h : dist a y ≠ D) : dist z y < t := by
  apply (sq_lt_sq₀ dist_nonneg H.pos.le).mp
  linarith only [F.half H hy h,(sq_le_sq₀ H.pos.le F.positive.le).mpr H.le]

lemma ArcMix.majority (M : ArcMix a x y z) (hax : dist a x = s) (hay : dist a y = s)
    (haz : dist a z = s) :
    (∀ u, dist x u ≤ s → dist y u ≤ s → s^2-dist x u^2 ≤ 2*(s^2-dist z u^2)) ∨
    (∀ u, dist x u ≤ s → dist y u ≤ s → s^2-dist y u^2 ≤ 2*(s^2-dist z u^2)) := by
  obtain ⟨α,β,hα,hβ,hs,he⟩ := M.deficit hax hay haz
  rcases le_total α β with h|h
  · right
    intro u hx hy
    linarith only [he u,mul_nonneg hα.le (sub_nonneg.mpr (sq_cap hx)),
      mul_nonneg (show 0 ≤ 2*β-1 by linarith only [hs,h]) (sub_nonneg.mpr (sq_cap hy)),
      mul_nonneg (sub_nonneg.mpr hs.le) (sq_nonneg (dist a u))]
  left
  intro u hx hy
  linarith only [he u,mul_nonneg hβ.le (sub_nonneg.mpr (sq_cap hy)),
    mul_nonneg (show 0 ≤ 2*α-1 by linarith only [hs,h]) (sub_nonneg.mpr (sq_cap hx)),
    mul_nonneg (sub_nonneg.mpr hs.le) (sq_nonneg (dist a u))]

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma near_fan (H : CloseGap D s t) (hz : InDisks C s z) (ha : a ∈ C) (hza : dist z a = s) :
    ∃ b ∈ C, dist a b = D ∧ ∀ u ∈ active X D, t ≤ dist z u → dist b u = D := by
  obtain ⟨b,c,P⟩ := G.spoke ha
  obtain ⟨x,y,F⟩ := P.wing G.close
  have hz' := (dist_comm _ _).trans hza
  have hh : (∀ u ∈ active X D, s^2-dist x u^2 ≤ 2*(s^2-dist z u^2)) ∨
      (∀ u ∈ active X D, s^2-dist y u^2 ≤ 2*(s^2-dist z u^2)) := by
    by_cases hx : x = z
    · left
      intro u hu
      rw [hx]
      linarith only [sq_cap (G.all_disks G.gap hz _ hu)]
    by_cases hy : y = z
    · right
      intro u hu
      rw [hy]
      linarith only [sq_cap (G.all_disks G.gap hz _ hu)]
    rcases (F.ends hz hz' hx hy).majority F.ax F.ay hz' with h|h
    · exact Or.inl (fun _ hu => h _ (G.all_disks G.gap F.left_disks _ hu)
        (G.all_disks G.gap F.rev.left_disks _ hu))
    exact Or.inr (fun _ hu => h _ (G.all_disks G.gap F.left_disks _ hu)
      (G.all_disks G.gap F.rev.left_disks _ hu))
  have sub {x b} (h : ∃ u, Inset X C D s s b a u x)
      (hm : ∀ u ∈ active X D, s^2-dist x u^2 ≤ 2*(s^2-dist z u^2)) :
      ∀ u ∈ active X D, t ≤ dist z u → dist b u = D := by
    obtain ⟨_,J⟩ := h
    intro u hu hv
    by_contra hn
    linarith only [J.half H hu hn,hm _ hu,(sq_le_sq₀ H.pos.le dist_nonneg).mpr hv]
  exact hh.elim (fun h => ⟨b,P.hb,P.ab,sub F.left h⟩)
    (fun h => ⟨c,P.hc,P.ac,sub F.right h⟩)

lemma joint (H : CloseGap D s t) (h : t ≠ s) (hz : z ∈ rim X D s) :
    (shell C z s).card + (shell C z t).card ≤ 2 := by
  obtain ⟨a,ha,he⟩ := G.dry.contact hz
  obtain ⟨b,hb,_,hh⟩ := G.near_fan H (G.rest_disks (rim_sub hz)) (G.center_sub ha)
    ((dist_comm _ _).trans he)
  have hd : Disjoint (shell C z s) (shell C z t) := by
    exact disjoint_left.mpr (fun _ hx hy => h ((mem_shell.mp hy).2.symm.trans (mem_shell.mp hx).2))
  have sub : shell C z s ∪ shell C z t ⊆ shell C b D := by
    intro u hu
    rcases mem_union.mp hu with h|h
    · exact mem_shell.mpr ⟨shell_sub h,hh _ (G.pin (shell_sub h))
        (H.le.trans_eq (mem_shell.mp h).2.symm)⟩
    exact mem_shell.mpr ⟨shell_sub h,hh _ (G.pin (shell_sub h)) (mem_shell.mp h).2.ge⟩
  rw [← card_union_of_disjoint hd]
  exact (card_le_card sub).trans_eq (G.count hb)

end Wheel
end

-- OuterLeaf
section
lemma two_equal_on_arc (hr : 0 < r) (ht : t ≤ r) (hne : p ≠ a)
    (hx : dist a x = r) (hy : dist a y = r) (hz : dist a z = r)
    (hxy : dist x y ≤ r) (hxz : dist x z ≤ r) (hyz : dist y z ≤ r)
    (hxp : dist x p = t) (hyp : dist y p = t) (hzp : dist z p < t)
    (hu : u ≠ a) (huz : dist z u = r) (hux : dist x u ≤ r) (huy : dist y u ≤ r) :
    x = y := by
  by_contra hn
  have h₁ : x ≠ z := fun e => hzp.ne (e ▸ hxp)
  have h₂ : y ≠ z := fun e => hzp.ne (e ▸ hyp)
  have sub : ArcMix a x z y := by
    refine arc_mix hr hx hz hy hxz hxy ((dist_comm _ _).trans_le hyz)
      h₁ hn h₂.symm ⟨p,hne,?_,?_,?_⟩ ⟨u,hu,?_,?_,?_⟩
    · rw [dist_comm p z,dist_comm p x,hxp];exact hzp.le
    · rw [dist_comm p y,dist_comm p x,hxp,hyp]
    · rw [dist_comm,hxp];exact ht
    · rw [dist_comm u x,dist_comm u z,huz];exact hux
    · rw [dist_comm u y,dist_comm u z,huz];exact huy
    · rw [dist_comm,huz]
  exact (sub.strict hx hz hy hne.symm hxp.le hzp.le ht).ne hyp

namespace Spoke
variable (P : Spoke X C D s a b c)
include P

lemma leaf_contact (H : CloseGap D s t) (hp : p ∈ leaves X C D) (hbp : dist b p = D)
    (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (hax : dist x a = s) (hay : dist y a = s)
    (hxp : dist x p = t) (hyp : dist y p = t) : x = y := by
  obtain ⟨u,U⟩ := P.rev.advance
  obtain ⟨z,F⟩ := U.inset P.close
  have hcp : dist c p ≠ D := fun h => P.ne (P.unique (active_sub (leaf_sub hp)) (mem_sdiff.mp hp).2
    P.xb P.xc ((dist_comm _ _).trans hbp) ((dist_comm _ _).trans h))
  have hpa : p ≠ a := fun h => (mem_sdiff.mp hp).2 (h.symm ▸ P.ha)
  exact two_equal_on_arc P.positive H.le hpa ((dist_comm _ _).trans hax)
    ((dist_comm _ _).trans hay) ((dist_comm _ _).trans F.zb)
    (P.disks P.gap (P.rest_disks (rim_sub hx)) (P.rest_disks (rim_sub hy))).le
    (P.disks P.gap (P.rest_disks (rim_sub hx)) F.disks).le
    (P.disks P.gap (P.rest_disks (rim_sub hy)) F.disks).le hxp hyp (F.near H (leaf_sub hp) hcp)
    U.ne.symm F.zc (P.rest_limit (rim_sub hx) U.xc) (P.rest_limit (rim_sub hy) U.xc)

end Spoke

lemma Wheel.leaf_t (G : Wheel X C D s) (H : CloseGap D s t) (hp : p ∈ leaves X C D) :
    (shell (rim X D s) p t).card ≤ 2 := by
  obtain ⟨b,hb,hpb⟩ := G.partner (leaf_sub hp)
  rw [← G.count hb]
  apply relation_bound (fun x a => dist x a = s)
  · intro x hx
    obtain ⟨hx,hpx⟩ := mem_shell.mp hx
    obtain ⟨a,ha,hax⟩ := G.dry.contact hx
    have ha' := G.center_sub ha
    obtain ⟨c,hc,hac,he⟩ := G.near_fan H (G.rest_disks (rim_sub hx)) ha' ((dist_comm _ _).trans hax)
    have hcp := he p (leaf_sub hp) (hpx.ge.trans_eq (dist_comm p x))
    have h := G.unique (active_sub (leaf_sub hp)) (mem_sdiff.mp hp).2 (G.sub hb) (G.sub hc)
      hpb ((dist_comm _ _).trans hcp)
    exact ⟨a,mem_shell.mpr ⟨ha',(dist_comm _ _).trans (h.symm ▸ hac)⟩,(dist_comm _ _).trans hax⟩
  intro x hx y hy a ha h₁ h₂
  obtain ⟨ha,hba⟩ := mem_shell.mp ha
  obtain ⟨c,P⟩ := G.other ha hb ((dist_comm _ _).trans hba)
  exact P.leaf_contact H hp ((dist_comm _ _).trans hpb) (shell_sub hx) (shell_sub hy) h₁ h₂
    ((dist_comm _ _).trans (mem_shell.mp hx).2) ((dist_comm _ _).trans (mem_shell.mp hy).2)
end

-- NearBudget
section
namespace Wheel
variable (G : Wheel X C D s)
include G

lemma near_cost (H : Third X D s t) (h : CloseGap D s t) :
    2*C.card + 2 ≤ distMult (active X D) s + distMult (active X D) t := by
  have h₁ : betweenCount (rim X D s) C s + betweenCount (rim X D s) C t ≤
      (rim X D s).card * 2 := by
    have hh := sum_le_sum (s:=rim X D s) (f:=fun z => (shell C z s).card+(shell C z t).card)
      (g:=fun _ => 2) (fun _ hz => G.joint h H.lt.ne hz)
    simpa only [sum_add_distrib,sum_const,smul_eq_mul,betweenCount] using hh
  have h₂ := bound_between (fun _ hz => G.two_contacts h (G.third_inside H hz))
  have h₃ := bound_between (fun _ hz => G.leaf_t h hz)
  have h₄ := G.rim_degree G.dry
  rw [between_comm] at h₄ h₃
  have h₅ : betweenCount (rim X D s) (centers X D s) s ≤ betweenCount (rim X D s) C s :=
    between_mono_right G.center_sub
  have h₆ := H.many_t
  rw [G.third_eq H] at h₆
  have := G.sizes
  omega

lemma few_leaves : (leaves X C D).card < C.card := by
  have := card_le_card (marks_sub (X:=X) (C:=C) (D:=D) (s:=s))
  have := G.marked
  omega

end Wheel

namespace FanEdge
variable (T : Top X D s)
include T

lemma next_r (F : FanEdge X D r a b x y) (hr : 0 < r)
    (he : e^2 = 1) (ht : 0 < e * turn a b x) : 0 < e * turn a x y := by
  have h := (T.lens F.ha F.hx F.ax).cut_aux (sign_neg he) F.hb F.hy
    (ne_of_length F.ab T.pos).symm F.xb.symm F.ya (ne_of_length F.xy hr).symm
    F.by'.ge (by rw [turn_swap,neg_mul,mul_neg,neg_neg];exact ht.le)
  rwa [neg_mul,neg_lt_zero] at h

lemma improve (F : FanEdge X D r a b x y) (hr : 0 < r)
    (he : e^2 = 1) (ht : 0 < e*turn a b x)
    (hu : u ∈ X) (hau : dist a u = D) (hub : u ≠ b)
    (h : 0 < e*turn a u x) : r < dist u y ∧ dist u y ≤ s := by
  have hm := T.held.monge_dir (mem_pin F.ha F.hx F.ax) (mem_pin' F.ha hu hau)
    (mem_pin' F.ha F.hx F.ax) (mem_pin' F.hb F.hy F.by') h (F.next_r T hr he ht)
  rw [F.ax,hau,F.xy] at hm
  exact ⟨by linarith only [hm],T.cap _ hu _ F.hy (fun hd =>
      T.no_four F.ha F.hy F.hb hu F.ya.symm hub.symm F.ab hau
        ((dist_comm _ _).trans F.by') ((dist_comm _ _).trans hd))⟩

lemma compare_left (F : FanEdge X D r a b x y) (J : FanEdge X D l a b u v)
    (hr : 0 < r) (hl : 0 < l) (hn : x ≠ u) :
    (r < dist u y ∧ dist u y ≤ s) ∨ (l < dist x v ∧ dist x v ≤ s) := by
  have L := T.lens F.ha F.hx F.ax
  have hb := mem_pin' F.ha F.hb F.ab
  have hu := mem_pin' F.ha J.hx J.ax
  obtain ⟨e,he,ht⟩ := dir_of_ne (T.held.general L.left hb L.right
    (ne_of_length F.ab T.pos) L.ne F.xb.symm)
  have hk := L.off he hu (ne_of_length J.ax T.pos).symm hn.symm
  rcases hk.lt_or_gt with h|h
  · exact Or.inl (F.improve T hr he ht J.hx J.ax J.xb (by rwa [turn_swap,mul_neg,neg_pos]))
  exact Or.inr (J.improve T hl he (T.held.trans_dir L.left hb L.right hu ht h)
    F.hx F.ax F.xb h)

end FanEdge
end

-- OppositeFans
section
lemma fan_product {U V d f : ℝ} (hD : 0 < D) (h₁ : 0 ≤ d) (h₂ : 0 ≤ f)
    (hd : d ≤ D) (hf : f ≤ D) (hr : r^2 ≤ D^2)
    (hu : U^2 = d^2*(4*D^2-d^2)) (hv : V^2 = f^2*(4*D^2-f^2))
    (he : U*V = 2*D^2*(D^2-r^2)+d^2*f^2) :
    d*f ≤ D^2-r^2 := by
  have hl : 3*D^2*d^2 ≤ U^2 := by
    linarith only [hu,mul_le_mul_of_nonneg_left ((sq_le_sq₀ h₁ hD.le).mpr hd) (sq_nonneg d)]
  have hk : 3*D^2*f^2 ≤ V^2 := by
    linarith only [hv,mul_le_mul_of_nonneg_left ((sq_le_sq₀ h₂ hD.le).mpr hf) (sq_nonneg f)]
  have hh : 3*D^2*d*f ≤ U*V := by
    apply (sq_le_sq₀ (by positivity) (by rw [he]; have := sub_nonneg.mpr hr; positivity)).mp
    linarith only [mul_le_mul hl hk (by positivity) (sq_nonneg U)]
  have hm : d*f ≤ D^2 := by rw [sq];exact mul_le_mul hd hf h₂ hD.le
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hD)
  linarith only [hh,he,mul_le_mul_of_nonneg_right hm (mul_nonneg h₁ h₂)]

lemma Bad.product (B : Bad X D) (F : FanEdge X D r a b c y) :
    dist b c * dist a y ≤ D^2-r^2 := by
  have h₁ := along_eq a b c
  have h₂ := along_eq a b y
  have h₃ := along_eq a c y
  rw [F.ab,F.ax] at h₁
  rw [F.ab,F.by'] at h₂
  rw [F.ax,F.xy] at h₃
  have hu := coords a b c
  have hv := coords a b y
  have he := coord_dot a b c y
  have hx : along a b c = D^2-dist b c^2/2 := by linarith only [h₁]
  have hy : along a b y = dist a y^2/2 := by linarith only [h₂]
  rw [F.ab,F.ax,hx] at hu
  rw [F.ab,hy] at hv
  rw [F.ab,hx,hy] at he
  have hl := sq_cap (B.bound _ F.hx _ F.hy)
  rw [F.xy] at hl
  refine fan_product (U:=2*turn a b c) (V:=2*turn a b y) B.pos dist_nonneg dist_nonneg
    (B.bound _ F.hb _ F.hx) (B.bound _ F.ha _ F.hy) hl ?_ ?_ ?_
  · linarith only [hu]
  · linarith only [hv]
  linarith only [he,congrArg (fun w => D^2*w) h₃]

lemma mix_total {S d : ℝ} (hD : 0 < D) (hd : d^2 ≤ D^2) (hS : 1 < S)
    (he : (S*(2*D^2-d^2/2))^2 ≤ D^2*(4*D^2-d^2)) :
    S ≤ 6/5 ∧ 6*D^2*(S-1) ≤ d^2 := by
  have hp : 0 < 4*D^2-d^2 := by linarith only [hd,sq_pos_of_pos hD]
  have hh : S^2*(4*D^2-d^2) ≤ 4*D^2 := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [he]
  have hl : S^2 ≤ 4/3 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hD)
    linarith only [hh,mul_le_mul_of_nonneg_left hd (sq_nonneg S)]
  have hk : 6*D^2 ≤ (S+1)*(4*D^2-d^2) := by
    linarith only [hd,mul_lt_mul_of_pos_right hS hp]
  exact ⟨by nlinarith only [hl],by linarith only [hh,mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hS.le)]⟩
end

-- HalfFan
section
lemma ArcMix.fan_bounds (M : ArcMix a b c x) (hD : 0 < D)
    (hab : dist a b = D) (hac : dist a c = D) (hax : dist a x = D)
    (hn : b ≠ c) (hbc : dist b c ≤ D) (h : dist b x ≤ dist c x) :
    ∃ α β : ℝ, β ≤ 3/5 ∧ 6*D^2*(α+β-1) ≤ dist b c^2 ∧
      ∀ y, D^2-dist x y^2 = α*(D^2-dist b y^2) + β*(D^2-dist c y^2) +
        (α+β-1)*dist a y^2 := by
  obtain ⟨α,β,_,_,hs,he⟩ := M.deficit hab hac hax
  have h₁ := he b
  have h₂ := he c
  rw [dist_self,dist_comm c b,hab,dist_comm x b] at h₁
  rw [dist_self,hac,dist_comm x c] at h₂
  have hh : β ≤ α := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (dist_pos.mpr hn))
    linarith only [h₁,h₂,sq_cap h]
  have hb := along_eq a x b
  have hc := along_eq a x c
  rw [hax,hab,dist_comm x b] at hb
  rw [hax,hac,dist_comm x c] at hc
  have hl := cone_sq hax hab hac
  have hk : along a x b+along a x c = (α+β)*(2*D^2-dist b c^2/2) := by
    linarith only [h₁,h₂,hb,hc]
  rw [hk] at hl
  obtain ⟨h₃,h₄⟩ := mix_total hD (sq_cap hbc) hs hl
  exact ⟨α,β,by linarith only [hh,h₃],h₄,he⟩

lemma CloseGap.compare (H : CloseGap D s t) (T : Top X D s) :
    23*(D^2-t^2) < 30*(D^2-s^2) := by
  have hk := (sq_lt_sq₀ T.positive.le T.pos.le).mpr T.gap
  apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
  linarith only [H.close,mul_lt_mul_of_pos_right hk (sub_pos.mpr hk),
    mul_pos (sq_pos_of_pos T.pos) (sub_pos.mpr hk)]

lemma Spoke.large_side (P : Spoke X C D s a b c) (H : CloseGap D s t) (hn : x ∉ C)
    (F : FanEdge X D s a b x y) (J : FanEdge X D t a b c y) :
    dist c x < dist b x := by
  by_contra! h
  obtain ⟨α,β,hβ,hu,he⟩ := (P.mix P.ha P.hb P.hc F.hx hn P.ne F.ab P.ac F.ax).fan_bounds
    P.pos F.ab P.ac F.ax P.ne (P.bc.trans P.gap.le) h
  have ht := he y
  rw [F.xy,F.by',J.xy,sub_self,mul_zero] at ht
  have hh := P.product J
  have hp := (sq_lt_sq₀ H.pos.le P.pos.le).mpr (H.le.trans_lt P.gap)
  have hd : 6*(α+β-1)*dist a y^2 ≤ D^2-t^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos P.pos)
    have hl := (sq_le_sq₀ (mul_nonneg dist_nonneg dist_nonneg) (sub_nonneg.mpr hp.le)).mpr hh
    linarith only [hl,mul_le_mul_of_nonneg_right hu (sq_nonneg (dist a y)),
      mul_nonneg (sub_nonneg.mpr hp.le) (sq_nonneg t)]
  linarith only [ht,hd,H.compare P.toTop,mul_le_mul_of_nonneg_right hβ (sub_nonneg.mpr hp.le)]

/-- The contribution to a group from its first fan, beyond the first pair. -/
def Extra (X : Finset Pt) (D s t : ℝ) (a b : Pt) : Prop :=
  ∃ x u y, FanEdge X D s a b x y ∧ FanEdge X D t a b u y

lemma Wheel.extra_leaf (G : Wheel X C D s) (H : Third X D s t) (ha : a ∈ C) (hb : b ∈ C)
    (F : FanEdge X D s a b x y) (J : FanEdge X D t a b u y) : x ∈ leaves X C D := by
  have hn : x ≠ u := by
    rintro rfl
    exact H.lt.ne (J.xy.symm.trans F.xy)
  have hx := mem_pin' F.ha F.hx F.ax
  refine mem_sdiff.mpr ⟨hx,?_⟩
  intro hk
  obtain ⟨e,he,ht⟩ := dir_of_ne (G.held.general (G.pin ha) (G.pin hb) hx
    (ne_of_length F.ab G.pos) (ne_of_length F.ax G.pos) F.xb.symm)
  have h₁ := F.first G.toTop he ht J.hx J.ax J.xb hn
  have h₂ := G.held.trans_dir (G.pin ha) (G.pin hb) hx (mem_pin' F.ha J.hx J.ax) ht h₁
  have h₃ := G.fan_between F.ha F.hb F.hx J.hx F.ab F.ax J.ax F.xb.symm J.xb hn.symm
    (G.supported_by hb F.ab) (G.supported_by hk F.ax) (sign_neg he)
    (by rwa [turn_swap,neg_mul,mul_neg,neg_neg])
  rw [turn_swap,neg_mul,mul_neg,neg_neg] at h₃
  exact h₁.asymm h₃
end

-- ExtraCount
section
def increments (X C : Finset Pt) (D s t : ℝ) (a : Pt) :=
  (shell C a D).filter (Extra X D s t a)

namespace Spoke
variable (P : Spoke X C D s a b c)
include P

lemma singleton_loss (H : Third X D s t) (h : CloseGap D s t)
    (hl : (shell (leaves X C D) a D).card ≤ 1) (E : Extra X D s t a b) :
    ∃ x ∈ shell (leaves X C D) a D, dist c x < dist b x := by
  obtain ⟨x,u,y,F,J⟩ := E
  have hx := P.extra_leaf H P.ha P.hb F J
  have hh := mem_shell.mpr ⟨hx,F.ax⟩
  have hu : u ∈ C := by
    by_contra hn
    have hu : u ∈ leaves X C D := mem_sdiff.mpr ⟨mem_pin' J.ha J.hx J.ax,hn⟩
    have e := card_le_one.mp hl _ hh _ (mem_shell.mpr ⟨hu,J.ax⟩)
    subst u
    exact H.lt.ne (J.xy.symm.trans F.xy)
  obtain rfl := (P.cases hu J.ax).resolve_left J.xb
  exact ⟨x,hh,P.large_side h (mem_sdiff.mp hx).2 F J⟩

end Spoke

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma increment_le (H : Third X D s t) (h : CloseGap D s t) (ha : a ∈ C) :
    (increments X C D s t a).card ≤ (shell (leaves X C D) a D).card := by
  have sub : increments X C D s t a ⊆ shell C a D := filter_subset _ _
  by_cases hl : 2 ≤ (shell (leaves X C D) a D).card
  · exact (card_le_card sub).trans ((G.count ha).le.trans hl)
  have hk : (shell (leaves X C D) a D).card ≤ 1 := by omega
  have hh : (increments X C D s t a).card ≤ 1 := by
    apply card_le_one.mpr
    intro b hb c hc
    by_contra hn
    obtain ⟨hb,eb⟩ := mem_filter.mp hb
    obtain ⟨hc,ec⟩ := mem_filter.mp hc
    have P : Spoke X C D s a b c := ⟨G,ha,shell_sub hb,shell_sub hc,hn,
      (mem_shell.mp hb).2,(mem_shell.mp hc).2⟩
    obtain ⟨x,hx,h₁⟩ := P.singleton_loss H h hk eb
    obtain ⟨y,hy,h₂⟩ := P.rev.singleton_loss H h hk ec
    rw [card_le_one.mp hk _ hx _ hy] at h₁
    exact h₁.asymm h₂
  by_contra! hn
  obtain ⟨b,hb⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hn)
  obtain ⟨hb,x,u,y,F,J⟩ := mem_filter.mp hb
  have hx := G.extra_leaf H ha (shell_sub hb) F J
  have hp := card_pos.mpr (show (shell (leaves X C D) a D).Nonempty from
    ⟨x,mem_shell.mpr ⟨hx,F.ax⟩⟩)
  omega

lemma leaf_count : betweenCount C (leaves X C D) D = (leaves X C D).card := by
  rw [between_comm]
  have h (x) (hx : x ∈ leaves X C D) : (shell C x D).card = 1 := by
    obtain ⟨a,ha,hxa⟩ := G.partner (leaf_sub hx)
    refine le_antisymm ?_ (card_pos.mpr ⟨a,mem_shell.mpr ⟨ha,hxa⟩⟩)
    apply card_le_one.mpr
    intro b hb c hc
    exact G.unique (active_sub (leaf_sub hx)) (mem_sdiff.mp hx).2 (G.sub (shell_sub hb))
      (G.sub (shell_sub hc)) (mem_shell.mp hb).2 (mem_shell.mp hc).2
  unfold betweenCount
  rw [sum_congr rfl h,sum_const,smul_eq_mul,mul_one]

lemma all_increments (H : Third X D s t) (h : CloseGap D s t) :
    ((links C C D).filter (fun p => Extra X D s t p.1 p.2)).card ≤ (leaves X C D).card := by
  rw [← G.leaf_count]
  have hh : ((links C C D).filter (fun p => Extra X D s t p.1 p.2)).card =
      ∑ a ∈ C, (increments X C D s t a).card := by
    simp only [links,increments,shell,filter_filter,card_filter,sum_product]
  rw [hh]
  exact sum_le_sum (fun _ ha => G.increment_le H h ha)

end Wheel
end

-- FanBlocks
section
def fanBlock (X : Finset Pt) (D s t : ℝ) (a b : Pt) : Finset (Pt × Pt) :=
  (X ×ˢ X).filter fun p => FanEdge X D s a b p.1 p.2 ∨ FanEdge X D t a b p.1 p.2

def tally (X : Finset Pt) (D s t : ℝ) (a b : Pt) :=
  if Extra X D s t a b then 1 else 0

namespace Third
variable (H : Third X D s t)
include H

lemma compare (F : FanEdge X D t a b x y) (J : FanEdge X D t a b u v) (hn : x ≠ u) :
    FanEdge X D s a b u y ∨ FanEdge X D s a b x v := by
  rcases F.compare_left H.toTop J H.tpos H.tpos hn with h|h
  · exact Or.inl ⟨F.ha,F.hb,J.hx,F.hy,F.ab,J.ax,F.by',H.next J.hx F.hy h.2 h.1,J.xb,F.ya⟩
  exact Or.inr ⟨F.ha,F.hb,F.hx,J.hy,F.ab,F.ax,J.by',H.next F.hx J.hy h.2 h.1,F.xb,J.ya⟩

lemma block_single (hn : ¬ ∃ x y, FanEdge X D s a b x y) :
    (fanBlock X D s t a b).card ≤ 1 := by
  have get {p} (hp : p ∈ fanBlock X D s t a b) : FanEdge X D t a b p.1 p.2 :=
    (mem_filter.mp hp).2.resolve_left (fun h => hn ⟨_,_,h⟩)
  apply card_le_one.mpr
  intro p hp q hq
  apply Prod.ext
  · by_contra h
    exact (H.compare (get hp) (get hq) h).elim (fun F => hn ⟨_,_,F⟩) (fun F => hn ⟨_,_,F⟩)
  by_contra h
  exact (H.compare (get hp).swap (get hq).swap h).elim (fun F => hn ⟨_,_,F.swap⟩)
    (fun F => hn ⟨_,_,F.swap⟩)

lemma block_share (F : FanEdge X D s a b x y) (J : FanEdge X D t a b u v) :
    x = u ∨ y = v := by
  by_cases hn : x = u
  · exact Or.inl hn
  right
  rcases F.compare_left H.toTop J H.positive H.tpos hn with h|h
  · exact (h.1.not_ge h.2).elim
  have K : FanEdge X D s a b x v :=
    ⟨F.ha,F.hb,F.hx,J.hy,F.ab,F.ax,J.by',H.next F.hx J.hy h.2 h.1,F.xb,J.ya⟩
  exact (F.unique H.toTop K).2

lemma single_tally (F : FanEdge X D s a b x y) :
    ((fanBlock X D s t a b).filter fun p => FanEdge X D t a b p.1 y ∧ p.2 = y).card ≤
      tally X D s t a b := by
  unfold tally
  split
  · apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨K,hp⟩ := (mem_filter.mp hp).2
    obtain ⟨J,hq⟩ := (mem_filter.mp hq).2
    refine Prod.ext ?_ (hp.trans hq.symm)
    by_contra hn
    rcases K.compare_left H.toTop J H.tpos H.tpos hn with h|h
    · exact h.1.ne J.xy.symm
    exact h.1.ne K.xy.symm
  rename_i hn
  by_contra! hh
  obtain ⟨_,h⟩ := card_pos.mp hh
  exact hn ⟨_,_,_,F,(mem_filter.mp h).2.1⟩

lemma block_count (a b : Pt) : (fanBlock X D s t a b).card ≤
    1+tally X D s t a b+tally X D s t b a := by
  by_cases he : ∃ x y, FanEdge X D s a b x y
  · obtain ⟨x,y,F⟩ := he
    let A := (fanBlock X D s t a b).filter fun p => FanEdge X D t a b p.1 y ∧ p.2 = y
    let B := (fanBlock X D s t b a).filter fun p => FanEdge X D t b a p.1 x ∧ p.2 = x
    have h : fanBlock X D s t a b ⊆ insert (x,y) (A ∪ B.image Prod.swap) := by
      intro p hp
      rcases (mem_filter.mp hp).2 with J|J
      · exact mem_insert.mpr (Or.inl (Prod.ext (J.unique H.toTop F).1 (J.unique H.toTop F).2))
      apply mem_insert_of_mem
      rcases H.block_share F J with ht|ht
      · apply mem_union_right
        refine mem_image.mpr ⟨p.swap,mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_product.mpr ⟨J.hy,J.hx⟩,Or.inr J.swap⟩,?_,ht.symm⟩,rfl⟩
        rw [ht];exact J.swap
      apply mem_union_left
      exact mem_filter.mpr ⟨hp,by rw [ht];exact J,ht.symm⟩
    have h₁ : A.card ≤ tally X D s t a b := H.single_tally F
    have h₂ : B.card ≤ tally X D s t b a := H.single_tally F.swap
    have h₃ : (B.image Prod.swap).card ≤ B.card := card_image_le
    have := card_le_card h
    have := card_insert_le (x,y) (A ∪ B.image Prod.swap)
    have := card_union_le A (B.image Prod.swap)
    omega
  have := H.block_single he
  omega

end Third
end

-- WheelSeparation
section
lemma reversed_tally :
    (∑ p ∈ links C C D, tally X D s t p.2 p.1) = ∑ p ∈ links C C D, tally X D s t p.1 p.2 := by
  apply sum_bij (fun p _ => p.swap)
  · intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := mem_links.mp hp
    exact mem_links.mpr ⟨h₂,h₁,(dist_comm _ _).trans h₃⟩
  · intro p hp q hq h
    exact congrArg Prod.swap h
  · intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := mem_links.mp hp
    exact ⟨p.swap,mem_links.mpr ⟨h₂,h₁,(dist_comm _ _).trans h₃⟩,rfl⟩
  exact fun _ _ => rfl

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma cover_pair (p : Pt × Pt) (hp : p ∈ links (active X D) (active X D) r)
    (h : r < D) (hl : 2*s-D ≤ r) (hr : 0 < r) :
    ∃ q ∈ links C C D, FanEdge X D r q.1 q.2 p.1 p.2 := by
  obtain ⟨hx,hy,he⟩ := mem_links.mp hp
  obtain ⟨a,ha,b,hb,F⟩ := G.long hx hy (ne_of_length he hr) (he.trans_lt h) (hl.trans_eq he.symm)
  rw [he] at F
  exact ⟨(a,b),mem_links.mpr ⟨ha,hb,F.ab⟩,F⟩

lemma both_count (H : Third X D s t) :
    distMult (active X D) s + distMult (active X D) t ≤ C.card +
      ((links C C D).filter (fun p => Extra X D s t p.1 p.2)).card := by
  let V := active X D
  let f (p : Pt × Pt) := fanBlock X D s t p.1 p.2
  have sub : links V V s ∪ links V V t ⊆ (links C C D).biUnion f := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨q,hq,F⟩ := G.cover_pair p h G.gap (by linarith only [G.gap]) G.positive
      exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨mem_product.mpr ⟨F.hx,F.hy⟩,Or.inl F⟩⟩
    obtain ⟨q,hq,F⟩ := G.cover_pair p h (H.lt.trans H.gap) (G.third_lower H).le H.tpos
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨mem_product.mpr ⟨F.hx,F.hy⟩,Or.inr F⟩⟩
  have hd : Disjoint (links V V s) (links V V t) :=
    disjoint_left.mpr (fun _ hx hy => H.lt.ne
      ((mem_links.mp hy).2.2.symm.trans (mem_links.mp hx).2.2))
  have hk : (links V V s ∪ links V V t).card ≤
      ∑ p ∈ links C C D, (1+tally X D s t p.1 p.2+tally X D s t p.2 p.1) :=
    (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun p _ => H.block_count p.1 p.2)))
  rw [card_union_of_disjoint hd,links_twice _ G.positive,links_twice _ H.tpos,sum_add_distrib,
    sum_add_distrib,reversed_tally,sum_const,smul_eq_mul,mul_one,links_twice _ G.pos,G.circuit] at hk
  rw [card_filter]
  unfold tally V at hk
  omega

theorem separation (H : Third X D s t) :
    s^2*(D^2-s^2) < 4*D^2*(s^2-t^2) := by
  by_contra! h
  have he : CloseGap D s t := ⟨H.tpos,H.lt.le,h⟩
  have := G.both_count H
  have := G.near_cost H he
  have := G.all_increments H he
  have := G.few_leaves
  omega

end Wheel
end

-- WheelGap
section
lemma Thin.protected (L : Thin D s l) (T : Top X D s) :
    4*D^2*(s^2-(D-l)^2) ≤ s^2*(D^2-s^2) := by
  have hD := T.pos
  have hs := T.positive
  have hl := L.short
  have ht := T.strong_ratio
  have h₁ : 7*D < 10*s := by nlinarith only [hD,hs,ht]
  have h₂ : 3*D*l ≤ 2*(D^2-s^2) := by
    rcases le_total l (D-s) with h|h
    · linarith only [mul_le_mul_of_nonneg_left h hD.le,
        mul_pos (sub_pos.mpr T.gap) (show 0 < 2*s-D by linarith)]
    linarith only [L.linear,mul_le_mul_of_nonneg_right h hl.le,
      mul_lt_mul_of_pos_right h₁ hl,mul_pos hD hl]
  have hp : 0 < 2*D*l+(D^2-s^2+l^2) := by
    linarith only [h₂,sq_nonneg l,mul_pos hD hl]
  have h₃ : 4*D^2*l^2 ≤ (D^2-s^2)*(2*D*l+(D^2-s^2+l^2)) := by
    linarith only [mul_le_mul_of_nonneg_right h₂ hp.le,
      mul_le_mul_of_nonneg_right h₂ (mul_pos hD hl).le,
      mul_nonneg (mul_pos hD hl).le (sq_nonneg l),sq_nonneg (D*l)]
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_left L.zone (sq_nonneg D),
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg s)]

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma short_gap (H : Third X D s t) (L : Thin D s l) : t < D-l := by
  have hh := G.separation H
  have hk := L.protected G.toTop
  have hp : 0 < D-l := by
    by_contra! h
    have hd := G.pos
    linarith only [L.linear,(sq_le_sq₀ hd.le L.short.le).mpr (show D ≤ l by linarith),
      mul_pos G.positive L.short,sq_nonneg s]
  apply (sq_lt_sq₀ H.tpos.le hp.le).mp
  apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
  linarith only [hh,hk]

lemma thin (M : Minimal X l) : Thin D s l := by
  obtain ⟨a,b,c,z,_,F,hz,_,_⟩ := G.marked_edge
  have hn := active_ne_rest (G.pin F.ha) hz
  have hh : Thin D s (dist a z) :=
    ⟨G.positive,G.gap,dist_pos.mpr hn,corner_gap G.positive G.gap F.ne hn F.ab F.ac F.zb F.zc
      F.bc ((dist_comm _ _).trans_le (G.rest_limit hz F.xa))⟩
  exact hh.smaller M.pos (M.le F.xa (rest_sub hz) hn)

lemma minimal_gap (M : Minimal X l) : SmallGap X D s l :=
  ⟨G.toTop,M,(G.thin M).small⟩

end Wheel

namespace Inset
variable (F : Inset X C D s s a b c z)
include F

lemma thin : Thin D s (dist a z) := by
  have hn := (F.out F.gap F.disks F.ha).symm
  exact ⟨F.positive,F.gap,dist_pos.mpr hn,corner_gap F.positive F.gap F.ne hn F.ab F.ac
    F.zb F.zc F.bc (F.disks.rev F.ha)⟩

lemma empty (hz : z ∈ rest X D) (hy : y ∈ active X D)
    (hay : dist a y = D) : y ∈ C := by
  by_contra hn
  obtain ⟨t,H⟩ := F.third_top
  have h := F.interior F.gap F.disks hy hn
  have ht := H.cap_t (rest_sub hz) (active_sub hy) h
  linarith only [F.short_gap H F.thin,ht,hay,dist_triangle a z y]

end Inset

lemma Wheel.no_leaf (G : Wheel X C D s) (ha : a ∈ wheelMarks X C D s)
    (hx : x ∈ leaves X C D) : dist a x ≠ D := by
  obtain ⟨_,z,hz,_,_,F⟩ := mem_filter.mp ha
  exact fun h => (mem_sdiff.mp hx).2 (F.empty (rim_sub hz) (leaf_sub hx) h)
end

-- ShortCore
section
lemma Thin.slim (H : Thin D s l) (h : 2*D < 3*s) : 2*l < 3*(D-s) := by
  have hs := H.positive
  have hh := H.gap
  by_contra! he
  linarith only [H.linear,mul_le_mul_of_nonneg_left he hs.le,
    mul_lt_mul_of_pos_right h (sub_pos.mpr hh),sq_nonneg l,mul_pos hs (sub_pos.mpr hh)]

lemma Thin.two_contacts (H : Thin D s l) (hf : 2*D < 3*s)
    (hab : dist a b = D) (hax : dist a x = l) (hbx : dist b x = D)
    (hap : dist a p = D) (hbp : dist b p ≤ s) (hxp : dist x p ≤ s) : False := by
  let Q := Real.sqrt (4*D^2-s^2)
  have hh := (sq_lt_sq₀ H.positive.le H.big.le).mpr H.gap
  have hq : Q^2 = 4*D^2-s^2 := Real.sq_sqrt (by linarith only [hh,sq_nonneg D])
  have ha := along_eq a b x
  have hb := along_eq a b p
  have hc := along_eq a x p
  have hd := coords a b x
  have he := coords a b p
  have hg := coord_dot a b x p
  rw [hab,hax,hbx] at ha
  rw [hab,hap] at hb
  rw [hax,hap] at hc
  rw [hab,hax] at hd
  rw [hab,hap] at he
  rw [hab] at hg
  refine two_rays (P := along a x p) (R := turn a b x) (K := turn a b p)
    H.big H.short H.positive H.gap (H.slim hf) hq (Real.sqrt_nonneg _) ?_ ?_ ?_ ?_
  · linarith only [hd,sq_nonneg (along a b x)]
  · have hp : 2*D^2-s^2 ≤ 2*along a b p := by linarith only [hb,sq_cap hbp]
    have hi : 0 ≤ 2*D^2-s^2 := by linarith only [hh,sq_nonneg D]
    linarith only [he,(sq_le_sq₀ hi (hi.trans hp)).mpr hp,congrArg (fun r => s^2*r) hq]
  · have hl : l*Q ≤ D^2-s^2+l^2 := by
      have h' : (l*Q)^2 ≤ (D^2-s^2+l^2)^2 := by rw [mul_pow,hq,mul_comm];exact H.zone
      nlinarith only [h',hh,sq_nonneg l]
    linarith only [hl,hc,sq_cap hxp]
  have hl : along a b p ≤ D^2 := by linarith only [hb,sq_nonneg (dist b p)]
  linarith only [hg,congrArg (fun r => r * along a b p) ha,
    mul_le_mul_of_nonneg_left hl (sq_nonneg l)]

lemma Top.high (T : Top X D s) : 2*D < 3*s := by
  nlinarith only [T.strong_ratio,T.pos,T.positive]

namespace Spoke
variable (P : Spoke X C D s a b c)
include P

lemma must_close (hx : x ∈ X) (L : Thin D s (dist a x)) : dist x b = s := by
  obtain ⟨t,H⟩ := P.third_top
  have hh := P.short_gap H L
  have hb : t < dist x b := by linarith only [hh,P.ab,dist_triangle a x b]
  by_cases h : dist x b = D
  · have he : dist x c ≠ D :=
      P.no_four P.xa hx P.xb P.xc (dist_pos.mp L.short) P.ne P.ab P.ac h
    exact (L.two_contacts P.high P.ab rfl ((dist_comm _ _).trans h) P.ac P.bc
      (P.cap _ hx _ P.xc he)).elim
  exact H.next hx P.xb (P.cap _ hx _ P.xb h) hb

lemma must_mark (hx : x ∈ X) (L : Thin D s (dist a x)) :
    Inset X C D s s a b c x ∧ x ∈ rest X D := by
  obtain ⟨z,F⟩ := P.inset P.close
  have h : x = z := by
    by_contra hn
    have hh := rhombus hn P.ne (P.must_close hx L) (P.rev.must_close hx L) F.zb F.zc
    have h₁ : dist x z < D := by
      linarith only [dist_triangle x a z,dist_comm x a,F.short,L.slim P.high,P.high,P.pos]
    have hd := (sq_lt_sq₀ dist_nonneg P.pos.le).mpr h₁
    linarith only [hh,hd,sq_cap P.bc,P.strong_ratio,sq_nonneg s]
  subst z
  refine ⟨F,mem_rest.mpr ⟨hx,?_⟩⟩
  intro hv
  obtain ⟨p,hp,he⟩ := P.partner hv
  exact (F.disks _ hp).not_gt (P.gap.trans_eq he.symm)

end Spoke

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma mark_of_short (ha : a ∈ C) (hx : x ∈ X) (L : Thin D s (dist a x)) :
    a ∈ wheelMarks X C D s ∧ x ∈ rest X D := by
  obtain ⟨_,_,P⟩ := G.spoke ha
  obtain ⟨F,h⟩ := P.must_mark hx L
  exact ⟨F.mark h,h⟩

lemma core_far (L : Thin D s l) (ha : a ∈ C) (hx : x ∈ active X D) (hn : a ≠ x) :
    l < dist a x := by
  by_contra! hh
  exact active_out hx (G.mark_of_short ha (active_sub hx) (L.smaller (dist_pos.mpr hn) hh)).2

end Wheel
end

-- Branched
section
/-- Core vertices with at least one additional diameter partner. -/
def branched (X C : Finset Pt) (D : ℝ) := linked C (leaves X C D) D
lemma branched_sub : branched X C D ⊆ C := linked_sub

lemma between_self (V : Finset Pt) (hr : 0 < r) : betweenCount V V r = 2 * distMult V r :=
  (links_card _ _ _).symm.trans (links_twice _ hr)

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma branch_le : (branched X C D).card ≤ (leaves X C D).card := by
  apply relation_bound (fun a b => dist a b = D)
  · exact fun _ ha => (mem_linked.mp ha).2
  intro a ha b hb x hx e f
  exact G.unique (active_sub (leaf_sub hx)) (mem_sdiff.mp hx).2
    (G.sub (branched_sub ha)) (G.sub (branched_sub hb)) ((dist_comm _ _).trans e)
    ((dist_comm _ _).trans f)

lemma nonempty_branch (h : 0 < (leaves X C D).card) : 0 < (branched X C D).card := by
  obtain ⟨x,hx⟩ := card_pos.mp h
  obtain ⟨a,ha,e⟩ := G.partner (leaf_sub hx)
  exact card_pos.mpr ⟨a,mem_linked.mpr ⟨ha,x,hx,(dist_comm _ _).trans e⟩⟩

lemma disjoint : Disjoint (wheelMarks X C D s) (branched X C D) := by
  apply disjoint_left.mpr
  intro a ha h
  obtain ⟨_,x,hx,e⟩ := mem_linked.mp h
  exact G.no_leaf ha hx e

lemma branch_mark : (wheelMarks X C D s).card + (branched X C D).card ≤ C.card := by
  rw [← card_union_of_disjoint G.disjoint]
  exact card_le_card (union_subset marks_sub branched_sub)

lemma branch_budget : (leaves X C D).card + (unused X D s).card + (branched X C D).card <
    distMult (active X D) s := by
  have := G.branch_mark
  have := G.budget_s
  omega

lemma inside_split :
    distMult (active X D) s ≤ distMult C s + betweenCount (leaves X C D) (active X D) s := by
  have h : distMult (active X D) s = distMult C s + distMult (leaves X C D) s +
      betweenCount C (leaves X C D) s := split_mult G.pin G.positive
  rw [between_comm,between_sum _ _ _ _ G.pin]
  change _ ≤ _ + (betweenCount (leaves X C D) (leaves X C D) s + _)
  rw [between_self _ G.positive]
  omega

lemma leaf_block (hx : x ∈ leaves X C D) (hy : y ∈ active X D) (h : dist x y = s) :
    ∃ a ∈ branched X C D, ∃ b ∈ C, FanEdge X D s a b x y := by
  obtain ⟨a,ha,b,hb,F⟩ := G.at_second (leaf_sub hx) hy h
  exact ⟨a,mem_linked.mpr ⟨ha,x,hx,F.ax⟩,b,hb,F⟩

lemma block_count : (links (branched X C D) C D).card = 2*(branched X C D).card := by
  rw [links_card,betweenCount,sum_congr rfl (fun _ ha => G.count (branched_sub ha)),
    sum_const,smul_eq_mul,mul_comm]

lemma leaf_budget : betweenCount (leaves X C D) (active X D) s ≤ 2*(branched X C D).card := by
  rw [← G.block_count,links_card]
  exact G.fan_bound (fun _ hx _ hy => G.leaf_block hx hy)

lemma leaf_complete (h : 2*(branched X C D).card ≤ betweenCount (leaves X C D) (active X D) s)
    (ha : a ∈ branched X C D) (hb : b ∈ C) (hx : x ∈ C) (F : FanEdge X D s a b x y) : False := by
  let W := (links (branched X C D) C D).erase (a,b)
  have hk : (links (leaves X C D) (active X D) s).card ≤ W.card := by
    apply relation_bound (fun p q : Pt × Pt => FanEdge X D s q.1 q.2 p.1 p.2)
    · intro p hp
      obtain ⟨hu,hv,he⟩ := mem_links.mp hp
      obtain ⟨c,hc,d,hd,J⟩ := G.leaf_block hu hv he
      refine ⟨(c,d),mem_erase.mpr ⟨?_,mem_links.mpr ⟨hc,hd,J.ab⟩⟩,J⟩
      intro hcd
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hcd
      exact (mem_sdiff.mp hu).2 ((F.unique G.toTop J).1 ▸ hx)
    intro p _ q _ v _ I J
    exact Prod.ext (I.unique G.toTop J).1 (I.unique G.toTop J).2
  have hp : (a,b) ∈ links (branched X C D) C D := mem_links.mpr ⟨ha,hb,F.ab⟩
  rw [links_card] at hk
  exact (card_erase_lt_of_mem hp).not_ge ((G.block_count.le.trans h).trans hk)

lemma initial : distMult (active X D) s ≤ distMult C s + 2*(branched X C D).card :=
  G.inside_split.trans (Nat.add_le_add_left G.leaf_budget _)

theorem on_core : 0 < distMult C s := by
  have := G.initial
  have := G.branch_le
  have := G.branch_budget
  omega

end Wheel
end
end

-- FiveRing
section
structure FiveRing (X C : Finset Pt) (D s : ℝ) (a b c d e : Pt) : Prop extends Wheel X C D s where
  ha : a ∈ C
  hb : b ∈ C
  hc : c ∈ C
  hd : d ∈ C
  he : e ∈ C
  ab : dist a b = D
  bc : dist b c = D
  cd : dist c d = D
  de : dist d e = D
  ea : dist e a = D
  number : C.card = 5

variable {X C : Finset Pt} {D s t l r : ℝ} {a b c d e x y z u v : Pt}

namespace FiveRing
variable (P : FiveRing X C D s a b c d e)
include P

lemma rot : FiveRing X C D s b c d e a :=
  ⟨P.toWheel,P.hb,P.hc,P.hd,P.he,P.ha,P.bc,P.cd,P.de,P.ea,P.ab,P.number⟩

lemma rev : FiveRing X C D s a e d c b :=
  ⟨P.toWheel,P.ha,P.he,P.hd,P.hc,P.hb,(dist_comm _ _).trans P.ea,(dist_comm _ _).trans P.de,
    (dist_comm _ _).trans P.cd,(dist_comm _ _).trans P.bc,(dist_comm _ _).trans P.ab,P.number⟩

lemma xa : a ∈ X := P.sub P.ha
lemma xb : b ∈ X := P.sub P.hb
lemma xc : c ∈ X := P.sub P.hc
lemma xd : d ∈ X := P.sub P.hd
lemma xe : e ∈ X := P.sub P.he

lemma ac : dist a c ≤ s :=
  P.cap _ P.xa _ P.xc (P.no_triangle P.xb P.xa P.xc ((dist_comm _ _).trans P.ab) P.bc)

lemma ac_ne : a ≠ c := by
  intro h
  have he : dist c e = D := (dist_comm _ _).trans (h ▸ P.ea)
  exact P.no_triangle P.xc P.xd P.xe P.cd he P.de

lemma ab_ne : a ≠ b := ne_of_length P.ab P.pos

lemma elements : C = {a,b,c,d,e} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset_iff.mpr ⟨P.ha,insert_subset_iff.mpr
      ⟨P.hb,insert_subset_iff.mpr ⟨P.hc,insert_subset_iff.mpr ⟨P.hd,singleton_subset_iff.mpr P.he⟩⟩⟩⟩
  simp [P.number,P.ab_ne,P.ac_ne,P.rev.ac_ne,P.rev.ab_ne,P.rot.ab_ne,P.rot.ac_ne,
    P.rot.rev.ac_ne,P.rot.rot.ab_ne,P.rot.rot.ac_ne,P.rot.rot.rot.ab_ne]

lemma cover (x : Pt) (hx : x ∈ C) : x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := by
  simpa [P.elements] using hx

lemma around (hx : x ∈ C) : ∃ p q u v, FiveRing X C D s x p q u v := by
  rcases P.cover _ hx with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,_,P⟩
  · exact ⟨_,_,_,_,P.rot⟩
  · exact ⟨_,_,_,_,P.rot.rot⟩
  · exact ⟨_,_,_,_,P.rot.rot.rot⟩
  · exact ⟨_,_,_,_,P.rot.rot.rot.rot⟩

lemma short_pair (hx : x ∈ C) (hax : dist a x ≠ D) (hne : a ≠ x) : x = c ∨ x = d := by
  rcases P.cover _ hx with rfl|rfl|rfl|rfl|rfl
  · exact (hne rfl).elim
  · exact (hax P.ab).elim
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (hax ((dist_comm _ _).trans P.ea)).elim

lemma no_turn (h : dist a c = s) (k : dist a d = s) : False :=
  P.five_angle P.high.le P.xc P.xd P.xb P.xe P.xa P.cd ((dist_comm _ _).trans P.bc)
    P.de P.ab ((dist_comm _ _).trans P.ea) ((dist_comm _ _).trans h) ((dist_comm _ _).trans k)

lemma one (hx : x ∈ C) : (shell (C) x s).card ≤ 1 := by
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

lemma at_most_two : distMult C s ≤ 2 := by
  have := (active_matching P.positive (fun _ hx => P.one hx)).trans (card_le_card active_sub)
  have := P.number
  omega

lemma small : (leaves X C D).card + (unused X D s).card ≤ 2 := by
  have := P.number
  have := P.at_most_two
  have := P.initial
  have := P.branch_budget
  have := P.branch_mark
  have := P.marked
  omega

lemma fourteen : X.card ≤ 14 := by
  obtain ⟨t,H⟩ := P.third_top
  have hh := P.number
  have := P.small
  have := P.sizes
  have := card_le_card P.center_sub
  have := P.internal
  by_contra! hn
  have h' := H.inner_eight P.dry (by omega)
    (fun _ hx _ hy => P.below_third H (rim_sub hx) (rim_sub hy))
  omega

end FiveRing
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
-- Widths
section
def widths (X C : Finset Pt) (D s : ℝ) :=
  (distSet C).filter (fun w => ∃ a ∈ wheelMarks X C D s, ∃ b c, Spoke X C D s a b c ∧ dist b c = w)

lemma Spoke.width (P : Spoke X C D s a b c) (h : a ∈ wheelMarks X C D s) :
    dist b c ∈ widths X C D s :=
  mem_filter.mpr ⟨realize P.hb P.hc P.ne,a,h,b,c,P,rfl⟩

lemma offset_unique {A B : ℝ} (h : 0 < l)
    (ha : (D^2-s^2-l^2)^2 = (4*s^2-A^2)*l^2)
    (hb : (D^2-s^2-l^2)^2 = (4*s^2-B^2)*l^2) (hA : 0 ≤ A) (hB : 0 ≤ B) : A = B := by
  have hh := mul_right_cancel₀ (sq_pos_of_pos h).ne' (ha.symm.trans hb)
  exact (sq_eq_sq₀ hA hB).mp (by linarith only [hh])

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma width_budget : (distSet C).card + (widths X C D s).card ≤ (distSet X).card := by
  let U := distSet X \ distSet C
  have hab : distSet C ⊆ distSet X := by
    intro u hu
    obtain ⟨x,hx,y,hy,hn,rfl⟩ := (mem_distSet_iff _ _).mp hu
    exact realize (G.sub hx) (G.sub hy) hn
  have hh : (widths X C D s).card ≤ U.card := by
    apply relation_bound (fun u l => (D^2-s^2-l^2)^2 = (4*s^2-u^2)*l^2)
    · intro u hu
      obtain ⟨_,a,ha,b,c,P,rfl⟩ := mem_filter.mp hu
      obtain ⟨_,z,hz,_,_,F⟩ := mem_filter.mp ha
      have hn := active_ne_rest (G.pin P.ha) (rim_sub hz)
      obtain ⟨J,_⟩ := P.must_mark (rest_sub (rim_sub hz)) F.thin
      refine ⟨dist a z,mem_sdiff.mpr ⟨realize P.xa (rest_sub (rim_sub hz)) hn,?_⟩,
        corner_sq P.ne hn P.ab P.ac J.zb J.zc⟩
      intro h
      obtain ⟨x,hx,y,hy,hxy,he⟩ := (mem_distSet_iff _ _).mp h
      exact (G.core_far F.thin hx (G.pin hy) hxy).ne' he
    intro a ha b hb l hl f g
    exact offset_unique (pos_of_mem_distSet (mem_sdiff.mp hl).1) f g
      (pos_of_mem_distSet (mem_filter.mp ha).1).le (pos_of_mem_distSet (mem_filter.mp hb).1).le
  unfold U at hh
  rw [card_sdiff_of_subset hab] at hh
  have := card_le_card hab
  omega

lemma width_twice : 2*(widths X C D s).card + 1 ≤ (distSet X).card := by
  obtain ⟨x,hx,y,hy,hxy,_⟩ := G.odd (fun _ => false)
  have hd : D ∈ distSet C := hxy ▸ realize hx hy (ne_of_length hxy G.pos)
  have hu : widths X C D s ⊆ (distSet C).erase D := by
    intro u hu
    obtain ⟨hm,_,_,_,_,P,rfl⟩ := mem_filter.mp hu
    exact mem_erase.mpr ⟨(P.bc.trans_lt G.gap).ne,hm⟩
  have := (card_le_card hu).trans_lt (card_erase_lt_of_mem hd)
  have := G.width_budget
  omega

end Wheel
end
end

section
variable {X C : Finset Pt} {D s t l r : ℝ} {a b c d e x y z u v : Pt}
-- TwoChords
section
namespace FiveRing
variable (P : FiveRing X C D s a b c d e)
include P

lemma spoke₀ : Spoke X C D s a b e :=
  ⟨P.toWheel,P.ha,P.hb,P.he,P.rot.rev.ac_ne,P.ab,(dist_comm _ _).trans P.ea⟩

lemma relabel : ∃ p q r u v, FiveRing X C D s p q r u v ∧ dist p r = s := by
  obtain ⟨x,hx,y,hy,hxy⟩ := mult_pick P.on_core
  obtain ⟨_,_,_,_,Q⟩ := P.around hx
  rcases Q.short_pair hy (hxy.trans_lt P.gap).ne (ne_of_length hxy P.positive) with rfl|rfl
  · exact ⟨_,_,_,_,_,Q,hxy⟩
  exact ⟨_,_,_,_,_,Q.rev,hxy⟩

lemma next_active (h : 2 ≤ distMult C s) (hac : dist a c = s) :
    b ∈ active C s := by
  by_contra hb
  have sub : active C s ⊆ {a,c} := by
    intro x hx
    obtain ⟨y,hy,he⟩ := active_support hx
    have ht := (he.trans_lt P.gap).ne
    have hn := ne_of_length he P.positive
    rcases P.cover _ (active_sub hx) with rfl|rfl|rfl|rfl|rfl
    · simp
    · exact (hb hx).elim
    · simp
    · rcases P.rot.rot.rot.short_pair (active_sub hy) ht hn with rfl|rfl
      · exact (P.no_turn hac ((dist_comm _ _).trans he)).elim
      exact (hb hy).elim
    rcases P.rev.rot.short_pair (active_sub hy) ht hn with rfl|rfl
    · exact (P.rot.rot.no_turn ((dist_comm _ _).trans he) ((dist_comm _ _).trans hac)).elim
    exact (hb hy).elim
  have hi := (active_matching P.positive (fun _ hx => P.one hx)).trans (card_le_card sub)
  rw [card_pair P.ac_ne] at hi
  omega

lemma two (h : 2 ≤ distMult C s) :
    ∃ p q r u v, FiveRing X C D s p q r u v ∧ dist p r = s ∧ dist q v = s := by
  obtain ⟨p,q,r,u,v,Q,hpr⟩ := P.relabel
  obtain ⟨x,hx,he⟩ := active_support (Q.next_active h hpr)
  rcases Q.rot.short_pair (active_sub hx) (he.trans_lt Q.gap).ne
      (ne_of_length he Q.positive) with rfl|rfl
  · exact ⟨_,_,_,_,_,Q.rot.rot.rev,(dist_comm _ _).trans hpr,he⟩
  exact ⟨_,_,_,_,_,Q,hpr,he⟩

lemma small_chord (h : dist a c = s) (k : dist b e = s) : 2*dist c e < D := by
  have hae := (dist_comm _ _).trans P.ea
  have F : FanEdge X D (dist e c) a b e c :=
    ⟨P.xa,P.xb,P.xe,P.xc,P.ab,hae,P.bc,rfl,P.rot.rev.ac_ne.symm,P.ac_ne.symm⟩
  obtain ⟨u,hu,ht⟩ := dir_of_ne (P.held.general (P.pin P.ha) (P.pin P.hb) (P.pin P.he)
    P.ab_ne P.rev.ab_ne P.rot.rev.ac_ne)
  have hv := F.next_r P.toTop (dist_pos.mpr P.rot.rot.ac_ne.symm) hu ht
  have hw := P.outside P.xa P.xe P.xb (P.pin P.hc) hae P.ab P.ac_ne.symm
    (h.trans_lt P.gap).ne hu hv
  have hi : 0 < turn a b c * turn a b e := by
    have := mul_pos hw ht
    rw [mul_mul_mul_comm,← pow_two,hu,one_mul] at this
    exact this
  have he := symmetric_four (h.trans ((dist_comm _ _).trans k).symm)
    (hae.trans ((dist_comm _ _).trans P.bc).symm) (h.trans_lt (P.gap.trans_eq hae.symm)) hi
  rw [hae,h,P.ab] at he
  apply lt_of_mul_lt_mul_left _ P.pos.le
  linarith only [he,P.strong_ratio]

end FiveRing
end

-- FiveWidths
section
namespace FiveRing
variable (P : FiveRing X C D s a b c d e)
include P

lemma widths_limit : (widths X C D s).card ≤ 2 := by
  have := P.width_twice
  have := P.palette
  have := P.fourteen
  omega

lemma forbid_three (hu : l ∈ widths X C D s) (hv : r ∈ widths X C D s)
    (hw : s ∈ widths X C D s) (hl : l < r) (hr : r < s) : False := by
  have hh : ({l,r,s} : Finset ℝ) ⊆ widths X C D s := by simp [insert_subset_iff,hu,hv,hw]
  have hc := (card_le_card hh).trans P.widths_limit
  simp [hl.ne,hr.ne,(hl.trans hr).ne] at hc

lemma crowded (hac : dist a c = s) (hbe : dist b e = s)
    (hc : c ∈ wheelMarks X C D s) (hd : d ∈ wheelMarks X C D s)
    (he : e ∈ wheelMarks X C D s) (hs : s ∈ widths X C D s) : False := by
  have h₀ := P.rev.rot.rot.spoke₀.width hd
  have hm := P.small_chord hac hbe
  rcases le_total (dist b d) (dist a d) with h|h
  · have hi : dist a d < s := lt_of_le_of_ne P.rev.ac (P.no_turn hac)
    have ht := P.rot.rot.rot.rot.spoke₀.width he
    exact P.forbid_three h₀ ht hs
      (by linarith only [P.ab,dist_triangle a d b,dist_comm d b,hm,h]) hi
  have hi : dist b d < s :=
    lt_of_le_of_ne P.rot.ac (fun h' => P.rot.no_turn h' hbe)
  have ht := P.rot.rot.rev.spoke₀.width hc
  exact P.forbid_three h₀ ht hs
    (by linarith only [P.ab,dist_triangle a d b,dist_comm d b,hm,h]) hi

set_option maxHeartbeats 600000 in
lemma filled (hac : dist a c = s) (hbe : dist b e = s)
    (h : (branched X C D).card = 1)
    (h' : (leaves X C D).card + (unused X D s).card = 2) : False := by
  have hb := P.branch_budget
  have hi := P.inside_split
  have hl := P.at_most_two
  have hm := P.branch_mark
  have hh := P.budget_s
  have hn := P.number
  have hp := P.leaf_budget
  have heq : (wheelMarks X C D s) ∪ (branched X C D) = C :=
    eq_of_subset_of_card_le (union_subset marks_sub branched_sub)
      (by rw [card_union_of_disjoint P.toWheel.disjoint];omega)
  have hh' : 2*(branched X C D).card ≤ betweenCount (leaves X C D) (active X D) s := by omega
  have use' {p q x y} (hu : p ∈ C) (hv : q ∈ C) (hx : x ∈ C) (F : FanEdge X D s p q x y) :
      p ∈ wheelMarks X C D s :=
    (mem_union.mp (show p ∈ wheelMarks X C D s ∪ branched X C D by rw [heq];exact hu)).resolve_right
      (fun h => P.leaf_complete hh' h hv hx F)
  have F : FanEdge X D s d e c a :=
    ⟨P.xd,P.xe,P.xc,P.xa,P.de,(dist_comm _ _).trans P.cd,P.ea,(dist_comm _ _).trans hac,
      P.rot.rot.ac_ne,P.rev.ac_ne⟩
  have J : FanEdge X D s d c e b :=
    ⟨P.xd,P.xc,P.xe,P.xb,(dist_comm _ _).trans P.cd,P.de,(dist_comm _ _).trans P.bc,
      (dist_comm _ _).trans hbe,P.rot.rot.ac_ne.symm,P.rot.ac_ne⟩
  apply P.crowded hac hbe (use' P.hc P.hd P.hb J.swap) (use' P.hd P.he P.hc F)
    (use' P.he P.hd P.ha F.swap)
  by_cases ha : a ∈ wheelMarks X C D s
  · have := P.spoke₀.width ha
    rwa [hbe] at this
  have ha' : a ∈ branched X C D := by
    exact (mem_union.mp (show a ∈ wheelMarks X C D s ∪ branched X C D by rw [heq]; exact P.ha)).resolve_left ha
  have hb' : b ∈ wheelMarks X C D s := by
    refine (mem_union.mp (show b ∈ wheelMarks X C D s ∪ branched X C D by rw [heq]; exact P.hb)).resolve_right ?_
    exact fun h' => P.ab_ne (card_le_one.mp h.le _ ha' _ h')
  have := P.rot.rev.spoke₀.width hb'
  rwa [hac] at this

lemma sparse (h : (branched X C D).card = 1) :
    (leaves X C D).card + (unused X D s).card ≤ 1 := by
  have := P.small
  have := P.branch_budget
  have := P.initial
  by_contra! he
  obtain ⟨_,_,_,_,_,Q,hac,hbe⟩ := P.two (by omega)
  exact Q.filled hac hbe h (by omega)

end FiveRing
end
end

section
variable {W X : Finset Pt} {x y z : Pt} {P : Finset ℝ} {D s t δ : ℝ}
-- ShortTight
section
lemma Held.paired (H : Held W) (hW : 5 ≤ W.card) (S : Spread W P)
    (h : 2 * P.card ≤ W.card) (hx : z ∈ W) : ∃ y, Base W z y := by
  have hw₀ : 2 ≤ W.card := by omega
  obtain ⟨x,y,B,hmax⟩ := H.base hw₀
  obtain ⟨p,A,hp⟩ := H.walk hw₀ B.left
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
        obtain ⟨i,_,_,rfl⟩ := A.onto 0 hx
        exact ⟨_,(E.either_length ht i).elim E.base (E.smaller_base _)⟩
      have hlt' : D < t := lt_of_le_of_ne (le_of_not_gt hlt) htD.symm
      have hw' : W.card ≤ 2 * (P.erase t).card + 1 := by
        apply H.altman
        refine ⟨fun _ hd => S.positive _ (mem_erase.mp hd).2,?_⟩
        exact fun _ ha _ hb hn => mem_erase.mpr
          ⟨((hmax _ ha _ hb).trans_lt hlt').ne,S.cover _ ha _ hb hn⟩
      rw [card_erase_of_mem htP] at hw'
      omega
    omega
  obtain ⟨v,hv,he⟩ := T.odd_active (by omega) ht _ hx
  exact ⟨v,H,hx,hv,ne_of_length he T.positive,fun _ hz =>
    (hmax _ hx _ hz).trans_eq he.symm,fun _ hz => (hmax _ hv _ hz).trans_eq he.symm⟩

lemma Minimal.rank (M : Minimal X δ) : rankD (distSet X) δ ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  exact (ha'.antisymm (M.first _ ha)).trans ((M.first _ hb).antisymm hb')

lemma Base.nearest (B : Base W x y) (M : Minimal X δ) (hw : W ⊆ X) :
    ((shell W x δ).erase y).card ≤ 2 := by
  let V := (shell W x δ).erase y
  have S : Spread W (distSet X) :=
    ⟨fun _ => pos_of_mem_distSet,fun _ hx _ hy => realize (hw hx) (hw hy)⟩
  have ht (z) (hz : z ∈ V) : steps W x z = 1 ∨ steps W x z = W.card-1 := by
    obtain ⟨hn,hz⟩ := mem_erase.mp hz
    obtain ⟨hz,he⟩ := mem_shell.mp hz
    have hne := ne_of_length he M.pos
    rcases (B.held.general B.left hz B.right hne B.ne hn).lt_or_gt with h|h
    · have hr := B.flip.tail_rank S (mem_arc.mpr ⟨hz,next_turn (next_turn (turn_of_neg h))⟩)
      rw [dist_comm z x,he] at hr
      have := M.rank
      have := steps_pos W z x
      have := B.held.complement B.left hz hne
      omega
    have hr := B.head_rank S (mem_arc.mpr ⟨hz,h⟩)
    rw [he] at hr
    have := M.rank
    have := steps_pos W x z
    omega
  have hh : ((shell W x δ).erase y).card ≤ ({1,W.card-1} : Finset ℕ).card := by
    apply relation_bound (fun z i => steps W x z = i)
    · exact fun _ hz => ⟨_,by simpa only [mem_insert,mem_singleton] using ht _ hz,rfl⟩
    intro a ha b hb _ _ ea eb
    obtain ⟨ha,hea⟩ := mem_shell.mp (mem_erase.mp ha).2
    obtain ⟨hb,heb⟩ := mem_shell.mp (mem_erase.mp hb).2
    exact B.held.step_injective B.left ha hb (ne_of_length hea M.pos) (ne_of_length heb M.pos)
      (ea.trans eb.symm)
  exact hh.trans (card_le_two)

lemma Base.minimum_bound (B : Base W x y) (M : Minimal X δ) (hw : W ⊆ X)
    (h : 5 ≤ W.card) : (shell W x δ).card ≤ 2 := by
  have hh := B.nearest M hw
  by_cases hy : y ∈ shell W x δ
  · have he : W.erase x ⊆ shell W x δ := by
      intro z hz
      obtain ⟨hn,hz⟩ := mem_erase.mp hz
      exact mem_shell.mpr ⟨hz,((B.left_le hz).trans_eq (mem_shell.mp hy).2).antisymm
        (M.le (hw B.left) (hw hz) hn.symm)⟩
    have := card_le_card he
    have := card_erase_add_one hy
    have := card_erase_add_one B.left
    omega
  rwa [erase_eq_of_notMem hy] at hh

lemma Held.shortest (H : Held W) (S : Spread W P) (hw : W ⊆ X) (M : Minimal X δ)
    (h : 2*P.card ≤ W.card) (hn : 5 ≤ W.card) : distMult W δ ≤ W.card := by
  have hb (x) (hx : x ∈ W) : (shell W x δ).card ≤ 2 := by
    obtain ⟨_,B⟩ := H.paired hn S h hx
    exact B.minimum_bound M hw hn
  have := cap_mult M.pos hb
  omega
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
-- WheelMinimum
section
lemma mult_all {W : Finset Pt} (d : ℝ) : distMult W d ≤ W.card.choose 2 :=
  (card_filter_le _ _).trans_eq (card_powersetCard _ _)

lemma mult_four {W : Finset Pt} (hp : 0 < l) (hw : W.card ≤ 4) :
    distMult W l ≤ W.card+1 := by
  have h := mult_all (W:=W) l
  have hh : W.card = 4 ∨ W.card ≤ 3 := by omega
  rcases hh with h₄|h₃
  · by_contra! hc
    have he : W.powersetCard 2 ⊆ (W.powersetCard 2).filter (PairHasDist l) := by
      apply le_of_eq
      symm
      apply eq_of_subset_of_card_le (filter_subset _ _)
      rw [card_powersetCard]
      change _ ≤ distMult W l
      rw [h₄] at hc ⊢
      exact le_trans (by decide : Nat.choose 4 2 ≤ 5+1) hc
    have hb : distMult W l ≤ W.card := by
      apply hopf_pannwitz_aux _ _ rfl _ hp
      intro x hx y hy
      by_cases hn : x = y
      · rw [hn,dist_self];exact hp.le
      have hm : ({x,y} : Finset Pt) ∈ W.powersetCard 2 := mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩,card_pair hn⟩
      exact ((pairHasDist_pair_iff hn _).mp (mem_filter.mp (he hm)).2).le
    omega
  exact h.trans (by interval_cases W.card <;> decide)

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma short_rest (M : Minimal X l) :
    betweenCount C (rest X D) l ≤ (wheelMarks X C D s).card := by
  have sub : linked C (rest X D) l ⊆ wheelMarks X C D s := by
    intro a ha
    obtain ⟨ha,x,hx,he⟩ := mem_linked.mp ha
    exact (G.mark_of_short ha (rest_sub hx) (he.symm ▸ G.thin M)).1
  rw [between_restrict]
  have h := bound_between (fun _ ha => (G.minimal_gap M).one (G.pin (linked_sub ha)))
    (A:=linked C (rest X D) l)
  rw [Nat.mul_one] at h
  exact h.trans (card_le_card sub)

lemma short_core (M : Minimal X l) :
    betweenCount C (active X D) l = 0 := by
  apply sum_eq_zero
  intro a ha
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx,he⟩ := mem_shell.mp hx
  exact (G.core_far (G.thin M) ha hx (ne_of_length he M.pos)).ne' he

lemma short_inside (M : Minimal X l) :
    distMult (active X D) l = distMult (leaves X C D) l := by
  have h := G.short_core M
  rw [between_comm,between_sum _ _ _ _ G.pin,between_self _ M.pos] at h
  rw [split_mult G.pin M.pos,between_comm C]
  unfold leaves
  omega

lemma min_budget (M : Minimal X l) :
    C.card + (rest X D).card < distMult (leaves X C D) l +
      (wheelMarks X C D s).card + distMult (rest X D) l := by
  have h : X.card < distMult (active X D) l + distMult (rest X D) l +
      betweenCount (active X D) (rest X D) l :=
    (M.many G.toTop).trans_eq (split_mult active_sub M.pos)
  rw [G.short_inside M,between_sum _ _ _ _ G.pin] at h
  have hh : betweenCount (leaves X C D) (rest X D) l ≤ (leaves X C D).card := by
    simpa using bound_between (fun _ hx => (G.minimal_gap M).one (leaf_sub hx))
  have := G.short_rest M
  have := card_rest X D
  have := card_le_card G.pin
  unfold leaves at *
  rw [card_sdiff_of_subset G.pin] at hh
  omega

lemma few_rest (M : Minimal X l) (h : X.card ≤ (rest X D).card + 7)
    (hw : rest X D = rim X D s) : distMult (rest X D) l ≤ (rest X D).card + 1 := by
  rw [hw] at h ⊢
  by_cases hk : (rim X D s).card ≤ 4
  · exact mult_four M.pos hk
  obtain ⟨t,H⟩ := G.third_top
  have := G.palette
  have := H.low_card
  have S := H.low_spread fun _ hx _ hy => G.below_third H (rim_sub hx) (rim_sub hy)
  exact le_trans (G.rim_held.shortest S rim_subset M (by omega) (by omega)) (by omega)

end Wheel
end
end

section
variable {X C : Finset Pt} {D s t l r : ℝ} {a b c d e x y z u v : Pt}
-- NoPentagon
section
namespace FiveRing
variable (P : FiveRing X C D s a b c d e)
include P

lemma leaves_positive : 0 < (leaves X C D).card := by
  by_contra! h
  have he : C = active X D := eq_of_subset_of_card_le P.pin (by
    unfold leaves at h
    rw [card_sdiff_of_subset P.pin] at h
    omega)
  exact Pentagon.impossible (a:=a) (b:=b) (c:=c) (d:=d) (e:=e)
    ⟨P.toTop,P.xa,P.xb,P.xc,P.xd,P.xe,P.ab,P.bc,P.cd,P.de,P.ea,
      fun x hx => P.cover _ (he.symm ▸ hx)⟩

lemma exact_cost : (unused X D s).card = 0 ∧
    (branched X C D).card = (leaves X C D).card := by
  have := P.nonempty_branch P.leaves_positive
  have := P.branch_le
  have := P.small
  have := P.sparse
  omega

theorem impossible : False := by
  obtain ⟨l,M⟩ := P.minimal
  have ⟨hu,hb⟩ := P.exact_cost
  have hs := P.sizes
  have hh := P.small
  have hp := P.leaves_positive
  have hn := P.number
  have he : rest X D = rim X D s :=
    Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hu)) rim_sub
  have hv := P.few_rest M (by rw [he];omega) he
  have hk := P.min_budget M
  have hm := P.branch_mark
  have := mult_all (W:=leaves X C D) l
  have : (leaves X C D).card = 1 ∨ (leaves X C D).card = 2 := by omega
  rcases this with h|h
  · have hc : (leaves X C D).card.choose 2 = 0 := by rw [h];decide
    omega
  have hc : (leaves X C D).card.choose 2 = 1 := by rw [h];decide
  omega

end FiveRing

lemma five_odd (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C) (he : e ∈ C)
    (ab : dist a b = D) (bc : dist b c = D) (cd : dist c d = D)
    (de : dist d e = D) (ea : dist e a = D) : Nonbip C D := by
  intro f
  by_contra! h
  have h₁ := h _ ha _ hb ab
  have h₂ := h _ hb _ hc bc
  have h₃ := h _ hc _ hd cd
  have h₄ := h _ hd _ he de
  have h₅ := h _ he _ ha ea
  have same {i j k : Bool} (hi : i ≠ j) (hj : j ≠ k) : i = k := by
    cases i <;> cases j <;> cases k <;> simp_all
  exact h₅ ((same h₃ h₄).symm.trans (same h₁ h₂).symm)

theorem Bad.no_pentagon (B : Bad X D)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X) (he : e ∈ X)
    (ab : dist a b = D) (bc : dist b c = D) (cd : dist c d = D)
    (de : dist d e = D) (ea : dist e a = D) : False := by
  obtain ⟨s,T⟩ := B.top
  have aux {p q v w} (hp : p ∈ X) (hq : q ∈ X) (hv : v ∈ X)
      (hpq : dist p q = D) (hqv : dist q v = D) (hvw : dist v w = D) : p ≠ w := by
    intro hh
    exact B.no_triangle hp hq hv hpq ((dist_comm _ _).trans (hh.symm ▸ hvw)) hqv
  have ac := (aux hc hd he cd de ea).symm
  have ad := aux ha hb hc ab bc cd
  have bd := (aux hd he ha de ea ab).symm
  have be := aux hb hc hd bc cd de
  have ce := (aux he ha hb ea ab bc).symm
  let A : Finset Pt := {a,b,c,d,e}
  have ma : a ∈ A := by simp [A]
  have mb : b ∈ A := by simp [A]
  have mc : c ∈ A := by simp [A]
  have md : d ∈ A := by simp [A]
  have me : e ∈ A := by simp [A]
  have hA : A ⊆ X := by simp [A,insert_subset_iff,ha,hb,hc,hd,he]
  have h₂ {p u v} (hu : u ∈ A) (hv : v ∈ A) (hn : u ≠ v)
      (hpu : dist p u = D) (hvp : dist v p = D) : 1 < (shell A p D).card :=
    one_lt_card.mpr ⟨u,mem_shell.mpr ⟨hu,hpu⟩,v,mem_shell.mpr ⟨hv,(dist_comm _ _).trans hvp⟩,hn⟩
  have H : Wheel X A D s := by
    refine ⟨T,hA,five_odd ma mb mc md me ab bc cd de ea,?_⟩
    intro x hx
    simp only [A,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact h₂ mb me be ab ea
    · exact h₂ mc ma ac.symm bc ab
    · exact h₂ md mb bd.symm cd bc
    · exact h₂ me mc ce.symm de cd
    exact h₂ ma md ad ea de
  apply FiveRing.impossible (a:=a) (b:=b) (c:=c) (d:=d) (e:=e)
    (show FiveRing X A D s a b c d e from ⟨H,ma,mb,mc,md,me,ab,bc,cd,de,ea,?_⟩)
  simp [A,ac,ad,bd,be,ce,ne_of_length ab B.pos,ne_of_length bc B.pos,ne_of_length cd B.pos,
    ne_of_length de B.pos,(ne_of_length ea B.pos).symm]

theorem first_five_cycle (hX : 5 ≤ X.card)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X) (he : e ∈ X)
    (h : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D)
    (ab : dist a b = D) (bc : dist b c = D) (cd : dist c d = D)
    (de : dist d e = D) (ea : dist e a = D) :
    2 ≤ (OMA.S_erdos_132.rareDistances X).card := by
  by_contra hn
  obtain ⟨E,B⟩ := bad_of_failure hX hn
  obtain ⟨p,hp,q,hq,_,hpq⟩ := (mem_distSet_iff _ _).mp B.mem
  have heq : E = D := (hpq.symm.trans_le (h _ hp _ hq)).antisymm
    (ab.symm.trans_le (B.bound _ ha _ hb))
  rw [heq] at B
  exact B.no_pentagon ha hb hc hd he ab bc cd de ea
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
-- WheelBalance
section
namespace Wheel
variable (G : Wheel X C D s)
include G

lemma held_core : Held C := G.held.subset G.pin

lemma two_vertices : 2 ≤ C.card := by
  obtain ⟨x,hx,y,hy,hxy,_⟩ := G.odd (fun _ => false)
  exact one_lt_card.mpr ⟨x,hx,y,hy,ne_of_length hxy G.pos⟩

lemma half_bound (ha : a ∈ C) (hb : b ∈ C) (h : dist a b = D) :
    2*steps C a b ≤ C.card+1 := by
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
  have hm : betweenCount A C D = 2*A.card := by
    rw [betweenCount,sum_congr rfl (fun _ hx => G.count (arc_sub hx)),sum_const,smul_eq_mul,mul_comm]
  have sub : A ⊆ C := arc_sub
  have hh := split_mult sub G.pos
  rw [G.circuit] at hh
  rw [between_comm,between_sum _ _ _ _ sub,between_self _ G.pos,between_comm] at hm
  change 2*(A.card+1) ≤ C.card+1
  omega

lemma step_range (ha : a ∈ C) (hb : b ∈ C) (h : dist a b = D) :
    2*steps C a b ≤ C.card+1 ∧ C.card ≤ 2*steps C a b+1 := by
  have := G.half_bound ha hb h
  have := G.half_bound hb ha ((dist_comm _ _).trans h)
  have := G.held_core.complement ha hb (ne_of_length h G.pos)
  omega

lemma opposed (ha : a ∈ C) :
    ∃ b ∈ C, ∃ c ∈ C, dist a b = D ∧ dist a c = D ∧
      steps C a b = C.card/2 ∧ steps C a c = C.card/2+1 ∧ C.card = 2*(C.card/2)+1 := by
  obtain ⟨b,hb,c,hc,hn,hab,hac⟩ := G.pair ha
  have := G.step_range ha hb hab
  have := G.step_range ha hc hac
  have hne : steps C a b ≠ steps C a c := fun he =>
    hn (G.held_core.step_injective ha hb hc (ne_of_length hab G.pos) (ne_of_length hac G.pos) he)
  rcases hne.lt_or_gt with h|h
  · exact ⟨b,hb,c,hc,hab,hac,by omega,by omega,by omega⟩
  exact ⟨c,hc,b,hb,hac,hab,by omega,by omega,by omega⟩

lemma parity : C.card = 2*(C.card/2)+1 := by
  obtain ⟨x,hx,_⟩ := G.odd (fun _ => false)
  obtain ⟨_,_,_,_,_,_,_,_,he⟩ := G.opposed hx
  exact he

lemma diam_iff (ha : a ∈ C) (hb : b ∈ C) (hn : a ≠ b) :
    dist a b = D ↔ steps C a b = C.card/2 ∨ steps C a b = C.card/2+1 := by
  obtain ⟨u,hu,v,hv,hau,hav,he,hf,hh⟩ := G.opposed ha
  refine ⟨fun h => by have := G.step_range ha hb h;omega,?_⟩
  rintro (h|h)
  · rwa [G.held_core.step_injective ha hb hu hn (ne_of_length hau G.pos) (h.trans he.symm)]
  rwa [G.held_core.step_injective ha hb hv hn (ne_of_length hav G.pos) (h.trans hf.symm)]

end Wheel
end

-- WheelSeven
section
namespace Wheel
variable (G : Wheel X C D s)
include G

lemma step_D {p : ℕ → Pt} (A : Walk C p) (i : ℕ) :
    dist (p i) (p (i+C.card/2)) = D := by
  have := G.two_vertices
  have h := A.forward (j:=C.card/2) i (by omega) (by omega)
  exact (G.diam_iff (A.mem _) (A.mem _) h.1).mpr (Or.inl h.2)

lemma seven : 7 ≤ C.card := by
  obtain ⟨x,hx,_⟩ := G.odd (fun _ => false)
  obtain ⟨p,A,_⟩ := G.held_core.walk G.two_vertices hx
  have he := G.step_D A
  have hp (i j : ℕ) (h : (i+C.card/2)%C.card = j) : dist (p i) (p j) = D := by
    refine Eq.trans ?_ (he i)
    symm
    congr 1
    have h' (a : ℕ) : p (a%C.card) = p a := by
      induction a using Nat.strongRecOn with
      | ind a ih =>
        by_cases h : a < C.card
        · rw [Nat.mod_eq_of_lt h]
        have hw := G.two_vertices
        rw [Nat.mod_eq_sub_mod (by omega),ih _ (by omega)]
        exact (A.skip (show a = a-C.card+C.card by omega)).symm
    exact (h' _).symm.trans (congrArg p h)
  have := G.two_vertices
  have := G.parity
  by_contra! hh
  rcases (show C.card = 3 ∨ C.card = 5 by omega) with h|h
  · exact G.no_triangle (G.sub (A.mem 0)) (G.sub (A.mem 1)) (G.sub (A.mem 2))
      (hp _ _ (by rw [h])) ((dist_comm _ _).trans (hp _ _ (by rw [h])))
      (hp _ _ (by rw [h]))
  exact G.no_pentagon (G.sub (A.mem 0)) (G.sub (A.mem 2)) (G.sub (A.mem 4))
    (G.sub (A.mem 1)) (G.sub (A.mem 3)) (hp _ _ (by rw [h]))
    (hp _ _ (by rw [h])) (hp _ _ (by rw [h])) (hp _ _ (by rw [h]))
    (hp _ _ (by rw [h]))

lemma adjacent_short (hx : x ∈ active X D) (hy : y ∈ active X D)
    (ha : a ∈ X) (hax : dist a x = D) (hay : dist a y = D) : dist x y < s := by
  refine lt_of_le_of_ne (G.cap _ (active_sub hx) _ (active_sub hy)
    (G.no_triangle ha (active_sub hx) (active_sub hy) hax hay)) ?_
  intro h
  obtain ⟨b,hb,c,hc,F⟩ := G.at_second hx hy h
  exact G.no_pentagon ha F.hx F.ha F.hb F.hy hax ((dist_comm _ _).trans F.ax)
    F.ab F.by' ((dist_comm _ _).trans hay)

lemma adjacent_third (hx : x ∈ active X D) (hy : y ∈ active X D)
    (ha : a ∈ X) (hax : dist a x = D) (hay : dist a y = D) : dist x y < 2*s-D := by
  by_contra! h
  have hn : x ≠ y := by
    have hh : 0 < dist x y := by linarith only [G.high,G.positive,h]
    exact dist_pos.mp hh
  obtain ⟨b,hb,c,hc,F⟩ := G.long hx hy hn ((G.adjacent_short hx hy ha hax hay).trans G.gap) h
  exact G.no_pentagon ha F.hx F.ha F.hb F.hy hax ((dist_comm _ _).trans F.ax)
    F.ab F.by' ((dist_comm _ _).trans hay)

end Wheel
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

open Real
-- Bend
section
/-- The unoriented angle at the first argument. -/
def bend (a b c : Pt) := EuclideanGeometry.angle b a c

lemma bend_pos0 (a b c : Pt) : 0 ≤ bend a b c := EuclideanGeometry.angle_nonneg _ _ _
lemma bend_pi (a b c : Pt) : bend a b c ≤ π := EuclideanGeometry.angle_le_pi _ _ _
lemma bend_rev (a b c : Pt) : bend a b c = bend a c b := EuclideanGeometry.angle_comm _ _ _

lemma bend_triangle (h : a ≠ b) (c : Pt) :
    bend a b c + bend b c a + bend c a b = π := by
  have hh := EuclideanGeometry.angle_add_angle_add_angle_eq_pi c h
  rw [add_right_comm] at hh
  simpa only [bend,EuclideanGeometry.angle_comm a c b,EuclideanGeometry.angle_comm c b a] using hh

lemma bend_cos (a b c : Pt) : cos (bend a b c)*(dist a b*dist a c) = along a b c := by
  rw [dist_comm a b,dist_comm a c,dist_eq_norm,dist_eq_norm]
  exact InnerProductGeometry.cos_angle_mul_norm_mul_norm (b-a) (c-a)

lemma bend_sin (h : 0 ≤ turn a b c) : sin (bend a b c)*(dist a b*dist a c) = turn a b c := by
  have hs := sin_nonneg_of_nonneg_of_le_pi (bend_pos0 a b c) (bend_pi a b c)
  apply (sq_eq_sq₀ (mul_nonneg hs (mul_nonneg dist_nonneg dist_nonneg)) h).mp
  have hc := congrArg (fun u : ℝ => u^2) (bend_cos a b c)
  rw [mul_pow,mul_pow (dist a b)] at hc ⊢
  linarith only [hc,coords a b c,congrArg (fun r => r * (dist a b^2*dist a c^2)) (sin_sq_add_cos_sq (bend a b c))]

lemma bend_strict (h : 0 < turn a b c) : 0 < bend a b c ∧ bend a b c < π := by
  have he := (bend_sin h.le).trans_gt h
  constructor
  · exact lt_of_le_of_ne (bend_pos0 _ _ _) (by intro hh;rw [← hh,sin_zero,zero_mul] at he;exact lt_irrefl _ he)
  exact lt_of_le_of_ne (bend_pi _ _ _) (by intro hh;rw [hh,sin_pi,zero_mul] at he;exact lt_irrefl _ he)

lemma bend_sum (h : 0 < turn a b c) (k : 0 < turn a c d) (j : 0 < turn a b d) :
    bend a b c + bend a c d = bend a b d := by
  have h₁ := positive_turn_ne h
  have h₂ := positive_turn_ne k
  have hp : 0 < dist a c ^ 2 * (dist a b * dist a d) :=
    mul_pos (sq_pos_of_pos (dist_pos.mpr h₁.2.1)) (mul_pos (dist_pos.mpr h₁.1) (dist_pos.mpr h₂.2.1))
  have hc : cos (bend a b c + bend a c d) = cos (bend a b d) := by
    apply mul_right_cancel₀ hp.ne'
    have hh := coord_dot a c b d
    rw [turn_swap a c b,show along a c b = along a b c by exact real_inner_comm _ _,
      ← bend_cos a b c,← bend_cos a c d,← bend_cos a b d,← bend_sin h.le,← bend_sin k.le] at hh
    rw [Real.cos_add]
    linarith only [hh]
  have hs : 0 < sin (bend a b c + bend a c d) := by
    apply pos_of_mul_pos_left _ hp.le
    have hh := coord_cross a c b d
    rw [turn_swap a c b,show along a c b = along a b c by exact real_inner_comm _ _,
      ← bend_cos a b c,← bend_cos a c d,← bend_sin h.le,← bend_sin k.le] at hh
    rw [Real.sin_add]
    linarith only [hh,mul_pos (sq_pos_of_pos (dist_pos.mpr h₁.2.1)) j]
  have hu : bend a b c + bend a c d ≤ π := by
    by_contra! ht
    have hh := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.le)
      (show bend a b c + bend a c d - π ≤ π by linarith only [bend_pi a b c,bend_pi a c d])
    rw [sin_sub_pi] at hh
    linarith only [hh,hs]
  exact Real.injOn_cos ⟨add_nonneg (bend_pos0 _ _ _) (bend_pos0 _ _ _),hu⟩
    ⟨bend_pos0 _ _ _,bend_pi _ _ _⟩ hc
end
end

section
open Real

variable {X C W : Finset Pt} {D s t l r : ℝ} {p : ℕ → Pt} {i j k m : ℕ}
-- AngleRow
section
lemma roll (f : ℕ → ℝ) (h : ∀ i, f (i+m) = f i) (k : ℕ) :
    (∑ i ∈ range m, f (i+k)) = ∑ i ∈ range m, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := sum_range_succ (fun i => f (i+k)) m
    have h₂ := sum_range_succ' (fun i => f (i+k)) m
    rw [show m+k = k+m by omega,h] at h₁
    simp only [zero_add,show ∀ i, i + 1 + k = i+(k+1) by intro;omega] at h₂
    exact (add_right_cancel (h₂.symm.trans h₁)).trans ih

lemma bend_self {a b : Pt} (h : a ≠ b) : bend a b b = 0 := by
  have he := bend_cos a b b
  have ht := along_eq a b b
  rw [dist_self] at ht
  apply Real.injOn_cos ⟨bend_pos0 _ _ _,bend_pi _ _ _⟩ ⟨le_rfl,Real.pi_nonneg⟩
  rw [cos_zero]
  apply mul_right_cancel₀ (sq_pos_of_pos (dist_pos.mpr h)).ne'
  linarith only [he,ht]

/-- At vertex i of a convex walk, sweep from its next vertex to the kth one. -/
def sweep (p : ℕ → Pt) (i k : ℕ) := bend (p i) (p (i+1)) (p (i+k))
def row (p : ℕ → Pt) (m k : ℕ) := ∑ i ∈ range m, sweep p i k
def slice (p : ℕ → Pt) (i k : ℕ) := bend (p i) (p (i+k)) (p (i+k+1))

namespace Walk
variable (A : Walk W p)
include A

lemma sweep_start (i : ℕ) : sweep p i 1 = 0 := bend_self (A.inc i).1

lemma row_start : row p W.card 1 = 0 := sum_eq_zero fun i _ => A.sweep_start i

lemma sweep_step (hj : 1 ≤ j) (hk : j ≤ k) (hw : k < W.card) (i : ℕ) :
    sweep p i j + bend (p i) (p (i+j)) (p (i+k)) = sweep p i k := by
  by_cases h : j = k
  · subst k
    rw [bend_self (A.forward i hj hw).1,add_zero]
  by_cases h₁ : j = 1
  · rw [h₁,A.sweep_start,zero_add]
    rfl
  exact bend_sum (A.order (by omega) (by omega) (by omega))
    (A.order (by omega) (by omega) (by omega)) (A.order (by omega) (by omega) (by omega))

lemma slice_sweep (h : 1 ≤ k) (hw : k+1 < W.card) (i : ℕ) :
    slice p i k = sweep p i (k+1)-sweep p i k := by
  have := A.sweep_step (j:=k) (k:=k+1) h (by omega) hw i
  unfold slice
  exact eq_sub_of_add_eq' this

lemma triangle_row (h : 1 ≤ k) (hw : k+1 < W.card) (i : ℕ) :
    sweep p i (k+1) + (sweep p (i+1) (W.card-1) - sweep p (i+1) k) +
      (sweep p (i+k+1) (W.card-k) - sweep p (i+k+1) (W.card-(k+1))) = π := by
  have ht := bend_triangle (A.inc i).1 (p (i+k+1))
  have he := A.sweep_step (j:=k) (k:=W.card-1) h (by omega) (by omega) (i+1)
  have hf := A.sweep_step (j:=W.card-(k+1)) (k:=W.card-k) (by omega) (by omega)
    (by omega) (i+k+1)
  rw [show i+1+k=i+k+1 by omega,A.skip (show i+1+(W.card-1)=i+W.card by omega)] at he
  rw [A.skip (show i+k+1+(W.card-(k+1))=i+W.card by omega),
    A.skip (show i+k+1+(W.card-k)=i+1+W.card by omega)] at hf
  change bend (p i) (p (i+1)) (p (i+k+1)) + _ + _ = _
  linarith only [ht,he,hf]

lemma sum_sweep (j k : ℕ) : (∑ i ∈ range W.card, sweep p (i+j) k) = row p W.card k := by
  apply roll (fun i => sweep p i k)
  intro i
  unfold sweep
  rw [A.period,A.skip (show i+W.card+1=i+1+W.card by omega),
    A.skip (show i+W.card+k=i+k+W.card by omega)]

lemma row_step (h : 1 ≤ k) (hw : k+1 < W.card) :
    row p W.card (k+1) + (row p W.card (W.card-1) - row p W.card k) +
      (row p W.card (W.card-k) - row p W.card (W.card-(k+1))) = W.card*π := by
  have he := sum_congr (s₁:=range W.card) rfl (fun i _ => A.triangle_row h hw i)
  simp only [Nat.add_assoc,sum_add_distrib,sum_sub_distrib,A.sum_sweep,sum_const,card_range,
    nsmul_eq_mul] at he
  exact he

end Walk
end

-- AngleSum
section
namespace Walk
variable (A : Walk W p)
include A

lemma row_difference (h : 1 ≤ k) (hw : k < W.card) :
    row p W.card k - row p W.card (W.card-k) =
    ((k:ℝ)-1)*(W.card*π-row p W.card (W.card-1))-row p W.card (W.card-1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      simp only [Nat.zero_add,A.row_start,Nat.cast_one,sub_self,zero_mul]
    specialize ih (by omega) (by omega)
    push_cast
    linarith only [ih,A.row_step (by omega : 1 ≤ k) hw]

theorem polygon_sum : row p W.card (W.card-1) = ((W.card:ℝ)-2)*π := by
  have hw := A.size
  have h := A.row_difference (k:=W.card-1) (by omega) (by omega)
  rw [show W.card-(W.card-1) = 1 by omega,A.row_start,Nat.cast_sub (by omega),Nat.cast_one] at h
  have hp : 0 < (W.card:ℝ) := by exact_mod_cast (show 0 < W.card by omega)
  apply mul_left_cancel₀ hp.ne'
  linarith only [h]

theorem odd_sum (h : W.card = 2*m+1) :
    (∑ i ∈ range W.card, slice p i m) = π := by
  have hw := A.size
  have hm : 1 ≤ m := by omega
  have hl : m+1 < W.card := by omega
  have hh := A.row_difference (k:=m+1) (by omega) hl
  rw [show W.card-(m+1)=m by omega,A.polygon_sum] at hh
  have he : (W.card:ℝ) = 2*m+1 := by exact_mod_cast h
  rw [sum_congr rfl (fun i _ => A.slice_sweep hm hl i),sum_sub_distrib]
  change row p W.card (m+1)-row p W.card m = π
  rw [hh,he]
  push_cast
  ring

lemma walk_image : (range W.card).image p = W := by
  ext a
  refine ⟨fun h => ?_,fun ha => ?_⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact A.mem i
  obtain ⟨i,_,hi,rfl⟩ := A.onto 0 ha
  exact mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩

lemma one_to_one : Set.InjOn p ↑(range W.card) := by
  intro i hi j hj h
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  rcases lt_trichotomy i j with hl|hl|hl
  · exact ((A.step hl (by omega)).1 h).elim
  · exact hl
  exact ((A.step hl (by omega)).1 h.symm).elim

lemma sum_function (f : Pt → ℝ) :
    ∑ x ∈ W, f x = ∑ i ∈ range W.card, f (p i) := by
  calc
    _ = ∑ x ∈ (range W.card).image p, f x := by rw [A.walk_image]
    _ = _ := sum_image A.one_to_one

end Walk
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
open Real
-- Opening
section
def opening (C : Finset Pt) (D : ℝ) (a : Pt) : ℝ :=
  sSup {v : ℝ | ∃ b ∈ shell C a D, ∃ c ∈ shell C a D, b ≠ c ∧ bend a b c = v}

namespace Spoke
variable (P : Spoke X C D s a b c)
include P

lemma angle : opening C D a = bend a b c := by
  unfold opening
  rw [P.list]
  have he : {v : ℝ | ∃ x ∈ ({b,c} : Finset Pt), ∃ y ∈ ({b,c} : Finset Pt), x ≠ y ∧ bend a x y = v} =
      {bend a b c} := by
    ext v
    simp only [Set.mem_ofPred_eq,mem_insert,mem_singleton,Set.mem_singleton_iff]
    constructor
    · rintro ⟨x,rfl|rfl,y,rfl|rfl,hn,h⟩
      · exact (hn rfl).elim
      · exact h.symm
      · exact h.symm.trans (bend_rev _ _ _)
      exact (hn rfl).elim
    rintro rfl
    exact ⟨b,Or.inl rfl,c,Or.inr rfl,P.ne,rfl⟩
  rw [he,csSup_singleton]

lemma angle_pos : 0 < opening C D a := by
  have ht := P.held_core.general P.ha P.hb P.hc (ne_of_length P.ab P.pos)
    (ne_of_length P.ac P.pos) P.ne
  rw [P.angle]
  rcases ht.lt_or_gt with h|h
  · rw [bend_rev]
    exact (bend_strict (by rwa [turn_swap,neg_pos])).1
  exact (bend_strict h).1

lemma chord : dist b c^2 = 2*D^2*(1-cos (opening C D a)) := by
  have hc := bend_cos a b c
  have he := along_eq a b c
  rw [P.ab,P.ac] at hc he
  rw [P.angle]
  linarith only [hc,he]

lemma narrow : opening C D a < π/3 := by
  have he : dist b c < D := P.bc.trans_lt P.gap
  have hh := (sq_lt_sq₀ dist_nonneg P.pos.le).mpr he
  by_contra! hl
  have ht := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (show opening C D a ≤ π by rw [P.angle]; exact bend_pi _ _ _) hl
  rw [Real.cos_pi_div_three] at ht
  linarith only [P.chord,hh,mul_le_mul_of_nonneg_left ht (sq_nonneg D)]

lemma opposite (Q : Spoke X C D s b a d) : FanEdge X D (dist c d) a b c d :=
  ⟨P.xa,P.xb,P.xc,Q.xc,P.ab,P.ac,Q.ac,rfl,P.ne.symm,Q.ne.symm⟩

lemma diagonal (Q : Spoke X C D s b a d) : dist c d ≤ s := by
  refine P.cap _ P.xc _ Q.xc ?_
  intro h
  exact P.no_four P.xa Q.xc P.xb P.xc Q.ne P.ne P.ab P.ac
    ((dist_comm _ _).trans Q.ac) ((dist_comm _ _).trans h)

end Spoke

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma angle_sum : ∑ a ∈ C, opening C D a = π := by
  obtain ⟨x,hx,_⟩ := G.odd (fun _ => false)
  obtain ⟨p,A,_⟩ := G.held_core.walk G.two_vertices hx
  rw [A.sum_function]
  refine (sum_congr rfl ?_).trans (A.odd_sum G.parity)
  intro i _
  have hw := G.seven
  have h := A.forward (j:=C.card/2+1) i (by omega) (by omega)
  have he := (G.diam_iff (A.mem _) (A.mem _) h.1).mpr (Or.inr h.2)
  rw [← add_assoc] at he
  have P : Spoke X C D s (p i) (p (i+C.card/2)) (p (i+C.card/2+1)) :=
    ⟨G,A.mem _,A.mem _,A.mem _,(A.inc _).1,G.step_D A i,he⟩
  exact P.angle

lemma angle_bound (ha : a ∈ C) : 0 < opening C D a ∧ opening C D a < π/3 := by
  obtain ⟨_,_,P⟩ := G.spoke ha
  exact ⟨P.angle_pos,P.narrow⟩

end Wheel
end

-- FanAngle
section
lemma bend_signed (he : e^2 = 1) (h : 0 < e*turn a b c) :
    sin (bend a b c)*(dist a b*dist a c) = e*turn a b c := by
  rcases sq_eq_one_iff.mp he with rfl|rfl
  · rw [one_mul] at h ⊢
    exact bend_sin h.le
  rw [neg_one_mul,← turn_swap,bend_rev,mul_comm (dist a b)]
  exact bend_sin (by rw [turn_swap];rw [neg_one_mul] at h;exact h.le)

namespace FanEdge
variable (F : FanEdge X D r a b x y) (T : Top X D s)
include F T

lemma positive : 0 < r := by
  rw [← F.xy]
  apply dist_pos.mpr
  intro h
  exact T.no_triangle F.ha F.hb F.hx F.ab F.ax (h.symm ▸ F.by')

lemma sign (he : e^2 = 1) (ht : 0 < e*turn a b x) : 0 < e*turn a b y := by
  have hu := F.next_r T (F.positive T) he ht
  exact T.held.trans_dir (mem_pin F.ha F.hb F.ab) (mem_pin' F.ha F.hb F.ab)
    (mem_pin' F.ha F.hx F.ax) (mem_pin' F.hb F.hy F.by') ht hu

lemma orientation : ∃ e : ℝ, e^2 = 1 ∧ 0 < e*turn a b x ∧ 0 < e*turn a b y := by
  obtain ⟨e,he,ht⟩ := dir_of_ne (T.held.general (mem_pin F.ha F.hb F.ab) (mem_pin' F.ha F.hb F.ab)
    (mem_pin' F.ha F.hx F.ax) (ne_of_length F.ab T.pos) (ne_of_length F.ax T.pos) F.xb.symm)
  exact ⟨e,he,ht,F.sign T he ht⟩

lemma length : r^2 = D^2*(3 - 2*cos (bend a b x) - 2*cos (bend b a y) +
    2*cos (bend a b x + bend b a y)) := by
  have hc := bend_cos a b x
  have hd := bend_cos b a y
  obtain ⟨e,he,hx,hy⟩ := F.orientation T
  have hx' := bend_signed he hx
  have hy' := bend_signed (sign_neg he)
    (show 0 < -e*turn b a y by rwa [turn_rev,neg_mul,mul_neg,neg_neg])
  rw [turn_rev,neg_mul,mul_neg,neg_neg] at hy'
  rw [F.ab,F.ax] at hc hx'
  rw [dist_comm b a,F.ab,F.by'] at hd hy'
  have ht := congrArg₂ (· * ·) hx' hy'
  rw [mul_mul_mul_comm e,← pow_two e,he,one_mul] at ht
  have hv := along_rev a b y
  rw [F.ab,← hd] at hv
  have hu := coord_dot a b x y
  rw [F.ab,← hc,← ht] at hu
  have hw := along_eq a x y
  rw [F.ax,F.xy] at hw
  have hh := along_eq a b y
  rw [F.ab,F.by'] at hh
  rw [cos_add]
  apply mul_left_cancel₀ (sq_pos_of_pos T.pos).ne'
  linarith only [hu,congrArg (fun v => D^2*v) hw,congrArg (fun v => D^2*v) hh,
    congrArg (fun v => D^2*v) hv,congrArg (fun v => D^2*cos (bend a b x)*v) hv]

end FanEdge

lemma half_angle_lb {x y : ℝ} (hc : 0 ≤ cos ((x+y)/2)) :
    (2*cos ((x+y)/2)-1)^2 ≤ 3 - 2*cos x - 2*cos y + 2*cos (x+y) := by
  have h : cos (x+y) = 2*cos ((x+y)/2)^2-1 := by
    rw [← cos_two_mul,show 2*((x+y)/2)=x+y by ring]
  have he := cos_add_cos x y
  linarith only [h,he,mul_le_mul_of_nonneg_left (cos_le_one ((x-y)/2)) hc]
end

-- WheelRatio
section
namespace Spoke
variable (P : Spoke X C D s a b c)
include P

lemma length (Q : Spoke X C D s b a d) :
    dist c d^2 = D^2*(3 - 2*cos (opening C D a) - 2*cos (opening C D b) +
      2*cos (opening C D a + opening C D b)) := by
  rw [P.angle,Q.angle]
  exact (P.opposite Q).length P.toTop

lemma angle_ratio (Q : Spoke X C D s b a d) :
    2*D*cos ((opening C D a+opening C D b)/2) ≤ D+s := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ (opening C D a+opening C D b)/2 by linarith only [P.angle_pos,Q.angle_pos])
    (show π/2 ≤ π by linarith only [pi_pos]) (by linarith only [P.narrow,Q.narrow,pi_pos])
  rw [cos_pi_div_two] at hc
  have hh := mul_le_mul_of_nonneg_left (half_angle_lb hc) (sq_nonneg D)
  rw [← P.length Q,← mul_pow] at hh
  have hl : D*(2*cos ((opening C D a+opening C D b)/2)-1) ≤ s := by
    nlinarith only [hh,sq_cap (P.diagonal Q),P.positive]
  linarith only [hl]

end Spoke

lemma cos_lower {u v : ℝ} (hu : 0 ≤ u) (ht : u ≤ v) (hv : v ≤ 1) :
    2*(1-v^2/8)^2-1 ≤ cos u := by
  have hv' := hu.trans ht
  have hsq := (sq_le_sq₀ hu hv').mpr ht
  have hh : 1-v^2/8 ≤ cos (u/2) := by
    linarith only [hsq,Real.one_sub_sq_div_two_le_cos (x:=u/2)]
  have hp : 0 ≤ 1-v^2/8 := by linarith only [(sq_le_sq₀ hv' zero_le_one).mpr hv]
  have he := (sq_le_sq₀ hp (hp.trans hh)).mpr hh
  have h := cos_two_mul (u/2)
  rw [show 2*(u/2)=u by ring] at h
  linarith only [h,he]

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma ratio_at (ha : a ∈ C) (hb : b ∈ C) (hab : dist a b = D) :
    2*D*cos ((opening C D a+opening C D b)/2) ≤ D+s := by
  obtain ⟨c,hc,hn,hac⟩ := G.next ha b
  have P : Spoke X C D s a b c := ⟨G,ha,hb,hc,hn.symm,hab,hac⟩
  obtain ⟨d,Q⟩ := P.advance
  exact P.angle_ratio Q

lemma small_pair :
    ∃ a ∈ C, ∃ b ∈ C, dist a b = D ∧ (opening C D a+opening C D b)/2 ≤ π/C.card := by
  obtain ⟨x,hx,_⟩ := G.odd (fun _ => false)
  obtain ⟨p,A,_⟩ := G.held_core.walk G.two_vertices hx
  have hn : 0 < C.card := by have := G.seven;omega
  have hp : 0 < (C.card:ℝ) := by exact_mod_cast hn
  have hs := G.angle_sum
  rw [A.sum_function] at hs
  have ht : (∑ i ∈ range C.card, opening C D (p (i+C.card/2))) = π :=
    (roll (fun i => opening C D (p i)) (fun i => by rw [A.period i]) _).trans hs
  by_contra! h
  have hh : ∑ _i ∈ range C.card, 2*(π/C.card) <
      ∑ i ∈ range C.card, (opening C D (p i)+opening C D (p (i+C.card/2))) := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hn.ne')
    intro i _
    linarith only [h _ (A.mem _) _ (A.mem _) (G.step_D A i)]
  rw [sum_add_distrib,hs,ht,sum_const,card_range,nsmul_eq_mul,mul_left_comm, mul_div_cancel₀ _ hp.ne'] at hh
  linarith only [hh]

lemma ratio : 2*D*cos (π/C.card) ≤ D+s := by
  obtain ⟨a,ha,b,hb,hab,h⟩ := G.small_pair
  have hn : 1 ≤ (C.card:ℝ) := by exact_mod_cast (show 1 ≤ C.card by have := G.seven;omega)
  have hi := Real.cos_le_cos_of_nonneg_of_le_pi
    (by linarith only [(G.angle_bound ha).1,(G.angle_bound hb).1])
    (div_le_self pi_nonneg hn) h
  exact (mul_le_mul_of_nonneg_left hi (by have := G.pos; positivity)).trans (G.ratio_at ha hb hab)

lemma short_turn {m : ℕ} (hm : m ≤ C.card) (h : 3.1416 ≤ r*m) (hr : 0 < r) :
    π/C.card ≤ r := by
  have hp : 0 < (C.card:ℝ) := by exact_mod_cast (show 0 < C.card by have := G.seven;omega)
  apply (div_le_iff₀ hp).mpr
  have hπ : π < 3.1416 := by linarith only [Real.pi_lt_d20]
  exact hπ.le.trans (h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hr.le))

lemma ratio_lower {m : ℕ} (hm : m ≤ C.card) (h : 3.1416 ≤ r*m) (hr : 0 < r) (hr' : r ≤ 1) :
    2*D*(2*(1-r^2/8)^2-1) ≤ D+s :=
  (mul_le_mul_of_nonneg_left (cos_lower (by positivity) (G.short_turn hm h hr) hr')
    (by have := G.pos;positivity)).trans G.ratio

lemma four_fifths : 4*D < 5*s := by
  have hh := G.ratio_lower (r:=449/1000) G.seven (by norm_num) (by norm_num) (by norm_num)
  linarith only [hh,G.pos]

lemma three_fifths (H : Third X D s t) : 3*D < 5*t :=
  by linarith only [G.third_lower H,G.four_fifths]

end Wheel
end
end

-- Radial
section
/-- The two perpendicular distances to a common chord, with d the chord length. -/
structure Radial (D s r d p q : ℝ) : Prop where
  pos : 0 < D
  large : 4*D < 5*s
  gap : s < D
  high : 2*s-D ≤ r
  less : r ≤ s
  chord : d^2 ≤ (2*s-D)^2
  hp : 0 ≤ p
  hq : 0 ≤ q
  outer : p^2 = D^2-d^2/4
  inner : q^2 = r^2-d^2/4

variable {D s r d p q k h l w v U : ℝ}

namespace Radial
variable (H : Radial D s r d p q)
include H

lemma mid : 0 < s := by linarith only [H.large,H.pos]
lemma low : 3*D < 5*(2*s-D) := by linarith only [H.large]
lemma low_pos : 0 < 2*s-D := by linarith only [H.low,H.pos]
lemma rp : 0 < r := H.low_pos.trans_le H.high

lemma root : 4*D < 5*p ∧ 4*r < 5*q := by
  have hp := H.hp
  have hq := H.hq
  have hd := H.pos
  have hr := H.rp
  have hl := H.chord.trans ((sq_le_sq₀ H.low_pos.le hr.le).mpr H.high)
  have hh := (sq_lt_sq₀ hr.le hd.le).mpr (H.less.trans_lt H.gap)
  constructor
  · exact (sq_lt_sq₀ (by positivity) (by positivity)).mp (by
      linarith only [hl,H.outer,hh,sq_pos_of_pos hd])
  exact (sq_lt_sq₀ (by positivity) (by positivity)).mp
    (by linarith only [hl,H.inner,sq_pos_of_pos hr])

lemma positive : 0 < p := by linarith only [H.root.1,H.pos]

lemma diff : 0 < p-q := sub_pos.mpr ((sq_lt_sq₀ H.hq H.hp).mp (by
  linarith only [H.outer,H.inner,(sq_lt_sq₀ H.rp.le H.pos.le).mpr (H.less.trans_lt H.gap)]))

lemma short : 4*(p-q) < 5*(D-r) := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ p+q from add_nonneg H.hp H.hq)
  have hh : 4*(D+r) < 5*(p+q) := by linarith only [H.root.1,H.root.2]
  linarith only [H.outer,H.inner,mul_lt_mul_of_pos_right hh (sub_pos.mpr (H.less.trans_lt H.gap))]

lemma shorter : 2*(p-q) < D := by linarith only [H.short,H.high,H.large]

lemma length_bound : (p-q)*D < (2*s-D)^2 + (D^2-s^2)/2 := by
  have hh : 2*(p-q) < 5*(D-s) := by linarith only [H.short,H.high]
  linarith only [mul_lt_mul_of_pos_right hh H.pos,mul_pos (sub_pos.mpr H.large) H.pos,
    sq_nonneg (5*s-4*D),sq_pos_of_pos H.pos]

lemma lower_product : 2*D*s-3*d^2/4 ≤ p*(p+q) := by
  have h₁ : 0 ≤ D*(2*s-D)-d^2/2 := by
    linarith only [H.chord,mul_nonneg H.low_pos.le (show 0 ≤ D-(2*s-D) by linarith only [H.gap]),
      sq_nonneg (2*s-D)]
  have h₃ : (D*(2*s-D)-d^2/2)^2 ≤ (p*q)^2 := by
    rw [mul_pow,H.outer,H.inner]
    have hh : 0 ≤ 4*D*(2*s-D)-D^2-(2*s-D)^2-3*d^2/4 := by
      linarith only [H.chord,mul_nonneg (sub_nonneg.mpr H.low.le) H.pos.le,
        mul_nonneg H.low_pos.le (show 0 ≤ D-(2*s-D) by linarith only [H.gap]),
        mul_nonneg (sub_nonneg.mpr H.low.le) (show 0 ≤ D-(2*s-D) by linarith only [H.gap]),
        sq_nonneg D]
    linarith only [mul_nonneg hh (sq_nonneg d),
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ H.low_pos.le H.rp.le).mpr H.high)
        (show 0 ≤ D^2-d^2/4 by rw [← H.outer];positivity)]
  have hl := (sq_le_sq₀ h₁ (mul_nonneg H.hp H.hq)).mp h₃
  linarith only [hl,H.outer]

end Radial
end

section
variable {D s r d p q k h l w v U : ℝ}
-- RadialBound
section
namespace Radial
variable (H : Radial D s r d p q)
include H

lemma hi_deficit (hk : k*p = p-q) :
    k*(D^2-(s^2-(2*s-D)^2)/2-d^2/2) < D^2-s^2 := by
  have hA := (sq_lt_sq₀ H.mid.le H.pos.le).mpr H.gap
  have hu : k * (p*(p+q)) ≤ 4*s*(D-s) := by
    rw [← mul_assoc,hk]
    linarith only [H.outer,H.inner,(sq_le_sq₀ H.low_pos.le H.rp.le).mpr H.high]
  have hh : 0 ≤ D^2-(s^2-(2*s-D)^2)/2-d^2/2 := by
    linarith only [H.chord,hA,sq_nonneg D]
  have hv : (D-s)*(3*s-2*D) > 0 := mul_pos (sub_pos.mpr H.gap) (by linarith only [H.large,H.pos])
  have he : 0 < (D-s)*s*((D-s)*(3*s-2*D)) :=
    mul_pos (mul_pos (sub_pos.mpr H.gap) H.mid) hv
  apply lt_of_mul_lt_mul_left _ (mul_nonneg H.hp (add_nonneg H.hp H.hq))
  linarith only [mul_le_mul_of_nonneg_right hu hh,
    mul_le_mul_of_nonneg_right H.lower_product (sub_nonneg.mpr hA.le),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr H.gap.le)
      (show 0 ≤ 5*s-3*D by linarith only [H.large,H.pos])) (sq_nonneg d),he]

lemma inner_bound (hk : k*p = p-q) (h : w^2 ≤ (2*s-D)^2)
    (hv : w^2+(D^2-s^2)/2 ≤ U) : (p-q)^2+w^2-k*U < r^2 := by
  have hp := H.positive
  have hq := H.hq
  have hh := pos_of_mul_pos_left (hk.trans_gt H.diff) hp.le
  have hu : k ≤ 1 := le_of_mul_le_mul_right (by rw [hk,one_mul];linarith only [hq]) hp
  have hd : p ≤ D := (sq_le_sq₀ H.hp H.pos.le).mp (by linarith only [H.outer,sq_nonneg d])
  have hi : p*(p-q) < (2*s-D)^2+(D^2-s^2)/2 :=
    (mul_le_mul_of_nonneg_right hd H.diff.le).trans_lt (by rw [mul_comm];exact H.length_bound)
  linarith only [mul_lt_mul_of_pos_left hi hh,congrArg (fun a => a*(p-q)) hk,
    mul_le_mul_of_nonneg_left hv hh.le,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu),
    (sq_le_sq₀ H.low_pos.le H.rp.le).mpr H.high]

lemma outer_bound (hk : k*p = p-q) (h : w^2 ≤ s^2)
    (hv : w^2+D^2-(s^2+(2*s-D)^2)/2 ≤ U) :
    (p-q)^2+w^2-k*U < r^2 := by
  have hp := H.positive
  have hh := pos_of_mul_pos_left (hk.trans_gt H.diff) hp.le
  have hu : k ≤ 1 := le_of_mul_le_mul_right (by rw [hk,one_mul];linarith only [H.hq]) hp
  linarith only [H.hi_deficit hk,congrArg (fun a => p*a) hk,
    congrArg (fun a => k*a) H.outer,H.inner,H.outer,mul_le_mul_of_nonneg_left hv hh.le,
    mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu)]

end Radial
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
-- Nested
section
structure Nested (X C : Finset Pt) (D s r : ℝ) (a b c z : Pt) : Prop
    extends Spoke X C D s a b c where
  zb : dist z b = r
  zc : dist z c = r
  metric : ∃ p q k : ℝ, Radial D s r (dist b c) p q ∧
    k*p=p-q ∧ z = blend a (blend b c (1/2)) k ∧ dist a z=p-q ∧
    ∀ y, 2*along a z y = k*(along a b y + along a c y)

lemma Spoke.width_lt (P : Spoke X C D s a b c) : dist b c < 2*s-D :=
  P.adjacent_third (P.pin P.hb) (P.pin P.hc) P.xa P.ab P.ac

lemma mid_flip (b c : Pt) : blend c b (1/2) = blend b c (1/2) := by
  unfold blend; congr 1 <;> ring

lemma Spoke.nested (P : Spoke X C D s a b c) (hr : 2*s-D ≤ r) (hl : r ≤ s) :
    ∃ z, Nested X C D s r a b c z := by
  let p := dist a (blend b c (1/2))
  let q := Real.sqrt (r^2-dist b c^2/4)
  have he : p^2 = D^2-dist b c^2/4 := midpoint_sq P.ab P.ac
  have hf : q^2 = r^2-dist b c^2/4 :=
    Real.sq_sqrt (by linarith only [sq_cap (P.width_lt.le.trans hr),sq_nonneg r])
  have H : Radial D s r (dist b c) p q := ⟨P.pos,P.four_fifths,P.gap,hr,hl,
    sq_cap P.width_lt.le,dist_nonneg,Real.sqrt_nonneg _,he,hf⟩
  let k := (p-q)/p
  have hk : 0 ≤ k := (div_pos H.diff H.positive).le
  have hu : k*p=p-q := div_mul_cancel₀ _ H.positive.ne'
  have h₁ : (1-k)*p = q := by linarith only [hu]
  have h₂ : (1-k)^2*p^2+dist b c^2/4 = r^2 := by
    rw [← mul_pow,h₁,hf];ring
  let z := blend a (blend b c (1/2)) k
  have hz : dist a z = k*p := blend_length _ _ hk
  refine ⟨z,P,(sq_eq_sq₀ dist_nonneg H.rp.le).mp ((inset_metric P.ab P.ac k).trans h₂),
    (sq_eq_sq₀ dist_nonneg H.rp.le).mp ?_,p,q,k,H,hu,rfl,hz.trans hu,?_⟩
  · have ht := inset_metric P.ac P.ab k
    rw [mid_flip b c,dist_comm c b] at ht
    exact ht.trans h₂
  intro y
  simp only [z,along,inner_pt,PiLp.sub_apply,blend,mkPt_zero,mkPt_one]
  ring

lemma Spoke.mixed (P : Spoke X C D s a b c) (hy : y ∈ active X D)
    (hl : 2*s-D ≤ dist a y) (hu : dist a y ≤ s) :
    dist b y^2 + dist c y^2 ≤ s^2 + (2*s-D)^2 := by
  have hb : dist b y ≤ s := P.cap _ P.xb _ (active_sub hy) (fun h =>
    hl.not_gt (P.adjacent_third (P.pin P.ha) hy P.xb ((dist_comm _ _).trans P.ab) h))
  have hc : dist c y ≤ s := P.cap _ P.xc _ (active_sub hy) (fun h =>
    hl.not_gt (P.adjacent_third (P.pin P.ha) hy P.xc ((dist_comm _ _).trans P.ac) h))
  have hn : a ≠ y := dist_pos.mp (P.width_lt.trans_le hl |>.trans' (dist_pos.mpr P.ne))
  obtain ⟨p,hp,q,hq,E⟩ := P.long (P.pin P.ha) hy hn (hu.trans_lt P.gap) hl
  have he := P.adjacent_third (P.pin hp) hy E.hb ((dist_comm _ _).trans E.ab) E.by'
  rcases P.cases hp ((dist_comm _ _).trans E.ax) with rfl|rfl
  · linarith only [sq_cap he.le,sq_cap hc]
  linarith only [sq_cap he.le,sq_cap hb]

namespace Nested
variable (F : Nested X C D s r a b c z)
include F

lemma rev : Nested X C D s r a c b z := by
  obtain ⟨v,w,k,H,hk,hz,hl,he⟩ := F.metric
  refine ⟨F.toSpoke.rev,F.zc,F.zb,v,w,k,by rwa [dist_comm],hk,by rwa [mid_flip b c],hl,?_⟩
  intro y
  rw [he,add_comm]

lemma range : 2*s-D ≤ r ∧ r ≤ s := by
  obtain ⟨_,_,_,H,_⟩ := F.metric
  exact ⟨H.high,H.less⟩

lemma positive_r : 0 < r := by
  obtain ⟨_,_,_,H,_⟩ := F.metric
  exact H.rp

lemma below (hy : y ∈ active X D) (hay : dist a y ≤ s) : dist z y < r := by
  obtain ⟨p,q,k,H,hk,_,hl,he⟩ := F.metric
  by_cases h : a = y
  · rw [← h,dist_comm,hl]
    linarith only [H.shorter,H.high,H.low,H.pos]
  have h₁ := along_eq a b y
  have h₂ := along_eq a c y
  rw [F.ab] at h₁
  rw [F.ac] at h₂
  have hv : dist z y^2 = (p-q)^2+dist a y^2-k*(along a b y+along a c y) := by
    linarith only [along_eq a z y,congrArg (fun r => r^2) hl,he y]
  apply (sq_lt_sq₀ dist_nonneg H.rp.le).mp
  rw [hv]
  rcases le_total (2*s-D) (dist a y) with hh|hh
  · exact H.outer_bound hk (sq_cap hay) (by linarith only [h₁,h₂,F.mixed hy hh hay])
  apply H.inner_bound hk (sq_cap hh)
  by_cases hby : dist b y = D
  · have hcy : dist c y ≠ D := fun e =>
      F.no_four F.xa (active_sub hy) F.xb F.xc h F.ne F.ab F.ac
        ((dist_comm _ _).trans hby) ((dist_comm _ _).trans e)
    rw [hby] at h₁
    linarith only [h₁,h₂,sq_cap (F.cap _ F.xc _ (active_sub hy) hcy)]
  linarith only [h₁,h₂,sq_cap (F.cap _ F.xb _ (active_sub hy) hby),
    sq_cap (F.bound _ F.xc _ (active_sub hy))]

lemma disks : InDisks C r z := by
  intro y hy
  by_cases he : dist a y = D
  · rcases F.cases hy he with rfl | rfl
    · exact F.zb.le
    exact F.zc.le
  exact (F.below (F.pin hy) (F.cap _ F.xa _ (F.sub hy) he)).le

lemma eq_iff (hy : y ∈ C) : dist z y = r ↔ dist a y = D := by
  constructor
  · intro e
    by_contra hn
    exact (F.below (F.pin hy) (F.cap _ F.xa _ (F.sub hy) hn)).ne e
  intro he
  rcases F.cases hy he with rfl|rfl
  · exact F.zb
  exact F.zc

end Nested
end
end

-- Port
section
/-- The two ends of the radius-r arc centered at a. -/
structure Port (X C : Finset Pt) (D s r : ℝ) (a b c x y : Pt) : Prop
    extends Spoke X C D s a b c where
  left : ∃ u, Nested X C D s r b a u x
  right : ∃ v, Nested X C D s r c a v y

variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

lemma Spoke.port (P : Spoke X C D s a b c) (hr : 2*s-D ≤ r) (hl : r ≤ s) :
    ∃ x y, Port X C D s r a b c x y := by
  obtain ⟨u,U⟩ := P.advance
  obtain ⟨v,V⟩ := P.rev.advance
  obtain ⟨x,F⟩ := U.nested hr hl
  obtain ⟨y,G⟩ := V.nested hr hl
  exact ⟨x,y,P,⟨u,F⟩,v,G⟩

namespace Port
variable (H : Port X C D s r a b c x y)
include H

lemma rev : Port X C D s r a c b y x := ⟨H.toSpoke.rev,H.right,H.left⟩
lemma zone : 0 < r ∧ r ≤ s := by obtain ⟨_,F⟩ := H.left; exact ⟨F.positive_r,F.range.2⟩
lemma small : r < D := H.zone.2.trans_lt H.gap
lemma left_disks : InDisks C r x := by obtain ⟨_,F⟩ := H.left; exact F.disks
lemma ax : dist a x = r := by obtain ⟨_,F⟩ := H.left; exact (dist_comm _ _).trans F.zb
lemma ay : dist a y = r := H.rev.ax

lemma distinct : x ≠ y := by
  obtain ⟨u,F⟩ := H.left
  obtain ⟨v,J⟩ := H.right
  intro h
  have he : dist c u = D := (J.eq_iff F.hc).mp (h ▸ F.zc)
  exact H.no_four H.xb H.xc H.xa F.xc H.ne F.ne F.ab F.ac J.ab he

lemma ends (hz : InDisks C r z) (haz : dist a z = r) (hx : x ≠ z) (hy : y ≠ z) :
    ArcMix a x y z := by
  obtain ⟨u,F⟩ := H.left
  obtain ⟨v,J⟩ := H.right
  refine arc_mix H.zone.1 H.ax H.ay haz (H.disks H.small F.disks J.disks).le
    (H.disks H.small F.disks hz).le (H.disks H.small J.disks hz).le H.distinct hx hy
    ⟨u,F.ne.symm,?_,?_,?_⟩ ⟨v,J.ne.symm,?_,?_,?_⟩
  · rw [dist_comm u x,F.zc];exact J.disks.rev F.hc
  · rw [dist_comm u x,F.zc];exact hz.rev F.hc
  · rw [dist_comm,F.zc]
  · rw [dist_comm v y,J.zc];exact F.disks.rev J.hc
  · rw [dist_comm v y,J.zc];exact hz.rev J.hc
  · rw [dist_comm,J.zc]

lemma only_end (hz : InDisks C r z) (haz : dist a z = r) (hu : u ∈ C)
    (hne : a ≠ u) (hzu : dist z u = r) : x = z ∨ y = z := by
  by_contra! hn
  exact (ArcMix.strict (H.ends hz haz hn.1 hn.2) H.ax H.ay haz hne (H.left_disks _ hu)
    (H.rev.left_disks _ hu) le_rfl).ne hzu

end Port

lemma Wheel.twice (G : Wheel X C D s) (hr : 2*s-D ≤ r) (hl : r ≤ s) (hz : InDisks C r z)
    (ha : a ∈ C) (hu : u ∈ C) (hne : a ≠ u) (hza : dist z a = r) (hzu : dist z u = r) :
    ∃ b, Nested X C D s r b a u z := by
  obtain ⟨b,c,P⟩ := G.spoke ha
  obtain ⟨x,y,H⟩ := P.port hr hl
  have pick {b c x y : Pt} (K : Port X C D s r a b c x y) (hx : x = z) :
      ∃ b, Nested X C D s r b a u z := by
    obtain ⟨v,F⟩ := K.left
    subst x
    have hv := (F.cases hu ((F.eq_iff hu).mp hzu)).resolve_left hne.symm
    exact ⟨b,hv.symm ▸ F⟩
  exact (H.only_end hz ((dist_comm _ _).trans hza) hu hne hzu).elim (pick H) (pick H.rev)

lemma Wheel.two_max (G : Wheel X C D s) (hr : 2*s-D ≤ r) (hl : r ≤ s) (hz : InDisks C r z) :
    (shell C z r).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,u,hu,v,hv,hn,hn',hn''⟩ := choose_three h
  obtain ⟨_,F⟩ := G.twice hr hl hz (shell_sub ha) (shell_sub hu) hn
    (mem_shell.mp ha).2 (mem_shell.mp hu).2
  exact (F.cases (shell_sub hv) ((F.eq_iff (shell_sub hv)).mp (mem_shell.mp hv).2)).elim
    hn'.symm hn''.symm

lemma Wheel.unused_two (G : Wheel X C D s) (H : Third X D s t)
    (hx : x ∈ unused X D s) : (shell C x t).card ≤ 2 :=
  G.two_max (G.third_lower H).le H.lt.le (G.third_inside H hx)
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
-- EqualRadii
section
lemma equal_offset {w : ℝ} (hD : 0 < D) (hs : 4*D < 5*s) (hh : s < D)
    (hr : 2*s-D ≤ r) (hl : r ≤ s) (hd : w^2 ≤ r^2) (hp : 0 < l) (hu : l ≤ s)
    (he : (D^2-r^2+l^2)^2 = (4*D^2-w^2)*l^2) :
    15*l < 8*D ∧ D*l < (2*s-D)^2+(D^2-s^2)/2 := by
  have h₀ : 3*D < 5*r := by linarith only [hr,hs]
  have hr' : 0 < r := by linarith only [h₀,hD]
  have h₁ := (sq_lt_sq₀ hr'.le hD.le).mpr (hl.trans_lt hh)
  have h₂ : (6*D^2-r^2)^2 ≤ (3*D)^2*(4*D^2-w^2) := by
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg D),
      mul_le_mul_of_nonneg_right h₁.le (sq_nonneg r),mul_nonneg (sq_nonneg r) (sq_nonneg D)]
  have h₃ : (6*D^2-r^2)*l ≤ 3*D*(D^2-r^2+l^2) := by
    have hh : 0 ≤ (6*D^2-r^2)*l :=
      mul_nonneg (by linarith only [h₁,sq_nonneg D]) hp.le
    apply (sq_le_sq₀ hh (mul_nonneg (by positivity) (by linarith only [h₁,sq_nonneg l]))).mp
    rw [mul_pow,mul_pow (3*D),he,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg l)
  have ht : 8*D > 15*l := by
    have hw : 2*r^2 ≤ 3*(D-l)^2 := by
      apply le_of_mul_le_mul_left _ hD
      linarith only [h₃,mul_le_mul_of_nonneg_right (hu.trans hh.le) (sq_nonneg r)]
    by_contra! h
    have hm : 0 ≤ 15*(D-l) := by linarith only [hu,hh]
    have hq := (sq_le_sq₀ hm (show 0 ≤ 7*D by positivity)).mpr
      (show 15*(D-l) ≤ 7*D by linarith only [h])
    linarith only [hw,hq,(sq_lt_sq₀ (by positivity) (by positivity)).mpr h₀,sq_pos_of_pos hD]
  refine ⟨ht,?_⟩
  linarith only [mul_lt_mul_of_pos_left ht hD,sq_nonneg (5*s-4*D),
    mul_lt_mul_of_pos_left hs hD,sq_pos_of_pos hD]

lemma equal_projection (hbc : b ≠ c) (haz : a ≠ z)
    (hab : dist a b = D) (hac : dist a c = D)
    (hzb : dist z b = r) (hzc : dist z c = r) (y : Pt) :
    (D^2-r^2+dist a z^2)*along a z y = dist a z^2*(along a b y+along a c y) := by
  have h₁ := along_eq a z b
  have h₂ := along_eq a z c
  rw [hab,hzb] at h₁
  rw [hac,hzc] at h₂
  have h₃ := coords a z b
  have h₄ := coords a z c
  rw [hab] at h₃
  rw [hac] at h₄
  have he : along a z b = along a z c := by linarith only [h₁,h₂]
  rw [he] at h₃
  have ht := (sq_eq_sq_iff_eq_or_eq_neg.mp
    (show turn a z b^2 = turn a z c^2 by linarith only [h₃,h₄])).resolve_left
      (fun h => hbc (coord_inj haz he h))
  have hu := coord_dot a z b y
  rw [ht] at hu
  linarith only [hu,coord_dot a z c y,congrArg (fun u => u*along a z y) h₁,
    congrArg (fun u => u*along a z y) h₂]
end

-- EqualBound
section
namespace Wheel
variable (G : Wheel X C D s)
include G

lemma equidistant (ha : a ∈ X) (hb : b ∈ active X D) (hc : c ∈ active X D)
    (hab : dist a b = D) (hac : dist a c = D) (hbc : b ≠ c)
    (hy : y ∈ X) (haz : dist a z ≤ s) (hzb : dist z b = r) (hzc : dist z c = r)
    (hr : 2*s-D ≤ r) (hl : r ≤ s) (ht : 2*s-D ≤ t) (hay : dist a y ≤ t) :
    dist z y < t := by
  have h₀ := G.adjacent_third hb hc ha hab hac
  have ht' := (dist_nonneg.trans_lt h₀).trans_le ht
  have hh : a ≠ z := by
    rintro rfl
    linarith only [hab,hzb,hl,G.gap]
  have hp := dist_pos.mpr hh
  have hr' := (dist_nonneg.trans_lt h₀).trans_le hr
  have hd := corner_sq hbc hh hab hac hzb hzc
  have hm : (D^2-r^2+dist a z^2)^2 = (4*D^2-dist b c^2)*dist a z^2 := by
    linarith only [hd]
  have hv := equal_offset G.pos G.four_fifths G.gap hr hl (sq_cap (h₀.le.trans hr)) hp haz hm
  have hgap := (sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap
  have hq : D*dist a z < t^2+(D^2-s^2)/2 :=
    hv.2.trans_le (by linarith only [sq_cap (show dist b c ≤ 2*s-D from h₀.le),
      (sq_le_sq₀ (dist_nonneg.trans h₀.le) ht'.le).mpr ht])
  by_cases he : a = y
  · rw [← he,dist_comm]
    linarith only [ht,G.four_fifths,G.pos,hv.1]
  have h₁ := along_eq a b y
  have h₂ := along_eq a c y
  rw [hab] at h₁
  rw [hac] at h₂
  have hu : dist a y^2 + (D^2-s^2)/2 ≤ along a b y + along a c y := by
    by_cases hby : dist b y = D
    · have hcy : dist c y ≠ D := fun e =>
        G.no_four ha hy (active_sub hb) (active_sub hc) he hbc hab hac
          ((dist_comm _ _).trans hby) ((dist_comm _ _).trans e)
      rw [hby] at h₁
      linarith only [h₁,h₂,sq_cap (G.cap _ (active_sub hc) _ hy hcy)]
    linarith only [h₁,h₂,sq_cap (G.cap _ (active_sub hb) _ hy hby),
      sq_cap (G.bound _ (active_sub hc) _ hy)]
  have h₃ := equal_projection hbc hh hab hac hzb hzc y
  have hl' : D^2-r^2+dist a z^2 ≤ 2*D*dist a z := by
    have hk := (sq_le_sq₀ (sub_nonneg.mpr (haz.trans G.gap.le)) hr'.le).mpr
      (show D-dist a z ≤ r by linarith only [dist_triangle a z b,hab,hzb])
    linarith only [hk]
  have h₄ : 0 ≤ along a z y := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < D^2-r^2+dist a z^2 by
      linarith only [(sq_lt_sq₀ hr'.le G.pos.le).mpr (hl.trans_lt G.gap),sq_nonneg (dist a z)])
    rw [h₃]
    exact mul_nonneg (sq_nonneg _) (by linarith only [hu,hgap,sq_nonneg (dist a y)])
  have h₅ : dist a z*(dist a y^2+(D^2-s^2)/2) ≤ 2*D*along a z y := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₃,mul_le_mul_of_nonneg_left hu (sq_nonneg (dist a z)),
      mul_le_mul_of_nonneg_right hl' h₄]
  apply (sq_lt_sq₀ dist_nonneg ht'.le).mp
  apply lt_of_mul_lt_mul_left _ G.pos.le
  linarith only [h₅,congrArg (fun v => D*v) (along_eq a z y),
    mul_lt_mul_of_pos_left hq hp,
    mul_le_mul_of_nonneg_left (sq_cap hay) (sub_nonneg.mpr (haz.trans G.gap.le))]

end Wheel

lemma Inset.inward (F : Inset X C D s s a b c z) (H : Third X D s t)
    (hy : y ∈ active X D) (hay : dist a y ≤ t) : dist z y < t :=
  F.equidistant F.xa (F.pin F.hb) (F.pin F.hc) F.ab F.ac F.ne (active_sub hy) (F.disks.rev F.ha)
    F.zb F.zc (by linarith only [F.gap]) le_rfl (F.third_lower H).le hay
end

-- ArcRise
section
lemma turn_linear (a z : Pt) (h : u-a = r • (x-a) + l • (y-a)) :
    turn a z u = r*turn a z x + l*turn a z y := by
  unfold turn
  rw [h]
  simp only [det2,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma ArcMix.direction (H : ArcMix a x y z) (u : Pt) :
    turn a z x * turn a z u ≤ 0 ∨ turn a z y * turn a z u ≤ 0 := by
  obtain ⟨α,β,hα,hβ,_,he⟩ := H
  have ht := turn_linear a z he
  rw [turn_last] at ht
  by_contra! h
  linarith only [congrArg (fun v => v*turn a z u) ht,mul_pos hα h.1,mul_pos hβ h.2]

lemma rise (_hs : 0 < s) (haz : dist a z = s) (hax : dist a x = s) (hzu : dist z u ≤ s)
    (hne : a ≠ u) (hn : z ≠ x) (ht : turn a z x * turn a z u ≤ 0) :
    dist z u < dist x u := by
  have h₁ := strict_along (hzu.trans_eq haz.symm) hne
  have h₂ := strict_along_right (hax.trans haz.symm).le hn
  have h₃ := coord_dot a z x u
  have hh : along a x u < along a z u := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (dist a z))
    linarith only [h₃,ht,mul_lt_mul_of_pos_right h₂ h₁]
  have hx := along_eq a x u
  have hz := along_eq a z u
  rw [haz] at hz
  rw [hax] at hx
  exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [hh,hx,hz])

lemma ArcMix.in_disks (H : ArcMix a x y z) (hx : InDisks C s x) (hy : InDisks C s y)
    (hax : dist a x = s) (hay : dist a y = s) (haz : dist a z = s) : InDisks C s z := by
  intro u hu
  by_cases h : a = u
  · rw [← h,dist_comm,haz]
  exact (H.strict hax hay haz h (hx _ hu) (hy _ hu) le_rfl).le

def toward (a x y : Pt) (l : ℝ) := (1-l) • (x-a) + l • (y-a)

lemma toward_pos (hs : 0 < s) (hax : dist a x = s) (hay : dist a y = s)
    (hxy : dist x y ≤ s) (hl : l ∈ Set.Icc (0:ℝ) 1) : 0 < ‖toward a x y l‖ := by
  have ht := along_eq a x y
  rw [hax,hay] at ht
  have hu : 0 < along a x y := by linarith only [ht,sq_cap hxy,sq_pos_of_pos hs]
  have he : 0 < inner ℝ (x-a) (toward a x y l) := by
    unfold toward
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    change 0 < (1-l)*along a x x + l*along a x y
    rw [along_last,hax]
    rcases lt_or_eq_of_le hl.1 with h|h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hl.2) (sq_nonneg _)) (mul_pos h hu)
    rw [← h];simpa using sq_pos_of_pos hs
  exact norm_pos_iff.mpr (by intro h; rw [h,inner_zero_right] at he;exact lt_irrefl _ he)

def arcPath (a x y : Pt) (s l : ℝ) : Pt :=
  a + (s / ‖toward a x y l‖) • toward a x y l

lemma arcPath_data (hs : 0 < s) (hax : dist a x = s) (hay : dist a y = s)
    (hxy : dist x y ≤ s) (hl : l ∈ Set.Icc (0:ℝ) 1) :
    dist a (arcPath a x y s l) = s ∧
    (arcPath a x y s l = x ∨ arcPath a x y s l = y ∨ ArcMix a x y (arcPath a x y s l)) := by
  have hn := toward_pos hs hax hay hxy hl
  have hk := div_pos hs hn
  have hx : ‖x-a‖ = s := by rw [← dist_eq_norm,dist_comm,hax]
  have hy : ‖y-a‖ = s := by rw [← dist_eq_norm,dist_comm,hay]
  constructor
  · rw [dist_comm,dist_eq_norm,arcPath,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hk,
      div_mul_cancel₀ _ hn.ne']
  rcases hl.1.eq_or_lt with h|h
  · left;rw [← h];simp [arcPath,toward,hx,hs.ne']
  rcases hl.2.eq_or_lt with h'|h'
  · right;left;rw [h'];simp [arcPath,toward,hy,hs.ne']
  by_cases he : x = y
  · left
    subst y
    simp [arcPath,toward,← add_smul,hx,hs.ne']
  have hu : ‖toward a x y l‖ < s := by
    have hh : ‖toward a x y l‖^2 =
        (1-l)*dist a x^2 + l*dist a y^2-l*(1-l)*dist x y^2 := by
      rw [← dist_zero_right]
      simp only [dist_sq_pt,toward,PiLp.zero_apply,PiLp.add_apply,PiLp.smul_apply,
        PiLp.sub_apply,smul_eq_mul]
      ring
    rw [hax,hay] at hh
    exact (sq_lt_sq₀ hn.le hs.le).mp (by
      linarith only [hh,mul_pos (mul_pos h (sub_pos.mpr h')) (sq_pos_of_pos (dist_pos.mpr he))])
  let k := s/‖toward a x y l‖
  refine Or.inr (Or.inr ⟨k*(1-l),k*l,mul_pos hk (sub_pos.mpr h'),mul_pos hk h,?_,?_⟩)
  · rw [← mul_add,sub_add_cancel,mul_one]
    exact (one_lt_div hn).mpr hu
  simp only [arcPath,add_sub_cancel_left,k,smul_add,toward,mul_smul]
end

-- ArcBetween
section
lemma arc_between (hs : 0 < s) (hax : dist a x = s) (haz : dist a z = s)
    (hxz : dist z x ≤ s) (hx : InDisks C s x) (hz : InDisks C s z)
    (hu : u ≠ a) (htu : dist z u = t) (ht : t ≤ s)
    (h₁ : dist z y ≤ dist z u) (h₂ : dist x u ≤ dist x y)
    (hd : turn a z x * turn a z u ≤ 0) :
    ∃ w : Pt, InDisks C s w ∧ dist a w = s ∧ t ≤ dist w u ∧ dist w y = dist w u := by
  let f := arcPath a z x s
  have hh : ContinuousOn f (Set.Icc 0 1) := by
    have hc : Continuous (toward a z x) := by unfold toward;fun_prop
    have he : ContinuousOn (fun l => s / ‖toward a z x l‖) (Set.Icc 0 1) :=
      continuousOn_const.div hc.norm.continuousOn (fun l hl => (toward_pos hs haz hax hxz hl).ne')
    exact continuousOn_const.add (he.smul hc.continuousOn)
  let g (l : ℝ) := dist (f l) y - dist (f l) u
  have hg : ContinuousOn g (Set.Icc 0 1) :=
    by
      simp only [g,dist_eq_norm]
      exact (hh.sub continuousOn_const).norm.sub (hh.sub continuousOn_const).norm
  have hf : 0 ∈ Set.Icc (g 0) (g 1) := by
    have h₃ : ‖z-a‖ = s := by rw [← dist_eq_norm,dist_comm,haz]
    have h₄ : ‖x-a‖ = s := by rw [← dist_eq_norm,dist_comm,hax]
    simp [g,f,arcPath,toward,h₃,h₄,hs.ne',sub_nonneg,h₁,h₂]
  obtain ⟨l,hl,he⟩ := intermediate_value_Icc zero_le_one hg hf
  obtain ⟨hw,hm⟩ := arcPath_data hs haz hax hxz hl
  refine ⟨_,?_,hw,?_,sub_eq_zero.mp he⟩
  · rcases hm with h|h|h
    · rw [h];exact hz
    · rw [h];exact hx
    exact h.in_disks hz hx haz hax hw
  have hh' : turn a z (arcPath a z x s l) * turn a z u ≤ 0 := by
    have hp := div_pos hs (toward_pos hs haz hax hxz hl)
    have he' : arcPath a z x s l - a = ((s/‖toward a z x l‖)*(1-l)) • (z-a) +
        ((s/‖toward a z x l‖)*l) • (x-a) := by
      simp only [arcPath,add_sub_cancel_left,toward,smul_add,mul_smul]
    rw [turn_linear a z he',turn_last,mul_zero,zero_add,mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp.le hl.1) hd
  by_cases hn : z = arcPath a z x s l
  · rw [← hn,htu]
  exact htu.ge.trans (rise hs haz hw (htu.trans_le ht) hu.symm hn hh').le
end

-- ThirdTarget
section
def solo (X C : Finset Pt) (D s : ℝ) :=
  rim X D s \ heavy (rim X D s) C s

lemma solo_sub : solo X C D s ⊆ rim X D s := sdiff_subset

lemma solo_one (hz : z ∈ solo X C D s) : (shell C z s).card ≤ 1 := by
  by_contra! h
  exact (mem_sdiff.mp hz).2 (mem_heavy.mpr ⟨solo_sub hz,h⟩)

lemma solo_only (hz : z ∈ solo X C D s) (ha : a ∈ C) (hu : u ∈ C)
    (hza : dist z a = s) (hzu : dist z u = s) : a = u :=
  card_le_one.mp (solo_one hz) _ (mem_shell.mpr ⟨ha,hza⟩) _ (mem_shell.mpr ⟨hu,hzu⟩)

lemma Inset.solo_ne (F : Inset X C D s s a b c x) (hz : z ∈ solo X C D s) : x ≠ z := by
  rintro rfl
  exact F.ne (solo_only hz F.hb F.hc F.zb F.zc)

namespace Spoke
variable (P : Spoke X C D s a b c)
include P

lemma wrong_turn (H : Third X D s t) (hz : z ∈ solo X C D s) (hza : dist z a = s)
    (hy : y ∈ active X D) (hzy : dist z y = t)
    (F : Inset X C D s s b a u x) (h : turn a z x*turn a z y ≤ 0)
    (hv : v ∈ C) (huv : dist u v = D) (hvy : dist v y = D) (hby : dist b y = s) : False := by
  have hxu := F.zc
  have huy : u ≠ y := by
    rintro rfl
    exact P.gap.ne (hby.symm.trans F.ac)
  have hva : v ≠ a := by
    rintro rfl
    exact P.no_triangle P.xb F.xc P.xa F.ac F.ab huv
  have hvb : v ≠ b := by
    rintro rfl
    exact P.gap.ne (hby.symm.trans hvy)
  have hva' : dist v a ≤ s := by
    apply P.cap _ (P.sub hv) _ P.xa
    intro he
    exact P.no_four F.xb F.xc P.xb (P.sub hv) F.ne hvb.symm
      P.ab ((dist_comm _ _).trans he) ((dist_comm _ _).trans F.ac) huv
  have hzr := rim_sub (solo_sub hz)
  have hzs := P.rest_disks hzr
  have hax := (dist_comm _ _).trans F.zb
  have hzu : dist z u ≤ t := H.cap_t (rest_sub hzr) F.xc
    (lt_of_le_of_ne (hzs _ F.hc) (fun he => F.ne (solo_only hz P.ha F.hc hza he)))
  obtain ⟨w,hw,hwa,hl,he⟩ := arc_between P.positive hax ((dist_comm _ _).trans hza)
    (P.disks P.gap hzs F.disks).le F.disks hzs (show y ≠ a by rintro rfl;exact H.lt.ne (hzy.symm.trans hza))
    hzy H.lt.le (hzu.trans_eq hzy.symm) ((P.all_disks P.gap F.disks _ hy).trans_eq hxu.symm) h
  have hh := P.equidistant (P.sub hv) (P.pin F.hc) hy ((dist_comm _ _).trans huv)
    hvy huy P.xa (hw.rev hv) he rfl ((P.third_lower H).le.trans hl) (P.all_disks P.gap hw _ hy)
    (by linarith only [P.gap]) hva'
  exact hh.ne ((dist_comm _ _).trans hwa)

lemma target_side (H : Third X D s t) (hz : z ∈ solo X C D s) (hza : dist z a = s)
    (hy : y ∈ active X D) (hzy : dist z y = t)
    (F : Inset X C D s s b a u x) (h : turn a z x*turn a z y ≤ 0) :
    dist b y = D ∨ dist c y = D := by
  by_cases he : dist b y = D
  · exact Or.inl he
  have hay : a ≠ y := by rintro rfl;exact H.lt.ne (hzy.symm.trans hza)
  have hxt : t < dist x y := hzy.symm.trans_lt (rise P.positive ((dist_comm _ _).trans hza)
    ((dist_comm _ _).trans F.zb) (hzy.trans_le H.lt.le) hay (F.solo_ne hz).symm h)
  have hby : dist b y = s := by
    apply H.next P.xb (active_sub hy) (P.cap _ P.xb _ (active_sub hy) he)
    exact lt_of_not_ge (fun h => (F.inward H hy h).asymm hxt)
  obtain ⟨p,hp,q,hq,J⟩ := P.at_second (P.pin P.hb) hy hby
  rcases F.cases hp ((dist_comm _ _).trans J.ax) with rfl|rfl
  · have hh := (P.cases hq J.ab).resolve_left J.xb.symm
    exact Or.inr (hh ▸ J.by')
  exact (P.wrong_turn H hz hza hy hzy F h hq J.ab J.by' hby).elim

lemma target (H : Third X D s t) (hz : z ∈ solo X C D s) (hza : dist z a = s)
    (hy : y ∈ active X D) (hzy : dist z y = t) : dist b y = D ∨ dist c y = D := by
  obtain ⟨x,w,E⟩ := P.wing P.close
  obtain ⟨u,F⟩ := E.left
  obtain ⟨v,J⟩ := E.right
  have Hx := E.ends (P.rest_disks (rim_sub (solo_sub hz))) ((dist_comm _ _).trans hza)
    (F.solo_ne hz) (J.solo_ne hz)
  rcases Hx.direction y with h|h
  · exact P.target_side H hz hza hy hzy F h
  exact (P.rev.target_side H hz hza hy hzy J h).symm

end Spoke
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
open Real
-- ContactAngle
section
lemma bend_same_ray (hab : a ≠ b) (hx : dist a x = s) (hy : dist a y = s)
    (h : 0 ≤ turn a b x * turn a b y) (he : bend a b x = bend a b y) : x = y := by
  apply eq_of_radii_on_side hab (hx.trans hy.symm) _ h
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  have hh := bend_cos a b x
  have hk := bend_cos a b y
  have hu := along_eq a b x
  have hv := along_eq a b y
  rw [he,hx] at hh
  rw [hy] at hk hv
  rw [hx] at hu
  linarith only [hh,hk,hu,hv]

lemma angle_distance (hab : a ≠ b) (h : 0 < turn a b x * turn a b y) :
    dist x y^2 = dist a x^2 + dist a y^2 -
      2*dist a x*dist a y*cos (bend a b y-bend a b x) := by
  have h₁ := bend_cos a b x
  have h₂ := bend_cos a b y
  obtain ⟨e,he,hx⟩ := dir_of_ne (left_ne_zero_of_mul h.ne')
  have hy : 0 < e*turn a b y := pos_of_mul_pos_right
    (show 0 < e*turn a b x*(e*turn a b y) by rw [mul_mul_mul_comm,← pow_two,he,one_mul];exact h) hx.le
  have ht := congrArg₂ (· * ·) (bend_signed he hx) (bend_signed he hy)
  rw [mul_mul_mul_comm e,← pow_two e,he,one_mul] at ht
  have hk := coord_dot a b x y
  rw [← h₁,← h₂,← ht] at hk
  apply mul_left_cancel₀ (sq_pos_of_pos (dist_pos.mpr hab)).ne'
  rw [cos_sub]
  linarith only [hk,congrArg (fun v => dist a b^2*v) (along_eq a x y)]

namespace Spoke
variable (P : Spoke X C D s a b c)
include P

lemma fan_side (he : e^2 = 1) (ht : 0 < e*turn a b c)
    (hy : y ∈ X) (hby : dist b y = D) (hy' : y ≠ a) : 0 < e*turn a b y :=
  (show FanEdge X D (dist c y) a b c y from
    ⟨P.xa,P.xb,P.xc,hy,P.ab,P.ac,hby,rfl,P.ne.symm,hy'⟩).sign P.toTop he ht

lemma rim_side (he : e^2 = 1) (ht : 0 < e*turn a b c)
    (hz : InDisks C r z) (haz : dist a z = r) (hr : r < D) :
    0 < e*turn a b z := by
  obtain ⟨u,Q⟩ := P.advance
  have hu := P.fan_side he ht Q.xc Q.ac Q.ne.symm
  have h₁ := along_eq a b u
  rw [P.ab,Q.ac] at h₁
  have h₂ := along_eq a z u
  rw [haz] at h₂
  have h₃ : 0 < along a b u := by
    linarith only [h₁,sq_pos_of_pos (dist_pos.mpr Q.ne)]
  have h₄ := strict_along_right (haz.trans_le (hr.le.trans_eq P.ab.symm))
    (show b ≠ z by intro h;rw [← h,P.ab] at haz;exact hr.ne' haz)
  have hh : 0 < turn a b z * turn a b u := by
    have hl : along a b u ≤ along a z u := by linarith only [h₁,h₂,sq_cap (hz _ Q.hc)]
    linarith only [coord_dot a b z u,mul_lt_mul_of_pos_right h₄ h₃,
      mul_le_mul_of_nonneg_left hl (sq_nonneg (dist a b))]
  exact pos_of_mul_pos_left (show 0 < e*turn a b z*(e*turn a b u) by
    rw [mul_mul_mul_comm,← pow_two,he,one_mul]; exact hh) hu.le

lemma rim_angle (hz : InDisks C s z) (haz : dist a z = s) : bend a b z < π/3 := by
  have hh := bend_cos a b z
  have hl := along_eq a b z
  rw [P.ab,haz] at hh hl
  by_contra! he
  have hc := cos_le_cos_of_nonneg_of_le_pi (by positivity) (bend_pi _ _ _) he
  rw [cos_pi_div_three] at hc
  linarith only [hh,hl,sq_cap (hz.rev P.hb),mul_lt_mul_of_pos_left P.gap P.pos,
    mul_le_mul_of_nonneg_right hc (mul_pos P.pos P.positive).le]

lemma fan_angle (hy : y ∈ X) (hby : dist b y = D) (hn : a ≠ y) :
    π/3 < bend a b y := by
  have hh := bend_cos a b y
  rw [P.ab] at hh
  have hl := along_eq a b y
  rw [P.ab,hby] at hl
  have hu := P.adjacent_short (P.pin P.ha) (mem_pin' P.xb hy hby) P.xb
    ((dist_comm _ _).trans P.ab) hby
  by_contra! he
  have hc := cos_le_cos_of_nonneg_of_le_pi (bend_pos0 _ _ _)
    (show π/3 ≤ π by linarith only [pi_pos]) he
  rw [cos_pi_div_three] at hc
  linarith only [hh,hl,mul_lt_mul_of_pos_right (hu.trans P.gap) (dist_pos.mpr hn),
    mul_le_mul_of_nonneg_right hc (mul_pos P.pos (dist_pos.mpr hn)).le]

end Spoke
end

-- Slot
section
namespace Spoke
variable (P : Spoke X C D s a b c)
include P

lemma linked_turn (hx : InDisks C s x) (hax : dist a x = s)
    (hy : y ∈ X) (hby : dist b y = D) (hne : a ≠ y) :
    0 < turn a b x * turn a b y := by
  obtain ⟨e,he,ht⟩ := dir_of_ne (P.held_core.general P.ha P.hb P.hc
    (ne_of_length P.ab P.pos) (ne_of_length P.ac P.pos) P.ne)
  have := mul_pos (P.rim_side he ht hx hax P.gap) (P.fan_side he ht hy hby hne.symm)
  rwa [mul_mul_mul_comm,← pow_two,he,one_mul] at this

lemma closer (hx : InDisks C s x) (hax : dist a x = s) (hz : InDisks C s z)
    (haz : dist a z = s) (hy : y ∈ X) (hby : dist b y = D) (hne : a ≠ y)
    (h : dist x y ≤ dist z y) : bend a b z ≤ bend a b x := by
  have h₁ := angle_distance (ne_of_length P.ab P.pos) (P.linked_turn hx hax hy hby hne)
  have h₂ := angle_distance (ne_of_length P.ab P.pos) (P.linked_turn hz haz hy hby hne)
  rw [hax] at h₁
  rw [haz] at h₂
  by_contra! he
  have hh := cos_lt_cos_of_nonneg_of_le_pi
    (sub_nonneg.mpr ((P.rim_angle hz haz).trans (P.fan_angle hy hby hne)).le)
    (sub_le_self (bend a b y) (bend_pos0 a b x) |>.trans (bend_pi a b y))
    (sub_lt_sub_left he (bend a b y))
  linarith only [h₁,h₂,(sq_le_sq₀ dist_nonneg dist_nonneg).mpr h,
    mul_lt_mul_of_pos_left hh (mul_pos P.positive (dist_pos.mpr hne))]

lemma same (hx : InDisks C s x) (hax : dist a x = s) (hz : InDisks C s z)
    (haz : dist a z = s) (h : bend a b x = bend a b z) : x = z := by
  obtain ⟨e,he,ht⟩ := dir_of_ne (P.held_core.general P.ha P.hb P.hc
    (ne_of_length P.ab P.pos) (ne_of_length P.ac P.pos) P.ne)
  have hh := mul_pos (P.rim_side he ht hx hax P.gap) (P.rim_side he ht hz haz P.gap)
  rw [mul_mul_mul_comm,← pow_two,he,one_mul] at hh
  exact bend_same_ray (ne_of_length P.ab P.pos) hax haz hh.le h

end Spoke

/-- Contacts of the single oriented diameter ab. -/
def slot (X : Finset Pt) (D s t : ℝ) (a b : Pt) : Finset (Pt × Pt) :=
  links (shell (rim X D s) a s) (shell X b D) t

@[simp] lemma mem_slot : (z,y) ∈ slot X D s t a b ↔
    (z ∈ rim X D s ∧ dist a z = s) ∧ (y ∈ X ∧ dist b y = D) ∧ dist z y = t := by
  simp [slot]

namespace Spoke
variable (P : Spoke X C D s a b c)
include P

lemma slot_cap (H : Third X D s t) (hw : (x,u) ∈ slot X D s t a b)
    (hy : y ∈ X) (hby : dist b y = D) (hne : a ≠ y) : dist x y ≤ t := by
  obtain ⟨⟨hx,hax⟩,⟨hu,hbu⟩,hxu⟩ := mem_slot.mp hw
  have hw := P.rest_limit (rim_sub hx) hy
  apply H.cap_t (rim_subset hx) hy
  apply lt_of_le_of_ne hw
  intro h
  have hy' : y ∈ C := P.center_sub (mem_linked.mpr ⟨mem_pin' P.xb hy hby,x,hx,(dist_comm _ _).trans h⟩)
  obtain ⟨p,F⟩ := P.double P.close (P.rest_disks (rim_sub hx)) P.ha hy' hne
    ((dist_comm _ _).trans hax) h
  have hp : p = b := by
    by_contra hn
    exact P.no_four F.xa P.xb P.xa hy hn hne F.ab F.ac ((dist_comm _ _).trans P.ab) hby
  subst p
  linarith only [P.short_gap H F.thin,dist_triangle b x u,hbu,hxu]

lemma slot_unique (H : Third X D s t) (hx : (x,u) ∈ slot X D s t a b)
    (hz : (z,y) ∈ slot X D s t a b) : x = z := by
  obtain ⟨⟨hx',hax⟩,⟨hu,hbu⟩,hxu⟩ := mem_slot.mp hx
  obtain ⟨⟨hz',haz⟩,⟨hy,hby⟩,hzy⟩ := mem_slot.mp hz
  have hau : a ≠ u := by rintro rfl;exact H.lt.ne (hxu.symm.trans ((dist_comm _ _).trans hax))
  have hay : a ≠ y := by rintro rfl;exact H.lt.ne (hzy.symm.trans ((dist_comm _ _).trans haz))
  have dx := P.rest_disks (rim_sub hx')
  have dz := P.rest_disks (rim_sub hz')
  exact P.same dx hax dz haz
    ((P.closer dz haz dx hax hu hbu hau ((P.slot_cap H hz hu hbu hau).trans_eq hxu.symm)).antisymm
      (P.closer dx hax dz haz hy hby hay ((P.slot_cap H hx hy hby hay).trans_eq hzy.symm)))

end Spoke
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
-- SlotCover
section
lemma Inset.second_of_third (F : Inset X C D s s a b c z) (H : Third X D s t)
    (hz : z ∈ rest X D) (hy : y ∈ active X D) (hzy : dist z y = t) : dist a y = s := by
  have hn : dist a y ≠ D := by
    intro h
    exact H.lt.ne (hzy.symm.trans ((F.eq_iff (F.empty hz hy h)).mpr h))
  exact H.next F.xa (active_sub hy) (F.cap _ F.xa _ (active_sub hy) hn)
    (lt_of_not_ge fun h => (F.inward H hy h).ne hzy)

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma slot_at (H : Third X D s t) (hz : z ∈ rim X D s) (hy : y ∈ active X D)
    (hzy : dist z y = t) : ∃ a ∈ C, ∃ b ∈ shell C a D, (z,y) ∈ slot X D s t a b := by
  by_cases h : z ∈ heavy (rim X D s) C s
  · obtain ⟨p,_,u,v,F⟩ := G.choice h
    obtain ⟨a,ha,b,hb,E⟩ := G.at_second (G.pin F.ha) hy
      (F.second_of_third H (rim_sub hz) hy hzy)
    exact ⟨a,ha,b,mem_shell.mpr ⟨hb,E.ab⟩,mem_slot.mpr ⟨⟨hz,(dist_comm _ _).trans
      ((F.eq_iff ha).mpr ((dist_comm _ _).trans E.ax))⟩,⟨E.hy,E.by'⟩,hzy⟩⟩
  obtain ⟨a,ha,haz⟩ := G.dry.contact hz
  obtain ⟨b,c,P⟩ := G.spoke (G.center_sub ha)
  rcases P.target H (mem_sdiff.mpr ⟨hz,h⟩) ((dist_comm _ _).trans haz) hy hzy with h|h
  · exact ⟨a,P.ha,b,mem_shell.mpr ⟨P.hb,P.ab⟩,
      mem_slot.mpr ⟨⟨hz,haz⟩,⟨active_sub hy,h⟩,hzy⟩⟩
  exact ⟨a,P.ha,c,mem_shell.mpr ⟨P.hc,P.ac⟩,
    mem_slot.mpr ⟨⟨hz,haz⟩,⟨active_sub hy,h⟩,hzy⟩⟩

lemma slot_cover (H : Third X D s t) :
    betweenCount (rim X D s) (active X D) t ≤
      ∑ a ∈ C, ∑ b ∈ shell C a D, (slot X D s t a b).card := by
  let f := fun a => (shell C a D).biUnion (slot X D s t a)
  have hc : links (rim X D s) (active X D) t ⊆ C.biUnion f := by
    rintro ⟨z,y⟩ h
    obtain ⟨hz,hy,he⟩ := mem_links.mp h
    obtain ⟨a,ha,b,hb,h'⟩ := G.slot_at H hz hy he
    exact mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr ⟨b,hb,h'⟩⟩
  rw [← links_card]
  exact (card_le_card hc).trans (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_biUnion_le)))

lemma slot_pair (H : Third X D s t) (ha : a ∈ C) (hb : b ∈ shell C a D)
    (h : 2 ≤ (slot X D s t a b).card) :
    ∃ z x y, x ≠ y ∧ (z,x) ∈ slot X D s t a b ∧ (z,y) ∈ slot X D s t a b := by
  obtain ⟨c,P⟩ := G.other ha (shell_sub hb) (mem_shell.mp hb).2
  obtain ⟨⟨z,x⟩,hx,⟨u,y⟩,hy,hn⟩ := one_lt_card.mp h
  obtain rfl := P.slot_unique H hx hy
  exact ⟨z,x,y,fun he => hn (by rw [he]),hx,hy⟩

lemma slot_two (H : Third X D s t) (ha : a ∈ C) (hb : b ∈ shell C a D) :
    (slot X D s t a b).card ≤ 2 := by
  by_contra! h
  obtain ⟨z,x,y,_,hx,_⟩ := G.slot_pair H ha hb (by omega)
  obtain ⟨c,P⟩ := G.other ha (shell_sub hb) (mem_shell.mp hb).2
  let A := shell (shell X b D) z t
  have he : (slot X D s t a b).card ≤ A.card := by
    apply relation_bound (fun p u => p = (z,u))
    · rintro ⟨v,w⟩ hw
      obtain rfl := P.slot_unique H hx hw
      obtain ⟨_,hv,hh⟩ := mem_slot.mp hw
      exact ⟨w,mem_shell.mpr ⟨mem_shell.mpr hv,hh⟩,rfl⟩
    intro _ _ _ _ _ _ he hf
    exact he.trans hf.symm
  have hn : b ≠ z := active_ne_rest (G.pin (shell_sub hb)) (rim_sub (mem_slot.mp hx).1.1)
  exact h.not_ge (he.trans (circles_bound hn (fun _ ha => (mem_shell.mp (shell_sub ha)).2)
    (fun _ ha => (mem_shell.mp ha).2)))

end Wheel
end

-- DoubleSlot
section
/-- An observer that attains both possible t-contacts in a neighboring fan. -/
structure Observer (X C : Finset Pt) (D s t : ℝ) (a b c z x : Pt) : Prop
    extends Spoke X C D s a b c where
  top₃ : Third X D s t
  hz : z ∈ rim X D s
  hx : x ∈ leaves X C D
  ax : dist a x = D
  zb : dist z b = s
  zc : dist z c = t
  zx : dist z x = t

namespace Spoke
variable (P : Spoke X C D s a b c)
include P

lemma last_contact (H : Third X D s t) (hx : (z,x) ∈ slot X D s t b a)
    (hy : (z,y) ∈ slot X D s t b a) (hn : x ≠ y) : x = c ∨ y = c := by
  by_contra! hh
  obtain ⟨q,Q⟩ := P.advance
  obtain ⟨⟨hz,_⟩,⟨hx',hax⟩,hzx⟩ := mem_slot.mp hx
  obtain ⟨_,⟨hy',hay⟩,hzy⟩ := mem_slot.mp hy
  have hzc := Q.slot_cap H hx P.xc P.ac P.ne
  have S : ({x,y,c} : Finset Pt) ⊆ X := by simp [insert_subset_iff,hx',hy',P.xc]
  have hf (w : Pt) (hw : w ∈ ({x,y,c} : Finset Pt)) : dist a w = D := by
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact hax
    · exact hay
    exact P.ac
  have htrans (w : Pt) (hw : w ∈ ({x,y,c} : Finset Pt)) : dist z w ≤ t := by
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact hzx.le
    · exact hzy.le
    exact hzc
  have hm : ({x,y,c} : Finset Pt).card ≤ 2 := by
    apply arc_bound P.pos a (fun _ hv _ hw => P.bound _ (S hv) _ (S hw)) hf
    intro v hv
    by_cases he : v = c
    · subst v
      obtain ⟨u,hua,huc,h⟩ := (P.supported_by P.hc P.ac).2
      exact ⟨u,hua,huc.le,fun _ hw => (h _ (S hw)).trans_eq huc.symm⟩
    have e : dist z v = t := by
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|hv
      · exact hzx
      · exact hzy
      exact (he hv).elim
    exact ⟨z,(active_ne_rest (P.pin P.ha) (rim_sub hz)).symm,e.trans_le (H.lt.trans H.gap).le,
      fun _ hw => (htrans _ hw).trans_eq e.symm⟩
  simp [hn,hh.1,hh.2] at hm

lemma observer_of (H : Third X D s t) (hx : (z,x) ∈ slot X D s t b a)
    (hc : (z,c) ∈ slot X D s t b a) (hn : x ≠ c) : Observer X C D s t a b c z x := by
  obtain ⟨⟨hz,hbz⟩,⟨hx,hax⟩,hzx⟩ := mem_slot.mp hx
  have hbx : x ≠ b := by rintro rfl;exact H.lt.ne (hzx.symm.trans ((dist_comm _ _).trans hbz))
  exact ⟨P,H,hz,mem_sdiff.mpr ⟨mem_pin' P.xa hx hax,fun h =>
    (P.cases h hax).elim hbx hn⟩,hax,(dist_comm _ _).trans hbz,(mem_slot.mp hc).2.2,hzx⟩

lemma observer (H : Third X D s t) (h : 2 ≤ (slot X D s t b a).card) :
    ∃ z x, Observer X C D s t a b c z x := by
  have ha := mem_shell.mpr ⟨P.ha,(dist_comm _ _).trans P.ab⟩
  obtain ⟨z,x,y,hxy,hx,hy⟩ := P.slot_pair H P.hb ha h
  rcases P.last_contact H hx hy hxy with rfl|rfl
  · exact ⟨_,_,P.observer_of H hy hx hxy.symm⟩
  exact ⟨_,_,P.observer_of H hx hy hxy⟩

end Spoke

namespace Observer
variable (O : Observer X C D s t a b c z x)
include O

lemma xX : x ∈ X := active_sub (leaf_sub O.hx)
lemma zX : z ∈ X := rim_subset O.hz
lemma xc_ne : x ≠ c := fun h => (mem_sdiff.mp O.hx).2 (h.symm ▸ O.hc)
lemma az_ne : a ≠ z := active_ne_rest (O.pin O.ha) (rim_sub O.hz)

lemma cap_leaf (hy : y ∈ leaves X C D) (hay : dist a y = D) : dist z y ≤ t := by
  obtain ⟨_,Q⟩ := O.advance
  refine Q.slot_cap O.top₃ (u:=x) ?_ (active_sub (leaf_sub hy)) hay
    (fun h => (mem_sdiff.mp hy).2 (h ▸ O.hb))
  exact mem_slot.mpr ⟨⟨O.hz,(dist_comm _ _).trans O.zb⟩,⟨O.xX,O.ax⟩,O.zx⟩

end Observer
end

-- ObserverGeometry
section
lemma Radial.of_center (G : Wheel X C D s) (hab : dist a b = D) (hac : dist a c = D)
    (hn : b ≠ c) (hd : dist b c ≤ 2*s-D) (hr : 2*s-D ≤ r) (hl : r ≤ s)
    (h₁ : dist z b = r) (h₂ : dist z c = r) (haz : dist a z ≤ s) :
    ∃ p q, Radial D s r (dist b c) p q ∧ dist a z = p-q := by
  have ha : a ≠ z := by rintro rfl;linarith only [hab,h₁,hl,G.gap]
  let l := dist a z
  let p := (D^2-r^2+l^2)/(2*l)
  have hp : 0 < l := dist_pos.mpr ha
  have hh : 0 < r := (dist_pos.mpr hn).trans_le (hd.trans hr)
  have hu := corner_sq hn ha hab hac h₁ h₂
  have hw : (D^2-r^2+l^2)^2 = (4*D^2-dist b c^2)*l^2 := by unfold l;linarith only [hu]
  have hk : p*(2*l) = D^2-r^2+l^2 := div_mul_cancel₀ _ (by positivity)
  have he : p^2 = D^2-dist b c^2/4 := by
    apply mul_right_cancel₀ (sq_pos_of_pos hp).ne'
    linarith only [congrArg (fun h => h^2) hk,hw]
  have hg := (sq_lt_sq₀ hh.le G.pos.le).mpr (hl.trans_lt G.gap)
  have hp' := pos_of_mul_pos_left (show 0 < p*(2*l) by rw [hk];linarith only [hg,sq_nonneg l])
    (by positivity : 0 ≤ 2*l)
  have hb : 4*D < 5*p :=
    (sq_lt_sq₀ (by have := G.pos;positivity) (by positivity)).mp
      (by linarith only [he,hg,sq_cap (hd.trans hr),sq_pos_of_pos G.pos])
  have hl' := (equal_offset G.pos G.four_fifths G.gap hr hl (sq_cap (hd.trans hr)) hp haz hw).1
  exact ⟨p,p-l,⟨G.pos,G.four_fifths,G.gap,hr,hl,sq_cap hd,hp'.le,
    by linarith only [hb,hl',G.pos],he,by linarith only [he,hk]⟩,(sub_sub_cancel p l).symm⟩

namespace Observer
variable (O : Observer X C D s t a b c z x)
include O

lemma small : 2*dist a z < 5*(D-s) := by
  obtain ⟨p,q,H,he⟩ := Radial.of_center O.toWheel O.ax O.ac O.xc_ne
    (O.adjacent_third (leaf_sub O.hx) (O.pin O.hc) O.xa O.ax O.ac).le
    (O.third_lower O.top₃).le O.top₃.lt.le O.zx O.zc (O.rest_disks (rim_sub O.hz) |>.rev O.ha)
  linarith only [he,H.short,H.high]

lemma mirrored (F : Observer X C D s t a c b u y) :
    s^2-t^2 = dist b c*dist z u ∧ dist a z = dist a u := by
  have hzb := (dist_comm b z).trans O.zb
  have hzc := (dist_comm c z).trans O.zc
  have hub := (dist_comm b u).trans F.zc
  have huc := (dist_comm c u).trans F.zb
  have hz := along_eq b c z
  have hu := along_eq b c u
  rw [hzb,hzc] at hz
  rw [hub,huc] at hu
  have hh : along b c z = dist b c^2-along b c u := by linarith only [hz,hu]
  have h₁ := coords b c z
  have h₂ := coords b c u
  have h₃ := coords_dist b c z u
  rw [hzb,hh] at h₁
  rw [hub] at h₂
  have hp := sq_pos_of_pos (dist_pos.mpr O.ne)
  have ht : turn b c z = turn b c u := by
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp (show turn b c z^2 = turn b c u^2 by
      linarith only [h₁,h₂,congrArg (fun v => dist b c^2*v) hu])).resolve_right
    intro he
    rw [he,hh] at h₃
    have hc : dist b c^2 + dist z u^2 = 2*(s^2+t^2) := by
      apply mul_left_cancel₀ hp.ne'
      linarith only [h₂,h₃,congrArg (fun v => dist b c^2*v) hu]
    linarith only [hc,sq_cap O.bc,sq_cap (O.below_third O.top₃ (rim_sub O.hz) (rim_sub F.hz)).le,
      sq_pos_of_pos O.positive,sq_nonneg t]
  constructor
  · rw [ht,sub_self] at h₃
    have hw : s^2-t^2 = along b c z-along b c u := by linarith only [hz,hu]
    apply (sq_eq_sq₀ (sub_nonneg.mpr ((sq_le_sq₀ O.top₃.tpos.le O.positive.le).mpr O.top₃.lt.le))
      (by positivity)).mp
    rw [hw,mul_pow]
    linarith only [h₃]
  have hk := along_eq b c a
  rw [dist_comm b a,dist_comm c a,O.ab,O.ac] at hk
  have hd := coord_dot b c a z
  have he := coord_dot b c a u
  rw [ht] at hd
  have hf := along_eq b a z
  have hg := along_eq b a u
  rw [hzb] at hf
  rw [hub] at hg
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  apply mul_left_cancel₀ hp.ne'
  linarith only [hd,he,congrArg (fun v => (along b c z-along b c u)*v) hk,
    congrArg (fun v => dist b c^2*v) hz,congrArg (fun v => dist b c^2*v) hu,
    congrArg (fun v => dist b c^2*v) hf,congrArg (fun v => dist b c^2*v) hg]

end Observer
end

-- SingleObserver
section
lemma ArcMix.summary (M : ArcMix a b c x) (hD : 0 < D)
    (hab : dist a b = D) (hac : dist a c = D) (hax : dist a x = D)
    (hbc : dist b c ≤ D) :
    ∃ α β : ℝ, 1 < α+β ∧ α+β ≤ 6/5 ∧ 6*D^2*(α+β-1) ≤ dist b c^2 ∧
      ∀ y, D^2-dist x y^2 = α*(D^2-dist b y^2) + β*(D^2-dist c y^2) +
        (α+β-1)*dist a y^2 := by
  obtain ⟨α,β,_,_,hs,he⟩ := M.deficit hab hac hax
  have h₁ := he b
  have h₂ := he c
  rw [dist_self,dist_comm c b,hab,dist_comm x b] at h₁
  rw [dist_self,hac,dist_comm x c] at h₂
  have hb := along_eq a x b
  have hc := along_eq a x c
  rw [hax,hab,dist_comm x b] at hb
  rw [hax,hac,dist_comm x c] at hc
  have hl := cone_sq hax hab hac
  have hk : along a x b+along a x c = (α+β)*(2*D^2-dist b c^2/2) := by
    linarith only [h₁,h₂,hb,hc]
  rw [hk] at hl
  obtain ⟨h₃,h₄⟩ := mix_total hD (sq_cap hbc) hs hl
  exact ⟨α,β,hs,h₃,h₄,he⟩

lemma double_bound {d : ℝ} (hD : 0 < D) (hs : s < D)
    (hd : d ≤ 2*s-D) (hp : 0 < d)
    (hl : 0 ≤ l) (ht : 2*l < 5*(D-s)) (_hb : 0 < s^2-t^2)
    (he : 3*D^2*(s^2-t^2) ≤ d^2*(D^2-t^2+l^2)) :
    s^2-t^2 < d*(D-s) := by
  have hh := hp.trans_le hd
  have hg := sub_pos.mpr hs
  have hx := (sq_lt_sq₀ (by positivity) (by positivity)).mpr ht
  have h₁ : 0 < 3*D^2-d^2 := by
    linarith only [(sq_lt_sq₀ hp.le hD.le).mpr (show d < D by linarith only [hd,hs]),sq_pos_of_pos hD]
  have h₂ : d*(D^2-s^2+l^2) < (3*D^2-d^2)*(D-s) := by
    have hu := (sq_le_sq₀ hp.le hh.le).mpr hd
    linarith only [mul_le_mul_of_nonneg_right hu hg.le,
      mul_le_mul_of_nonneg_right hd (show 0 ≤ D^2-s^2+l^2 from add_nonneg
        (sub_nonneg.mpr ((sq_le_sq₀ (by linarith only [hh,hD]) hD.le).mpr hs.le)) (sq_nonneg _)),
      mul_lt_mul_of_pos_left hx hh, mul_pos hD (sq_pos_of_pos hg),mul_pos hg (sq_pos_of_pos hg)]
  apply lt_of_mul_lt_mul_left _ h₁.le
  linarith only [he,mul_lt_mul_of_pos_left h₂ hp]

namespace Observer
variable (O : Observer X C D s t a b c z x)
include O

lemma dom (F : Observer X C D s t a c b u y) :
    dist b x ≤ dist c x ∧ dist z u < D-s := by
  have hh := O.mix O.ha O.hb O.hc O.xX (mem_sdiff.mp O.hx).2 O.ne O.ab O.ac O.ax
  obtain ⟨α,β,hS,_,h₁,he⟩ := hh.summary O.pos O.ab O.ac O.ax (O.bc.trans O.gap.le)
  have hz := he z
  have hu := he u
  rw [dist_comm x z,dist_comm b z,dist_comm c z,O.zb,O.zc,O.zx] at hz
  rw [dist_comm x u,dist_comm b u,dist_comm c u,F.zb,F.zc,← (O.mirrored F).2] at hu
  have hp := sub_pos.mpr ((sq_lt_sq₀ O.top₃.tpos.le O.positive.le).mpr O.top₃.lt)
  have hβ : β ≤ α := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hz,hu,sq_cap (F.cap_leaf O.hx O.ax)]
  have hd := dist_pos.mpr O.ne
  constructor
  · have h₃ := he b
    have h₄ := he c
    rw [dist_self,dist_comm c b,O.ab,dist_comm x b] at h₃
    rw [dist_self,O.ac,dist_comm x c] at h₄
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    linarith only [h₃,h₄,mul_le_mul_of_nonneg_right hβ (sq_nonneg (dist b c))]
  have h₅ : 3*D^2*(s^2-t^2) ≤ dist b c^2*(D^2-t^2+dist a z^2) := by
    have hn : 0 ≤ D^2-t^2+dist a z^2 := add_nonneg (sub_nonneg.mpr
      ((sq_le_sq₀ O.top₃.tpos.le O.pos.le).mpr (O.top₃.lt.trans O.gap).le)) (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right h₁ hn,congrArg (fun v => D^2*v) hz,
      mul_le_mul_of_nonneg_right (show 1 ≤ 2*α by linarith only [hβ,hS])
        (mul_pos (sq_pos_of_pos O.pos) hp).le]
  apply lt_of_mul_lt_mul_left _ hd.le
  rw [← (O.mirrored F).1]
  exact double_bound O.pos O.gap O.width_lt.le hd dist_nonneg O.small hp h₅

lemma no_two (M : Minimal X l) (h : D-s ≤ l) (F : Observer X C D s t a c b u y) : False := by
  have hn : z ≠ u := by rintro rfl; exact O.top₃.lt.ne (O.zc.symm.trans F.zb)
  exact (O.dom F).2.not_ge (h.trans (M.le O.zX F.zX hn))

end Observer
end

-- SlotCost
section
lemma mix_polynomial (h : 0 < r) (k : 0 < 5*s-4*D) (he : r = D-s) :
    5*((2*s-D)^2*(4*s*r+25*r^2/4)+16*s^2*r^2) < 12*D^2*(D^2-s^2) := by
  subst r
  have hh : 0 < 1675*(D-s)^4 + 770*(D-s)^3*(5*s-4*D) +
      147*(D-s)^2*(5*s-4*D)^2 + 16*(D-s)*(5*s-4*D)^3 := by positivity
  linarith only [hh]

lemma combined_slot {d w α β : ℝ} (hD : 0 < D) (hs : 4*D < 5*s) (hh : s < D)
    (ht : 2*s-D < t) (ht' : t < s) (hl : 0 ≤ l) (hu : 2*l < 5*(D-s))
    (hd : 0 ≤ d) (hw : 0 ≤ w) (hdd : d ≤ 2*s-D) (hww : d*w ≤ D^2-t^2)
    (hβ : β ≤ 3/5) (hm : 6*D^2*(α+β-1) ≤ d^2)
    (hi : D^2-s^2 = β*(D^2-t^2)+(α+β-1)*w^2)
    (hk : β*(s^2-t^2) ≤ (α+β-1)*(D^2-t^2+l^2)) : False := by
  have hp := sub_pos.mpr hh
  have hj : 0 < 2*s-D := by linarith only [hD,hs]
  have ht₀ := hj.trans ht
  have hs₀ := ht₀.trans ht'
  have hx := sub_pos.mpr ((sq_lt_sq₀ ht₀.le hD.le).mpr (ht'.trans hh))
  have hy := sub_pos.mpr ((sq_lt_sq₀ hs₀.le hD.le).mpr hh)
  have h₁ : (2/5)*(D^2-s^2) ≤ (α+β-1)*(D^2-t^2+l^2+w^2) := by
    linarith only [hi,hk,mul_le_mul_of_nonneg_right hβ hy.le]
  have h₂ : 12*D^2*(D^2-s^2) ≤ 5*(d^2*(D^2-t^2+l^2)+(D^2-t^2)^2) := by
    have h' := (sq_le_sq₀ (mul_nonneg hd hw) hx.le).mpr hww
    linarith only [h',mul_le_mul_of_nonneg_left h₁ (sq_nonneg D),
      mul_le_mul_of_nonneg_right hm (show 0 ≤ D^2-t^2+l^2+w^2 by positivity)]
  have h₃ : D^2-t^2 ≤ 4*s*(D-s) := by
    linarith only [(sq_lt_sq₀ hj.le ht₀.le).mpr ht]
  have h₄ : D^2-t^2+l^2 ≤ 4*s*(D-s)+25*(D-s)^2/4 := by
    linarith only [h₃,(sq_lt_sq₀ (by positivity) (by positivity)).mpr hu]
  have h₅ := mul_le_mul ((sq_le_sq₀ hd hj.le).mpr hdd) h₄
    (show 0 ≤ D^2-t^2+l^2 by positivity) (sq_nonneg _)
  linarith only [h₂,h₅,(sq_le_sq₀ hx.le (by positivity)).mpr h₃,
    mix_polynomial hp (sub_pos.mpr hs) rfl]

namespace Spoke
variable (P : Spoke X C D s a b c)
include P

lemma opposing (H : Third X D s t) (hx : x ∈ leaves X C D)
    (F : FanEdge X D s a b x y) (J : FanEdge X D t a b c y)
    (O : Observer X C D s t a b c z x ∨ Observer X C D s t a c b z x) :
    dist c x < dist b x := by
  by_contra! h
  obtain ⟨α,β,_hS,hsum,hm,he⟩ :=
    (P.mix P.ha P.hb P.hc F.hx (mem_sdiff.mp hx).2 P.ne P.ab P.ac F.ax).summary
      P.pos F.ab P.ac F.ax (P.bc.trans P.gap.le)
  have h₁ := he b
  have h₂ := he c
  rw [dist_self,dist_comm c b,F.ab,dist_comm x b] at h₁
  rw [dist_self,P.ac,dist_comm x c] at h₂
  have hh : β ≤ α := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (dist_pos.mpr P.ne))
    linarith only [h₁,h₂,sq_cap h]
  have hl : 2*dist a z < 5*(D-s) := O.elim Observer.small Observer.small
  refine combined_slot P.pos P.four_fifths P.gap (P.third_lower H) H.lt dist_nonneg hl
    dist_nonneg dist_nonneg P.width_lt.le (P.product J) (α:=α) (β:=β) ?_ hm ?_ ?_
  · linarith only [hh,hsum]
  · have h' := he y
    rw [F.xy,F.by',J.xy] at h'
    linarith only [h']
  have h' := he z
  rw [dist_comm x z,dist_comm b z,dist_comm c z] at h'
  rcases O with O|O
  · rw [O.zx,O.zb,O.zc] at h'
    linarith only [h',mul_le_mul_of_nonneg_right hh
      (sub_nonneg.mpr ((sq_le_sq₀ H.tpos.le H.positive.le).mpr H.lt.le))]
  rw [O.zx,O.zb,O.zc] at h'
  linarith only [h']

end Spoke
end

-- CombinedCost
section
def duplicated (X C : Finset Pt) (D s t : ℝ) (a : Pt) :=
  (shell C a D).filter (fun b => 2 ≤ (slot X D s t b a).card)

lemma Observer.leaf (O : Observer X C D s t a b c z x) :
    x ∈ shell (leaves X C D) a D := mem_shell.mpr ⟨O.hx,O.ax⟩

namespace Spoke
variable (P : Spoke X C D s a b c)
include P

lemma single_long (H : Third X D s t) (hl : (shell (leaves X C D) a D).card ≤ 1)
    (E : Extra X D s t a b) (hn : (duplicated X C D s t a).Nonempty) :
    ∃ x ∈ shell (leaves X C D) a D, dist c x < dist b x := by
  obtain ⟨x,u,y,F,J⟩ := E
  have hx := P.extra_leaf H P.ha P.hb F J
  have hh := mem_shell.mpr ⟨hx,F.ax⟩
  have hu : u ∈ C := by
    by_contra hn
    have hu : u ∈ leaves X C D := mem_sdiff.mpr ⟨mem_pin' J.ha J.hx J.ax,hn⟩
    have e := card_le_one.mp hl _ hh _ (mem_shell.mpr ⟨hu,J.ax⟩)
    subst u
    exact H.lt.ne (J.xy.symm.trans F.xy)
  obtain rfl := (P.cases hu J.ax).resolve_left J.xb
  refine ⟨x,hh,?_⟩
  obtain ⟨p,hp⟩ := hn
  obtain ⟨hp,h⟩ := mem_filter.mp hp
  rcases P.cases (shell_sub hp) (mem_shell.mp hp).2 with rfl|rfl
  · obtain ⟨z,v,O⟩ := P.observer H h
    obtain rfl := card_le_one.mp hl _ hh _ O.leaf
    exact P.opposing H hx F J (Or.inl O)
  obtain ⟨z,v,O⟩ := P.rev.observer H h
  obtain rfl := card_le_one.mp hl _ hh _ O.leaf
  exact P.opposing H hx F J (Or.inr O)

lemma single_no_both (H : Third X D s t) (hl : (shell (leaves X C D) a D).card ≤ 1)
    (E : Extra X D s t a b) (hd : 2 ≤ (duplicated X C D s t a).card) : False := by
  have he : duplicated X C D s t a = shell C a D :=
    eq_of_subset_of_card_le (filter_subset _ _) ((P.count P.ha).le.trans hd)
  obtain ⟨x,hx,h'⟩ := P.single_long H hl E (card_pos.mp (by omega))
  obtain ⟨z,u,O⟩ := P.observer H (mem_filter.mp (show b ∈ duplicated X C D s t a by
    rw [he,P.list];simp)).2
  obtain ⟨w,v,J⟩ := P.rev.observer H (mem_filter.mp (show c ∈ duplicated X C D s t a by
    rw [he,P.list];simp)).2
  rw [card_le_one.mp hl _ hx _ O.leaf] at h'
  exact h'.not_ge (O.dom J).1

end Spoke

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma duplicate_limit (H : Third X D s t) (M : Minimal X l) (h : D-s ≤ l) (ha : a ∈ C) :
    (duplicated X C D s t a).card ≤ 1 := by
  apply card_le_one.mpr
  intro b hb c hc
  by_contra hn
  obtain ⟨hb,eb⟩ := mem_filter.mp hb
  obtain ⟨hc,ec⟩ := mem_filter.mp hc
  have P : Spoke X C D s a b c := ⟨G,ha,shell_sub hb,shell_sub hc,hn,
    (mem_shell.mp hb).2,(mem_shell.mp hc).2⟩
  obtain ⟨_,_,O⟩ := P.observer H eb
  obtain ⟨_,_,J⟩ := P.rev.observer H ec
  exact O.no_two M h J

lemma cost_zero (H : Third X D s t) (ha : a ∈ C)
    (hl : (shell (leaves X C D) a D).card = 0) :
    (increments X C D s t a).card + (duplicated X C D s t a).card = 0 := by
  have hh : ∀ x, x ∉ shell (leaves X C D) a D := by rw [card_eq_zero.mp hl];simp
  apply Nat.add_eq_zero_iff.mpr
  constructor
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro b hb
    obtain ⟨hb,x,u,y,F,J⟩ := mem_filter.mp hb
    exact hh _ (mem_shell.mpr ⟨G.extra_leaf H ha (shell_sub hb) F J,F.ax⟩)
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro b hb
  obtain ⟨hb,h⟩ := mem_filter.mp hb
  obtain ⟨_,P⟩ := G.other ha (shell_sub hb) (mem_shell.mp hb).2
  obtain ⟨_,_,O⟩ := P.observer H h
  exact hh _ O.leaf

lemma cost_single (H : Third X D s t) (ha : a ∈ C)
    (hl : (shell (leaves X C D) a D).card ≤ 1) :
    (increments X C D s t a).card + (duplicated X C D s t a).card ≤ 2 := by
  have hi : (increments X C D s t a).card ≤ 2 :=
    (card_le_card (filter_subset _ _)).trans_eq (G.count ha)
  have hd : (duplicated X C D s t a).card ≤ 2 :=
    (card_le_card (filter_subset _ _)).trans_eq (G.count ha)
  by_contra! ht
  have hp : (duplicated X C D s t a).Nonempty := card_pos.mp (by omega)
  have he : (increments X C D s t a).card ≤ 1 := by
    apply card_le_one.mpr
    intro b hb c hc
    by_contra hn
    obtain ⟨hb,eb⟩ := mem_filter.mp hb
    obtain ⟨hc,ec⟩ := mem_filter.mp hc
    have P : Spoke X C D s a b c := ⟨G,ha,shell_sub hb,shell_sub hc,hn,
      (mem_shell.mp hb).2,(mem_shell.mp hc).2⟩
    obtain ⟨x,hx,h₁⟩ := P.single_long H hl eb hp
    obtain ⟨y,hy,h₂⟩ := P.rev.single_long H hl ec hp
    rw [card_le_one.mp hl _ hx _ hy] at h₁
    exact h₁.asymm h₂
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (increments X C D s t a).card by omega)
  obtain ⟨hb,h⟩ := mem_filter.mp hb
  obtain ⟨_,P⟩ := G.other ha (shell_sub hb) (mem_shell.mp hb).2
  exact P.single_no_both H hl h (by omega)

end Wheel
end

-- WheelSaving
section
def saving (X C : Finset Pt) (D s l : ℝ) :=
  if D-s ≤ l then (leaves X C D).card - (branched X C D).card else 0

lemma linked_count (A B : Finset Pt) (d : ℝ) :
    (linked A B d).card = ∑ a ∈ A, if 0 < (shell B a d).card then 1 else 0 := by
  rw [linked,card_filter]
  simp only [card_pos]
  refine sum_congr rfl fun a _ => ?_
  simp [Finset.Nonempty]

lemma sum_swapped {f : Pt → Pt → ℕ} :
    (∑ a ∈ C, ∑ b ∈ shell C a D, f b a) = ∑ a ∈ C, ∑ b ∈ shell C a D, f a b := by
  simp only [shell,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [dist_comm]

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma cost (H : Third X D s t) (ha : a ∈ C) (M : Minimal X l) :
    (increments X C D s t a).card + (duplicated X C D s t a).card ≤
    (shell (leaves X C D) a D).card +
      if D-s ≤ l then (if 0 < (shell (leaves X C D) a D).card then 1 else 0)
      else (shell (leaves X C D) a D).card := by
  by_cases h₀ : (shell (leaves X C D) a D).card = 0
  · rw [G.cost_zero H ha h₀]; exact Nat.zero_le _
  by_cases h₁ : (shell (leaves X C D) a D).card ≤ 1
  · have := G.cost_single H ha h₁
    split_ifs <;> omega
  have hi : (increments X C D s t a).card ≤ 2 :=
    (card_le_card (filter_subset _ _)).trans_eq (G.count ha)
  split
  · rename_i h
    have := G.duplicate_limit H M h ha
    split <;> omega
  have hd : (duplicated X C D s t a).card ≤ 2 :=
    (card_le_card (filter_subset _ _)).trans_eq (G.count ha)
  omega

lemma total_cost (H : Third X D s t) (M : Minimal X l) :
    ((links C C D).filter (fun p => Extra X D s t p.1 p.2)).card +
      (∑ a ∈ C, (duplicated X C D s t a).card) + saving X C D s l ≤
      2*(leaves X C D).card := by
  have he : ((links C C D).filter (fun p => Extra X D s t p.1 p.2)).card =
      ∑ a ∈ C, (increments X C D s t a).card := by
    simp only [links,increments,shell,filter_filter,card_filter,sum_product]
  rw [he]
  have h := sum_le_sum (s:=C) fun a ha => G.cost H ha M
  rw [sum_add_distrib,sum_add_distrib] at h
  have hu := G.leaf_count
  unfold betweenCount at hu
  unfold saving
  split
  · rename_i h'
    simp only [if_pos h',← linked_count,hu] at h
    have := G.branch_le
    unfold branched at *
    omega
  rename_i h'
  simp only [if_neg h',hu] at h
  omega

end Wheel
end

-- SlotSum
section
def singles (X C : Finset Pt) (D s : ℝ) := linked C (solo X C D s) s

def filled (X C : Finset Pt) (D s t : ℝ) (a : Pt) :=
  (shell C a D).filter (fun b => (slot X D s t a b).Nonempty)

def fullArcs (X C : Finset Pt) (D s t : ℝ) :=
  C.filter (fun a => (shell (solo X C D s) a s).card = 0 ∧ 2 ≤ (filled X C D s t a).card)

def lostArcs (X C : Finset Pt) (D s t : ℝ) :=
  C.filter (fun a => (filled X C D s t a).card ≤ (shell (solo X C D s) a s).card)

lemma full_sub : fullArcs X C D s t ⊆ C := filter_subset _ _
lemma lost_sub : lostArcs X C D s t ⊆ C := filter_subset _ _

lemma solo_add :
    (solo X C D s).card + (heavy (rim X D s) C s).card = (rim X D s).card :=
  card_sdiff_add_card_eq_card heavy_sub

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma solo_count : betweenCount C (solo X C D s) s = (solo X C D s).card := by
  rw [between_comm]
  have h (z) (hz : z ∈ solo X C D s) : (shell C z s).card = 1 := by
    obtain ⟨a,ha,he⟩ := G.dry.contact (solo_sub hz)
    exact le_antisymm (solo_one hz) (card_pos.mpr ⟨a,mem_shell.mpr ⟨G.center_sub ha,
      (dist_comm _ _).trans he⟩⟩)
  rw [betweenCount,sum_congr rfl h,sum_const,smul_eq_mul,mul_one]

lemma filled_le (ha : a ∈ C) (t : ℝ) : (filled X C D s t a).card ≤ 2 :=
  (card_le_card (filter_subset _ _)).trans_eq (G.count ha)

lemma slot_sum (H : Third X D s t) :
    betweenCount (rim X D s) (active X D) t ≤
      (∑ a ∈ C, (filled X C D s t a).card) + ∑ a ∈ C, (duplicated X C D s t a).card := by
  apply (G.slot_cover H).trans
  unfold filled duplicated
  simp only [card_filter]
  rw [sum_swapped (f:=fun a b => if 2 ≤ (slot X D s t b a).card then 1 else 0) |>.symm]
  rw [← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun b hb => ?_
  have := G.slot_two H ha hb
  simp only [← card_pos]
  split_ifs <;> omega

lemma slot_loss (H : Third X D s t) :
    betweenCount (rim X D s) (active X D) t + (lostArcs X C D s t).card ≤
      C.card + (solo X C D s).card + (fullArcs X C D s t).card +
      ∑ a ∈ C, (duplicated X C D s t a).card := by
  have h : (∑ a ∈ C, (filled X C D s t a).card) + (lostArcs X C D s t).card ≤
      C.card + (solo X C D s).card + (fullArcs X C D s t).card := by
    rw [← G.solo_count, betweenCount, lostArcs,card_filter,fullArcs,card_filter,
      show C.card = ∑ _ ∈ C, (1:ℕ) by simp,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun a ha => ?_
    have := G.filled_le ha t
    split_ifs <;> omega
  have := G.slot_sum H
  omega

lemma slot_busy (H : Third X D s t) :
    betweenCount (rim X D s) (active X D) t ≤
      C.card + (singles X C D s).card + (fullArcs X C D s t).card +
      ∑ a ∈ C, (duplicated X C D s t a).card := by
  refine (G.slot_sum H).trans (Nat.add_le_add_right ?_ _)
  rw [singles,linked_count,fullArcs,card_filter,
    show C.card = ∑ _ ∈ C, (1:ℕ) by simp,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  have := G.filled_le ha t
  split_ifs <;> omega

end Wheel
end

-- JointBudget
section
def zeroT (X C : Finset Pt) (D s t : ℝ) :=
  (unused X D s).filter fun x => (shell C x t).card = 0
def oneT (X C : Finset Pt) (D s t : ℝ) :=
  (unused X D s).filter fun x => (shell C x t).card = 1

def missingBlock (X C : Finset Pt) (D s t : ℝ) :=
  if ∃ a ∈ C, ∃ b ∈ C, dist a b = D ∧ fanBlock X D s t a b = ∅ then 1 else 0

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma less_if_missing (H : Third X D s t) (ha : a ∈ C) (hb : b ∈ C)
    (hab : dist a b = D) (h : fanBlock X D s t a b = ∅) :
    distMult (active X D) s + distMult (active X D) t < C.card +
      ((links C C D).filter (fun p => Extra X D s t p.1 p.2)).card := by
  let V := active X D
  let f (p : Pt × Pt) := fanBlock X D s t p.1 p.2
  have sub : links V V s ∪ links V V t ⊆ (links C C D).biUnion f := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨q,hq,F⟩ := G.cover_pair p h G.gap (by linarith only [G.gap]) G.positive
      exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨mem_product.mpr ⟨F.hx,F.hy⟩,Or.inl F⟩⟩
    obtain ⟨q,hq,F⟩ := G.cover_pair p h (H.lt.trans H.gap) (G.third_lower H).le H.tpos
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨mem_product.mpr ⟨F.hx,F.hy⟩,Or.inr F⟩⟩
  have hd : Disjoint (links V V s) (links V V t) :=
    disjoint_left.mpr (fun _ hx hy => H.lt.ne
      ((mem_links.mp hy).2.2.symm.trans (mem_links.mp hx).2.2))
  have hk : (links V V s ∪ links V V t).card <
      ∑ p ∈ links C C D, (1+tally X D s t p.1 p.2+tally X D s t p.2 p.1) :=
    by
      refine (card_le_card sub).trans_lt (card_biUnion_le.trans_lt (sum_lt_sum
        (fun p _ => H.block_count p.1 p.2) ?_))
      refine ⟨(a,b),mem_links.mpr ⟨ha,hb,hab⟩,?_⟩
      simp only [f,h,card_empty]; omega
  rw [card_union_of_disjoint hd,links_twice _ G.positive,links_twice _ H.tpos,sum_add_distrib,
    sum_add_distrib,reversed_tally,sum_const,smul_eq_mul,mul_one,links_twice _ G.pos,G.circuit] at hk
  rw [card_filter]
  unfold tally V at hk
  omega

lemma with_missing (H : Third X D s t) :
    distMult (active X D) s + distMult (active X D) t + missingBlock X C D s t ≤ C.card +
      ((links C C D).filter (fun p => Extra X D s t p.1 p.2)).card := by
  rw [missingBlock]
  split
  · rename_i h
    obtain ⟨a,ha,b,hb,e,h⟩ := h
    exact G.less_if_missing H ha hb e h
  exact G.both_count H

lemma unused_edges (H : Third X D s t) :
    betweenCount (unused X D s) C t + (oneT X C D s t).card + 2*(zeroT X C D s t).card =
    2*(unused X D s).card := by
  rw [betweenCount,oneT,zeroT,card_filter,card_filter,mul_sum,← sum_add_distrib,
    ← sum_add_distrib, mul_comm 2 (unused X D s).card, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x hx => ?_
  have := G.unused_two H hx
  split_ifs <;> omega

lemma third_count (H : Third X D s t) :
    distMult X t = distMult (active X D) t + betweenCount (unused X D s) C t +
      betweenCount (rim X D s) (active X D) t := by
  rw [G.third_eq H,between_comm (rim X D s) (active X D),between_sum _ _ _ _ G.pin,
    between_comm C,between_comm (active X D \ C)]
  unfold leaves
  omega

lemma joint_budget (H : Third X D s t) (M : Minimal X l) :
    2 + missingBlock X C D s t + saving X C D s l + (oneT X C D s t).card +
    2*(zeroT X C D s t).card + (lostArcs X C D s t).card ≤ (fullArcs X C D s t).card := by
  have := G.many
  have := H.many_t
  have := G.edges
  have := G.third_count H
  have := G.with_missing H
  have := G.slot_loss H
  have := G.total_cost H M
  have := G.sizes
  have := solo_add (X:=X) (C:=C) (D:=D) (s:=s)
  have := G.unused_edges H
  omega

end Wheel
end

-- FullArc
section
namespace Spoke
variable (P : Spoke X C D s a b c)
include P

lemma saturated (Q : Spoke X C D s b a d) (h : dist c d = s)
    (hx : x ∈ X) (hax : dist a x = D) : x ∈ C := by
  by_contra hn
  have hxb : x ≠ b := fun h => hn (h ▸ P.hb)
  have hcx : c ≠ x := fun h => hn (h ▸ P.hc)
  have F := P.opposite Q
  rw [h] at F
  obtain ⟨e,he,ht,_⟩ := F.orientation P.toTop
  have h₁ := F.first P.toTop he ht hx hax hxb hcx
  have h₂ := P.held.trans_dir (P.pin P.ha) (P.pin P.hb) (P.pin P.hc)
    (mem_pin' P.xa hx hax) ht h₁
  have h₃ := P.fan_between P.xa P.xb P.xc hx P.ab P.ac hax P.ne hxb hcx.symm
    (P.supported_by P.hb P.ab) (P.supported_by P.hc P.ac) (sign_neg he)
    (by rwa [turn_swap,neg_mul,mul_neg,neg_neg])
  rw [turn_swap,neg_mul,mul_neg,neg_neg] at h₃
  exact h₁.asymm h₃

lemma full_slot (ha : a ∈ fullArcs X C D s t) : (slot X D s t a b).Nonempty := by
  have he : filled X C D s t a = shell C a D :=
    eq_of_subset_of_card_le (filter_subset _ _) ((P.count P.ha).le.trans (mem_filter.mp ha).2.2)
  exact (mem_filter.mp (show b ∈ filled X C D s t a by rw [he,P.list]; simp)).2

lemma heavy_slot (H : Third X D s t) (ha : a ∈ fullArcs X C D s t)
    (hz : (z,y) ∈ slot X D s t a b) :
    ∃ v, Inset X C D s s c a v z := by
  obtain ⟨⟨hr,haz⟩,⟨_,hby⟩,hzy⟩ := mem_slot.mp hz
  have hh : z ∈ heavy (rim X D s) C s := by
    by_contra hn
    have h : z ∈ shell (solo X C D s) a s := mem_shell.mpr ⟨mem_sdiff.mpr ⟨hr,hn⟩,haz⟩
    rw [card_eq_zero.mp (mem_filter.mp ha).2.1] at h
    simp at h
  obtain ⟨p,_,_,_,F⟩ := P.choice hh
  have hp := (F.eq_iff P.ha).mp ((dist_comm _ _).trans haz)
  rcases P.cases F.ha ((dist_comm _ _).trans hp) with rfl|rfl
  · linarith only [P.short_gap H F.thin,dist_triangle p z y,hby,hzy]
  obtain ⟨v,Q⟩ := P.rev.advance
  exact ⟨v,(Q.must_mark (rim_subset hr) F.thin).1⟩

lemma full_mark (H : Third X D s t) (ha : a ∈ fullArcs X C D s t) :
    b ∈ wheelMarks X C D s := by
  obtain ⟨⟨z,y⟩,hz⟩ := P.rev.full_slot ha
  obtain ⟨_,F⟩ := P.rev.heavy_slot H ha hz
  exact F.mark (rim_sub (mem_slot.mp hz).1.1)

lemma full_end (H : Third X D s t) (ha : a ∈ fullArcs X C D s t)
    (Q : Spoke X C D s b a d) (R : Spoke X C D s c a u) :
    dist c d = s ∧ ∃ z ∈ rim X D s, Inset X C D s s c a u z ∧ dist z d = t := by
  obtain ⟨⟨z,y⟩,hz⟩ := P.full_slot ha
  obtain ⟨v,F⟩ := P.heavy_slot H ha hz
  obtain rfl := (R.cases F.hc F.ac).resolve_left F.ne.symm
  obtain ⟨⟨hr,haz⟩,⟨hy,hby⟩,hzy⟩ := mem_slot.mp hz
  have hv := mem_pin' P.xb hy hby
  have hc : y ∈ C := by
    by_contra hn
    exact P.no_leaf (P.full_mark H ha) (mem_sdiff.mpr ⟨hv,hn⟩) hby
  have hy' : y ≠ a := by rintro rfl;exact H.lt.ne (hzy.symm.trans ((dist_comm _ _).trans haz))
  obtain rfl := (Q.cases hc hby).resolve_left hy'
  exact ⟨F.second_of_third H (rim_sub hr) hv hzy,z,hr,F,hzy⟩

lemma full_clear (H : Third X D s t) (ha : a ∈ fullArcs X C D s t)
    (hx : x ∈ X) (hax : dist a x = D) : x ∈ C := by
  obtain ⟨_,Q⟩ := P.advance
  obtain ⟨_,R⟩ := P.rev.advance
  exact P.saturated Q (P.full_end H ha Q R).1 hx hax

end Spoke
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

open Real
-- FanDeficit
section
def deficit (x y : ℝ) : ℝ := 2*cos x+2*cos y-2*cos (x+y)-2

lemma deficit_symm (x y : ℝ) : deficit x y = deficit y x := by
  rw [deficit,deficit,add_comm x y,add_comm (2*cos x)]

lemma deficit_sin (x y : ℝ) : deficit x y =
    2*cos x-2+4*sin (x/2)*sin (x/2+y) := by
  have h := two_mul_sin_mul_sin (x/2) (x/2+y)
  rw [show x/2-(x/2+y) = -y by ring,cos_neg,show x/2+(x/2+y) = x+y by ring] at h
  unfold deficit
  linarith only [h]

lemma deficit_strict {x y z : ℝ} (hx : 0 < x) (hx' : x ≤ π/3)
    (hy : 0 ≤ y) (hz : z ≤ π/3) (h : y < z) :
    deficit x y < deficit x z := by
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < x/2 by linarith only [hx])
    (by linarith only [hx',pi_pos])
  have hh : sin (x/2+y) < sin (x/2+z) := by
    rw [← cos_pi_div_two_sub,← cos_pi_div_two_sub]
    apply cos_lt_cos_of_nonneg_of_le_pi <;> linarith only [hx,hx',hy,hz,h,pi_pos]
  rw [deficit_sin,deficit_sin]
  linarith only [mul_lt_mul_of_pos_left hh hs]

lemma deficit_inj {x y z : ℝ} (hx : 0 < x ∧ x < π/3)
    (hy : 0 < y ∧ y < π/3) (hz : 0 < z ∧ z < π/3)
    (h : deficit x y = deficit x z) : y = z := by
  rcases lt_trichotomy y z with h'|h'|h'
  · exact ((deficit_strict hx.1 hx.2.le hy.1.le hz.2.le h').ne h).elim
  · exact h'
  exact ((deficit_strict hx.1 hx.2.le hz.1.le hy.2.le h').ne h.symm).elim

namespace Spoke
variable (P : Spoke X C D s a b c)
include P

lemma deficit_eq (Q : Spoke X C D s b a d) :
    D^2*deficit (opening C D a) (opening C D b) = D^2-dist c d^2 := by
  rw [P.length Q,deficit]
  ring

lemma full_deficit (H : Third X D s t) (ha : a ∈ fullArcs X C D s t) :
    D^2*deficit (opening C D a) (opening C D b) = D^2-s^2 := by
  obtain ⟨_,Q⟩ := P.advance
  obtain ⟨_,R⟩ := P.rev.advance
  rw [P.deficit_eq Q,(P.full_end H ha Q R).1]

lemma full_angles (H : Third X D s t) (ha : a ∈ fullArcs X C D s t) :
    opening C D b = opening C D c := by
  exact deficit_inj (P.angle_bound P.ha) (P.angle_bound P.hb) (P.angle_bound P.hc)
    (mul_left_cancel₀ (sq_pos_of_pos P.pos).ne'
      ((P.full_deficit H ha).trans (P.rev.full_deficit H ha).symm))

lemma full_chords (H : Third X D s t) (ha : a ∈ fullArcs X C D s t)
    (Q : Spoke X C D s b a d) (R : Spoke X C D s c a u) : dist a d = dist a u := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [Q.chord,R.chord,P.full_angles H ha]

end Spoke
end
end

section
variable {D s t h j p q u v g k : ℝ}
-- ArcProfile
section
lemma Radial.peak (R : Radial D s s h p q) : 2*p*(p-q) = D^2-s^2+(p-q)^2 := by
  linarith only [R.outer,R.inner]

lemma Radial.higher (R : Radial D s s h p q) (S : Radial D s s j u v)
    (h' : h^2 < j^2) : p-q < u-v := by
  have hp := (sq_lt_sq₀ S.hp R.hp).mp (show u^2 < p^2 by linarith only [R.outer,S.outer,h'])
  have hq := (sq_lt_sq₀ S.hq R.hq).mp (show v^2 < q^2 by linarith only [R.inner,S.inner,h'])
  apply lt_of_mul_lt_mul_right _ (add_nonneg S.hp S.hq)
  linarith only [R.outer,R.inner,S.outer,S.inner,mul_lt_mul_of_pos_left (add_lt_add hp hq) R.diff]

def ArcProfile (D s t h : ℝ) : Prop :=
  0 < h ∧ ∃ p q g : ℝ, Radial D s s h p q ∧ 0 < g ∧
    g^2 = D^2*h^2-(D^2-s^2+h^2)^2/4 ∧
    D^2*(D^2-2*s^2+t^2) = p*(p-q)*(D^2-s^2+h^2)+(p-q)*h*g

namespace ArcProfile
variable (A : ArcProfile D s t h)
include A

lemma not_lt (B : ArcProfile D s t j) : ¬ h < j := by
  rintro hh
  obtain ⟨hh',p,q,g,R,hg,he,hf⟩ := A
  obtain ⟨hj,u,v,k,S,hk,he',hf'⟩ := B
  have h₀ := (sq_lt_sq₀ hh'.le hj.le).mpr hh
  have h₁ := R.higher S h₀
  have h₂ : g < k := by
    have hu : 0 < 2*D^2+2*s^2-j^2-h^2 := by
      linarith only [S.chord,h₀,(sq_le_sq₀ S.low_pos.le S.mid.le).mpr S.high,
        sq_pos_of_pos R.pos]
    apply (sq_lt_sq₀ hg.le hk.le).mp
    linarith only [he,he',mul_pos (sub_pos.mpr h₀) hu]
  have h₃ : p*(p-q) < u*(u-v) := by
    linarith only [R.peak,S.peak,(sq_lt_sq₀ R.diff.le S.diff.le).mpr h₁]
  have hp : 0 < D^2-s^2+h^2 :=
    add_pos (sub_pos.mpr ((sq_lt_sq₀ R.mid.le R.pos.le).mpr R.gap)) (sq_pos_of_pos hh')
  have h₄ := mul_lt_mul h₃ (add_le_add_right h₀.le (D^2-s^2)) hp (mul_nonneg S.hp S.diff.le)
  have h₅ := mul_lt_mul (mul_lt_mul h₁ hh.le hh' (S.diff.le)) h₂.le hg (mul_nonneg S.diff.le hj.le)
  linarith only [hf,hf',h₄,h₅]

lemma unique (B : ArcProfile D s t j) : h = j := le_antisymm (le_of_not_gt (B.not_lt A))
  (le_of_not_gt (A.not_lt B))

end ArcProfile
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
-- ProfileGeometry
section
namespace Inset
variable (F : Inset X C D s s a b c z)
include F

lemma radial :
    ∃ p q : ℝ, Radial D s s (dist b c) p q ∧ dist a z = p-q := by
  exact Radial.of_center F.toWheel F.ab F.ac F.ne F.width_lt.le (F.close.wide F.toTop).le le_rfl
    F.zb F.zc (F.disks.rev F.ha)

lemma coefficient {p q : ℝ} (H : Radial D s s (dist b c) p q)
    (hz : dist a z = p-q) :
    ∃ k : ℝ, k*p = p-q ∧ ∀ y, 2*along a z y = k*(along a b y + along a c y) := by
  obtain ⟨k,_,_,he⟩ := F.projection
  have h₁ := along_eq a z b
  have h₂ := along_eq a b b
  have h₃ := along_eq a c b
  rw [F.ab,F.zb,hz] at h₁
  rw [F.ab,dist_self] at h₂
  rw [F.ac,F.ab,dist_comm c b] at h₃
  have h : along a b b + along a c b = 2*p^2 := by linarith only [h₂,h₃,H.outer]
  have h' := he b
  rw [h] at h'
  refine ⟨k,mul_right_cancel₀ H.positive.ne' ?_,he⟩
  linarith only [H.peak,h',h₁]

lemma profile_aux {p : ℝ} (hp : 0 < p) (ho : p^2 = D^2-dist b c^2/4)
    (hay : dist a y = s) (hby : dist b y = dist b c)
    (ht : turn b a c * turn b a y < 0) :
    ∃ g : ℝ, 0 < g ∧ g^2 = D^2*dist b c^2-(D^2-s^2+dist b c^2)^2/4 ∧
      D^2*(D^2-s^2+dist c y^2/2) =
        p^2*(D^2-s^2+dist b c^2)+p*dist b c*g := by
  have hd := dist_pos.mpr F.ne
  have hba := (dist_comm _ _).trans F.ab
  have h₁ : along b a c = dist b c^2/2 := by
    have h := along_eq b a c
    rw [hba,F.ac] at h
    linarith only [h]
  have h₂ : along b a y = (D^2-s^2+dist b c^2)/2 := by
    have h := along_eq b a y
    rw [hba,hay,hby] at h
    linarith only [h]
  have h₃ : |turn b a c| = p*dist b c := by
    have h := coords b a c
    rw [h₁,hba] at h
    apply (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg hp.le hd.le)).mp
    rw [sq_abs,mul_pow,ho]
    linarith only [h]
  refine ⟨|turn b a y|,abs_pos.mpr (right_ne_zero_of_mul (ne_of_lt ht)),?_,?_⟩
  · have h := coords b a y
    rw [h₂,hba,hby] at h
    rw [sq_abs]
    linarith only [h]
  have h₄ := coord_dot b a c y
  rw [hba,h₁,h₂] at h₄
  have h₅ := along_eq b c y
  rw [hby] at h₅
  rw [← h₃,← abs_mul,abs_of_neg ht,ho]
  linarith only [h₄,congrArg (fun x => D^2*x) h₅]

lemma profile (hay : dist a y = s) (hby : dist b y = dist b c) (hzy : dist z y = t)
    (ht : turn b a c * turn b a y < 0) : ArcProfile D s t (dist b c) := by
  obtain ⟨p,q,H,hz⟩ := F.radial
  obtain ⟨k,hk,he⟩ := F.coefficient H hz
  obtain ⟨g,hg,hg',he'⟩ := F.profile_aux H.positive H.outer hay hby ht
  refine ⟨dist_pos.mpr F.ne,p,q,g,H,hg,hg',?_⟩
  have h₁ := along_eq a z y
  have h₂ := along_eq a b y
  have h₃ := along_eq a c y
  rw [hz,hay,hzy] at h₁
  rw [F.ab,hay,hby] at h₂
  rw [F.ac,hay] at h₃
  have hu : D^2-2*s^2+t^2 = k*(D^2-s^2+dist c y^2/2) := by
    linarith only [H.peak,h₁,he y,congrArg (fun x => k*x) H.outer,
      congrArg (fun x => k*x) h₂,congrArg (fun x => k*x) h₃,congrArg (fun x => p*x) hk]
  rw [hu,mul_left_comm,he']
  linear_combination (p*(D^2-s^2+dist b c^2)+dist b c*g)*hk

end Inset
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

open Real
-- EndProfile
section
def arcEnds (X C : Finset Pt) (D s t : ℝ) := linked C (fullArcs X C D s t) D

lemma end_sub : arcEnds X C D s t ⊆ C := linked_sub

namespace Spoke
variable (P : Spoke X C D s a b c)
include P

lemma near_sides (Q : Spoke X C D s b a d) (R : Spoke X C D s c a u) :
    turn a c u * turn a c d < 0 := by
  obtain ⟨e,he,h,_⟩ := (P.opposite Q).orientation P.toTop
  have hh := (P.opposite Q).next_r P.toTop ((P.opposite Q).positive P.toTop) he h
  have hu := (P.rev.opposite R).sign P.toTop (sign_neg he)
    (show 0 < -e * turn a c b by rwa [turn_swap,neg_mul,mul_neg,neg_neg])
  have ht := mul_pos hu hh
  rw [neg_mul,neg_mul,mul_mul_mul_comm,← pow_two,he,one_mul,neg_pos] at ht
  exact ht

lemma angle_eq (Q : Spoke X C D s p q u) (he : dist b c = dist q u) :
    opening C D a = opening C D p := by
  refine injOn_cos ⟨P.angle_pos.le,by rw [P.angle];exact bend_pi _ _ _⟩
    ⟨Q.angle_pos.le,by rw [Q.angle];exact bend_pi _ _ _⟩ ?_
  apply mul_left_cancel₀ (sq_pos_of_pos P.pos).ne'
  have h := P.chord
  rw [he,Q.chord] at h
  linarith only [h]

lemma end_mem (ha : a ∈ fullArcs X C D s t) : b ∈ arcEnds X C D s t :=
  mem_linked.mpr ⟨P.hb,a,ha,(dist_comm _ _).trans P.ab⟩

lemma profile (H : Third X D s t) (ha : a ∈ fullArcs X C D s t)
    (R : Spoke X C D s c a u) : ArcProfile D s t (dist a u) := by
  obtain ⟨d,Q⟩ := P.advance
  obtain ⟨hcd,z,_,F,hzd⟩ := P.full_end H ha Q R
  exact F.profile hcd (P.full_chords H ha Q R) hzd (P.near_sides Q R)

lemma end_profile (H : Third X D s t) (ha : a ∈ arcEnds X C D s t) :
    ArcProfile D s t (dist b c) := by
  obtain ⟨_,x,hx,e⟩ := mem_linked.mp ha
  rcases P.cases (full_sub hx) e with rfl|rfl
  · obtain ⟨_,Q⟩ := P.advance
    exact Q.rev.profile H hx P
  obtain ⟨_,Q⟩ := P.rev.advance
  rw [dist_comm]
  exact Q.rev.profile H hx P.rev

end Spoke

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma ends_marked (H : Third X D s t) : arcEnds X C D s t ⊆ wheelMarks X C D s := by
  intro x hx
  obtain ⟨hx,a,ha,e⟩ := mem_linked.mp hx
  obtain ⟨_,P⟩ := G.other (full_sub ha) hx ((dist_comm _ _).trans e)
  exact P.full_mark H ha

lemma same_ends (H : Third X D s t) (ha : a ∈ arcEnds X C D s t)
    (hb : b ∈ arcEnds X C D s t) : opening C D a = opening C D b := by
  obtain ⟨_,_,P⟩ := G.spoke (end_sub ha)
  obtain ⟨_,_,Q⟩ := G.spoke (end_sub hb)
  exact P.angle_eq Q ((P.end_profile H ha).unique (Q.end_profile H hb))

lemma same_centers (H : Third X D s t) (ha : a ∈ fullArcs X C D s t)
    (hb : b ∈ fullArcs X C D s t) : opening C D a = opening C D b := by
  obtain ⟨p,_,P⟩ := G.spoke (full_sub ha)
  obtain ⟨q,_,Q⟩ := G.spoke (full_sub hb)
  refine deficit_inj (G.angle_bound P.hb) (G.angle_bound P.ha) (G.angle_bound Q.ha) ?_
  rw [deficit_symm,deficit_symm (opening C D p) (opening C D b)]
  apply mul_left_cancel₀ (sq_pos_of_pos G.pos).ne'
  rw [P.full_deficit H ha,G.same_ends H (P.end_mem ha) (Q.end_mem hb),Q.full_deficit H hb]

end Wheel
end
end

end

end Erdos132.First
