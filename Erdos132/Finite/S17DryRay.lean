module

public import Erdos132.Finite.S16PathWeights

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
-- DryRay
section
/-- The remaining high case, with the diameter graph reduced to a five-point path. -/
structure DryRay (X : Finset Pt) (D s t : ℝ) : Prop extends HighThird X D s t

namespace DryRay
variable (G : DryRay X D s t)
include G

lemma two_dirs (ha : a ∈ X) (hb : b ∈ X) (hza : dist z a = t) (hzb : dist z b = t)
    (hn : a ≠ b) : turn z a b ≠ 0 := G.dry_dirs ha hb hza hzb hn

lemma pin_of (ha : a ∈ outer X D s) : a ∈ active X D := G.bare_outer ▸ ha

lemma no_s (hz : z ∈ unused X D s) : (shell (outer X D s) z s).card ≤ 1 := by
  have h : shell (outer X D s) z s = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hx =>
    (G.unused_lt hz (outer_X (shell_sub hx))).ne (mem_shell.mp hx).2
  simp [h]

lemma inner_short (ha : a ∈ X) (hx : x ∈ lastLayer X D s) : dist a x ≠ D :=
  ((dist_comm _ _).trans_le (G.rest_limit (last_rest hx) ha) |>.trans_lt G.gap).ne

lemma weak_edge (hz : z ∈ unused X D s) (ha : a ∈ X) (hb : b ∈ X)
    (hx : x ∈ lastLayer X D s) (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t) :
    dist a b ≠ D := fun k => G.unused_edge hz (G.pin_base ha hb k) hza hzb hx hzx

lemma unused_angle (hz : z ∈ unused X D s) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = t) (hzb : dist z b = t)
    (he : ∃ x ∈ lastLayer X D s, dist z x = t) : 0 ≤ along z a b := by
  obtain ⟨x,hx,hzx⟩ := he
  exact G.close_acute hza.ge hzb.ge (G.cap _ ha _ hb (G.weak_edge hz ha hb hx hza hzb hzx))

lemma no_middle (H : MidRay e z a x b) (ha : a ∈ X) (hb : b ∈ X)
    (hz : z ∈ lastLayer X D s) (ho : (shell (outer X D s) z s).card ≤ 1)
    (hd : dist a b ≠ D) (hx : x ∈ outer X D s)
    (hza : dist z a = t) (hzx : dist z x = t) (hzb : dist z b = t) : False := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨u,hu,hxu⟩ := active_support h
    have hn : z ≠ u := by rintro rfl;exact (mem_sdiff.mp (last_rest hz)).2 hu
    have hux := (dist_comm u x).trans hxu
    have hzu := G.rest_limit (last_rest hz) (active_sub hu)
    have hh := G.bare_partner ho hd hz (outer_X hx) H ha hb (active_sub hu) hza.ge hzb.ge hzx.le hzu hux
    exact H.circle G.tpos hza hzb hzx hn (hzu.trans G.gap.le) hux hh.1 hh.2
  exact G.inner_three H ha hb hz h hza hzx hzb

lemma bracket (hz : z ∈ unused X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ lastLayer X D s) (hn : a ≠ b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t) :
    ∃ e, MidRay e z a x b := by
  have aa := outer_X ha
  have bb := outer_X hb
  have xx := last_X hx
  obtain ⟨e,H|H|H⟩ := middle_three (G.two_dirs aa xx hza hzx (outer_ne_last ha hx))
    (G.two_dirs aa bb hza hzb hn) (G.two_dirs xx bb hzx hzb (outer_ne_last hb hx).symm)
    (G.unused_angle hz aa xx hza hzx ⟨x,hx,hzx⟩) (G.unused_angle hz aa bb hza hzb ⟨x,hx,hzx⟩) (G.unused_angle hz xx bb hzx hzb ⟨x,hx,hzx⟩)
  · exact ⟨e,H⟩
  · exact (G.no_middle H xx aa (unused_last hz) (G.no_s hz)
      (G.weak_edge hz xx aa hx hzx hza hzx) hb hzx hzb hza).elim
  exact (G.no_middle H bb xx (unused_last hz) (G.no_s hz)
    (G.inner_short bb hx) ha hzb hza hzx).elim

lemma between_ne (hz : z ∈ unused X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ lastLayer X D s) (hn : a ≠ b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t)
    (hy : y ∈ lastLayer X D s) (hne : z ≠ y) (hya : t ≤ dist y a) (hyb : t ≤ dist y b) :
    False := by
  obtain ⟨e,H⟩ := G.bracket hz ha hb hx hn hza hzb hzx
  have hl := G.last_diam (unused_last hz) hy
  exact (H.barrier G.tpos hza.le hzb.le hzx.ge hne hl (by linarith only [hl,G.tpos])
    le_rfl hya hyb).not_ge (G.last_diam hy hx)

end DryRay
end

-- DryMark
section
structure DryThirdMark (X : Finset Pt) (D s t e : ℝ) (z a b : Pt) : Prop extends DryRay X D s t where
  hz : z ∈ unused X D s
  ha : a ∈ outer X D s
  hb : b ∈ outer X D s
  za : dist z a = t
  zb : dist z b = t
  face : Spin e z a b
  sign : e^2=1
  extra : ∃ x ∈ lastLayer X D s, dist z x = t

namespace DryRay
variable (G : DryRay X D s t)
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
  have hu' := G.pin_of hx
  obtain ⟨u,hu,hxu⟩ := active_support hu'
  have hux := (dist_comm _ _).trans hxu
  have hh := H.support G.tpos hza hzb hzx (outer_ne_last (pin_outer hu) hz).symm
    ((G.rest_limit (last_rest hz) (active_sub hu)).trans G.gap.le) hux.ge
    (G.bound _ (active_sub hu) _ ha) (G.bound _ (active_sub hu) _ hb)
  have aux {p : Pt} (hp : p ∈ X) (h : t < dist u p) : s ≤ dist u p := by
    by_cases he : dist u p = D
    · exact G.gap.le.trans_eq he.symm
    exact (G.next (active_sub hu) hp (G.cap _ (active_sub hu) _ hp he) h).ge
  exact ⟨u,pin_outer hu,aux ha hh.1,aux hb hh.2⟩

end DryRay

namespace DryThirdMark
variable (H : DryThirdMark X D s t e z a b)
include H

lemma rev : DryThirdMark X D s t (-e) z b a :=
  ⟨H.toDryRay,H.hz,H.hb,H.ha,H.zb,H.za,H.face.rev,sign_neg H.sign,H.extra⟩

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
    H.unused_angle H.hz (outer_X H.ha) (outer_X H.hb) H.za H.zb H.extra⟩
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

end DryThirdMark
end

-- DryReach
section
/-- Two contacts of an inner point. -/
structure DryReach (X : Finset Pt) (D s t e : ℝ) (z a b : Pt) : Prop extends DryRay X D s t where
  hz : z ∈ lastLayer X D s
  solo : (shell (outer X D s) z s).card ≤ 1
  va : a ∈ active X D
  hb : b ∈ outer X D s
  za : dist z a = s
  zb : dist z b = t
  face : Spin e z a b
  sign : e^2=1

lemma DryRay.reach (G : DryRay X D s t)
    (hz : z ∈ lastLayer X D s) (ho : (shell (outer X D s) z s).card ≤ 1)
    (ha : a ∈ X) (hb : b ∈ outer X D s)
    (hza : dist z a = s) (hzb : dist z b = t) :
    ∃ e, DryReach X D s t e z a b := by
  have h : dist a b ≤ s := by
    apply G.cap _ ha _ (outer_X hb)
    intro hd
    exact (G.solo_opposite hz ho (G.pin_base ha (outer_X hb) hd) hza).ne hzb
  have hn : a ≠ b := by rintro rfl;exact G.lt.ne (hzb.symm.trans hza)
  obtain ⟨e,he,h⟩ := dir_of_ne (G.outer_insert hz ha hza hb h hn)
  exact ⟨e,G,hz,ho,last_pin hz ha hza,hb,hza,hzb,h,he⟩

namespace DryReach
variable (F : DryReach X D s t e z a b)
include F

lemma ha : a ∈ outer X D s := pin_outer F.va
lemma xa : a ∈ X := active_sub F.va
lemma xb : b ∈ X := outer_X F.hb
lemma xz : z ∈ X := last_X F.hz

lemma ab : dist a b ≤ s :=
  F.cap _ F.xa _ F.xb fun h => (F.solo_opposite F.hz F.solo (F.pin_base F.xa F.xb h) F.za).ne F.zb

lemma middle (hx : x ∈ outer X D s) (h : Spin e a x b) : MidRay e z a x b := by
  obtain ⟨h₁,h₂⟩ := F.arc_split F.ha F.hb F.xz (outer_X hx) F.face h
  exact ⟨F.sign,h₁,h₂,F.face,F.close_acute (F.lt.le.trans_eq F.za.symm) F.zb.ge F.ab⟩

lemma sweep (hx : x ∈ outer X D s) (h : Spin e a x b) (hxs : dist z x ≠ s) :
    ∃ u, Base (active X D) u a ∧ Base (active X D) u x ∧ Base (active X D) u b := by
  have H := F.middle hx h
  rcases mem_union.mp hx with hv|hr
  · obtain ⟨u,hu,hxu⟩ := active_support hv
    have hux := (dist_comm _ _).trans hxu
    have ht := F.cap_t F.xz (outer_X hx)
      ((F.rest_limit (last_rest F.hz) (outer_X hx)).lt_of_ne hxs)
    obtain ⟨hua,hub⟩ := F.bare_partner F.solo (F.ab.trans_lt F.gap).ne F.hz (outer_X hx) H F.xa F.xb (active_sub hu)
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

end DryReach
end

-- DryCross
section
namespace DryReach
variable (F : DryReach X D s t e z a b)
include F

lemma same_side (K : DryReach X D s t e z a c) (hbc : b ≠ c) :
    ∃ u, Base (active X D) u a ∧ Base (active X D) u b ∧ Base (active X D) u c := by
  rcases spin_cases F.sign (F.two_dirs F.xb K.xb F.zb K.zb hbc) with h|h
  · have hk := F.outer_trans F.hb K.xb F.xz F.xa h.rot F.face.rot.rot
    exact K.sweep F.hb hk.rot.rot (F.zb.trans_lt F.lt).ne
  have hk := F.outer_trans K.hb F.xb F.xz F.xa h.rot K.face.rot.rot
  obtain ⟨u,U,C,B⟩ := F.sweep K.hb hk.rot.rot (K.zb.trans_lt F.lt).ne
  exact ⟨u,U,B,C⟩

end DryReach

namespace DryRay
variable (G : DryRay X D s t)
include G

lemma disjoint_pair (hz : z ∈ lastLayer X D s) (ho : (shell (outer X D s) z s).card ≤ 1) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hc : c ∈ outer X D s) (hza : dist z a = t) (hzb : dist z b = t) (hzc : dist z c = t)
    (hac : a ≠ c) (hbc : b ≠ c) : dist a b ≠ D := by
  intro h
  have B := G.pin_base (outer_X ha) (outer_X hb) h
  by_cases k : z ∈ unused X D s
  · exact G.unused_three k B (G.pin_of hc) hza hzb hzc hac hbc
  have hr : z ∈ rim X D s := by
    by_contra h
    exact k (mem_sdiff.mpr ⟨last_rest hz,h⟩)
  obtain ⟨x,hh,h₀⟩ := G.single_contact (mem_sdiff.mpr ⟨hr,(mem_sdiff.mp hz).2⟩)
  have hx := linked_sub hh
  obtain ⟨i,F⟩ := G.reach hz ho (active_sub hx) ha h₀ hza
  obtain ⟨j,K⟩ := G.reach hz ho (active_sub hx) hb h₀ hzb
  obtain ⟨k,L⟩ := G.reach hz ho (active_sub hx) hc h₀ hzc
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (F.sign.trans L.sign.symm) with rfl|hi
  · obtain ⟨u,X₁,A,C⟩ := F.same_side L hac
    have hzu := G.cap_t (last_X hz) (active_sub A.left)
      ((G.rest_limit (last_rest hz) (active_sub A.left)).lt_of_ne fun k => (G.solo_opposite hz ho A k).ne hza)
    exact G.solo_triple X₁ h₀ hz A C B hac hza hzb hzc hzu
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (K.sign.trans L.sign.symm) with rfl|hj
  · obtain ⟨u,X₁,A,C⟩ := K.same_side L hbc
    have hzu := G.cap_t (last_X hz) (active_sub A.left)
      ((G.rest_limit (last_rest hz) (active_sub A.left)).lt_of_ne fun k => (G.solo_opposite hz ho A k).ne hzb)
    exact G.solo_triple X₁ h₀ hz A C B.flip hbc hzb hza hzc hzu
  obtain rfl := hi.trans hj.symm
  obtain ⟨u,X₁,A,C⟩ := F.same_side K B.ne
  exact G.no_triangle (active_sub A.left) (outer_X ha) (outer_X hb)
    (G.base_pin A) (G.base_pin C) (G.base_pin B)

lemma outer_t (hz : z ∈ lastLayer X D s) (ho : (shell (outer X D s) z s).card ≤ 1) : (shell (outer X D s) z t).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := choose_three h
  obtain ⟨ha,hza⟩ := mem_shell.mp ha
  obtain ⟨hb,hzb⟩ := mem_shell.mp hb
  obtain ⟨hc,hzc⟩ := mem_shell.mp hc
  have ha' := G.disjoint_pair hz ho ha hb hc hza hzb hzc ac bc
  have hb' := G.disjoint_pair hz ho ha hc hb hza hzc hzb ab bc.symm
  have hc' := G.disjoint_pair hz ho hb hc ha hzb hzc hza ab.symm ac.symm
  obtain ⟨e,H|H|H⟩ := middle_three (G.two_dirs (outer_X ha) (outer_X hb) hza hzb ab)
    (G.two_dirs (outer_X ha) (outer_X hc) hza hzc ac)
    (G.two_dirs (outer_X hb) (outer_X hc) hzb hzc bc)
    (G.close_acute hza.ge hzb.ge (G.cap _ (outer_X ha) _ (outer_X hb) ha'))
    (G.close_acute hza.ge hzc.ge (G.cap _ (outer_X ha) _ (outer_X hc) hb'))
    (G.close_acute hzb.ge hzc.ge (G.cap _ (outer_X hb) _ (outer_X hc) hc'))
  · exact G.no_middle H (outer_X ha) (outer_X hc) hz ho hb' hb hza hzb hzc
  · exact G.no_middle H (outer_X hb) (outer_X ha) hz ho (fun k => ha' ((dist_comm _ _).trans k))
      hc hzb hzc hza
  exact G.no_middle H (outer_X hc) (outer_X hb) hz ho (fun k => hc' ((dist_comm _ _).trans k))
    ha hzc hza hzb

lemma s_last (ha : a ∈ X) (hx : x ∈ lastLayer X D s)
    (hza : dist z a = s) (hzx : t ≤ dist z x) : 0 ≤ along z a x :=
  G.close_acute (G.lt.le.trans_eq hza.symm) hzx
    ((dist_comm _ _).trans_le (G.rest_limit (last_rest hx) ha))

end DryRay
end

-- DrySweep
section
lemma DryReach.other_side (F : DryReach X D s t e z a b)
    (K : DryReach X D s t (-e) z a c) : WideRay e z c a b := by
  apply F.wide F.wide_t_sq K.xb F.xb K.zb.ge F.zb.ge F.sign (spin_neg.mp K.face) F.face
  have h := spin_dot e z a c a b
  rw [along_last] at h
  have h₁ : 0 < along z a b := by
    have he := along_eq z a b
    rw [F.za,F.zb] at he
    linarith only [he,sq_cap F.ab,sq_pos_of_pos F.tpos]
  have h₂ : 0 ≤ along z a c := K.close_acute (K.lt.le.trans_eq K.za.symm) K.zb.ge K.ab
  exact pos_of_mul_pos_left (show 0 < e*turn z c b*dist z a^2 by
    rw [← h]
    exact add_pos_of_pos_of_nonneg (mul_pos (spin_neg.mp K.face) h₁) (mul_nonneg (le_of_lt F.face) h₂))
    (sq_nonneg _)

namespace DryReach
variable (F : DryReach X D s t e z a b)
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
  have hl := F.back_level F.hz B.flip F.za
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
    (F.s_last F.xa hx F.za hzx.ge)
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
      (F.close_acute (F.lt.le.trans_eq F.za.symm) F.zb.ge F.ab)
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
  obtain ⟨v,A,H,_⟩ := F.sweep (pin_outer B.right) h ((F.back_level F.hz B F.za).trans_lt F.lt).ne
  exact F.no_triangle (active_sub A.left) F.xa (active_sub B.right)
    (F.base_pin A) (F.base_pin H) (F.base_pin B)

lemma unique (H : DryReach X D s t f y a b) : z = y := by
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
  have H := MidRay.of F.sign F.face h (F.close_acute (F.lt.le.trans_eq F.za.symm) F.zb.ge F.ab)
    (F.s_last F.xa hx F.za hzx.ge)
  rcases mem_union.mp F.hb with hv|hr
  · obtain ⟨u,hu,hbu⟩ := active_support hv
    have hux := (F.bare_partner F.solo (F.inner_short F.xa hx) F.hz F.xb H F.xa (last_X hx) (active_sub hu) F.za' hzx.ge F.zb.le
      (F.rest_limit (last_rest F.hz) (active_sub hu)) ((dist_comm _ _).trans hbu)).2
    exact (mem_sdiff.mp (last_rest hx)).2 (mem_pin' (active_sub hu) (last_X hx) hux)
  obtain ⟨u,hu,_,_,hux⟩ := F.inner_focus H F.xa (last_X hx) F.hz hr F.za' hzx.ge
  exact F.lt.not_ge (hux.symm.trans_le ((dist_comm _ _).trans_le (F.last_limit hx (inner_rest hu))))

lemma division (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) :
    MidRay e z a x b ∨ MidRay e z x a b := by
  have h := F.inside hx hzx
  rcases spin_cases F.sign (F.side hx hzx) with k|k
  · exact .inl ⟨F.sign,k,h,F.face,F.close_acute (F.lt.le.trans_eq F.za.symm) F.zb.ge F.ab⟩
  exact .inr ⟨F.sign,k,F.face,h,F.close_acute hzx.ge F.zb.ge (F.rest_limit (last_rest hx) F.xb)⟩

lemma outside (H : MidRay e z x a b) (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) : dist u x = s ∧ dist u b = s := by
  have hu := active_sub B.left
  have hux := (dist_comm _ _).trans_le (F.rest_limit (last_rest hx) hu)
  have hl := F.rest_limit (last_rest F.hz) hu
  exact ⟨(F.s_center H hu (last_X hx) F.za (F.base_pin B) hzx.ge F.zb.ge hux hub hl).1,
    (F.s_center H.rev hu F.xb F.za (F.base_pin B) F.zb.ge hzx.ge hub hux hl).1⟩

end DryReach
end

-- DryLeaf
section
namespace DryRay
variable (G : DryRay X D s t)
include G

lemma shadow (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hx : x ∈ lastLayer X D s)
    (hy : y ∈ lastLayer X D s) (hza : dist z a = s)
    (hzx : dist z x = t) (hzy : dist z y = t)
    (B : Base (active X D) u a) (huy : dist u y = s)
    (hl : Spin e z a x) (hr : Spin e z x y) (he : e^2=1) : False := by
  have H := MidRay.of he hl hr (G.s_last ha hx hza hzx.ge) (G.s_last ha hy hza hzy.ge)
  have hzu := G.rest_limit (last_rest hz) (active_sub B.left)
  have hn := (active_ne_rest B.left (last_rest hz)).symm
  have h₁ := G.s_cast hza (G.base_pin B)
  have h₂ := ray_below G.tpos H.span.ac hzy.le hzu huy.ge
  exact (H.tight_force G.tpos (by linarith only [G.tight_t,hzu]) h₁ h₂ hzx.ge hn hzu G.lt.le).not_ge
    ((dist_comm _ _).trans_le (G.rest_limit (last_rest hx) (active_sub B.left)))

end DryRay

namespace DryReach
variable (F : DryReach X D s t e z a b)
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

end DryReach

lemma DryReach.ratio (F : DryReach X D s t e z a b) (hx : x ∈ X)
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

-- DrySlot
section
namespace JoinS
variable (J : JoinS X D s e z a b) (G : DryRay X D s t)
variable (hl : z ∈ lastLayer X D s)
include J G hl

lemma dry_angled (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) : turn z a x ≠ 0 := by
  intro h
  have hua := G.base_pin B
  have hux := (dist_comm _ _).trans_le (G.rest_limit (last_rest hx) (active_sub B.left))
  obtain ⟨hd,_⟩ := G.collapse J.za hzx hua hux h
    (G.s_last J.ha hx J.za hzx.ge)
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
      (G.close_acute (G.lt.le.trans_eq J.za.symm) (G.lt.le.trans_eq J.zb.symm) J.limit)
  have hr := along_eq z u b
  rw [J.zb,hd] at hr
  linarith only [hr,hp,sq_cap hub,sq_pos_of_pos (sub_pos.mpr G.gap)]

lemma dry_toward (hx : x ∈ X) (hzx : dist z x = t) (hn : turn z a x ≠ 0)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) (hux : dist u x ≤ s) :
    Spin e z a x := by
  refine (spin_cases J.sign hn).resolve_right ?_
  intro h
  have he : 0 < e*turn z x a := h
  have h₁ := along_eq z a x
  have h₂ := along_eq z a b
  rw [J.za,hzx] at h₁
  rw [J.za,J.zb] at h₂
  have h₃ := oriented_coords J.sign z x a
  have h₄ := oriented_coords J.sign z a b
  rw [hzx,J.za,along_commute z x a] at h₃
  rw [J.za,J.zb] at h₄
  have h₅ : s^2 ≤ 2*along z a b := by linarith only [sq_cap J.limit,h₂]
  have h₆ : e*turn z a b ≤ s^2 := le_of_sq_le_sq
    (by linarith only [h₄,sq_nonneg (along z a b)]) (sq_nonneg s)
  have h₇ : 0 < 2*along z a x+e*turn z x a := by
    by_contra! hn'
    have hs := G.positive
    have ht := G.tpos
    have ht' := (sq_lt_sq₀ (by have := G.pos;positivity) ht.le).mpr G.t_floor
    have hd : -(2*along z a x) < 0.4*s^2 := by
      linarith only [h₁,ht',G.strong_ratio,sq_cap (G.bound _ J.ha _ hx),sq_pos_of_pos G.pos]
    have ht₂ : 0.5*s^2 < t^2 := by
      linarith only [(sq_lt_sq₀ (by positivity) (by positivity)).mpr G.tight_t,sq_pos_of_pos ht]
    linarith only [h₃,mul_lt_mul_of_pos_right ht₂ (sq_pos_of_pos hs),
      (sq_le_sq₀ (show 0 ≤ e*turn z x a from le_of_lt h) (by linarith only [he,hn'])).mpr
        (show e*turn z x a ≤ -(2*along z a x) by linarith only [hn']),
      (sq_lt_sq₀ (show 0 ≤ -(2*along z a x) by linarith only [he,hn']) (by positivity)).mpr hd,
      pow_pos hs 4]
  have h₈ := spin_dot e z a x a b
  rw [along_last] at h₈
  have h₉ : Spin e z x b := by
    apply pos_of_mul_pos_left _ (sq_nonneg (dist z a))
    linarith only [h₈,mul_pos (show 0 < e*turn z a b from J.front) h₇,
      mul_le_mul_of_nonneg_left (h₆.trans h₅) (le_of_lt h)]
  have K := G.wide G.wide_t_sq hx J.hb hzx.ge (G.lt.le.trans_eq J.zb.symm) J.sign h J.front h₉
  exact G.small_center K.rev J.hb (active_sub B.left) J.zb J.za hzx.ge
    ((dist_comm _ _).trans_le J.limit) (G.rest_limit (last_rest hl) (active_sub B.left))
    (G.base_pin B) hub hux

lemma dry_aim (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) : Spin e z a x :=
  J.dry_toward G hl (last_X hx) hzx (J.dry_angled G hl hx hzx B hub) B hub
    ((dist_comm _ _).trans_le (G.rest_limit (last_rest hx) (active_sub B.left)))

end JoinS

structure DrySlot (X : Finset Pt) (D s t e : ℝ) (z a b p q : Pt) : Prop
    extends DryRay X D s t where
  hz : z ∈ lastLayer X D s
  joined : JoinS X D s e z a b
  skip : Jump (outer X D s) e a b p q

namespace DrySlot
variable (J : DrySlot X D s t e z a b p q)
include J

lemma rev : DrySlot X D s t (-e) z b a q p :=
  ⟨J.toDryRay,J.hz,J.joined.rev,J.skip.rev⟩

lemma pin : Base (active X D) p a :=
  ((J.base_outer J.joined.va).mp J.skip.start.toBase).flip

lemma edge_cap : dist p b ≤ s := by
  apply J.cap _ (active_sub J.pin.left) _ J.joined.hb
  intro h
  exact J.skip.not_bp ((J.base_outer J.pin.left).mpr
    (J.pin_base (active_sub J.pin.left) J.joined.hb h))

lemma aim (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) : Spin e z a x :=
  J.joined.dry_aim J.toDryRay J.hz hx hzx J.pin J.edge_cap

lemma inward (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) : MidRay e z a x b :=
  ⟨J.joined.sign,J.aim hx hzx,spin_neg.mp (J.rev.aim hx hzx),J.joined.front,
    J.close_acute (J.lt.le.trans_eq J.joined.za.symm)
      (J.lt.le.trans_eq J.joined.zb.symm) J.joined.limit⟩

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
  have hl := J.back_level J.hz J.pin.flip J.joined.za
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

end DrySlot
end

-- DrySeats
section
namespace DryReach
variable (F : DryReach X D s t e z a b)
include F

lemma side_pins (H : WideRay e z x a b) (hx : x ∈ X) (hzx : dist z x = t)
    (hax : dist a x ≤ s) (B : Base (active X D) p a)
    (hpb : dist p b ≤ s) (hpx : dist p x ≤ s) : dist p x = s ∧ dist p b = s := by
  have hp := active_sub B.left
  have hl := F.rest_limit (last_rest F.hz) hp
  exact ⟨F.wide_center H hp hx F.xb F.za (F.base_pin B) hzx F.zb hax hpx hpb hl,
    F.wide_center H.rev hp F.xb hx F.za (F.base_pin B) F.zb hzx F.ab hpb hpx hl⟩

lemma side_isolated (H : WideRay e z x a b) (hx : x ∈ X) (hzx : dist z x = t)
    (hax : dist a x ≤ s) (B : Base (active X D) p a)
    (hpb : dist p b ≤ s) (hpx : dist p x ≤ s)
    (ho : (shell (outer X D s) z s).card ≤ 1)
    : p ∈ tipsD X D := by
  obtain ⟨u,v⟩ := F.side_pins H hx hzx hax B hpb hpx
  refine mem_sdiff.mpr ⟨B.left,fun hh => ?_⟩
  obtain ⟨q,hq,hn⟩ := exists_mem_ne (show 1 < (shell X p D).card from (mem_heavy.mp hh).2) a
  obtain ⟨hq,hpq⟩ := mem_shell.mp hq
  have hd := (F.chord_height hx F.xb H.span.bc (active_ne_rest B.left (last_rest F.hz))
    u v hzx F.zb (by linarith only [F.base_pin B,dist_triangle p z a,F.za])
    ((dist_comm _ _).trans_le (F.back_level F.hz B.flip F.za))).1
  have hzq := F.next F.xz hq (F.rest_limit (last_rest F.hz) hq)
    (by linarith only [hd,hpq,dist_triangle p z q])
  exact hn (card_le_one.mp ho _ (mem_shell.mpr ⟨pin_outer (mem_pin' (active_sub B.left) hq hpq),hzq⟩)
    _ (mem_shell.mpr ⟨F.ha,F.za⟩))

end DryReach

lemma HighThird.dry_jump (G : HighThird X D s t) (J : Jump (outer X D s) e a b p q)
    (ha : a ∈ hubs X D) (hb : b ∈ hubs X D) (h : dist a b ≤ s) : False := by
  obtain ⟨m,u,v,i,j,F⟩ := G.bare_path
  have hk := (h.trans_lt G.gap).ne
  have hn := J.edge.ne
  have hf := G.jump_apart J
  simp only [F.hub_set,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
  · exact hn rfl
  · exact hk F.M.ua
  · exact hk F.M.uc
  · exact hk F.L.ua
  · exact hn rfl
  · exact hf ⟨_,F.M.U,F.M.V⟩
  · exact hk F.R.ua
  · exact hf ⟨_,F.M.V,F.M.U⟩
  · exact hn rfl
end

-- DryBand
section
structure DryBand (X : Finset Pt) (D s t e : ℝ) (z a b : Pt) : Prop
    extends DryReach X D s t e z a b where
  jump : ∃ p q, Jump (outer X D s) e a b p q
  second : 0 < tDegree X D s t z ∨
    ∃ x ∈ X, dist z x = t ∧ WideRay e z x a b ∧ dist a x ≤ s ∧ (shell (outer X D s) z s).card ≤ 1 ∧
      ∀ p q, Jump (outer X D s) e a b p q → dist p x ≤ s

namespace DryBand
variable (F : DryBand X D s t e z a b)
include F

lemma pin (J : Jump (outer X D s) e a b p q) : Base (active X D) p a :=
  ((F.base_outer F.va).mp J.start.toBase).flip

lemma cap_edge (J : Jump (outer X D s) e a b p q) : dist p b ≤ s := by
  have B := F.pin J
  exact F.cap _ (active_sub B.left) _ F.xb fun h =>
    J.not_bp ((F.base_outer B.left).mpr (F.pin_base (active_sub B.left) F.xb h))

lemma joined (J : Jump (outer X D s) e a b p q)
    (hy : y ∈ lastLayer X D s) (hya : dist y a = s) (hyb : dist y b = s) :
    dist p b = s ∧ (12*(s^2-t^2) ≤ 7*(D^2-s^2) →
      p ∈ tipsD X D) := by
  have B := F.pin J
  have hpb := F.cap_edge J
  rcases F.second with h|⟨x,hx,hzx,H,hax,ho,h⟩
  · obtain ⟨x,hx,hzx⟩ := tDegree_pos.mp h
    rcases F.division hx hzx with H|H
    · have hn := F.locked H hx hzx hy hya (F.lt.le.trans_eq hyb.symm)
      subst y
      exact (F.lt.ne (F.zb.symm.trans hyb)).elim
    exact ⟨(F.outside H hx hzx B hpb).2,fun hk => ((F.ratio (last_X hx) hzx H B hpb
      ((dist_comm _ _).trans_le (F.rest_limit (last_rest hx) (active_sub B.left)))).not_ge hk).elim⟩
  exact ⟨(F.side_pins H hx hzx hax B hpb (h _ _ J)).2,
    fun _ => F.side_isolated H hx hzx hax B hpb (h _ _ J) ho⟩

lemma thin (J : Jump (outer X D s) e a b p q) (h : t ≤ dist p b) :
    forkCost X D s t z ≤ 1 :=
  max_le le_rfl ((min_le_right _ _).trans (F.leaf (F.pin J) h (F.cap_edge J)))

lemma opposite (J : Jump (outer X D s) e a b p q) (E : OpenMark X D s t e y a b)
    (K : DryBand X D s t (-e) w b a) : False := by
  obtain ⟨hy,H,h⟩ := E
  obtain ⟨x,hx,hyx⟩ := tDegree_pos.mp h
  have L : DrySlot X D s t e y a b p q := ⟨F.toDryRay,hy,H,J⟩
  obtain ⟨hpb,h₁⟩ := F.joined J hy H.za H.zb
  obtain ⟨hqa,h₂⟩ := K.joined J.rev hy H.zb H.za
  have hr := L.squeeze hpb hqa hx hyx
  have ha := (F.hub_or F.va J.start.toBase F.bare_isolated).resolve_right
    (mem_sdiff.mp (h₁ hr)).2
  have hb := (F.hub_or K.va J.rev.start.toBase F.bare_isolated).resolve_right
    (mem_sdiff.mp (h₂ hr)).2
  exact F.dry_jump J ha hb F.ab

end DryBand
end

-- DryCharge
section
def dryBandWeight (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) : ℕ :=
  if DryBand X D s t e z a b then forkCost X D s t z else 0

def dryThirdWeight (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) : ℕ :=
  if DryThirdMark X D s t e z a b then 2 else 0

def dryJumpWeight (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :=
  dryThirdWeight X D s t e a b z + openWeight X D s t e a b z +
    dryBandWeight X D s t e a b z + dryBandWeight X D s t (-e) b a z

def dryBandSum (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :=
  ∑ z ∈ lastLayer X D s, dryBandWeight X D s t e a b z

lemma dryBandSum_cases (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    dryBandSum X D s t e a b = 0 ∨ ∃ z, DryBand X D s t e z a b ∧
      dryBandSum X D s t e a b = forkCost X D s t z :=
  marked_sum _ _ _ fun _ _ F K => F.unique K.toDryReach

lemma dryThirdSum_cases (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    (∑ z ∈ lastLayer X D s, dryThirdWeight X D s t e a b z) = 0 ∨
    ∃ z, DryThirdMark X D s t e z a b ∧
      (∑ u ∈ lastLayer X D s, dryThirdWeight X D s t e a b u) = 2 :=
  marked_sum _ _ _ fun _ _ F K => F.unique (unused_last K.hz) K.za.ge K.zb.ge

lemma dryJumpWeight_rev (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :
    dryJumpWeight X D s t (-e) b a z = dryJumpWeight X D s t e a b z := by
  have h₁ : DryThirdMark X D s t (-e) z b a ↔ DryThirdMark X D s t e z a b :=
    ⟨fun H => by simpa using H.rev,fun H => H.rev⟩
  have h₂ : OpenMark X D s t (-e) z b a ↔ OpenMark X D s t e z a b := by
    unfold OpenMark
    exact and_congr_right fun _ => and_congr ⟨fun H => by simpa using H.rev,fun H => H.rev⟩ .rfl
  simp only [dryJumpWeight,dryThirdWeight,openWeight,h₁,h₂,neg_neg]
  omega

lemma dryBandSum_limit (J : Jump (outer X D s) e a b p q) :
    dryBandSum X D s t e a b ≤ flagN (a ∈ active X D) + flagN (dist p b < t) := by
  rcases dryBandSum_cases X D s t e a b with h|⟨z,F,h⟩
  · rw [h];exact Nat.zero_le _
  rw [h,flagN_of F.va]
  rcases lt_or_ge (dist p b) t with k|k
  · rw [flagN_of k]
    exact fork_le _ _ _ _ _
  exact (F.thin J k).trans (Nat.le_add_right _ _)

lemma DryBand.open_limit (F : DryBand X D s t e z a b)
    (J : Jump (outer X D s) e a b p q) (E : OpenMark X D s t e y a b) :
    nodes X D s t y + forkCost X D s t z ≤ 2 := by
  have H : DrySlot X D s t e y a b p q := ⟨F.toDryRay,E.1,E.2.1,J⟩
  have h := (F.joined J E.1 E.2.1.za E.2.1.zb).1
  exact Nat.add_le_add ((min_le_right _ _).trans (H.leaf h)) (F.thin J (F.lt.le.trans_eq h.symm))
end

-- DryLimit
section
namespace DryThirdMark
variable (H : DryThirdMark X D s t e z a b)
include H

lemma no_band : dryBandSum X D s t e a b = 0 := by
  apply (dryBandSum_cases X D s t e a b).resolve_right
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

end DryThirdMark

lemma dryOpen_cost (J : Jump (outer X D s) e a b p q) (E : OpenMark X D s t e z a b) :
    nodes X D s t z + dryBandSum X D s t e a b + dryBandSum X D s t (-e) b a ≤ 2 := by
  rcases dryBandSum_cases X D s t e a b with h|⟨x,F,h⟩
  · rw [h,add_zero]
    rcases dryBandSum_cases X D s t (-e) b a with k|⟨y,K,k⟩
    · rw [k,add_zero];exact nodes_le _ _ _ _ _
    rw [k]
    exact K.open_limit J.rev ⟨E.1,E.2.1.rev,E.2.2⟩
  rw [h]
  rcases dryBandSum_cases X D s t (-e) b a with k|⟨y,K,_⟩
  · rw [k,add_zero];exact F.open_limit J E
  exact (F.opposite J E K).elim

lemma dryJumpWeight_bound (J : Jump (outer X D s) e a b p q) :
    (∑ z ∈ lastLayer X D s, dryJumpWeight X D s t e a b z) ≤
      flagN (a ∈ active X D) + flagN (b ∈ active X D) +
      flagN (dist p b < t) + flagN (dist q a < t) := by
  simp only [dryJumpWeight,sum_add_distrib]
  rw [← dryBandSum,← dryBandSum]
  rcases dryThirdSum_cases X D s t e a b with h|⟨z,H,h⟩
  · rw [h,zero_add]
    rcases openSum_cases X D s t e a b with k|⟨z,E,k⟩
    · rw [k,zero_add]
      have h₁ := dryBandSum_limit (t:=t) J
      have h₂ := dryBandSum_limit (t:=t) J.rev
      omega
    rw [k,flagN_of E.2.1.va,flagN_of E.2.1.vb]
    exact (dryOpen_cost J E).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  rw [h,H.no_band,H.rev.no_band,H.no_open]
  have h₁ := H.takes J
  have h₂ := H.rev.takes J.rev
  omega

def dryBandTotal (X : Finset Pt) (D s t e : ℝ) (z : Pt) :=
  ∑ m ∈ allJumps X D s e, dryJumpWeight X D s t e m.1 m.2 z

lemma dryBandTotal_rev (X : Finset Pt) (D s t e : ℝ) (z : Pt) :
    dryBandTotal X D s t (-e) z = dryBandTotal X D s t e z := by
  have h : allJumps X D s (-e) = (allJumps X D s e).image Prod.swap := by
    ext ⟨a,b⟩
    rw [mem_swap_image]
    exact ⟨fun h => by
      obtain ⟨ha,hb,p,q,J⟩ := mem_jumps.mp h
      exact mem_jumps.mpr ⟨hb,ha,q,p,by simpa using J.rev⟩,
      fun h => by
        obtain ⟨hb,ha,q,p,J⟩ := mem_jumps.mp h
        exact mem_jumps.mpr ⟨ha,hb,p,q,J.rev⟩⟩
  rw [dryBandTotal,h,sum_image (Prod.swap_injective.injOn)]
  exact sum_congr rfl fun _ _ => dryJumpWeight_rev _ _ _ _ _ _ _ _

lemma Top.dryBand_budget (T : Top X D s) (he : e^2 = 1) (t : ℝ) :
    (∑ z ∈ lastLayer X D s, dryBandTotal X D s t e z) ≤
      4*components X D + 2*(shortJumps (outer X D s) e t).card := by
  let C := outer X D s
  unfold dryBandTotal
  rw [sum_comm]
  have h : ∀ m ∈ allJumps X D s e,
      (∑ z ∈ lastLayer X D s, dryJumpWeight X D s t e m.1 m.2 z) ≤
        flagN (m.1 ∈ active X D) + flagN (m.2 ∈ active X D) +
          flagN (∃ p q, Jump C e m.1 m.2 p q ∧ dist p m.2 < t) +
          flagN (∃ p q, Jump C e m.1 m.2 p q ∧ dist m.1 q < t) := by
    intro m hm
    obtain ⟨_,_,p,q,J⟩ := mem_jumps.mp hm
    refine (dryJumpWeight_bound J).trans (Nat.add_le_add (Nat.add_le_add le_rfl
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

-- DryShare
section
lemma dryBand_at (J : Jump (outer X D s) f a b p q) (he : e^2=1) (t : ℝ) (z : Pt) :
    dryJumpWeight X D s t f a b z ≤ dryBandTotal X D s t e z := by
  have h : dryJumpWeight X D s t f a b z ≤ dryBandTotal X D s t f z :=
    single_le_sum (f:=fun m : Pt × Pt => dryJumpWeight X D s t f m.1 m.2 z)
      (fun _ _ => Nat.zero_le _) (J.mem J.edge.left J.edge.right)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (J.edge.sign.trans he.symm) with rfl|rfl
  · exact h
  rwa [dryBandTotal_rev] at h

lemma DryThirdMark.charge (H : DryThirdMark X D s t f z a b) (he : e^2=1) :
    2 ≤ dryBandTotal X D s t e z := by
  obtain ⟨p,q,J⟩ := H.jump
  apply le_trans _ (dryBand_at J he t z)
  rw [dryJumpWeight,dryThirdWeight,if_pos H]
  omega

lemma DryBand.charge (F : DryBand X D s t f z a b) (he : e^2=1) :
    forkCost X D s t z ≤ dryBandTotal X D s t e z := by
  obtain ⟨p,q,J⟩ := F.jump
  apply le_trans _ (dryBand_at J he t z)
  rw [dryJumpWeight,dryBandWeight,if_pos F]
  omega

lemma DrySlot.charge (H : DrySlot X D s t f z a b p q) (he : e^2=1) :
    nodes X D s t z ≤ dryBandTotal X D s t e z := by
  by_cases h : 0 < tDegree X D s t z
  · have h' : OpenMark X D s t f z a b := ⟨H.hz,H.joined,h⟩
    apply le_trans _ (dryBand_at H.skip he t z)
    rw [dryJumpWeight,openWeight,if_pos h']
    omega
  unfold nodes
  omega

namespace DryRay
variable (G : DryRay X D s t)
include G

lemma unused_charge (hz : z ∈ unused X D s) (he : e^2=1)
    (h₁ : 1 < (shell (outer X D s) z t).card) (h₂ : 0 < tDegree X D s t z) :
    2 ≤ dryBandTotal X D s t e z := by
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp h₁
  obtain ⟨ha,hza⟩ := mem_shell.mp ha
  obtain ⟨hb,hzb⟩ := mem_shell.mp hb
  obtain ⟨f,hf,h⟩ := dir_of_ne (G.two_dirs (outer_X ha) (outer_X hb) hza hzb hn)
  have H : DryThirdMark X D s t f z a b := ⟨G,hz,ha,hb,hza,hzb,h,hf,tDegree_pos.mp h₂⟩
  exact H.charge he

lemma unused_share (hz : z ∈ unused X D s) (he : e^2=1) :
    demand X D s t z + rebates X D s t z ≤ 4 + dryBandTotal X D s t e z := by
  have h : shell (outer X D s) z s = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact (G.unused_lt hz (outer_X (shell_sub ha))).ne (mem_shell.mp ha).2
  have hh := G.unused_charge hz he
  have hn : z ∉ singleEnd X D s := fun k => (mem_sdiff.mp hz).2 (single_sub k)
  have h' := shell_outer_last X D s t z
  change _ + tDegree X D s t z = _ at h'
  have h₁ := G.outer_t (unused_last hz) (G.no_s hz)
  rw [demand,h,card_empty,innerShare,if_neg hn]
  simp only [rebates,zeroT,oneT,mem_filter,hz,true_and,flagN]
  split_ifs <;> omega

end DryRay
end

-- DryPlain
section
lemma DryRay.angled (G : DryRay X D s t)
    (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hb : b ∈ outer X D s)
    (hza : dist z a = s) (hzb : dist z b = t) : turn z a b ≠ 0 := by
  by_cases h : dist a b = D
  · exact G.not_turned hz ha (outer_X hb) h hza hzb
  exact G.outer_insert hz ha hza hb (G.cap _ ha _ (outer_X hb) h)
    (by rintro rfl; exact G.lt.ne (hzb.symm.trans hza))

lemma DrySlot.fan (J : DrySlot X D s t e z a b p q) (G : DryRay X D s t)
    (hx : x ∈ outer X D s) (hzx : dist z x = t) : SameFan X D a x ∨ SameFan X D b x := by
  by_contra! h
  have h₁ := J.joined.dry_toward J.toDryRay J.hz (outer_X hx) hzx
    (G.angled J.hz J.joined.ha hx J.joined.za hzx) J.pin J.edge_cap
    (J.fan_cap J.pin (outer_X hx) h.1)
  have h₂ := J.joined.rev.dry_toward J.toDryRay J.hz (outer_X hx) hzx
    (G.angled J.hz J.joined.hb hx J.joined.zb hzx) J.rev.pin J.rev.edge_cap
    (J.fan_cap J.rev.pin (outer_X hx) h.2)
  exact J.between_skip J.skip.edge J.joined.xz hx h₁ (spin_neg.mp h₂)

namespace DryReach
variable (F : DryReach X D s t e z a b)
include F

lemma next_jump (ho : (shell (outer X D s) z s).card ≤ 1) (hn : ¬ SameFan X D a b) :
    ∃ p q, Jump (outer X D s) e a b p q :=
  (F.choice (fun _ hx h k => h.ab (card_le_one.mp ho _ (mem_shell.mpr ⟨F.ha,F.za⟩)
    _ (mem_shell.mpr ⟨hx,k⟩)))).resolve_right hn

lemma apart (K : DryReach X D s t f z a c) (hbc : b ≠ c)
    (L : Step (outer X D s) e a b) (M : Step (outer X D s) f a c) : f = -e := by
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp (K.sign.trans F.sign.symm)).resolve_left
  intro he
  subst f
  exact hbc (L.unique M)

lemma flat (K : DryReach X D s t (-e) z a c)
    (B : Base (active X D) p a) (hpb : dist p b ≤ s) (hpc : dist p c ≤ s) :
    tDegree X D s t z = 0 := by
  have H := F.other_side K
  obtain ⟨hc,hb⟩ := F.side_pins H K.xb K.zb K.ab B hpb hpc
  by_contra hn
  obtain ⟨x,hx,hzx⟩ := tDegree_pos.mp (Nat.pos_of_ne_zero hn)
  have hpx := (F.leaf_shape hx hzx B (F.lt.le.trans_eq hb.symm) hpb).1
  exact H.span.bc (HighRay.three_eq F.hz B.left (outer_ne_last K.hb hx).symm
    (outer_ne_last F.hb hx).symm hzx K.zb F.zb hpx hc hb)

lemma paired_mark (K : DryReach X D s t (-e) z a c)
    (h : ∃ p q, Jump (outer X D s) e a b p q) (hn : ¬ SameFan X D a c)
    (ho : (shell (outer X D s) z s).card ≤ 1) :
    DryBand X D s t e z a b := by
  refine ⟨F,h,.inr ⟨c,K.xb,K.zb,F.other_side K,K.ab,ho,?_⟩⟩
  intro p q J
  exact F.fan_cap ((F.base_outer F.va).mp J.start.toBase).flip K.xb hn

end DryReach

lemma DryBand.charge_pair (F : DryBand X D s t e z a b)
    (K : DryBand X D s t (-e) z a c) (hf : f^2=1) :
    2 ≤ dryBandTotal X D s t f z := by
  obtain ⟨_,_,J⟩ := F.jump
  obtain ⟨_,_,L⟩ := K.jump
  have h : 2 ≤ dryBandTotal X D s t e z := by
    apply le_trans _ (pay_pair (fun m : Pt × Pt => dryJumpWeight X D s t e m.1 m.2 z)
      (J.mem J.edge.left J.edge.right)
      (show (c,a) ∈ allJumps X D s e by simpa [allJumps] using L.rev.mem L.edge.right L.edge.left)
      (fun h => K.face.bc (congrArg Prod.fst h)))
    simp only [dryJumpWeight,dryBandWeight,if_pos F,if_pos K,forkCost]
    omega
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (F.sign.trans hf.symm) with rfl|rfl
  · exact h
  rwa [dryBandTotal_rev] at h

namespace DryRay
variable (G : DryRay X D s t)
include G

lemma no_bend (F : DryReach X D s t e z a b) (K : DryReach X D s t f z a c)
    (hbc : b ≠ c) (ho : (shell (outer X D s) z s).card ≤ 1)
    (hn : ¬ SameFan X D a b) (hn' : ¬ SameFan X D a c) (hl : r^2=1) :
    tDegree X D s t z = 0 ∧ 2 ≤ dryBandTotal X D s t r z := by
  obtain ⟨p,q,J⟩ := F.next_jump ho hn
  obtain ⟨u,v,L⟩ := K.next_jump ho hn'
  obtain rfl := F.apart K hbc J.edge L.edge
  have B := ((G.base_outer F.va).mp J.start.toBase).flip
  have F' : DryReach X D s t (- -e) z a b := by simpa using F
  exact ⟨F.flat K B (G.jump_cap J) (G.fan_cap B K.xb hn'),
    (F.paired_mark K ⟨_,_,J⟩ hn' ho).charge_pair (K.paired_mark F' ⟨_,_,L⟩ hn ho) hl⟩

lemma plain_one (hz : z ∈ singleEnd X D s) (hp : PlainEnd X D s t z)
    (he : e^2=1) (ho : (shell (outer X D s) z s).card ≤ 1) :
    2*(shell (outer X D s) z t).card + nodes X D s t z ≤ 2 + dryBandTotal X D s t e z := by
  obtain ⟨a,ha,hza⟩ := G.single_contact hz
  have hv := pin_outer (s:=s) (linked_sub ha)
  have hl := G.outer_t (single_last hz) ho
  by_cases h : 0 < (shell (outer X D s) z t).card
  · obtain ⟨b,hb⟩ := card_pos.mp h
    obtain ⟨f,F⟩ := G.reach (single_last hz) ho (outer_X hv) (shell_sub hb) hza (mem_shell.mp hb).2
    have hn := hp hv F.hb F.face.bc hza F.zb.ge
    by_cases k : 1 < (shell (outer X D s) z t).card
    · obtain ⟨c,hc,hcb⟩ := exists_mem_ne k b
      obtain ⟨g,K⟩ := G.reach (single_last hz) ho (outer_X hv) (shell_sub hc) hza (mem_shell.mp hc).2
      obtain ⟨h₁,h₂⟩ := G.no_bend F K hcb.symm ho hn (hp hv K.hb K.face.bc hza K.zb.ge) he
      rw [nodes,h₁]
      omega
    by_cases hx : 0 < tDegree X D s t z
    · have H : DryBand X D s t f z a b := ⟨F,F.next_jump ho hn,.inl hx⟩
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

end DryRay
end

-- DryTotal
section
lemma DryRay.gap_join (G : DryRay X D s t) (h : JoinS X D s e z a b)
    (hz : z ∈ singleEnd X D s) (hn : ¬ SameFan X D a b) :
    ∃ p q, DrySlot X D s t e z a b p q := by
  have H := (h.outer_or_fan hz).resolve_left hn
  rcases G.outer_paired.shared H with ⟨u,A,B⟩|⟨p,q,J⟩
  · exact (hn ⟨u,((G.base_outer h.va).mp A.toBase).flip,
      ((G.base_outer h.vb).mp B.toBase).flip⟩).elim
  exact ⟨p,q,G,single_last hz,h,J⟩

lemma DryRay.plain_share (G : DryRay X D s t) (hz : z ∈ lastLayer X D s)
    (hp : PlainEnd X D s t z) (he : e^2=1) :
    demand X D s t z + rebates X D s t z ≤ 4 + dryBandTotal X D s t e z := by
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

def dryCarry (X : Finset Pt) (D s t e : ℝ) (z : Pt) :=
  demand X D s t z + rebates X D s t z - (4+dryBandTotal X D s t e z)

def dryTotalCarry (X : Finset Pt) (D s t e : ℝ) :=
  ∑ z ∈ lastLayer X D s, dryCarry X D s t e z

lemma DryRay.unused_zero (G : DryRay X D s t) (hz : z ∈ unused X D s) (he : e^2=1) :
    dryCarry X D s t e z = 0 := Nat.sub_eq_zero_of_le (G.unused_share hz he)

lemma DryRay.total_eq (G : DryRay X D s t) (he : e^2=1) :
    dryTotalCarry X D s t e = ∑ z ∈ singleEnd X D s, dryCarry X D s t e z := by
  symm
  exact sum_subset single_last fun _ hx hy =>
    G.unused_zero ((last_cases hx).resolve_left hy) he

lemma HighThird.dryReserve (G : HighThird X D s t) (he : e^2=1) :
    2*(distMult X s+distMult X t)+4*(zeroT X X D s t).card+2*(oneT X X D s t).card+
        (vacantFrames X D s t e).card ≤
      4*(lastLayer X D s).card + 8*components X D + 4*(innerEnds X D s).card +
        2*(pinFrames X D s t e).card + dryTotalCarry X D s t e := by
  have h (z : Pt) (_ : z ∈ lastLayer X D s) :
      demand X D s t z + rebates X D s t z ≤ 4+dryBandTotal X D s t e z+dryCarry X D s t e z := by
    unfold dryCarry;omega
  have k := sum_le_sum h
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_rebates] at k
  have hh := G.outer_budget he
  rw [G.no_double G.height,card_empty] at hh
  have := G.sum_demand
  have := G.dryBand_budget he t
  unfold dryTotalCarry
  omega
end

-- DryShape
section
namespace DrySlot
variable (J : DrySlot X D s t e z a b p q)
include J

lemma backed (G : DryRay X D s t) (hx : x ∈ outer X D s) (hzx : dist z x = t)
    (h : Spin e z x a) (H : Base (active X D) u a) : Base (active X D) u x := by
  have h₁ := G.fan_cap H J.joined.hb (G.jump_apart J.skip)
  apply G.pin_base (active_sub H.left) (outer_X hx)
  by_contra k
  exact h.skew (J.joined.dry_toward J.toDryRay J.hz (outer_X hx) hzx
    (G.angled J.hz J.joined.ha hx J.joined.za hzx) H h₁
    (G.cap _ (active_sub H.left) _ (outer_X hx) k))

lemma terminal (G : DryRay X D s t) (hx : x ∈ outer X D s) (hzx : dist z x = t)
    (h : Spin e z x a) : a ∈ tipsD X D ∧ Base (active X D) p x := by
  have hb := J.backed G hx hzx h J.pin
  refine ⟨mem_sdiff.mpr ⟨J.joined.va,?_⟩,hb⟩
  intro ha
  obtain ⟨u,hu,v,hv,hn,hau,hav⟩ := hub_pair ha
  have U := (G.pin_base J.joined.ha hu hau).flip
  have V := (G.pin_base J.joined.ha hv hav).flip
  exact hn (G.common_unique U (J.backed G hx hzx h U) V (J.backed G hx hzx h V) h.bc.symm)

lemma side_choice (G : DryRay X D s t) (hx : x ∈ outer X D s) (hzx : dist z x = t) :
    (a ∈ tipsD X D ∧ Base (active X D) p x) ∨
    (b ∈ tipsD X D ∧ Base (active X D) q x) := by
  rcases spin_cases J.joined.sign (G.angled J.hz J.joined.ha hx J.joined.za hzx) with h|h
  · have k := (spin_cases J.joined.sign (G.angled J.hz J.joined.hb hx J.joined.zb hzx)).resolve_right
      (fun k => G.between_skip J.skip.edge (last_X J.hz) hx h k)
    exact .inr (J.rev.terminal G hx hzx (spin_neg.mpr k))
  exact .inl (J.terminal G hx hzx h)

end DrySlot

lemma dry_seat_hits (H : DryRay X D s t) (F : FanSeat X D s t u a z)
    (hz : z ∈ lastLayer X D s) (h : a ∈ tipsD X D ∨ z ∈ cornersY X D s) :
    2*(fanHits X D t u z).card ≤ seatPrice X D s t z (u,a) := by
  have h₁ : (fanHits X D t u z).card ≤ 2 :=
    circles_bound (active_ne_rest F.base.left (last_rest hz))
      (fun _ hx => (mem_fanHits.mp hx).2.1) (fun _ hx => (mem_fanHits.mp hx).2.2)
  simp only [seatPrice,if_pos F,seatBase,if_pos h,flagN]
  split <;> omega
end

-- DryFan
section
namespace DryReach
variable (F : DryReach X D s t e z a b)
include F

lemma seat (ho : (shell (outer X D s) z s).card ≤ 1)
    (U : Base (active X D) u a) (B : Base (active X D) u b) : FanSeat X D s t u a z := by
  apply F.fan_seat F.hz U B F.za F.zb
  rintro ⟨c,K⟩
  exact K.ne (card_le_one.mp ho _ (mem_shell.mpr ⟨F.ha,F.za⟩) _
    (mem_shell.mpr ⟨pin_outer K.vc,K.zc⟩))

lemma tip (U : Base (active X D) u a) (B : Base (active X D) u b) :
    Tip (active X D) e a u :=
  (U.flip.peer_tips F.sign).resolve_right fun H =>
    (F.partner U.flip).rot.rot.skew (H.last B F.face.bc.symm)

lemma diff (U : Base (active X D) u a) (B : Base (active X D) u b)
    (V : Base (active X D) v a) (hn : v ≠ u) : dist v b ≤ s :=
  F.cap _ (active_sub V.left) _ F.xb fun h => hn
    (F.common_unique V (F.pin_base (active_sub V.left) F.xb h) U B F.face.bc)

lemma reverse_side (U : Base (active X D) u a) (B : Base (active X D) u b)
    (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) :
    MidRay e z x a b := by
  apply (F.division hx hzx).resolve_left
  intro H
  exact (F.escape H hx hzx U).not_ge (F.gap.le.trans_eq (F.base_pin B).symm)

lemma hub_leaf (U : Base (active X D) u a) (B : Base (active X D) u b)
    (ha : a ∈ hubs X D) : tDegree X D s t z ≤ 1 := by
  by_cases h : 0 < tDegree X D s t z
  · obtain ⟨x,hx,hzx⟩ := tDegree_pos.mp h
    obtain ⟨v,V,hn⟩ := F.partner_two ha u
    have hl := F.diff U B V hn
    have hvb := (F.outside (F.reverse_side U B hx hzx) hx hzx V hl).2
    exact F.leaf V (F.lt.le.trans_eq hvb.symm) hl
  omega

lemma other_gap (U : Base (active X D) u a)
    (B : Base (active X D) u b) (ha : a ∈ hubs X D) (J : Jump (outer X D s) (-e) a c p q) :
    dist p b ≤ s := by
  have P := (F.base_outer F.va).mp J.start.toBase
  refine F.diff U B P.flip ?_
  rintro rfl
  exact (mem_sdiff.mp (F.is_tipD (F.tip U B) ((F.tip_outer F.va).mp J.start))).2 ha

end DryReach
end

-- DryBill
section
namespace DryReach
variable (F : DryReach X D s t e z a b)
include F

lemma one_bill (ho : (shell (outer X D s) z s).card ≤ 1) (hf : f^2=1) :
    nodes X D s t z ≤ dryBandTotal X D s t f z + seatSum X D s t z := by
  by_cases h : SameFan X D a b
  · obtain ⟨u,U,B⟩ := h
    have S := F.seat ho U B
    by_cases ha : a ∈ hubs X D
    · exact ((min_le_right _ _).trans (F.hub_leaf U B ha)).trans
        (S.paid_one.trans (Nat.le_add_left _ _))
    exact (nodes_le _ _ _ _ _).trans ((S.paid_two (.inl (mem_sdiff.mpr ⟨F.va,ha⟩))).trans
      (Nat.le_add_left _ _))
  by_cases h' : 0 < tDegree X D s t z
  · have M : DryBand X D s t e z a b := ⟨F,F.next_jump ho h,.inl h'⟩
    exact ((le_max_right _ _).trans (M.charge hf)).trans (Nat.le_add_right _ _)
  unfold nodes
  omega

lemma double_bill (K : DryReach X D s t e z a c) (hbc : b ≠ c)
    (ho : (shell (outer X D s) z s).card ≤ 1) :
    2 + nodes X D s t z ≤ seatSum X D s t z := by
  obtain ⟨u,U,B,C⟩ := F.same_side K hbc
  have S := F.seat ho U B
  have hb := S.as_hit B F.zb
  have hc := S.as_hit C K.zb
  by_cases h : a ∈ hubs X D
  · have := F.hub_leaf U B h
    have := S.twice hb hc hbc
    unfold nodes;omega
  have := S.four hb hc hbc (.inl (mem_sdiff.mpr ⟨F.va,h⟩))
  have := nodes_le X D s t z
  omega

lemma both_fans (K : DryReach X D s t (-e) z a c)
    (U : Base (active X D) u a) (B : Base (active X D) u b)
    (V : Base (active X D) v a) (C : Base (active X D) v c)
    (ho : (shell (outer X D s) z s).card ≤ 1) :
    2 + nodes X D s t z ≤ seatSum X D s t z := by
  have S := F.seat ho U B
  have R := K.seat ho V C
  have ht : tDegree X D s t z = 0 := by
    by_contra h
    obtain ⟨x,hx,hzx⟩ := tDegree_pos.mp (Nat.pos_of_ne_zero h)
    exact (F.reverse_side U B hx hzx).left.skew (spin_neg.mp (K.reverse_side V C hx hzx).left)
  rw [nodes,ht,min_eq_right (by decide : 0 ≤ 2),add_zero]
  by_cases hn : u = v
  · subst v
    exact S.paid_two (.inl (F.is_tipD (F.tip U B) (K.tip U C)))
  exact S.second R hn

lemma fan_jump (K : DryReach X D s t (-e) z a c)
    (U : Base (active X D) u a) (B : Base (active X D) u b)
    (hc : ¬ SameFan X D a c) (ho : (shell (outer X D s) z s).card ≤ 1) (hf : f^2=1) :
    2 + nodes X D s t z ≤ dryBandTotal X D s t f z + seatSum X D s t z := by
  have S := F.seat ho U B
  have J := K.next_jump ho hc
  by_cases h : a ∈ hubs X D
  · have hh := F.other_side K
    have M : DryBand X D s t (-e) z a c :=
      ⟨K,J,.inr ⟨b,F.xb,F.zb,hh.rev,F.ab,ho,fun _ _ H => F.other_gap U B h H⟩⟩
    obtain ⟨p,q,H⟩ := J
    have hi := K.flat (by simpa using F : DryReach X D s t (- -e) z a b)
      (M.pin H) (K.jump_cap H) (F.other_gap U B h H)
    have hk := M.charge hf
    unfold forkCost at hk
    have := S.paid_one
    unfold nodes;omega
  have hp := S.paid_two (.inl (mem_sdiff.mpr ⟨F.va,h⟩))
  by_cases h' : 0 < tDegree X D s t z
  · have M : DryBand X D s t (-e) z a c := ⟨K,J,.inl h'⟩
    have hk := M.charge hf
    unfold forkCost at hk
    omega
  unfold nodes;omega

lemma two_bill (K : DryReach X D s t r z a c) (hbc : b ≠ c)
    (ho : (shell (outer X D s) z s).card ≤ 1) (hf : f^2=1) :
    2 + nodes X D s t z ≤ dryBandTotal X D s t f z + seatSum X D s t z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (K.sign.trans F.sign.symm) with rfl|rfl
  · exact (F.double_bill K hbc ho).trans (Nat.le_add_left _ _)
  by_cases h : SameFan X D a b
  · obtain ⟨u,U,B⟩ := h
    by_cases k : SameFan X D a c
    · obtain ⟨v,V,C⟩ := k
      exact (F.both_fans K U B V C ho).trans (Nat.le_add_left _ _)
    exact F.fan_jump K U B k ho hf
  by_cases k : SameFan X D a c
  · obtain ⟨v,V,C⟩ := k
    exact K.fan_jump (by simpa using F) V C h ho hf
  obtain ⟨h₁,h₂⟩ := F.no_bend F K hbc ho h k hf
  unfold nodes;omega

end DryReach
end

-- DryCover
section
lemma DryRay.seat_cover (G : DryRay X D s t) (hz : z ∈ cornersY X D s) :
    2*(shell (outer X D s) z t).card ≤ seatSum X D s t z + 2*(unmet X D s t z).card := by
  let S := (fanDirs X D).filter fun m => FanSeat X D s t m.1 m.2 z
  let f := fun m : Pt × Pt => fanHits X D t m.1 z
  have h : shell (outer X D s) z t ⊆ S.biUnion f ∪ unmet X D s t z := by
    intro x hx
    by_cases k : CoveredT X D s t z x
    · obtain ⟨u,a,H,hu⟩ := k
      exact mem_union_left _ (mem_biUnion.mpr ⟨(u,a),mem_filter.mpr ⟨H.dir,H⟩,
        mem_fanHits.mpr ⟨outer_X (shell_sub hx),hu,(mem_shell.mp hx).2⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,k⟩)
  have h₁ := (card_le_card h).trans (card_union_le _ _)
  have h₂ : (S.biUnion f).card ≤ ∑ m ∈ S, (f m).card := card_biUnion_le
  have h₃ : 2*(∑ m ∈ S, (f m).card) ≤ seatSum X D s t z := by
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show S ⊆ fanDirs X D from filter_subset _ _)
      (f:=seatPrice X D s t z) (fun _ _ _ => Nat.zero_le _))
    apply sum_le_sum
    rintro ⟨u,a⟩ hu
    exact dry_seat_hits G (mem_filter.mp hu).2 (single_last (heavy_sub hz)) (.inr hz)
  omega

lemma DrySlot.not_fixed (J : DrySlot X D s t e z a b p q) :
    ¬∃ c, FixedCorner X D s p a c z := by
  rintro ⟨c,F⟩
  have hn := J.edge_cap
  have hbc : b ≠ c := by rintro rfl;exact J.gap.not_ge (F.ac.symm.trans_le hn)
  have h : ({a,b,c} : Finset Pt) ⊆ shell (active X D) z s := by
    rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_shell.mpr ⟨J.joined.va,J.joined.za⟩,mem_shell.mpr ⟨J.joined.vb,J.joined.zb⟩,
      mem_shell.mpr ⟨F.vc,F.zc⟩⟩
  have k := (card_le_card h).trans (J.rest_two J.joined.hz)
  simp [F.ne,J.joined.ne,hbc] at k

lemma DrySlot.unmet_empty (J : DrySlot X D s t e z a b p q)
    (G : DryRay X D s t) : unmet X D s t z = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  obtain ⟨hx,hzx⟩ := mem_shell.mp hx
  rcases J.side_choice G hx hzx with ⟨_,H⟩|⟨_,H⟩
  · exact hn ⟨p,a,J.fan_seat J.hz J.pin H J.joined.za hzx J.not_fixed,J.base_pin H⟩
  exact hn ⟨q,b,J.fan_seat J.hz J.rev.pin H J.joined.zb hzx J.rev.not_fixed,J.base_pin H⟩

namespace DryRay
variable (G : DryRay X D s t)
include G

lemma lone_pay (hz : z ∈ singleEnd X D s) (he : e^2=1)
    (ho : (shell (outer X D s) z s).card ≤ 1) : dryCarry X D s t e z ≤ seatSum X D s t z := by
  rw [dryCarry,single_charge hz]
  have hl := G.outer_t (single_last hz) ho
  by_cases h : 0 < (shell (outer X D s) z t).card
  · obtain ⟨a,ha,hza⟩ := G.single_contact hz
    obtain ⟨b,hb⟩ := card_pos.mp h
    have hx := active_sub (linked_sub ha)
    obtain ⟨f,F⟩ := G.reach (single_last hz) ho hx (shell_sub hb) hza (mem_shell.mp hb).2
    by_cases k : 1 < (shell (outer X D s) z t).card
    · obtain ⟨c,hc,hcb⟩ := exists_mem_ne k b
      obtain ⟨g,K⟩ := G.reach (single_last hz) ho hx (shell_sub hc) hza (mem_shell.mp hc).2
      have := F.two_bill K hcb.symm ho he
      omega
    have := F.one_bill ho he
    omega
  have := nodes_le X D s t z
  omega

lemma unfixed_pay (hz : z ∈ singleEnd X D s) (he : e^2=1) (hn : z ∉ fixedY X D s) :
    dryCarry X D s t e z ≤ seatSum X D s t z := by
  rcases le_or_gt (shell (outer X D s) z s).card 1 with h|h
  · exact G.lone_pay hz he h
  have hk := G.heavy_last hz h
  obtain ⟨a,b,J⟩ := G.choose_join hk he
  have hu : ¬SameFan X D a b := by
    rintro ⟨p,B,K⟩
    exact hn (mem_filter.mpr ⟨hk,p,a,b,J.fixed B K⟩)
  obtain ⟨p,q,H⟩ := G.gap_join J hz hu
  have h₁ := G.seat_cover hk
  rw [H.unmet_empty G,card_empty] at h₁
  rw [dryCarry,single_charge hz]
  have := H.charge he
  have := G.last_outer (single_last hz)
  omega

end DryRay
end

-- DryCorner
section
lemma DryReach.no_seam (F : DryReach X D s t e z a b) (U : Base (active X D) u a)
    (B : Base (active X D) u b) (J : Jump (outer X D s) e a c p q) : False := by
  have hp := (F.tip U B).unique ((F.tip_outer F.va).mp J.start)
  subst p
  exact (F.partner U.flip).rot.rot.skew (((F.tip_outer U.left).mp J.end_left).last B F.face.bc.symm)

lemma DrySlot.no_hub (J : DrySlot X D s t e z a b p q)
    (G : DryRay X D s t) (ha : a ∈ hubs X D)
    (hx : x ∈ outer X D s) (hzx : dist z x = t) (h : SameFan X D a x) : False := by
  obtain ⟨u,U,B⟩ := h
  obtain ⟨_,V⟩ := (J.side_choice G hx hzx).resolve_left (fun k => (mem_sdiff.mp k.1).2 ha)
  have huq : u ≠ q := by rintro rfl;exact G.jump_apart J.skip ⟨_,U,J.rev.pin⟩
  have hax : a ≠ x := by rintro rfl;exact G.lt.ne (hzx.symm.trans J.joined.za)
  have hbx : b ≠ x := by rintro rfl;exact G.lt.ne (hzx.symm.trans J.joined.zb)
  have hu := hub_of (active_sub U.left) J.joined.ha (outer_X hx) hax (G.base_pin U) (G.base_pin B)
  have hq := hub_of (active_sub V.left) J.joined.hb (outer_X hx) hbx
    (G.base_pin J.rev.pin) (G.base_pin V)
  have hv := hub_of (outer_X hx) (active_sub U.left) (active_sub V.left) huq
    (G.base_pin B.flip) (G.base_pin V.flip)
  have haq : a ≠ q := by rintro rfl;exact G.gap.not_ge ((G.base_pin J.rev.pin).symm.trans_le J.joined.limit)
  simp [G.bare_set ha hu hq U.ne.symm haq huq,hax.symm,B.ne.symm,V.ne.symm] at hv

namespace FanSeat
variable (F : FanSeat X D s t u a z) (G : DryRay X D s t)
include F G

lemma dry_opposite (ha : a ∈ hubs X D) (hz : z ∈ cornersY X D s) :
    ∃ v b, FixedCorner X D s v a b z ∧ u ≠ v := by
  obtain ⟨e,b,J⟩ := G.accompany hz F.base.right F.za
  by_cases h : SameFan X D a b
  · obtain ⟨v,V,B⟩ := h
    refine ⟨v,b,J.fixed V B,?_⟩
    rintro rfl
    exact G.lt.not_ge (J.zb.symm.trans_le (F.other J.hb (G.base_pin B) J.ne))
  obtain ⟨p,q,H⟩ := G.gap_join J (heavy_sub hz) h
  obtain ⟨x,hx,hux,hzx⟩ := F.exists_t
  have B := G.pin_base F.xu hx hux
  exact (H.no_hub G ha (pin_outer B.right) hzx ⟨u,F.base,B⟩).elim

lemma dry_blocks_solo (ha : a ∈ hubs X D) (hz : z ∈ cornersY X D s)
    (hy : y ∈ singleEnd X D s) (hya : dist y a = s) : y ∈ cornersY X D s := by
  obtain ⟨v,c,K,hn⟩ := F.dry_opposite G ha hz
  have V := G.pin_base K.xa K.xb K.ab
  have h₁ := G.contact K.hub V K.hz K.zb
  have h₂ := G.contact F.vu F.base (rim_sub (single_sub hy)) hya
  have h₃ := G.contact K.hub V (rim_sub (single_sub hy)) hya
  by_contra h
  have he : z = y := by
    refine F.excludes G.lt h₁ hn K.xc K.ac K.ne K.zc h₂ h₃ ?_
    intro b hb hub hab
    apply G.cap_t (rim_subset (single_sub hy)) hb
    refine (G.rest_limit (rim_sub (single_sub hy)) hb).lt_of_ne ?_
    intro hyb
    obtain ⟨_,J⟩ := G.join_s (rim_sub (single_sub hy)) F.base.right (mem_pin' F.xu hb hub)
      hab hya hyb
    exact h (J.corners hy)
  exact h (he ▸ hz)

end FanSeat
end

-- DryPrice
section
lemma DryRay.inside_price (G : DryRay X D s t) (ha : a ∈ hubs X D) :
    (∑ u ∈ shell (hubs X D) a D, insidePrice X D s t u a) ≤
      (shell (hubs X D) a D).card + 2 * flagN (2 ≤ (claimants X D s t a).card) := by
  by_cases h : ∃ u ∈ shell (hubs X D) a D, FrontSeat X D s t u a
  · obtain ⟨u,hu,z,hz,F⟩ := h
    obtain ⟨v,b,K,hn⟩ := F.dry_opposite G ha hz
    have h₁ := G.hubs_two a
    have h₂ : 2 ≤ (shell (hubs X D) a D).card :=
      one_lt_card.mpr ⟨u,hu,v,mem_shell.mpr ⟨K.hub,(dist_comm _ _).trans K.ab⟩,hn⟩
    have h₃ : (claimants X D s t a).card ≤ (shell (hubs X D) a D).card :=
      card_le_card (filter_subset _ _)
    have h₄ : (∑ v ∈ shell (hubs X D) a D, insidePrice X D s t v a) =
        2*(claimants X D s t a).card := by
      rw [claimants,← flags_card,Finset.mul_sum]
      refine sum_congr rfl fun v _ => ?_
      unfold insidePrice
      by_cases h : FrontSeat X D s t v a
      · rw [if_pos h,flagN_of h,mul_one]
      rw [if_neg h,flagN_off h,flagN_off (by
        rintro ⟨y,hy,H⟩
        exact h ⟨y,F.dry_blocks_solo G ha hz hy H.za,H⟩)]
      rfl
    unfold flagN
    split <;> omega
  have h₁ : (∑ u ∈ shell (hubs X D) a D, insidePrice X D s t u a) ≤
      ∑ _ ∈ shell (hubs X D) a D, 1 := by
    refine sum_le_sum fun u hu => ?_
    rw [insidePrice,if_neg (fun h' => h ⟨u,hu,h'⟩)]
    exact flagN_le _
  simp at h₁
  exact h₁.trans (Nat.le_add_right _ _)

lemma DryRay.seat_upper (G : DryRay X D s t) :
    (∑ o ∈ fanDirs X D, (basePrice X D s t o + 2 * flagN (EchoSeat X D s t o.1 o.2))) ≤
      2*(distMult (hubs X D) D + (claims X D s t).card +
        (occupied X D s t).card + (echoes X D s t).card) := by
  rw [sum_add_distrib,← mul_sum,flags_card,G.fanDirs_split,sum_union (fanDirs_disjoint X D),
    ← G.fanDirs_split]
  have t₁ : (∑ o ∈ terminalDirs X D, basePrice X D s t o) = 2*(occupied X D s t).card := by
    rw [occupied,← flags_card,mul_sum]
    exact sum_congr rfl fun o ho => if_pos (mem_terminalDirs.mp ho).2
  have t₂ : (∑ o ∈ links (hubs X D) (hubs X D) D, basePrice X D s t o) ≤
      2*distMult (hubs X D) D + 2*(claims X D s t).card := by
    have h := sum_le_sum (fun a ha => G.inside_price (a:=a) ha)
    rw [sum_add_distrib,← mul_sum,flags_card] at h
    rw [sum_links_right,← between_self _ G.pos]
    apply le_trans _ h
    exact le_of_eq (sum_congr rfl fun a ha => sum_congr rfl fun _ _ =>
      if_neg (fun h => (mem_sdiff.mp h).2 ha))
  unfold echoes
  omega

lemma DryRay.seat_and_arm (G : DryRay X D s t) (he : e^2=1) :
    2*(pinFrames X D s t e).card + (∑ z ∈ singleEnd X D s, seatSum X D s t z) ≤
      2*(2*distMult (hubs X D) D + (claims X D s t).card +
        (occupied X D s t).card + (echoes X D s t).card + (rises X D s t).card) := by
  have k (o : Pt × Pt) (_ : o ∈ fanDirs X D) :
      (∑ z ∈ singleEnd X D s, seatPrice X D s t z o) + 2*flagN (o ∈ outerUsed X D s t) ≤
        basePrice X D s t o + 2*flagN (EchoSeat X D s t o.1 o.2) := by
    by_cases h : o ∈ outerUsed X D s t
    · obtain ⟨ht,h'⟩ := mem_filter.mp h
      have hh := G.outer_seat (o:=o) h'
      obtain ⟨y,_,K⟩ := h'
      rw [hh,flagN_of h,basePrice,if_pos (mem_terminalDirs.mp ht).2,
        flagN_of (show SeatUsed X D s t o.1 o.2 from ⟨y,K⟩)]
      omega
    rw [flagN_off h,mul_zero,add_zero]
    exact G.seat_price o
  have hh := sum_le_sum k
  have hh' : (fanDirs X D).filter (fun o => o ∈ outerUsed X D s t) = outerUsed X D s t := by
    ext o
    rw [mem_filter]
    exact and_iff_right_of_imp (fun h => (mem_terminalDirs.mp (mem_filter.mp h).1).1)
  rw [sum_add_distrib,← mul_sum,flags_card,hh',sum_comm] at hh
  have h₁ := G.arm_total he
  unfold seatSum
  have h₂ : (∑ o ∈ fanDirs X D, (basePrice X D s t o + 2 * flagN (EchoSeat X D s t o.1 o.2))) ≤
      2*(distMult (hubs X D) D + (claims X D s t).card +
        (occupied X D s t).card + (echoes X D s t).card) := by
    exact G.seat_upper
  omega
end

-- DrySide
section
namespace FixedCorner
variable (F : FixedCorner X D s a b c z)
include F

lemma dry_adjacent (G : DryRay X D s t) (hy : y ∈ X) (hay : dist a y = s)
    (hzy : dist z y = t) (h : dist b y ≤ dist c y)
    (hv : v ∈ X) (hbv : dist b v = D) (hn : v ≠ a) : dist v y = D := by
  by_contra hf
  have hcv : dist c v ≤ s := by
    apply G.cap c F.xc v hv
    exact fun h => G.no_four F.xa hv F.xb F.xc hn.symm F.ne F.ab F.ac
      ((dist_comm _ _).trans hbv) ((dist_comm _ _).trans h)
  have hvy := G.cap v hv y hy hf
  have hby := F.near_end hy h hzy G.toHighThird
  have hb := along_eq a b y
  have hk := along_eq a b v
  rw [F.ab,hay] at hb
  rw [F.ab,hbv] at hk
  have hv₂ := coords a b v
  have hu₂ := coords a b y
  rw [F.ab] at hv₂
  rw [F.ab,hay] at hu₂
  have hp := F.proj_pos
  have hq := mul_pos (sq_pos_of_pos (dist_pos.mpr F.az))
    (sub_pos.mpr ((sq_lt_sq₀ F.positive.le F.pos.le).mpr F.gap))
  have hu : 0 < along a b y := by
    linarith only [hb,sq_cap hby,sq_pos_of_pos F.pos]
  have hu' : 0 < D^2-along a b y := by
    linarith only [hb,sq_nonneg (dist b y),(sq_lt_sq₀ F.positive.le F.pos.le).mpr F.gap]
  have hk' : 0 < along a b v := by
    linarith only [hk,sq_pos_of_pos (dist_pos.mpr hn.symm)]
  refine corner_roof F.pos F.positive F.gap hp hq hu hu₂ ?_ (F.corner_near_side hay h)
    F.slack (corner_floor F.pos hp hq hu' hk' ?_ (F.supports hv hbv hn hcv) ?_)
  · have hh := along_eq a z y
    have hd := coord_dot a b z y
    rw [hay,hzy] at hh
    rw [F.ab] at hd
    have hj : 0 < 2*s-D := by linarith only [F.high,F.pos]
    have hl : (D-s)^2 ≤ along a b z-along a z y := by
      linarith only [F.proj_b,hh,(sq_le_sq₀ hj.le G.tpos.le).mpr G.height]
    linarith only [hd,mul_le_mul_of_nonneg_left hl (sq_nonneg D)]
  · linarith only [hv₂,congrArg (fun m => D^2*m) hk,sq_nonneg (along a b v)]
  have hh := along_eq a v y
  rw [hay] at hh
  have h' : along a b v ≤ along a v y := by linarith only [hk,hh,sq_cap hvy]
  have hd := coord_dot a b v y
  rw [F.ab] at hd
  linarith only [hd,mul_le_mul_of_nonneg_left h' (sq_nonneg D)]

lemma dry_terminal (G : DryRay X D s t) (hy : y ∈ X) (hay : dist a y = s)
    (hzy : dist z y = t) (h : dist b y ≤ dist c y)
    (hk : ¬ CoveredT X D s t z y) : b ∈ tipsD X D := by
  refine mem_sdiff.mpr ⟨F.vb,fun hb => ?_⟩
  obtain ⟨v,hv,hn⟩ := exists_mem_ne (show 1 < (shell X b D).card from (mem_heavy.mp hb).2) a
  obtain ⟨hv,hbv⟩ := mem_shell.mp hv
  exact hk (F.covers G.toThird hy hzy hv hbv hn (F.dry_adjacent G hy hay hzy h hv hbv hn))

end FixedCorner
end

-- DryDebt
section
lemma DryRay.debt_use (G : DryRay X D s t) (hA : A ⊆ X)
    (hz : z ∈ fixedY X D s) (hy : y ∈ debts X A D s t z) :
    ∃ m ∈ middleTargets X D s t ∪ wayDirs X A D s t, DebtUse X D s t (z,y) m := by
  obtain ⟨_,a,b,c,F⟩ := mem_filter.mp hz
  obtain ⟨hy,hk⟩ := mem_filter.mp hy
  obtain ⟨hy,hzy⟩ := mem_shell.mp hy
  by_cases h : dist a y = D
  · have hn : y ∉ visible X a D := fun hv => G.lt.ne (hzy.symm.trans (F.end_s hv))
    have hm := mem_middleD.mpr ⟨hA hy,h,hn⟩
    have H : y ∈ middleHits X D s t a := mem_filter.mpr ⟨hm,b,c,z,F,hzy⟩
    exact ⟨(a,y),mem_union_left _ (mem_middleTargets.mpr ⟨F.hub,H⟩),.inl ⟨rfl,hm,b,c,F⟩⟩
  have hay := F.last_level G.toHighThird (hA hy) hzy h
  rcases le_total (dist b y) (dist c y) with h|h
  · have W : Way X D s t a b c z y := ⟨F,F.dry_terminal G (hA hy) hay hzy h hk,
      hA hy,hay,hzy,h,hk⟩
    exact ⟨(a,b),mem_union_right _ (mem_filter.mpr ⟨W.dir,c,z,y,W,hy⟩),.inr ⟨c,W⟩⟩
  have W : Way X D s t a c b z y := ⟨F.swap,F.swap.dry_terminal G (hA hy) hay hzy h hk,
    hA hy,hay,hzy,h,hk⟩
  exact ⟨(a,c),mem_union_right _ (mem_filter.mpr ⟨W.dir,b,z,y,W,hy⟩),.inr ⟨b,W⟩⟩

lemma DryRay.debt_total (G : DryRay X D s t) (hA : A ⊆ X) :
    (∑ z ∈ fixedY X D s, (debts X A D s t z).card) ≤ middleTotal X D s t + (wayDirs X A D s t).card := by
  let S := (fixedY X D s ×ˢ A).filter fun o => o.2 ∈ debts X A D s t o.1
  have hh : S.card = ∑ z ∈ fixedY X D s, (debts X A D s t z).card := by
    simp only [S,card_filter,sum_product]
    refine sum_congr rfl fun z _ => ?_
    change (∑ y ∈ A, if y ∈ debts X A D s t z then 1 else 0) = _
    rw [← card_filter]
    have h : A.filter (fun y => y ∈ debts X A D s t z) = debts X A D s t z := by
      ext y
      rw [mem_filter]
      exact and_iff_right_of_imp fun h => shell_sub (mem_filter.mp h).1
    rw [h]
  rw [← hh,← middleTargets_card]
  apply le_trans _ (card_union_le _ _)
  apply relation_bound (DebtUse X D s t)
  · rintro ⟨z,y⟩ h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact G.debt_use hA (mem_product.mp h).1 h'
  exact fun _ _ _ _ _ _ F K => F.unique K
end

-- DryBudget
section
namespace DryRay
variable (G : DryRay X D s t)
include G

lemma fixed_pay (hz : z ∈ fixedY X D s) (e : ℝ) :
    dryCarry X D s t e z ≤ seatSum X D s t z +
      ((debts X X D s t z).card + (debts X (outer X D s) D s t z).card) := by
  have h := fixedY_sub hz
  have hy := heavy_sub h
  have hh := G.seat_cover h
  have := G.last_outer (single_last hy)
  have := debts_split X D s t z
  change _ ≤ _ + (_ + (unmet X D s t z).card)
  rw [dryCarry,single_charge hy,nodes,tDegree]
  omega

lemma dryCarry_total (he : e^2=1) :
    dryTotalCarry X D s t e ≤ (∑ z ∈ singleEnd X D s, seatSum X D s t z) +
      (2*middleTotal X D s t + (wayDirs X X D s t).card + (wayDirs X (outer X D s) D s t).card) := by
  let f := fun z => (debts X X D s t z).card + (debts X (outer X D s) D s t z).card
  have h (z : Pt) (hz : z ∈ singleEnd X D s) :
      dryCarry X D s t e z ≤ seatSum X D s t z + if z ∈ fixedY X D s then f z else 0 := by
    split
    · next h => exact G.fixed_pay h e
    next h => rw [add_zero];exact G.unfixed_pay hz he h
  have h₁ : (singleEnd X D s).filter (fun z => z ∈ fixedY X D s) = fixedY X D s := by
    ext z
    rw [mem_filter]
    exact and_iff_right_of_imp fun h => heavy_sub (fixedY_sub h)
  rw [G.total_eq he]
  apply le_trans (sum_le_sum h)
  rw [sum_add_distrib,← sum_filter,h₁]
  unfold f
  rw [sum_add_distrib]
  have := G.debt_total (Subset.refl X)
  have := G.debt_total (show outer X D s ⊆ X from outer_X)
  omega

lemma raw_budget (he : e^2=1) :
    2*(distMult X s+distMult X t)+4*(zeroT X X D s t).card+2*(oneT X X D s t).card+
        (vacantFrames X D s t e).card + 2*lostMiddle X D s t + 2*(terminalDirs X D).card ≤
      4*X.card + 2*(claims X D s t).card + 2*(occupied X D s t).card +
        (wayDirs X X D s t).card + (wayDirs X (outer X D s) D s t).card := by
  have := G.dryReserve he
  have := G.dryCarry_total he
  have := G.seat_and_arm he
  have h := G.echo_total
  have := G.terminal_count
  have := G.hub_edges
  have := G.hub_bound
  have h' := last_card X D s
  rw [outer_card] at h'
  unfold extrasD at h
  omega

end DryRay

lemma DryRay.budget (G : DryRay X D s t) (he : e^2=1) :
    2*(distMult X s+distMult X t)+4*(zeroT X X D s t).card+2*(oneT X X D s t).card+
        (vacantFrames X D s t e).card + 2*lostMiddle X D s t ≤
      4*X.card + 2*(claims X D s t).card +
        (clashes X X D s t).card + (clashes X (outer X D s) D s t).card := by
  have := G.raw_budget he
  have := clash_bound X X D s t
  have := clash_bound X (outer X D s) D s t
  omega

lemma DryRay.loss_limit (G : DryRay X D s t) :
    2 + 2*(zeroT X X D s t).card + (oneT X X D s t).card + lostMiddle X D s t ≤
      (claims X D s t).card + (clashes X X D s t).card := by
  have := G.budget (show (1:ℝ)^2=1 by norm_num)
  have := G.many
  have := G.many_t
  have := card_le_card (clash_le (D:=D) (s:=s) (t:=t) (show outer X D s ⊆ X from outer_X))
  omega
end

-- DryChosen
section
lemma DryRay.claim_pair (G : DryRay X D s t) (ha : a ∈ claims X D s t) :
    ∃ u v, FanEnds X D s a u v ∧ FrontSeat X D s t u a ∧ FrontSeat X D s t v a ∧
      u ∈ hubs X D ∧ v ∈ hubs X D := by
  obtain ⟨ha,h⟩ := mem_filter.mp ha
  obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp h
  obtain ⟨hu,F⟩ := mem_filter.mp hu
  obtain ⟨hv,K⟩ := mem_filter.mp hv
  obtain ⟨hu,hau⟩ := mem_shell.mp hu
  obtain ⟨hv,hav⟩ := mem_shell.mp hv
  exact ⟨u,v,G.fan_hubs hu hv (hubs_X ha) hau hav hn,F,K,hu,hv⟩

lemma FanEnds.dry_forward (L : FanEnds X D s a u v) (G : DryRay X D s t)
    (h : FrontSeat X D s t v a) :
    ∃ b z, FixedCorner X D s u a b z ∧ FanSeat X D s t v a z := by
  obtain ⟨z,hz,F⟩ := h
  obtain ⟨w,b,K,hn⟩ := F.dry_opposite G L.vu hz
  have hw : w ∈ visible X a D := G.hub_visible K.hub ((dist_comm _ _).trans K.ab)
  obtain rfl := (L.cases hw).resolve_right hn.symm
  exact ⟨b,z,K,F⟩

lemma FixedCorner.dry_forward (F : FixedCorner X D s u a b z) (G : DryRay X D s t)
    (K : FanSeat X D s t v a z) (hn : u ≠ v) (hx : x ∈ X) (hvx : dist v x = D)
    (hzx : dist z x = t) : dist u x = s := by
  apply F.last_level G.toHighThird hx hzx
  intro hux
  refine G.no_four F.xa K.xu F.xb hx hn ?_ F.ab hux K.ua hvx
  exact fun h => G.lt.ne (hzx.symm.trans (h ▸ F.zb))

lemma DryRay.chosen (G : DryRay X D s t) :
    ∃ a b c z y, FixedCorner X D s a b c z ∧ y ∈ X ∧ dist a y = s ∧ dist z y = t := by
  rcases (Nat.add_pos_iff_pos_or_pos.mp (show 0 < (claims X D s t).card +
    (clashes X X D s t).card by have := G.loss_limit;omega)) with h|h
  · obtain ⟨a,ha⟩ := card_pos.mp h
    obtain ⟨u,v,L,_,hv,_,_⟩ := G.claim_pair ha
    obtain ⟨b,z,F,K⟩ := L.dry_forward G hv
    obtain ⟨x,hx,hvx,hzx⟩ := K.exists_t
    exact ⟨u,a,b,z,x,F,hx,F.dry_forward G K L.ne hx hvx hzx,hzx⟩
  obtain ⟨o,ho⟩ := card_pos.mp h
  obtain ⟨_,c,z,y,H,_⟩ := mem_filter.mp (mem_inter.mp ho).2
  exact ⟨o.1,o.2,c,z,y,H.toFixedCorner,H.hy,H.ay,H.zy⟩

lemma DryRay.has_fixed (G : DryRay X D s t) : (fixedHubs X D s).Nonempty := by
  obtain ⟨a,_,_,_,_,F,_⟩ := G.chosen
  exact ⟨a,F.marked⟩
end

-- DryBounds
section
lemma FixedCorner.dry_bound (F : FixedCorner X D s a b c z) (G : DryRay X D s t)
    (hy : y ∈ X) (hay : dist a y = s) (hzy : dist z y = t) : s*dist a z < 2*(s^2-t^2) := by
  have h₁ := along_eq a b y
  have h₂ := along_eq a c y
  have h₃ := along_eq a z y
  rw [F.ab,hay] at h₁
  rw [F.ac,hay] at h₂
  rw [hay,hzy] at h₃
  have h₄ : D*s ≤ along a b y + along a c y := by
    have h : dist b y^2 + dist c y^2 ≤ D^2+s^2 := by
      rcases le_total (dist b y) (dist c y) with h|h
      · linarith only [sq_cap (F.near_end hy h hzy G.toHighThird),sq_cap (F.bound _ F.xc _ hy)]
      exact add_le_add (sq_cap (F.bound _ F.xb _ hy)) (sq_cap (F.swap.near_end hy h hzy G.toHighThird))
    linarith only [h₁,h₂,h,sq_nonneg (D-s)]
  have h₅ : 0 < along a z y := by
    linarith only [h₃,(sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt,sq_nonneg (dist a z)]
  have hr := dist_pos.mpr F.az
  have hs : 0.7*D < s := (sq_lt_sq₀ (by have := F.pos;positivity) G.positive.le).mp
    (by linarith only [G.strong_ratio,sq_pos_of_pos G.pos])
  have hk : 2*dist a z < s := by linarith only [hs,F.fixed_width,F.pos]
  apply lt_of_mul_lt_mul_left _ (mul_pos G.pos hr).le
  linarith only [F.proj_both y,mul_lt_mul_of_pos_right F.axial h₅,
    mul_le_mul_of_nonneg_left h₄ (sq_nonneg (dist a z)),congrArg (fun m => D*dist a z*m) h₃,
    mul_lt_mul_of_pos_left hk (mul_pos G.pos (sq_pos_of_pos hr))]
end

-- DryScale
section
namespace DryRay
variable (G : DryRay X D s t)
include G

lemma scale : s*(D-s) < 2*(s^2-t^2) := by
  obtain ⟨_,_,_,_,_,F,hy,h,h'⟩ := G.chosen
  exact (mul_lt_mul_of_pos_left F.radial G.positive).trans (F.dry_bound G hy h h')

lemma wide_gap : 7*(D-s) < 6*(D-t) := by
  apply lt_of_mul_lt_mul_left _ G.positive.le
  linarith only [G.scale,mul_pos G.positive (sub_pos.mpr G.lt),sq_pos_of_pos (sub_pos.mpr G.lt)]

lemma fixed_empty (F : FixedCorner X D s a b c z) : middleD X D a = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have h := F.cap_middle G.toThird hx
  have k := dist_triangle a z x
  rw [(mem_middleD.mp hx).2.1] at k
  linarith only [h,k,G.wide_gap,F.thin.fraction]

lemma no_extra (F : FixedCorner X D s a b c z) (hx : x ∈ X) (hax : dist a x = D) :
    x = b ∨ x = c := by
  by_contra! h
  exact (notMem_empty x) (G.fixed_empty F ▸ F.ends.middle hx hax h.1 h.2)

lemma has_thin (M : Minimal X l) : Thin D s l := by
  obtain ⟨_,_,_,_,_,F,_⟩ := G.chosen
  exact F.thin.smaller M.pos (M.le F.xa F.xz F.az)

lemma thin_gap (M : Minimal X l) : l < D-t := by
  linarith only [G.wide_gap,(G.has_thin M).fraction]

lemma few_extras : middleTotal X D s t = 0 := by
  refine sum_eq_zero fun a _ => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
  intro x hx
  obtain ⟨hm,_,_,_,F,_⟩ := mem_filter.mp hx
  exact (notMem_empty x) (G.fixed_empty F ▸ hm)

lemma forced (M : Minimal X l) (hb : b ∈ X) (hw : w ∈ rest X D) (hab : dist a b = D)
    (haw : dist a w = l) : dist w b = s :=
  G.next (rest_sub hw) hb (G.rest_limit hw hb)
    (by linarith only [G.thin_gap M,hab,haw,dist_triangle a w b])

lemma shortest_corner (M : Minimal X l) (L : FanEnds X D s a b c) (hw : w ∈ rest X D)
    (haw : dist a w = l) : FixedCorner X D s a b c w :=
  ⟨G.toTop,L.xu,L.xa,L.xc,L.ne,L.ua,L.uc,hw,
    G.forced M L.xa hw L.ua haw,G.forced M L.xc hw L.uc haw⟩

end DryRay
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

open Real
-- DryWay
section
namespace Way
variable (F : Way X D s t a b c z y)
include F

lemma dry_across (G : DryRay X D s t) : 0 < turn b z a * turn b z y := by
  have hy := along_eq a b y
  have hu₂ := coords a b y
  have hz := coords a b z
  rw [F.ab,F.ay] at hy hu₂
  rw [F.ab] at hz
  have hu : 0 < along a b y := by
    linarith only [hy,sq_cap (F.near_end F.hy F.near F.zy G.toHighThird),
      sq_pos_of_pos F.pos]
  have hp : D*(D-s) < along a b z := by
    linarith only [F.proj_b,(sq_lt_sq₀ (sub_pos.mpr F.gap).le dist_nonneg).mpr F.radial]
  have hp' : along a b z < D^2 := by
    linarith only [F.proj_b,F.gap_sq,sq_pos_of_pos F.positive]
  have hh := along_eq a z y
  have hd := coord_dot a b z y
  rw [F.ay,F.zy] at hh
  rw [F.ab] at hd
  have hj : 0 < 2*s-D := by linarith only [F.high,F.pos]
  have hl : (D-s)^2 ≤ along a b z-along a z y := by
    linarith only [F.proj_b,hh,(sq_le_sq₀ hj.le G.tpos.le).mpr G.height]
  have h₁ : along a b z*(D^2-along a b y)-turn a b z*turn a b y ≥ D^2*(D-s)^2 := by
    linarith only [hd,mul_le_mul_of_nonneg_left hl (sq_nonneg D)]
  have h₃ : turn a b z^2 = (along a b z-D*(D-s))*(2*D^2-along a b z-D*(D-s)) := by
    linarith only [hz,congrArg (fun w => D^2*w) F.proj_b]
  have k := way_roof F.pos F.positive F.gap hp hp' hu hu₂ h₁ (F.corner_near_side F.ay F.near) h₃
  have hc := coord_cross b a z y
  rw [turn_rev b a z,turn_rev b a y,dist_comm b a,F.ab] at hc
  have h₄ := backward_coords a b z
  have h₅ := backward_coords a b y
  rw [F.ab] at h₄ h₅
  rw [← turn_cycle a b z]
  apply pos_of_mul_pos_right _ (sq_nonneg D)
  linarith only [k,congrArg (fun w => turn a b z*w) hc,
    congrArg (fun w => turn a b z*turn a b y*w) h₄,congrArg (fun w => turn a b z^2*w) h₅]

lemma dry_opposite (G : DryRay X D s t) (W : FanSeat X D s t a b w) :
    turn b z w * turn b z y < 0 := by
  have M := F.contact F.hub F.ends.U F.hz F.zb
  have h₀ := (W.other F.xc F.ac F.ne).trans_lt G.lt
  have h : bend b a z < bend b a w :=
    lt_of_le_of_ne (M.closer W.toFanContact F.xc F.ac F.ne (h₀.le.trans_eq F.zc.symm))
      (fun e => h₀.ne (by rw [← M.same W.toFanContact e,F.zc]))
  obtain ⟨e,he,ht⟩ := dir_of_ne (right_ne_zero_of_mul (W.linked_turn F.xc F.ac F.ne).ne')
  have ht' : Spin e b a c := ht
  have hz := Spin.transport ht' he (M.linked_turn F.xc F.ac F.ne)
  have hw := Spin.transport ht' he (W.linked_turn F.xc F.ac F.ne)
  have hu := cos_lt_cos_of_nonneg_of_le_pi (bend_pos0 _ _ _) (bend_pi _ _ _) h
  have h₁ := bend_cos b a z
  have h₂ := bend_cos b a w
  have h₃ := along_eq b a w
  rw [M.au,M.az] at h₁
  rw [W.au,W.az] at h₂ h₃
  have hj : 0 ≤ along b a w := by
    linarith only [h₃,sq_cap ((dist_comm _ _).trans_le W.zu),sq_nonneg D]
  have hh : along b a w < along b a z :=
    by linarith only [h₁,h₂,mul_lt_mul_of_pos_right hu (mul_pos F.pos F.positive)]
  have hk := spin_closer hz hw hj (by rw [M.az,W.az];exact mul_lt_mul_of_pos_left hh F.positive)
  have hx : Spin e b y z := spin_neg.mp (Spin.transport hz.rev (sign_neg he) (by rw [mul_comm];exact F.dry_across G))
  have hneg := signed_product he hk hx
  rwa [turn_swap b y z,mul_neg,neg_pos] at hneg

lemma dry_apart (G : DryRay X D s t) (W : FanSeat X D s t a b w) : t < dist w y := by
  have h₁ := along_eq b z y
  have h₂ := along_eq b w y
  have h₃ := (dist_comm _ _).trans F.zb
  rw [h₃,F.zy] at h₁
  rw [W.az] at h₂
  have hp : 0 < along b z y :=
    by linarith only [h₁,(sq_lt_sq₀ G.tpos.le F.positive.le).mpr G.lt,sq_nonneg (dist b y)]
  have h₄ := along_upper b z w
  rw [h₃,W.az] at h₄
  have hh := coord_dot b z w y
  rw [h₃] at hh
  have hl : along b w y < along b z y := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg s)
    linarith only [hh,F.dry_opposite G W,mul_le_mul_of_nonneg_right h₄ hp.le]
  exact (sq_lt_sq₀ G.tpos.le dist_nonneg).mp (by linarith only [h₁,h₂,hl])

end Way
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- DryWayPair
section
namespace Way
variable (F : Way X D s t a b c z y)
include F

lemma dry_other_t (G : DryRay X D s t) (W : FanSeat X D s t a b w) : dist w c = t := by
  obtain ⟨x,hx,hax,hwx⟩ := W.exists_t
  rcases G.no_extra F.toFixedCorner hx hax with rfl|rfl
  · exact (G.lt.ne (hwx.symm.trans W.za)).elim
  exact hwx

end Way

namespace Way
variable (F : Way X D s t a b c z y) (G : DryRay X D s t)
  (W : FanSeat X D s t a b w) (J : Jump (outer X D s) e a p b q)
include F G W J

lemma dry_places :
    (y = q ∧ w = p) ∨ (y = q ∧ inSlot X D s w b q) ∨
    (w = p ∧ inSlot X D s y a p) := by
  have h := F.dry_apart G W
  rcases outer_or_last D s F.hy with hy|hy
  · obtain rfl := (F.y_after J.seam hy).unique J.other
    rcases outer_or_last D s W.xz with hw|hw
    · exact Or.inl ⟨rfl,(F.w_after J.seam W hw).unique J.edge⟩
    exact Or.inr (Or.inl ⟨rfl,hw,W.za,G.next W.xz F.hy (G.rest_limit (last_rest hw) F.hy) h⟩)
  rcases outer_or_last D s W.xz with hw|hw
  · obtain rfl := (F.w_after J.seam W hw).unique J.edge
    exact Or.inr (Or.inr ⟨rfl,hy,(dist_comm _ _).trans F.ay,
      G.next F.hy W.xz (G.rest_limit (last_rest hy) W.xz) (h.trans_eq (dist_comm _ _))⟩)
  exact (h.not_ge (G.last_diam hw hy)).elim

lemma dry_sides : (dist a q = s ∧ dist b p = s) ∨
    (dist a q = s ∧ HasSlot X D s b q) ∨ (dist b p = s ∧ HasSlot X D s a p) := by
  rcases F.dry_places G W J with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact Or.inl ⟨F.ay,W.az⟩
  · exact Or.inr (Or.inl ⟨F.ay,w,h⟩)
  exact Or.inr (Or.inr ⟨W.az,y,h⟩)

lemma dry_out (hy : y ∈ outer X D s) : y = q ∧ dist a q = s ∧
    (w = p ∨ inSlot X D s w b q) := by
  obtain rfl := (F.y_after J.seam hy).unique J.other
  refine ⟨rfl,F.ay,?_⟩
  rcases F.dry_places G W J with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩
  · exact Or.inl h
  · exact Or.inr h
  exact (outer_disjoint_last hy h.1).elim

end Way
end

-- DryClaims
section
lemma DryRay.claim_clear (G : DryRay X D s t) (ha : a ∈ claims X D s t) :
    middleD X D a = ∅ ∧ (shell (hubs X D) a D).card = 2 := by
  obtain ⟨u,v,L,_,h,hu,hv⟩ := G.claim_pair ha
  obtain ⟨b,z,F,K⟩ := L.dry_forward G h
  obtain ⟨x,hx,hvx,hzx⟩ := K.exists_t
  have hn : x ≠ a := fun he => G.lt.ne (hzx.symm.trans (he ▸ F.zb))
  have H : FanEdge X D s a v u x :=
    ⟨L.xu,L.xc,L.xa,hx,L.uc,L.ua,hvx,F.dry_forward G K L.ne hx hvx hzx,L.ne,hn⟩
  have hs : ({u,v} : Finset Pt) ⊆ shell (hubs X D) a D :=
    insert_subset (mem_shell.mpr ⟨hu,L.ua⟩) (singleton_subset_iff.mpr (mem_shell.mpr ⟨hv,L.uc⟩))
  refine ⟨L.clear H,le_antisymm (G.hubs_two a) ?_⟩
  simpa [L.ne] using card_le_card hs

lemma DryRay.full_claim (G : DryRay X D s t) (h : a ∈ claims X D s t) :
    ∃ u v b c z w, FullClaim X D s t a u v b c z w := by
  obtain ⟨u,v,A,h₁,h₂,_⟩ := G.claim_pair h
  obtain ⟨b,z,L,M⟩ := A.dry_forward G h₂
  obtain ⟨c,w,R,N⟩ := A.rev.dry_forward G h₁
  exact ⟨u,v,b,c,z,w,A,h,L,R,M,N⟩

namespace DryRay
variable (G : DryRay X D s t)
include G

lemma claim_small (h : (claims X D s t).Nonempty) :
    (claims X D s t).card < distMult (hubs X D) D := by
  have ha := G.toBad.forest.strict G.pos (claims_sub.trans hubs_X) h
  have hh := between_double_le (claims_sub (X:=X) (D:=D) (s:=s) (t:=t)) G.pos
  have h' : betweenCount (claims X D s t) (hubs X D) D = 2*(claims X D s t).card := by
    rw [betweenCount,sum_congr rfl (fun _ ha => (G.claim_clear ha).2),sum_const,smul_eq_mul,mul_comm]
  rw [h'] at hh
  omega

end DryRay
end

-- DryApex
section
lemma PairedGap.dry_apex (J : PairedGap D s b c u v) (h : dist a b = dist a c)
    (ha : dist a b ≤ s) (hu : dist a u = D)
    (hs : D^2 < 2*s^2) (ht : 0.58*D ≤ t) (hk : dist b c = s) :
    dist a b < t := by
  obtain ⟨F,hp⟩ := positive_axis J.ne u
  obtain ⟨k,_,_,hp',h₀,h₁,h₂⟩ := J.coordinates F
  have h₃ := F.metric a b
  have h₄ := F.metric a u
  rw [F.midpoint J.ne h,F.left,F.start] at h₃
  rw [hu,F.midpoint J.ne h] at h₄
  have hd := J.pos.trans J.gap
  rw [hk] at h₁ hp'
  have hs' : 0.7071*D ≤ s := by
    apply le_of_sq_le_sq _ J.pos.le
    linarith only [hs,sq_nonneg D]
  have hv' : s/2+F.u u ≤ 0.7072*D := by
    apply le_of_mul_le_mul_left _ J.pos
    linarith only [hp',mul_le_mul_of_nonneg_right hs' hd.le,sq_nonneg D]
  have hy : 0.707*D ≤ F.v u := le_of_sq_le_sq (by
    have hn : 0 ≤ s/2+F.u u := by linarith only [J.pos,k]
    linarith only [h₁,hp',(sq_le_sq₀ hn (by positivity)).mpr hv',sq_nonneg D]) hp
  have hz : F.v a ≤ D := le_of_sq_le_sq (by
    linarith only [h₃,sq_cap (ha.trans J.gap.le),sq_nonneg (dist b c)]) hd.le
  have hv : -0.293*D ≤ F.v a := by
    have h' : F.v u - F.v a ≤ D := le_of_sq_le_sq
      (by linarith only [h₄,sq_nonneg (F.u u)]) hd.le
    linarith only [h',hy]
  have hw : F.v a ≤ 0.293*D := by
    by_contra! hm
    have hv' : 0.75*D^2 ≤ (F.v u - F.v a)^2 := by
      linarith only [h₄,sq_cap (J.pq.trans J.gap.le),congrArg (fun w : ℝ => w^2) h₀]
    have hu' : F.v u ≤ D := le_of_sq_le_sq (by
      linarith only [h₁,(sq_lt_sq₀ J.pos.le hd.le).mpr J.gap,sq_nonneg (s/2-F.u u)]) hd.le
    by_cases hh : F.v u ≤ F.v a
    · linarith only [hv',mul_nonneg (sub_nonneg.mpr hh)
        (show 0 ≤ 0.293*D-(F.v a-F.v u) by linarith only [hy,hz]),
        mul_le_mul_of_nonneg_right (show F.v a - F.v u ≤ 0.293*D by linarith only [hy,hz]) hd.le,
        sq_pos_of_pos hd]
    have hh' : 0.86*D ≤ F.v u-F.v a := le_of_sq_le_sq
      (by linarith only [hv',sq_nonneg D]) (sub_nonneg.mpr (le_of_not_ge hh))
    linarith only [hh',hu',hm,hd]
  have he : 0 < t := by linarith only [ht,hd]
  apply (sq_lt_sq₀ dist_nonneg he.le).mp
  linarith only [h₃,sq_cap (J.ab.trans J.gap.le),
    mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ 0.293*D+F.v a by linarith only [hv]),
    (sq_le_sq₀ (by positivity) he.le).mpr ht,sq_pos_of_pos hd]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

open Real
-- DryAngles
section
namespace FullClaim
variable (F : FullClaim X D s t a u v b c z w) (G : DryRay X D s t)
include F G

lemma dry_zc : dist z c = t := by
  obtain ⟨x,hx,hvx,hzx⟩ := F.M.exists_t
  rcases G.no_extra F.R hx hvx with rfl|rfl
  · exact (G.lt.ne (hzx.symm.trans F.L.zb)).elim
  exact hzx

lemma dry_uc : dist u c = s :=
  F.L.dry_forward G F.M F.ne F.R.xc F.R.ac (F.dry_zc G)

lemma dry_edge : FanEdge X D s a u v b :=
  ⟨F.xu,F.xa,F.xc,F.L.xc,F.ua,F.uc,F.L.ac,F.swap.dry_uc G,F.ne.symm,F.L.ne.symm⟩

lemma dry_chords : dist a c = dist a b := by
  have hbc : dist b c ≤ s := F.cap _ F.L.xc _ F.R.xc
    (G.no_pentagon F.L.xc F.R.xc F.xc F.xu F.xa ·
      ((dist_comm _ _).trans F.R.ac) F.R.ab F.ua F.L.ac)
  have hn : b ≠ c := fun h => G.lt.ne ((F.dry_zc G).symm.trans (h ▸ F.L.zc))
  have h := equal_cross_axis hbc (G.rest_limit F.L.hz F.R.xz)
    G.tpos G.lt hn ((dist_comm _ _).trans F.L.zc) ((dist_comm _ _).trans F.R.zc)
    ((dist_comm _ _).trans (F.swap.dry_zc G)) ((dist_comm _ _).trans (F.dry_zc G))
    (F.L.zb.trans F.R.zb.symm)
  rw [dist_comm a c,dist_comm a b,h]

lemma dry_trapezoid : PairedGap D s b c u v := by
  have hbc : dist b c ≤ s := F.cap _ F.L.xc _ F.R.xc
    (G.no_pentagon F.L.xc F.R.xc F.xc F.xu F.xa ·
      ((dist_comm _ _).trans F.R.ac) F.R.ab F.ua F.L.ac)
  exact ⟨G.positive,G.gap,fun h => G.lt.ne ((F.dry_zc G).symm.trans (h ▸ F.L.zc)),
    (dist_comm _ _).trans F.L.ac,(dist_comm _ _).trans F.R.ac,
    (dist_comm _ _).trans (F.swap.dry_uc G),(dist_comm _ _).trans (F.dry_uc G),hbc,F.ac⟩

lemma dry_bare : BareThree X D s t a u v b c := ⟨G.toHighThird,F.toFanEnds,F.L.ends,F.R.ends⟩

lemma dry_short (h : dist b c = s) : dist a b < t :=
  (F.dry_trapezoid G).dry_apex (F.dry_chords G).symm F.L.cap_bc F.ua
    G.strong_ratio G.t_floor.le h

end FullClaim
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- DryClaimMiddle
section
namespace FullClaim
variable (F : FullClaim X D s t a u v b c z w) (G : DryRay X D s t)
include F G

lemma dry_mid : dist u v ≠ s := by
  intro huv
  have H := F.dry_bare G
  have hzv : dist z v ≤ t := by
    apply G.cap_t F.L.xz F.xc
    refine (G.rest_limit F.L.hz F.xc).lt_of_ne fun h' => ?_
    have k : ({a,b,v} : Finset Pt) ⊆ shell (active X D) z s :=
      insert_subset (mem_shell.mpr ⟨F.L.vb,F.L.zb⟩) (insert_subset (mem_shell.mpr ⟨F.L.vc,F.L.zc⟩)
        (singleton_subset_iff.mpr (mem_shell.mpr ⟨F.V.right,h'⟩)))
    have kk := (card_le_card k).trans (G.rest_two F.L.hz)
    simp [F.L.ne,F.V.ne,H.vb_ne.symm] at kk
  have h₁ := along_eq u a v
  have h₂ := along_eq u b v
  have h₃ := along_eq u a c
  have h₄ := along_eq u b c
  have h₅ := along_eq u z v
  have h₆ := along_eq u z c
  rw [huv,F.uc,F.L.ab] at h₁
  rw [huv,F.L.ac,dist_comm b v,F.swap.dry_uc G] at h₂
  rw [F.dry_uc G,F.L.ab] at h₃
  rw [F.dry_uc G,F.L.ac] at h₄
  rw [huv] at h₅
  rw [F.dry_uc G,F.dry_zc G] at h₆
  have hl : along u a v + along u b v < along u a c + along u b c := by
    linarith only [h₁,h₂,h₃,h₄,sq_cap H.bc_le,sq_cap (H.flip.ab_t.trans G.lt.le),
      (sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap]
  have hm : along u z c ≤ along u z v := by linarith only [h₅,h₆,sq_cap hzv]
  linarith only [F.L.proj_both v,F.L.proj_both c,mul_le_mul_of_nonneg_left hm F.L.proj_pos.le,
    mul_lt_mul_of_pos_left hl (sq_pos_of_pos (dist_pos.mpr F.L.az))]

end FullClaim
end

-- DryEnds
section
namespace DryRay
variable (G : DryRay X D s t)
include G

lemma one_claim : (claims X D s t).card ≤ 1 := by
  rcases (claims X D s t).eq_empty_or_nonempty with h|h
  · simp [h]
  have := G.claim_small h
  have := G.hub_edges
  have := G.bare_isolated
  have := G.connected
  have := G.hubs_eq_three
  omega

lemma some_clash : (clashes X X D s t).Nonempty := by
  have := G.one_claim
  have := G.loss_limit
  exact card_pos.mp (by omega)

end DryRay

namespace BareThree
variable (F : BareThree X D s t a u v b c)
include F

lemma hit_end (h : (u,b) ∈ clashes X A D s t) :
    ∃ z y w, Way X D s t u b a z y ∧ FanSeat X D s t u b w ∧ y ∈ A := by
  obtain ⟨p,z,y,w,H,W,hy⟩ := clash_witness h
  obtain rfl := (F.L.cases H.ends.hc).resolve_right H.ne.symm
  exact ⟨z,y,w,H,W,hy⟩

lemma clash_t (h : (u,b) ∈ clashes X X D s t) (hn : dist u v ≠ s) :
    dist b c = s ∧ dist a c = t := by
  obtain ⟨z,y,w,H,W,_⟩ := F.hit_end h
  obtain ⟨e,J⟩ := F.skip
  have G : DryRay X D s t := ⟨F.toHighThird⟩
  have k : y ≠ v := by rintro rfl;exact hn H.ay
  obtain rfl : w = c := by
    rcases H.dry_places G W J with h|h|h
    · exact (k h.1).elim
    · exact (k h.1).elim
    exact h.1
  exact ⟨W.az,(dist_comm _ _).trans (H.dry_other_t G W)⟩

end BareThree

lemma DryRay.no_claim (G : DryRay X D s t) : claims X D s t = ∅ := by
  refine eq_empty_of_forall_notMem fun a ha => ?_
  obtain ⟨u,v,b,c,z,w,F⟩ := G.full_claim ha
  have H := F.dry_bare G
  obtain ⟨o,ho⟩ := G.some_clash
  have k := clashes_sub ho
  rw [H.ends,mem_insert,mem_singleton] at k
  rcases k with rfl|rfl
  · obtain ⟨h₁,h₂⟩ := H.clash_t ho (F.dry_mid G)
    exact (F.dry_short G h₁).ne ((F.dry_chords G).symm.trans h₂)
  obtain ⟨h₁,h₂⟩ := H.flip.clash_t ho (F.swap.dry_mid G)
  exact (F.dry_short G ((dist_comm _ _).trans h₁)).ne h₂

lemma DryRay.full_cost (G : DryRay X D s t) :
    clashes X (outer X D s) D s t = terminalDirs X D := by
  refine eq_of_subset_of_card_le clashes_sub ?_
  have h := G.budget (by norm_num : (1:ℝ)^2=1)
  rw [G.no_claim,card_empty] at h
  have := G.many
  have := G.many_t
  have := G.terminal_count
  have := G.connected
  have := G.bare_isolated
  have := card_le_card (clashes_sub (X:=X) (A:=X) (D:=D) (s:=s) (t:=t))
  omega
end

-- DryTight
section
set_option maxHeartbeats 1000000 in
lemma DryRay.exact_sum (G : DryRay X D s t) (he : e^2=1) :
    4*components X D + 2*(shortJumps (outer X D s) e t).card ≤
      ∑ z ∈ lastLayer X D s, dryBandTotal X D s t e z := by
  have h (z : Pt) (_ : z ∈ lastLayer X D s) :
      demand X D s t z + rebates X D s t z ≤ 4+dryBandTotal X D s t e z+dryCarry X D s t e z := by
    unfold dryCarry;omega
  have k := sum_le_sum h
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_rebates] at k
  have hh := G.outer_budget he
  rw [G.no_double G.height,card_empty] at hh
  have := G.sum_demand
  have := G.dryCarry_total he
  have := G.seat_and_arm he
  have h := G.echo_total
  have := G.terminal_count
  have := G.hub_edges
  have := G.hub_bound
  have h' := last_card X D s
  rw [outer_card] at h'
  unfold extrasD at h
  have := clash_bound X X D s t
  have := clash_bound X (outer X D s) D s t
  have := card_le_card (clashes_sub (X:=X) (A:=X) (D:=D) (s:=s) (t:=t))
  have := card_le_card (clashes_sub (X:=X) (A:=outer X D s) (D:=D) (s:=s) (t:=t))
  have := G.many
  have := G.many_t
  have := G.connected
  have := G.bare_isolated
  have := card_eq_zero.mpr G.no_claim
  unfold dryTotalCarry at *
  omega
lemma DryRay.at_jump (T : DryRay X D s t) (L : Jump (outer X D s) e a b p q) :
    2 ≤ ∑ z ∈ lastLayer X D s, dryJumpWeight X D s t e a b z := by
  by_contra! hlow
  have he := L.edge.sign
  have his := T.exact_sum he
  let C := outer X D s
  unfold dryBandTotal at his
  rw [sum_comm] at his
  have h : ∀ m ∈ allJumps X D s e,
      (∑ z ∈ lastLayer X D s, dryJumpWeight X D s t e m.1 m.2 z) ≤
        flagN (m.1 ∈ active X D) + flagN (m.2 ∈ active X D) +
          flagN (∃ p q, Jump C e m.1 m.2 p q ∧ dist p m.2 < t) +
          flagN (∃ p q, Jump C e m.1 m.2 p q ∧ dist m.1 q < t) := by
    intro m hm
    obtain ⟨_,_,p,q,J⟩ := mem_jumps.mp hm
    refine (dryJumpWeight_bound J).trans (Nat.add_le_add (Nat.add_le_add le_rfl
      (flagN_mono fun h => ⟨p,q,J,h⟩)) (flagN_mono fun h => ⟨p,q,J,?_⟩))
    exact (dist_comm _ _).trans_lt h
  have k := sum_lt_sum h (show ∃ m ∈ allJumps X D s e,
      (∑ z ∈ lastLayer X D s, dryJumpWeight X D s t e m.1 m.2 z) <
        flagN (m.1 ∈ active X D) + flagN (m.2 ∈ active X D) +
          flagN (∃ p q, Jump C e m.1 m.2 p q ∧ dist p m.2 < t) +
          flagN (∃ p q, Jump C e m.1 m.2 p q ∧ dist m.1 q < t) from by
    refine ⟨(a,b),mem_jumps.mpr ⟨L.edge.left,L.edge.right,p,q,L⟩,?_⟩
    simp only [flagN_of (T.pin_of L.edge.left),flagN_of (T.pin_of L.edge.right)]
    omega)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,(T.jump_sides he).1,(T.jump_sides he).2,
    flags_card,flags_card] at k
  change _ < 2*components X D + 2*components X D + (backJumps C e t).card +
    (shortJumps C e t).card at k
  have := back_le C e t
  change 4*components X D + 2*(shortJumps C e t).card ≤ _ at his
  omega
end

-- DryAxis
section
structure DryCenter (X : Finset Pt) (D s t e : ℝ) (z a b p x : Pt) : Prop
    extends DryBand X D s t e z a b where
  key : Base (active X D) p a
  hx : x ∈ X
  hzx : dist z x = t
  axis : WideRay e z x a b
  ax_le : dist a x ≤ s
  px : dist p x = s
  pb : dist p b = s

namespace DryBand
variable (F : DryBand X D s t e z a b)
include F

lemma center_or (J : Jump (outer X D s) e a b p q) :
    (dist p b < s ∧ ¬HasSlot X D s a b) ∨ ∃ x, DryCenter X D s t e z a b p x := by
  have B := F.pin J
  have H := F.cap_edge J
  rcases F.second with h|⟨x,hx,hzx,M,ha,_,k⟩
  · obtain ⟨x,hx,hzx⟩ := tDegree_pos.mp h
    rcases F.division hx hzx with M|M
    · refine Or.inl ⟨F.escape M hx hzx B,?_⟩
      rintro ⟨y,hy,hya,hyb⟩
      have := F.locked M hx hzx hy hya (F.lt.le.trans_eq hyb.symm)
      subst y
      exact F.lt.ne (F.zb.symm.trans hyb)
    obtain ⟨u,v⟩ := F.outside M hx hzx B H
    exact Or.inr ⟨x,F,B,last_X hx,hzx,M.widen,(dist_comm _ _).trans_le (F.rest_limit (last_rest hx) F.xa),u,v⟩
  obtain ⟨u,v⟩ := F.side_pins M hx hzx ha B H (k _ _ J)
  exact Or.inr ⟨x,F,B,hx,hzx,M,ha,u,v⟩

end DryBand

namespace DryCenter
variable (F : DryCenter X D s t e z a b p x)
include F

lemma xp : p ∈ X := active_sub F.key.left

lemma pa : dist p a = D := F.base_pin F.key

lemma neq : x ≠ b := F.axis.span.bc

end DryCenter
namespace DryCenter
variable (F : DryCenter X D s t e z a b p x)
include F

lemma tip : p ∈ tipsD X D :=
  F.side_isolated F.axis F.hx F.hzx F.ax_le F.key F.pb.le F.px.le F.solo

lemma skew (h : 12*(s^2-t^2) ≤ 7*(D^2-s^2)) : dist x b = D := by
  by_contra hn
  have hm := F.close_acute F.hzx.ge F.zb.ge (F.cap _ F.hx _ F.xb hn)
  exact (F.ratio F.hx F.hzx ⟨F.axis.sign,F.axis.left,F.axis.right,F.axis.span,hm⟩ F.key
    F.pb.le F.px.le).not_ge h

end DryCenter
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- DryGate
section
namespace BareThree
variable (F : BareThree X D s t a u v b c)
include F

lemma gate : dist u v = s ∧ (dist b c = s ∨ HasSlot X D s b v) := by
  have G : DryRay X D s t := ⟨F.toHighThird⟩
  obtain ⟨e,J⟩ := F.skip
  obtain ⟨z,y,w,H,W,hy⟩ := F.hit_end (G.full_cost.symm ▸ F.left_dir :
    (u,b) ∈ clashes X (outer X D s) D s t)
  obtain ⟨_,h,k⟩ := H.dry_out G W J hy
  refine ⟨h,?_⟩
  rcases k with rfl|hk
  · exact Or.inl W.az
  exact Or.inr ⟨w,hk⟩

lemma force (J : Jump (outer X D s) e u c b v) :
    ∃ z w x, DryCenter X D s t e z u c b x ∧ OpenMark X D s t e w u c := by
  have G : DryRay X D s t := ⟨F.toHighThird⟩
  have h := G.at_jump J
  have huv := F.gate.1
  have hvu := (dist_comm _ _).trans huv
  have h₁ := (dryThirdSum_cases X D s t e u c).resolve_right (by
    rintro ⟨z,H,_⟩
    exact H.clean J.finish.right hvu.ge (F.gap.le.trans_eq F.R.uc.symm))
  have h₂ := (dryBandSum_cases X D s t (-e) c u).resolve_right (by
    rintro ⟨z,H,_⟩
    obtain ⟨x,K⟩ := (H.center_or J.rev).resolve_left (fun k => k.1.ne hvu)
    exact (mem_sdiff.mp K.tip).2 F.R.vu)
  simp only [dryJumpWeight,sum_add_distrib] at h
  rw [← dryBandSum,← dryBandSum,h₁,h₂] at h
  have h₃ (w : Pt) (E : OpenMark X D s t e w u c) : nodes X D s t w ≤ 1 := by
    have L : DrySlot X D s t e w u c b v := ⟨G,E.1,E.2.1,J⟩
    exact (min_le_right _ _).trans (L.rev.leaf hvu)
  rcases dryBandSum_cases X D s t e u c with k|⟨z,H,k⟩
  · rcases openSum_cases X D s t e u c with l|⟨w,E,l⟩
    · omega
    have := h₃ w E
    omega
  obtain ⟨x,K⟩ := (H.center_or J).resolve_left (by
    rintro ⟨hm,hn⟩
    rcases F.flip.gate.2 with hk|hk
    · exact hm.ne ((dist_comm _ _).trans hk)
    exact hn (slot_flip.mp hk))
  rcases openSum_cases X D s t e u c with l|⟨w,E,l⟩
  · have := H.thin J (F.lt.le.trans_eq K.pb.symm)
    omega
  exact ⟨z,w,x,K,E⟩

lemma red : dist b c = s ∧ dist v b = s := by
  obtain ⟨e,J⟩ := F.skip
  obtain ⟨z,w,x,K,E⟩ := F.force J
  obtain ⟨y,hy,hwy⟩ := tDegree_pos.mp E.2.2
  have L : DrySlot X D s t e w u c b v := ⟨K.toDryRay,E.1,E.2.1,J⟩
  have ht := L.squeeze K.pb ((dist_comm _ _).trans F.gate.1) hy hwy
  obtain rfl := tipsD_unique F.flip.hb K.hx F.R.xu ((dist_comm _ _).trans (K.skew ht))
    ((dist_comm _ _).trans F.R.uc)
  exact ⟨K.pb,(dist_comm _ _).trans K.px⟩

lemma impossible : False :=
  F.no_full F.gate.1 F.red.1 F.red.2 F.flip.red.2

end BareThree

lemma HighThird.impossible (G : HighThird X D s t) : False := by
  obtain ⟨_,_,_,_,_,F⟩ := G.bare_path
  exact F.impossible
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- HighEnd
section
/-- If the third largest distance is at least twice the second largest minus
    the diameter, two positive distances have multiplicity at most the size. -/
theorem first_high (hX : 5 ≤ X.card)
    (hD : D ∈ distSet X) (hmax : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D)
    (hs : s ∈ distSet X) (hgap : s < D)
    (hsecond : ∀ x ∈ X, ∀ y ∈ X, dist x y ≠ D → dist x y ≤ s)
    (ht : t ∈ distSet X) (hlt : t < s) (hhigh : 2*s-D ≤ t) :
    2 ≤ (OMA.S_erdos_132.rareDistances X).card := by
  by_contra h
  obtain ⟨E,B⟩ := bad_of_failure hX h
  obtain ⟨p,hp,q,hq,_,he⟩ := (mem_distSet_iff _ _).mp B.mem
  obtain rfl : D = E := (B.le hD).antisymm (he.symm.trans_le (hmax _ hp _ hq))
  have T : Top X D s := ⟨B,hs,hgap,hsecond⟩
  obtain ⟨r,H⟩ := T.third_top
  exact HighThird.impossible ⟨H,hhigh.trans (H.largest _ (mem_smaller.mpr
    ⟨hlt.ne,(hlt.trans hgap).ne,ht⟩))⟩

lemma Bad.low_third (B : Bad X D) : ∃ s t, LowThird X D s t := by
  obtain ⟨s,T⟩ := B.top
  obtain ⟨t,H⟩ := T.third_top
  exact ⟨s,t,H,lt_of_not_ge fun h => HighThird.impossible ⟨H,h⟩⟩

theorem first_of_no_low (h : ∀ X D s t, ¬LowThird X D s t) :
    ∀ X : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ X.card →
      2 ≤ (OMA.S_erdos_132.rareDistances X).card := by
  apply first_of_no_bad
  intro X D B
  obtain ⟨s,t,G⟩ := B.low_third
  exact h X D s t G
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- LowSide
section
lemma low_toward (hd : 0 < D) (_hs : 0 < s) (h : s < D)
    (hab : dist a b = D) (haz : dist a z = s) (hbw : dist b w = r) (hr : r ≤ D)
    (ht : turn a b z*turn a b w ≤ 0) : s+r-D ≤ dist z w := by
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
  have hh : (s+r-D)^2 ≤ dist z w^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
    linarith only [congrArg (fun u => D^2*u) h₂,congrArg (fun u => D^2*u) h₃,h₁,ht,
      congrArg (fun u => along a b z*u) h₄,
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
      mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hr)) (sub_nonneg.mpr ha),
      mul_nonneg (mul_pos hd (sub_pos.mpr h)).le (sub_nonneg.mpr hb)]
  exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp (by rwa [sq_abs]))

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma minimum (ha : a ∈ X) (hb : b ∈ X) (hn : a ≠ b) : D-s < dist a b := by
  obtain ⟨l,M⟩ := G.minimal
  exact (G.min_gt M).trans_le (M.le ha hb hn)

lemma same_side (hab : dist a b = D) (haz : dist a z = s)
    (hbw : s ≤ dist b w) (hm : dist b w ≤ D) (hzw : dist z w ≤ t) :
    0 < turn a b z*turn a b w := by
  by_contra! h
  have := low_toward G.pos G.positive G.gap hab haz rfl hm h
  linarith only [this,G.low,hbw,hzw]

lemma nonzero (B : Base (active X D) a b) (hz : z ∈ rest X D) (haz : dist a z = s) :
    turn a b z ≠ 0 := by
  intro h
  have h₁ := coords a b z
  have h₂ := along_eq a b z
  rw [G.base_pin B,haz,h] at h₁
  rw [G.base_pin B,haz] at h₂
  have h₃ := G.rest_limit hz (active_sub B.right)
  rw [dist_comm z b] at h₃
  have h₄ := (sq_le_sq₀ dist_nonneg G.positive.le).mpr h₃
  have ht : along a b z = D*s := by
    apply (sq_eq_sq₀ (by linarith only [h₂,h₄,sq_nonneg D]) (mul_pos G.pos G.positive).le).mp
    rw [mul_pow]
    simpa [zero_pow] using h₁
  have h₅ := G.minimum (active_sub B.right) (rest_sub hz) (active_ne_rest B.right hz)
  rw [ht] at h₂
  nlinarith only [h₂,(sq_lt_sq₀ (sub_nonneg.mpr G.gap.le) dist_nonneg).mpr h₅]

lemma tip_at (he : e^2=1) (B : Base (active X D) a b)
    (hz : z ∈ rest X D) (haz : dist a z = s) (h : Spin e a b z) :
    Tip (active X D) e b a := by
  refine ⟨B.flip,he,?_⟩
  intro x F hn
  have hx := G.base_pin F
  have ht : dist z x ≤ t := by
    by_contra! hu
    exact G.no_corner ⟨G.toTop,active_sub B.right,active_sub B.left,active_sub F.right,
      hn.symm,G.base_pin B.flip,hx,hz,(dist_comm ..).trans haz,
      G.next (rest_sub hz) (active_sub F.right) (G.rest_limit hz (active_sub F.right)) hu⟩
  have ho := G.same_side (G.base_pin B) haz (by rw [hx];exact G.gap.le)
    hx.le ht
  rw [mul_comm] at ho
  exact (h.transport he ho).rot

end LowThird
end

-- LowTight
section
structure TightLow (X : Finset Pt) (D s t : ℝ) : Prop extends LowThird X D s t where
  tight : isolatedD X D ≤ (unused X D s).card + 1

namespace TightLow
variable (G : TightLow X D s t)
include G

lemma sharp (he : e^2=1) :
    extrasD X D = 0 ∧ missVV X D s e = 0 ∧ missVR X D s e = 0 := by
  have := G.isolation he
  have := G.tight
  omega

lemma pin_size : (active X D).card = 2*components X D + (hubs X D).card := by
  have := (G.sharp (e:=1) (by norm_num)).1
  unfold extrasD at this
  have := G.hub_bound
  omega

lemma full : spine X D = active X D := by
  apply eq_of_subset_of_card_le spine_sub
  rw [G.spine_size,G.pin_size,Nat.add_comm]

lemma degree (ha : a ∈ X) : (shell X a D).card ≤ 2 := by
  have := G.spine_two ha
  rwa [G.full,shell_active ha] at this

lemma clear (he : e^2=1) : insideSteps X D s e = ∅ ∧
    2*(openCorners X D s e).card = (openSteps X D s e).card := by
  have h := G.refined_s he
  rw [G.no_fixed,card_empty] at h
  have := G.tight
  have := G.many
  have := G.corner_limit e
  rw [← card_eq_zero]
  omega

lemma vv (he : e^2=1) :
    distMult (hubs X D) D + (openSteps X D s e).card ≤ distMult (active X D) s := by
  have := (G.sharp he).2.1
  exact Nat.sub_eq_zero_iff_le.mp this

lemma all_open (he : e^2=1) :
    openSteps X D s e ⊆ markedSteps (outer X D s) e s (active X D) (active X D) := by
  apply (eq_of_subset_of_card_le markedSteps_sub _).symm.subset
  change (openSteps X D s e).card ≤ _
  have := G.vv he
  have := G.vv_count he
  have := G.cross_bound e (active X D)
  omega

lemma all_border (he : e^2=1) :
    borderSteps X D s e ⊆ markedSteps (outer X D s) e s (active X D) (innerEnds X D s) := by
  apply (eq_of_subset_of_card_le markedSteps_sub _).symm.subset
  change (borderSteps X D s e).card ≤ _
  have k := (card_le_card (G.vr_cover he)).trans (card_union_le _ _)
  rw [links_card] at k
  have h : (crosses X D s (-e) (innerEnds X D s)).card ≤ (borderSteps X D s e).card := by
    rw [G.border_rev he]
    exact (G.cross_bound _ _).trans (card_le_card markedSteps_sub)
  have := G.cross_bound e (innerEnds X D s)
  have hu := (G.sharp he).2.2
  unfold missVR at hu
  omega

lemma marked (J : Jump (outer X D s) e a p b q) (ha : a ∈ active X D) :
    dist b p = s := by
  have h : ∃ x y, Jump (outer X D s) e a p x y ∧ dist x p = s := by
    rcases mem_union.mp J.edge.right with hp|hp
    · exact (mem_filter.mp (G.all_open J.edge.sign (J.mem ha hp))).2
    · exact (mem_filter.mp (G.all_border J.edge.sign (J.mem ha hp))).2
  obtain ⟨x,y,K,h⟩ := h
  rw [(J.unique K).1]
  exact h

end TightLow
end

-- LowFull
section
namespace TightLow
variable (G : TightLow X D s t)
include G

lemma fan_count : (links (hubs X D) (hubs X D) D).card ≤ (fanLinks X D s).card := by
  have he : (1:ℝ)^2 = 1 := by norm_num
  have h := (card_le_card (G.vv_cover he)).trans (card_union_le _ _)
  rw [links_twice _ G.positive] at h
  rw [links_twice _ G.pos]
  have := card_union_le (crosses X D s 1 (active X D)) (crosses X D s (-1) (active X D))
  have := G.cross_equal 1
  have := G.vv he
  have hu : (crosses X D s 1 (active X D)).card ≤ (openSteps X D s 1).card :=
    (G.cross_bound _ _).trans (card_le_card markedSteps_sub)
  omega

lemma fan_exists (ha : a ∈ hubs X D) (hb : b ∈ hubs X D) (hab : dist a b = D) :
    ∃ x y, FanEdge X D s a b x y := by
  by_contra h
  have h₁ : (a,b) ∈ links (hubs X D) (hubs X D) D := mem_links.mpr ⟨ha,hb,hab⟩
  apply (not_le_of_gt (card_erase_lt_of_mem h₁)) (G.fan_count.trans _)
  apply relation_bound (fun m n => FanEdge X D s n.1 n.2 m.1 m.2)
  · intro m hm
    obtain ⟨u,v,F⟩ := (mem_filter.mp hm).2
    refine ⟨(u,v),mem_erase.mpr ⟨?_,mem_links.mpr ⟨F.hub,F.swap.hub,F.ab⟩⟩,F⟩
    intro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact h ⟨_,_,F⟩
  intro m _ n _ z _ F H
  exact Prod.ext (F.unique G.toTop H).1 (F.unique G.toTop H).2

end TightLow
end

-- LowSolo
section
def solos (X : Finset Pt) (D s : ℝ) := singleEnd X D s \ cornersY X D s

lemma solo_last : solos X D s ⊆ lastLayer X D s := sdiff_subset.trans single_last

lemma solo_X : solos X D s ⊆ X := solo_last.trans last_X

lemma solo_simple : solos X D s ⊆ simpleRim X D s := by
  intro z hz
  obtain ⟨h,h'⟩ := mem_sdiff.mp hz
  refine mem_filter.mpr ⟨single_sub h,?_⟩
  have hu : shell X z s ⊆ shell (active X D) z s := by
    intro a ha
    obtain ⟨ha,hza⟩ := mem_shell.mp ha
    exact mem_shell.mpr ⟨last_pin (solo_last hz) ha hza,hza⟩
  exact (card_le_card hu).trans (Nat.le_of_not_gt fun hn => h' (mem_heavy.mpr ⟨h,hn⟩))

lemma solo_owner (hz : z ∈ solos X D s) : ∃ a ∈ active X D, dist a z = s := by
  obtain ⟨a,ha,h⟩ := simple_owner (solo_simple hz)
  exact ⟨a,last_pin (solo_last hz) ha h,(dist_comm ..).trans h⟩

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma solo_le (hz : z ∈ solos X D s) (ha : a ∈ X) (haz : dist a z = s)
    (hp : p ∈ X) (hn : a ≠ p) : dist z p ≤ t := by
  by_contra! h
  exact hn (simple_unique (solo_simple hz) ha hp ((dist_comm ..).trans haz)
    (G.next (solo_X hz) hp (G.rest_limit (last_rest (solo_last hz)) hp) h))

lemma jump_hit (J : Jump (outer X D s) e a p b q) (ha : a ∈ active X D)
    (hz : z ∈ rest X D) (haz : dist a z = s) (h : Spin e a b z) (hbp : dist b p = s) :
    dist z p = s := by
  have hp := outer_X J.edge.right
  apply G.next (rest_sub hz) hp (G.rest_limit hz hp)
  exact G.low.trans_le (toward_lower G.pos G.positive G.gap (G.outer_D ha J.start.toBase)
    haz hbp (h.opposed J.front J.edge.sign).le)

end LowThird
namespace TightLow
variable (G : TightLow X D s t)
include G

lemma solo_side (B : Tip (active X D) e a b) (hz : z ∈ solos X D s)
    (haz : dist a z = s) : Spin e a z b := by
  have hr := last_rest (solo_last hz)
  rcases spin_cases B.sign (G.nonzero B.toBase hr haz) with h|h
  · have S : Seam (outer X D s) e a b :=
      (G.seam_outer B.left).mpr ⟨B,G.tip_at B.sign B.toBase hr haz h⟩
    obtain ⟨p,L⟩ := G.outer_paired.advance B.sign S.left
    obtain ⟨q,J⟩ := S.next_jump G.outer_paired L
    exact (G.lt.not_ge ((G.jump_hit J B.left hr haz h (G.marked J B.left)) ▸
      G.solo_le hz (active_sub B.left) haz (outer_X L.right) L.ne)).elim
  · exact h

lemma solo_hub (ha : a ∈ active X D) (hz : z ∈ solos X D s)
    (haz : dist a z = s) : a ∈ hubs X D := by
  by_contra hn
  have hu : a ∈ tipsD X D := mem_sdiff.mpr ⟨ha,hn⟩
  obtain ⟨b,B⟩ := G.pins_paired.pair ha
  have h := G.solo_side (G.tipD_both hu B (e:=1) (by norm_num)) hz haz
  exact h.skew (spin_neg.mp (G.solo_side (G.tipD_both hu B (e:= -1) (by norm_num)) hz haz))

lemma interior (L : FanEnds X D s a b c) (hz : z ∈ solos X D s) (haz : dist a z = s)
    (h : Spin e a b c) (he : e^2 = 1) : Spin e a b z ∧ Spin e a z c :=
  ⟨spin_neg.mp (G.solo_side (L.orient h he).1 hz haz),G.solo_side (L.orient h he).2 hz haz⟩

end TightLow
end

-- LowSpoke
section
lemma spin_bound (hb : Spin e a p b) (hz : Spin e a p z) (k : Spin e a b z)
    (h : 0 ≤ along a p b) :
    dist a b * along a p z ≤ dist a z * along a p b :=
  le_of_not_gt fun hh => k.skew (spin_closer hz hb h hh)

lemma wide_spoke (hab : dist a b = D) (hac : dist a c = D) (hbd : dist b d = D)
    (hbc : dist b c < D) (had : dist a d < D)
    (h : Spin e a b c) (k : Spin e a b d) : Spin e a c d := by
  refine spin_closer h k (inside_along (hbd.trans_le hab.symm.le)) ?_
  have h₁ := along_eq a b d
  have h₂ := along_eq a b c
  rw [hab,hbd] at h₁
  rw [hab,hac] at h₂
  rw [hac]
  have hd := (dist_pos.mpr h.ab).trans_eq hab
  have h₃ := mul_lt_mul_of_pos_left had hd
  have h₄ := (sq_lt_sq₀ dist_nonneg hd.le).mpr hbc
  linarith only [congrArg (fun u => D*u) h₁,
    congrArg (fun u => dist a d*u) h₂,mul_lt_mul_of_pos_left
      (show D * dist a d < 2*D^2 - dist b c^2 by linarith only [h₃,h₄])
      (dist_pos.mpr k.ac)]

lemma scale_spoke (hd : 0 < D) (hs : s < D)
    (hac : dist a c = D) (haz : dist a z = s) (hcd : dist c d = s)
    (had : D-s < dist a d)
    (h : Spin e a z c) (k : Spin e a c d) (u : Spin e a z d) :
    2*s-D ≤ dist z d := by
  have hn : 0 ≤ along a d c := by
    rw [along_commute]
    exact inside_along (by rw [hcd,hac];exact hs.le)
  have h₀ := spin_bound k.rev u.rev h.rev hn
  rw [hac,haz] at h₀
  have h₁ := along_eq a d z
  have h₂ := along_eq a d c
  rw [haz,dist_comm d z] at h₁
  rw [hac,dist_comm d c,hcd] at h₂
  have hu : (2*s-D)^2 ≤ dist z d^2 := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [congrArg (fun u => D*u) h₁,congrArg (fun u => s*u) h₂,h₀,
      mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr
        ((sq_le_sq₀ (sub_nonneg.mpr hs.le) dist_nonneg).mpr had.le))]
  exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp (by rwa [sq_abs]))
end

-- LowFanFree
section
namespace TightLow
variable (G : TightLow X D s t)
include G

lemma all_visible (ha : a ∈ X) (hb : b ∈ X) (hab : dist a b = D) :
    b ∈ visible X a D := by
  rw [← G.spine_neighbors ha,G.full,shell_active ha]
  exact mem_shell.mpr ⟨hb,hab⟩

lemma fan_solo (L : FanEnds X D s a b c) (hz : z ∈ solos X D s) (haz : dist a z = s)
    (h : Spin e a b c) (he : e^2 = 1) : b ∉ hubs X D := by
  intro hb
  obtain ⟨x,d,F⟩ := G.fan_exists L.vu hb L.ua
  obtain rfl : x = c := (L.cases (G.all_visible F.ha F.hx F.ax)).resolve_left F.xb
  obtain ⟨k,u⟩ := G.interior L hz haz h he
  have H := G.tip_at he L.U (last_rest (solo_last hz)) haz k
  have hd := (H.last (G.pin_base F.hb F.hy F.by') F.ya).rot.rot
  have hf : ShortFan X D t := fun _ _ _ => G.two_fan_short G.two_components
  have htd := G.lt.trans G.gap
  have had := hf F.hb F.ha F.hy (G.base_pin L.U.flip) F.by'
  have hcd := wide_spoke F.ab F.ax F.by'
    ((hf F.ha F.hb F.hx F.ab F.ax).trans_lt htd) (had.trans_lt htd) h hd
  have hzd := G.outer_trans (pin_outer L.U.left) (solo_X hz) F.hx F.hy u hcd
  have h₁ := scale_spoke G.pos G.gap F.ax haz F.xy (G.minimum F.ha F.hy F.ya.symm) u hcd hzd
  exact G.low.not_ge (h₁.trans (G.solo_le hz F.ha haz F.hy F.ya.symm))

lemma solo_centre (ha : a ∈ active X D) (hz : z ∈ solos X D s) (haz : dist a z = s) :
    a ∈ hubs X D \ active (hubs X D) D := by
  have hu := G.solo_hub ha hz haz
  refine mem_sdiff.mpr ⟨hu,?_⟩
  intro h
  obtain ⟨_,b,hb,hab⟩ := mem_active.mp h
  obtain ⟨c,L⟩ := G.another_end hu (G.hub_visible hb hab)
  rcases L.U.held.spin_or (e:=1) (by norm_num) ha L.U.right L.V.right
      L.U.ne L.V.ne L.ne with k|k
  · exact G.fan_solo L hz haz k (by norm_num) hb
  · exact G.fan_solo L hz haz k.rev (by norm_num) hb

lemma few_hubs (hj : components X D = 2) (hm : (solos X D s).Nonempty) :
    (hubs X D).card ≤ 1 := by
  obtain ⟨z,hz⟩ := hm
  obtain ⟨a,ha,haz⟩ := solo_owner hz
  have h := G.solo_centre ha hz haz
  have h₁ : (active (hubs X D) D).card < (hubs X D).card :=
    card_lt_card ⟨active_sub,fun hs => (mem_sdiff.mp h).2 (hs (mem_sdiff.mp h).1)⟩
  have := G.hub_edges
  have := G.isolation (e:=1) (by norm_num)
  by_contra! he
  have := G.active_hubs.2 (by omega)
  omega

end TightLow
end

-- LowShrink
section
lemma shrink_spoke (hd : 0 < D) (hs : 0 < s) (hg : s < D) (ht : 0 < t)
    (hm : D*(D-s) < t^2)
    (hab : dist a b = D) (hac : dist a c = D) (haz : dist a z = s) (hbc : dist b c ≤ t)
    (h : Spin e a b z) (k : Spin e a z c) (u : Spin e a b c)
    (hz : dist b z ≤ s) : dist b z < t := by
  have hn : 0 ≤ along a b z := inside_along (hz.trans (hg.le.trans_eq hab.symm))
  have h₀ := spin_bound h u k hn
  rw [haz,hac] at h₀
  have h₁ := along_eq a b z
  have h₂ := along_eq a b c
  rw [hab,haz] at h₁
  rw [hab,hac] at h₂
  apply (sq_lt_sq₀ dist_nonneg ht.le).mp
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [congrArg (fun u => D*u) h₁,congrArg (fun u => s*u) h₂,h₀,
    mul_lt_mul_of_pos_left hm (sub_pos.mpr hg),
    mul_le_mul_of_nonneg_left ((sq_le_sq₀ dist_nonneg ht.le).mpr hbc) hs.le]

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma solo_half (ha : a ∈ active X D) (hz : z ∈ solos X D s) (haz : dist a z = s) :
    D ≤ 2*t := by
  obtain ⟨b,B⟩ := G.pins_paired.pair ha
  obtain ⟨x,y,F⟩ := G.disjoint_base G.two_components B
  have hx := G.solo_le hz F.ha haz F.hc F.ac
  rw [dist_comm z x] at hx
  linarith only [dist_triangle x z y,F.cd,hx,G.solo_le hz F.ha haz F.hd F.ad]

lemma shrink_range (hh : D ≤ 2*t) : D*(D-s) < t^2 := by
  have h : D-s < D/4 := by linarith only [hh,G.low]
  linarith only [mul_lt_mul_of_pos_left h G.pos,
    (sq_le_sq₀ G.pos.le (by linarith only [G.tpos] : 0 ≤ 2*t)).mpr hh]

end LowThird

namespace TightLow
variable (G : TightLow X D s t)
include G

lemma solo_shrink (L : FanEnds X D s a b c) (hz : z ∈ solos X D s) (haz : dist a z = s)
    (h : Spin e a b c) (he : e^2 = 1) : dist b z < t := by
  obtain ⟨h₁,h₂⟩ := G.interior L hz haz h he
  exact shrink_spoke G.pos G.positive G.gap G.tpos
    (G.shrink_range (G.solo_half L.U.left hz haz)) L.ua L.uc haz
    (G.two_fan_short G.two_components L.xu L.xa L.xc L.ua L.uc) h₁ h₂ h
    ((dist_comm ..).trans_le (G.rest_limit (last_rest (solo_last hz)) L.xa))

end TightLow
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
-- LowSoloMax
section
namespace TightLow
variable (G : TightLow X D s t)
include G

lemma solo_max (hu : (hubs X D).card ≤ 1) (ha : a ∈ hubs X D) :
    (solos X D s).card ≤ (lower X D s t).card := by
  have H (z : Pt) (hz : z ∈ solos X D s) : dist a z = s := by
    obtain ⟨x,hx,hxz⟩ := solo_owner hz
    rwa [card_le_one.mp hu _ (G.solo_hub hx hz hxz) _ ha] at hxz
  have he : (1:ℝ)^2 = 1 := by norm_num
  obtain ⟨b,c,A,B,L⟩ := G.fan_ends ha he
  have h := B.last L.U L.ne
  apply card_le_card_of_injOn (dist b)
  · intro z hz
    have hl := G.solo_shrink L hz (H z hz) h he
    exact mem_erase.mpr ⟨hl.ne,mem_smaller.mpr ⟨(hl.trans G.lt).ne,((hl.trans G.lt).trans G.gap).ne,
      realize L.xa (solo_X hz) (active_ne_rest L.U.right (last_rest (solo_last hz)))⟩⟩
  intro z hz w hw hh
  apply eq_of_radii_on_side L.U.ne ((H z hz).trans (H w hw).symm) hh
  have h₁ : 0 < (1:ℝ)*turn a b z := (G.interior L hz (H z hz) h he).1
  have h₂ : 0 < (1:ℝ)*turn a b w := (G.interior L hw (H w hw) h he).1
  rw [one_mul] at h₁ h₂
  exact (mul_pos h₁ h₂).le

end TightLow
end

-- LowTwoDry
section
lemma Dry.empty_inner (h : Dry X D s) : innerEnds X D s = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨ha,b,hb,hab⟩ := mem_active.mp ha
  exact h a ha b hb hab

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma few_corners : (cornersY X D s).card ≤ components X D := by
  have he : (1:ℝ)^2 = 1 := by norm_num
  have h := G.cornersY_count he
  rw [G.no_fixed,card_empty] at h
  have := G.corner_limit 1
  have := G.open_count he
  omega

lemma solo_budget : X.card ≤ (active X D).card + (innerEnds X D s).card +
    components X D + (solos X D s).card + (unused X D s).card := by
  have h : cornersY X D s ⊆ singleEnd X D s := heavy_sub
  have hu : (solos X D s).card + (cornersY X D s).card = (singleEnd X D s).card :=
    card_sdiff_add_card_eq_card h
  have := G.few_corners
  have := point_sum X D s
  omega

lemma two_hub (hj : components X D = 2) (hr : Dry X D s) : (hubs X D).Nonempty := by
  by_contra! hh
  exact G.four_wet (by rw [G.bare_size hh,hj]) hr

lemma two_isolate (hj : components X D = 2) (hh : (hubs X D).Nonempty) :
    isolatedD X D = 1 ∧ (unused X D s).card = 0 ∧ TightLow X D s t := by
  have := G.isolated_lt hh
  have := G.isolation (e:=1) (by norm_num)
  exact ⟨by omega,by omega,G,by omega⟩

lemma dry_two (hj : components X D = 2) (hr : Dry X D s) : 3 ≤ (hubs X D).card := by
  have hh := G.two_hub hj hr
  obtain ⟨_,hu,F⟩ := G.two_isolate hj hh
  have hb := G.solo_budget
  rw [hr.empty_inner,card_empty,F.pin_size,hj,hu] at hb
  have := G.toBad.nine
  by_contra! hn
  have hm : (solos X D s).Nonempty := card_pos.mp (by omega)
  have hl := F.few_hubs hj hm
  obtain ⟨a,ha⟩ := hh
  have := F.solo_max hl ha
  have := G.low_card
  have := G.component_edges
  have := G.hub_bound
  have := G.strict_palette (by omega)
  omega

lemma mixed (ha : a ∈ X) (hb : b ∈ X) (hz : z ∈ X) (hab : dist a b = D)
    (haz : dist a z = s) : dist b z ≤ t := by
  by_cases h : 3 ≤ components X D
  · exact Broad.mixed ⟨G.toThird,h⟩ ha hb hz hab haz
  by_cases hr : Dry X D s
  · have := G.two_components
    have hj : components X D = 2 := by omega
    have hh := G.dry_two hj hr
    have := (G.two_isolate hj (G.two_hub hj hr)).1
    by_cases hu : 4 ≤ (hubs X D).card
    · exact G.spine_mixed (by rw [G.spine_size];omega) ha hb hz hab haz
    · exact G.six_mixed hj (by omega) (by omega) ha hb hz hab haz
  · exact G.wet_mixed hr ha hb hz hab haz

end LowThird
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
-- LowPair
section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma pair_short (ha : a ∈ X) (hb : b ∈ X) (hu : u ∈ X) (hab : dist a b = D) :
    dist a u ≤ t ∨ dist b u ≤ t := by
  by_cases h : dist a u = D
  · exact .inr (G.two_fan_short G.two_components ha hb hu hab h)
  by_cases k : dist a u ≤ t
  · exact .inl k
  exact .inr (G.mixed ha hb hu hab (G.next ha hu (G.cap _ ha _ hu h) (not_le.mp k)))

lemma length :
    D^2 ≤ s^2+t^2 := by
  obtain ⟨a,b,c,d,F⟩ := G.loose
  have hl := four_le a b c d
  rw [F.ab,F.cd] at hl
  rcases G.pair_short F.ha F.hb F.hc F.ab with h₁|h₁ <;>
    rcases G.pair_short F.ha F.hb F.hd F.ab with h₂|h₂ <;>
      linarith only [hl,sq_cap h₁,sq_cap h₂,sq_cap F.ac_le,sq_cap F.bc_le,
        sq_cap F.ad_le,sq_cap F.bd_le]

lemma support_long (H : MidRay e z a x b) (hz : z ∈ lastLayer X D s)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ outer X D s)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) (hzx : dist z x ≤ t) :
    ∃ u ∈ outer X D s, t < dist a u ∧ t < dist b u := by
  obtain ⟨u,hu,_,h⟩ := G.outer_support hx
  have hc (y : Pt) (hy : y ∈ X) : dist u y ≤ dist x u :=
    (dist_comm ..).trans_le (h _ hy)
  obtain ⟨ha',hb'⟩ := H.support G.tpos hza hzb hzx (outer_ne_last hu hz).symm
    (h _ (last_X hz)) (dist_comm ..).le (hc _ ha) (hc _ hb)
  exact ⟨u,hu,ha'.trans_eq (dist_comm ..),hb'.trans_eq (dist_comm ..)⟩

lemma across_long (B : Base (active X D) a b) (hz : z ∈ lastLayer X D s)
    (hza : dist z a = s) (hzb : t ≤ dist z b) (he : e^2=1) (h : Spin e a b z)
    (hx : x ∈ outer X D s) (k : Spin e a x b) : dist z x = s := by
  apply G.next (last_X hz) (outer_X hx) (G.rest_limit (last_rest hz) (outer_X hx))
  by_contra! hn
  obtain ⟨h₁,h₂⟩ := G.arc_split (pin_outer B.left) (pin_outer B.right) (last_X hz)
    (outer_X hx) h.rot.rot k
  have ha : 0 ≤ along z a b := by
    have hm := along_eq z a b
    rw [G.base_pin B,hza] at hm
    linarith only [G.length,hm,(sq_le_sq₀ G.tpos.le dist_nonneg).mpr hzb]
  have H : MidRay e z a x b := ⟨he,h₁,h₂,h.rot.rot,ha⟩
  obtain ⟨u,hu,ku,kv⟩ := G.support_long H hz (active_sub B.left) (active_sub B.right) hx
    (G.lt.le.trans_eq hza.symm) hzb hn
  exact (G.pair_short (active_sub B.left) (active_sub B.right) (outer_X hu) (G.base_pin B)).elim
    ku.not_ge kv.not_ge

end LowThird
end

-- LowMarked
section
lemma spin_compare (hb : Spin e a p b) (hz : Spin e a p z) (he : e^2=1)
    (hl : dist a b * along a p z < dist a z * along a p b) :
    Spin e a b z := by
  by_cases ho : 0 ≤ along a p z
  · exact spin_closer hb hz ho hl
  have h₁ := lt_of_not_ge ho
  by_cases hu : 0 ≤ along a p b
  · unfold Spin
    apply pos_of_mul_pos_right _ (sq_nonneg (dist a p))
    linarith only [congrArg (fun y => e*y) (coord_cross a p b z),
      mul_nonneg hu (le_of_lt hz),mul_neg_of_pos_of_neg hb h₁]
  have hh : 0 < turn a p b * turn a b z := by
    have h₂ := coord_dot a b p z
    rw [turn_swap a b p,along_commute a b p] at h₂
    linarith only [h₂,mul_le_mul_of_nonneg_right (along_upper a b z)
      (neg_nonneg.mpr (lt_of_not_ge hu).le),mul_lt_mul_of_pos_left hl (dist_pos.mpr hb.ac)]
  exact pos_of_mul_pos_right (by rw [mul_mul_mul_comm,← sq,he,one_mul];exact hh)
    (show 0 ≤ e*turn a p b from le_of_lt hb)

lemma spin_radius (hb : Spin e a p b) (hz : Spin e a p z) (he : e^2=1)
    (ha : dist a b = dist a z) (hp : dist p b < dist p z) : Spin e a b z := by
  apply spin_compare hb hz he
  have h := along_eq a p b
  rw [ha] at h ⊢
  apply mul_lt_mul_of_pos_left _ (dist_pos.mpr hz.ac)
  linarith only [h,along_eq a p z,(sq_lt_sq₀ dist_nonneg dist_nonneg).mpr hp]

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma marked_short (J : Jump (outer X D s) e a p b q) (ha : a ∈ active X D)
    (hz : z ∈ lastLayer X D s) (haz : dist a z = s) (h : Spin e a b z)
    (hbp : dist b p = s) (haq : dist a q = s) : dist z b < t := by
  have hzp := G.jump_hit J ha (last_rest hz) haz h hbp
  have hp := last_pin hz (outer_X J.edge.right) hzp
  have hpq := G.outer_D hp J.finish.toBase
  have hpz := G.outer_trans J.edge.left (outer_X J.edge.right) (outer_X J.start.right)
    (last_X hz) J.front h
  have hzq := spin_radius hpz J.back J.edge.sign (haz.trans haq.symm)
    (by rw [dist_comm p z,hzp,hpq];exact G.gap)
  have h₁ := ray_order (sign_neg J.edge.sign) hzq.rev h.rev J.across.rev (haz.trans haq.symm)
  rw [dist_comm q b] at h₁
  exact h₁.trans_le (G.mixed (active_sub ha) (outer_X J.start.right) (outer_X J.other.right)
    (G.outer_D ha J.start.toBase) haq)

end LowThird
end

-- LowOpposite
section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma dry_of_far (B : Base (active X D) a b) (hz : z ∈ lastLayer X D s)
    (hza : dist z a = s) (hzb : t ≤ dist z b) (he : e^2=1) (h : Spin e a b z) :
    Dry X D s := by
  intro x hx v hv hxv
  have hr := mem_pin hx hv hxv
  obtain ⟨y,F⟩ := G.outer_paired.pair (inner_outer (s:=s) hr)
  have hy := (G.inner_mate hr F).1
  have H := (G.base_outer B.left).mpr B
  have aux (p : Pt) (hp : p ∈ innerEnds X D s) (k : Spin e a p b) : False :=
    active_inner_out (last_pin hz (inner_X hp) (G.across_long B hz hza hzb he h (inner_outer hp) k)) hp
  rcases H.held.spin_or he H.left H.right F.left H.ne (active_ne_inner B.left hr)
      (active_ne_inner B.right hr) with k|k
  · exact aux _ hy (spin_neg.mp (H.cross F (sign_neg he) k.rev (active_ne_inner B.left hy)
      (active_ne_inner B.right hy)))
  exact aux _ hr k

lemma two_of_far (B : Base (active X D) a b) (hz : z ∈ lastLayer X D s)
    (hza : dist z a = s) (hzb : t ≤ dist z b) (he : e^2=1) (h : Spin e a b z) :
    components X D = 2 := by
  have hj := G.two_components
  by_contra hn
  have hj' : 3 ≤ components X D := by omega
  obtain ⟨p,q,P,k,_,_⟩ := G.far_strip hj' B a he
  obtain ⟨u,v,U,w,_,hn⟩ := G.far_strip hj' B p he
  have ha : a ∈ shell (active X D) z s := mem_shell.mpr ⟨B.left,hza⟩
  have hp : p ∈ shell (active X D) z s :=
    mem_shell.mpr ⟨P.left,G.across_long B hz hza hzb he h (pin_outer P.left) k⟩
  have hu : u ∈ shell (active X D) z s :=
    mem_shell.mpr ⟨U.left,G.across_long B hz hza hzb he h (pin_outer U.left) w⟩
  have hh := card_erase_add_one ha
  have := G.rest_two (last_rest hz)
  exact hn (.inl (card_le_one.mp (show ((shell (active X D) z s).erase a).card ≤ 1 by omega)
    _ (mem_erase.mpr ⟨k.ab.symm,hp⟩) _ (mem_erase.mpr ⟨w.ab.symm,hu⟩)))

lemma marked_all (J : Jump (outer X D s) e a p b q) (ha : a ∈ active X D)
    (hz : z ∈ lastLayer X D s) (haz : dist a z = s) (h : Spin e a b z)
    (B : Base (active X D) a c) (k : Spin e a c z)
    (hbp : dist b p = s) (haq : dist a q = s) : dist z c < t := by
  have hzp := G.jump_hit J ha (last_rest hz) haz h hbp
  have hp := last_pin hz (outer_X J.edge.right) hzp
  have hpq := G.outer_D hp J.finish.toBase
  have hpz := G.outer_trans J.edge.left (outer_X J.edge.right) (outer_X J.start.right)
    (last_X hz) J.front h
  have hzq := spin_radius hpz J.back J.edge.sign (haz.trans haq.symm)
    (by rw [dist_comm p z,hzp,hpq];exact G.gap)
  have hcq := G.outer_trans J.edge.left (active_sub B.right) (last_X hz) (outer_X J.other.right) k hzq
  have h₁ := ray_order (sign_neg J.edge.sign) hzq.rev k.rev hcq.rev (haz.trans haq.symm)
  rw [dist_comm q c] at h₁
  exact h₁.trans_le (G.mixed (active_sub ha) (active_sub B.right) (outer_X J.other.right)
    (G.base_pin B) haq)

lemma facing_short (B : Base (active X D) a b) (hz : z ∈ lastLayer X D s)
    (hza : dist z a = s) (he : e^2=1) (h : Spin e a b z) : dist z b < t := by
  by_contra! hzb
  have hr := G.dry_of_far B hz hza hzb he h
  have hj := G.two_of_far B hz hza hzb he h
  have F := (G.two_isolate hj (G.two_hub hj hr)).2.2
  have haz := (dist_comm a z).trans hza
  obtain ⟨c,K⟩ := G.pins_paired.tip he B.left
  rcases spin_cases he (G.nonzero K.toBase (last_rest hz) haz) with k|k
  · have S : Seam (outer X D s) e a c :=
      (G.seam_outer B.left).mpr ⟨K,G.tip_at he K.toBase (last_rest hz) haz k⟩
    obtain ⟨p,L⟩ := G.outer_paired.advance he S.left
    obtain ⟨q,J⟩ := S.next_jump G.outer_paired L
    exact hzb.not_gt (G.marked_all J B.left hz haz k B h (F.marked J B.left)
      (F.marked J.swap K.right))
  have hm : D*(D-s) < t^2 := by
    linarith only [G.length,mul_pos G.positive (sub_pos.mpr G.gap)]
  rw [dist_comm z b] at hzb
  exact hzb.not_gt (shrink_spoke G.pos G.positive G.gap G.tpos hm (G.base_pin B)
    (G.base_pin K.toBase) haz (G.two_fan_short G.two_components (active_sub B.left)
      (active_sub B.right) (active_sub K.right) (G.base_pin B) (G.base_pin K.toBase)) h k
    (G.outer_trans (pin_outer B.left) (active_sub B.right) (last_X hz) (active_sub K.right) h k)
    ((dist_comm ..).trans_le (G.rest_limit (last_rest hz) (active_sub B.right))))

lemma opposite : OppositeShort X D s t := by
  intro z a b hz B hza
  rcases spin_cases (e:=1) (by norm_num) (G.nonzero B (last_rest hz) ((dist_comm ..).trans hza))
      with h|h
  · exact G.facing_short B hz hza (by norm_num) h
  exact G.facing_short B hz hza (by norm_num) h.rev

end LowThird
end

-- LowSector
section
lemma low_convex {A B K : ℝ} (hw : 0 < s) (hl : A ≤ r) (hh : r ≤ B)
    (ha : s*(A^2+K) < l*A) (hb : s*(B^2+K) < l*B) : s*(r^2+K) < l*r := by
  by_cases h : s*(A+B) ≤ l
  · have hu : s*(A+r) ≤ l := by linarith only [h,mul_le_mul_of_nonneg_left hh hw.le]
    linarith only [ha,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hl)]
  have hu : l ≤ s*(r+B) := by linarith only [h,mul_le_mul_of_nonneg_left hl hw.le]
  linarith only [hb,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hh)]

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma turn_bound : D^2-s^2 < t*s := by
  linarith only [G.length,mul_lt_mul_of_pos_left G.lt G.tpos]

lemma axis_start : 2*((D-t)^2+(D^2-s^2)) < (3*D+s-2*t)*(D-t) := by
  linarith only [mul_lt_mul_of_pos_left G.low (add_pos G.pos G.positive)]

lemma axis_end : s*(t^2+(D^2-s^2)) < D^2*t := by
  linarith only [mul_lt_mul_of_pos_left G.turn_bound (sub_pos.mpr G.lt)]

lemma wide_s (hr : D-t ≤ r) (hr' : r ≤ t) :
    s*(r^2+(D^2-s^2)) < (D^2+s^2-t^2)*r := by
  apply low_convex G.positive hr hr'
  · have h : s*(3*D+s-2*t) ≤ 2*(D^2+s^2-t^2) := by
      linarith only [mul_pos (sub_pos.mpr G.gap) (sub_pos.mpr G.gap),
        mul_pos G.pos (sub_pos.mpr G.gap),mul_pos G.tpos (sub_pos.mpr G.lt)]
    linarith only [mul_lt_mul_of_pos_left G.axis_start G.positive,
      mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (G.lt.trans G.gap).le)]
  linarith only [G.axis_end,mul_lt_mul_of_pos_left ((sq_lt_sq₀ G.tpos.le G.positive.le).mpr
    G.lt) G.tpos]

lemma wide_D (hr : D-t ≤ r) (hr' : r ≤ t) :
    D*(r^2+(D^2-s^2)) < (2*D^2-t^2)*r := by
  apply low_convex G.pos hr hr'
  · have h : D*(3*D+s-2*t) ≤ 2*(2*D^2-t^2) := by
      linarith only [mul_pos G.pos (sub_pos.mpr G.gap),mul_pos G.tpos
        (sub_pos.mpr (G.lt.trans G.gap))]
    linarith only [mul_lt_mul_of_pos_left G.axis_start G.pos,
      mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (G.lt.trans G.gap).le)]
  have h : D^3 < s*(2*D^2-t^2) := by
    have ht : D^2 < s^2+D*s := by
      linarith only [G.strong_ratio,mul_lt_mul_of_pos_right G.gap G.positive]
    linarith only [mul_lt_mul_of_pos_left ht (sub_pos.mpr G.gap),
      mul_lt_mul_of_pos_left ((sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt) G.positive]
  apply lt_of_mul_lt_mul_left _ G.positive.le
  linarith only [mul_lt_mul_of_pos_left G.axis_end G.pos,mul_lt_mul_of_pos_left h G.tpos]

end LowThird
end

-- LowBeyond
section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma far_proj (hua : dist u a = D) (hub : dist u b = D ∨ dist u b = s)
    (hza : dist z a = s) (hab : dist a b ≤ t) (hr : D-t ≤ dist u z) (hr' : dist u z ≤ t) :
    dist u b * along u a z < dist u z * along u a b := by
  have h₁ := along_eq u a z
  have h₂ := along_eq u a b
  rw [hua,dist_comm a z,hza] at h₁
  rw [hua] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (sq_cap hab) (dist_nonneg (x:=u) (y:=z))
  rcases hub with h|h
  · rw [h] at h₂ ⊢
    linarith only [G.wide_D hr hr',h₃,congrArg (fun w => D*w) h₁,
      congrArg (fun w => dist u z*w) h₂]
  rw [h] at h₂ ⊢
  linarith only [G.wide_s hr hr',h₃,congrArg (fun w => s*w) h₁,
    congrArg (fun w => dist u z*w) h₂]

lemma no_middle (H : MidRay e z a x b) (hz : z ∈ lastLayer X D s)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ outer X D s)
    (hza : dist z a = s) (hzb : t ≤ dist z b) (hzx : dist z x ≤ t) : False := by
  obtain ⟨u,hu,hxu,k⟩ := G.outer_support hx
  have ux := outer_X hu
  have hn := (outer_ne_last hu hz).symm
  have hux := (dist_comm x u).le
  have hzu := k _ (last_X hz)
  have h₀ := ray_below G.tpos H.left.ac hzx hzu hux
  have hc (y : Pt) (hy : y ∈ X) : dist u y ≤ dist x u :=
    (dist_comm ..).trans_le (k _ hy)
  have h₁ := le_of_mul_le_mul_left (h₀.trans (ray_above G.tpos (G.lt.le.trans_eq hza.symm)
    hzu (hc a ha))) (mul_pos zero_lt_two G.tpos)
  have h₂ := le_of_mul_le_mul_left (h₀.trans (ray_above G.tpos hzb hzu (hc b hb)))
    (mul_pos zero_lt_two G.tpos)
  have hua : dist u a = D := by
    by_contra h
    exact H.lower h₁ h₂ (ray_pos hn ((G.cap _ ux _ ha h).trans_eq hza.symm))
  have hub : dist u b = D ∨ dist u b = s :=
    or_iff_not_imp_left.mpr fun h => G.next ux hb (G.cap _ ux _ hb h)
      (lt_of_not_ge fun h => H.rev.lower h₂ h₁ (ray_pos hn (h.trans hzb)))
  have hab : dist a b ≤ t := hub.elim (fun h =>
    G.two_fan_short G.two_components ux ha hb hua h) (fun h => G.mixed ux ha hb hua h)
  have hux' : D ≤ dist x u := hua.symm.trans_le (hc _ ha)
  have hr : D-t ≤ dist u z := by
    linarith only [hux',hzx,dist_triangle x z u,dist_comm z x,dist_comm z u]
  have hr' := (dist_comm u z).trans_le (G.opposite hz (G.pin_base ux ha hua).flip hza).le
  have hu' : 0 ≤ along u a b := inside_along
    (hab.trans ((G.lt.trans G.gap).le.trans_eq hua.symm))
  have h := (H.focus h₁ h₂ hn hu').rev.farther
  have hp : 0 < dist u b := hub.elim (fun g => G.pos.trans_eq g.symm) (fun g => G.positive.trans_eq g.symm)
  rw [rayProj,rayProj,div_lt_div_iff₀ hp (dist_pos.mpr hn.symm)] at h
  linarith only [h,G.far_proj hua hub hza hab hr hr']

end LowThird
end

-- LowContact
section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma hit_single (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hza : dist z a = s) :
    z ∈ singleEnd X D s :=
  (last_cases hz).resolve_right fun h => G.lt.not_ge (hza.symm.trans_le (G.unused_le h ha))

lemma join_jump (Z : JoinS X D s e z a p) (hz : z ∈ lastLayer X D s) :
    ∃ b q, Jump (outer X D s) e a p b q := by
  have h := G.hit_single hz Z.ha Z.za
  have hu : z ∉ fixedY X D s := by
    intro hw
    obtain ⟨u,v,w,F⟩ := (mem_filter.mp hw).2
    exact G.no_corner F
  exact (mem_jumps.mp (openCorners_sub (Z.open_corner h hu))).2.2

lemma middle_s (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ outer X D s)
    (hza : dist z a = s) (hzb : t ≤ dist z b)
    (he : e^2 = 1) (h : Spin e z a x) (k : Spin e z x b) (j : Spin e z a b) :
    dist z x = s := by
  have hu : 0 ≤ along z a b := by
    have hh := along_eq z a b
    rw [hza] at hh
    linarith only [hh,sq_cap (G.bound _ ha _ hb),G.length,
      (sq_le_sq₀ G.tpos.le dist_nonneg).mpr hzb]
  apply G.next (last_X hz) (outer_X hx) (G.rest_limit (last_rest hz) (outer_X hx))
  exact lt_of_not_ge (G.no_middle ⟨he,h,k,j,hu⟩ hz ha hb hx hza hzb)

lemma skipped (hz : z ∈ lastLayer X D s) (ha : a ∈ active X D) (hb : b ∈ outer X D s)
    (hza : dist z a = s) (hzb : t ≤ dist z b)
    (he : e^2 = 1) (h : Spin e z a b) (hx : x ∈ outer X D s) (k : Spin e a x b) :
    JoinS X D s e z a x ∧ Spin e z x b := by
  obtain ⟨h₁,h₂⟩ := G.arc_split (pin_outer ha) hb (last_X hz) (outer_X hx) h k
  have hzx := G.middle_s hz (active_sub ha) (outer_X hb) hx hza hzb he h₁ h₂ h
  exact ⟨⟨G.toTop,last_rest hz,ha,last_pin hz (outer_X hx) hzx,hza,hzx,he,h₁⟩,h₂⟩

lemma hit_step (hz : z ∈ lastLayer X D s) (ha : a ∈ active X D) (hb : b ∈ outer X D s)
    (hza : dist z a = s) (hzb : t ≤ dist z b)
    (he : e^2 = 1) (h : Spin e z a b) :
    (∃ x, JoinS X D s e z a x ∧ Spin e z x b) ∨ Step (outer X D s) e a b := by
  by_cases k : ∃ x ∈ outer X D s, Spin e a x b
  · obtain ⟨x,hx,k⟩ := k
    exact .inl ⟨x,G.skipped hz ha hb hza hzb he h hx k⟩
  exact .inr ⟨G.outer_held,he,pin_outer ha,hb,h.bc,fun x hx hax hbx =>
    (G.outer_held.spin_or he (pin_outer ha) hb hx h.bc hax hbx).resolve_right
      (fun h => k ⟨x,hx,h⟩)⟩

lemma hit_unique (Z : JoinS X D s e z a b) (hx : x ∈ active X D) (hzx : dist z x = s)
    (hn : x ≠ b) : x = a := by
  have h : b ∈ shell (active X D) z s := mem_shell.mpr ⟨Z.vb,Z.zb⟩
  have hu : ((shell (active X D) z s).erase b).card ≤ 1 := by
    have := G.rest_two Z.hz
    have := card_erase_add_one h
    omega
  exact card_le_one.mp hu _ (mem_erase.mpr ⟨hn,mem_shell.mpr ⟨hx,hzx⟩⟩)
    _ (mem_erase.mpr ⟨Z.ne,mem_shell.mpr ⟨Z.va,Z.za⟩⟩)

end LowThird
end

-- LowTap
section
structure LowTap (X : Finset Pt) (D s t e : ℝ) (z a b : Pt) : Prop extends LowThird X D s t where
  hz : z ∈ lastLayer X D s
  va : a ∈ active X D
  edge : Step (outer X D s) e a b
  za : dist z a = s
  zb : dist z b = t
  face : Spin e z a b

lemma LowThird.tap (G : LowThird X D s t)
    (hz : z ∈ singleEnd X D s) (hb : b ∈ outer X D s) (hzb : dist z b = t) :
    ∃ e a, LowTap X D s t e z a b := by
  obtain ⟨a,ha,hza⟩ := G.single_contact hz
  have va := centers_sub ha
  have ax := active_sub va
  have h : dist a b ≤ s := G.cap _ ax _ (outer_X hb)
    fun hd => (G.opposite (single_last hz) (G.pin_base ax (outer_X hb) hd) hza).ne hzb
  have hn : a ≠ b := by rintro rfl;exact G.lt.ne (hzb.symm.trans hza)
  obtain ⟨e,he,k⟩ := dir_of_ne (G.outer_insert (single_last hz) ax hza hb h hn)
  rcases G.hit_step (single_last hz) va hb hza hzb.ge he k with ⟨x,Z,w⟩|L
  · rcases G.hit_step (single_last hz) Z.vb hb Z.zb hzb.ge he w with ⟨p,P,u⟩|L
    · have hp := G.hit_unique Z P.vb P.zb P.ne.symm
      subst p
      exact (Z.front.skew P.front).elim
    exact ⟨e,x,G,single_last hz,Z.vb,L,Z.zb,hzb,w⟩
  exact ⟨e,a,G,single_last hz,va,L,hza,hzb,k⟩

namespace LowTap
variable (F : LowTap X D s t e z a b)
include F

lemma sign : e^2=1 := F.edge.sign
lemma ha : a ∈ outer X D s := F.edge.left
lemma hb : b ∈ outer X D s := F.edge.right
lemma xa : a ∈ X := active_sub F.va
lemma xb : b ∈ X := outer_X F.hb
lemma xz : z ∈ X := last_X F.hz
lemma rz : z ∈ rest X D := last_rest F.hz
lemma yz : z ∈ singleEnd X D s := F.hit_single F.hz F.xa F.za
lemma az : dist a z = s := (dist_comm ..).trans F.za
lemma bz : dist b z = t := (dist_comm ..).trans F.zb
lemma ab : dist a b ≤ s :=
  F.cap _ F.xa _ F.xb fun h => (F.opposite F.hz (F.pin_base F.xa F.xb h) F.za).ne F.zb

lemma partner (B : Base (active X D) a u) : Spin e a b u :=
  F.edge.side (pin_outer B.right) B.ne (fun h =>
    F.gap.not_ge ((F.base_pin B).symm.trans_le (h ▸ F.ab)))

lemma unique (H : LowTap X D s t f w a b) : z = w := by
  obtain ⟨u,B⟩ := F.pins_paired.pair F.va
  have he := (F.partner B).sign_eq (H.partner B) F.sign H.sign
  subst f
  apply eq_of_radii_on_side F.edge.ne (F.az.trans H.az.symm) (F.bz.trans H.bz.symm)
  have hp := mul_pos F.face.rot H.face.rot
  rw [mul_mul_mul_comm,← sq,F.sign,one_mul] at hp
  exact hp.le

end LowTap
end

-- LowDirection
section
lemma scale_short (hd : 0 < D) (hs : 0 < s) (hg : s < D) (ht : 0 < t)
    (hau : dist a u = D) (haz : dist a z = s)
    (hab : dist a b ≤ s) (hub : dist u b ≤ t)
    (h : Spin e a b z) (k : Spin e a z u) (w : Spin e a b u)
    (hzb : t ≤ dist z b) (hzb' : dist z b ≤ s) : False := by
  have hp : 0 ≤ along a b z := by
    rw [along_commute]
    exact inside_along (hzb'.trans_eq haz.symm)
  have h₀ := spin_bound h w k hp
  rw [haz,hau] at h₀
  have h₁ := along_eq a b z
  have h₂ := along_eq a b u
  rw [haz,dist_comm b z] at h₁
  rw [hau,dist_comm b u] at h₂
  have h₃ : dist a b^2 ≤ D*s := (sq_cap hab).trans (by nlinarith only [mul_lt_mul_of_pos_right hg hs])
  linarith only [congrArg (fun u => D*u) h₁,congrArg (fun u => s*u) h₂,h₀,
    mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hg.le),
    mul_le_mul_of_nonneg_left (sq_cap hub) hs.le,
    mul_le_mul_of_nonneg_left ((sq_le_sq₀ ht.le dist_nonneg).mpr hzb) hd.le,
    mul_pos (sub_pos.mpr hg) (sq_pos_of_pos ht)]

namespace LowTap
variable (F : LowTap X D s t e z a b)
include F

lemma outward (B : Base (active X D) a u) (h : Spin e a u z) : dist u b ≤ t := by
  by_contra! ht
  have hs : s ≤ dist u b := le_of_not_gt fun hu =>
    ht.not_ge (F.cap_t (active_sub B.right) F.xb hu)
  exact (h.opposed (F.partner B) F.sign).not_ge (F.same_side (F.base_pin B) F.az hs
    (F.bound _ (active_sub B.right) _ F.xb) F.zb.le).le

lemma inward (B : Base (active X D) a u) (h : Spin e a z u) : s ≤ dist u b := by
  by_contra! ht
  exact scale_short F.pos F.positive F.gap F.tpos (F.base_pin B) F.az F.ab
    (F.cap_t (active_sub B.right) F.xb ht) F.face.rot h (F.partner B) F.zb.ge
    (F.zb.le.trans F.lt.le)

lemma directions (B : Base (active X D) a u) :
    (Spin e a u z ∧ dist u b ≤ t) ∨ (Spin e a z u ∧ s ≤ dist u b) := by
  rcases spin_cases F.sign (F.nonzero B F.rz F.az) with h|h
  · exact .inl ⟨h,F.outward B h⟩
  · exact .inr ⟨h,F.inward B h⟩

lemma near_side (B : Base (active X D) a u) (hub : dist u b ≤ t) : Spin e a u z :=
  ((F.directions B).resolve_right fun h => F.lt.not_ge (h.2.trans hub)).1

lemma far_side (B : Base (active X D) a u) (hub : s ≤ dist u b) : Spin e a z u :=
  ((F.directions B).resolve_left fun h => F.lt.not_ge (hub.trans h.2)).1

lemma far_tip (B : Base (active X D) a u) (hub : s ≤ dist u b) :
    Tip (active X D) (-e) u a :=
  F.tip_at (sign_neg F.sign) B F.rz F.az (spin_neg.mpr (F.far_side B hub))

lemma near_jump (B : Tip (active X D) e a u) (hub : dist u b ≤ t) :
    ∃ q, Jump (outer X D s) e a b u q := by
  have H := F.tip_at F.sign B.toBase F.rz F.az (F.near_side B.toBase hub)
  have S : Seam (outer X D s) e a u := (F.seam_outer B.left).mpr ⟨B,H⟩
  exact S.next_jump F.outer_paired F.edge

end LowTap
end

-- LowSeat
section
lemma scale_reach (hd : 0 < D) (hs : 0 < s) (hg : s < D) (ht : 0 < t)
    (hau : dist a u = D) (haz : dist a z = s)
    (hab : dist a b ≤ s) (hub : dist u b ≤ t)
    (hzb : t ≤ dist z b) (hzb' : dist z b ≤ s) :
    0 < turn a z b * turn a z u := by
  have h₁ := along_eq a b z
  have h₂ := along_eq a b u
  rw [haz,dist_comm b z] at h₁
  rw [hau,dist_comm b u] at h₂
  have h₃ : dist a b^2 ≤ D*s := (sq_cap hab).trans (by nlinarith only [mul_lt_mul_of_pos_right hg hs])
  have h₀ : D*along a b z < s*along a b u := by
    linarith only [congrArg (fun u => D*u) h₁,congrArg (fun u => s*u) h₂,
      mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hg.le),
      mul_le_mul_of_nonneg_left (sq_cap hub) hs.le,
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ ht.le dist_nonneg).mpr hzb) hd.le,
      mul_pos (sub_pos.mpr hg) (sq_pos_of_pos ht)]
  have hh := coord_dot a z b u
  rw [haz,along_commute a z b] at hh
  have hp : 0 ≤ along a b z := by rw [along_commute];exact inside_along (hzb'.trans_eq haz.symm)
  have hl := along_upper a z u
  rw [haz,hau] at hl
  linarith only [hh,mul_lt_mul_of_pos_left h₀ hs,mul_le_mul_of_nonneg_left hl hp]

structure LowSeat (X : Finset Pt) (D s t : ℝ) (a z : Pt) : Prop extends LowThird X D s t where
  hz : z ∈ lastLayer X D s
  va : a ∈ active X D
  za : dist z a = s
  both : ∀ ⦃e : ℝ⦄, e^2=1 → ∃ u, Base (active X D) a u ∧ Spin e a z u

lemma LowThird.seat (G : LowThird X D s t) (hz : z ∈ lastLayer X D s)
    (hza : dist z a = s) (B : Base (active X D) a u) (V : Base (active X D) a v)
    (he : e^2=1) (h : Spin e a z u) (k : Spin e a v z) : LowSeat X D s t a z := by
  refine ⟨G,hz,B.left,hza,?_⟩
  intro f hf
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hf.trans he.symm) with rfl|rfl
  · exact ⟨u,B,h⟩
  exact ⟨v,V,k.rev⟩

lemma LowThird.before_tip (G : LowThird X D s t) (U : Tip (active X D) e a u)
    (hz : z ∈ X) (h : Spin e a u z) (B : Base (active X D) a b) : Spin e a b z := by
  by_cases k : b = u
  · rwa [k]
  exact G.outer_trans (pin_outer U.left) (active_sub B.right) (active_sub U.right) hz (U.last B k) h

namespace LowSeat
variable (Z : LowSeat X D s t a z)
include Z

lemma xa : a ∈ X := active_sub Z.va
lemma xz : z ∈ X := last_X Z.hz
lemma yz : z ∈ singleEnd X D s := Z.hit_single Z.hz Z.xa Z.za
lemma az : dist a z = s := (dist_comm ..).trans Z.za
lemma hub : a ∈ hubs X D := by
  obtain ⟨b,B,h⟩ := Z.both (e:=1) (by norm_num)
  obtain ⟨c,C,k⟩ := Z.both (e:= -1) (by norm_num)
  have hn : b ≠ c := by rintro rfl;exact h.skew (spin_neg.mp k)
  exact hub_of Z.xa (active_sub B.right) (active_sub C.right) hn (Z.base_pin B) (Z.base_pin C)

lemma after (K : Tip (active X D) e a u) : Spin e a z u := by
  obtain ⟨b,B,h⟩ := Z.both K.sign
  exact (spin_cases K.sign (Z.nonzero K.toBase (last_rest Z.hz) Z.az)).resolve_left
    (fun k => h.skew (Z.before_tip K Z.xz k B))

lemma only (hx : x ∈ X) (hzx : dist z x = s) : a = x := by
  by_contra hn
  obtain ⟨e,H⟩ := Z.join_s (last_rest Z.hz) Z.va (last_pin Z.hz hx hzx) hn Z.za hzx
  obtain ⟨b,q,J⟩ := Z.join_jump H Z.hz
  exact (Z.after ((Z.tip_outer Z.va).mp J.start)).skew (H.side J)

lemma solo : z ∈ solos X D s := by
  refine mem_sdiff.mpr ⟨Z.yz,fun h => ?_⟩
  obtain ⟨b,c,H⟩ := Z.choose_join h (e:=1) (by norm_num)
  exact H.ne ((Z.only H.ha H.za).symm.trans (Z.only H.hb H.zb))

lemma touch (hw : w ∈ lastLayer X D s) (hzw : dist z w = t) :
    ∃ u, Base (active X D) a u ∧ dist w u = s := by
  by_contra! hn
  have h (u : Pt) (U : Base (active X D) a u) (e : ℝ) (he : e^2=1) (k : Spin e a z u) :
      Spin e a z w := by
    have hwu := Z.cap_t (last_X hw) (active_sub U.right)
      ((Z.rest_limit (last_rest hw) (active_sub U.right)).lt_of_ne (hn u U))
    exact k.transport he (scale_reach Z.pos Z.positive Z.gap Z.tpos (Z.base_pin U) Z.az
      ((dist_comm ..).trans_le (Z.rest_limit (last_rest hw) Z.xa))
      ((dist_comm ..).trans_le hwu) hzw.ge (hzw.le.trans Z.lt.le))
  obtain ⟨b,B,k⟩ := Z.both (e:=1) (by norm_num)
  obtain ⟨c,C,l⟩ := Z.both (e:= -1) (by norm_num)
  exact (h b B 1 (by norm_num) k).skew (spin_neg.mp (h c C (-1) (by norm_num) l))

end LowSeat
end

-- LowWing
section
structure LowWing (X : Finset Pt) (D s t e : ℝ) (a u z : Pt) : Prop extends LowThird X D s t where
  edge : Base (active X D) a u
  hz : z ∈ lastLayer X D s
  za : dist z a = s
  sign : e^2=1
  dir : Spin e a z u

namespace LowWing
variable (Z : LowWing X D s t e a u z)
include Z

lemma xa : a ∈ X := active_sub Z.edge.left
lemma xu : u ∈ X := active_sub Z.edge.right
lemma xz : z ∈ X := last_X Z.hz
lemma rz : z ∈ rest X D := last_rest Z.hz
lemma yz : z ∈ singleEnd X D s := Z.hit_single Z.hz Z.xa Z.za
lemma az : dist a z = s := (dist_comm ..).trans Z.za
lemma au : dist a u = D := Z.base_pin Z.edge
lemma ua : dist u a = D := Z.base_pin Z.edge.flip
lemma zu : dist z u < t := Z.opposite Z.hz Z.edge Z.za
lemma uz : dist u z < t := (dist_comm ..).trans_lt Z.zu

lemma tip : Tip (active X D) (-e) u a :=
  Z.tip_at (sign_neg Z.sign) Z.edge Z.rz Z.az Z.dir.rev

lemma mate (B : Base (active X D) u b) (hn : b ≠ a) : dist z b ≤ t := by
  by_contra! ht
  exact Z.no_corner ⟨Z.toTop,Z.xu,Z.xa,active_sub B.right,hn.symm,Z.ua,Z.base_pin B,Z.rz,
    Z.za,Z.next Z.xz (active_sub B.right) (Z.rest_limit Z.rz (active_sub B.right)) ht⟩

lemma other_side (hw : w ∈ X) (huw : s ≤ dist u w) (hzw : dist z w ≤ t) :
    Spin e a w u := by
  apply spin_neg.mp
  have hh := Z.same_side Z.au Z.az huw (Z.bound _ Z.xu _ hw) hzw
  exact Z.dir.rev.transport (sign_neg Z.sign) (by rwa [mul_comm])

lemma other_tip (hw : w ∈ lastLayer X D s) (hwu : dist w u = s) (hzw : dist z w ≤ t) :
    LowWing X D s t (-e) u a w :=
  ⟨Z.toLowThird,Z.edge.flip,hw,hwu,sign_neg Z.sign,
    (Z.other_side (last_X hw) (by rw [dist_comm,hwu]) hzw).rev.rot⟩

lemma wide (hu : u ∈ hubs X D) : D-t ≤ dist u z := by
  have ha : a ∈ visible X u D := (Z.contact hu Z.edge.flip Z.rz Z.za).ha
  obtain ⟨b,h⟩ := Z.another_end hu ha
  have := Z.mate h.V h.ne.symm
  linarith only [this,h.uc,dist_triangle u z b]

end LowWing
end

-- LowRod
section
structure LowRod (X : Finset Pt) (D s t e : ℝ) (a u z : Pt) : Prop extends LowThird X D s t where
  edge : Base (active X D) a u
  za : dist z a = s
  sign : e^2=1
  dir : Spin e a z u
  posn : z ∈ lastLayer X D s ∨ Step (outer X D s) e z u

lemma LowWing.rod (Z : LowWing X D s t e a u z) : LowRod X D s t e a u z :=
  ⟨Z.toLowThird,Z.edge,Z.za,Z.sign,Z.dir,.inl Z.hz⟩

lemma LowThird.rod (G : LowThird X D s t)
    (B : Base (active X D) a u) (L : Step (outer X D s) e z u) (hza : dist z a = s) :
    LowRod X D s t e a u z :=
  ⟨G,B,hza,L.sign,(L.side (pin_outer B.left) (ne_of_length hza G.positive) B.ne.symm).rot.rot,.inr L⟩

namespace LowRod
variable (F : LowRod X D s t e a u z)
include F

lemma xa : a ∈ X := active_sub F.edge.left
lemma xu : u ∈ X := active_sub F.edge.right
lemma xz : z ∈ X := F.posn.elim (fun h => last_X h) (fun L => outer_X L.left)
lemma az : dist a z = s := (dist_comm ..).trans F.za
lemma au : dist a u = D := F.base_pin F.edge
lemma ua : dist u a = D := F.base_pin F.edge.flip
lemma uz : dist u z ≤ t := F.mixed F.xa F.xu F.xz F.au F.az
lemma zu : dist z u ≤ t := (dist_comm ..).trans_le F.uz
lemma wing (hz : z ∈ lastLayer X D s) : LowWing X D s t e a u z :=
  ⟨F.toLowThird,F.edge,hz,F.za,F.sign,F.dir⟩
lemma cases : LowWing X D s t e a u z ∨ Step (outer X D s) e z u :=
  F.posn.imp_left (fun h => F.wing h)
lemma front : Spin (-e) u z a := F.dir.rev.rot

lemma dist_diff (K : LowRod X D s t e a u w) (h : dist u z = dist u w) : z = w := by
  apply eq_of_radii_on_side F.edge.ne (F.az.trans K.az.symm) h
  have k := mul_pos F.dir.rev K.dir.rev
  rw [mul_mul_mul_comm,← sq,sign_neg F.sign,one_mul] at k
  exact k.le

lemma other_short (L : Step (outer X D s) e a w) (hwu : dist w u = s) : dist z w ≤ t := by
  by_cases hzw : z = w
  · rw [hzw,dist_self];exact F.tpos.le
  have hw := outer_X L.right
  rcases F.posn with hz|K
  · by_contra! k
    have h := F.next (last_X hz) hw (F.rest_limit (last_rest hz) hw) k
    have vw := last_pin hz hw h
    obtain ⟨f,Z⟩ := F.join_s (last_rest hz) F.edge.left vw L.ne F.za h
    obtain ⟨b,q,J⟩ := F.join_jump Z hz
    have H := L.side (pin_outer F.edge.right) F.edge.ne (ne_of_length hwu F.positive)
    have W := J.edge.side (pin_outer F.edge.right) F.edge.ne (ne_of_length hwu F.positive)
    have he := H.sign_eq W L.sign J.edge.sign
    subst f
    exact F.dir.skew (F.before_tip ((F.tip_outer F.edge.left).mp J.start)
      F.xz (Z.side J) F.edge)
  apply F.cap_t F.xz hw
  have h := F.outer_held.outer_cost K.left K.right L.left L.right F.dir.rot
    (L.side K.left F.dir.ab (Ne.symm hzw)).rot.rot
  rw [F.ua,F.za,dist_comm u w,hwu] at h
  linarith only [h,F.gap]

end LowRod
end

-- LowRodOrder
section
lemma LowThird.before_outer (G : LowThird X D s t)
    (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hu : u ∈ X) (hw : w ∈ outer X D s)
    (hza : dist z a = s) (hau : dist a u = D) (hzu : dist z u ≤ s)
    (haw : dist a w ≤ s) (he : e^2 = 1) (h : Spin e a z u) (k : Spin e a w u) :
    Spin e a w z := by
  have hn : turn a w z ≠ 0 := by
    rw [turn_cycle,turn_cycle]
    exact G.outer_insert hz ha hza hw haw k.ab
  apply (spin_cases he hn).resolve_right
  intro ht
  have haz := (dist_comm a z).trans hza
  have ha' : 0 ≤ along a z u := inside_along (hzu.trans_eq haz.symm)
  have H : MidRay e a z w u := ⟨he,ht,k,h,ha'⟩
  obtain ⟨q,hq,_,bd⟩ := G.outer_support hw
  have haq : a ≠ q := by
    intro hq'
    subst q
    have := bd u hu
    rw [dist_comm,hau,dist_comm w a] at this
    exact G.gap.not_ge (this.trans haw)
  have up (x : Pt) (hx : x ∈ X) : dist q x ≤ dist w q := (dist_comm ..).trans_le (bd x hx)
  have hk := H.support G.positive haz.ge (G.gap.le.trans_eq hau.symm) haw haq (bd _ ha)
    (dist_comm w q).le (up _ (last_X hz)) (up _ hu)
  exact hk.1.not_ge ((dist_comm ..).trans_le (G.rest_limit (last_rest hz) (outer_X hq)))

namespace LowRod
variable (F : LowRod X D s t e a u z)
include F

lemma short (H : LowRod X D s t (-e) u a w) : dist z w ≤ t := by
  rcases H.posn with hw|L
  · rcases F.posn with hz|K
    · exact F.last_diam hz hw
    exact (dist_comm ..).trans_le (H.other_short K.rev F.za)
  exact F.other_short (by simpa using L.rev) H.za

lemma outer_first (H : LowRod X D s t (-e) u a w) (L : Step (outer X D s) e a w) :
    Spin e a w z := by
  have h : Spin e a w u := spin_neg.mp H.dir.rot.rot
  rcases F.posn with hz|K
  · exact F.before_outer hz F.xa F.xu L.right F.za F.au (F.zu.trans F.lt.le)
      (H.uz.trans F.lt.le) F.sign F.dir h
  exact L.side K.left F.dir.ab (fun hh => by
    subst w
    exact F.lt.not_ge (F.az.symm.trans_le H.uz))

lemma far_first (H : LowRod X D s t (-e) u a w) (hr : D-t ≤ dist a w) :
    Spin e a w z := by
  have h : Spin e a w u := spin_neg.mp H.dir.rot.rot
  exact spin_neg.mp (spin_compare F.dir.rev h.rev (sign_neg F.sign)
    (F.far_proj F.au (.inr F.az) H.za F.uz hr H.uz))

lemma closer (H : LowRod X D s t e a u w) (h : dist u w < dist u z) :
    Spin e a z w :=
  spin_neg.mp (spin_radius H.dir.rev F.dir.rev (sign_neg F.sign) (H.az.trans F.az.symm) h)

end LowRod
end

-- LowCross
section
def LowFirst (X : Finset Pt) (D s t e : ℝ) (a u z : Pt) :=
  ∀ ⦃y⦄, LowRod X D s t e a u y → dist u z ≤ dist u y

lemma LowRod.first_unique (F : LowRod X D s t e a u z) (H : LowRod X D s t e a u w)
    (h : LowFirst X D s t e a u z) (k : LowFirst X D s t e a u w) : z = w :=
  F.dist_diff H ((h H).antisymm (k F))

structure LowCross (X : Finset Pt) (D s t e : ℝ) (a u z w : Pt) : Prop
    extends LowRod X D s t e a u z where
  other : LowRod X D s t (-e) u a w
  zw : dist z w = t

namespace LowCross
variable (K : LowCross X D s t e a u z w)
include K

lemma rev : LowCross X D s t (-e) u a w z :=
  ⟨K.other,by rw [neg_neg];exact K.toLowRod,(dist_comm ..).trans K.zw⟩

lemma wz : dist w z = t := (dist_comm ..).trans K.zw
lemma aw : dist a w ≤ t := K.other.uz
lemma wu : dist w u = s := K.other.za
lemma uw : dist u w = s := K.other.az
lemma xw : w ∈ X := K.other.xz
lemma side : Spin e a w u := spin_neg.mp K.other.dir.rot.rot

lemma first (h : Spin e a w z) : LowFirst X D s t e a u z := by
  intro y F
  by_contra! hn
  have hzy := K.closer F hn
  have hwy := K.outer_trans (pin_outer K.edge.left) K.xw K.xz F.xz h hzy
  have h₁ := ray_order (sign_neg K.sign) hzy.rev h.rev hwy.rev (K.az.trans F.az.symm)
  exact h₁.not_ge ((F.short K.other).trans_eq K.zw.symm)

lemma outer_first' (L : Step (outer X D s) e a w) : LowFirst X D s t e a u z :=
  K.first (K.outer_first K.other L)

lemma wide_first (hr : D-t ≤ dist a w) : LowFirst X D s t e a u z :=
  K.first (K.far_first K.other hr)

lemma second (h : ¬LowFirst X D s t e a u z) :
    LowWing X D s t (-e) u a w ∧ dist a w < D-t ∧ a ∈ tipsD X D := by
  have W : LowWing X D s t (-e) u a w := K.other.cases.resolve_right
    (fun L => h (K.outer_first' (by simpa using L.rev)))
  have hr : dist a w < D-t := lt_of_not_ge fun hr => h (K.wide_first hr)
  exact ⟨W,hr,mem_sdiff.mpr ⟨K.edge.left,fun ha => hr.not_ge (W.wide ha)⟩⟩

lemma small (h : ¬LowFirst X D s t e a u z) : s * dist a w < D^2-s^2 := by
  have hx : dist a w * along a u z ≤ dist a z * along a u w :=
    le_of_not_gt fun ht => h (K.first (spin_neg.mp (spin_compare K.dir.rev K.side.rev
      (sign_neg K.sign) ht)))
  rw [K.az] at hx
  have ha := along_eq a u w
  have hb := along_eq a u z
  rw [K.au,K.uw] at ha
  rw [K.au,K.az] at hb
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr (K.aw.trans K.lt.le))
  linarith only [hx,congrArg (fun v => s*v) ha,congrArg (fun v => dist a w*v) hb,
    mul_lt_mul_of_pos_left ((sq_lt_sq₀ dist_nonneg K.positive.le).mpr
      (K.uz.trans_lt K.lt)) (dist_pos.mpr K.side.ab)]

end LowCross
end

-- LowWitness
section
lemma open_sector_bound (hs : 0 < s) (h : Spin e a z u) (k : Spin e a w u) (h' : ¬Spin e a w z)
    (ha : dist a z = s) (hu : dist a u = D) (hd : s < D)
    (hy : dist a y ≤ s) (hzy : dist z y ≤ s) (huy : dist u y ≤ s) :
    dist a w * dist a y^2 ≤ 2*s * along a y w := by
  have hx : 0 ≤ e*turn a z w := by
    rw [turn_swap,mul_neg,neg_nonneg]
    exact le_of_not_gt h'
  have h₁ := along_eq a y u
  have h₂ := along_eq a y z
  rw [hu,dist_comm y u] at h₁
  rw [ha,dist_comm y z] at h₂
  have hz : s * dist a y^2 ≤ 2*s*along a y z := by
    linarith only [congrArg (fun v => s*v) h₂,mul_le_mul_of_nonneg_left (sq_cap hzy) hs.le]
  have hd' : D * dist a y^2 ≤ 2*s*along a y u := by
    linarith only [congrArg (fun v => s*v) h₁,mul_le_mul_of_nonneg_left (sq_cap huy) hs.le,
      mul_le_mul_of_nonneg_left (sq_cap hy) (sub_nonneg.mpr hd.le),
      mul_nonneg hs.le (mul_nonneg (sub_nonneg.mpr hd.le) (le_trans hs.le hd.le))]
  have h₃ : e*turn a z u * dist a w ≤ e*turn a z w*D + e*turn a w u*s := by
    have hm := spin_dot e a w z w u
    rw [along_last,along_commute a w z] at hm
    have hw := along_upper a z w
    have hw' := along_upper a w u
    rw [ha] at hw
    rw [hu] at hw'
    apply le_of_mul_le_mul_right _ (dist_pos.mpr k.ab)
    linarith only [hm,mul_le_mul_of_nonneg_left hw (le_of_lt k),mul_le_mul_of_nonneg_left hw' hx]
  apply le_of_mul_le_mul_left _ (show 0 < e*turn a z u from h)
  linarith only [mul_le_mul_of_nonneg_left hz (le_of_lt k),mul_le_mul_of_nonneg_left hd' hx,
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg (dist a y)),congrArg (fun v => 2*s*v) (spin_dot e a y z w u)]

namespace LowCross
variable (K : LowCross X D s t e a u z w)
include K

lemma witness (h : ¬LowFirst X D s t e a u z)
    (hay : dist a y ≤ dist w y) (hzy : dist z y ≤ s) (huy : dist u y ≤ s)
    (hy : t ≤ dist w y) (hy' : dist w y ≤ s) : False := by
  have hm := open_sector_bound K.positive K.dir K.side (fun k => h (K.first k)) K.az K.au
    K.gap (hay.trans hy') hzy huy
  have h₀ := along_eq a y w
  rw [dist_comm y w] at h₀
  have hs : s * dist a w < dist w y^2 := (K.small h).trans_le
    ((show D^2-s^2 ≤ t^2 by linarith only [K.length]).trans ((sq_le_sq₀ K.tpos.le dist_nonneg).mpr hy))
  linarith only [hm,congrArg (fun v => s*v) h₀,mul_lt_mul_of_pos_left hs (dist_pos.mpr K.side.ab),
    mul_le_mul_of_nonneg_left (sq_cap hay) (sub_nonneg.mpr (K.aw.trans K.lt.le))]

lemma solo (h : ¬LowFirst X D s t e a u z) : w ∈ solos X D s := by
  have W := (K.second h).1
  refine mem_sdiff.mpr ⟨W.yz,fun hh => ?_⟩
  obtain ⟨y,hy,hn⟩ := exists_mem_ne (show 1 < (shell (active X D) w s).card from
    (mem_heavy.mp hh).2) u
  obtain ⟨hy,hwy⟩ := mem_shell.mp hy
  have yx := active_sub hy
  have hay := K.cap _ K.xa _ yx (fun hd => K.no_corner ⟨K.toTop,K.xa,K.xu,yx,hn.symm,
    K.au,hd,W.rz,K.wu,hwy⟩)
  have hzy := K.cap _ K.xz _ yx (fun hd => (K.opposite W.hz
    (K.pin_base K.xz yx hd).flip hwy).ne K.wz)
  have huy := K.cap _ K.xu _ yx (fun hd => K.no_both W.rz K.xu yx hd K.wu hwy)
  exact K.witness h (hay.trans_eq hwy.symm) hzy huy (K.lt.le.trans_eq hwy.symm) hwy.le

end LowCross
end

-- LowSoloPair
section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma outside_pin (B : Base (active X D) a b) (hu : u ∈ active X D)
    (he : e^2=1) (hh : ¬ Dry X D s ∨ 3 ≤ components X D) :
    ∃ x ∈ outer X D s, u ≠ x ∧ Spin e a x b := by
  rcases hh with hr|hj
  · obtain ⟨x,hx,v,hv,hxv⟩ := G.has_inside hr
    have hk : x ∈ innerEnds X D s := mem_pin hx hv hxv
    obtain ⟨y,F⟩ := G.outer_paired.pair (inner_outer hk)
    have hy := (G.inner_mate hk F).1
    have H := (G.base_outer B.left).mpr B
    rcases H.held.spin_or he H.left H.right F.left H.ne (active_ne_inner B.left hk)
        (active_ne_inner B.right hk) with k|k
    · exact ⟨y,F.right,active_ne_inner hu hy,spin_neg.mp (H.cross F (sign_neg he) k.rev
        (active_ne_inner B.left hy) (active_ne_inner B.right hy))⟩
    exact ⟨x,F.left,active_ne_inner hu hk,k⟩
  obtain ⟨p,q,P,h,_,hn⟩ := G.far_strip hj B u he
  exact ⟨p,pin_outer P.left,fun he => hn (.inl he),h⟩

lemma room_of_solo (hz : z ∈ solos X D s) : ¬ Dry X D s ∨ 3 ≤ components X D := by
  by_contra! k
  have hj := G.two_components
  have hj' : components X D = 2 := by omega
  have F := (G.two_isolate hj' (G.two_hub hj' k.1)).2.2
  have := F.few_hubs hj' ⟨z,hz⟩
  have := G.dry_two hj' k.1
  omega

lemma adjacent_pair (L : Step (outer X D s) e a u) (K : Step (outer X D s) e u b)
    (hu : u ∈ active X D) (hh : ¬ Dry X D s ∨ 3 ≤ components X D) : dist a b ≤ s := by
  apply G.cap _ (outer_X L.left) _ (outer_X K.right)
  intro h
  have B := G.pin_base (outer_X L.left) (outer_X K.right) h
  obtain ⟨x,hx,hn,H⟩ := G.outside_pin B hu L.sign hh
  exact (K.side hx hn H.bc.symm).skew
    (G.outer_held.mid_spin L.left L.right hx K.right (L.side hx H.ab hn) H)

lemma solo_t_pair (hz : z ∈ solos X D s) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = t) (hzb : dist z b = t) : dist a b ≤ s := by
  apply G.cap _ ha _ hb
  intro h
  have B := G.pin_base ha hb h
  have hy := (mem_sdiff.mp hz).1
  obtain ⟨e,u,F⟩ := G.tap hy (pin_outer B.left) hza
  obtain ⟨f,v,H⟩ := G.tap hy (pin_outer B.right) hzb
  obtain rfl : v = u := simple_unique (solo_simple hz) H.xa F.xa H.za F.za
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (H.sign.trans F.sign.symm) with rfl|rfl
  · exact B.ne (F.edge.unique H.edge)
  exact G.gap.not_ge (h.symm.trans_le (G.adjacent_pair F.edge.rev H.edge F.va (G.room_of_solo hz)))

end LowThird
end

-- LowFree
section
def lowFree (X : Finset Pt) (D s t : ℝ) (u z : Pt) :=
  z ∈ solos X D s ∧ ∀ ⦃x⦄, x ∈ X → dist z x = t → dist x u = s

namespace LowCross
variable (K : LowCross X D s t e a u z w)
include K

lemma free (h : ¬ LowFirst X D s t e a u z) : lowFree X D s t a w := by
  obtain ⟨W,_,ha⟩ := K.second h
  have hw := K.solo h
  refine ⟨hw,?_⟩
  intro y hy hwy
  have huy := K.cap _ K.xu _ hy (fun hd => (K.opposite W.hz (K.pin_base K.xu hy hd) W.za).ne hwy)
  have hzy := K.solo_t_pair hw K.xz hy K.wz hwy
  rw [dist_comm y a]
  apply K.next K.xa hy (K.cap _ K.xa _ hy ?_)
  · exact lt_of_not_ge fun hd => K.witness h (hd.trans_eq hwy.symm) hzy huy hwy.ge
      (hwy.le.trans K.lt.le)
  intro hd
  have hh := tipsD_unique ha hy K.xu hd K.au
  subst y
  exact K.lt.ne (hwy.symm.trans K.wu)

lemma end_only (H : LowCross X D s t e a u x w)
    (h : dist u x < dist u z) : LowFirst X D s t e a u x := by
  intro y Y
  by_contra! hn
  have h₁ := K.closer H.toLowRod h
  have h₂ := H.closer Y hn
  have h₃ := K.closer Y (hn.trans h)
  have ha : 0 ≤ along a z y := by
    have hd := along_eq a z y
    rw [K.az,Y.az] at hd
    linarith only [hd,K.strong_ratio,sq_cap (K.bound _ K.xz _ Y.xz)]
  have M : MidRay e a z x y := ⟨K.sign,h₁,h₂,h₃,ha⟩
  have hz := along_eq a w z
  have hx := along_eq a w x
  have hy := along_eq a w y
  rw [K.az,K.wz] at hz
  rw [H.az,H.wz] at hx
  rw [Y.az,dist_comm w y] at hy
  apply M.lower (u:=w)
  · rw [rayProj,rayProj,K.az,H.az]
    exact div_le_div_of_nonneg_right (by linarith only [hx,hz]) K.positive.le
  · rw [rayProj,rayProj,H.az,Y.az]
    exact div_le_div_of_nonneg_right (by linarith only [hx,hy,sq_cap (Y.short K.other)]) K.positive.le
  rw [rayProj,K.az]
  exact div_pos (by linarith only [hz,sq_nonneg (dist a w),
    (sq_lt_sq₀ K.tpos.le K.positive.le).mpr K.lt]) K.positive

lemma second_unique (H : LowCross X D s t e a u x w)
    (k : ¬LowFirst X D s t e a u z) (h : ¬LowFirst X D s t e a u x) : z = x :=
  K.dist_diff H.toLowRod ((le_of_not_gt fun hh => h (K.end_only H hh)).antisymm
    (le_of_not_gt fun hh => k (H.end_only K hh)))

end LowCross
end

-- LowLink
section
structure LowLink (X : Finset Pt) (D s t e : ℝ) (a u z w : Pt) : Prop
    extends LowWing X D s t e a u z where
  hw : w ∈ lastLayer X D s
  wu : dist w u = s
  zw : dist z w = t

lemma LowThird.link_sign (G : LowThird X D s t)
    (B : Base (active X D) a u) (hz : z ∈ lastLayer X D s) (hw : w ∈ lastLayer X D s)
    (hza : dist z a = s) (hwu : dist w u = s) (hzw : dist z w = t) :
    ∃ e, LowLink X D s t e a u z w := by
  have h := G.nonzero B (last_rest hz) ((dist_comm ..).trans hza)
  obtain ⟨e,he,h⟩ := dir_of_ne h
  exact ⟨-e,⟨G,B,hz,hza,sign_neg he,spin_neg.mpr h⟩,hw,hwu,hzw⟩

namespace LowLink
variable (K : LowLink X D s t e a u z w)
include K

lemma rev : LowLink X D s t (-e) u a w z :=
  ⟨K.other_tip K.hw K.wu K.zw.le,K.hz,K.za,(dist_comm ..).trans K.zw⟩

lemma pair : LowCross X D s t e a u z w :=
  ⟨K.rod,K.rev.rod,K.zw⟩

lemma last : Tip (active X D) e a u := by simpa using K.rev.tip

lemma before (B : Base (active X D) a v) (hn : v ≠ u) : Spin e a v z := by
  have hv := K.rev.mate B hn
  have hm : D-t ≤ dist a w := by
    linarith only [hv,K.base_pin B,dist_triangle a w v]
  have h := K.pair.far_first K.rev.rod hm
  rcases spin_cases K.sign (K.nonzero B K.rz K.az) with k|k
  · exact k
  have ht := scale_reach K.pos K.positive K.gap K.tpos (K.base_pin B) K.az
    (K.pair.aw.trans K.lt.le) ((dist_comm ..).trans_le hv) K.zw.ge (K.zw.le.trans K.lt.le)
  exact (h.skew (k.transport K.sign ht)).elim

lemma interior (ha : a ∈ hubs X D) : LowSeat X D s t a z := by
  have hx := (K.contact ha K.edge K.rev.rz K.wu).ha
  obtain ⟨v,L⟩ := K.another_end ha hx
  exact K.seat K.hz K.za K.edge L.V K.sign K.dir (K.before L.V L.ne.symm)

lemma rod_first (ha : a ∈ hubs X D) : LowFirst X D s t e a u z :=
  K.pair.wide_first (K.rev.wide ha)

lemma unique_left (H : LowLink X D s t e a u x y) (ha : a ∈ hubs X D) : z = x :=
  K.rod.first_unique H.rod (K.rod_first ha) (H.rod_first ha)

end LowLink
end

-- LowArm
section
structure LowArm (X : Finset Pt) (D s t e : ℝ) (a u z b : Pt) : Prop extends LowTap X D s t e z a b where
  base : Base (active X D) a u
  long : s ≤ dist u b
  sel : (Tip (active X D) e a u ∧ LowSeat X D s t a z) ∨ Tip (active X D) (-e) a u

structure LowLocal (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) : Prop extends LowTap X D s t e z a b where
  near : ∃ u q, Jump (outer X D s) e a b u q ∧ dist u b ≤ t

lemma LowTap.select (F : LowTap X D s t e z a b) :
    LowLocal X D s t e a b z ∨ ∃ u, LowArm X D s t e a u z b := by
  obtain ⟨u,U⟩ := F.pins_paired.tip F.sign F.va
  rcases F.directions U.toBase with ⟨_,h⟩|⟨k,h⟩
  · obtain ⟨q,J⟩ := F.near_jump U h
    exact .inl ⟨F,u,q,J,h⟩
  obtain ⟨v,V⟩ := F.pins_paired.tip (sign_neg F.sign) F.va
  rcases F.directions V.toBase with ⟨l,_⟩|⟨_,hh⟩
  · exact .inr ⟨u,F,U.toBase,h,.inl ⟨U,F.seat F.hz F.za U.toBase V.toBase F.sign k l⟩⟩
  exact .inr ⟨v,F,V.toBase,hh,.inr V⟩

namespace LowArm
variable (F : LowArm X D s t e a u z b)
include F

lemma tip : Tip (active X D) (-e) u a := F.far_tip F.base F.long
lemma dir : Spin e a z u := F.far_side F.base F.long
lemma wing : LowWing X D s t e a u z := ⟨F.toLowThird,F.base,F.hz,F.za,F.sign,F.dir⟩
lemma xu : u ∈ X := active_sub F.base.right
lemma au : dist a u = D := F.base_pin F.base

lemma unique_arm (H : LowArm X D s t e a u w x) : z = w ∧ b = x := by
  obtain rfl := F.edge.unique H.edge
  exact ⟨F.unique H.toLowTap,rfl⟩

lemma last_seat (U : Tip (active X D) e a u) (ha : a ∈ hubs X D) :
    LowSeat X D s t a z :=
  (F.sel.resolve_right fun H => (mem_sdiff.mp (F.is_tipD U H)).2 ha).2

lemma shared (h : dist u b = D) :
    Tip (active X D) e a u := by
  have A := (F.base_outer F.va).mpr F.base
  have B := (F.base_outer F.base.right).mpr (F.pin_base F.xu F.xb h)
  exact (F.tip_outer F.va).mp (Base.common_tip F.edge A B.flip)

lemma hub_step (hu : u ∈ hubs X D) : dist u b = D := by
  have H : ¬ Tip (outer X D s) e u a :=
    fun H => (mem_sdiff.mp (F.is_tipD ((F.tip_outer F.base.right).mp H) F.tip)).2 hu
  exact F.outer_D F.base.right ((F.outer_paired.share_unique F.edge
    ((F.base_outer F.va).mpr F.base)).mpr H).flip

lemma value (hu : u ∉ hubs X D) : dist u b = s := by
  refine (F.cap _ F.xu _ F.xb ?_).antisymm F.long
  exact fun h => hu (hub_of F.xu F.xa F.xb F.edge.ne (F.base_pin F.base.flip) h)

lemma cross (h : dist u b = s) : LowCross X D s t e a u z b :=
  ⟨F.wing.rod,F.rod F.base.flip F.edge.rev ((dist_comm ..).trans h),F.zb⟩

end LowArm

namespace LowLocal
variable (F : LowLocal X D s t e a b z)
include F

lemma near_all (B : Base (active X D) a u) : Spin e a u z := by
  obtain ⟨v,q,J,h⟩ := F.near
  have V := (F.tip_outer F.va).mp J.start
  exact F.before_tip V F.xz (F.near_side V.toBase h) B

lemma short (B : Base (active X D) a u) : dist u b ≤ t := F.outward B (F.near_all B)

lemma only (hx : x ∈ X) (hzx : dist z x = s) : a = x := by
  by_contra hn
  obtain ⟨f,Z⟩ := F.join_s F.rz F.va (last_pin F.hz hx hzx) hn F.za hzx
  obtain ⟨p,q,J⟩ := F.join_jump Z F.hz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (Z.sign.trans F.sign.symm) with rfl|rfl
  · obtain rfl := F.edge.unique J.edge
    exact F.lt.ne (F.zb.symm.trans hzx)
  exact (F.near_all ((F.base_outer F.va).mp J.start.toBase)).skew (spin_neg.mp (Z.side J))

lemma solo : z ∈ solos X D s := by
  refine mem_sdiff.mpr ⟨F.yz,fun hh => ?_⟩
  obtain ⟨p,q,H⟩ := F.choose_join hh (e:=1) (by norm_num)
  exact H.ne ((F.only H.ha H.za).symm.trans (F.only H.hb H.zb))

end LowLocal
end

-- LowLeg
section
structure LowLeg (X : Finset Pt) (D s t e : ℝ) (a u z : Pt) : Prop extends LowThird X D s t where
  edge : Base (active X D) a u
  kind : (Step (outer X D s) e z u ∧ s ≤ dist z a) ∨
    (LowWing X D s t e a u z ∧ (Tip (active X D) (-e) a u ∨
      (Tip (active X D) e a u ∧ LowSeat X D s t a z)))

namespace LowLeg
variable (F : LowLeg X D s t e a u z)
include F

lemma sign : e^2=1 := F.kind.elim (fun h => h.1.sign) (fun h => h.1.sign)
lemma xa : a ∈ X := active_sub F.edge.left
lemma xu : u ∈ X := active_sub F.edge.right
lemma xz : z ∈ X := F.kind.elim (fun h => outer_X h.1.left) (fun h => h.1.xz)
lemma au : dist a u = D := F.base_pin F.edge
lemma ua : dist u a = D := F.base_pin F.edge.flip
lemma long : s ≤ dist z a := F.kind.elim And.right (fun h => h.1.za.ge)
lemma long' : s ≤ dist a z := F.long.trans_eq (dist_comm ..)

lemma dir : Spin e a z u := by
  rcases F.kind with ⟨L,_⟩|h
  · exact (L.side (pin_outer F.edge.left) (dist_pos.mp (F.positive.trans_le F.long))
      F.edge.ne.symm).rot.rot
  exact h.1.dir

lemma cases : dist z a = D ∨ dist z a = s :=
  or_iff_not_imp_left.mpr fun h => (F.cap _ F.xz _ F.xa h).antisymm F.long

lemma outer_step (hz : z ∈ outer X D s) : Step (outer X D s) e z u :=
  (F.kind.resolve_right fun h => outer_disjoint_last hz h.1.hz).1

lemma inner (hz : z ∈ lastLayer X D s) :
    LowWing X D s t e a u z ∧ (Tip (active X D) (-e) a u ∨
      (Tip (active X D) e a u ∧ LowSeat X D s t a z)) :=
  F.kind.resolve_left fun h => outer_disjoint_last h.1.left hz

lemma large_step (h : dist z a = D) : Step (outer X D s) e z u :=
  F.outer_step (pin_outer (mem_pin F.xz F.xa h))

lemma large (h : dist z a = D) :
    ¬Tip (active X D) (-e) a u ∧ Tip (active X D) (-e) u a := by
  have B := (F.base_outer F.edge.right).mpr F.edge.flip
  have V := (F.base_outer F.edge.left).mpr (F.pin_base F.xz F.xa h).flip
  have L := (F.large_step h).rev
  exact ⟨fun H => (F.outer_paired.share_unique L B).mp V.flip
    ((F.tip_outer F.edge.left).mpr H),(F.tip_outer F.edge.right).mp (Base.common_tip L B V.flip)⟩

lemma not_last (h : ¬Tip (active X D) (-e) u a) :
    Step (outer X D s) e z u ∧ dist z a = s := by
  exact ⟨(F.kind.resolve_right fun k => h k.1.tip).1,F.cases.resolve_left
    fun hd => h (F.large hd).2⟩

lemma small (h : dist z a = s) : LowRod X D s t e a u z :=
  ⟨F.toLowThird,F.edge,h,F.sign,F.dir,F.kind.elim (fun k => .inr k.1) (fun k => .inl k.1.hz)⟩

lemma small_cases (h : dist z a = s) :
    Tip (active X D) (-e) a u ∨ Tip (active X D) e a u ∧ LowSeat X D s t a z := by
  rcases F.kind with ⟨L,_⟩|k
  · apply Or.inl
    by_contra hn
    have B := (F.base_outer F.edge.right).mpr F.edge.flip
    have V := (F.outer_paired.share_unique L.rev B).mpr (fun H =>
      hn ((F.tip_outer F.edge.left).mp H))
    exact F.gap.ne (h.symm.trans ((dist_comm z a).trans (F.outer_D F.edge.left V.flip)))
  exact k.2

lemma no_short (h : Tip (active X D) (-e) a u) : dist z a = s :=
  F.cases.resolve_left fun hd => (F.large hd).1 h

lemma by_seat (h : dist z a = s) (n : ¬Tip (active X D) (-e) a u) :
    Tip (active X D) e a u ∧ LowSeat X D s t a z := (F.small_cases h).resolve_left n

end LowLeg
end

-- LowRow
section
namespace LowRod
variable (Z : LowRod X D s t e a u z)
include Z

lemma short_leg (H : LowLeg X D s t (-e) u a w) : dist z w ≤ t := by
  rcases H.cases with h|h
  · have L : Step (outer X D s) e a w := by simpa using (H.large_step h).rev
    rcases Z.cases with W|K
    · exact W.mate (Z.pin_base Z.xu H.xz ((dist_comm ..).trans h)) L.ne.symm
    have hn : w ≠ z := fun he => (Z.lt.trans Z.gap).not_ge (h.symm.trans_le (he.symm ▸ Z.zu))
    apply Z.cap_t Z.xz H.xz
    have hi := Z.outer_held.outer_cost K.left K.right L.left L.right Z.dir.rot
      (L.side K.left Z.dir.ab hn).rot.rot
    rw [Z.ua,Z.za,dist_comm u w,h] at hi
    linarith only [hi]
  exact Z.short (H.small h)

lemma first_leg (H : LowLeg X D s t (-e) u a w) (hzw : dist z w = t)
    (L : Step (outer X D s) e a w) : LowFirst X D s t e a u z := by
  have haw : dist a w ≤ s := by
    apply Z.cap _ Z.xa _ H.xz
    intro h
    exact Z.lt.not_ge (H.long'.trans (Z.two_fan_short Z.two_components Z.xa Z.xu H.xz Z.au h))
  have h : Spin e a w z := by
    rcases Z.posn with hz|K
    · exact Z.before_outer hz Z.xa Z.xu L.right Z.za Z.au (Z.zu.trans Z.lt.le)
        haw Z.sign Z.dir (spin_neg.mp H.dir.rot.rot)
    exact L.side K.left Z.dir.ab (ne_of_length hzw Z.tpos).symm
  intro y F
  by_contra! hn
  have hzy := Z.closer F hn
  have hwy := Z.outer_trans (pin_outer Z.edge.left) H.xz Z.xz F.xz h hzy
  have h₁ := ray_order (sign_neg Z.sign) hzy.rev h.rev hwy.rev (Z.az.trans F.az.symm)
  exact h₁.not_ge ((F.short_leg H).trans_eq hzw.symm)

end LowRod

structure LowRow (X : Finset Pt) (D s t e : ℝ) (a u z w : Pt) : Prop
    extends LowLeg X D s t e a u z where
  other : LowLeg X D s t (-e) u a w
  value : dist z w = s ∨ dist z w = t

namespace LowRow
variable (K : LowRow X D s t e a u z w)
include K

lemma rev : LowRow X D s t (-e) u a w z :=
  ⟨K.other,by rw [neg_neg];exact K.toLowLeg,by rw [dist_comm];exact K.value⟩

lemma xw : w ∈ X := K.other.xz
lemma lt_value : dist z w ≤ s := K.value.elim (fun h => h.le) (fun h => h.le.trans K.lt.le)
lemma long_value : t ≤ dist z w := K.value.elim (fun h => K.lt.le.trans_eq h.symm) (fun h => h.ge)
lemma small_value (h : dist z a = s) : dist z w = t :=
  ((K.small h).short_leg K.other).antisymm K.long_value

lemma cross (h : dist z a = s) (k : dist w u = s) : LowCross X D s t e a u z w :=
  ⟨K.small h,K.other.small k,K.small_value h⟩

lemma lose (h : dist z a = s) (k : ¬LowFirst X D s t e a u z) :
    dist w u = s ∧ lowFree X D s t a w := by
  have hu : dist w u = s := K.other.cases.resolve_left fun hh =>
    k ((K.small h).first_leg K.other (K.small_value h) (by simpa using (K.other.large_step hh).rev))
  exact ⟨hu,(K.cross h hu).free k⟩

end LowRow
end

-- LowEntry
section
lemma Frame.low_row (H : Frame (outer X D s) e s t u a z w) (G : LowThird X D s t)
    (B : Base (active X D) a u) : LowRow X D s t e a u z w := by
  refine ⟨⟨G,B,.inl ⟨H.first,?_⟩⟩,⟨G,B.flip,.inl ⟨H.last.rev,?_⟩⟩,H.long⟩
  · rcases H.left with V|k
    · rw [dist_comm,G.outer_D B.left V.flip];exact G.gap.le
    exact k.2.ge
  rcases H.right with V|k
  · rw [dist_comm,G.outer_D B.right V.flip];exact G.gap.le
  exact k.2.ge

lemma LowArm.row (F : LowArm X D s t e a u z w) : LowRow X D s t e a u z w :=
  ⟨⟨F.toLowThird,F.base,.inr ⟨F.wing,F.sel.symm⟩⟩,
    ⟨F.toLowThird,F.base.flip,.inl ⟨F.edge.rev,F.long.trans_eq (dist_comm ..)⟩⟩,.inr F.zb⟩

lemma LowLink.leg (H : LowLink X D s t e a u z w) : LowLeg X D s t e a u z := by
  refine ⟨H.toLowThird,H.edge,.inr ⟨H.toLowWing,?_⟩⟩
  by_cases h : a ∈ hubs X D
  · exact Or.inr ⟨H.last,H.interior h⟩
  exact Or.inl (H.tipD_both (mem_sdiff.mpr ⟨H.edge.left,h⟩) H.edge (sign_neg H.sign))

lemma LowLink.row (H : LowLink X D s t e a u z w) : LowRow X D s t e a u z w :=
  ⟨H.leg,H.rev.leg,.inr H.zw⟩

structure LowEntry (X : Finset Pt) (D s t e : ℝ) (a u z w : Pt) : Prop
    extends LowRow X D s t e a u z w where
  first : dist z a = s → LowFirst X D s t e a u z
  last : dist w u = s → LowFirst X D s t (-e) u a w

lemma LowRow.entry (K : LowRow X D s t e a u z w)
    (hz : z ∈ outer X D s) (hw : w ∈ outer X D s) :
    LowEntry X D s t e a u z w := by
  refine ⟨K,?_,?_⟩
  · exact fun h => (K.small h).first_leg K.other (K.small_value h)
      (by simpa using (K.other.outer_step hw).rev)
  exact fun h => (K.other.small h).first_leg K.rev.other (K.rev.small_value h) (K.outer_step hz).rev

namespace LowEntry
variable (K : LowEntry X D s t e a u z w)
include K

lemma flip : LowEntry X D s t (-e) u a w z :=
  ⟨K.rev,K.last,by rw [neg_neg];exact K.first⟩

lemma unique_left (H : LowEntry X D s t e a u x y) (h : dist z a = dist x a) :
    z = x := by
  rcases K.cases with k|k
  · exact (K.large_step k).rev.unique (H.large_step (h.symm.trans k)).rev
  have h' := h.symm.trans k
  exact (K.small k).first_unique (H.small h') (K.first k) (H.first h')

lemma unique (H : LowEntry X D s t e a u x y)
    (h : dist z a = dist x a) (k : dist w u = dist y u) : z = x ∧ w = y :=
  ⟨K.unique_left H h,K.flip.unique_left H.flip k⟩

end LowEntry
end

-- LowExtra
section
lemma LowLeg.seat_last (F : LowLeg X D s t e a u z) (H : LowSeat X D s t a z) :
    Tip (active X D) e a u :=
  ((F.inner H.hz).2.resolve_left fun h => F.dir.skew (spin_neg.mp (H.after h))).1

lemma LowLeg.selected (F : LowLeg X D s t e a u z) (H : LowLeg X D s t e a v z)
    (hz : z ∈ lastLayer X D s) : u = v := by
  by_cases k : LowSeat X D s t a z
  · exact (F.seat_last k).unique (H.seat_last k)
  exact ((F.inner hz).2.resolve_right fun h => k h.2).unique
    ((H.inner hz).2.resolve_right fun h => k h.2)

namespace LowRow
variable (K : LowRow X D s t e a u z w)
include K

lemma wing (hz : z ∈ lastLayer X D s) : LowWing X D s t e a u z := (K.inner hz).1

lemma touched (hz : z ∈ lastLayer X D s) : dist z w = t := K.small_value (K.wing hz).za

lemma arm (hz : z ∈ lastLayer X D s) (hw : w ∈ outer X D s) : LowArm X D s t e a u z w := by
  have Z := K.wing hz
  have L : Step (outer X D s) e a w := by simpa using (K.other.outer_step hw).rev
  have haw : dist a w ≤ s := K.cap _ K.xa _ K.xw fun h => K.lt.not_ge
    (K.other.long'.trans (K.two_fan_short K.two_components K.xa K.xu K.xw K.au h))
  have h := K.before_outer hz K.xa K.xu hw Z.za K.au (Z.zu.le.trans K.lt.le) haw K.sign K.dir
    (spin_neg.mp K.other.dir.rot.rot)
  exact ⟨⟨K.toLowThird,hz,K.edge.left,L,Z.za,K.touched hz,h.rot.rot⟩,
    K.edge,K.other.long',(K.inner hz).2.symm⟩

lemma link (hz : z ∈ lastLayer X D s) (hw : w ∈ lastLayer X D s) : LowLink X D s t e a u z w :=
  ⟨K.wing hz,hw,(K.other.inner hw).1.za,K.touched hz⟩

lemma alone (hz : z ∈ lastLayer X D s) (H : LowLeg X D s t f a v z)
    (hvw : dist w v = s) : u = v := by
  rcases K.other.kind with ⟨L,_⟩|⟨W,_⟩
  · have F := K.arm hz L.left
    have hh := F.far_side H.edge (hvw.ge.trans_eq (dist_comm ..))
    obtain rfl := hh.sign_eq H.dir K.sign H.sign
    exact K.selected H hz
  by_contra hn
  exact K.no_corner ⟨K.toTop,K.xa,K.xu,H.xu,hn,K.au,H.au,W.rz,W.za,hvw⟩

lemma free_end (hz : z ∈ lastLayer X D s) (H : LowLeg X D s t f a v z)
    (hf : lowFree X D s t v z) : u = v :=
  K.alone hz H (hf.2 K.xw (K.touched hz))

end LowRow

structure LowExtra (X : Finset Pt) (D s t e : ℝ) (a u z w : Pt) : Prop extends
    LowRow X D s t e a u z w where
  ws : dist w u = s
  later : ¬ LowFirst X D s t (-e) u a w

def lowSpent (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  ∃ e a u w, LowExtra X D s t e a u z w

namespace LowExtra
variable (P : LowExtra X D s t e a u z w)
include P

lemma free : lowFree X D s t u z := (P.rev.lose P.ws P.later).2
lemma solo : z ∈ solos X D s := P.free.1
lemma hz : z ∈ lastLayer X D s := solo_last P.solo
lemma za : dist z a = s := (P.wing P.hz).za
lemma zw : dist z w = t := P.touched P.hz
lemma paid : lowSpent X D s t z := ⟨e,a,u,w,P⟩

lemma tip_end : u ∈ tipsD X D :=
  ((P.rev.cross P.ws P.za).second P.later).2.2

lemma unique (H : LowExtra X D s t f v p z y) : a = v ∧ u = p ∧ e = f ∧ w = y := by
  obtain rfl := simple_unique (solo_simple P.solo) P.xa H.xa P.za H.za
  obtain rfl := P.free_end P.hz H.toLowLeg H.free
  obtain rfl := P.dir.sign_eq H.dir P.sign H.sign
  exact ⟨rfl,rfl,rfl,(P.rev.cross P.ws P.za).second_unique (H.rev.cross H.ws H.za)
    P.later H.later⟩

end LowExtra
end

-- LowRectangle
section
lemma LowWing.no_rev (Z : LowWing X D s t e a u z) (hz : z ∈ solos X D s)
    (L : LowLeg X D s t e u a x) : False := by
  have ht := Z.solo_le hz Z.xa Z.az L.xz L.dir.bc.symm
  exact L.dir.rot.rot.skew (Z.other_side L.xz L.long' ht)

lemma LowLeg.no_opp (F : LowLeg X D s t e a u z) (Z : LowSeat X D s t a z)
    (L : LowLeg X D s t e u a x) : False :=
  (F.inner Z.hz).1.no_rev Z.solo L

lemma LowRow.not_spent (K : LowRow X D s t e a u z w) (hz : z ∈ lastLayer X D s)
    (hu : u ∈ hubs X D) : ¬lowSpent X D s t z := by
  rintro ⟨f,v,p,y,P⟩
  obtain rfl := simple_unique (solo_simple P.solo) K.xa P.xa (K.wing hz).za P.za
  obtain rfl := K.free_end hz P.toLowLeg P.free
  exact (mem_sdiff.mp P.tip_end).2 hu

lemma LowLink.large_pair (K : LowLink X D s t e a u z w) (H : LowRow X D s t e a u p q)
    (hp : dist p a = D) (hq : dist q u = D) : dist p q = t := by
  apply H.value.resolve_left
  intro h
  have P := H.large_step hp
  have Q : Step (outer X D s) e a q := by simpa using (H.other.large_step hq).rev
  have A := H.pin_base H.xa H.xz ((dist_comm ..).trans hp)
  have U := H.pin_base H.xu H.xw ((dist_comm ..).trans hq)
  have hx := K.before A P.ne
  have hy := Q.side P.left A.ne (ne_of_length h K.positive).symm
  have hz := H.outer_trans Q.left H.xw H.xz K.xz hy hx
  have ht := scale_spoke H.pos H.gap (H.base_pin A) K.az h
    (H.minimum H.xa H.xw Q.ne) hx.rev hy.rev hz.rev
  exact K.low.not_ge (ht.trans (K.mate U Q.ne.symm))

lemma LowRow.no_rectangle (K : LowRow X D s t e a u z w)
    (H : LowRow X D s t e a u p q) (A : LowRow X D s t e a u z q)
    (B : LowRow X D s t e a u p w)
    (hz : dist z a = s) (hw : dist w u = s) (hp : dist p a = D) (hq : dist q u = D) : False := by
  have Z := (K.by_seat hz (H.large hp).1).2
  have W := (K.other.by_seat hw (H.other.large hq).1).2
  have U := K.link Z.hz W.hz
  have vp := mem_pin H.xz H.xa hp
  have vq := mem_pin H.xw H.xu hq
  have hzp := K.opposite Z.hz (H.pin_base H.xz H.xa hp).flip hz
  have hwq := K.opposite W.hz (H.pin_base H.xw H.xu hq).flip hw
  have h₀ := twin_radius (active_ne_rest vp (last_rest Z.hz)).symm
    (active_ne_rest vq (last_rest W.hz)).symm U.zw (A.small_value hz)
    ((dist_comm ..).trans (B.rev.small_value hw)) (U.large_pair H hp hq)
  linarith only [h₀,sq_cap hzp.le,sq_cap hwq.le,sq_pos_of_pos K.tpos]
end

-- LowBundle
section
def lowSide (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :=
  (X ×ˢ X).filter fun m => LowEntry X D s t e a u m.1 m.2

@[simp] lemma mem_lowSide : o ∈ lowSide X D s t e a u ↔ LowEntry X D s t e a u o.1 o.2 :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_product.mpr ⟨h.xz,h.xw⟩,h⟩⟩

lemma lowSide_flip (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowSide X D s t (-e) u a = (lowSide X D s t e a u).image Prod.swap := by
  ext m
  rw [mem_swap_image,mem_lowSide,mem_lowSide]
  exact ⟨fun h => by simpa using h.flip,fun h => h.flip⟩

lemma lowSide_rev (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    (lowSide X D s t (-e) u a).card = (lowSide X D s t e a u).card := by
  rw [lowSide_flip,card_image_of_injective _ Prod.swap_injective]

def lowChange (X : Finset Pt) (D s t e : ℝ) (a u : Pt) : Prop :=
  ∃ z w p q, LowEntry X D s t e a u z w ∧ LowEntry X D s t e a u p q ∧
    dist z a = s ∧ dist p a = D

lemma LowEntry.same (K : LowEntry X D s t e a u z w) (H : LowEntry X D s t e a u p q)
    (h : ¬lowChange X D s t e a u) : z = p := by
  apply K.unique_left H
  rcases K.cases with k|k <;> rcases H.cases with g|g
  · exact k.trans g.symm
  · exact (h ⟨p,q,z,w,H,K,g,k⟩).elim
  · exact (h ⟨z,w,p,q,K,H,k,g⟩).elim
  exact k.trans g.symm

lemma lowSide_small (h : ¬lowChange X D s t e a u) :
    (lowSide X D s t e a u).card ≤ 2 := by
  apply (card_le_card_of_injOn (fun m : Pt × Pt => dist m.2 u)
    (t:=({s,D} : Finset ℝ)) ?_ ?_).trans
  · exact (card_insert_le ..).trans (by simp)
  · intro m hm
    simp only [mem_coe,mem_insert,mem_singleton]
    exact (mem_lowSide.mp hm).other.cases.symm
  rintro ⟨z,w⟩ hm ⟨p,q⟩ hn he
  have K := mem_lowSide.mp hm
  have H := mem_lowSide.mp hn
  exact Prod.ext (K.same H h) (K.flip.unique_left H.flip he)

lemma lowSide_single (h : ¬lowChange X D s t e a u) (k : ¬lowChange X D s t (-e) u a) :
    (lowSide X D s t e a u).card ≤ 1 := by
  apply card_le_one.mpr
  intro m hm n hn
  have K := mem_lowSide.mp hm
  have H := mem_lowSide.mp hn
  exact Prod.ext (K.same H h) (K.flip.same H.flip k)

lemma lowChange.seat (h : lowChange X D s t e a u) :
    ∃ z w, LowEntry X D s t e a u z w ∧ LowSeat X D s t a z := by
  obtain ⟨z,w,p,q,K,H,k,g⟩ := h
  exact ⟨z,w,K,(K.by_seat k (H.large g).1).2⟩

lemma lowChange.absent (h : lowChange X D s t e a u) :
    (lowSide X D s t e u a).card = 0 := by
  obtain ⟨z,w,K,Z⟩ := h.seat
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  exact fun _ hm => K.no_opp Z (mem_lowSide.mp hm).toLowLeg
end

-- LowGifts
section
lemma lowSide_three (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    (lowSide X D s t e a u).card ≤ 3 := by
  by_cases h : lowChange X D s t e a u
  case neg => exact (lowSide_small h).trans (by decide)
  by_cases k : lowChange X D s t (-e) u a
  case neg => rw [← lowSide_rev];exact (lowSide_small k).trans (by decide)
  obtain ⟨z,i,p,j,K,H,hz,hp⟩ := h
  obtain ⟨w,x,q,y,F,G,hw,hq⟩ := k
  let E : Finset (Pt × Pt) := {(z,w),(p,q),(z,q),(p,w)}
  have sub : lowSide X D s t e a u ⊆ E := by
    rintro ⟨b,c⟩ hm
    have R : LowEntry X D s t e a u b c := mem_lowSide.mp hm
    have l : b = z ∨ b = p :=
      R.cases.symm.imp (fun h => R.unique_left K (h.trans hz.symm))
        (fun h => R.unique_left H (h.trans hp.symm))
    have r : c = w ∨ c = q :=
      R.other.cases.symm.imp (fun h => R.flip.unique_left F (h.trans hw.symm))
        (fun h => R.flip.unique_left G (h.trans hq.symm))
    rcases l with rfl|rfl <;> rcases r with rfl|rfl <;> simp [E]
  by_contra! hr
  have four : E.card ≤ 4 := by
    apply (card_insert_le ..).trans
    apply Nat.succ_le_succ
    apply (card_insert_le ..).trans
    apply Nat.succ_le_succ
    exact (card_insert_le ..).trans (by simp)
  have eq := eq_of_subset_of_card_le sub (four.trans hr)
  have all : ∀ b c, (b,c) ∈ E → LowRow X D s t e a u b c := by
    intro b c h
    rw [← eq] at h
    exact (mem_lowSide.mp h).toLowRow
  exact (all z w (by simp [E])).no_rectangle (all p q (by simp [E]))
    (all z q (by simp [E])) (all p w (by simp [E])) hz hw hp hq

def lowGift (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :=
  ∃ z w, LowEntry X D s t e a u z w ∧ LowSeat X D s t a z ∧ ¬lowSpent X D s t z

lemma lowGift.pos (h : lowGift X D s t e a u) : 0 < (lowSide X D s t e a u).card := by
  obtain ⟨z,w,K,_⟩ := h
  exact card_pos.mpr ⟨(z,w),mem_lowSide.mpr K⟩

lemma lowChange.gift (h : lowChange X D s t e a u) (k : lowChange X D s t (-e) u a) :
    lowGift X D s t e a u := by
  obtain ⟨z,w,K,Z⟩ := h.seat
  obtain ⟨b,c,H,W⟩ := k.seat
  exact ⟨z,w,K,Z,K.not_spent Z.hz W.hub⟩

def lowCost (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :=
  2 * (lowSide X D s t e a u).card - flagN (lowGift X D s t e a u) -
    flagN (lowGift X D s t (-e) u a)

lemma lowCost_rev (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowCost X D s t (-e) u a = lowCost X D s t e a u := by
  unfold lowCost
  rw [lowSide_rev,neg_neg]
  omega

lemma lowCost_eq (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    2 * (lowSide X D s t e a u).card = lowCost X D s t e a u +
      flagN (lowGift X D s t e a u) + flagN (lowGift X D s t (-e) u a) := by
  unfold lowCost
  have l : flagN (lowGift X D s t e a u) ≤ (lowSide X D s t e a u).card := by
    unfold flagN
    split
    · exact lowGift.pos (by assumption)
    exact Nat.zero_le _
  have r : flagN (lowGift X D s t (-e) u a) ≤ (lowSide X D s t e a u).card := by
    rw [← lowSide_rev]
    unfold flagN
    split
    · exact lowGift.pos (by assumption)
    exact Nat.zero_le _
  omega
end
end

end

end Erdos132.First
