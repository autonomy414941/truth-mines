module

public import TruthMines.Results.NullFaceAttachment.OpticalForm
public import TruthMines.Results.NullFaceAttachment.Zoom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Koszul cancellation bounding the mixed null Christoffel coefficient -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Optical

namespace Longitudinal

variable {g : Optical} {p : Event} {C H : ℝ}

lemma interior_slab : interiorBox ⊆ slab := by
  rw [slab_side]
  exact fun p hp => ⟨((interior_iff p).mp hp).1.le,hp.2.1⟩

lemma bounds (hr : g.regular) {h : ℝ → ℝ} (hb : g.bounded C h) : OpticalBounds g C := by
  have ht (p : Event) (hp : p ∈ interiorBox) := hb p (interior_slab hp)
  exact ⟨fun p hp => ⟨(ht _ hp).lower,(ht _ hp).upper⟩,fun _ hp => (ht _ hp).shift,
    fun _ hp w => ⟨(ht _ hp).coercive w,(ht _ hp).major w⟩,
    fun _ hp => (hr _ (interior_slab hp)).symm⟩

lemma angular_pair (hr : g.RegularAt p) (x : Plane) :
    g.metric p (g.Γ p U (g.L p)) (ang x) = 2*g.a p*(g.Γ p (g.L p) (ang x)).1 := by
  have h1 := hr.koszul (g.L p) U (ang x)
  have h2 := hr.koszul (g.L p) (ang x) U
  have he : g.dg p (g.L p) U (ang x) = 0 := by
    simp [dg,metric,screen,ang,U]
  have he' : g.dg p (g.L p) (ang x) U = 0 := by
    simp [dg,ang]
  rw [he] at h1
  rw [he',metric_U] at h2
  rw [hr.torsion U (g.L p)]
  linarith only [h1,h2]

lemma mixed_estimate (hc : 1 ≤ C) (hr : g.RegularAt p) (hn : g.NullAt p)
    (hb : g.BoundedAt C H p) : ‖g.Γ p U (g.L p)‖ ≤ 2*C^3 := by
  let Z := g.Γ p U (g.L p)
  have hv : Z.1 = 0 := by rw [show Z = _ from hr.torsion U (g.L p),hn.alongU]
  have hu : Z.2.2 = 0 := hn.alongL _
  have hc' := zero_lt_one.trans_le hc
  apply (norm_iff Z).mpr
  rw [hv,hu,abs_zero]
  refine ⟨by positivity,?_,by positivity⟩
  have he (x) : g.γ p Z.2.1 x = 2*g.a p*(g.Γ p (g.L p) (ang x)).1 := by
    rw [← angular_pair hr]
    change _ = g.metric p Z (ang x)
    simp [metric,screen,ang,hv]
  have hx := hb.coercive Z.2.1
  rw [he] at hx
  have hl := (le_abs_self _).trans (hb.LA Z.2.1)
  have ha := hb.apos hc
  have h1 := mul_le_mul_of_nonneg_left hl ha.le
  have h2 := mul_le_mul_of_nonneg_right hb.upper (show 0 ≤ C * ‖Z.2.1‖ by positivity)
  rcases (norm_nonneg Z.2.1).eq_or_lt with hz|hz
  · rw [← hz];positivity
  apply le_of_mul_le_mul_right _ hz
  linarith only [hx,mul_le_mul_of_nonneg_left (h1.trans h2) hc'.le]

def factor (C : ℝ) := 2*C^3 + C*(1+C)
def direction (w : Plane) : Event := (1,w,0)

lemma unit_le (w : Plane) : 1 ≤ ‖direction w‖ := (show |(1:ℝ)| = 1 from abs_one).symm.le.trans
  (abs_v (direction w))

lemma direction_sq (w : Plane) : ‖direction w‖^2 ≤ 1 + ‖w‖^2 := by
  rw [Prod.norm_def (direction w),Prod.norm_def (direction w).2]
  change max ‖(1:ℝ)‖ (max ‖w‖ ‖(0:ℝ)‖) ^ 2 ≤ _
  rw [norm_zero,norm_one,max_eq_left (norm_nonneg w)]
  rcases le_total 1 ‖w‖ with h|h
  · rw [max_eq_right h];linarith
  · rw [max_eq_left h];linarith [sq_nonneg ‖w‖]

lemma connection (hc : 1 ≤ C) (ho : OpticalBounds g C) (hp : p ∈ interiorBox)
    (hr : g.RegularAt p) (hn : g.NullAt p) (hb : g.BoundedAt C H p) (w : Plane) :
    ‖g.Γ p U (direction w)‖ ≤ factor C * ‖direction w‖ := by
  have h := split_event g p (direction w)
  simp only [show (direction w).2.2 = 0 from rfl,show (direction w).1 = 1 from rfl,
    zero_smul,one_smul,zero_add] at h
  have hc' := zero_lt_one.trans_le hc
  nth_rw 1 [h]
  rw [map_add]
  refine (norm_add_le _ _).trans ?_
  have hm := mixed_estimate hc hr hn hb
  have hw := (hb.UA _).trans (mul_le_mul_of_nonneg_left (ho.screen_le hp (direction w)) hc'.le)
  unfold factor
  linarith only [hm,hw,mul_le_mul_of_nonneg_left (unit_le w) (show 0 ≤ C^3 by positivity)]

end Longitudinal

end TruthMines.Results.NullFaceAttachment
