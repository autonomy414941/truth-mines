module

public import TruthMines.Results.NullFaceAttachment.ZoomBounds
public import TruthMines.Results.WeakNullPatchEnergy.Flux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Local metric energy and the inverse scaling of the slice integral -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Optical Chart

namespace zoom

variable {g : Optical} {r C H : ℝ} {p : Event}

lemma patch_map (hr : 0 < r) (a : ℝ) :
    MapsTo (fun z => r⁻¹ • z) (Ico (-(r*a)) 0 ×ˢ disc (r*a)) (Ico (-a) 0 ×ˢ disc a) := by
  intro z hz
  have hv : -(r*a) ≤ z.1 := hz.1.1
  have hx : ‖z.2‖ ≤ r*a := disc_iff.mp hz.2
  refine ⟨⟨?_,mul_neg_of_pos_of_neg (inv_pos.mpr hr) hz.1.2⟩,disc_iff.mpr ?_⟩
  · rw [Prod.smul_fst,smul_eq_mul,le_inv_mul_iff₀ hr]
    rwa [mul_neg]
  rw [Prod.smul_snd,norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr]
  exact hx

lemma patch (hr : r ∈ Ioc (0:ℝ) 1) (hp : (zoom g r).finitePatch) : g.finitePatch := by
  have : (volume : Measure Plane).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ];infer_instance
  have : (volume : Measure (ℝ × Plane)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ Plane];infer_instance
  obtain ⟨a,ha,h⟩ := hp
  have hu := rescale_integral (inv_ne_zero hr.1.ne')
    (measurableSet_Ico.prod (disc_compact a).measurableSet) (patch_map hr.1 a) h
  refine ⟨r*a,⟨mul_pos hr.1 ha.1,(mul_le_of_le_one_left ha.1.le hr.2).trans ha.2⟩,
    IntegrableOn.congr_fun (hu.const_mul (r^2)⁻¹) ?_
      (measurableSet_Ico.prod (disc_compact _).measurableSet)⟩
  intro z _
  have he : r • ((r⁻¹ • z).1,(r⁻¹ • z).2,(0:ℝ)) = (z.1,z.2,(0:ℝ)) := by
    rw [show ((r⁻¹ • z).1,(r⁻¹ • z).2,(0:ℝ)) = r⁻¹ • (z.1,z.2,(0:ℝ)) by
      ext <;> simp,smul_inv_smul₀ hr.1.ne']
  simp only [size_eq hr.1,he,mul_pow,inv_mul_cancel_left₀ (pow_ne_zero 2 hr.1.ne')]

end zoom

attribute [local instance] Chart.formSpace Chart.formGroup

lemma derivative_scale {m : Event → Form} {Y : Chart} {r ε : ℝ} (hr : 0 < r)
    (hs : ∀ y ∈ Y.target, ContDiffAt ℝ ∞ m y)
    (hi : IntegrableOn (fun y => ‖fderiv ℝ m y‖ ^ 2) (Y.target ∩ ball 0 ε)) :
    IntegrableOn (fun y => ‖fderiv ℝ (fun z => m (r • z)) y‖ ^ 2)
      ((fun y => r • y) ⁻¹' (Y.target ∩ ball (0:Event) ε)) := by
  have : (volume : Measure Event).IsAddHaarMeasure := event_haar
  have h := (Y.open_target.inter (isOpen_ball (x := (0:Event)) (ε := ε))).measurableSet
  have he := rescale_integral hr.ne' h
    (mapsTo_preimage (fun y : Event => r • y) (Y.target ∩ ball (0:Event) ε)) hi
  apply IntegrableOn.congr_fun (he.const_mul (r^2)) _ (h.preimage (continuous_const_smul r).measurable)
  intro z hz
  simp only [scale_deriv ((hs _ hz.1).differentiableAt (by simp)),norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs]

end TruthMines.Results.NullFaceAttachment
