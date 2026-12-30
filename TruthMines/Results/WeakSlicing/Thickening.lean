module

public import TruthMines.Results.WeakSlicing.RadialLaw

/-!
# Adding one coordinate to an odd-dimensional fiber
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar

open scoped InnerProductSpace

structure Slab (d n : ℕ) (b : ℕ := 1) where
  V : Submodule ℝ (Space d)
  hv : Module.finrank ℝ V = 2*n+b
  e : Space d
  he : e ∈ Vᗮ
  hu : ‖e‖ = 1

namespace Slab

variable {d n : ℕ} (A : Slab d n)

abbrev Wide := WithLp 2 (ℝ × A.V)

theorem wide_rank : Module.finrank ℝ A.Wide = 2*(n+1) := by
  unfold Wide
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × A.V)).finrank_eq, Module.finrank_prod,
    Module.finrank_self, A.hv]
  omega

lemma wide_norm (tz : ℝ × A.V) :
    ‖WithLp.toLp 2 tz‖^2 = tz.1^2 + ‖tz.2‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖tz.1‖^2 + ‖tz.2‖^2 = _
  rw [Real.norm_eq_abs, sq_abs]

lemma wide_volume : (1/2:ℝ)^(2*n+1) * unitVolume A.V ≤ unitVolume A.Wide := by
  let s := ball (0:ℝ) (1/2) ×ˢ ball (0:A.V) (1/2)
  have he : volume.real s = (1/2:ℝ)^(2*n+1) * unitVolume A.V := by
    change ((volume : Measure ℝ).prod volume).real s = _
    rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
      ← Measure.real_def, Real.volume_real_ball (by norm_num), ball_real A.V _ (by norm_num),
      A.hv]
    ring
  have hs : s ⊆ WithLp.toLp 2 ⁻¹' ball (0:A.Wide) 1 := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    simp only [mem_preimage,mem_ball,dist_zero_right,Real.norm_eq_abs] at ht hz ⊢
    have e := A.wide_norm (t,z)
    dsimp only at e
    nlinarith [sq_abs t,abs_nonneg t,norm_nonneg z]
  rw [← he, unitVolume, Measure.real_def, Measure.real_def,
    ← (WithLp.volume_preserving_toLp ℝ A.V).measure_preimage (measurableSet_ball.nullMeasurableSet)]
  exact ENNReal.toReal_mono (by
    rw [(WithLp.volume_preserving_toLp ℝ A.V).measure_preimage measurableSet_ball.nullMeasurableSet]
    exact measure_ball_lt_top.ne) (measure_mono hs)

lemma wide_integral {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ s, B < s → f s = 0) (t : ℝ) :
    (∫ z : A.Wide, f (t + ‖z‖^2)) =
      ∫ a : ℝ, ∫ z : A.V, f (t + a^2 + ‖z‖^2) := by
  have h := radial_int A.Wide hf hB t
  have he := WithLp.volume_preserving_toLp ℝ A.V
  have hi := (he.integrable_comp h.aestronglyMeasurable).mpr h
  have hm : MeasurableEmbedding (@WithLp.toLp 2 (ℝ × A.V)) :=
    (MeasurableEquiv.toLp 2 (ℝ × A.V)).measurableEmbedding
  rw [← he.integral_comp hm (fun z => f (t + ‖z‖^2))]
  refine (integral_prod (μ := volume) (ν := volume) _ hi).trans ?_
  simp only [Function.comp_apply,A.wide_norm,add_assoc]

end Slab

end TruthMines.WeakSlicing
