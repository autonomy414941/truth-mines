module

public import TruthMines.Results.SlicingSharpness.Directional

/-!
# A bound for the mass of a tubular region on a sphere
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

open TruthMines.Core.Analysis.RadialDecay

variable {d m : ℕ} (V : Submodule ℝ (Space d)) {ε : ℝ}

lemma cap_cont (m : ℕ) (ε : ℝ) : Continuous (cap m ε) := by
  unfold TruthMines.Core.Analysis.RadialDecay.cap
  apply Continuous.inv₀ (by fun_prop)
  intro x
  positivity

def tubeConstant (V : Submodule ℝ (Space d)) (m : ℕ) :=
  (∫ z : V, ((1+‖z‖^2)^m)⁻¹) * unitVolume Vᗮ

lemma tube_nonneg (m : ℕ) : 0 ≤ tubeConstant V m :=
  mul_nonneg (integral_nonneg (fun _ => by positivity)) (unitVolume_pos _).le

lemma ball_tube (hm : 0 < m) (hv : Module.finrank ℝ V = m) (he : 0 < ε) :
    (∫ x in ball (0:Space d) 1, cap m ε ‖V.starProjection x‖) ≤ ε^m * tubeConstant V m := by
  let L : Space d → V × Vᗮ := WithLp.ofLp ∘ V.orthogonalDecomposition
  have hL : MeasurePreserving L volume volume :=
    (WithLp.volume_preserving_ofLp V Vᗮ).comp V.orthogonalDecomposition.measurePreserving
  let F (z : V) := ((1+‖ε⁻¹ • z‖^2)^m)⁻¹
  let G : Vᗮ → ℝ := (ball (0:Vᗮ) 1).indicator 1
  let H (z : V × Vᗮ) := F z.1 * G z.2
  have hf : Integrable F :=
    (integrable_decay (E := V) (k := m) (by omega)).comp_smul (inv_ne_zero he.ne')
  have hg : Integrable G :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  have hi : Integrable H := hf.mul_prod hg
  have hn : ∀ z, 0 ≤ H z := fun z => mul_nonneg (by unfold F; positivity)
    (indicator_nonneg (fun _ _ => le_of_lt one_pos) _)
  have heq : ∀ x ∈ ball (0:Space d) 1, cap m ε ‖V.starProjection x‖ = H (L x) := by
    intro x hx
    have hu : (L x).2 ∈ ball (0:Vᗮ) 1 := by
      change (V.orthogonalDecomposition x).snd ∈ _
      rw [V.snd_orthogonalDecomposition_apply,mem_ball,dist_zero_right]
      exact lt_of_le_of_lt (Submodule.norm_starProjection_apply_le Vᗮ x) (by simpa using hx)
    rw [show H (L x) = F (L x).1 * G (L x).2 from rfl,show G (L x).2 = 1 from
      indicator_of_mem hu _,mul_one]
    change _ = F (V.orthogonalDecomposition x).fst
    rw [V.fst_orthogonalDecomposition_apply]
    unfold F TruthMines.Core.Analysis.RadialDecay.cap
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos he,div_eq_inv_mul]
    rfl
  calc
    _ = ∫ x in ball (0:Space d) 1, H (L x) := setIntegral_congr_fun measurableSet_ball heq
    _ ≤ ∫ x, H (L x) := setIntegral_le_integral (hL.integrable_comp_of_integrable hi)
      (ae_of_all _ fun x => hn _)
    _ = ∫ z, H z := by
      have h := integral_map hL.measurable.aemeasurable (f := H)
        (by rw [hL.map_eq]; exact hi.aestronglyMeasurable)
      rwa [hL.map_eq,eq_comm] at h
    _ = (∫ z, F z) * (∫ t, G t) := integral_prod_mul F G
    _ = _ := by
      have hs := Measure.integral_comp_smul volume (fun z : V => ((1+‖z‖^2)^m)⁻¹) ε⁻¹
      simp only [smul_eq_mul,hv,inv_pow,inv_inv,abs_of_pos (pow_pos he m)] at hs
      rw [show (∫ z, F z) = _ from hs,show (∫ t, G t) = unitVolume Vᗮ from
        integral_indicator_one measurableSet_ball,tubeConstant,mul_assoc]

end TruthMines.SlicingSharpness
