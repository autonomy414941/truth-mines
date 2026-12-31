module

public import TruthMines.Results.SobolevTransport.Absorb

/-!
# The smoothing estimate with a scale-dependent energy
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SobolevTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.FourierCritical
open TruthMines.SlicingSharpness hiding band level
open TruthMines.WeightedFourier

variable {d : ℕ} {h D B x : ℝ} {μ ν : Measure (Space d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma scaled_integral (μ ν : Measure (Space d)) (h : ℝ) (hx : 0 < x) (hB : 0 < B) :
    (∫ ξ, (B * (2/x)^(2*h+(d:ℝ))) * portion μ ν h x ((2/x) • ξ)) =
      (√B * level μ ν h x * (2/x)^h)^2 := by
  have ha : 0 < 2/x := by positivity
  rw [integral_const_mul,Measure.integral_comp_smul volume (portion μ ν h x),
    finrank_euclideanSpace_fin,smul_eq_mul,abs_of_pos (by positivity),Real.rpow_add ha,
    Real.rpow_natCast,mul_pow,mul_pow,Real.sq_sqrt hB.le,level_sq _ _ _ hx,
    show (2/x)^(2*h) = ((2/x)^h)^2 by
      rw [mul_comm]; simpa using Real.rpow_mul_natCast ha.le h 2]
  field_simp

lemma Energy.filtered (H : Energy μ ν h D) (hk : 1 ≤ 2*h+(d:ℝ))
    (hB : 0 < B) (hK : ∀ ξ, ‖𝓕 (kernel (bell d)) ξ‖^2 ≤ B * decay h ξ)
    (hx : 0 < x) :
    Filtered (μ.map ((2/x) • ·)) (ν.map ((2/x) • ·))
      (factor d h 1 * (√B * level μ ν h x * (2/x)^h)^2) := by
  let a := 2/x
  have ha : 0 < a := by unfold a; positivity
  let V := fun ξ => ‖𝓕 (kernel (bell d)) ξ‖ * residual μ ν (a • ξ)
  let A := B * a^(2*h+(d:ℝ))
  have he (ξ : Space d) : V ξ ^ 2 ≤ A * portion μ ν h x (a • ξ) := by
    unfold V A
    rw [mul_pow,mul_assoc B]
    refine (mul_le_mul_of_nonneg_right (hK ξ) (sq_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (scaled_decay h hk hx ξ) hB.le
  have hi := ((H.portion_int hx).comp_smul ha.ne').const_mul A
  have hv : Integrable (fun ξ => V ξ ^ 2) :=
    hi.mono' (by unfold V; fun_prop) (ae_of_all _ fun ξ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact he _)
  simp only [Filtered,residual_scaled]
  refine ⟨hv,(integral_mono hv hi he).trans ?_⟩
  refine (scaled_integral μ ν h hx hB).trans_le ?_
  exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_left
    (mul_nonneg zero_le_one (volumeFactor_nn ..)))

end TruthMines.SobolevTransport
