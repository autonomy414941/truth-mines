module

public import TruthMines.Results.CramerWold.Statement
public import TruthMines.Results.MomentSlicing.Endpoint
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# A frequency energy bound for localized Lipschitz tests
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

open LineDeriv

variable {d : ℕ} {R L : ℝ} (f : 𝓢(Space d, ℂ))

lemma square_int : Integrable (fun x => ‖f x‖^2) :=
  (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp (f.memLp 2)

lemma freq_nonneg (ξ : Space d) : 0 ≤ freq ξ := by unfold freq; positivity

def energy (ξ : Space d) := freq ξ * ‖𝓕 f ξ‖

@[simp] lemma axis_norm (i : Fin d) : ‖axis i‖ = 1 := by simp [axis]

lemma energy_eq (ξ : Space d) :
    energy f ξ ^ 2 = ∑ i : Fin d, ‖𝓕 (∂_{axis i} f) ξ‖^2 := by
  rw [energy,freq,mul_pow,mul_pow,EuclideanSpace.norm_sq_eq,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : Function.HasTemperateGrowth (inner ℝ · (axis i)) := by fun_prop
  rw [SchwartzMap.fourier_lineDerivOp_eq,smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hi]
  simp only [axis,norm_smul,norm_mul,Complex.norm_real,Complex.norm_I,Complex.norm_ofNat,
    Real.norm_of_nonneg Real.pi_pos.le,EuclideanSpace.inner_single_right,one_mul,mul_one,
    starRingEnd_apply,star_trivial]
  ring

lemma energy_int : Integrable (fun ξ => energy f ξ^2) := by
  simp_rw [energy_eq]
  exact integrable_finsetSum _ (fun i _ => square_int _)

lemma compact_sq (hR : 0 < R) (hf : ∀ x, ‖f x‖ ≤ L)
    (hs : ∀ x, R < ‖x‖ → f x = 0) :
    (∫ x, ‖f x‖ ^ 2) ≤ L^2 * ((2*R)^d * unitVolume (Space d)) := by
  let A := ball (0:Space d) (2*R)
  have ha : IntegrableOn (fun _ => L^2) A volume := integrableOn_const measure_ball_lt_top.ne
  have hb : (∫ x, A.indicator (fun _ => L^2) x) = L^2 * ((2*R)^d * unitVolume (Space d)) := by
    rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,ball_real _ _
      (by positivity),finrank_euclideanSpace_fin,mul_comm]
  rw [← hb]
  apply integral_mono (square_int _) ((integrable_indicator_iff measurableSet_ball).mpr ha)
  intro x
  dsimp only
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf x) _
  rw [indicator_of_notMem hx]
  simp only [A,mem_ball,dist_zero_right,not_lt] at hx
  simp [hs x (by linarith)]

private lemma derivative_bound (hL : 0 ≤ L) (hlip : ∀ x y, ‖f x - f y‖ ≤ L * dist x y)
    (hs : ∀ x, R < ‖x‖ → f x = 0) (hR : 0 < R) (i : Fin d) :
    (∫ x, ‖(∂_{axis i} f) x‖ ^ 2) ≤ L^2 * ((2*R)^d * unitVolume (Space d)) := by
  have he : LipschitzWith ⟨L,hL⟩ f :=
    LipschitzWith.of_dist_le_mul fun x y => by rw [dist_eq_norm]; exact hlip x y
  apply compact_sq _ hR
  · intro x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    refine ((fderiv ℝ (⇑f) x).le_opNorm _).trans ?_
    rw [axis_norm,mul_one]
    exact norm_fderiv_le_of_lipschitz ℝ he
  intro x hu
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hz : (⇑f) =ᶠ[𝓝 x] fun _ => 0 :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds hu)).mono (fun y hy => hs y hy)
  simp [hz.fderiv_eq (𝕜 := ℝ)]

lemma energy_estimate (hL : 0 ≤ L) (hlip : ∀ x y, ‖f x - f y‖ ≤ L * dist x y)
    (hs : ∀ x, R < ‖x‖ → f x = 0) (hR : 0 < R) :
    (∫ ξ, energy f ξ^2) ≤ d * (L^2 * ((2*R)^d * unitVolume (Space d))) := by
  simp_rw [energy_eq]
  rw [integral_finsetSum _ (fun i _ => square_int _)]
  simp_rw [SchwartzMap.integral_norm_sq_fourier]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    SchwartzMap.integral_norm_sq_fourier] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => derivative_bound f hL hlip hs hR i)

end TruthMines.CramerWold
