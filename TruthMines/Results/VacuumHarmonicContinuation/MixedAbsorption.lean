module

public import TruthMines.Results.VacuumHarmonicContinuation.MixedInterpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The mixed term is controlled by dissipation on every prefix -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

namespace Trial

variable (u : Trial) {p : V} {t s : ℝ} {x : Vec3}

theorem mixed_young {s m l h : ℝ} (K : ℝ) (hh : 0 < h) (hm : 0 ≤ m) :
    2*K*(s*m*l) ≤ K^2*(h*l^2) + (m^3+s^6/h^3) := by
  have hx := mix_cubic hm (div_nonneg (sq_nonneg s) hh.le)
  rw [div_pow,← pow_mul,show 2*3 = 6 from rfl] at hx
  have hy := mul_le_mul_of_nonneg_left hx hh.le
  rw [mul_left_comm h,mul_div_cancel₀ _ hh.ne'] at hy
  apply le_of_mul_le_mul_left _ hh
  linarith only [hy,sq_nonneg (K*h*l-s*m)]

theorem mix_point (K : ℝ) (hp : p ∈ u.region) (hd : 0 < depth p) :
    2*K*u.M p ≤ K^2*u.D p + (u.P p + u.Vcost p) := by
  have he := mixed_young (s := u.S p) (l := u.L p) K
    (u.h_pos hp hd) (high_pos u.g p).le
  have hh := mul_le_mul_of_nonneg_left he (mul_nonneg (density_nn u.g p) (u.W_nn p))
  unfold M D P Vcost mixed sizeP damp
  rw [u.time_eq hd]
  unfold S L at hh ⊢
  linarith only [hh]

theorem mix_total (K : ℝ) :
    2*K*u.total u.M ≤ K^2*u.total u.D + (u.total u.P + u.total u.Vcost) := by
  have h₁ : ContinuousOn (fun p => 2*K*u.M p) u.region := u.cM.const_mul _
  have h₂ : ContinuousOn (fun p => K^2*u.D p) u.region := u.cD.const_mul _
  have h₃ : ContinuousOn (fun p => u.P p + u.Vcost p) u.region := u.cP.add u.cV
  rw [← u.total_mul,← u.total_mul,← u.total_add u.cP u.cV,← u.total_add h₂ h₃]
  exact u.total_mono h₁ (h₂.add h₃) (fun _ hp hd => u.mix_point K hp hd)

theorem absorb {B : ℝ} (hB : Cutoff u.g u.R u.Λ u.σ B) :
    u.total u.P + u.total u.Vcost + u.total u.M ≤
      mixedK u.Λ^2 * u.total u.D + 2*paidK u.Λ B * u.total u.E := by
  have hn : 0 ≤ u.total u.M := u.total_nn fun p _ =>
    mul_nonneg (density_nn u.g p) (mul_nonneg (mul_nonneg
      (mul_nonneg (u.W_nn _) (mag_nn _ _ _)) (high_pos _ _).le) (mag_nn _ _ _))
  linarith only [u.combine hB,u.mix_total (mixedK u.Λ),hn]

end Trial

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
