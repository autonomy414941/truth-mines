module

public import TruthMines.Results.VacuumCumulativeContinuation.FourthPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A fourth-power estimate independent of the instantaneous deformation -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar
variable {M : Type*} [TopologicalSpace M] {dev : VacuumDevelopment4 M}
  {R Λ t : ℝ} {Φ : V → M} {g : Sym2Field4} {p : V}

def avgCoefficient (K : ℝ) := averageCost * (1+4*K) / diskVol

theorem avgCoefficient_pos {K : ℝ} (hk : 0 ≤ K) : 0 < avgCoefficient K :=
  div_pos (mul_pos cost_pos (by positivity)) disk_pos

variable {r K B X Y : ℝ}

private theorem absorb_pair (hr : 0 < r) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h : diskVol * Y^2 ≤
      B * (Y*Real.sqrt Y * (averageCost*(r*X)) * r^(-3/4:ℝ)) +
      B*K * (Y*Real.sqrt Y * (averageCost*X) * (r ^ (1/4:ℝ) / (1/4))) ) :
    Y ≤ avgCoefficient K ^ 2 * B ^ 2 * r ^ (1/2:ℝ) * X ^ 2 := by
  let z := Real.sqrt Y
  have hz : z^2 = Y := Real.sq_sqrt hy
  have he : r * r^(-3/4:ℝ) = r^(1/4:ℝ) := by
    exact ((congrArg (· * r^(-3/4:ℝ)) (Real.rpow_one r).symm).trans
      (Real.rpow_add hr 1 (-3/4)).symm).trans (by norm_num)
  have hc := avgCoefficient_pos hk
  have hv := disk_pos
  have he' : avgCoefficient K * diskVol = averageCost * (1+4*K) :=
    div_mul_cancel₀ _ hv.ne'
  have hi : z ≤ avgCoefficient K * B * r^(1/4:ℝ) * X := by
    rcases hy.eq_or_lt with hh | hh
    · simp only [z,← hh,Real.sqrt_zero];positivity
    have hp : 0 < z := Real.sqrt_pos.mpr hh
    apply le_of_mul_le_mul_left _ (show 0 < diskVol*(Y*z) by positivity)
    rw [show diskVol*(Y*z)*z = diskVol*Y^2 by rw [mul_assoc,mul_assoc,← sq,hz,sq]]
    refine h.trans_eq ?_
    rw [show diskVol*(Y*z)*(avgCoefficient K * B * r^(1/4:ℝ) * X) =
      (avgCoefficient K * diskVol) * (Y*z*B*X)*r^(1/4:ℝ) by ring,he',← he]
    unfold z
    ring
  exact hz.symm.trans_le ((pow_le_pow_left₀ (Real.sqrt_nonneg _) hi 2).trans_eq (by
    rw [mul_pow,mul_pow,mul_pow,← Real.rpow_mul_natCast hr.le,
      show (1/4:ℝ)*(↑(2:ℕ)) = 1/2 by norm_num]))

theorem fourth_control (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hr : Reach R t r) (j : ℕ) (hk : rateFactor Λ j ≤ K)
    (ha : PastCap (dev.pullbackMetric Φ) R t j (r*X))
    (hx : PastCap (dev.pullbackMetric Φ) R t (j+1) X) :
    let g := dev.pullbackMetric Φ
    fourth t (curv g j t) ≤ avgCoefficient K ^ 2 * growth g R K t ^ 2 *
      r ^ (1/2:ℝ) * X ^ 2 := by
  intro g
  have hk' := (rateFactor_nn _ _).trans hk
  have hb := (growth_pos g R K t).le
  refine absorb_pair hr.radius hk' hb (hx.nonneg hr.present) (fourth_nn _ _) ?_
  have h₁ := pairing_le W hr j j ha (show r ∈ Ioc 0 r from ⟨hr.radius,le_rfl⟩)
  have h₂ := kernel_bound hr.radius (pairing_cont W hr j (j+1))
    (by norm_num : (-1:ℝ) < -3/4) (fun s hs => pairing_le W hr j (j+1) hx ⟨hs.1,hs.2.le⟩)
  rw [show (-3/4:ℝ) + 1 = 1/4 by norm_num] at h₂
  exact (pair_descent hΛ W hr j hk).trans (add_le_add
    (mul_le_mul_of_nonneg_left h₁ hb) (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hb hk')))

end TruthMines.Results.VacuumCumulativeContinuation
