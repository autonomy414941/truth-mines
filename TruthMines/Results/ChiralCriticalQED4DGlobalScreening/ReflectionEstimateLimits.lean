/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.NeutralWeightedReflectionCS
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Ring

/-!
# Reflection inequalities are preserved in the normalized regulator limit

All complex pairings are normalized by the same positive real
number at each finite regulator. Both positivity and the exact
Cauchy–Schwarz bound then pass to the limit.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Filter
open scoped Topology

theorem normalized_reflection_self_tendsto (s : ℕ→ℝ) (hs : ∀ n, 0<s n)
    (P : ℕ→ℂ) (hP : ∀ n, 0≤(P n).re ∧ (P n).im=0) (p : ℂ)
    (hp : Tendsto (fun n ↦ ((s n:ℝ):ℂ)⁻¹ * P n) atTop (𝓝 p)) :
    0≤p.re ∧ p.im=0 := by
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hp
  have him := Complex.continuous_im.continuousAt.tendsto.comp hp
  have he (n : ℕ) : (((s n:ℝ):ℂ)⁻¹ * P n).re=(s n)⁻¹*(P n).re := by
    rw [← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hi (n : ℕ) : (((s n:ℝ):ℂ)⁻¹ * P n).im=0 := by
    rw [← Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      (hP n).2,mul_zero]
  refine ⟨ge_of_tendsto' hre (fun n ↦ ?_),?_⟩
  · change 0 ≤ (((s n:ℝ):ℂ)⁻¹ * P n).re
    rw [he]
    exact mul_nonneg (inv_nonneg.mpr (hs n).le) (hP n).1
  · have hzero : Tendsto (fun n : ℕ ↦ (0:ℝ)) atTop (𝓝 p.im) := by
      simpa only [Function.comp_def,hi] using him
    exact tendsto_nhds_unique hzero tendsto_const_nhds

theorem normalized_reflection_CS_tendsto (s : ℕ→ℝ) (hs : ∀ n, 0<s n)
    (P A B : ℕ→ℂ)
    (hCS : ∀ n, ‖P n‖^2≤(A n).re*(B n).re)
    (p a b : ℂ)
    (hp : Tendsto (fun n ↦ ((s n:ℝ):ℂ)⁻¹ * P n) atTop (𝓝 p))
    (ha : Tendsto (fun n ↦ ((s n:ℝ):ℂ)⁻¹ * A n) atTop (𝓝 a))
    (hb : Tendsto (fun n ↦ ((s n:ℝ):ℂ)⁻¹ * B n) atTop (𝓝 b)) :
    ‖p‖^2≤a.re*b.re := by
  have hleft := (continuous_norm.continuousAt.tendsto.comp hp).pow 2
  have hright := (Complex.continuous_re.continuousAt.tendsto.comp ha).mul
    (Complex.continuous_re.continuousAt.tendsto.comp hb)
  apply le_of_tendsto_of_tendsto' hleft hright
  intro n
  simp only [Function.comp_def]
  rw [← Complex.ofReal_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (hs n).le)]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  calc
    _ = (s n)⁻¹^2*‖P n‖^2 := by ring
    _ ≤ (s n)⁻¹^2*((A n).re*(B n).re) :=
      mul_le_mul_of_nonneg_left (hCS n) (sq_nonneg _)
    _ = _ := by ring

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
