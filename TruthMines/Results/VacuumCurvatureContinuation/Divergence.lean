module

public import TruthMines.Results.VacuumCurvatureContinuation.Production
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A divergence bound with coefficients independent of the stopping time -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
namespace Energy

variable {g : Tensor} {E : Tetrad} {u : V → Col} {R Λ z C : ℝ} {p : V}

theorem price_bound (h : Data g E R Λ) (hp : p ∈ cone R) (f : Fit g E p u z) (j : ℕ)
    (hc : 0 ≤ C) :
    (8*(j:ℝ)+18) * unitObserverDeformationNorm4 g u p * (normAt g u j p)^2 +
      C * normAt g u j p * quadratic (normAt g u) j p ≤
        price Λ C j * production g E j z p := by
  have he := compare_norm h hp f j
  have hd := f.deform h hp
  have hn := norm_nn g u j p
  have ha := amp_nn g E j p
  have hz := f.nonneg
  have hl := loss_pos h.positive
  have hk := adjust_pos j
  have hs : 0 ≤ quadratic (normAt g u) j p := by
    apply Finset.sum_nonneg
    exact fun i _ => mul_nonneg (norm_nn _ _ _ _) (norm_nn _ _ _ _)
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 8*(j:ℝ)+18 by positivity)) he.squared.forward (sq_nonneg _) (by positivity)
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left he.forward hc)
    (source_le h hp f j) hs (by positivity)
  refine (add_le_add h1 h2).trans ?_
  unfold production price
  have ht := source_nn g E j p
  linarith only [show 0 ≤ (8*(j:ℝ)+18)*loss Λ*adjust j^2*amplitude g E j p*source g E j p
    by positivity,show 0 ≤ C*adjust j^3*z*amplitude g E j p^2 by positivity]

theorem divergence_bound (h : Context g E R Λ) (j : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ p ∈ cone R, ∀ (u : V → Col) (z : ℝ), Fit g E p u z →
      divergence (current g u j) p ≤ K * production g E j z p := by
  obtain ⟨B,hB,hdiv⟩ := abs_coordDiv_densitized_rankedCurvCurrent4_le j
  have hl := h.toData.positive
  have hk := price_pos hl hB j
  refine ⟨Λ^3 * price Λ B j,by positivity,?_⟩
  intro p hp u z f
  have hd := hdiv h.reg.domain (fun a b => (h.reg.smooth a b).of_le (by simp))
    h.reg.vacuum (u := u) (h.sub hp) f.unit (at_index f.smooth)
  rw [← genObserverNorm4_sq h.reg.vacuum.lorentzian (h.sub hp) f.unit] at hd
  have hdet : 0 ≤ density g p := Real.sqrt_nonneg _
  rw [mul_assoc]
  exact (le_abs_self _).trans (hd.trans
    ((mul_le_mul_of_nonneg_left (price_bound h.toData hp f j hB) hdet).trans
      (mul_le_mul_of_nonneg_right (h.volume_le p hp)
        (mul_nonneg hk.le (production_nn f.nonneg g E j p)))))

end Energy

end TruthMines.Results.VacuumCurvatureContinuation
