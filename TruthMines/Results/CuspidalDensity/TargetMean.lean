module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.CuspidalDensity.Critical
import Mathlib.Tactic.Choose

/-! # Mixed first moment along the critical line -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line intBound)

open Finset Complex
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open MeasureTheory

variable {ι : Type} {B : Family ι} {T p e X Y δ H σ A R : ℝ} {M k : ℕ}
  {S : Finset (ι × ℂ)}


def jointValue (B : Family ι) (X t : ℝ) (z : ι × ℂ) :=
  criticalShort B X t z * B.f z.1 (center z t)

theorem target_mean (h : B.Valid T p e δ H M) (hT : 1 ≤ T) (he : 0 ≤ e)
    (hA : e ≤ A) (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (hk : M + 3 ≤ k)
    (hX : 1 ≤ X) (hσ : 1/2 ≤ σ) (hs : Box S H σ) (t : ℝ)
    (hR : 2 ≤ R) (hc : e/2 + 3*δ ≤ δ*R) (hf : B.Reflects T e δ R H M) :
    (∑ z ∈ S, B.order z * ‖jointValue B X t z‖) ≤
    6 * intBound / δ * T ^ (e/2*δ+δ) * (1+|t|)^M *
      Real.sqrt (invSize (massSum B S) (X*rootLength T e δ) T p A δ M k) := by
  have hu (z : ι × ℂ) (hz : z ∈ S) :
      ∃ U V, TestBound U T e δ R t M ∧ TestBound V T e δ R t M ∧
        ‖B.f z.1 (center z t)‖ ≤
          ‖verticalIntegral (weighted U (center z t) (B.f z.1)) R‖ +
          ‖verticalIntegral (weighted V (center z t) (B.f z.1)) R‖ := by
    simpa [center, line] using two_integrals (hf z.1 z.2.im t (hs z hz).1)
      hR hδ'
  choose! U V h1 h2 hh using hu
  have hmain := integral_mean h hT he hA hδ hδ' hk hX hσ hs t hR hc U h1
  have hdual := integral_mean h hT he hA hδ hδ' hk hX hσ hs t hR hc V h2
  refine le_trans ?_ ((add_le_add hmain hdual).trans (le_of_eq (by unfold allowance; ring)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun z hz => ?_
  rw [jointValue,norm_mul,← mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (hh z hz) (pay_nonneg _ _ _ _)

end TruthMines.Results.CuspidalDensity
