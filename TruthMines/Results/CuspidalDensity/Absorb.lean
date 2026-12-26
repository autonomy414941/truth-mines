module

public import TruthMines.Results.CuspidalDensity.Dual

/-! # Absorbing the off-diagonal contribution -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open Finset Complex
open scoped ComplexConjugate

open TruthMines.Results.HybridDensity
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open MeasureTheory

variable {ι : Type} {B : Family ι} {T p e X Y δ H σ A : ℝ} {M k : ℕ}
  {S : Finset (ι × ℂ)}

theorem gram_row_sum (h : B.Valid T p e δ H M) (hT : 1 ≤ T) (he : 0 ≤ e) (hA : e ≤ A)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hk : M + 3 ≤ k) (hX : 1 ≤ X) (hXY : X ≤ Y)
    (hσ : 2 * δ ≤ 2 * σ - 1 - δ) (hs : Box S H σ) {z : ι × ℂ} (hz : z ∈ S) :
    ∑ w ∈ S, B.order w * ‖crossSum B X Y δ k z w‖ ≤
      (∑ w ∈ S, B.order w) * err X T p δ σ k + mainTerm Y T A δ σ M k := by
  have hY : 0 < Y := by linarith
  have hp := pairPole_nonneg hδ k
  have hr := sum_residues h hT he hA hδ (by linarith) (by linarith) hs z.1 z.2.im
  let C := pairPole δ k * Y ^ (1 - (2 * σ - 1 - δ))
  have hc : 0 ≤ C := by unfold C; positivity
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hc))
  rw [sum_mul, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun w hw => ?_
  apply (mul_le_mul_of_nonneg_left (cross_le h hT hδ hδ' hk hX hXY hσ hs hz hw)
    (B.order_nonneg w)).trans
  exact le_of_eq (by unfold C; ring)

theorem algebra_absorb {R C D E : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : C * E ≤ 1 / 8) (hR : 0 ≤ R)
    (h : (R * (1/2)) ^ 2 ≤ C * (R * (R * E + D))) : R ≤ 8 * C * D := by
  obtain h0 | h0 := hR.eq_or_lt
  · subst R
    positivity
  apply le_of_mul_le_mul_left _ h0
  linarith [mul_le_mul_of_nonneg_right hE (sq_nonneg R)]

theorem density_criterion (h : B.Valid T p e δ H M) (hT : 1 ≤ T) (he : 0 ≤ e) (hA : e ≤ A)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hk : M + 3 ≤ k) (hX : 1 ≤ X) (hXY : X ≤ Y)
    (hσ : 2 * δ ≤ 2 * σ - 1 - δ) (hs : Box S H σ)
    (hXk : 4 * (k:ℝ) ≤ X)
    (herr : detectorConstant δ k * Y ^ (δ - σ) * X * T ^ (e / 2 + 2 * δ) ≤ 1 / 4)
    (habs : T ^ δ * err X T p δ σ k ≤ 1 / 8) :
    ∑ z ∈ S, B.order z ≤ 8 * T ^ δ * mainTerm Y T A δ σ M k := by
  have hn : 0 ≤ ∑ z ∈ S, B.order z := sum_nonneg fun z _ => B.order_nonneg z
  have hb : 0 ≤ mainTerm Y T A δ σ M k := by
    have hY : 0 < Y := by linarith
    have hc := crowdFactor_nonneg (he.trans hA) hδ M
    have := pairPole_nonneg hδ k
    unfold mainTerm
    positivity
  apply algebra_absorb (by positivity) hb habs hn
  have hdet : (∑ z ∈ S, B.order z) * (1/2) ≤
      ∑ z ∈ S, B.order z * ‖B.detect X Y k z.1 z.2‖ := by
    rw [sum_mul]
    refine sum_le_sum fun z hz => ?_
    by_cases hz0 : B.f z.1 z.2 = 0
    · obtain ⟨hi,h1,h2⟩ := hs _ hz
      exact mul_le_mul_of_nonneg_left (detect_zero h hT hδ hδ' hX hXY (by omega)
        hXk (by linarith) h1 h2 hi hz0 herr) (B.order_nonneg z)
    simp [B.order_zero hz0]
  refine le_trans (pow_le_pow_left₀ (by positivity) hdet 2)
    ((weighted_moment B S δ k hX hXY).trans ?_)
  refine mul_le_mul (column_bound h hX hXY k) ?_ ?_ (by positivity)
  · rw [sum_mul]
    exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
      (gram_row_sum h hT he hA hδ hδ' hk hX hXY hσ hs hz) (B.order_nonneg z)
  · exact sum_nonneg fun z _ => mul_nonneg (B.order_nonneg z)
      (sum_nonneg fun w _ => mul_nonneg (B.order_nonneg w) (norm_nonneg _))

end TruthMines.Results.CuspidalDensity
