-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/SolLambda.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Reflection.SimpleZeros

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection

namespace Sol

variable {ι : Type*} {P : Params} {X : Chars ι} {Γ : GammaData P X} (F : Sol Γ)

lemma norm_B_le (i : ι) {z : ℂ} (hz : F.lo ≤ z.re) :
    ‖Γ.B F.D i z‖ ≤ ‖Γ.G i (1 / 2 + z)‖ * Real.exp (P.r * Γ.ℓ i z.im) := by
  unfold GammaData.B
  rw [norm_mul, Complex.norm_exp]
  have := (Complex.re_le_norm (F.D i z)).trans (F.D_le i hz)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr this) (norm_nonneg _)

lemma norm_Bneg_le (i : ι) {z : ℂ} (hz : z.re ≤ P.θ) :
    ‖Γ.B F.D (X.bar i) (-z)‖ ≤
      ‖Γ.G i (1 / 2 - conj z)‖ * Real.exp (P.r * Γ.ℓ i z.im) := by
  have hlo : F.lo ≤ (-z).re := by
    have := F.lo_lt_θ; simp; linarith
  refine (F.norm_B_le (X.bar i) hlo).trans (le_of_eq ?_)
  have hre : 1 / 2 - P.θ ≤ (1 / 2 + -z).re := by simp; linarith
  rw [Γ.G_bar i _ hre, norm_conj, neg_im, Γ.ℓ_bar, Γ.ℓ_even]
  congr 3
  rw [map_add, map_neg]
  simp [map_ofNat]
  ring

lemma Lz_eq_Xi' (i : ι) {z : ℂ} (hz : |z.re| ≤ P.θ / 2) : F.Lz i z = F.Xi i z := by
  have hθ := P.θ_pos
  have h1 := neg_abs_le z.re
  have h2 := le_abs_self z.re
  by_cases c1 : P.θ / 4 < z.re
  · rw [F.Lz_eq_E1 i c1, F.Xi_eq_E1 i c1 (by linarith)]
  by_cases c2 : z.re < -(P.θ / 4)
  · rw [F.Lz_eq_E2 i c2, F.Xi_neg i z, F.Xi_eq_E1 _ (by simp; linarith) (by simp; linarith)]
  exact F.Lz_eq_Xi i (abs_lt.mpr ⟨by linarith, by linarith⟩)

theorem Lam_bound_strip (i : ι) {z : ℂ} (hz : |z.re| ≤ P.θ / 2) :
    ‖F.Lam i (1 / 2 + z)‖ ≤ Real.exp (Cth P.θ + P.r * Γ.ℓ i z.im) *
      (‖Γ.G i (1 / 2 + z)‖ + ‖Γ.G i (1 / 2 - conj z)‖) := by
  have hθ := P.θ_pos
  have hθ' := P.θ_lt
  have h1 := neg_abs_le z.re
  have h2 := le_abs_self z.re
  rw [F.Lam_half_add, F.Lz_eq_Xi' i hz]
  unfold Xi
  rw [norm_mul, Complex.norm_exp]
  have hC := F.Cc_norm_le i (c := P.θ) (d := P.θ / 2) (z := z) (by linarith) le_rfl
    (by linarith) (by linarith) (by rw [abs_of_nonpos (by linarith)]; linarith)
    (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hC' : (Γ.Cc F.D P.θ i z).re ≤ Cth P.θ := by
    have := Cb_nonneg (P.θ / 4) (d := P.θ / 4) (by linarith)
    unfold Cth
    linarith [Complex.re_le_norm (Γ.Cc F.D P.θ i z)]
  have hlo : F.lo ≤ z.re := by have := F.lo_lt_θ; linarith
  have hB1 := F.norm_B_le i hlo
  have hB2 := F.norm_Bneg_le i (z := z) (by linarith)
  have hω := Γ.ω_norm i
  have hsum : ‖Γ.B F.D i z + Γ.ω i * Γ.B F.D (X.bar i) (-z)‖ ≤
      (‖Γ.G i (1 / 2 + z)‖ + ‖Γ.G i (1 / 2 - conj z)‖) * Real.exp (P.r * Γ.ℓ i z.im) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hω, one_mul, add_mul]
    exact add_le_add hB1 hB2
  rw [Real.exp_add]
  calc _ ≤ (‖Γ.G i (1 / 2 + z)‖ + ‖Γ.G i (1 / 2 - conj z)‖) *
        Real.exp (P.r * Γ.ℓ i z.im) * Real.exp (Cth P.θ) :=
        mul_le_mul hsum (Real.exp_le_exp.mpr hC') (by positivity) (by positivity)
    _ = _ := by ring

theorem Lam_bound_right (i : ι) {z : ℂ} (hz : P.θ / 2 ≤ z.re) :
    ‖F.Lam i (1 / 2 + z)‖ ≤ Real.exp (Cth P.θ + P.r * Γ.ℓ i z.im) *
      ‖Γ.G i (1 / 2 + z)‖ := by
  have hθ := P.θ_pos
  have hθ' := P.θ_lt
  rw [F.Lam_half_add, F.Lz_eq_E1 i (by linarith)]
  unfold E1
  rw [norm_mul, Complex.norm_exp]
  have hC := F.Cc_norm_le i (c := P.θ / 4) (d := P.θ / 4) (z := z) (by linarith)
    (by linarith) (by linarith) (by linarith) (by rw [abs_of_nonneg (by linarith)]; linarith)
    (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hC' : (Γ.Cc F.D (P.θ / 4) i z).re ≤ Cth P.θ := by
    have := Cb_nonneg P.θ (d := P.θ / 2) (by linarith)
    unfold Cth
    linarith [Complex.re_le_norm (Γ.Cc F.D (P.θ / 4) i z)]
  have hlo : F.lo ≤ z.re := by have := F.lo_lt_θ; linarith
  have hB1 := F.norm_B_le i hlo
  rw [Real.exp_add]
  calc _ ≤ ‖Γ.G i (1 / 2 + z)‖ * Real.exp (P.r * Γ.ℓ i z.im) * Real.exp (Cth P.θ) :=
        mul_le_mul hB1 (Real.exp_le_exp.mpr hC') (by positivity) (by positivity)
    _ = _ := by ring

end Sol

end TruthMines.Results.TwistPatterns.Reflection
