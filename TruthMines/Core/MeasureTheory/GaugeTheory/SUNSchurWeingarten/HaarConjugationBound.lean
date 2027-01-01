/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.HaarConjugationMoments

/-! # Haar conjugation bounds at arbitrary trace wiring

Any centered two-family trace contraction has vanishing fixed-point
terms. The scaled Gram inverse and the Frobenius cycle bounds yield
one rank-uniform estimate for all permutations at a fixed degree.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix Topology Matrix.Norms.Frobenius
open Matrix Finset Equiv MeasureTheory Filter
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

open TruthMines.Core.LinearAlgebra
open TraceContraction

variable {N k : ℕ}

theorem continuous_mixedPermTrace (A B : Fin k→Matrix (Fin N) (Fin N) ℂ)
    (γ : Equiv.Perm (Fin k)) :
    Continuous (fun U : Matrix (Fin N) (Fin N) ℂ => mixedPermTrace A B U γ) := by
  unfold mixedPermTrace permTrace
  apply continuous_finsetSum
  intro x _
  apply continuous_finsetProd
  intro t _
  have hc : Continuous (fun U : Matrix (Fin N) (Fin N) ℂ => Uᴴ) := by
    apply continuous_matrix
    intro i j
    exact continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  have h : Continuous (fun U : Matrix (Fin N) (Fin N) ℂ => A t*U*B t*Uᴴ) :=
    ((continuous_const.mul continuous_id).mul continuous_const).mul hc
  exact (continuous_apply (x (γ t))).comp ((continuous_apply (x t)).comp h)

theorem mixedPermTrace_phase (A B : Fin k→Matrix (Fin N) (Fin N) ℂ)
    (γ : Equiv.Perm (Fin k)) (U : Matrix (Fin N) (Fin N) ℂ) {z : ℂ} (hz : ‖z‖=1) :
    mixedPermTrace A B (z • U) γ = mixedPermTrace A B U γ := by
  have h : z*star z=1 := by
    rw [mul_comm,complex_star_mul_eq_norm_sq,hz]
    norm_num
  unfold mixedPermTrace
  congr 1
  funext t
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.conjTranspose_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,h,one_smul]

theorem mixedPermTrace_integral_un [NeZero N] (A B : Fin k→Matrix (Fin N) (Fin N) ℂ)
    (γ : Equiv.Perm (Fin k)) :
    (∫ g : UN N, mixedPermTrace A B g.val γ ∂unHaar N)=
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
        weingarten N k (σ⁻¹*τ)*permTrace A (γ*σ⁻¹)*permTrace B τ := by
  rw [integral_unPhaseProduct (fun g : UN N => mixedPermTrace A B g.val γ)
    ((continuous_mixedPermTrace A B γ).comp continuous_subtype_val)]
  have h (z : UN 1) (g : SUN N) :
      mixedPermTrace A B (unPhaseProductHom N (z,g)).val γ=mixedPermTrace A B g.val γ := by
    change mixedPermTrace A B (un1Entry z • g.val) γ=_
    exact mixedPermTrace_phase A B γ g.val (un1Entry_norm z)
  simp_rw [h]
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  exact mixedPermTrace_integral_sun (NeZero.pos N) A B γ

/-- Entrywise rank-uniform bound on the scaled inverse Gram kernel. -/
theorem eventually_scaledWeingarten_le (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ σ τ : Equiv.Perm (Fin k),
      (N:ℝ)^k*‖weingarten N k (σ⁻¹*τ)‖≤2 := by
  rw [Filter.eventually_all]
  intro σ
  rw [Filter.eventually_all]
  intro τ
  have ht := (((continuous_apply τ).comp (continuous_apply σ)).tendsto
    (1 : Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ)).comp (scaledWeingarten_tendsto k)
  have hn := ht.norm
  have h1 : ‖(1 : Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ) σ τ‖<2 := by
    by_cases h : σ=τ
    · rw [h,Matrix.one_apply_eq,norm_one]; norm_num
    · rw [Matrix.one_apply_ne h,norm_zero]; norm_num
  filter_upwards [hn.eventually (Iio_mem_nhds h1)] with N hN
  change ‖(((N:ℂ)^k) • weingartenMatrix N k) σ τ‖<2 at hN
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul,norm_pow,Complex.norm_natCast,
    weingartenMatrix_eq_function] at hN
  exact hN.le

/-- Uniform centered conjugation estimate with the normalization
explicitly tracked: the N^k Gram scale exactly cancels the k-pair
Frobenius scale. -/
theorem eventually_mixedPermTrace_integral_le (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ (A B : Fin k→Matrix (Fin N) (Fin N) ℂ)
      (γ : Equiv.Perm (Fin k)), (∀ t, (A t).trace=0) → (∀ t, (B t).trace=0) →
      (N:ℝ)^k*‖(∫ U : UN N, mixedPermTrace A B U.val γ ∂unHaar N)‖≤
        2*(k.factorial:ℝ)^2*(∏ t,‖A t‖)*(∏ t,‖B t‖) := by
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_scaledWeingarten_le k]
    with N hN hW
  intro instN A B γ hA hB
  rw [mixedPermTrace_integral_un]
  let C := ∏ t,‖A t‖
  let D := ∏ t,‖B t‖
  have hC : 0≤C := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have hD : 0≤D := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  calc
    _ ≤ (N:ℝ)^k*∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
        ‖weingarten N k (σ⁻¹*τ)*permTrace A (γ*σ⁻¹)*permTrace B τ‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum (fun σ _ => norm_sum_le _ _)
    _ = ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
        ((N:ℝ)^k*‖weingarten N k (σ⁻¹*τ)‖)*‖permTrace A (γ*σ⁻¹)‖*‖permTrace B τ‖ := by
      simp_rw [Finset.mul_sum,norm_mul,mul_assoc]
    _ ≤ ∑ _ : Equiv.Perm (Fin k), ∑ _ : Equiv.Perm (Fin k), 2*C*D := by
      apply Finset.sum_le_sum
      intro σ _
      apply Finset.sum_le_sum
      intro τ _
      exact mul_le_mul (mul_le_mul (hW σ τ) (norm_permTrace_centered_le A _ hA)
        (norm_nonneg _) (by norm_num)) (norm_permTrace_centered_le B _ hB)
        (norm_nonneg _) (by positivity)
    _ = _ := by simp [Fintype.card_perm,Fintype.card_fin,C,D]; ring

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
