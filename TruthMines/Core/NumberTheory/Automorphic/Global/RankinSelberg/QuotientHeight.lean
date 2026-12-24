/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.NormOneAnalysis
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.MatrixHeightAndCounting

/-! # Canonical rational-orbit height, its duality and measurable quotient bounds -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct

open TruthMines.Core.MeasureTheory.DiscreteQuotient TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Core.NumberTheory.Automorphic.Global

theorem measurable_adelicGLHeight_normOne {n : ℕ} {K : Type*} [Field K] [NumberField K] :
    Measurable (fun g : normOneGL n K => adelicGLHeight g.val) := by
  have hmat : ∀ f : normOneGL n K → Matrix (Fin n) (Fin n) (Adele K),
      Continuous f → Measurable (fun g : normOneGL n K => adelicMatrixEntryHeight (f g)) := by
    intro f hf
    unfold adelicMatrixEntryHeight
    refine Finset.measurable_prod Finset.univ fun i _ =>
      Finset.measurable_prod Finset.univ fun j _ => ?_
    have hrow : Continuous (fun M : Matrix (Fin n) (Fin n) (Adele K) => M i) := continuous_apply i
    exact measurable_adele_height.comp
      (((continuous_apply j).comp (hrow.comp hf)).measurable)
  have h1 := hmat (fun g => g.val.val) (Units.continuous_val.comp continuous_subtype_val)
  have h2 := hmat (fun g => (g.val⁻¹ : AdelicGL n K).val)
    (Units.continuous_coe_inv.comp continuous_subtype_val)
  exact h1.max h2


def quotientGLHeight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) : ℝ :=
  ⨅ γ : Matrix.GeneralLinearGroup (Fin n) K, adelicGLHeight (rationalGL n K γ * g)

theorem bddBelow_adelicGLHeight_rationalOrbit {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) :
    BddBelow (Set.range fun γ : Matrix.GeneralLinearGroup (Fin n) K =>
      adelicGLHeight (rationalGL n K γ * g)) :=
  ⟨1, by rintro _ ⟨γ, rfl⟩; exact one_le_adelicGLHeight _⟩

theorem one_le_quotientGLHeight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) :
    1 ≤ quotientGLHeight g :=
  le_ciInf fun _ => one_le_adelicGLHeight _

theorem quotientGLHeight_pos {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) :
    0 < quotientGLHeight g :=
  lt_of_lt_of_le zero_lt_one (one_le_quotientGLHeight g)

@[simp] theorem quotientGLHeight_rationalGL_mul {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (γ₀ : Matrix.GeneralLinearGroup (Fin n) K) (g : AdelicGL n K) :
    quotientGLHeight (rationalGL n K γ₀ * g) = quotientGLHeight g := by
  unfold quotientGLHeight iInf
  congr 1
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨γ * γ₀, by rw [map_mul, mul_assoc]⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨γ * γ₀⁻¹, by rw [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]⟩

@[simp] theorem quotientGLHeight_tinv {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) :
    quotientGLHeight (Gn.tinv g) = quotientGLHeight g := by
  unfold quotientGLHeight iInf
  congr 1
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨γ, rfl⟩
    refine ⟨Gn.tinv γ, ?_⟩
    rw [← adelicGLHeight_tinv (rationalGL n K (Gn.tinv γ) * g),
      map_mul, tinv_rationalGL, Gn.tinv_tinv]
  · rintro ⟨γ, rfl⟩
    refine ⟨Gn.tinv γ, ?_⟩
    rw [← tinv_rationalGL, ← map_mul, adelicGLHeight_tinv]

theorem countable_rationalMatrixGroup {n : ℕ} {K : Type*} [Field K] [NumberField K] :
    Countable (GeneralLinearGroup (Fin n) K) := by
  let : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  let : Countable (Matrix (Fin n) (Fin n) K) := inferInstanceAs (Countable (Fin n → Fin n → K))
  exact (show Function.Injective (fun g : GeneralLinearGroup (Fin n) K => g.val)
    from Units.val_injective).countable

theorem measurable_quotientGLHeight_normOne {n : ℕ} {K : Type*} [Field K] [NumberField K] :
    Measurable (fun g : normOneGL n K => quotientGLHeight g.val) := by
  have heq : (fun g : normOneGL n K => quotientGLHeight g.val) =
      fun g => ⨅ γ : Matrix.GeneralLinearGroup (Fin n) K,
        adelicGLHeight (rationalNormOneGL n K γ * g).val := by
    funext g
    unfold quotientGLHeight
    refine iInf_congr fun γ => ?_
    rw [Subgroup.coe_mul, rationalNormOneGL_apply_coe]
  rw [heq]
  let : Countable (GeneralLinearGroup (Fin n) K) := countable_rationalMatrixGroup
  exact Measurable.iInf fun γ =>
    (measurable_adelicGLHeight_normOne (n := n) (K := K)).comp
      ((continuous_const.mul continuous_id).measurable)

theorem le_const_mul_quotientGLHeight_pow_of_rationalGL_le
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Q C : ℝ} {N : ℕ} (hC : 0 ≤ C) (g : AdelicGL n K)
    (h : ∀ γ : Matrix.GeneralLinearGroup (Fin n) K,
      Q ≤ C * (adelicGLHeight (rationalGL n K γ * g)) ^ N) :
    Q ≤ C * (quotientGLHeight g) ^ N := by
  by_cases hQ : Q ≤ 0
  · exact hQ.trans (mul_nonneg hC (pow_nonneg (quotientGLHeight_pos g).le N))
  · have hQ_pos : 0 < Q := not_le.mp hQ
    have hC_pos : 0 < C := by
      rcases eq_or_lt_of_le hC with rfl | hCp
      · exfalso; linarith [h 1]
      · exact hCp
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · simpa using h 1
    · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      have hN_inv_nn : 0 ≤ (1 : ℝ) / (N : ℝ) := by positivity
      have hdiv_nn : 0 ≤ Q / C := div_nonneg hQ_pos.le hC_pos.le
      have hroot_le : (Q / C) ^ ((1 : ℝ) / (N : ℝ)) ≤ quotientGLHeight g := by
        refine le_ciInf fun γ => ?_
        have hγ : Q / C ≤ (adelicGLHeight (rationalGL n K γ * g)) ^ N :=
          (div_le_iff₀ hC_pos).mpr (by rw [mul_comm]; exact h γ)
        have hH_nn : 0 ≤ adelicGLHeight (rationalGL n K γ * g) :=
          (adelicGLHeight_pos _).le
        calc (Q / C) ^ ((1 : ℝ) / (N : ℝ))
            ≤ ((adelicGLHeight (rationalGL n K γ * g)) ^ N) ^ ((1 : ℝ) / (N : ℝ)) :=
              Real.rpow_le_rpow hdiv_nn hγ hN_inv_nn
          _ = adelicGLHeight (rationalGL n K γ * g) := by
              rw [← Real.rpow_natCast (adelicGLHeight _) N,
                ← Real.rpow_mul hH_nn, mul_one_div_cancel hN_ne, Real.rpow_one]
      have hpow_le : ((Q / C) ^ ((1 : ℝ) / (N : ℝ))) ^ N ≤ (quotientGLHeight g) ^ N :=
        pow_le_pow_left₀ (Real.rpow_nonneg hdiv_nn _) hroot_le N
      have hpow_eq : ((Q / C) ^ ((1 : ℝ) / (N : ℝ))) ^ N = Q / C := by
        rw [← Real.rpow_natCast _ N, ← Real.rpow_mul hdiv_nn,
          one_div_mul_cancel hN_ne, Real.rpow_one]
      rw [hpow_eq] at hpow_le
      exact ((div_le_iff₀ hC_pos).mp hpow_le).trans_eq (mul_comm _ _)

end TruthMines.Core.NumberTheory.Automorphic.Global
