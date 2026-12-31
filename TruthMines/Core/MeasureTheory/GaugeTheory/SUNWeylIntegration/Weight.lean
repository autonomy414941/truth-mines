module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.Monomial
public import Mathlib.LinearAlgebra.Vandermonde

/-! # The normalized Weyl denominator density

The squared Vandermonde determinant on the actual determinant-one torus
is nonnegative, strictly positive on the regular torus, and has Haar
integral N!. Normalization is proved by the actual character
orthogonality, not assumed from the Weyl integration formula.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Matrix Finset MeasureTheory
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration

open TruthMines.Core.LinearAlgebra

variable {N : ℕ}

/-- The Vandermonde determinant of the actual torus coordinates. -/
def vandermondeDet (N : ℕ) : C(Torus N,ℂ) :=
  ⟨fun t => (Matrix.vandermonde (coord t)).det, by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact (continuous_coord i).pow j.val⟩

@[simp] theorem vandermondeDet_apply (t : Torus N) :
    vandermondeDet N t = (Matrix.vandermonde (coord t)).det := rfl

/-- Squared absolute Weyl denominator, valued in ℂ for integration. -/
def weylWeight (N : ℕ) : C(Torus N,ℂ) :=
  star (vandermondeDet N) * vandermondeDet N

theorem weylWeight_apply (t : Torus N) :
    weylWeight N t = (‖vandermondeDet N t‖^2 : ℝ) :=
  complex_star_mul_eq_norm_sq _

theorem weylWeight_re_nonneg (t : Torus N) : 0 ≤ (weylWeight N t).re := by
  rw [weylWeight_apply,Complex.ofReal_re]
  exact sq_nonneg _

theorem weylWeight_re_pos_iff (t : Torus N) :
    0 < (weylWeight N t).re ↔ t ∈ regularSet N := by
  rw [weylWeight_apply, Complex.ofReal_re, sq_pos_iff, norm_ne_zero_iff,
    vandermondeDet_apply, Matrix.det_vandermonde_ne_zero_iff]
  rfl

theorem weylWeight_product (t : Torus N) :
    weylWeight N t = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
      star (coord t j - coord t i) * (coord t j - coord t i) := by
  change star ((Matrix.vandermonde (coord t)).det) * (Matrix.vandermonde (coord t)).det = _
  simp only [Matrix.det_vandermonde,star_prod,Finset.prod_mul_distrib]

/-- Integer exponent vector in the Vandermonde determinant expansion. -/
def permExponent (σ : Equiv.Perm (Fin N)) (i : Fin N) : ℤ :=
  ((σ⁻¹ i).val : ℤ)

/-- The sign of a permutation as a complex scalar. -/
def permSign (σ : Equiv.Perm (Fin N)) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)

private theorem permExponent_injective : Function.Injective (permExponent (N := N)) := by
  intro σ τ h
  apply inv_injective
  apply Equiv.ext
  intro i
  apply Fin.ext
  have he := congrFun h i
  simp only [permExponent] at he
  exact_mod_cast he

private theorem permExponent_sum (σ : Equiv.Perm (Fin N)) :
    ∑ i, permExponent σ i = ∑ i : Fin N, (i.val : ℤ) :=
  Equiv.sum_comp σ⁻¹ (fun i : Fin N => (i.val : ℤ))

theorem permSign_star (σ : Equiv.Perm (Fin N)) :
    star (permSign σ) = permSign σ := by simp [permSign]

theorem permSign_square (σ : Equiv.Perm (Fin N)) :
    permSign σ * permSign σ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [permSign,h]

private theorem vandermonde_expansion (N : ℕ) :
    vandermondeDet N = ∑ σ : Equiv.Perm (Fin N), permSign σ • torusMonomial (permExponent σ) := by
  ext t
  rw [vandermondeDet_apply, Matrix.det_apply']
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, torusMonomial_apply,
    permSign,permExponent, zpow_natCast]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  exact Fintype.prod_equiv σ _ _ (fun i => by simp [Matrix.vandermonde])

private theorem weylWeight_expansion (N : ℕ) :
    weylWeight N = ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
      (permSign σ * permSign τ) • torusMonomial (-permExponent σ + permExponent τ) := by
  rw [weylWeight,vandermonde_expansion,star_sum,Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  rw [star_smul, permSign_star, star_torusMonomial, torusMonomial_add]
  exact smul_mul_smul_comm _ _ _ _

/-- The global continuous derivative of the Weyl weight, given by
differentiating its finite Laurent monomial expansion. -/
def weightPrime (a : Fin N) : C(Torus N,ℂ) :=
  ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
    (permSign σ * permSign τ) • ((Complex.I * (frequency (-permExponent σ + permExponent τ) a : ℂ)) •
      torusMonomial (-permExponent σ + permExponent τ))

theorem weightPrime_spec (hN : 0 < N) (a : Fin N) :
    Along (phaseMotion hN a) (weylWeight N) (weightPrime a) := by
  rw [weylWeight_expansion]
  apply Along.finsetSum
  intro σ _
  apply Along.finsetSum
  intro τ _
  exact (along_monomial hN (-permExponent σ + permExponent τ) a).smul _

theorem star_weylWeight (N : ℕ) : star (weylWeight N) = weylWeight N := by
  simp [weylWeight,mul_comm]

theorem star_weightPrime (hN : 0 < N) (a : Fin N) : star (weightPrime a) = weightPrime a := by
  have h := (weightPrime_spec hN a).star
  rw [star_weylWeight] at h
  exact Along.unique (phaseMotion_zero hN a) h (weightPrime_spec hN a)

/-- The Weyl denominator has precisely the classical normalization N!.
This uses character orthogonality on the actual torus, including rank one. -/
theorem integral_weylWeight (hN : 0 < N) :
    (∫ t, weylWeight N t ∂torusHaar N) = (N.factorial : ℂ) := by
  rw [weylWeight_expansion]
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [integral_finsetSum]
  · calc
      _ = ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N), if σ = τ then (1 : ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro τ _
          rw [integral_const_mul]
          by_cases h : σ = τ
          · subst τ
            simp [permSign_square, Measure.real]
          · have hm : ∑ i, (-permExponent σ + permExponent τ) i = 0 := by
              simp only [Pi.add_apply,Pi.neg_apply,Finset.sum_add_distrib,Finset.sum_neg_distrib]
              rw [permExponent_sum,permExponent_sum,neg_add_cancel]
            have hne : -permExponent σ + permExponent τ ≠ 0 := by
              intro hz
              apply h
              apply permExponent_injective
              exact neg_add_eq_zero.mp hz
            rw [integral_monomial_zero_sum hN _ hm hne, mul_zero]
            simp [h]
        · intro τ _
          exact (continuous_const.mul (torusMonomial (-permExponent σ + permExponent τ)).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      _ = _ := by simp [Fintype.card_perm]
  · intro σ _
    apply integrable_finsetSum
    intro τ _
    exact (continuous_const.mul (torusMonomial (-permExponent σ + permExponent τ)).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration
