module

public import TruthMines.Results.FesenkoCentralZeros.Statement.Boundary
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Algebra.Polynomial.Roots

/-!
# No kernel in a central derivative matrix of the omitted terms
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open Polynomial MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

variable {m : ℕ} {μ : Measure ℝ}

/-- Polynomial corresponding to a putative kernel vector. -/
private def poly (v : Fin m → ℂ) : Polynomial ℂ :=
  ∑ i, C (v i) * X ^ i.val

private theorem poly_ne {v : Fin m → ℂ} (h : v ≠ 0) : poly v ≠ 0 := by
  intro he
  apply h
  funext i
  have hh := congrArg (fun p : ℂ[X] ↦ p.coeff i.val) he
  simpa [poly, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using hh

private theorem nonzero_ae [NullSingletonClass μ] {v : Fin m → ℂ} (h : v ≠ 0) :
    ∀ᵐ x : ℝ ∂μ, (poly v).eval (x : ℂ) ≠ 0 := by
  have hf := (finite_setOfPred_isRoot (poly_ne h)).preimage Complex.ofReal_injective.injOn
  rw [ae_iff]
  simp only [not_not]
  exact hf.measure_zero μ

private def term (v : Fin m → ℂ) (i j : Fin m) (x : ℝ) : ℂ :=
  conj (v i) * ((x : ℂ)^(i.val+j.val) * v j)

private theorem gram (v : Fin m → ℂ) (x : ℝ) :
    ∑ i, ∑ j, term v i j x = (↑(‖(poly v).eval (x : ℂ)‖^2) : ℂ) := by
  rw [Complex.ofReal_pow, ← Complex.conj_mul', poly, eval_finsetSum, map_sum, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [term, eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow,
    Complex.conj_ofReal, pow_add]
  ring

variable (hv : (0 : ℝ) ∈ interior (integrableExpSet id μ))

include hv in
private theorem finite_moment (v : Fin m → ℂ) (i j : Fin m) :
    Integrable (term v i j) μ := by
  have h : Integrable (fun x : ℝ ↦ (x : ℂ)^(i.val+j.val)) μ := by
    simpa using integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet
      (z := 0) hv (i.val+j.val)
  exact (h.mul_const (v j)).const_mul _

include hv in
private theorem moments (k : ℕ) :
    iteratedDeriv k (tail μ) 1 = ∫ x : ℝ, (x : ℂ)^k ∂μ := by
  unfold tail
  simp only [iteratedDeriv_comp_sub_const, sub_self, iteratedDeriv_complexMGF (z := 0) hv k]
  simp

include hv in
private theorem zero_integral {v : Fin m → ℂ} (h : (jets m (tail μ)).mulVec v = 0) :
    ∫ x : ℝ, ∑ i, ∑ j, term v i j x ∂μ = 0 := by
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ finite_moment hv v i j))]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ finite_moment hv v i j)]
  have he := congrFun h i
  simp only [jets, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, moments hv] at he
  simp only [term, integral_const_mul, integral_mul_const, ← mul_sum, he, mul_zero]

include hv in
theorem full_moment_rank [NullSingletonClass μ] (hn : μ ≠ 0) (m : ℕ) :
    (jets m (tail μ)).rank = m := by
  have hker (v : Fin m → ℂ) (h : (jets m (tail μ)).mulVec v = 0) : v = 0 := by
    by_contra hne
    have hs := integrable_finsetSum univ (fun i _ ↦
      integrable_finsetSum univ (fun j _ ↦ finite_moment hv v i j))
    have h0 := zero_integral hv h
    simp_rw [gram] at hs h0
    rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at h0
    have hint : Integrable (fun x : ℝ ↦ ‖(poly v).eval (x : ℂ)‖^2) μ := by
      have h' : Integrable (fun x : ℝ ↦ ((↑(‖(poly v).eval (x : ℂ)‖^2) : ℂ)).re) μ :=
        hs.re
      simpa only [Complex.ofReal_re] using h'
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp h0
    have _ := ae_neBot.mpr hn
    obtain ⟨x, he, hx⟩ := (hae.and (nonzero_ae hne)).exists
    exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)) he
  have hu : IsUnit (jets m (tail μ)) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y he
    exact sub_eq_zero.mp (hker _ (by rw [Matrix.mulVec_sub, he, sub_self]))
  simpa using Matrix.rank_of_isUnit _ hu

end TruthMines.Results.FesenkoCentralZeros
