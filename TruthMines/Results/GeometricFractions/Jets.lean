module

public import TruthMines.Results.GeometricFractions.Shape

/-!
# Comparing the linear and quadratic parts

The vanishing second partials force an equation involving only the two
digits and the two linear coefficients in question.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open MvPolynomial

variable {I K : Type} [Field K] [Fintype I] {o : Orbit I K}
    {n : ℕ} {P Q : Form I K} {d : I → ℕ} {i : I}

private theorem first_other (d : I → ℕ) (s : I → K) (i j : I) :
    constantCoeff (pderiv j (others d s i)) = residual d i j * s j := by
  let f (k : I) := (1 + C (s k) * X k : MvPolynomial I K) ^ residual d i k
  have he (S : Finset I) (h : j ∉ S) : pderiv j (∏ k ∈ S, f k) = 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [mem_insert,not_or] at h
      rw [prod_insert ha,pderiv_mul,ih h.2]
      simp [f,pderiv_X_of_ne (Ne.symm h.1)]
  change constantCoeff (pderiv j (∏ k, f k)) = _
  rw [← mul_prod_erase _ _ (mem_univ j),pderiv_mul,he _ (notMem_erase _ _)]
  simp [f]

theorem first_shape (d : I → ℕ) (s c : I → K) (i : I) :
    constantCoeff (pderiv i (shape d s c)) = c i := by
  simp [shape,pderiv_X,Pi.single_apply,others,apply_ite (constantCoeff : MvPolynomial I K →+* K),mul_ite]

omit [Fintype I] in
private theorem second_term (F : MvPolynomial I K) (i j k : I) :
    constantCoeff (pderiv j (pderiv i (X k * F))) =
      (if k = i then constantCoeff (pderiv j F) else 0) +
      (if k = j then constantCoeff (pderiv i F) else 0) := by
  by_cases hi : k = i <;> by_cases hj : k = j
  · subst i
    subst j
    simp
  · subst i
    simp [pderiv_X_of_ne hj,hj]
  · subst j
    simp [pderiv_X_of_ne hi,hi]
  · simp [pderiv_X_of_ne hi,pderiv_X_of_ne hj,hi,hj]

theorem second_shape (d : I → ℕ) (s c : I → K) (i j : I) :
    constantCoeff (pderiv j (pderiv i (shape d s c))) =
      c i * (residual d i j * s j) + c j * (residual d j i * s i) := by
  simp only [shape,map_sum,pderiv_C_mul,map_mul,constantCoeff_C,second_term,first_other,
    mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem second_zero (h : Flat P) (i j : I) :
    constantCoeff (pderiv j (pderiv i (start P))) = 0 := by
  rw [constantCoeff_eq,coeff_pderiv,coeff_pderiv,h _ (by simp [weight_add]),zero_mul,zero_mul]

omit [Fintype I] in
theorem first_start (P : Form I K) (i : I) :
    constantCoeff (pderiv i (start P)) = tip P i := by
  rw [constantCoeff_eq,coeff_pderiv,start_coeff]
  simp [tip]

theorem comparison [Infinite K] (hp : Holds (o.y n) d P) (hq : Holds (o.y (n+1)) d Q)
    (hl : Link o n d P Q) (hf : Flat Q) :
    (∃ c : K, c ≠ 0 ∧ ∀ i, c * tip Q i = chartTip (o.t n) d P i) ∧
    ∀ i j, tip Q i * (residual d i j * slope (o.t n j)) +
      tip Q j * (residual d j i * slope (o.t n i)) = 0 := by
  obtain ⟨c,hc,he⟩ := hl
  have hs := shape_eq hp hq he
  have h₁ (i : I) : c * tip Q i = chartTip (o.t n) d P i := by
    have hh := congrArg (fun p => constantCoeff (pderiv i p)) hs
    simpa only [pderiv_C_mul,map_mul,constantCoeff_C,first_start,first_shape] using hh
  refine ⟨⟨c,hc,h₁⟩,fun i j => ?_⟩
  have hh := congrArg (fun p => constantCoeff (pderiv j (pderiv i p))) hs
  simp only [pderiv_C_mul,map_mul,constantCoeff_C,second_zero hf,second_shape,← h₁,
    mul_zero,mul_assoc,← mul_add,Function.comp_apply] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left hc

end TruthMines.GeometricFractions
