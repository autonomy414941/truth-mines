module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TruthMines.Core.OperatorTheory.ManyBody.Detectability.Sandwich

/-!
# Normalized Chebyshev filter

The normalized first-kind polynomial is one at the ground eigenvalue and uniformly small on
the excited interval. Applying it by matrix CFC retains the exact finite spatial sandwich.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial Polynomial.Chebyshev

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace TruthMines.Core.OperatorTheory.ManyBody

namespace Detectability.Internal.Filters

noncomputable def scaledChebyshev (q : ℕ) (h : ℝ) : ℝ[X] :=
  (T ℝ (q : ℤ)).comp (C (2/h) * X - 1)

noncomputable def normalizer (q : ℕ) (h : ℝ) : ℝ :=
  (T ℝ (q : ℤ)).eval (2/h-1)

noncomputable def windowFilter (q : ℕ) (h : ℝ) : ℝ[X] :=
  C (normalizer q h)⁻¹ * scaledChebyshev q h

theorem normalizer_pos (q : ℕ) {h : ℝ} (hh : 0 < h) (hle : h ≤ 1) :
    0 < normalizer q h := by
  have ht : (2 : ℝ) ≤ 2/h := (le_div_iff₀ hh).2 (by linarith)
  exact zero_lt_one.trans_le (one_le_eval_T_real _ (by linarith : 1 ≤ (2 : ℝ)/h-1))

theorem windowFilter_eval_one (q : ℕ) {h : ℝ} (hh : 0 < h) (hle : h ≤ 1) :
    (windowFilter q h).eval 1 = 1 := by
  simp only [windowFilter, scaledChebyshev, eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_one,
    mul_one]
  change (normalizer q h)⁻¹ * normalizer q h = 1
  exact inv_mul_cancel₀ (normalizer_pos q hh hle).ne'

theorem windowFilter_degree_le (q : ℕ) (h : ℝ) : (windowFilter q h).natDegree ≤ q := by
  let lin : ℝ[X] := C (2/h) * X - 1
  have hm : (C (2/h) * (X : ℝ[X])).natDegree ≤ 1 := by
    calc
      _ ≤ (C (2/h) : ℝ[X]).natDegree + (X : ℝ[X]).natDegree := natDegree_mul_le
      _ ≤ 1 := by simp
  have hl : lin.natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simpa using hm)
  have hd : (T ℝ (q : ℤ)).natDegree = q := by simp [natDegree_T]
  have hs : (scaledChebyshev q h).natDegree ≤ q := by
    change ((T ℝ (q : ℤ)).comp lin).natDegree ≤ q
    exact natDegree_comp_le.trans (by rw [hd]; nlinarith [Nat.mul_le_mul_left q hl])
  unfold windowFilter
  calc
    _ ≤ (C (normalizer q h)⁻¹ : ℝ[X]).natDegree + (scaledChebyshev q h).natDegree :=
      natDegree_mul_le
    _ ≤ q := by simpa using hs

theorem windowFilter_abs_le (q : ℕ) {h t : ℝ} (hh : 0 < h) (hle : h ≤ 1)
    (ht : 0 ≤ t) (hth : t ≤ h) :
    |(windowFilter q h).eval t| ≤ (normalizer q h)⁻¹ := by
  have hlow : 0 ≤ t/h := div_nonneg ht hh.le
  have hhigh : t/h ≤ 1 := (div_le_iff₀ hh).2 (by simpa using hth)
  have hlin : |(2/h) * t - 1| ≤ 1 := by
    have hh' : (2/h) * t = 2*(t/h) := by ring
    rw [hh', abs_le]
    constructor <;> linarith
  have hc := abs_eval_T_real_le_one (q : ℤ) hlin
  have hinv : 0 ≤ (normalizer q h)⁻¹ := inv_nonneg.mpr (normalizer_pos q hh hle).le
  simp only [windowFilter, scaledChebyshev, eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_one,
    abs_mul, abs_of_nonneg hinv]
  exact (mul_le_mul_of_nonneg_left hc hinv).trans_eq (mul_one _)

theorem normalizer_gap_identity (q : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    normalizer q (4/(4+γ)) = Real.cosh ((q : ℝ) * Real.arcosh (1+γ/2)) := by
  have hh : (2 : ℝ)/(4/(4+γ))-1 = 1+γ/2 := by
    have hp : 0 < 4+γ := by linarith
    rw [div_div_eq_mul_div]
    ring
  rw [normalizer, hh]
  have hx : (1 : ℝ) ≤ 1+γ/2 := by linarith
  calc
    _ = (T ℝ (q : ℤ)).eval (Real.cosh (Real.arcosh (1+γ/2))) :=
      congrArg (fun x : ℝ => (T ℝ (q : ℤ)).eval x) (Real.cosh_arcosh hx).symm
    _ = _ := by rw [T_real_cosh]; norm_cast

end Detectability.Internal.Filters

namespace Detectability.Internal.Filters

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The same real polynomial in the native complex matrix functional calculus. -/
theorem windowFilter_operator_norm [Nonempty I] (q : ℕ) {h : ℝ} (hh : 0 < h) (hle : h ≤ 1)
    (A : Matrix I I ℂ) (hA : A.PosSemidef) (hnorm : ‖A‖ ≤ h) :
    ‖cfc (windowFilter q h).eval A‖ ≤ (normalizer q h)⁻¹ := by
  apply norm_cfc_le (inv_nonneg.mpr (normalizer_pos q hh hle).le)
  intro t ht
  have hn : 0 ≤ t := spectrum_nonneg_of_nonneg hA.nonneg ht
  have hu : t ≤ h := (Real.le_norm_self t).trans ((spectrum.norm_le_norm_of_mem ht).trans hnorm)
  simpa [Real.norm_eq_abs] using windowFilter_abs_le q hh hle hn hu

end Detectability.Internal.Filters

namespace Detectability.Internal.FilteredSandwich

open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson
open Detectability.Internal.Words Detectability.Internal.Filters
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

variable {n : ℕ} {d : Fin n → ℕ}

theorem native_chebyshev_sandwich
    (P : ℕ → SpinOp d) (L R : SpinOp d) (s q : ℕ) (hqs : 2*q ≤ s)
    (O E : List ℕ) {h : ℝ} (hh : 0 < h) (hle : h ≤ 1)
    (hP : ∀ i, SupportedOn (bondSites n i) (P i))
    (hO : ∀ i ∈ O, i % 2 = 0) (hE : ∀ i ∈ E, i % 2 = 1)
    (hiO : ∀ i ∈ O, P i * P i = P i)
    (hL : ∀ i, evenBlockSeam s i = false → L * P i = L)
    (hR : ∀ i, oddBlockSeam s i = false → P i * R = R)
    (hHerm : (word P O * word P E * word P O).IsHermitian) :
    L * cfc (windowFilter q h).eval (word P O * word P E * word P O) * R = L * R := by
  let p := windowFilter q h
  let A := word P O * word P E * word P O
  let c : Fin (q+1) → ℝ := fun k => p.coeff k.val
  have hdeg : p.natDegree < q+1 := Nat.lt_succ_of_le (windowFilter_degree_le q h)
  have h1 : Polynomial.aeval (1 : ℝ) p = 1 := by
    change p.eval₂ (RingHom.id ℝ) 1 = 1
    rw [Polynomial.eval₂_id]
    exact windowFilter_eval_one q hh hle
  have hs : ∑ k, c k = 1 := by
    have he := Polynomial.aeval_eq_sum_range' hdeg (1 : ℝ)
    simp only [one_pow, smul_eq_mul, mul_one] at he
    rw [h1] at he
    exact (Fin.sum_univ_eq_sum_range (fun k => p.coeff k) (q+1)).trans he.symm
  have hf : cfc p.eval A = ∑ k : Fin (q+1), c k • A^k.val := by
    rw [cfc_polynomial p A hHerm.isSelfAdjoint, Polynomial.aeval_eq_sum_range' hdeg]
    exact (Fin.sum_univ_eq_sum_range (fun k => p.coeff k • A^k) (q+1)).symm
  change L * cfc p.eval A * R = L * R
  rw [hf]
  exact native_polynomial_sandwich P L R s q hqs O E c hs hP hO hE hiO hL hR

end Detectability.Internal.FilteredSandwich

end TruthMines.Core.OperatorTheory.ManyBody
