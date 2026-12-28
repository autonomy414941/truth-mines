module

public import TruthMines.Results.UniformSquarefree.First

/-! # Polynomial data for a finite progression -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

def affine (a q : ℕ) : ℤ[X] := C (q : ℤ) * X + C (a : ℤ)

lemma value_affine (a q n : ℕ) : value (affine a q) n = a + q*n := by
  rw [TruthMines.Core.NumberTheory.PowerFree.value,affine,eval_add,eval_mul,eval_C,eval_X,eval_C,
    ← Nat.cast_mul,← Nat.cast_add,Int.natAbs_natCast,add_comm]

variable {q a : ℕ} {H : ℝ}

lemma affine_degree (a : ℕ) (hq : 0 < q) : (affine a q).natDegree ≤ 1 :=
  (natDegree_linear (Nat.cast_ne_zero.mpr hq.ne')).le

lemma affine_simple (a : ℕ) (hq : 0 < q) : Simple (affine a q) := by
  have hn : (q : ℚ) ≠ 0 := by positivity
  rw [Simple,affine,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C,
    Polynomial.map_X,map_natCast (algebraMap ℤ ℚ),separable_def,derivative_add,derivative_C_mul,derivative_X,derivative_C,mul_one,add_zero]
  exact ⟨0,C (q : ℚ)⁻¹,by rw [zero_mul,zero_add,← C_mul,inv_mul_cancel₀ hn,C_1]⟩

lemma affine_bounded (ha : (a : ℝ) ≤ H) (hq : (q : ℝ) ≤ H) : Bounded (affine a q) H := by
  have hH := (Nat.cast_nonneg (α := ℝ) _).trans ha
  intro i
  simp only [affine,coeff_add,coeff_C_mul_X,coeff_C]
  split_ifs with h₁ h₂ <;> first | omega | simpa using ha | simpa using hq | simpa using hH

end UniformSquarefree
