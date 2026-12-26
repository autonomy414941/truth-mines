module

public import TruthMines.Results.PositiveTwists.Arch

/-! # The primitive normalization including small conductors and both endpoints -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

namespace Native

open scoped Classical

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ} {ℓ : Nat.Primes}

omit [NeZero q] in
theorem dual_prim (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  rw [isPrimitive_def, conductor_inv]
  exact hχ

theorem nontriv (hχ : χ.IsPrimitive) (hq : q ≠ 1) : χ ≠ 1 :=
  fun h => hq ((isPrimitive_def _ |>.mp hχ).symm.trans (eq_one_iff_conductor_eq_one.mp h))

theorem joint_prim (Q : Quadratic ℓ) (w : Twist ℓ) :
    (joint Q.χ w.η).IsPrimitive := joint_primitive Q.prim w.prim w.cop.symm

theorem joint_mod (w : Twist ℓ) : ℓ.val * w.q ≠ 1 := by
  have h := NeZero.pos w.q
  have he := Nat.le_mul_of_pos_right ℓ.val h
  have := ℓ.property.two_le
  omega

theorem native_ne (χ : DirichletCharacter ℂ q) (hs : 1/2 < s.re) (he : χ ≠ 1 ∨ s ≠ 1) :
    normalizedCompletion χ s ≠ 0 := by
  have hp : 0 < s.re := by linarith
  rw [normalizedCompletion_eq _ hp]
  exact mul_ne_zero (archFactor_ne_zero _ hp) (LFunction_ne_zero_of_half_lt_re _ hs he)

theorem root_sym (hχ : χ.IsPrimitive) : χ⁻¹.rootNumber = conj (χ.rootNumber) := by
  have h := normalizedCompletion_fe hχ 2
  rw [normalizedCompletion_fe (dual_prim hχ), inv_inv, sub_sub_cancel, ← mul_assoc] at h
  have hn := native_ne χ (s := 2) (by norm_num) (.inr (by norm_num))
  have hu : χ.rootNumber * χ⁻¹.rootNumber = 1 :=
    mul_right_cancel₀ hn (h.symm.trans (one_mul _).symm)
  have hv : χ.rootNumber * conj (χ.rootNumber) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, norm_rootNumber χ hχ, one_pow, ofReal_one]
  exact (inv_eq_of_mul_eq_one_right hu).symm.trans (inv_eq_of_mul_eq_one_right hv)

/-- Only the primitive character modulo one needs pole clearing. -/
def completed (χ : DirichletCharacter ℂ q) (s : ℂ) :=
  if q = 1 then entireCompletion χ s else normalizedCompletion χ s

theorem at_one (χ : DirichletCharacter ℂ 1) : entireCompletion χ 1 = -1 := by
  have e : ∀ i : ZMod 1, χ i = 1 := by
    intro i
    rw [Subsingleton.elim i 1, map_one]
  simp [entireCompletion, e]

theorem at_zero (χ : DirichletCharacter ℂ 1) : entireCompletion χ 0 = -1 := by
  have e : χ 0 = 1 := by rw [Subsingleton.elim (0 : ZMod 1) 1, map_one]
  simp [entireCompletion, e]

theorem completed_diff (hχ : χ.IsPrimitive) : Differentiable ℂ (completed χ) := by
  unfold completed
  by_cases hq : q = 1
  · simp only [ite_eq_left hq]
    exact differentiable_entireCompletion χ
  simp only [ite_eq_right hq]
  unfold normalizedCompletion
  have hc := (show Differentiable ℂ (fun s : ℂ => s/2) from differentiable_id.div_const 2)
    |>.const_cpow (Or.inl (by exact_mod_cast NeZero.ne q : (q:ℂ) ≠ 0))
  exact hc.mul (differentiable_completedLFunction (nontriv hχ hq))

theorem completed_eq (χ : DirichletCharacter ℂ q) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    completed χ s = (if q = 1 then s*(1-s) else 1) * normalizedCompletion χ s := by
  by_cases hq : q = 1
  · simp only [completed, ite_eq_left hq, entireCompletion_eq χ h0 h1]
  simp [completed, hq]

end Native

end TruthMines.Results.PositiveTwists
