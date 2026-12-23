module

public import TruthMines.SevenMonodromy.Line
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

/-!
# The span of the conic

A complex functional vanishing at infinitely many periods vanishes
on the whole ternary eigenspace. If the functional is rational, it
vanishes on all six coordinates.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Period

open Polynomial

private theorem quadratic_zero {A : Set ℂ} (ha : A.Infinite) (a b c : ℂ)
    (h : ∀ z ∈ A, a + b*z + c*z^2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  let p : ℂ[X] := C a + C b * X + C c * X ^ 2
  have hp : p = 0 := by
    by_contra hn
    apply ha
    refine (finite_setOfPred_isRoot hn).subset ?_
    intro z hz
    change p.eval z = 0
    simpa [p] using h z hz
  have h' (z : ℂ) : a + b*z + c*z^2 = 0 := by
    have e := congrArg (eval z) hp
    simpa [p] using e
  have e₀ := h' 0
  have e₁ := h' 1
  have e₂ := h' (-1)
  refine ⟨by simpa using e₀, ?_, ?_⟩
  · linear_combination (e₁ - e₂) / 2
  · linear_combination (e₁ + e₂) / 2 - e₀

def test (v : Fin 6 → ℂ) (i j : Fin 6) : ℂ := v i - (α : ℂ) * v j

theorem period_span {A : Set ℂ} (ha : A.Infinite) (v : Fin 6 → ℂ)
    (h : ∀ z ∈ A, v ⬝ᵥ line z = 0) :
    test v 0 1 = 0 ∧ test v 2 3 = 0 ∧ test v 4 5 = 0 := by
  let a := test v 0 1
  let b := test v 2 3
  let c := test v 4 5
  have hq : ∀ z ∈ A, a*s+b*r + (-2*(α-1 : ℂ)*a-2*b+4*(α-1 : ℂ)*c)*z +
      (a*s-b*r)*z^2 = 0 := by
    intro z hz
    have e := h z hz
    simp [dotProduct, Fin.sum_univ_succ, line, conic, embed, frame, nullVec] at e
    dsimp [a, b, c, test]
    linear_combination e
  obtain ⟨h₀,h₁,h₂⟩ := quadratic_zero ha _ _ _ hq
  have he : a = 0 := by
    apply mul_right_cancel₀ s_ne
    linear_combination (h₀ + h₂) / 2
  have hf : b = 0 := by
    apply mul_right_cancel₀ r_ne
    linear_combination (h₀ - h₂) / 2
  refine ⟨he, hf, ?_⟩
  rw [he, hf, mul_zero, mul_zero, sub_zero, zero_add] at h₁
  exact (mul_eq_zero.mp h₁).resolve_left (mul_ne_zero (by norm_num) alpha_sub_ne)

def complexify (x : Six) : Fin 6 → ℂ := fun i => (x i : ℂ)

theorem rational_span {A : Set ℂ} (ha : A.Infinite) (x : Six)
    (h : ∀ z ∈ A, complexify x ⬝ᵥ line z = 0) : x = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := period_span ha _ h
  obtain ⟨h₀,h₁⟩ := no_relation (x 0) (x 1) h₁
  obtain ⟨h₂,h₃'⟩ := no_relation (x 2) (x 3) h₂
  obtain ⟨h₄,h₅⟩ := no_relation (x 4) (x 5) h₃
  funext i
  fin_cases i <;> assumption

theorem exceptional (x : Six) (hx : x ≠ 0) :
    {z : ℂ | complexify x ⬝ᵥ line z = 0}.Finite := by
  by_contra h
  exact hx (rational_span h x (fun _ hz => hz))

end Period

end

end TruthMines.SevenMonodromy
