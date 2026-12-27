module

public import TruthMines.Results.RingSpinHolonomy.SpinResponse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! The even part of the shift response is shared by opposite spin weights. -/
@[expose] public noncomputable section
open Matrix Complex
open scoped Matrix.Norms.Operator
namespace TruthMines.Results.RingSpinHolonomy

variable {n : ℕ} {A : Law n}

private lemma flip_entry {F G : EndS} (h : flipLift * F = G * flipLift)
    (k : Ix) : entry F k = entry G (opposite k) := by
  have e := congrArg (fun M : EndS => M k k) h
  fin_cases k <;>
    simp [entry, parity, opposite, Matrix.mul_apply, Fin.sum_univ_four, flipLift] at e ⊢ <;>
    first | exact e | simpa using congrArg Neg.neg e

lemma chirality_opp (i : Ix) : chirality (opposite i) = chirality i := by
  fin_cases i <;> rfl

def rates (n : ℕ) (x : Pair) : Test n := bare n (x,0,0)

/-- Opposite torus weights give the same quadratic test. -/
theorem Natural.hess_opposite (h : Natural A) (k : Ix) (x : Pair) :
    hess (coefficient A k) (rates n x) =
    hess (coefficient A (opposite k)) (rates n x) := by
  have hh : (fun t : ℝ => coefficient A k (t • rates n x)) =
      fun t : ℝ => coefficient A (opposite k) (t • (-rates n x)) := by
    funext t
    rw [coefficient_eq, coefficient_eq]
    simpa [rates, bare, response, flipData] using flip_entry (h.delta_flip (t • x,0,0)) k
  have hq := congrArg (fun f : ℝ → ℂ => deriv (deriv f) 0) hh
  change deriv (deriv _) 0 = deriv (deriv _) 0 at hq
  rw [hess_line (h.coef_smooth _), hess_line (h.coef_smooth _)] at hq
  simpa [hess] using hq

def crossTerm (A : Law n) (k : Ix) (u : ℝ) : ℂ :=
  let T := fderiv ℝ (fderiv ℝ (coefficient A k)) 0
  T (firstRate n u) (lastRate n u) + T (lastRate n u) (firstRate n u)

/-- The even quadratic terms have the same constant and quadratic
coefficients. There is no restriction on the mixed coefficient. -/
theorem Natural.hess_expand (h : Natural A) (k : Ix) (u x : ℝ) :
    hess (coefficient A k) (rates n (x*u,u)) =
      (1 + (x : ℂ) ^ 2) * hess (coefficient A k) (lastRate n u) +
      (x : ℂ) * crossTerm A k u := by
  have he : rates n (x*u,u) = x • firstRate n u + lastRate n u := by
    simp [rates, firstRate, lastRate, bare]
  have hs := h.hess_rate k u
  unfold hess at hs
  rw [he]
  simp only [hess, crossTerm, map_add, map_smul, _root_.add_apply,
    _root_.smul_apply, Complex.real_smul, hs]
  ring

end TruthMines.Results.RingSpinHolonomy
