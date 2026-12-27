module

public import TruthMines.Results.RingSpinHolonomy.EvenWeights
public import TruthMines.Results.RingSpinHolonomy.Quadratic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! An invariant mismatch of the constant and quadratic shape coefficients. -/
@[expose] public noncomputable section
open Matrix Complex
open scoped Matrix.Norms.Operator
namespace TruthMines.Results.RingSpinHolonomy

variable {n : ℕ} {A : Law n}

def shape (t α x : ℝ) : Pair := (α * (t - x^2), α * (t-1) * x)

/-- The quadratic-in-scale test is independent of the lapse Hessian and
of every derivative of weight at least three. -/
def leading (A : Law n) (k : Ix) (t α u x : ℝ) : ℂ :=
  hess (coefficient A k) (rates n (x*u,u)) +
    ((α * (t - x^2) + chirality k * (α * (t-1) * x) : ℝ) : ℂ) / 2

theorem Natural.second_scale (h : Natural A) (k : Ix) (t α u x a : ℝ)
    {r : ℝ → Test n} (hr : ContDiff ℝ 2 r) :
    deriv (deriv (fun s => coefficient A k (arc (rates n (x*u,u))
      (bare n (0,a,shape t α x)) r s))) 0 = leading A k t α u x := by
  rw [accel_arc (h.coef_smooth k) _ _ hr, h.bare_deriv]
  simp only [leading, shape, Complex.real_smul, ofReal_ofNat]
  ring

theorem Natural.leading_opposite (h : Natural A) (k : Ix) (t α u x : ℝ) :
    leading A (opposite k) t α u x = leading A k t α u x := by
  unfold leading
  rw [chirality_opp, h.hess_opposite k]

/-- The difference of coefficients is α(1+t)/2, irrespective of A. -/
theorem Natural.bound (h : Natural A) (k : Ix) {t α : ℝ} (ht : 0 < t) (ha : 0 < α) (u : ℝ) :
    ∃ B : Finset ℝ, B.card ≤ 2 ∧ ∀ x ∉ B, leading A k t α u x ≠ 0 := by
  let v := hess (coefficient A k) (lastRate n u)
  let a := v + (α : ℂ)*t/2
  let b := crossTerm A k u + (chirality k : ℂ)*α*(t-1)/2
  let c := v - (α : ℂ)/2
  have hac : a ≠ c := by
    intro e
    have he : ((α * (1+t) : ℝ) : ℂ) = 0 := by
      push_cast
      unfold a c at e
      linear_combination 2*e
    exact (ne_of_gt (show 0 < α * (1+t) by positivity)) (ofReal_eq_zero.mp he)
  obtain ⟨B, hB, hq⟩ := quadratic_bound a b c hac
  refine ⟨B, hB, fun x hx => ?_⟩
  have he : leading A k t α u x = a+b*x+c*x^2 := by
    rw [leading, h.hess_expand]
    unfold a b c v
    push_cast
    ring
  rw [he]
  exact hq x hx

theorem Natural.four (h : Natural A) {t α : ℝ} (ht : 0 < t) (ha : 0 < α) (u : ℝ) :
    ∃ B : Finset ℝ, B.card ≤ 4 ∧ ∀ x ∉ B, ∀ k, leading A k t α u x ≠ 0 := by
  classical
  obtain ⟨B, hB, h₀⟩ := h.bound 0 ht ha u
  obtain ⟨C, hC, h₁⟩ := h.bound 1 ht ha u
  refine ⟨B ∪ C, (Finset.card_union_le B C).trans (Nat.add_le_add hB hC), fun x hx k => ?_⟩
  have e := not_or.mp (mt Finset.mem_union.mpr hx)
  specialize h₀ x e.1
  specialize h₁ x e.2
  fin_cases k
  · exact h₀
  · exact h₁
  · exact fun he => h₁ ((h.leading_opposite 1 t α u x).symm.trans he)
  · exact fun he => h₀ ((h.leading_opposite 0 t α u x).symm.trans he)

end TruthMines.Results.RingSpinHolonomy
