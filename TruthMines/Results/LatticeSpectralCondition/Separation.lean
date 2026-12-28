module

public import TruthMines.Results.LatticeSpectralCondition.Approximation

/-!
# Two simultaneous polynomial tests on the disk
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

open Polynomial


/-- A bound involving simultaneous control of a polynomial on the real
spectral interval of a positive contraction and on the unit disk. -/
def PolynomialTest (z : ℂ) (q : ℝ := 1) : Prop :=
  ∀ (P : ℂ[X]) (a b : ℝ), 0 < a → 0 < b →
    (∀ x : ℝ, x ∈ Set.Icc 0 q → ‖P.eval (x : ℂ)‖ ≤ a) →
    (∀ w : ℂ, ‖w‖ ≤ 1 → ‖P.eval w‖ ≤ b) → ‖P.eval z‖ ^ 2 ≤ a * b


theorem PolynomialTest.mono {z : ℂ} {p q : ℝ}
    (h : PolynomialTest z p) (hp : p ≤ q) : PolynomialTest z q :=
  fun P a b ha hb hI hD => h P a b ha hb (fun x hx => hI x ⟨hx.1, hx.2.trans hp⟩) hD


variable {q : ℝ} {z : ℂ}

theorem PolynomialTest.bound (h : PolynomialTest z q) (hq : 0 < q) : ‖z‖^2 ≤ q := by
  have he := h X q 1 hq zero_lt_one
    (fun x hx => by simpa [Real.norm_of_nonneg hx.1] using hx.2)
    (fun w hw => by simpa using hw)
  simpa using he

/-- Radial restriction lets us recover the endpoint from a shorter interval. -/
theorem PolynomialTest.dilate (h : PolynomialTest z 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    PolynomialTest ((q : ℂ) * z) q := by
  intro P a b ha hb hI hD
  have he := h (P.comp (C (q : ℂ) * X)) a b ha hb
  simp only [eval_comp, eval_mul, eval_C, eval_X] at he
  refine he (fun x hx => ?_) (fun w hw => hD _ ?_)
  · rw [← Complex.ofReal_mul]
    exact hI _ ⟨mul_nonneg hq hx.1, mul_le_of_le_one_right hq hx.2⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq]
    exact (mul_le_of_le_one_right hq hw).trans hq'

/-- Positivity of the test at a nonzero point excludes the trivial interval. -/
theorem PolynomialTest.pos (h : PolynomialTest z q) (hz : 0 < ‖z‖) : 0 < q := by
  by_contra! hn
  have hb := (h.mono (hn.trans (by positivity : 0 ≤ ‖z‖^2 / 2))).bound (by positivity)
  nlinarith

end TruthMines.LatticeSpectralCondition
