module

public import TruthMines.BiquadraticDicksonK3.Logarithmic
public import TruthMines.BiquadraticDicksonK3.Nonzero
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# The nonzero two-form

Evaluate the rational two-form on any pair of constant-field
derivations. The polar factor cancels the signed discriminant from the
Jacobian. This cancellation is what selects the two exponents 3 and 7.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

variable {K : Type*} [Field K]

/-- Evaluation of `dx ∧ dy` on a pair of derivations. -/
def wedge (x y : K) (D E : Tangent K) : K := D x * E y - E x * D y

namespace Source

variable {p : Parameters K} (P : Source p)

/-- The pulled back `dr ∧ dX / w` evaluated on two derivations. -/
def form (D E : Tangent K) : K := wedge P.r P.X D E / P.w

def logWedge (D E : Tangent K) : K :=
  logD D P.x * logD E P.y - logD E P.x * logD D P.y

def coefficient : K :=
  16 * (p.t - 1) / 5 * (P.z - P.z⁻¹) * (P.s ^ 7 - P.s ^ 3) / P.v₁ ^ 10

variable [CharZero K]

theorem jacobian {D E : Tangent K} (d : Fixed p D) (e : Fixed p E) :
    wedge P.r P.X D E =
      16 / 5 * P.q * (P.z - P.z⁻¹) * (P.s ^ 2 - (P.s ^ 2)⁻¹) *
        (-P.delta / P.v₁ ^ 10) * P.logWedge D E := by
  rw [wedge, P.dr d, P.dr e, P.dX d, P.dX e, ← P.slope_diff, logWedge]
  ring

theorem pullback (h : P.Regular) {D E : Tangent K} (d : Fixed p D) (e : Fixed p E) :
    P.form D E = P.coefficient * P.logWedge D E := by
  rw [form, P.jacobian d e, w, W, coefficient]
  field_simp [P.s_ne, P.v₁_ne, h.q, h.delta, p.one_t]
  ring

theorem coefficient_ne (h : P.Regular) : P.coefficient ≠ 0 :=
  div_ne_zero
    (mul_ne_zero (mul_ne_zero
      (div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr
        (sub_ne_zero.mp p.one_t).symm)) (by norm_num)) h.z) h.s)
    (pow_ne_zero _ P.v₁_ne)

omit [CharZero K] in
theorem logWedge_ne {D E : Tangent K} (dx : D P.x = 1) (dy : D P.y = 0)
    (ex : E P.x = 0) (ey : E P.y = 1) : P.logWedge D E ≠ 0 := by
  simp [logWedge, logD, dx, dy, ex, ey, P.x_ne, P.y_ne]

theorem form_ne (h : P.Regular) {D E : Tangent K} (d : Fixed p D) (e : Fixed p E)
    (hne : P.logWedge D E ≠ 0) : P.form D E ≠ 0 := by
  rw [P.pullback h d e]
  exact mul_ne_zero (P.coefficient_ne h) hne

end Source

variable [CharZero K]

theorem Parameters.nonzero_form (p : Parameters K) :
    ∃ D E : Tangent p.Product, Kills p.const D ∧ Kills p.const E ∧
      p.generic.logWedge D E ≠ 0 ∧ p.generic.form D E ≠ 0 := by
  obtain ⟨D, E, d, e, dx, dy, ex, ey⟩ := p.coordinate_derivations
  have h := p.generic.logWedge_ne dx dy ex ey
  exact ⟨D, E, d, e, h, p.generic.form_ne p.regular (d.fixed p) (e.fixed p) h⟩


end TruthMines.BiquadraticDicksonK3
