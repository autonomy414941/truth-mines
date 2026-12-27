module

public import TruthMines.Results.RingSpinHolonomy.Diagonal
public import TruthMines.Results.RingSpinHolonomy.ResponseRegular
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The signed frame identities eliminate the first derivative in a Weyl direction. -/
@[expose] public noncomputable section
open Matrix Complex
open scoped Matrix.Norms.Operator
namespace TruthMines.Results.RingSpinHolonomy

variable {n : ℕ} {A : Law n}

lemma rotor_scale (t : ℝ) (w : Weyl) :
    rotor (t • w) = t • rotor w := by
  funext i
  fin_cases i <;> rfl

lemma axial_scale (t : ℝ) (w : Pair) :
    axial (t • w) = t • axial w := by
  funext i
  fin_cases i <;> simp [axial, smul_comm (-1/2 : ℝ) t]

lemma Natural.slot_zero (h : Natural A) (w : Pair) :
    HasDerivAt (fun t : ℝ => diagSlot A (t • axial w)) 0 0 := by
  have hd : Differentiable ℝ (diagSlot A) :=
    ((h.smooth 0).comp (f := fun v => (pureW n v,0)) (by unfold pureW; fun_prop)).differentiable
      (by decide)
  let L := fderiv ℝ (diagSlot A) 0
  have hrot : ∀ v, L v = L (rotor v) := by
    intro v
    apply (line_deriv hd v).unique
    apply (line_deriv hd (rotor v)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun t => by dsimp only; rw [h.rotate (t • v), rotor_scale]
  have he := congrArg L (axial_cancel w)
  rw [map_add, map_add, map_zero, ← hrot (rotor _), ← hrot] at he
  have hv : L (axial w) = 0 := by
    have h3 : (3 : ℝ) • L (axial w) = 0 := by
      rw [show (3 : ℝ) = 2 + 1 by norm_num, add_smul, two_smul, one_smul]
      exact he
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  exact (line_deriv hd _).congr_deriv hv

def conformal (n : ℕ) (w : Pair) : Test n := bare n (0, 0, w)

lemma Natural.slot2 (h : Natural A) (w : Pair) :
    HasDerivAt (fun t : ℝ => A (center (t • conformal n w)) 2) 0 0 := by
  have e (t : ℝ) : exchangeLift * diagSlot A (t • axial w) =
      A (center (t • conformal n w)) 2 * exchangeLift := by
    simpa [exchange, diagSlot, pureW, center, base, swapData, conformal, bare, axial_scale]
      using (h.swap (0, 0, t • w)).value 0
  have hd := ((h.slot_zero w).const_mul exchangeLift).mul_const exchangeLift
  rw [mul_zero, zero_mul] at hd
  apply hd.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun t => by dsimp only; rw [e t, mul_assoc, exchange_square, mul_one]

lemma Natural.slot0 (h : Natural A) (w : Pair) :
    HasDerivAt (fun t : ℝ => A (center (t • conformal n w)) 0) 0 0 := by
  simpa [diagSlot, pureW, center, base, conformal, bare, axial_scale] using h.slot_zero w

/-- A pure Weyl perturbation has zero linear response in the connection
correction, even allowing a zeroth order term in the connection. -/
theorem Natural.weyl_zero (h : Natural A) (k : Ix) (w : Pair) :
    fderiv ℝ (response A k) 0 (conformal n w) = 0 := by
  have hv (i : Ix) (t : ℝ) : velocity (t • conformal n w) i = 0 := by
    suffices hc : column (t • conformal n w) i = 0 by simp [velocity, hc]
    funext j
    fin_cases i <;> fin_cases j <;>
      simp [column, conformal, bare, skew, diagRic]
  have h₀ := h.slot0 w
  have h₂ := h.slot2 w
  have he := (h₀.mul h₂).sub (h₂.mul h₀)
  simp only [zero_mul, mul_zero, zero_add, sub_zero] at he
  have hΔ : HasDerivAt (fun t : ℝ => delta A (t • conformal n w) 0 2) 0 0 := by
    simpa [delta, hv] using! he
  apply (line_deriv ((h.response_smooth k).differentiable (by decide)) (conformal n w)).unique
  have hc := (probeEntry k).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hΔ
  exact hc.congr_deriv ((probeEntry k).map_zero)

end TruthMines.Results.RingSpinHolonomy
