module

public import TruthMines.Results.RingSpinHolonomy.Exchange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The first spin coefficient is unchanged by cycling the diagonal Weyl inputs. -/
@[expose] public noncomputable section
open Matrix Complex
open scoped Matrix.Norms.Operator
namespace TruthMines.Results.RingSpinHolonomy

lemma cycle_right :
    cycleLift * (1 - adjacent - plane₂ + flipLift) = (4 : ℂ) • (1 : EndS) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four] <;>
    simp [cycleLift, adjacent, plane₂, flipLift, one_apply] <;>
    ring_nf <;> simp [I_sq] <;> ring

lemma exchange_square : exchangeLift * exchangeLift = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four] <;> simp [exchangeLift, one_apply]

lemma cycle_cancel {F G : EndS} (h : F * cycleLift = G * cycleLift) : F = G := by
  have t := congrArg (fun X : EndS => X * (1 - adjacent - plane₂ + flipLift)) h
  change F * cycleLift * _ = G * cycleLift * _ at t
  rw [mul_assoc, mul_assoc, cycle_right, Matrix.mul_smul, Matrix.mul_smul, mul_one, mul_one] at t
  exact (smul_right_injective EndS (by norm_num : (4 : ℂ) ≠ 0)) t

def diagSlot {n : ℕ} (A : Law n) (w : Weyl) : EndS := A (pureW n w,0) 0

variable {n : ℕ} {A : Law n}

theorem Natural.rotate (h : Natural A) (w : Weyl) : diagSlot A w = diagSlot A (rotor w) := by
  have ha : adjacent * diagSlot A w = diagSlot A w * adjacent := by
    simpa [diagSlot, halfMiddle] using (h.wMiddle w).value 0
  have hb : plane₂ * diagSlot A w = diagSlot A w * plane₂ := by
    simpa [diagSlot, halfSecond] using (h.wSecond w).value 0
  have hc : flipLift * diagSlot A w = diagSlot A w * flipLift := by
    simpa [diagSlot, bothReflections] using (h.wFlip w).value 0
  have hrot : cycleLift * diagSlot A w = diagSlot A (rotor w) * cycleLift := by
    simpa [diagSlot, cycle] using (h.wCycle w).value 0
  apply cycle_cancel
  rw [← hrot]
  unfold cycleLift
  rw [sub_mul, add_mul, add_mul, mul_sub, mul_add, mul_add, ha, hb, hc, one_mul, mul_one]

lemma axial_cancel (w : Pair) :
    axial w + rotor (axial w) + rotor (rotor (axial w)) = 0 := by
  ext i <;> fin_cases i <;> simp [axial, rotor] <;> ring

end TruthMines.Results.RingSpinHolonomy
