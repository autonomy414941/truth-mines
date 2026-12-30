module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Gauge
public import TruthMines.Results.DistributedReadoutBarrier.Rayleigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control the change of free variables by the two outgoing codes. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {R : ChangeRow α β} {i : Option Bool} {δ : ℝ}


namespace ChangeRow

omit [Fintype β] in
public theorem choose_twice (h : R.valid) (i : Option Bool) : Function.Involutive (R.choose i) := by
  intro j
  by_cases ha : R.marked false j ∧ i ≠ some false
  · simp [choose, ha.1, ha.2, h.flags, h.twice false j]
  by_cases hb : R.marked true j ∧ i ≠ some true
  · simp only [choose, ite_eq_right ha, ite_eq_left hb, h.flags, h.twice true j]
  simp only [choose, ite_eq_right ha, ite_eq_right hb]

omit [Fintype β] in
public theorem choose_flags (h : R.valid) (i : Option Bool) (p : Bool) (j : β) :
    R.marked p (R.choose i j) = R.marked p j := by
  unfold choose
  split_ifs <;> simp only [h.flags]

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
public theorem skip_rare (R : ChangeRow α β) (i : Option Bool)
    (j : β) (hf : R.rare i j = false) : R.choose none j = R.choose i j := by
  rcases i with _|(_|_) <;> simp [rare, choose] at hf ⊢ <;> simp [hf]

omit [Fintype α] [DecidableEq α] in
public theorem routed {γ : Type} (A : Matrix γ β ℂ) (R : ChangeRow α β)
    (i : Option Bool) (a : γ) (j : β) : (A * R.route i) a j = A a (R.choose i j) := by
  simp [route, Matrix.mul_apply]

public theorem route_apply (h : R.valid) (i : Option Bool) (x : β → ℂ) (a : β) :
    (R.route i *ᵥ x) a = x (R.choose i a) := by
  have he (j : β) : a = R.choose i j ↔ j = R.choose i a := by
    constructor <;> intro e <;> rw [e, choose_twice h i]
  simp [route, Matrix.mulVec, dotProduct, he]

public theorem route_self (h : R.valid) (i : Option Bool) : R.route i * R.route i = 1 := by
  ext a b
  rw [routed]
  simp [route, choose_twice h i b, Matrix.one_apply]

omit [Fintype β] in
public theorem route_herm (h : R.valid) (i : Option Bool) : (R.route i).IsHermitian := by
  unfold Matrix.IsHermitian
  ext a b
  have he : b = R.choose i a ↔ a = R.choose i b := by
    constructor <;> intro e <;> rw [e, choose_twice h i]
  simp [route, Matrix.conjTranspose_apply, he]

public theorem contracted (h : R.valid) (i : Option Bool) :
    R.P * (R.W true * R.route i) = R.P * R.W false := by
  rw [← Matrix.mul_assoc]
  ext a j
  rw [routed, choose]
  split_ifs with ha hb
  · exact h.parity false a j
  · exact h.parity true a j
  have he : ∃ p, R.marked p j = false := by
    by_contra! ht
    simp at ht
    cases i with
    | none => exact ha ⟨ht.1, by decide⟩
    | some p => cases p
                · exact hb ⟨ht.2, by decide⟩
                · exact ha ⟨ht.1, by decide⟩
  obtain ⟨p,hp⟩ := he
  rw [h.code true p a j hp, h.code false p a j hp]

private theorem sector_route (h : R.valid) (i k : Option Bool) (x : β → ℂ) :
    sector (R.rare i) (R.route k *ᵥ x) = sector (R.rare i) x := by
  let e : Equiv.Perm β := ⟨R.choose k, R.choose k, choose_twice h k, choose_twice h k⟩
  unfold sector
  rw [← Equiv.sum_comp e (fun a => if R.rare i a then ‖x a‖^2 else 0)]
  apply sum_congr rfl
  intro a _
  rw [route_apply h]
  have hem : R.rare i (e a) = R.rare i a := by
    cases i with
    | none => rfl
    | some p => exact choose_flags h k p a
  rw [hem]
  rfl

public theorem discrepancy (h : R.valid) (i : Option Bool) (x : β → ℂ) :
    vectorNormSq (R.route none *ᵥ x - R.route i *ᵥ x) ≤ 4 * sector (R.rare i) x := by
  have eq : 4 * sector (R.rare i) x =
      2 * (sector (R.rare i) (R.route none *ᵥ x) + sector (R.rare i) (R.route i *ᵥ x)) := by
    rw [sector_route h, sector_route h]
    ring
  rw [eq]
  unfold vectorNormSq sector
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro a _
  rw [Pi.sub_apply]
  cases hv : R.rare i a
  · simp [route_apply h, skip_rare R i a hv]
  · simp only [ite_true]
    have hn (u v : ℂ) : ‖u - v‖^2 ≤ 2 * (‖u‖^2 + ‖v‖^2) := by
      have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
      nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
    apply hn

end ChangeRow

end
end TruthMines.Results.DistributedReadoutBarrier
