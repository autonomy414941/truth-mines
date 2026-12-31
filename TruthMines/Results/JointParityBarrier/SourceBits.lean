module
public import TruthMines.Results.JointParityBarrier.Walsh
public import TruthMines.Results.JointParityBarrier.Statement.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tagged parity sectors and orbit counts. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

open TruthMines.Core.Complexity.Threshold

variable {n : ℕ}

public theorem toggle_toggle (t r : Label n) : toggle t (toggle t r) = r := by
  funext i
  simp [toggle]

public theorem toggle_inj (t : Label n) : Function.Injective (toggle t) :=
  Function.Involutive.injective (toggle_toggle t)

public theorem toggle_sum (t : Label n) (f : Label n → ℝ) :
    ∑ r, f (toggle t r) = ∑ r, f r :=
  Equiv.sum_comp (Function.Involutive.toPerm _ (toggle_toggle t)) f

public theorem bit_toggle (s t r : Label n) : bit s (toggle t r) = bit s t * bit s r := by
  unfold bit ipSign
  push_cast
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases ha : s i <;> cases hb : t i <;> cases hc : r i <;> norm_num [toggle, ha, hb, hc]

public theorem sign_toggle (s t r : Label n) (d : Bool) :
    signZ s (toggle t r) d = bit s t * signZ s r d := by
  simp only [signZ, bit_toggle, mul_assoc]

public theorem sign_cases (s r : Label n) (d : Bool) :
    signZ s r d = 1 ∨ signZ s r d = -1 := by
  rcases bit_cases s r with h|h <;> cases d <;> norm_num [signZ, h]

public theorem sign_tag (s r : Label n) : signZ s r (tag s r) = 1 := by
  rcases bit_cases s r with h|h <;> norm_num [signZ, tag, h]

public theorem even_count (n : ℕ) :
    (∑ s : Label n, ∑ t : Label n, if bit s t = 1 then (1:ℝ) else 0) =
      (((2:ℝ)^n)^2 + 2^n)/2 := by
  let z : Label n := fun _ => false
  have hz (t : Label n) : bit z t = 1 := by simp [bit, z, ipSign]
  have hr (s : Label n) : ∑ t, bit s t = if s = z then 2^n else 0 := by
    simpa only [hz, mul_one] using rows s z
  have hv (s t : Label n) :
      (if bit s t = 1 then (1:ℝ) else 0) = (1 + bit s t) / 2 := by
    rcases bit_cases s t with h | h <;> norm_num [h]
  simp only [hv, ← sum_div, sum_add_distrib, hr]
  simp [sq]

public theorem wire_card (n : ℕ) : Fintype.card (Wire n) = 2^n * 4 := by
  simp [Wire]

end
end TruthMines.Results.JointParityBarrier
