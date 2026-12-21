module

public import TruthMines.ModularSwitch.Defs
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# A multiplicative filtration for the two characteristic arguments
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularSwitch

open Finset

variable {Ω K ι : Type} [Field K]

/-- Polynomial degree and the length of a sum of frequencies will
both be used with these elementary rules. -/
structure Filtration (Ω K : Type) [Field K] where
  mem : ℕ → (Ω → K) → Prop
  constant : ∀ a, mem 0 (fun _ => a)
  mono : ∀ {d e f}, d ≤ e → mem d f → mem e f
  add : ∀ {d f g}, mem d f → mem d g → mem d (fun x => f x + g x)
  mul : ∀ {d e f g}, mem d f → mem e g → mem (d+e) (fun x => f x * g x)

namespace Filtration

variable (V : Filtration Ω K) {d : ℕ}

theorem const (d : ℕ) (a : K) : V.mem d (fun _ => a) :=
  V.mono (Nat.zero_le d) (V.constant a)

theorem scale {f : Ω → K} (a : K) (hf : V.mem d f) :
    V.mem d (fun x => a * f x) := by
  simpa only [zero_add] using V.mul (V.constant a) hf

theorem sum {s : Finset ι} {F : ι → Ω → K}
    (h : ∀ i ∈ s, V.mem d (F i)) : V.mem d (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using V.const d 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact V.add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem product {s : Finset ι} {F : ι → Ω → K}
    (h : ∀ i ∈ s, V.mem d (F i)) : V.mem (d*s.card) (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using V.constant 1
  | @insert i s hi ih =>
    simp only [prod_insert hi, card_insert_of_notMem hi, Nat.mul_succ, Nat.add_comm (d*s.card)]
    exact V.mul (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

/-- The coefficient of order k of a product of binomials uses at most
k nonconstant factors. This form also handles repeated wires. -/
theorem choose_sum {w : ι → Ω → ℕ} {s : Finset ι}
    (hw : ∀ i ∈ s, ∀ g : ℕ → K, V.mem d (fun x => g (w i x))) (k : ℕ) :
    V.mem (k*d) (fun x => (((∑ i ∈ s, w i x).choose k : ℕ) : K)) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [sum_empty]
    exact V.const _ _
  | @insert i s hi ih =>
    simp only [sum_insert hi, Nat.add_choose_eq, Nat.cast_sum, Nat.cast_mul]
    apply V.sum
    rintro ⟨a,b⟩ hab
    have hab' : a + b = k := mem_antidiagonal.mp hab
    have ha : V.mem (a*d) (fun x => ((w i x).choose a : K)) := by
      by_cases h : a = 0
      · simp only [h, Nat.choose_zero_right, Nat.cast_one]
        exact V.const _ _
      · exact V.mono (Nat.le_mul_of_pos_left _ (by omega))
          (hw i (mem_insert_self _ _) (fun u => (u.choose a : K)))
    have hb := ih (fun j hj => hw j (mem_insert_of_mem hj)) b
    simpa only [← add_mul, hab'] using V.mul ha hb

end Filtration


end TruthMines.ModularSwitch
