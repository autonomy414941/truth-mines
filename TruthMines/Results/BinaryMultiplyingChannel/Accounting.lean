module

public import TruthMines.Results.BinaryMultiplyingChannel.Statement
public import TruthMines.Results.BinaryMultiplyingChannel.Partition

/-!
# Accounting for a partition

Use unnormalized credit, so independent branches add. Passing to the
fibres of a flag subtracts exactly the two conditional informations from
the direct compression bill. What remains to charge is the actual cost of
making the flag known to both terminals.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage

variable {Ω J X Y : Type} [Fintype Ω]


theorem mass_pos (Ω : Type) [Fintype Ω] [Nonempty Ω] : 0 < mass Ω :=
  Nat.cast_pos.mpr Fintype.card_pos

theorem mass_avg (f : Ω → ℝ) : mass Ω * avg f = ∑ w, f w := by
  cases isEmpty_or_nonempty Ω with
  | inl h => simp [avg, mass]
  | inr h => exact mul_div_cancel₀ _ (mass_pos Ω).ne'

theorem mass_portion (P : Ω → Prop) : mass Ω * portion P = mass {w // P w} := by
  rw [portion, mass_avg, mass, Fintype.card_subtype, ← sum_boole]
  apply sum_congr rfl
  intro w _
  by_cases h : P w <;> simp [h]

theorem count_piece (f : Ω → J) (j : J) (x : Ω → X) (a : X) :
    count (piece f j x) a = count (both f x) (j, a) := by
  have hh := sum_subtype (p := fun w ↦ f w = j) (F := inferInstance)
    ({w | f w = j} : Finset Ω) (by simp) (fun w ↦ if x w = a then 1 else (0 : ℕ))
  simp only [sum_boole, filter_filter, Nat.cast_id] at hh
  unfold count
  refine hh.symm.trans ?_
  congr 1
  ext w
  simp [both]

def total (x : Ω → X) (y : Ω → Y) : ℝ := mass Ω * credit x y

def info (f : Ω → J) (x : Ω → X) : ℝ := ∑ w, surprise f x w

theorem total_swap (x : Ω → X) (y : Ω → Y) : total x y = total y x := by
  rw [total, total, credit_swap]

theorem total_eq (x : Ω → X) (y : Ω → Y) :
    total x y = price * ((∑ w, logCount x w) + ∑ w, logCount y w) - mass Ω * cost x y := by
  rw [total, credit, mul_sub, mul_left_comm, mul_add, mass_avg, mass_avg]

theorem sum_logCount [Fintype J] (f : Ω → J) (x : Ω → X) :
    (∑ j, ∑ w, logCount (piece f j x) w) = (∑ w, logCount x w) - info f x := by
  have he (j : J) (w : {w // f w = j}) :
      logCount (piece f j x) w = logCount (both f x) w.val := by
    rw [logCount, count_piece, logCount]
    simp [both, piece, branch, w.property]
  simp only [he, Fintype.sum_fiberwise f (logCount (both f x))]
  simp [info, surprise, sum_sub_distrib]

theorem total_congr_inst {α : Type} {s t : Fintype α} (x : α → X) (y : α → Y) :
    @total α X Y s x y = @total α X Y t x y := by rw [Subsingleton.elim s t]

variable [Fintype X] [Fintype Y]

theorem Joint.nonneg {x : Ω → X} {y : Ω → Y} (h : Joint x y) : 0 ≤ total x y := by
  cases isEmpty_or_nonempty Ω with
  | inl h => simp [total, mass]
  | inr hn => exact mul_nonneg (mass_pos Ω).le h.credit_nonneg

theorem Joint.split [Nonempty Ω] [Fintype J] {x : Ω → X} {y : Ω → Y} (h : Joint x y)
    (f : Ω → J) {r : ℝ} (hshare : Within (samples x y) (samples y x)
      (known f x y) (known f y x) r) :
    (∑ j, total (piece f j x) (piece f j y)) +
      price * (info f x + info f y) - mass Ω * r ≤ total x y := by
  have hc := mul_le_mul_of_nonneg_left (h.cost_split f hshare) (mass_pos Ω).le
  rw [mul_add, mul_sum] at hc
  simp only [← mul_assoc, mass_portion] at hc
  simp only [total_eq, sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_logCount]
  linarith

theorem Joint.split_dec [Nonempty Ω] [Fintype J] [DecidableEq J] {x : Ω → X} {y : Ω → Y} (h : Joint x y)
    (f : Ω → J) {r : ℝ} (hshare : Within (samples x y) (samples y x)
      (known f x y) (known f y x) r) :
    (∑ j, total (piece f j x) (piece f j y)) +
      price * (info f x + info f y) - mass Ω * r ≤ total x y := by
  refine le_trans ?_ (h.split f hshare)
  exact le_of_eq (congrArg (fun z ↦ z + price * (info f x + info f y) - mass Ω * r)
    (sum_congr rfl fun _ _ ↦ total_congr_inst _ _))

end TruthMines.BMC
