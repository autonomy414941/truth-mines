module

public import TruthMines.Core.Combinatorics.Pentagon
public import TruthMines.Results.StrictCircle.Witness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Count pairs with weight z for each additional confusable
coordinate. At z = 0 this is the ordinary close-pair law. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Core.Combinatorics.Pentagon
namespace TruthMines.Results.StrictCircle

variable {n : ℕ}

def weight (z : ℝ) (a b : Site) (u v : ℝ) : ℝ :=
  flag (Close a b) + z * flag (Miss a b u v)

theorem weight_nonneg {z : ℝ} (hz : 0 ≤ z) (a b : Site) (u v : ℝ) : 0 ≤ weight z a b u v :=
  add_nonneg (flag_nonneg _) (mul_nonneg hz (flag_nonneg _))

def totalPairs (h : Vec n → Vec n → ℝ) := (∑ x, ∑ y, h x y) / 15^n

theorem totalPairs_nonneg {h : Vec n → Vec n → ℝ} (hh : ∀ x y, 0 ≤ h x y) : 0 ≤ totalPairs h :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hh _ _) (by positivity)

theorem totalPairs_le {h k : Vec n → Vec n → ℝ} (hh : ∀ x y, h x y ≤ k x y) :
    totalPairs h ≤ totalPairs k :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => sum_le_sum fun _ _ => hh _ _) (by positivity)

theorem totalPairs_sum {I : Type} [Fintype I] (h : I → Vec n → Vec n → ℝ) :
    totalPairs (fun x y => ∑ i, h i x y) = ∑ i, totalPairs (h i) := by
  unfold totalPairs
  simp_rw [sum_comm (f := fun y i => h i _ y)]
  rw [sum_comm,sum_div]

theorem totalPairs_ins (h : Vec (n+1) → Vec (n+1) → ℝ) (i : Fin (n+1)) :
    totalPairs h =
      (∑ a, ∑ b, totalPairs fun x y => h (ins i a x) (ins i b y)) / 15 := by
  have e (k : Vec (n+1) → ℝ) :
      ∑ x, k x = ∑ a, ∑ x, k (ins i a x) := by
    rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Site) i) k,Fintype.sum_prod_type]
    rfl
  unfold totalPairs
  rw [e (fun x => ∑ y, h x y)]
  simp_rw [e (h _)]
  rw [pow_succ,div_mul_eq_div_div]
  simp only [← sum_div]
  congr 2
  exact sum_congr rfl fun _ _ => sum_comm

def term (s t : Finset (Vec n)) (f g : Scores n) (z : ℝ) (x y : Vec n) :=
  event s t x y * ∏ i, weight z (x i) (y i) (f x i) (g y i)

def pairsAt (s t : Finset (Vec n)) (f g : Scores n) (z : ℝ) :=
  totalPairs (term s t f g z)

def trim (f : Scores (n+1)) (i : Fin (n+1)) (a : Site) : Scores n :=
  fun x j => f (ins i a x) (i.succAbove j)

theorem pairs_zero (s t : Finset (Vec n)) (f g : Scores n) : pairsAt s t f g 0 = joint s t := by
  induction n with
  | zero =>
    rw [joint,law_zero,pairsAt,totalPairs]
    simp [term,event]
    congr 2
  | succ n ih =>
    rw [joint_ins s t 0,walk_sum,pairsAt,totalPairs_ins _ 0]
    congr 1
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    rw [← ih _ _ (trim f 0 a) (trim g 0 b)]
    by_cases h : Close a b
    · rw [ite_eq_left h,pairsAt]
      congr 1
      funext x y
      unfold term
      rw [Fin.prod_univ_succAbove _ 0]
      simp only [ins_at,ins_off]
      simp [event,bit_slice,weight,trim,flag,h]
    · rw [ite_eq_right h]
      have e (x y : Vec n) : term s t f g 0 (ins 0 a x) (ins 0 b y) = 0 := by
        unfold term
        rw [Fin.prod_univ_succAbove _ 0]
        simp [weight,flag,h]
      simp [totalPairs,e]

theorem ordinary_le (s t : Finset (Vec n)) (f g : Scores n) {z : ℝ} (hz : 0 ≤ z) :
    joint s t ≤ pairsAt s t f g z := by
  rw [← pairs_zero s t f g]
  apply totalPairs_le
  intro x y
  apply mul_le_mul_of_nonneg_left _ (event_nonneg _ _ _ _)
  apply prod_le_prod₀ (fun j _ => weight_nonneg le_rfl _ _ _ _)
  intro j _
  unfold weight
  rw [zero_mul,add_zero]
  exact le_add_of_nonneg_right (mul_nonneg hz (flag_nonneg _))

end TruthMines.Results.StrictCircle
