module

public import TruthMines.OddCosine.Omission
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Conditional suffix price budget and moment upper bound for all odd orders
-/

@[expose] public section

noncomputable section

namespace TruthMines.OddCosine

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum

def tilt (s : ℕ) : ℝ :=
  log (((s : ℝ) + 1) / ((s : ℝ) - 1))

theorem tilt_pos {s : ℕ} (hs : 2 ≤ s) : 0 < tilt s := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  unfold tilt
  apply log_pos
  rw [one_lt_div (by linarith)]
  linarith

theorem exp_neg_tilt {s : ℕ} (hs : 2 ≤ s) :
    exp (-tilt s) = ((s : ℝ) - 1) / ((s : ℝ) + 1) := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  unfold tilt
  rw [exp_neg, exp_log (div_pos (by linarith) (by linarith)), inv_div]

def SCos (s : ℕ) : ℝ :=
  log (LCos s) + betaCos s * tilt s

theorem SCos_pos {s : ℕ} (hs : 2 ≤ s) : 0 < SCos s :=
  add_pos (log_pos (one_lt_LCos (by omega))) (mul_pos (betaCos_pos hs) (tilt_pos hs))

def price (s : ℕ) (d x : Bool) (i : Count s) : ℝ :=
  kernel s (i.val + bit d x) * exp (-tilt s * (outer s i.val : ℝ))

theorem price_nonneg {s : ℕ} (hs : 1 ≤ s) (d x : Bool) (i : Count s) :
    0 ≤ price s d x i :=
  mul_nonneg (kernel_nonneg hs _) (exp_pos _).le

private theorem sum_three {α : Type*} [DecidableEq α] [Fintype α] (f : α → ℝ)
    (a₁ a₂ a₃ : α) (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hzero : ∀ x, x ≠ a₁ → x ≠ a₂ → x ≠ a₃ → f x = 0) :
    ∑ x : α, f x = f a₁ + f a₂ + f a₃ := by
  have hsub : ({a₁, a₂, a₃} : Finset α) ⊆ univ := subset_univ _
  rw [← sum_subset hsub (fun x _ hx ↦ by
    simp only [mem_insert, mem_singleton, not_or] at hx
    exact hzero x hx.1 hx.2.1 hx.2.2)]
  rw [sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]), sum_singleton, add_assoc]

theorem price_sum {s : ℕ} (hs : 2 ≤ s) (d x : Bool) :
    ∑ i : Count s, price s d x i = LCos s := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hden : ((s : ℝ) + 1) ≠ 0 := by linarith
  have hb : bit d x = 0 ∨ bit d x = 1 := by
    unfold bit; split_ifs <;> omega
  rcases hb with hb0 | hb1
  · let i1 : Count s := ⟨s - 1, by omega⟩
    let i2 : Count s := ⟨s, by omega⟩
    let i3 : Count s := ⟨s + 1, by omega⟩
    rw [sum_three (price s d x) i1 i2 i3
      (fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i3] at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp [i2, i3] at this; omega)]
    · have hp1 : price s d x i1 = rCos s := by
        unfold price
        rw [hb0, add_zero]
        have hk : kernel s (s - 1) = rCos s := by unfold kernel; split_ifs <;> first | rfl | omega
        have ho : outer s (s - 1) = 0 := by unfold outer; split_ifs <;> omega
        dsimp [i1]
        rw [hk, ho]
        simp
      have hp2 : price s d x i2 = 1 := by
        unfold price
        rw [hb0, add_zero]
        have hk : kernel s s = 1 := by unfold kernel; simp
        have ho : outer s s = 0 := by unfold outer; split_ifs <;> omega
        dsimp [i2]
        rw [hk, ho]
        simp
      have hp3 : price s d x i3 = rCos s * (((s : ℝ) - 1) / ((s : ℝ) + 1)) := by
        unfold price
        rw [hb0, add_zero]
        have hk : kernel s (s + 1) = rCos s := by unfold kernel; split_ifs <;> first | rfl | omega
        have ho : outer s (s + 1) = 1 := by unfold outer; split_ifs <;> omega
        dsimp [i3]
        rw [hk, ho, Nat.cast_one, mul_one, exp_neg_tilt hs]
      rw [hp1, hp2, hp3]
      unfold LCos
      field_simp [hden]
      ring
    · intro i h1 h2 h3
      have hv1 : i.val ≠ s - 1 := fun h ↦ h1 (Fin.ext h)
      have hv2 : i.val ≠ s := fun h ↦ h2 (Fin.ext h)
      have hv3 : i.val ≠ s + 1 := fun h ↦ h3 (Fin.ext h)
      unfold price
      rw [hb0, add_zero]
      have hk : kernel s i.val = 0 := by unfold kernel; split_ifs <;> first | rfl | omega
      rw [hk, zero_mul]
  · let j1 : Count s := ⟨s - 2, by omega⟩
    let j2 : Count s := ⟨s - 1, by omega⟩
    let j3 : Count s := ⟨s, by omega⟩
    rw [sum_three (price s d x) j1 j2 j3
      (fun h ↦ by have := congrArg Fin.val h; dsimp [j1, j2] at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp [j1, j3] at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp [j2, j3] at this; omega)]
    · have hp1 : price s d x j1 = rCos s * (((s : ℝ) - 1) / ((s : ℝ) + 1)) := by
        unfold price
        rw [hb1]
        have hk : kernel s (s - 2 + 1) = rCos s := by
          unfold kernel; split_ifs <;> first | rfl | omega
        have ho : outer s (s - 2) = 1 := by unfold outer; split_ifs <;> omega
        dsimp [j1]
        rw [hk, ho, Nat.cast_one, mul_one, exp_neg_tilt hs]
      have hp2 : price s d x j2 = 1 := by
        unfold price
        rw [hb1]
        have hk : kernel s (s - 1 + 1) = 1 := by
          unfold kernel; split_ifs <;> first | rfl | omega
        have ho : outer s (s - 1) = 0 := by unfold outer; split_ifs <;> omega
        dsimp [j2]
        rw [hk, ho]
        simp
      have hp3 : price s d x j3 = rCos s := by
        unfold price
        rw [hb1]
        have hk : kernel s (s + 1) = rCos s := by
          unfold kernel; split_ifs <;> first | rfl | omega
        have ho : outer s s = 0 := by unfold outer; split_ifs <;> omega
        dsimp [j3]
        rw [hk, ho]
        simp
      rw [hp1, hp2, hp3]
      unfold LCos
      field_simp [hden]
      ring
    · intro i h1 h2 h3
      have hv1 : i.val ≠ s - 2 := fun h ↦ h1 (Fin.ext h)
      have hv2 : i.val ≠ s - 1 := fun h ↦ h2 (Fin.ext h)
      have hv3 : i.val ≠ s := fun h ↦ h3 (Fin.ext h)
      unfold price
      rw [hb1]
      have hk : kernel s (i.val + 1) = 0 := by unfold kernel; split_ifs <;> first | rfl | omega
      rw [hk, zero_mul]

section UpperSection

variable {A : Type} {a b : ℕ}

def payment (s : ℕ) (j : Slots s) (x : Word b) (y : Fin b → Count s) : ℝ :=
  ∏ k : Fin b, price s j.1 (x k) (y k)

theorem payment_sum {s : ℕ} (hs : 2 ≤ s) (j : Slots s) (x : Word b) :
    ∑ y : Fin b → Count s, payment s j x y = LCos s ^ b := by
  unfold payment
  rw [← Fintype.prod_sum (fun k ↦ price s j.1 (x k))]
  simp only [price_sum hs, prod_const, card_univ, Fintype.card_fin]

theorem payment_eq (s : ℕ) (j : Slots s) (g : A → Word b) (u : Tuple s A) :
    payment s j (g (u j)) (digit j g u) =
      value s g u * exp (-tilt s * countOuter s (digit j g u)) := by
  unfold payment price value countOuter
  rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
  simp_rw [kernel_eq j]

def weightLine (s : ℕ) (j : Slots s) (g : A → Word b) (u : Tuple s A) : ℝ :=
  (1 + tilt s * ((b : ℝ) * betaCos s - countOuter s (digit j g u))) * value s g u

theorem weight_payment {s : ℕ} (hs : 1 ≤ s) (j : Slots s) (g : A → Word b) (u : Tuple s A) :
    weightLine s j g u ≤
      exp ((b : ℝ) * betaCos s * tilt s) * payment s j (g (u j)) (digit j g u) := by
  rw [weightLine, payment_eq, mul_left_comm (exp _), ← exp_add,
    mul_comm _ (value s g u), add_comm 1]
  apply mul_le_mul_of_nonneg_left _ (value_nonneg hs g u)
  convert add_one_le_exp (tilt s * ((b : ℝ) * betaCos s - countOuter s (digit j g u))) using 2
  ring

def penalty (s b : ℕ) : ℝ :=
  1 + tilt s * ((b : ℝ) * betaCos s)

theorem penalty_pos {s : ℕ} (hs : 2 ≤ s) (b : ℕ) : 0 < penalty s b := by
  have hb := betaCos_pos hs
  have ht := tilt_pos hs
  unfold penalty
  positivity

theorem weight_penalty {s : ℕ} (hs : 2 ≤ s) (j : Slots s) (g : A → Word b) (u : Tuple s A) :
    weightLine s j g u ≤ penalty s b * value s g u := by
  apply mul_le_mul_of_nonneg_right _ (value_nonneg (by omega) g u)
  have he : 0 ≤ countOuter s (digit j g u) := sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
  have ht := (tilt_pos hs).le
  unfold penalty
  nlinarith

variable [Fintype A]

theorem bill {s : ℕ} (hs : 2 ≤ s) (j : Slots s)
    {f : A → Word a} {g : A → Word b} (hc : Shared s f g) :
    ∑ u ∈ simple s f, weightLine s j g u ≤
      labels s * Fintype.card A * exp ((b : ℝ) * SCos s) := by
  refine (sum_le_sum (fun u _ ↦ weight_payment (by omega) j g u)).trans ?_
  rw [← mul_sum]
  have h := packing_for_item j hc (fun x z ↦ payment s j (g x) z)
    (fun _ _ ↦ prod_nonneg (fun _ _ ↦ price_nonneg (by omega) _ _ _))
  simp_rw [payment_sum hs, sum_const, card_univ, nsmul_eq_mul] at h
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
  rw [SCos, mul_add, exp_add, exp_nat_mul, exp_log (LCos_pos (by omega)),
    mul_assoc (b : ℝ) (betaCos s)]
  ring

theorem charge {s : ℕ} (hs : 2 ≤ s)
    {f : A → Word a} {g : A → Word b} (hc : Shared s f g) :
    Q s f g ≤ labels s * Fintype.card A * exp ((b : ℝ) * SCos s) +
      penalty s b * ∑ u ∈ bad s f, value s g u := by
  obtain ⟨j, hj⟩ := omission hs f g
  have he : Q s f g ≤ ∑ u ∈ hits s f, weightLine s j g u := by
    have hh := mul_le_mul_of_nonneg_left hj (tilt_pos hs).le
    unfold weightLine
    simp only [add_mul, one_mul, mul_assoc (tilt s), sub_mul, sum_add_distrib, ← mul_sum,
      sum_sub_distrib]
    unfold Q at *
    linarith
  have hb : ∑ u ∈ bad s f, weightLine s j g u ≤ penalty s b * ∑ u ∈ bad s f, value s g u := by
    rw [mul_sum]
    exact sum_le_sum (fun u _ ↦ weight_penalty hs j g u)
  have hh := add_le_add (bill hs j hc) hb
  rw [simple, bad, sum_filter_add_sum_filter_not] at hh
  exact he.trans hh

theorem upper_Q {s : ℕ} (hs : 2 ≤ s)
    {f : A → Word a} {g : A → Word b} (hc : Shared s f g) :
    Q s f g ≤ 2 * labels s * Fintype.card A * exp ((b : ℝ) * SCos s) +
      (2 * penalty s b * ((2 * s : ℕ) : ℝ) ^ 2 * Fintype.card A) ^ s := by
  have hb := repeated_Q (by omega : 1 ≤ s) f g
    (mul_pos (by norm_num : (0 : ℝ) < 2) (penalty_pos hs b)).le
  linarith [charge hs hc]

end UpperSection

end TruthMines.OddCosine
