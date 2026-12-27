module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! A polynomial-size explicit family of deterministic candidate schedules.
For a fixed number of output bits, all linear maps over the binary field
can be enumerated using only logarithmically many input-index bits. The
collision identities below are enough for both balancing potentials. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators
open Finset

/-- A binary row evaluated on a binary index. -/
def binaryDot {d : ℕ} (row x : Fin d → ZMod 2) : ZMod 2 :=
  ∑ i, row i * x i

private lemma binaryDot_add_left {d : ℕ} (u v x : Fin d → ZMod 2) :
    binaryDot (u + v) x = binaryDot u x + binaryDot v x := by
  simp [binaryDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma binaryDot_basis {d : ℕ} (i : Fin d) (x : Fin d → ZMod 2) :
    binaryDot (Function.update 0 i 1) x = x i := by
  classical
  unfold binaryDot
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [Function.update_of_ne hji]
  · simp

/-- Sum of the row-collision indicator over every binary row. -/
theorem binaryRowCollision_count {d : ℕ} (x y : Fin d → ZMod 2) (hxy : x ≠ y) :
    (∑ row : Fin d → ZMod 2, (if binaryDot row x = binaryDot row y then 1 else 0) : ℚ) =
      (2 : ℚ) ^ d / 2 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! hn
    exact hxy (funext hn)
  let e : Fin d → ZMod 2 := Function.update 0 i 1
  let f : (Fin d → ZMod 2) → ℚ := fun row =>
    if binaryDot row x = binaryDot row y then 1 else 0
  have hswap (row : Fin d → ZMod 2) : f (row + e) = 1 - f row := by
    have hx := binaryDot_basis i x
    have hy := binaryDot_basis i y
    simp only [f, binaryDot_add_left, e, hx, hy]
    generalize h1 : binaryDot row x = u
    generalize h2 : binaryDot row y = v
    generalize h3 : x i = a at hi ⊢
    generalize h4 : y i = b at hi ⊢
    have hz (z : ZMod 2) : z = 0 ∨ z = 1 := by
      have hlt := z.val_lt
      have hh : z.val = 0 ∨ z.val = 1 := by omega
      exact hh.imp (ZMod.val_eq_zero z).mp ((ZMod.val_eq_one (by decide) z).mp)
    have htwo : (1 : ZMod 2) + 1 = 0 := rfl
    rcases hz u with rfl | rfl <;> rcases hz v with rfl | rfl <;>
      rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl <;>
      simp_all
  have heq : ∑ row : Fin d → ZMod 2, f (row + e) = ∑ row, f row := by
    exact Equiv.sum_comp (Equiv.addRight e) f
  simp_rw [hswap] at heq
  rw [Finset.sum_sub_distrib] at heq
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at heq
  change ∑ row, f row = _
  linarith

/-- All rows of a candidate schedule for one family of indices. -/
abbrev BinaryScheduleSeed (Q s d : ℕ) := Fin Q → Fin s → Fin d → ZMod 2

/-- Array of actual group labels, each consisting of s bits. -/
def binarySchedule {Q s d : ℕ} (seed : BinaryScheduleSeed Q s d)
    (x : Fin d → ZMod 2) : Fin Q → Fin s → ZMod 2 :=
  fun t j => binaryDot (seed t j) x

private lemma rowProduct_collision {d s : ℕ} (x y : Fin d → ZMod 2) (hxy : x ≠ y) :
    (∑ seed : Fin s → Fin d → ZMod 2,
      (if (fun j => binaryDot (seed j) x) = (fun j => binaryDot (seed j) y) then 1 else 0) : ℚ) =
      ((2 : ℚ) ^ d / 2) ^ s := by
  classical
  have h (seed : Fin s → Fin d → ZMod 2) :
      (if (fun j => binaryDot (seed j) x) = (fun j => binaryDot (seed j) y) then (1 : ℚ) else 0) =
        ∏ j, (if binaryDot (seed j) x = binaryDot (seed j) y then 1 else 0) := by
    rw [Finset.prod_boole]
    simp [funext_iff]
  simp_rw [h]
  rw [← Fintype.prod_sum (κ := fun _ : Fin s => Fin d → ZMod 2)
    (fun _ row => if binaryDot row x = binaryDot row y then (1 : ℚ) else 0)]
  simp only [binaryRowCollision_count x y hxy, Finset.prod_const, card_univ, Fintype.card_fin]

/-- Exact collision count over all seed matrices on every node. -/
theorem binarySchedule_collision_count {Q s d : ℕ} (x y : Fin d → ZMod 2) (hxy : x ≠ y) :
    (∑ seed : BinaryScheduleSeed Q s d,
      (if binarySchedule seed x = binarySchedule seed y then 1 else 0) : ℚ) =
      (((2 : ℚ) ^ d / 2) ^ s) ^ Q := by
  classical
  have h (seed : BinaryScheduleSeed Q s d) :
      (if binarySchedule seed x = binarySchedule seed y then (1 : ℚ) else 0) =
        ∏ t, (if binarySchedule seed x t = binarySchedule seed y t then 1 else 0) := by
    rw [Finset.prod_boole]
    simp [funext_iff]
  rw [Finset.sum_congr rfl (fun seed _ => h seed)]
  unfold binarySchedule
  rw [← Fintype.prod_sum (κ := fun _ : Fin Q => Fin s → Fin d → ZMod 2)
    (fun _ seed => if (fun j => binaryDot (seed j) x) =
      (fun j => binaryDot (seed j) y) then (1 : ℚ) else 0)]
  simp only [rowProduct_collision x y hxy, Finset.prod_const, card_univ, Fintype.card_fin]

/-- Collision at one specified node, with every other node unrestricted. -/
theorem binarySchedule_node_collision_count {Q s d : ℕ} (t : Fin Q)
    (x y : Fin d → ZMod 2) (hxy : x ≠ y) :
    (∑ seed : BinaryScheduleSeed Q s d,
      (if binarySchedule seed x t = binarySchedule seed y t then 1 else 0) : ℚ) =
      ((2 : ℚ) ^ d / 2) ^ s * (((2 : ℚ) ^ d) ^ s) ^ (Q - 1) := by
  classical
  have h (seed : BinaryScheduleSeed Q s d) :
      (if binarySchedule seed x t = binarySchedule seed y t then (1 : ℚ) else 0) =
        ∏ k, (if k = t then
          if binarySchedule seed x k = binarySchedule seed y k then 1 else 0 else 1) := by
    rw [Finset.prod_eq_single t]
    · simp
    · intro b hb hbt
      simp [hbt]
    · simp
  rw [Finset.sum_congr rfl (fun seed _ => h seed)]
  unfold binarySchedule
  rw [← Fintype.prod_sum (κ := fun _ : Fin Q => Fin s → Fin d → ZMod 2)
    (fun k seed => if k = t then
      if (fun j => binaryDot (seed j) x) =
        (fun j => binaryDot (seed j) y) then (1 : ℚ) else 0 else 1)]
  rw [← Finset.mul_prod_erase _ _ (mem_univ t)]
  simp only [↓reduceIte, rowProduct_collision x y hxy]
  congr 1
  calc
    _ = ∏ k ∈ (univ : Finset (Fin Q)).erase t, ((2 : ℚ) ^ d) ^ s := by
      apply Finset.prod_congr rfl
      intro k hk
      simp [Finset.ne_of_mem_erase hk, ZMod.card]
    _ = _ := by simp

/-- The exact number of candidate seed matrices. -/
theorem binaryScheduleSeed_card (Q s d : ℕ) :
    Fintype.card (BinaryScheduleSeed Q s d) = (2 ^ d) ^ (s * Q) := by
  simp [BinaryScheduleSeed, ZMod.card, pow_mul]

/-- Consequently, if a binary index uses logarithmically many bits, the
number of candidates is polynomial in the number of indices, for fixed
s and Q. -/
theorem binaryScheduleSeed_card_le (Q s d N : ℕ) (hd : 2 ^ d ≤ 2 * (N + 1)) :
    Fintype.card (BinaryScheduleSeed Q s d) ≤ (2 * (N + 1)) ^ (s * Q) := by
  rw [binaryScheduleSeed_card]
  exact Nat.pow_le_pow_left hd _

end TruthMines.Core.Complexity.SubexponentialSAT
