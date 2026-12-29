module

public import TruthMines.Results.MultiplicativeComplexity.Statement
import TruthMines.Results.MultiplicativeComplexity.CircuitEval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Upper Bounds: `MC(Qmap) ≤ 6` and `qMC(Qmap) ≤ 7`

Explicit six-gate unrestricted XOR–AND circuit and explicit seven-gate quadratic XOR–AND circuit
computing Obuchi's map `Qmap : 𝔽₂⁶ → 𝔽₂⁵`.
-/

namespace TruthMines.Results.MultiplicativeComplexity

/-- Build an affine form on `Fin 6` from variable and gate bit masks (with zero constant). -/
private def aff6 {g : ℕ} (vMask gMask : ℕ) : Affine (Fin 6) g where
  const := 0
  lin i := bitF vMask i.val
  gat j := bitF gMask j.val

private theorem f_sq (a : F) : a ^ 2 = a := by rw [sq, F_mul_self]
private theorem f_three : (3 : F) = 1 := by decide
private theorem f_four : (4 : F) = 0 := by decide

private theorem mul_diff (a b u v : F) :
    a * b + (a + u) * (b + v) = a * v + b * u + u * v := by
  ring_nf
  simp [F_two_eq_zero]

/-- Helper to evaluate the input-linear part of `aff6` quickly without unfolding `Nat.testBit`. -/
private theorem sum_lin_aff6 {g : ℕ} (v gM : ℕ) (x : Fin 6 → F) :
    (aff6 (g := g) v gM).const + ∑ i : Fin 6, (aff6 (g := g) v gM).lin i * x i =
      (if v.testBit 0 then x 0 else 0) + (if v.testBit 1 then x 1 else 0) +
      (if v.testBit 2 then x 2 else 0) + (if v.testBit 3 then x 3 else 0) +
      (if v.testBit 4 then x 4 else 0) + (if v.testBit 5 then x 5 else 0) := by
  simp only [aff6, zero_add, Fin.sum_univ_six, bitF]
  have h : ∀ (b : Bool) (y : F), (if b = true then (1 : F) else 0) * y = if b then y else 0 := by
    intro b y; cases b <;> simp
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 6) : ℕ) = 3 from rfl, show ((4 : Fin 6) : ℕ) = 4 from rfl, show ((5 : Fin 6) : ℕ) = 5 from rfl, h]

private theorem sum_gat_aff6 (v gM : ℕ) (vals : Fin 6 → F) :
    ∑ j : Fin 6, (aff6 (g := 6) v gM).gat j * vals j =
      (if gM.testBit 0 then vals 0 else 0) + (if gM.testBit 1 then vals 1 else 0) +
      (if gM.testBit 2 then vals 2 else 0) + (if gM.testBit 3 then vals 3 else 0) +
      (if gM.testBit 4 then vals 4 else 0) + (if gM.testBit 5 then vals 5 else 0) := by
  simp only [aff6, Fin.sum_univ_six, bitF]
  have h : ∀ (b : Bool) (y : F), (if b = true then (1 : F) else 0) * y = if b then y else 0 := by
    intro b y; cases b <;> simp
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 6) : ℕ) = 3 from rfl, show ((4 : Fin 6) : ℕ) = 4 from rfl, show ((5 : Fin 6) : ℕ) = 5 from rfl, h]

private theorem sum_gat_below_aff6 (v gM bound : ℕ) (vals : Fin 6 → F) :
    ∑ j : Fin 6, (if _ : j.val < bound then (aff6 (g := 6) v gM).gat j * vals j else 0) =
      (if 0 < bound ∧ gM.testBit 0 then vals 0 else 0) +
      (if 1 < bound ∧ gM.testBit 1 then vals 1 else 0) +
      (if 2 < bound ∧ gM.testBit 2 then vals 2 else 0) +
      (if 3 < bound ∧ gM.testBit 3 then vals 3 else 0) +
      (if 4 < bound ∧ gM.testBit 4 then vals 4 else 0) +
      (if 5 < bound ∧ gM.testBit 5 then vals 5 else 0) := by
  have hterm : ∀ (j : Fin 6),
      (if _ : j.val < bound then (aff6 (g := 6) v gM).gat j * vals j else 0) =
        if j.val < bound ∧ gM.testBit j.val then vals j else 0 := by
    intro j; simp only [aff6, bitF]
    by_cases hp : j.val < bound <;> cases hb : gM.testBit j.val <;> simp [hp]
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 6) : ℕ) = 3 from rfl, show ((4 : Fin 6) : ℕ) = 4 from rfl,
    show ((5 : Fin 6) : ℕ) = 5 from rfl]

/-- The 6-gate unrestricted circuit computing `Qmap` (Obuchi 2026). -/
private def circuit6 : Circuit (Fin 6) (Fin 5) where
  size := 6
  left := fun r => match r.val with
    | 0 => aff6 14 0 | 1 => aff6 9 0 | 2 => aff6 11 0
    | 3 => aff6 22 3 | 4 => aff6 28 3 | _ => aff6 30 3
  right := fun r => match r.val with
    | 0 => aff6 15 0 | 1 => aff6 12 0 | 2 => aff6 13 0
    | 3 => aff6 35 4 | 4 => aff6 46 4 | _ => aff6 40 4
  out := fun o => match o.val with
    | 0 => aff6 14 1 | 1 => aff6 8 2 | 2 => aff6 9 4
    | 3 => aff6 11 28 | _ => aff6 15 47

private def g6 (x : Fin 6 → F) (r : Fin 6) : F :=
  circuit6.gateVal x ⟨r.val, r.isLt⟩

private theorem g6_eq (x : Fin 6 → F) (r : Fin 6) :
    g6 x r =
      ((circuit6.left ⟨r.val, r.isLt⟩).const + ∑ i, (circuit6.left ⟨r.val, r.isLt⟩).lin i * x i +
        ∑ j : Fin 6, (if _ : j.val < r.val then (circuit6.left ⟨r.val, r.isLt⟩).gat j * g6 x j else 0)) *
      ((circuit6.right ⟨r.val, r.isLt⟩).const + ∑ i, (circuit6.right ⟨r.val, r.isLt⟩).lin i * x i +
        ∑ j : Fin 6, (if _ : j.val < r.val then (circuit6.right ⟨r.val, r.isLt⟩).gat j * g6 x j else 0)) := by
  unfold g6
  exact circuit6.gateVal_unfold x ⟨r.val, r.isLt⟩

private theorem g6_0 (x : Fin 6 → F) :
    g6 x 0 = (x 1 + x 2 + x 3) * (x 0 + x 1 + x 2 + x 3) := by
  rw [g6_eq x 0]
  change ((aff6 (g := 6) 14 0).const + ∑ i, (aff6 (g := 6) 14 0).lin i * x i +
    ∑ j : Fin 6, (if _ : j.val < 0 then (aff6 (g := 6) 14 0).gat j * g6 x j else 0)) *
    ((aff6 (g := 6) 15 0).const + ∑ i, (aff6 (g := 6) 15 0).lin i * x i +
    ∑ j : Fin 6, (if _ : j.val < 0 then (aff6 (g := 6) 15 0).gat j * g6 x j else 0)) = _
  rw [sum_lin_aff6, sum_lin_aff6, sum_gat_below_aff6, sum_gat_below_aff6]
  simp only [Nat.testBit_eq_decide_div_mod_eq]; norm_num

private theorem g6_1 (x : Fin 6 → F) :
    g6 x 1 = (x 0 + x 3) * (x 2 + x 3) := by
  rw [g6_eq x 1]
  change ((aff6 (g := 6) 9 0).const + ∑ i, (aff6 (g := 6) 9 0).lin i * x i +
    ∑ j : Fin 6, (if _ : j.val < 1 then (aff6 (g := 6) 9 0).gat j * g6 x j else 0)) *
    ((aff6 (g := 6) 12 0).const + ∑ i, (aff6 (g := 6) 12 0).lin i * x i +
    ∑ j : Fin 6, (if _ : j.val < 1 then (aff6 (g := 6) 12 0).gat j * g6 x j else 0)) = _
  rw [sum_lin_aff6, sum_lin_aff6, sum_gat_below_aff6, sum_gat_below_aff6]
  simp only [Nat.testBit_eq_decide_div_mod_eq]; norm_num

private theorem g6_2 (x : Fin 6 → F) :
    g6 x 2 = (x 0 + x 1 + x 3) * (x 0 + x 2 + x 3) := by
  rw [g6_eq x 2]
  change ((aff6 (g := 6) 11 0).const + ∑ i, (aff6 (g := 6) 11 0).lin i * x i +
    ∑ j : Fin 6, (if _ : j.val < 2 then (aff6 (g := 6) 11 0).gat j * g6 x j else 0)) *
    ((aff6 (g := 6) 13 0).const + ∑ i, (aff6 (g := 6) 13 0).lin i * x i +
    ∑ j : Fin 6, (if _ : j.val < 2 then (aff6 (g := 6) 13 0).gat j * g6 x j else 0)) = _
  rw [sum_lin_aff6, sum_lin_aff6, sum_gat_below_aff6, sum_gat_below_aff6]
  simp only [Nat.testBit_eq_decide_div_mod_eq]; norm_num

private theorem g6_0_simp (x : Fin 6 → F) :
    g6 x 0 = x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 + x 2 + x 3 := by
  rw [g6_0]; ring_nf; simp [f_sq, F_two_eq_zero]; ring

private theorem g6_1_simp (x : Fin 6 → F) :
    g6 x 1 = x 0 * x 2 + x 0 * x 3 + x 2 * x 3 + x 3 := by
  rw [g6_1]; ring_nf; simp only [f_sq]; ring

private theorem g6_2_simp (x : Fin 6 → F) :
    g6 x 2 = x 0 * x 1 + x 0 * x 2 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 + x 0 + x 3 := by
  rw [g6_2]; ring_nf; simp [f_sq, F_two_eq_zero]; ring

private theorem a_eq (x : Fin 6 → F) :
    x 1 + x 2 + x 4 + g6 x 0 + g6 x 1 = x 0 * x 1 + x 2 * x 3 + x 4 := by
  rw [g6_0_simp, g6_1_simp]; ring_nf; simp [F_two_eq_zero]

private theorem b_eq (x : Fin 6 → F) :
    x 0 + x 1 + x 5 + g6 x 2 =
      x 0 * x 1 + x 0 * x 2 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 + x 1 + x 3 + x 5 := by
  rw [g6_2_simp]; ring_nf; simp [F_two_eq_zero]

private theorem g6_3 (x : Fin 6 → F) :
    g6 x 3 = (x 0 * x 1 + x 2 * x 3 + x 4) *
      (x 0 * x 1 + x 0 * x 2 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 + x 1 + x 3 + x 5) := by
  rw [g6_eq x 3]
  change ((aff6 (g := 6) 22 3).const + ∑ i, (aff6 (g := 6) 22 3).lin i * x i +
    ∑ j : Fin 6, (if _ : j.val < 3 then (aff6 (g := 6) 22 3).gat j * g6 x j else 0)) *
    ((aff6 (g := 6) 35 4).const + ∑ i, (aff6 (g := 6) 35 4).lin i * x i +
    ∑ j : Fin 6, (if _ : j.val < 3 then (aff6 (g := 6) 35 4).gat j * g6 x j else 0)) = _
  rw [sum_lin_aff6, sum_lin_aff6, sum_gat_below_aff6, sum_gat_below_aff6]
  simp only [Nat.testBit_eq_decide_div_mod_eq]; norm_num
  rw [show x 1 + x 2 + x 4 + (g6 x 0 + g6 x 1) = x 1 + x 2 + x 4 + g6 x 0 + g6 x 1 by ring,
      a_eq, b_eq]

private theorem g6_4 (x : Fin 6 → F) :
    g6 x 4 = (x 0 * x 1 + x 2 * x 3 + x 4 + x 1 + x 3) *
      (x 0 * x 1 + x 0 * x 2 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 + x 1 + x 3 + x 5 +
        x 0 + x 2 + x 3) := by
  rw [g6_eq x 4]
  change ((aff6 (g := 6) 28 3).const + ∑ i, (aff6 (g := 6) 28 3).lin i * x i +
    ∑ j : Fin 6, (if _ : j.val < 4 then (aff6 (g := 6) 28 3).gat j * g6 x j else 0)) *
    ((aff6 (g := 6) 46 4).const + ∑ i, (aff6 (g := 6) 46 4).lin i * x i +
    ∑ j : Fin 6, (if _ : j.val < 4 then (aff6 (g := 6) 46 4).gat j * g6 x j else 0)) = _
  rw [sum_lin_aff6, sum_lin_aff6, sum_gat_below_aff6, sum_gat_below_aff6]
  simp only [Nat.testBit_eq_decide_div_mod_eq]; norm_num
  rw [show x 2 + x 3 + x 4 + (g6 x 0 + g6 x 1) = (x 1 + x 2 + x 4 + g6 x 0 + g6 x 1) + x 1 + x 3 by
        ring_nf; simp [F_two_eq_zero],
      show x 1 + x 2 + x 3 + x 5 + g6 x 2 = (x 0 + x 1 + x 5 + g6 x 2) + x 0 + x 2 + x 3 by
        ring_nf; simp [F_two_eq_zero],
      a_eq, b_eq]

private theorem g6_5 (x : Fin 6 → F) :
    g6 x 5 = (x 0 * x 1 + x 2 * x 3 + x 4 + x 3) *
      (x 0 * x 1 + x 0 * x 2 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 + x 1 + x 3 + x 5 +
        x 0 + x 1 + x 3) := by
  rw [g6_eq x 5]
  change ((aff6 (g := 6) 30 3).const + ∑ i, (aff6 (g := 6) 30 3).lin i * x i +
    ∑ j : Fin 6, (if _ : j.val < 5 then (aff6 (g := 6) 30 3).gat j * g6 x j else 0)) *
    ((aff6 (g := 6) 40 4).const + ∑ i, (aff6 (g := 6) 40 4).lin i * x i +
    ∑ j : Fin 6, (if _ : j.val < 5 then (aff6 (g := 6) 40 4).gat j * g6 x j else 0)) = _
  rw [sum_lin_aff6, sum_lin_aff6, sum_gat_below_aff6, sum_gat_below_aff6]
  simp only [Nat.testBit_eq_decide_div_mod_eq]; norm_num
  rw [show x 1 + x 2 + x 3 + x 4 + (g6 x 0 + g6 x 1) = (x 1 + x 2 + x 4 + g6 x 0 + g6 x 1) + x 3 by ring,
      show x 3 + x 5 + g6 x 2 = (x 0 + x 1 + x 5 + g6 x 2) + x 0 + x 1 + x 3 by
        ring_nf; simp [F_two_eq_zero],
      a_eq, b_eq]

private theorem circuit6_out_eq (x : Fin 6 → F) (o : Fin 5) :
    circuit6.outVal x o =
      (circuit6.out o).const + ∑ i, (circuit6.out o).lin i * x i +
        ∑ j : Fin 6, (circuit6.out o).gat j * g6 x j :=
  circuit6.outVal_unfold x o

private theorem circuit6_computes : Computes circuit6 Qmap := by
  intro x o
  rw [circuit6_out_eq]
  fin_cases o
  · change (aff6 (g := 6) 14 1).const + ∑ i, (aff6 (g := 6) 14 1).lin i * x i +
      ∑ j : Fin 6, (aff6 (g := 6) 14 1).gat j * g6 x j = _
    rw [sum_lin_aff6, sum_gat_aff6]; simp only [Nat.testBit_eq_decide_div_mod_eq]; norm_num
    rw [g6_0_simp]; simp only [Qmap, Matrix.cons_val]
    ring_nf; simp [F_two_eq_zero]
  · change (aff6 (g := 6) 8 2).const + ∑ i, (aff6 (g := 6) 8 2).lin i * x i +
      ∑ j : Fin 6, (aff6 (g := 6) 8 2).gat j * g6 x j = _
    rw [sum_lin_aff6, sum_gat_aff6]; simp only [Nat.testBit_eq_decide_div_mod_eq]; norm_num
    rw [g6_1_simp]; simp only [Qmap, Matrix.cons_val]
    ring_nf; simp [F_two_eq_zero]
  · change (aff6 (g := 6) 9 4).const + ∑ i, (aff6 (g := 6) 9 4).lin i * x i +
      ∑ j : Fin 6, (aff6 (g := 6) 9 4).gat j * g6 x j = _
    rw [sum_lin_aff6, sum_gat_aff6]; simp only [Nat.testBit_eq_decide_div_mod_eq]; norm_num
    rw [g6_2_simp]; simp only [Qmap, Matrix.cons_val]
    ring_nf; simp [F_two_eq_zero]
  · change (aff6 (g := 6) 11 28).const + ∑ i, (aff6 (g := 6) 11 28).lin i * x i +
      ∑ j : Fin 6, (aff6 (g := 6) 11 28).gat j * g6 x j = _
    rw [sum_lin_aff6, sum_gat_aff6]; simp only [Nat.testBit_eq_decide_div_mod_eq]; norm_num
    have hpair : g6 x 3 + g6 x 4 =
        (x 0 * x 1 + x 2 * x 3 + x 4) * (x 0 + x 2 + x 3) +
        (x 0 * x 1 + x 0 * x 2 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 + x 1 + x 3 + x 5) * (x 1 + x 3) +
        (x 1 + x 3) * (x 0 + x 2 + x 3) := by
      rw [g6_3, g6_4,
        show x 0 * x 1 + x 2 * x 3 + x 4 + x 1 + x 3 = (x 0 * x 1 + x 2 * x 3 + x 4) + (x 1 + x 3) by ring,
        show x 0 * x 1 + x 0 * x 2 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 + x 1 + x 3 + x 5 + x 0 + x 2 + x 3 =
          (x 0 * x 1 + x 0 * x 2 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 + x 1 + x 3 + x 5) + (x 0 + x 2 + x 3) by ring]
      exact mul_diff _ _ _ _
    rw [show x 0 + x 1 + x 3 + (g6 x 2 + g6 x 3 + g6 x 4) =
          x 0 + x 1 + x 3 + g6 x 2 + (g6 x 3 + g6 x 4) by ring,
        hpair, g6_2_simp]
    simp only [Qmap, Matrix.cons_val]
    ring_nf
    simp only [f_sq, F_two_eq_zero, f_four, mul_zero, add_zero]
    ring_nf
    simp only [F_two_eq_zero, mul_zero, add_zero]
    ring
  · change (aff6 (g := 6) 15 47).const + ∑ i, (aff6 (g := 6) 15 47).lin i * x i +
      ∑ j : Fin 6, (aff6 (g := 6) 15 47).gat j * g6 x j = _
    rw [sum_lin_aff6, sum_gat_aff6]; simp only [Nat.testBit_eq_decide_div_mod_eq]; norm_num
    have hpair : g6 x 3 + g6 x 5 =
        (x 0 * x 1 + x 2 * x 3 + x 4) * (x 0 + x 1 + x 3) +
        (x 0 * x 1 + x 0 * x 2 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 + x 1 + x 3 + x 5) * x 3 +
        x 3 * (x 0 + x 1 + x 3) := by
      rw [g6_3, g6_5,
        show x 0 * x 1 + x 0 * x 2 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 + x 1 + x 3 + x 5 + x 0 + x 1 + x 3 =
          (x 0 * x 1 + x 0 * x 2 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 + x 1 + x 3 + x 5) + (x 0 + x 1 + x 3) by ring]
      exact mul_diff _ _ _ _
    rw [show x 0 + x 1 + x 2 + x 3 + (g6 x 0 + g6 x 1 + g6 x 2 + g6 x 3 + g6 x 5) =
          x 0 + x 1 + x 2 + x 3 + g6 x 0 + g6 x 1 + g6 x 2 + (g6 x 3 + g6 x 5) by ring,
        hpair, g6_0_simp, g6_1_simp, g6_2_simp]
    simp only [Qmap, Matrix.cons_val]
    have h2 := F_two_eq_zero; have h3 := f_three; have h4 := f_four
    ring_nf; simp only [f_sq, h2, h3, h4, mul_zero, add_zero]
    ring_nf; simp only [h2, mul_zero, add_zero]; ring

/-- The 7-gate quadratic circuit computing `Qmap` (Obuchi 2026). -/
private def circuit7 : Circuit (Fin 6) (Fin 5) where
  size := 7
  left := fun r => match r.val with
    | 0 => aff6 14 0 | 1 => aff6 9 0 | 2 => aff6 11 0 | 3 => aff6 7 0
    | 4 => aff6 10 0 | 5 => aff6 3 0 | _ => aff6 8 0
  right := fun r => match r.val with
    | 0 => aff6 15 0 | 1 => aff6 12 0 | 2 => aff6 13 0 | 3 => aff6 16 0
    | 4 => aff6 51 0 | 5 => aff6 20 0 | _ => aff6 49 0
  out := fun o => match o.val with
    | 0 => aff6 14 1 | 1 => aff6 8 2 | 2 => aff6 9 4 | 3 => aff6 11 28 | _ => aff6 0 96

private theorem circuit7_isQuadratic : circuit7.IsQuadratic := by
  intro r j
  constructor <;> (fin_cases r <;> simp [circuit7, aff6, bitF])

private theorem circuit7_computes : Computes circuit7 Qmap := by
  intro x o
  rw [Circuit.outVal_of_isQuadratic circuit7 circuit7_isQuadratic]
  change (circuit7.out o).const + ∑ i : Fin 6, (circuit7.out o).lin i * x i +
    ∑ r : Fin 7, (circuit7.out o).gat r *
      (((circuit7.left r).const + ∑ i : Fin 6, (circuit7.left r).lin i * x i) *
       ((circuit7.right r).const + ∑ i : Fin 6, (circuit7.right r).lin i * x i)) = Qmap x o
  have hv3 : ((3 : Fin 7) : ℕ) = 3 := rfl
  have hv4 : ((4 : Fin 7) : ℕ) = 4 := rfl
  have hv5 : ((5 : Fin 7) : ℕ) = 5 := rfl
  have hv6 : ((6 : Fin 7) : ℕ) = 6 := rfl
  rw [Fin.sum_univ_seven]
  have h2 := F_two_eq_zero; have h3 := f_three
  fin_cases o <;>
    (simp only [circuit7, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hv4, hv5, hv6,
        aff6, bitF, Qmap, Nat.testBit_eq_decide_div_mod_eq, Fin.sum_univ_six]
     norm_num
     ring_nf
     first | done | (simp only [f_sq, h2, h3, mul_zero, mul_one, add_zero]; ring_nf; simp only [h2, mul_zero, add_zero, zero_add]))

public theorem exists_circuit_six : ∃ C : Circuit (Fin 6) (Fin 5), C.size = 6 ∧ Computes C Qmap :=
  ⟨circuit6, rfl, circuit6_computes⟩

public theorem exists_quadratic_circuit_seven :
    ∃ C : Circuit (Fin 6) (Fin 5), C.IsQuadratic ∧ C.size = 7 ∧ Computes C Qmap :=
  ⟨circuit7, circuit7_isQuadratic, rfl, circuit7_computes⟩

end TruthMines.Results.MultiplicativeComplexity
