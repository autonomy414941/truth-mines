module

public import TruthMines.Core.Combinatorics.VanDerWaerden.BitWindows
public import TruthMines.Results.FanSubfieldObstruction.GlynnLift

/-!
# A subfield obstruction already on the affine nine points

After quotienting by the five coordinate functions, the affine heights of
an arc cannot be proportional to a vector over the order-nine subfield.
Each of the 29 witnesses
is a dependence of six projected points; the same dependence survives the lift
whenever its scalar product with the heights vanishes.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

open TruthMines.Core.Combinatorics.VanDerWaerden (allBelow allBelow_spec)

namespace TruthMines.FanSubfieldObstruction

open Finset Matrix TruthMines.ArcMatrixKernelRigidity

/-- Decode a natural number (mod 9) to `F9` via base-3 digits `(c % 3, (c / 3) % 3)`. -/
def f9OfNat (c : Nat) : F9 :=
  ⟨((c % 3 : Nat) : ZMod 3), (((c / 3) % 3 : Nat) : ZMod 3)⟩

/-- Encode `x : F9` as a base-3 code in `{0, …, 8}`. -/
def f9ToNat (x : F9) : Nat :=
  x.re.val + 3 * x.im.val

/-- Pure-`Nat` addition on base-3 `F9` codes. -/
def f9Add (a b : Nat) : Nat :=
  (a % 3 + b % 3) % 3 + 3 * ((a / 3 % 3 + b / 3 % 3) % 3)

/-- Pure-`Nat` negation on base-3 `F9` codes. -/
def f9Neg (a : Nat) : Nat :=
  (3 - a % 3) % 3 + 3 * ((3 - a / 3 % 3) % 3)

/-- Pure-`Nat` subtraction on base-3 `F9` codes. -/
def f9Sub (a b : Nat) : Nat :=
  f9Add a (f9Neg b)

/-- Pure-`Nat` multiplication on base-3 `F9` codes. -/
def f9Mul (a b : Nat) : Nat :=
  let ar := a % 3
  let ai := a / 3 % 3
  let br := b % 3
  let bi := b / 3 % 3
  (ar * br + 2 * (ai * bi)) % 3 + 3 * ((ar * bi + ai * br) % 3)

/-- Pure-`Nat` multiplicative inverse on base-3 `F9` codes (`f9Inv 0 = 0`). -/
def f9Inv (a : Nat) : Nat :=
  let ar := a % 3
  let ai := a / 3 % 3
  let n := (ar * ar + ai * ai) % 3
  (n * ar) % 3 + 3 * ((2 * (n * ai)) % 3)

/-- Pure-`Nat` finite sum of base-3 `F9` codes over `{0, …, n - 1}`. -/
def f9SumAux (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f9Add (f9SumAux f n) (f n)

/-- Binary-split universal check over `{start, …, start + len - 1}` (recursion depth `≤ fuel`). -/
def allRangeAux : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, _, len, _ => len == 0
  | fuel + 1, start, len, p =>
    if len == 0 then true
    else if len == 1 then p start
    else
      let half := len / 2
      allRangeAux fuel start half p && allRangeAux fuel (start + half) (len - half) p

theorem allRangeAux_sound {fuel start len : Nat} {p : Nat → Bool}
    (h : allRangeAux fuel start len p = true) :
    ∀ j, j < len → p (start + j) = true := by
  induction fuel generalizing start len with
  | zero =>
    simp only [allRangeAux, beq_iff_eq] at h
    intro j hj; omega
  | succ fuel ih =>
    unfold allRangeAux at h
    by_cases h0 : len = 0
    · intro j hj; omega
    · have h0b : (len == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h1 : len = 1
      · have h1b : (len == 1) = true := beq_iff_eq.mpr h1
        simp only [h1b, ↓reduceIte] at h
        intro j hj
        have : j = 0 := by omega
        subst this; simpa using h
      · have h1b : (len == 1) = false := beq_false_of_ne h1
        simp only [h1b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        intro j hj
        by_cases hlt : j < len / 2
        · exact ih h.1 j hlt
        · have heq : start + len / 2 + (j - len / 2) = start + j := by omega
          simpa [heq] using ih h.2 (j - len / 2) (by omega)

/-- Binary-split universal check over `{start, …, start + len - 1}` (depth `≤ 16`). -/
def allRange (start len : Nat) (p : Nat → Bool) : Bool :=
  allRangeAux 16 start len p

theorem allRange_sound {start len : Nat} {p : Nat → Bool}
    (h : allRange start len p = true) :
    ∀ j, j < len → p (start + j) = true :=
  allRangeAux_sound h

/-- Existential boolean check over `{0, …, n - 1}`. -/
def anyNat (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => false
  | k + 1 => p k || anyNat k p

theorem anyNat_sound {n : Nat} {p : Nat → Bool} (h : anyNat n p = true) :
    ∃ i, i < n ∧ p i = true := by
  induction n with
  | zero => simp [anyNat] at h
  | succ k ih =>
    simp only [anyNat, Bool.or_eq_true] at h
    rcases h with hk | hrest
    · exact ⟨k, Nat.lt_succ_self k, hk⟩
    · obtain ⟨i, hi, hp⟩ := ih hrest
      exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩

theorem f9OfNat_zero : f9OfNat 0 = 0 := rfl

theorem f9OfNat_one : f9OfNat 1 = 1 := rfl

theorem fin9ToF9_eq_f9OfNat (k : Fin 9) : fin9ToF9 k = f9OfNat k.val := by
  have hk : k.val / 3 % 3 = k.val / 3 := Nat.mod_eq_of_lt (by omega)
  simp [fin9ToF9, f9OfNat, hk]

theorem f9OfNat_mod (c : Nat) : f9OfNat (c % 9) = f9OfNat c := by
  have h1 : c % 9 % 3 = c % 3 := by omega
  have h2 : c % 9 / 3 % 3 = c / 3 % 3 := by omega
  simp [f9OfNat, h1, h2]

theorem f9OfNat_toNat (x : F9) : f9OfNat (f9ToNat x) = x := by
  rcases x with ⟨a, b⟩
  revert a b
  decide

theorem f9ToNat_lt (x : F9) : f9ToNat x < 9 := by
  rcases x with ⟨a, b⟩
  revert a b
  decide

theorem f9OfNat_eq_iff (a b : Nat) : f9OfNat a = f9OfNat b ↔ a % 9 = b % 9 := by
  rw [← f9OfNat_mod a, ← f9OfNat_mod b]
  have hfin : ∀ x y : Fin 9, f9OfNat x.val = f9OfNat y.val ↔ x.val = y.val := by decide
  exact hfin ⟨a % 9, Nat.mod_lt a (by omega)⟩ ⟨b % 9, Nat.mod_lt b (by omega)⟩

private theorem f9OfNat_add_fin :
    ∀ a b : Fin 9, f9OfNat a.val + f9OfNat b.val = f9OfNat (f9Add a.val b.val) := by decide

theorem f9OfNat_add (a b : Nat) : f9OfNat a + f9OfNat b = f9OfNat (f9Add a b) := by
  have ha : f9OfNat a = f9OfNat (a % 9) := (f9OfNat_mod a).symm
  have hb : f9OfNat b = f9OfNat (b % 9) := (f9OfNat_mod b).symm
  have hmod : f9Add (a % 9) (b % 9) = f9Add a b := by
    simp only [f9Add]
    have h1 : a % 9 % 3 = a % 3 := by omega
    have h2 : b % 9 % 3 = b % 3 := by omega
    have h3 : a % 9 / 3 % 3 = a / 3 % 3 := by omega
    have h4 : b % 9 / 3 % 3 = b / 3 % 3 := by omega
    rw [h1, h2, h3, h4]
  rw [ha, hb, ← hmod]
  exact f9OfNat_add_fin ⟨a % 9, Nat.mod_lt a (by omega)⟩ ⟨b % 9, Nat.mod_lt b (by omega)⟩

private theorem f9OfNat_neg_fin :
    ∀ a : Fin 9, -(f9OfNat a.val) = f9OfNat (f9Neg a.val) := by decide

theorem f9OfNat_neg (a : Nat) : -(f9OfNat a) = f9OfNat (f9Neg a) := by
  have ha : f9OfNat a = f9OfNat (a % 9) := (f9OfNat_mod a).symm
  have hmod : f9Neg (a % 9) = f9Neg a := by
    simp only [f9Neg]
    have h1 : a % 9 % 3 = a % 3 := by omega
    have h2 : a % 9 / 3 % 3 = a / 3 % 3 := by omega
    rw [h1, h2]
  rw [ha, ← hmod]
  exact f9OfNat_neg_fin ⟨a % 9, Nat.mod_lt a (by omega)⟩

theorem f9OfNat_sub (a b : Nat) : f9OfNat a - f9OfNat b = f9OfNat (f9Sub a b) := by
  rw [sub_eq_add_neg, f9OfNat_neg, f9OfNat_add]
  rfl

private theorem f9OfNat_mul_fin :
    ∀ a b : Fin 9, f9OfNat a.val * f9OfNat b.val = f9OfNat (f9Mul a.val b.val) := by decide

theorem f9OfNat_mul (a b : Nat) : f9OfNat a * f9OfNat b = f9OfNat (f9Mul a b) := by
  have ha : f9OfNat a = f9OfNat (a % 9) := (f9OfNat_mod a).symm
  have hb : f9OfNat b = f9OfNat (b % 9) := (f9OfNat_mod b).symm
  have hmod : f9Mul (a % 9) (b % 9) = f9Mul a b := by
    simp only [f9Mul]
    have h1 : a % 9 % 3 = a % 3 := by omega
    have h2 : b % 9 % 3 = b % 3 := by omega
    have h3 : a % 9 / 3 % 3 = a / 3 % 3 := by omega
    have h4 : b % 9 / 3 % 3 = b / 3 % 3 := by omega
    rw [h1, h2, h3, h4]
  rw [ha, hb, ← hmod]
  exact f9OfNat_mul_fin ⟨a % 9, Nat.mod_lt a (by omega)⟩ ⟨b % 9, Nat.mod_lt b (by omega)⟩

private theorem f9OfNat_inv_fin :
    ∀ a : Fin 9, (f9OfNat a.val)⁻¹ = f9OfNat (f9Inv a.val) := by decide

theorem f9OfNat_inv (a : Nat) : (f9OfNat a)⁻¹ = f9OfNat (f9Inv a) := by
  have ha : f9OfNat a = f9OfNat (a % 9) := (f9OfNat_mod a).symm
  have hmod : f9Inv (a % 9) = f9Inv a := by
    simp only [f9Inv]
    have h1 : a % 9 % 3 = a % 3 := by omega
    have h2 : a % 9 / 3 % 3 = a / 3 % 3 := by omega
    rw [h1, h2]
  rw [ha, ← hmod]
  exact f9OfNat_inv_fin ⟨a % 9, Nat.mod_lt a (by omega)⟩

theorem f9OfNat_sum_fin {n : Nat} (g : Fin n → F9) (f : Nat → Nat)
    (h : ∀ i : Fin n, g i = f9OfNat (f i.val)) :
    (∑ i : Fin n, g i) = f9OfNat (f9SumAux f n) := by
  induction n with
  | zero => simp [f9SumAux, f9OfNat_zero]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, ih (fun i => g i.castSucc) (fun i => h i.castSucc),
      h (Fin.last m), f9OfNat_add]
    rfl

/-- Lookup table of base-3 `F9` codes for `glynn10`. -/
def glynn10Code (i j : Nat) : Nat :=
  match i, j with
  | 0, 0 => 1 | 0, _ => 0
  | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 5 | 1, 3 => 1 | 1, 4 => 1
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 5 | 2, 3 => 2 | 2, 4 => 1
  | 3, 0 => 1 | 3, 1 => 3 | 3, 2 => 7 | 3, 3 => 6 | 3, 4 => 1
  | 4, 0 => 1 | 4, 1 => 4 | 4, 2 => 2 | 4, 3 => 7 | 4, 4 => 2
  | 5, 0 => 1 | 5, 1 => 5 | 5, 2 => 1 | 5, 3 => 8 | 5, 4 => 2
  | 6, 0 => 1 | 6, 1 => 6 | 6, 2 => 7 | 6, 3 => 3 | 6, 4 => 1
  | 7, 0 => 1 | 7, 1 => 7 | 7, 2 => 1 | 7, 3 => 4 | 7, 4 => 2
  | 8, 0 => 1 | 8, 1 => 8 | 8, 2 => 2 | 8, 3 => 5 | 8, 4 => 2
  | 9, 4 => 1 | _, _ => 0

theorem glynn10_eq_f9OfNat (i : Fin 10) (j : Fin 5) :
    glynn10 i j = f9OfNat (glynn10Code i.val j.val) := by
  revert i j
  decide

private def witness : Fin 29 → (Fin 6 → Fin 9) × (Fin 6 → Fin 9)
  | ⟨0, _⟩ => (![0, 1, 2, 3, 4, 6], ![1, 3, 4, 7, 1, 8])
  | ⟨1, _⟩ => (![0, 1, 2, 3, 5, 6], ![1, 8, 7, 3, 1, 4])
  | ⟨2, _⟩ => (![0, 1, 2, 4, 5, 6], ![1, 7, 5, 4, 6, 1])
  | ⟨3, _⟩ => (![0, 1, 3, 4, 5, 6], ![1, 6, 6, 8, 5, 7])
  | ⟨4, _⟩ => (![0, 2, 3, 4, 5, 6], ![1, 8, 8, 3, 7, 6])
  | ⟨5, _⟩ => (![1, 2, 3, 4, 5, 6], ![1, 5, 3, 8, 4, 3])
  | ⟨6, _⟩ => (![0, 1, 2, 3, 4, 7], ![1, 8, 6, 8, 7, 3])
  | ⟨7, _⟩ => (![0, 1, 2, 3, 5, 7], ![1, 4, 2, 7, 6, 4])
  | ⟨8, _⟩ => (![0, 1, 2, 3, 6, 7], ![1, 7, 8, 4, 3, 1])
  | ⟨9, _⟩ => (![0, 1, 2, 4, 5, 7], ![1, 5, 8, 6, 5, 2])
  | ⟨10, _⟩ => (![0, 1, 3, 4, 5, 7], ![1, 7, 3, 1, 4, 8])
  | ⟨11, _⟩ => (![0, 1, 3, 4, 6, 7], ![1, 2, 1, 2, 1, 2])
  | ⟨12, _⟩ => (![0, 1, 2, 4, 6, 7], ![1, 6, 7, 5, 6, 8])
  | ⟨13, _⟩ => (![1, 2, 3, 4, 5, 7], ![1, 6, 5, 6, 8, 7])
  | ⟨14, _⟩ => (![1, 2, 3, 4, 6, 7], ![1, 1, 4, 7, 6, 5])
  | ⟨15, _⟩ => (![0, 2, 3, 4, 6, 7], ![1, 1, 5, 6, 7, 4])
  | ⟨16, _⟩ => (![0, 1, 2, 3, 4, 8], ![1, 2, 8, 3, 5, 8])
  | ⟨17, _⟩ => (![0, 1, 2, 3, 5, 8], ![1, 7, 6, 6, 8, 5])
  | ⟨18, _⟩ => (![0, 1, 2, 3, 6, 8], ![1, 4, 3, 8, 7, 1])
  | ⟨19, _⟩ => (![0, 1, 2, 3, 7, 8], ![1, 5, 7, 1, 6, 4])
  | ⟨20, _⟩ => (![0, 1, 2, 4, 6, 8], ![1, 8, 2, 8, 3, 5])
  | ⟨21, _⟩ => (![0, 1, 3, 4, 6, 8], ![1, 7, 2, 6, 4, 4])
  | ⟨22, _⟩ => (![0, 1, 2, 4, 5, 8], ![1, 3, 7, 7, 4, 2])
  | ⟨23, _⟩ => (![0, 1, 2, 4, 7, 8], ![1, 7, 3, 2, 4, 7])
  | ⟨24, _⟩ => (![0, 1, 3, 4, 5, 8], ![1, 5, 8, 4, 3, 3])
  | ⟨25, _⟩ => (![0, 1, 3, 4, 7, 8], ![1, 6, 4, 3, 5, 5])
  | ⟨26, _⟩ => (![0, 2, 3, 4, 5, 8], ![1, 3, 7, 8, 1, 4])
  | ⟨27, _⟩ => (![0, 2, 3, 4, 6, 8], ![1, 7, 4, 4, 2, 6])
  | _ => (![0, 1, 2, 3, 4, 5], ![1, 1, 1, 2, 2, 2])

private def wt (s : Fin 29) (i : Fin 6) : F9 := fin9ToF9 ((witness s).2 i)
private def pt (s : Fin 29) (i : Fin 6) : Fin 9 := (witness s).1 i

private theorem labels_inj : ∀ s : Fin 29, Function.Injective (pt s) := by decide
private theorem wt_first : ∀ s : Fin 29, wt s 0 = 1 := by decide

private def baseRelCode (s j : Nat) : Nat :=
  if hs : s < 29 then
    let w := witness ⟨s, hs⟩
    f9SumAux (fun i =>
      if hi : i < 6 then f9Mul (w.2 ⟨i, hi⟩).val (glynn10Code (w.1 ⟨i, hi⟩).val j) else 0) 6
  else 0

private theorem check_baseRel :
    allBelow (fun s => allBelow (fun j => baseRelCode s j == 0) 5) 29 = true := rfl

private theorem base_relation : ∀ (s : Fin 29) (j : Fin 5),
    ∑ i : Fin 6, wt s i * glynn10 (pt s i).castSucc j = 0 := by
  intro s j
  have hsum :
      (∑ i : Fin 6, wt s i * glynn10 (pt s i).castSucc j) = f9OfNat (baseRelCode s.val j.val) := by
    simp only [baseRelCode, s.isLt, ↓reduceDIte]
    refine f9OfNat_sum_fin _ _ fun i => ?_
    simp only [i.isLt, ↓reduceDIte, wt, pt, fin9ToF9_eq_f9OfNat, glynn10_eq_f9OfNat,
      Fin.val_castSucc, f9OfNat_mul]
  have hBaseRelS := allBelow_spec check_baseRel s.isLt
  have hBaseRelJ := allBelow_spec hBaseRelS j.isLt
  have h0 : baseRelCode s.val j.val = 0 := beq_iff_eq.mp hBaseRelJ
  rw [hsum, h0, f9OfNat_zero]

private def chartCoeff (s : Fin 29) (j : Fin 4) : F9 :=
  ∑ i : Fin 6, if (pt s i).val = 5+j.val then wt s i else 0

private def chartCoeffCode (s j : Nat) : Nat :=
  if hs : s < 29 then
    let w := witness ⟨s, hs⟩
    f9SumAux (fun i =>
      if hi : i < 6 then
        if (w.1 ⟨i, hi⟩).val = 5 + j then (w.2 ⟨i, hi⟩).val else 0
      else 0) 6
  else 0

private theorem chartCoeff_eq_f9OfNat (s : Fin 29) (j : Fin 4) :
    chartCoeff s j = f9OfNat (chartCoeffCode s.val j.val) := by
  simp only [chartCoeff, chartCoeffCode, s.isLt, ↓reduceDIte]
  refine f9OfNat_sum_fin _ _ fun i => ?_
  simp only [i.isLt, ↓reduceDIte, wt, pt, Fin.eta]
  by_cases h : ((witness s).1 i).val = 5 + j.val
  · simp [h, fin9ToF9_eq_f9OfNat]
  · simp [h, f9OfNat_zero]

private def chartCoeffFast (s j : Nat) : Nat :=
  let row := match s with
    | 0 => (0, 8, 0, 0) | 1 => (1, 4, 0, 0) | 2 => (6, 1, 0, 0) | 3 => (5, 7, 0, 0)
    | 4 => (7, 6, 0, 0) | 5 => (4, 3, 0, 0) | 6 => (0, 0, 3, 0) | 7 => (6, 0, 4, 0)
    | 8 => (0, 3, 1, 0) | 9 => (5, 0, 2, 0) | 10 => (4, 0, 8, 0) | 11 => (0, 1, 2, 0)
    | 12 => (0, 6, 8, 0) | 13 => (8, 0, 7, 0) | 14 => (0, 6, 5, 0) | 15 => (0, 7, 4, 0)
    | 16 => (0, 0, 0, 8) | 17 => (8, 0, 0, 5) | 18 => (0, 7, 0, 1) | 19 => (0, 0, 6, 4)
    | 20 => (0, 3, 0, 5) | 21 => (0, 4, 0, 4) | 22 => (4, 0, 0, 2) | 23 => (0, 0, 4, 7)
    | 24 => (3, 0, 0, 3) | 25 => (0, 0, 5, 5) | 26 => (1, 0, 0, 4) | 27 => (0, 2, 0, 6)
    | _ => (2, 0, 0, 0)
  match j with
  | 0 => row.1 | 1 => row.2.1 | 2 => row.2.2.1 | _ => row.2.2.2

private theorem check_chartCoeffFast :
    allBelow (fun s => allBelow (fun j => chartCoeffCode s j == chartCoeffFast s j) 4) 29 = true := rfl

private theorem chartCoeff_eq_fast (s : Fin 29) (j : Fin 4) :
    chartCoeff s j = f9OfNat (chartCoeffFast s.val j.val) := by
  rw [chartCoeff_eq_f9OfNat]
  have hChartCoeffS := allBelow_spec check_chartCoeffFast s.isLt
  have hChartCoeffJ := allBelow_spec hChartCoeffS j.isLt
  have h := beq_iff_eq.mp hChartCoeffJ
  rw [h]

private def chartValCode (s a b c : Nat) : Nat :=
  f9Add
    (f9Add
      (f9Add (chartCoeffFast s 0) (f9Mul (chartCoeffFast s 1) a))
      (f9Mul (chartCoeffFast s 2) b))
    (f9Mul (chartCoeffFast s 3) c)

private theorem check_chart_cover :
    allBelow (fun a => allBelow (fun b => allBelow (fun c =>
      anyNat 29 (fun s => chartValCode s a b c == 0)) 9) 9) 9 = true := rfl

private theorem chart_cover : ∀ a b c : Fin 9, ∃ s : Fin 29,
    chartCoeff s 0 + chartCoeff s 1 * fin9ToF9 a +
      chartCoeff s 2 * fin9ToF9 b + chartCoeff s 3 * fin9ToF9 c = 0 := by
  intro a b c
  have hChartCoverA := allBelow_spec check_chart_cover a.isLt
  have hChartCoverB := allBelow_spec hChartCoverA b.isLt
  have h := allBelow_spec hChartCoverB c.isLt
  obtain ⟨s, hs, hchk⟩ := anyNat_sound h
  refine ⟨⟨s, hs⟩, ?_⟩
  have hv : chartValCode s a.val b.val c.val = 0 := beq_iff_eq.mp hchk
  simp only [chartCoeff_eq_fast, fin9ToF9_eq_f9OfNat, f9OfNat_mul, f9OfNat_add]
  change f9OfNat (chartValCode s a.val b.val c.val) = 0
  rw [hv, f9OfNat_zero]

private theorem enum_surjective : Function.Surjective fin9ToF9 := by
  intro ⟨a,b⟩
  revert a b
  decide

private def residual (j : Fin 4) (k : Fin 9) : F9 :=
  fin9ToF9 (![![2,2,2,1,1,1,0,0,0], ![7,4,2,3,7,0,1,0,0],
    ![6,5,2,5,8,0,0,1,0], ![7,5,1,4,6,0,0,0,1]] j k)

private def residualCode (j k : Nat) : Nat :=
  if hj : j < 4 then
    if hk : k < 9 then
      ((![![2,2,2,1,1,1,0,0,0], ![7,4,2,3,7,0,1,0,0],
        ![6,5,2,5,8,0,0,1,0], ![7,5,1,4,6,0,0,0,1]] : Fin 4 → Fin 9 → Fin 9)
        ⟨j, hj⟩ ⟨k, hk⟩).val
    else 0
  else 0

private def coefficient (s : Fin 29) (k : Fin 9) : F9 :=
  ∑ i : Fin 6, if pt s i = k then wt s i else 0

private def coeffCode (s k : Nat) : Nat :=
  if hs : s < 29 then
    let w := witness ⟨s, hs⟩
    f9SumAux (fun i =>
      if hi : i < 6 then
        if (w.1 ⟨i, hi⟩).val = k then (w.2 ⟨i, hi⟩).val else 0
      else 0) 6
  else 0

private def factorRhsCode (s k : Nat) : Nat :=
  f9SumAux (fun j => f9Mul (chartCoeffFast s j) (residualCode j k)) 4

private theorem check_factor :
    allBelow (fun s => allBelow (fun k => coeffCode s k == factorRhsCode s k) 9) 29 = true := rfl

private theorem factor : ∀ (s : Fin 29) (k : Fin 9),
    coefficient s k = ∑ j, chartCoeff s j * residual j k := by
  intro s k
  have hl : coefficient s k = f9OfNat (coeffCode s.val k.val) := by
    simp only [coefficient, coeffCode, s.isLt, ↓reduceDIte]
    refine f9OfNat_sum_fin _ _ fun i => ?_
    simp only [i.isLt, ↓reduceDIte]
    by_cases h : pt s i = k
    · have hv : ((witness s).1 i).val = k.val := congrArg Fin.val h
      simp only [h, hv, ↓reduceIte, wt]
      exact fin9ToF9_eq_f9OfNat _
    · have hv : ((witness s).1 i).val ≠ k.val := fun he => h (Fin.ext he)
      simp only [h, hv, ↓reduceIte]
      rfl
  have hr : (∑ j : Fin 4, chartCoeff s j * residual j k) = f9OfNat (factorRhsCode s.val k.val) := by
    refine f9OfNat_sum_fin _ _ fun j => ?_
    simp only [chartCoeff_eq_fast, residual, residualCode, j.isLt, k.isLt, ↓reduceDIte,
      fin9ToF9_eq_f9OfNat, f9OfNat_mul]
  have hFactorS := allBelow_spec check_factor s.isLt
  have hFactorK := allBelow_spec hFactorS k.isLt
  have heq : coeffCode s.val k.val = factorRhsCode s.val k.val := beq_iff_eq.mp hFactorK
  rw [hl, hr, heq]

private theorem residual_cover (v : Fin 4 → F9) :
    ∃ s, (∑ j, chartCoeff s j * v j) = 0 := by
  by_cases hz : v 0 = 0
  · refine ⟨28, ?_⟩
    have h : chartCoeff 28 1 = 0 ∧ chartCoeff 28 2 = 0 ∧ chartCoeff 28 3 = 0 := by decide
    simp [Fin.sum_univ_succ, hz, h.1, h.2.1, h.2.2]
  · obtain ⟨a,ha⟩ := enum_surjective (v 1 / v 0)
    obtain ⟨b,hb⟩ := enum_surjective (v 2 / v 0)
    obtain ⟨c,hc⟩ := enum_surjective (v 3 / v 0)
    obtain ⟨s,hs⟩ := chart_cover a b c
    rw [ha,hb,hc] at hs
    field_simp [hz] at hs
    refine ⟨s, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.sum_univ_zero, add_zero]
    change chartCoeff s 0 * v 0 + (chartCoeff s 1 * v 1 + (chartCoeff s 2 * v 2 + chartCoeff s 3 * v 3)) = 0
    linear_combination hs

/-- In every extension, a lift fails a six-point minor if the first nine
heights are defined over the base field up to scale and addition of any
coordinate function. The tenth height is arbitrary. -/
theorem glynn_affine_9_forbid_rational_ratios {K : Type*} [Field K]
    (φ : F9 →+* K) (h : Fin 10 → K) (l : Fin 5 → K) (scale : K) (g : Fin 9 → F9)
    (hh : ∀ i : Fin 9, h i.castSucc =
      (∑ j : Fin 5, l j * φ (glynn10 i.castSucc j)) + scale * φ (g i)) :
    ¬ IsArc (glynnLift φ h) := by
  obtain ⟨s,hs⟩ := residual_cover (fun j => ∑ k, residual j k * g k)
  have hchart : (∑ i, wt s i * g (pt s i)) = 0 := by
    calc
      _ = ∑ k, coefficient s k * g k := by
        simp only [coefficient, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        simp [ite_mul]
      _ = _ := by
        simp only [factor, sum_mul]
        rw [sum_comm]
        simpa only [mul_sum, mul_assoc] using hs
  let lab : Fin 6 → Fin 11 := fun i => (pt s i).castSucc.succ
  have hinj : Function.Injective lab := by
    intro i j hij
    exact labels_inj s (Fin.castSucc_inj.mp (Fin.succ_inj.mp hij))
  let M : Matrix (Fin 6) (Fin 6) K := Matrix.of (fun i => glynnLift φ h (lab i))
  let w : Fin 6 → K := fun i => φ (wt s i)
  have hbase (j : Fin 5) : (∑ i : Fin 6, w i * φ (glynn10 (pt s i).castSucc j)) = 0 := by
    simpa [w] using congrArg φ (base_relation s j)
  have hz : Matrix.vecMul w M = 0 := by
    funext j
    cases j using Fin.cases with
    | zero =>
      change (∑ i, w i * h (pt s i).castSucc) = 0
      simp only [hh, mul_add, mul_sum]
      rw [sum_add_distrib, sum_comm]
      have ht (j : Fin 5) : (∑ i : Fin 6, w i * (l j * φ (glynn10 (pt s i).castSucc j))) = 0 := by
        simp_rw [mul_left_comm (w _) (l j), ← mul_sum, hbase, mul_zero]
      simp_rw [ht]
      simp only [sum_const_zero, zero_add]
      simp_rw [mul_left_comm (w _) scale, ← mul_sum]
      simp [w, ← map_mul, ← map_sum, hchart]
    | succ j => exact hbase j
  intro ha
  have hm : M.det ≠ 0 := ha lab hinj
  have he := congrArg (fun z => Matrix.vecMul z M⁻¹) hz
  have hw : w = 0 := by
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm)] using he
  have hfirst := congrFun hw 0
  simp [w, wt_first] at hfirst

end TruthMines.FanSubfieldObstruction
