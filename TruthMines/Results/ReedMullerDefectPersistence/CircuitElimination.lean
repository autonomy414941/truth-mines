/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ReedMullerDefectPersistence.Statement
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `XorAndCircuit` Truncation, Gate Elimination, Affine Substitution, and Input Reindexing

Provides basic `ZMod 2` identities and unrestricted `{∧, ⊕, 1}`-DAG circuit combinators
(`WireComb`, `XorAndCircuit` prefix truncation, single-gate wire elimination `eliminateGateAt`,
primary-input affine substitution, and bijective input reindexing `comapEquiv`) used by the
Reed–Muller disjoint-support and two-defect persistence proofs.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.ReedMullerDefectPersistence

open scoped BigOperators

/-! ## Elementary `ZMod 2` Identities -/

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x

lemma zmod2_ne_zero_iff (x : ZMod 2) : x ≠ 0 ↔ x = 1 :=
  (by decide : ∀ y : ZMod 2, y ≠ 0 ↔ y = 1) x

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 :=
  (by decide : ∀ y : ZMod 2, y + y = 0) x

lemma zmod2_mul_self (x : ZMod 2) : x * x = x :=
  (by decide : ∀ y : ZMod 2, y * y = y) x

@[simp]
lemma sum_unit_zmod2 (f : Unit → ZMod 2) : (∑ u : Unit, f u) = f () := by
  simp

lemma XorAndCircuit.gateVal_eq {I O : Type} [Fintype I]
    (C : XorAndCircuit I O) (x : I → ZMod 2) (r : Fin C.numGates) :
    C.gateVal x r =
      (C.leftIn r).eval x (fun j => C.gateVal x ⟨j.1, Nat.lt_trans j.2 r.2⟩) *
      (C.rightIn r).eval x (fun j => C.gateVal x ⟨j.1, Nat.lt_trans j.2 r.2⟩) := by
  rw [XorAndCircuit.gateVal.eq_def]

/-! ## Input Substitution and Circuit Combinators -/

/-- Substitute each primary input `i : I` of a wire combination `w : WireComb I k` by either a
constant `Sum.inl c` (`c : ZMod 2`) or a new primary input variable `Sum.inr i'` (`i' : I'`). -/
def WireComb.substInputs {I I' : Type} [Fintype I] [DecidableEq I'] {k : ℕ}
    (φ : I → ZMod 2 ⊕ I') (w : WireComb I k) : WireComb I' k where
  const := w.const + ∑ i : I, match φ i with
    | Sum.inl c => w.inCoeff i * c
    | Sum.inr _ => 0
  inCoeff := fun i' => ∑ i : I, if φ i = Sum.inr i' then w.inCoeff i else 0
  gateCoeff := w.gateCoeff

lemma WireComb.eval_substInputs {I I' : Type} [Fintype I] [Fintype I'] [DecidableEq I'] {k : ℕ}
    (φ : I → ZMod 2 ⊕ I') (w : WireComb I k) (x' : I' → ZMod 2) (g : Fin k → ZMod 2) :
    (w.substInputs φ).eval x' g = w.eval (fun i => Sum.elim id x' (φ i)) g := by
  unfold WireComb.eval WireComb.substInputs
  simp only
  have hsum :
      (∑ i : I, (match φ i with | Sum.inl c => w.inCoeff i * c | Sum.inr _ => 0)) +
        (∑ i' : I', (∑ i : I, if φ i = Sum.inr i' then w.inCoeff i else 0) * x' i') =
      ∑ i : I, w.inCoeff i * Sum.elim id x' (φ i) := by
    have hswap :
        (∑ i' : I', (∑ i : I, if φ i = Sum.inr i' then w.inCoeff i else 0) * x' i') =
        ∑ i : I, ∑ i' : I', (if φ i = Sum.inr i' then w.inCoeff i * x' i' else 0) := by
      calc
        (∑ i' : I', (∑ i : I, if φ i = Sum.inr i' then w.inCoeff i else 0) * x' i')
            = ∑ i' : I', ∑ i : I, (if φ i = Sum.inr i' then w.inCoeff i else 0) * x' i' := by
              refine Finset.sum_congr rfl fun i' _ => ?_
              rw [Finset.sum_mul]
        _ = ∑ i' : I', ∑ i : I, (if φ i = Sum.inr i' then w.inCoeff i * x' i' else 0) := by
              refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ => ?_
              split_ifs <;> ring
        _ = ∑ i : I, ∑ i' : I', (if φ i = Sum.inr i' then w.inCoeff i * x' i' else 0) :=
              Finset.sum_comm
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hφ : φ i with
    | inl c =>
      simp
    | inr i₀ =>
      simp
  calc
    w.const + (∑ i : I, match φ i with | Sum.inl c => w.inCoeff i * c | Sum.inr _ => 0) +
        (∑ i' : I', (∑ i : I, if φ i = Sum.inr i' then w.inCoeff i else 0) * x' i') +
        (∑ j : Fin k, w.gateCoeff j * g j)
      = w.const +
          ((∑ i : I, match φ i with | Sum.inl c => w.inCoeff i * c | Sum.inr _ => 0) +
            (∑ i' : I', (∑ i : I, if φ i = Sum.inr i' then w.inCoeff i else 0) * x' i')) +
          (∑ j : Fin k, w.gateCoeff j * g j) := by ring
    _ = w.const + (∑ i : I, w.inCoeff i * Sum.elim id x' (φ i)) +
          (∑ j : Fin k, w.gateCoeff j * g j) := by rw [hsum]

/-- Apply an input substitution `φ : I → ZMod 2 ⊕ I'` across every wire of `C`. -/
def XorAndCircuit.substInputs {I I' O : Type} [Fintype I] [DecidableEq I']
    (φ : I → ZMod 2 ⊕ I') (C : XorAndCircuit I O) : XorAndCircuit I' O where
  numGates := C.numGates
  leftIn := fun r => (C.leftIn r).substInputs φ
  rightIn := fun r => (C.rightIn r).substInputs φ
  outComb := fun o => (C.outComb o).substInputs φ

lemma XorAndCircuit.gateVal_substInputs {I I' O : Type}
    [Fintype I] [Fintype I'] [DecidableEq I']
    (φ : I → ZMod 2 ⊕ I') (C : XorAndCircuit I O) (x' : I' → ZMod 2) :
    ∀ r : Fin C.numGates,
      (C.substInputs φ).gateVal x' r = C.gateVal (fun i => Sum.elim id x' (φ i)) r := by
  intro ⟨r, hr⟩
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hr' : r < (C.substInputs φ).numGates := hr
    change (C.substInputs φ).gateVal x' ⟨r, hr'⟩ =
      C.gateVal (fun i => Sum.elim id x' (φ i)) ⟨r, hr⟩
    rw [(C.substInputs φ).gateVal_eq, C.gateVal_eq]
    have hL : (C.substInputs φ).leftIn ⟨r, hr'⟩ = (C.leftIn ⟨r, hr⟩).substInputs φ := rfl
    have hR : (C.substInputs φ).rightIn ⟨r, hr'⟩ = (C.rightIn ⟨r, hr⟩).substInputs φ := rfl
    rw [hL, hR, WireComb.eval_substInputs, WireComb.eval_substInputs]
    have hprev :
        (fun j : Fin r => (C.substInputs φ).gateVal x' ⟨j.1, Nat.lt_trans j.2 hr'⟩) =
        (fun j : Fin r => C.gateVal (fun i => Sum.elim id x' (φ i)) ⟨j.1, Nat.lt_trans j.2 hr⟩) := by
      funext j
      exact ih j.1 j.2 (Nat.lt_trans j.2 hr)
    rw [hprev]

lemma XorAndCircuit.eval_substInputs {I I' O : Type}
    [Fintype I] [Fintype I'] [DecidableEq I']
    (φ : I → ZMod 2 ⊕ I') (C : XorAndCircuit I O) (x' : I' → ZMod 2) (o : O) :
    (C.substInputs φ).eval x' o = C.eval (fun i => Sum.elim id x' (φ i)) o := by
  unfold XorAndCircuit.eval
  have hg : (C.substInputs φ).gateVal x' = C.gateVal (fun i => Sum.elim id x' (φ i)) := by
    funext r
    exact C.gateVal_substInputs φ x' r
  change ((C.outComb o).substInputs φ).eval x' ((C.substInputs φ).gateVal x') = _
  rw [hg, WireComb.eval_substInputs]

/-- Cast gate-count index along `hk : k₁ = k₂`. -/
def WireComb.castGates {I : Type} {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (w : WireComb I k₁) : WireComb I k₂ where
  const := w.const
  inCoeff := w.inCoeff
  gateCoeff := fun j => w.gateCoeff ⟨j.1, hk ▸ j.2⟩

lemma WireComb.eval_castGates {I : Type} [Fintype I] {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (w : WireComb I k₁) (x : I → ZMod 2) (g : Fin k₂ → ZMod 2) :
    (w.castGates hk).eval x g = w.eval x (fun j => g ⟨j.1, hk ▸ j.2⟩) := by
  subst hk
  rfl

/-- Pad gate indices on the right with `extra` unused gates. -/
def WireComb.padGatesRight (extra : ℕ) {I : Type} {k : ℕ}
    (w : WireComb I k) : WireComb I (k + extra) where
  const := w.const
  inCoeff := w.inCoeff
  gateCoeff := fun t => if h : t.1 < k then w.gateCoeff ⟨t.1, h⟩ else 0

lemma WireComb.eval_padGatesRight (extra : ℕ) {I : Type} [Fintype I] {k : ℕ}
    (w : WireComb I k) (x : I → ZMod 2) (g : Fin (k + extra) → ZMod 2) :
    (w.padGatesRight extra).eval x g =
      w.eval x (fun j => g ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right k extra)⟩) := by
  unfold WireComb.eval WireComb.padGatesRight
  congr 1
  rw [Fin.sum_univ_add]
  have hleft :
      (∑ j : Fin k,
        (if h : (Fin.castAdd extra j).1 < k then w.gateCoeff ⟨(Fin.castAdd extra j).1, h⟩ else 0) *
          g (Fin.castAdd extra j)) =
      ∑ j : Fin k, w.gateCoeff j * g ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right k extra)⟩ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (Fin.castAdd extra j).1 < k := j.2
    simp only [hj, ↓reduceDIte]
    rfl
  have hright :
      (∑ j : Fin extra,
        (if h : (Fin.natAdd k j).1 < k then w.gateCoeff ⟨(Fin.natAdd k j).1, h⟩ else 0) *
          g (Fin.natAdd k j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : ¬ ((Fin.natAdd k j).1 < k) := by
      simp only [Fin.val_natAdd]
      omega
    simp only [hnot, ↓reduceDIte, zero_mul]
  rw [hleft, hright, add_zero]


/-- Pointwise `XOR` sum of two wire combinations over the same gate prefix `Fin k`. -/
def WireComb.add {I : Type} {k : ℕ} (w₁ w₂ : WireComb I k) : WireComb I k where
  const := w₁.const + w₂.const
  inCoeff := fun i => w₁.inCoeff i + w₂.inCoeff i
  gateCoeff := fun j => w₁.gateCoeff j + w₂.gateCoeff j

lemma WireComb.eval_add {I : Type} [Fintype I] {k : ℕ}
    (w₁ w₂ : WireComb I k) (x : I → ZMod 2) (g : Fin k → ZMod 2) :
    (w₁.add w₂).eval x g = w₁.eval x g + w₂.eval x g := by
  unfold WireComb.eval WireComb.add
  simp only [add_mul, Finset.sum_add_distrib]
  ring


/-! ## One-Variable Topological Gate Elimination -/

/-- Drop the `Sum.inr ()` coordinate from a wire combination whose coefficient on `Sum.inr ()` is
zero. -/
def stripUnitWire {J : Type} {k : ℕ} (w : WireComb (J ⊕ Unit) k) : WireComb J k where
  const := w.const
  inCoeff := fun j => w.inCoeff (Sum.inl j)
  gateCoeff := w.gateCoeff

lemma eval_stripUnitWire {J : Type} [Fintype J] {k : ℕ}
    (w : WireComb (J ⊕ Unit) k) (hw : w.inCoeff (Sum.inr ()) = 0)
    (y : J → ZMod 2) (z : ZMod 2) (g : Fin k → ZMod 2) :
    (stripUnitWire w).eval y g = w.eval (Sum.elim y (fun _ => z)) g := by
  unfold WireComb.eval stripUnitWire
  simp [Fintype.sum_sum_type, hw]

lemma fin_sum_dite_lt {m r₀m : ℕ} (hr₀ : r₀m ≤ m) (f : Fin r₀m → ZMod 2) :
    (∑ t : Fin m, if ht : t.1 < r₀m then f ⟨t.1, ht⟩ else 0) = ∑ t : Fin r₀m, f t := by
  induction m with
  | zero =>
    have hz : r₀m = 0 := Nat.eq_zero_of_le_zero hr₀
    subst hz
    rfl
  | succ m ih =>
    rcases Nat.of_le_succ hr₀ with hle | hEq
    · rw [Fin.sum_univ_castSucc]
      have hlast : ¬ ((Fin.last m).1 < r₀m) := Nat.not_lt_of_ge hle
      simp only [Fin.val_castSucc, hlast, ↓reduceDIte, add_zero]
      exact ih hle
    · subst hEq
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [t.2]

/-- Rewrite a wire combination `w : WireComb (J ⊕ Unit) (m + 1)` (`r₀m ≤ m`) after substituting
`Sum.inr () ← sub` and replacing gate `r₀m` by `repl` (`sub, repl : WireComb J r₀m`). -/
def rewriteWire {J : Type} {r₀m m : ℕ} (hr₀ : r₀m ≤ m)
    (sub repl : WireComb J r₀m)
    (w : WireComb (J ⊕ Unit) (m + 1)) : WireComb J m where
  const := w.const + w.inCoeff (Sum.inr ()) * sub.const +
    w.gateCoeff ⟨r₀m, Nat.lt_succ_of_le hr₀⟩ * repl.const
  inCoeff := fun j =>
    w.inCoeff (Sum.inl j) + w.inCoeff (Sum.inr ()) * sub.inCoeff j +
      w.gateCoeff ⟨r₀m, Nat.lt_succ_of_le hr₀⟩ * repl.inCoeff j
  gateCoeff := fun t =>
    if ht : t.1 < r₀m then
      w.gateCoeff ⟨t.1, Nat.lt_succ_of_lt t.2⟩ +
        w.inCoeff (Sum.inr ()) * sub.gateCoeff ⟨t.1, ht⟩ +
        w.gateCoeff ⟨r₀m, Nat.lt_succ_of_le hr₀⟩ * repl.gateCoeff ⟨t.1, ht⟩
    else
      w.gateCoeff ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩

lemma eval_rewriteWire {J : Type} [Fintype J] {r₀m m : ℕ} (hr₀ : r₀m ≤ m)
    (sub repl : WireComb J r₀m)
    (w : WireComb (J ⊕ Unit) (m + 1))
    (y : J → ZMod 2) (prev' : Fin m → ZMod 2) :
    let prev₀ : Fin r₀m → ZMod 2 := fun t => prev' ⟨t.1, Nat.lt_of_lt_of_le t.2 hr₀⟩
    let prev : Fin (m + 1) → ZMod 2 := fun u =>
      if hu : u.1 < r₀m then
        prev' ⟨u.1, Nat.lt_of_lt_of_le hu hr₀⟩
      else if hEq : u.1 = r₀m then
        repl.eval y prev₀
      else
        prev' ⟨u.1 - 1, by have := u.2; omega⟩
    (rewriteWire hr₀ sub repl w).eval y prev' =
      w.eval (Sum.elim y (fun _ => sub.eval y prev₀)) prev := by
  intro prev₀ prev
  let r₀fin : Fin (m + 1) := ⟨r₀m, Nat.lt_succ_of_le hr₀⟩
  unfold WireComb.eval rewriteWire
  simp only [Fintype.sum_sum_type, sum_unit_zmod2, Sum.elim_inl, Sum.elim_inr]
  change w.const + w.inCoeff (Sum.inr ()) * sub.const + w.gateCoeff r₀fin * repl.const +
      (∑ i : J,
        (w.inCoeff (Sum.inl i) + w.inCoeff (Sum.inr ()) * sub.inCoeff i +
          w.gateCoeff r₀fin * repl.inCoeff i) * y i) +
      (∑ j : Fin m,
        (if ht : j.1 < r₀m then
          w.gateCoeff ⟨j.1, Nat.lt_succ_of_lt j.2⟩ +
            w.inCoeff (Sum.inr ()) * sub.gateCoeff ⟨j.1, ht⟩ +
            w.gateCoeff r₀fin * repl.gateCoeff ⟨j.1, ht⟩
        else
          w.gateCoeff ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) * prev' j) =
    w.const +
      ((∑ i : J, w.inCoeff (Sum.inl i) * y i) +
        w.inCoeff (Sum.inr ()) *
          (sub.const + (∑ i : J, sub.inCoeff i * y i) + (∑ t : Fin r₀m, sub.gateCoeff t * prev₀ t))) +
      (∑ u : Fin (m + 1), w.gateCoeff u * prev u)
  have hin :
      (∑ i : J,
        (w.inCoeff (Sum.inl i) + w.inCoeff (Sum.inr ()) * sub.inCoeff i +
          w.gateCoeff r₀fin * repl.inCoeff i) * y i) =
      (∑ i : J, w.inCoeff (Sum.inl i) * y i) +
        w.inCoeff (Sum.inr ()) * (∑ i : J, sub.inCoeff i * y i) +
        w.gateCoeff r₀fin * (∑ i : J, repl.inCoeff i * y i) := by
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hgat :
      (∑ j : Fin m,
        (if ht : j.1 < r₀m then
          w.gateCoeff ⟨j.1, Nat.lt_succ_of_lt j.2⟩ +
            w.inCoeff (Sum.inr ()) * sub.gateCoeff ⟨j.1, ht⟩ +
            w.gateCoeff r₀fin * repl.gateCoeff ⟨j.1, ht⟩
        else
          w.gateCoeff ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) * prev' j) =
      (∑ j : Fin m, w.gateCoeff (r₀fin.succAbove j) * prev (r₀fin.succAbove j)) +
        w.inCoeff (Sum.inr ()) * (∑ t : Fin r₀m, sub.gateCoeff t * prev₀ t) +
        w.gateCoeff r₀fin * (∑ t : Fin r₀m, repl.gateCoeff t * prev₀ t) := by
    have hsplit :
        (∑ j : Fin m,
          (if ht : j.1 < r₀m then
            w.gateCoeff ⟨j.1, Nat.lt_succ_of_lt j.2⟩ +
              w.inCoeff (Sum.inr ()) * sub.gateCoeff ⟨j.1, ht⟩ +
              w.gateCoeff r₀fin * repl.gateCoeff ⟨j.1, ht⟩
          else
            w.gateCoeff ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) * prev' j) =
        (∑ j : Fin m,
          (if ht : j.1 < r₀m then w.gateCoeff ⟨j.1, Nat.lt_succ_of_lt j.2⟩ * prev' j
           else w.gateCoeff ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ * prev' j)) +
        (∑ j : Fin m,
          if ht : j.1 < r₀m then
            (w.inCoeff (Sum.inr ()) * (sub.gateCoeff ⟨j.1, ht⟩ * prev' j))
          else 0) +
        (∑ j : Fin m,
          if ht : j.1 < r₀m then
            (w.gateCoeff r₀fin * (repl.gateCoeff ⟨j.1, ht⟩ * prev' j))
          else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    have hmain :
        (∑ j : Fin m,
          (if ht : j.1 < r₀m then w.gateCoeff ⟨j.1, Nat.lt_succ_of_lt j.2⟩ * prev' j
           else w.gateCoeff ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ * prev' j)) =
        ∑ j : Fin m, w.gateCoeff (r₀fin.succAbove j) * prev (r₀fin.succAbove j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases ht : j.1 < r₀m
      · have hsa : r₀fin.succAbove j = ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by
          rw [Fin.succAbove_of_castSucc_lt]
          · rfl
          · exact ht
        simp only [ht, ↓reduceDIte, hsa, prev]
      · have hsa : r₀fin.succAbove j = ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := by
          rw [Fin.succAbove_of_le_castSucc]
          · rfl
          · exact Nat.le_of_not_lt ht
        have hnot1 : ¬ (j.1 + 1 < r₀m) := by omega
        have hnot2 : j.1 + 1 ≠ r₀m := by omega
        simp only [ht, ↓reduceDIte, hsa, prev, hnot1, hnot2]
        congr 2
    have hsub_sum :
        (∑ j : Fin m,
          if ht : j.1 < r₀m then
            w.inCoeff (Sum.inr ()) * (sub.gateCoeff ⟨j.1, ht⟩ * prev' j)
          else 0) =
        w.inCoeff (Sum.inr ()) * ∑ t : Fin r₀m, sub.gateCoeff t * prev₀ t := by
      have h1 := fin_sum_dite_lt hr₀
        (fun t : Fin r₀m => w.inCoeff (Sum.inr ()) * (sub.gateCoeff t * prev₀ t))
      simpa [Finset.mul_sum] using h1
    have hrepl_sum :
        (∑ j : Fin m,
          if ht : j.1 < r₀m then
            w.gateCoeff r₀fin * (repl.gateCoeff ⟨j.1, ht⟩ * prev' j)
          else 0) =
        w.gateCoeff r₀fin * ∑ t : Fin r₀m, repl.gateCoeff t * prev₀ t := by
      have h1 := fin_sum_dite_lt hr₀
        (fun t : Fin r₀m => w.gateCoeff r₀fin * (repl.gateCoeff t * prev₀ t))
      simpa [Finset.mul_sum] using h1
    rw [hmain, hsub_sum, hrepl_sum]
  have hsucc :
      (∑ u : Fin (m + 1), w.gateCoeff u * prev u) =
      w.gateCoeff r₀fin *
          (repl.const + (∑ i : J, repl.inCoeff i * y i) +
            (∑ t : Fin r₀m, repl.gateCoeff t * prev₀ t)) +
        ∑ j : Fin m, w.gateCoeff (r₀fin.succAbove j) * prev (r₀fin.succAbove j) := by
    rw [Fin.sum_univ_succAbove _ r₀fin]
    congr 1
    have hnot : ¬ (r₀m < r₀m) := Nat.lt_irrefl r₀m
    simp only [prev, r₀fin, hnot, ↓reduceDIte, WireComb.eval]
  rw [hin, hgat, hsucc]
  ring

/-- Eliminate gate `r₀ : Fin C.numGates` of `C : XorAndCircuit (J ⊕ Unit) O` by substituting
`Sum.inr () ← sub` and replacing gate `r₀`'s wire by `repl` (`sub, repl : WireComb J r₀.1`),
yielding an `(C.numGates - 1)`-gate circuit on `J`. -/
def XorAndCircuit.eliminateGateAt {J O : Type}
    (C : XorAndCircuit (J ⊕ Unit) O) (r₀ : Fin C.numGates)
    (sub repl : WireComb J r₀.1) : XorAndCircuit J O where
  numGates := C.numGates - 1
  leftIn := fun idx =>
    if hlt : idx.1 < r₀.1 then
      stripUnitWire (C.leftIn ⟨idx.1, Nat.lt_trans hlt r₀.2⟩)
    else
      rewriteWire (Nat.le_of_not_lt hlt) sub repl
        (C.leftIn ⟨idx.1 + 1, by have := idx.2; have := r₀.2; omega⟩)
  rightIn := fun idx =>
    if hlt : idx.1 < r₀.1 then
      stripUnitWire (C.rightIn ⟨idx.1, Nat.lt_trans hlt r₀.2⟩)
    else
      rewriteWire (Nat.le_of_not_lt hlt) sub repl
        (C.rightIn ⟨idx.1 + 1, by have := idx.2; have := r₀.2; omega⟩)
  outComb := fun o =>
    rewriteWire (by have := r₀.2; omega : r₀.1 ≤ C.numGates - 1) sub repl
      ((C.outComb o).castGates (by have := r₀.2; omega : C.numGates = (C.numGates - 1) + 1))

lemma XorAndCircuit.prefix_gateVal_indep {J O : Type} [Fintype J]
    (C : XorAndCircuit (J ⊕ Unit) O) (r₀ : Fin C.numGates)
    (hPrefix : ∀ j : Fin r₀.1,
      (C.leftIn ⟨j.1, Nat.lt_trans j.2 r₀.2⟩).inCoeff (Sum.inr ()) = 0 ∧
      (C.rightIn ⟨j.1, Nat.lt_trans j.2 r₀.2⟩).inCoeff (Sum.inr ()) = 0)
    (y : J → ZMod 2) (z₁ z₂ : ZMod 2) :
    ∀ j : Fin r₀.1,
      C.gateVal (Sum.elim y (fun _ => z₁)) ⟨j.1, Nat.lt_trans j.2 r₀.2⟩ =
      C.gateVal (Sum.elim y (fun _ => z₂)) ⟨j.1, Nat.lt_trans j.2 r₀.2⟩ := by
  intro ⟨j, hj⟩
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [C.gateVal_eq, C.gateVal_eq]
    have hprev :
        (fun t : Fin j =>
          C.gateVal (Sum.elim y (fun _ => z₁))
            ⟨t.1, Nat.lt_trans t.2 (Nat.lt_trans hj r₀.2)⟩) =
        (fun t : Fin j =>
          C.gateVal (Sum.elim y (fun _ => z₂))
            ⟨t.1, Nat.lt_trans t.2 (Nat.lt_trans hj r₀.2)⟩) := by
      funext t
      exact ih t.1 t.2 (Nat.lt_trans t.2 hj)
    rw [hprev]
    have hlr := hPrefix ⟨j, hj⟩
    rw [← eval_stripUnitWire _ hlr.1, ← eval_stripUnitWire _ hlr.1,
      ← eval_stripUnitWire _ hlr.2, ← eval_stripUnitWire _ hlr.2]

lemma XorAndCircuit.gateVal_eliminateGateAt {J O : Type} [Fintype J]
    (C : XorAndCircuit (J ⊕ Unit) O) (r₀ : Fin C.numGates)
    (sub repl : WireComb J r₀.1)
    (hPrefix : ∀ j : Fin r₀.1,
      (C.leftIn ⟨j.1, Nat.lt_trans j.2 r₀.2⟩).inCoeff (Sum.inr ()) = 0 ∧
      (C.rightIn ⟨j.1, Nat.lt_trans j.2 r₀.2⟩).inCoeff (Sum.inr ()) = 0)
    (y : J → ZMod 2)
    (hCollapse :
      let prev₀ : Fin r₀.1 → ZMod 2 := fun j =>
        C.gateVal (Sum.elim y (fun _ => 0)) ⟨j.1, Nat.lt_trans j.2 r₀.2⟩
      C.gateVal (Sum.elim y (fun _ => sub.eval y prev₀)) r₀ = repl.eval y prev₀) :
    let prev₀ : Fin r₀.1 → ZMod 2 := fun j =>
      C.gateVal (Sum.elim y (fun _ => 0)) ⟨j.1, Nat.lt_trans j.2 r₀.2⟩
    let xy : J ⊕ Unit → ZMod 2 := Sum.elim y (fun _ => sub.eval y prev₀)
    ∀ idx : Fin (C.numGates - 1),
      (C.eliminateGateAt r₀ sub repl).gateVal y idx =
        if hlt : idx.1 < r₀.1 then
          C.gateVal xy ⟨idx.1, Nat.lt_trans hlt r₀.2⟩
        else
          C.gateVal xy ⟨idx.1 + 1, by have := idx.2; have := r₀.2; omega⟩ := by
  intro prev₀ xy ⟨idx, hidx⟩
  have hr₀_lt : r₀.1 < C.numGates := r₀.2
  have hnum_elim : (C.eliminateGateAt r₀ sub repl).numGates = C.numGates - 1 := rfl
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    have hidx' : idx < (C.eliminateGateAt r₀ sub repl).numGates := hidx
    by_cases hlt : idx < r₀.1
    · simp only [hlt, ↓reduceDIte]
      change (C.eliminateGateAt r₀ sub repl).gateVal y ⟨idx, hidx'⟩ =
        C.gateVal xy ⟨idx, Nat.lt_trans hlt r₀.2⟩
      rw [(C.eliminateGateAt r₀ sub repl).gateVal_eq, C.gateVal_eq]
      have hL :
          (C.eliminateGateAt r₀ sub repl).leftIn ⟨idx, hidx'⟩ =
            stripUnitWire (C.leftIn ⟨idx, Nat.lt_trans hlt r₀.2⟩) := by
        simp [XorAndCircuit.eliminateGateAt, hlt]
      have hR :
          (C.eliminateGateAt r₀ sub repl).rightIn ⟨idx, hidx'⟩ =
            stripUnitWire (C.rightIn ⟨idx, Nat.lt_trans hlt r₀.2⟩) := by
        simp [XorAndCircuit.eliminateGateAt, hlt]
      have hlr := hPrefix ⟨idx, hlt⟩
      have hprev :
          (fun t : Fin idx =>
            (C.eliminateGateAt r₀ sub repl).gateVal y ⟨t.1, Nat.lt_trans t.2 hidx'⟩) =
          (fun t : Fin idx =>
            C.gateVal xy ⟨t.1, Nat.lt_trans t.2 (Nat.lt_trans hlt r₀.2)⟩) := by
        funext t
        have htlt : t.1 < r₀.1 := Nat.lt_trans t.2 hlt
        have ht_ih := ih t.1 t.2 (Nat.lt_trans t.2 hidx)
        simp only [htlt, ↓reduceDIte] at ht_ih
        exact ht_ih
      rw [hL, hR, hprev, eval_stripUnitWire _ hlr.1, eval_stripUnitWire _ hlr.2]
    · simp only [hlt, ↓reduceDIte]
      have hle : r₀.1 ≤ idx := Nat.le_of_not_lt hlt
      change (C.eliminateGateAt r₀ sub repl).gateVal y ⟨idx, hidx'⟩ =
        C.gateVal xy ⟨idx + 1, by omega⟩
      rw [(C.eliminateGateAt r₀ sub repl).gateVal_eq, C.gateVal_eq]
      have hL_def :
          (C.eliminateGateAt r₀ sub repl).leftIn ⟨idx, hidx'⟩ =
            rewriteWire hle sub repl (C.leftIn ⟨idx + 1, by omega⟩) := by
        simp [XorAndCircuit.eliminateGateAt, hlt]
      have hR_def :
          (C.eliminateGateAt r₀ sub repl).rightIn ⟨idx, hidx'⟩ =
            rewriteWire hle sub repl (C.rightIn ⟨idx + 1, by omega⟩) := by
        simp [XorAndCircuit.eliminateGateAt, hlt]
      let prev' : Fin idx → ZMod 2 := fun t =>
        (C.eliminateGateAt r₀ sub repl).gateVal y ⟨t.1, Nat.lt_trans t.2 hidx'⟩
      have hprev₀_eq :
          (fun t : Fin r₀.1 => prev' ⟨t.1, Nat.lt_of_lt_of_le t.2 hle⟩) = prev₀ := by
        funext t
        dsimp [prev', prev₀]
        have ht_ih := ih t.1 (Nat.lt_of_lt_of_le t.2 hle)
          (Nat.lt_trans (Nat.lt_of_lt_of_le t.2 hle) hidx)
        simp only [t.2, ↓reduceDIte] at ht_ih
        exact ht_ih.trans (C.prefix_gateVal_indep r₀ hPrefix y (sub.eval y prev₀) 0 t)
      have hprev_full :
          (fun u : Fin (idx + 1) =>
            if hu : u.1 < r₀.1 then
              prev' ⟨u.1, Nat.lt_of_lt_of_le hu hle⟩
            else if hEq : u.1 = r₀.1 then
              repl.eval y (fun t => prev' ⟨t.1, Nat.lt_of_lt_of_le t.2 hle⟩)
            else
              prev' ⟨u.1 - 1, by have := u.2; omega⟩) =
          (fun u : Fin (idx + 1) => C.gateVal xy ⟨u.1, by have := u.2; omega⟩) := by
        funext u
        by_cases hu1 : u.1 < r₀.1
        · simp only [hu1, ↓reduceDIte]
          dsimp [prev']
          have hu_ih := ih u.1 (Nat.lt_of_lt_of_le hu1 hle)
            (Nat.lt_trans (Nat.lt_of_lt_of_le hu1 hle) hidx)
          simp only [hu1, ↓reduceDIte] at hu_ih
          exact hu_ih
        · simp only [hu1, ↓reduceDIte]
          by_cases hu2 : u.1 = r₀.1
          · simp only [hu2, ↓reduceDIte, hprev₀_eq]
            refine hCollapse.symm.trans ?_
            congr 1
          · simp only [hu2, ↓reduceDIte]
            dsimp [prev']
            have hsub_lt : u.1 - 1 < idx := by have := u.2; omega
            have hu_ih := ih (u.1 - 1) hsub_lt (Nat.lt_trans hsub_lt hidx)
            have hnot_lt : ¬ (u.1 - 1 < r₀.1) := by omega
            simp only [hnot_lt, ↓reduceDIte] at hu_ih
            refine hu_ih.trans ?_
            congr 1
            ext
            dsimp
            omega
      rw [hL_def, hR_def]
      have hL := eval_rewriteWire hle sub repl
        (C.leftIn ⟨idx + 1, by omega⟩) y prev'
      have hR := eval_rewriteWire hle sub repl
        (C.rightIn ⟨idx + 1, by omega⟩) y prev'
      dsimp only at hL hR
      change (rewriteWire hle sub repl (C.leftIn ⟨idx + 1, by omega⟩)).eval y prev' *
          (rewriteWire hle sub repl (C.rightIn ⟨idx + 1, by omega⟩)).eval y prev' = _
      rw [hL, hR, hprev_full]
      have hxy_eq :
          Sum.elim y (fun _ => sub.eval y (fun t => prev' ⟨t.1, Nat.lt_of_lt_of_le t.2 hle⟩)) =
          xy := by
        rw [hprev₀_eq]
      rw [hxy_eq]

lemma XorAndCircuit.eval_eliminateGateAt {J O : Type} [Fintype J]
    (C : XorAndCircuit (J ⊕ Unit) O) (r₀ : Fin C.numGates)
    (sub repl : WireComb J r₀.1)
    (hPrefix : ∀ j : Fin r₀.1,
      (C.leftIn ⟨j.1, Nat.lt_trans j.2 r₀.2⟩).inCoeff (Sum.inr ()) = 0 ∧
      (C.rightIn ⟨j.1, Nat.lt_trans j.2 r₀.2⟩).inCoeff (Sum.inr ()) = 0)
    (y : J → ZMod 2)
    (hCollapse :
      let prev₀ : Fin r₀.1 → ZMod 2 := fun j =>
        C.gateVal (Sum.elim y (fun _ => 0)) ⟨j.1, Nat.lt_trans j.2 r₀.2⟩
      C.gateVal (Sum.elim y (fun _ => sub.eval y prev₀)) r₀ = repl.eval y prev₀)
    (o : O) :
    let prev₀ : Fin r₀.1 → ZMod 2 := fun j =>
      C.gateVal (Sum.elim y (fun _ => 0)) ⟨j.1, Nat.lt_trans j.2 r₀.2⟩
    (C.eliminateGateAt r₀ sub repl).eval y o =
      C.eval (Sum.elim y (fun _ => sub.eval y prev₀)) o := by
  intro prev₀
  have hr₀_lt : r₀.1 < C.numGates := r₀.2
  let xy : J ⊕ Unit → ZMod 2 := Sum.elim y (fun _ => sub.eval y prev₀)
  let hle : r₀.1 ≤ C.numGates - 1 := by omega
  let hcast : C.numGates = (C.numGates - 1) + 1 := by omega
  let prev' : Fin (C.numGates - 1) → ZMod 2 := (C.eliminateGateAt r₀ sub repl).gateVal y
  change (rewriteWire hle sub repl ((C.outComb o).castGates hcast)).eval y prev' =
    (C.outComb o).eval xy (C.gateVal xy)
  have hOut := eval_rewriteWire hle sub repl ((C.outComb o).castGates hcast) y prev'
  dsimp only at hOut
  rw [hOut, WireComb.eval_castGates]
  have hprev₀_eq :
      (fun t : Fin r₀.1 => prev' ⟨t.1, Nat.lt_of_lt_of_le t.2 hle⟩) = prev₀ := by
    funext t
    dsimp [prev', prev₀]
    have ht := C.gateVal_eliminateGateAt r₀ sub repl hPrefix y hCollapse
      ⟨t.1, Nat.lt_of_lt_of_le t.2 hle⟩
    dsimp only at ht
    simp only [t.2, ↓reduceDIte] at ht
    exact ht.trans (C.prefix_gateVal_indep r₀ hPrefix y (sub.eval y prev₀) 0 t)
  have hxy_eq :
      Sum.elim y (fun _ => sub.eval y (fun t => prev' ⟨t.1, Nat.lt_of_lt_of_le t.2 hle⟩)) =
      xy := by
    rw [hprev₀_eq]
  rw [hxy_eq]
  congr 1
  funext u
  by_cases hu1 : u.1 < r₀.1
  · simp only [hu1, ↓reduceDIte]
    have ht := C.gateVal_eliminateGateAt r₀ sub repl hPrefix y hCollapse
      ⟨u.1, Nat.lt_of_lt_of_le hu1 hle⟩
    dsimp only at ht
    simp only [hu1, ↓reduceDIte] at ht
    exact ht
  · simp only [hu1, ↓reduceDIte]
    by_cases hu2 : u.1 = r₀.1
    · simp only [hu2, ↓reduceDIte, hprev₀_eq]
      refine hCollapse.symm.trans ?_
      congr 1
      ext
      exact hu2.symm
    · simp only [hu2, ↓reduceDIte]
      have hsub_lt : u.1 - 1 < C.numGates - 1 := by have := u.2; omega
      have ht := C.gateVal_eliminateGateAt r₀ sub repl hPrefix y hCollapse
        ⟨u.1 - 1, hsub_lt⟩
      dsimp only at ht
      have hnot_lt : ¬ (u.1 - 1 < r₀.1) := by omega
      simp only [hnot_lt, ↓reduceDIte] at ht
      refine ht.trans ?_
      congr 1
      ext
      dsimp
      omega

end TruthMines.Results.ReedMullerDefectPersistence
