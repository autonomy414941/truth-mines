/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ReedMullerDefectPersistence.Statement
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Topologically-First-Gate `{0, 1}`-Bifurcation and Polymonomial Direct-Sum Additivity

Proves `Claim.gatedMonomialBifurcationAndPolymonomialAdditivity`:
1. Universal arbitrary-degree gated-monomial lower bound
   `C_∧(g(u) + a(u) · ∏_{j < d} x_j) ≥ C_∧(g) + (d - 1)` for all `d ≥ 2` and `a ≠ 0`.
2. Exact arbitrary-degree polymonomial direct-sum additivity
   `C_∧(g(u) + ∑_{i < k} ∏_{j < d_i} x_{i, j}) = C_∧(g) + ∑_{i < k} (d_i - 1)` for all `d_i ≥ 2`.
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

/-- Shift gate indices right by `offset`. -/
def WireComb.shiftGatesRight (offset : ℕ) {I : Type} {k : ℕ}
    (w : WireComb I k) : WireComb I (offset + k) where
  const := w.const
  inCoeff := w.inCoeff
  gateCoeff := fun t =>
    if h : offset ≤ t.1 then
      w.gateCoeff ⟨t.1 - offset, by omega⟩
    else 0

lemma WireComb.eval_shiftGatesRight (offset : ℕ) {I : Type} [Fintype I] {k : ℕ}
    (w : WireComb I k) (x : I → ZMod 2) (g : Fin (offset + k) → ZMod 2) :
    (w.shiftGatesRight offset).eval x g =
      w.eval x (fun j => g ⟨offset + j.1, Nat.add_lt_add_left j.2 offset⟩) := by
  unfold WireComb.eval WireComb.shiftGatesRight
  congr 1
  rw [Fin.sum_univ_add]
  have hleft :
      (∑ j : Fin offset,
        (if h : offset ≤ (Fin.castAdd k j).1 then
          w.gateCoeff ⟨(Fin.castAdd k j).1 - offset, by omega⟩ else 0) *
          g (Fin.castAdd k j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : ¬ (offset ≤ (Fin.castAdd k j).1) := Nat.not_le_of_lt j.2
    simp only [hnot, ↓reduceDIte, zero_mul]
  have hright :
      (∑ j : Fin k,
        (if h : offset ≤ (Fin.natAdd offset j).1 then
          w.gateCoeff ⟨(Fin.natAdd offset j).1 - offset, by omega⟩ else 0) *
          g (Fin.natAdd offset j)) =
      ∑ j : Fin k, w.gateCoeff j * g ⟨offset + j.1, Nat.add_lt_add_left j.2 offset⟩ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hle : offset ≤ (Fin.natAdd offset j).1 := by
      simp only [Fin.val_natAdd]
      exact Nat.le_add_right offset j.1
    simp only [hle, ↓reduceDIte]
    have hj1 : (⟨(Fin.natAdd offset j).1 - offset, by omega⟩ : Fin k) = j := by
      ext
      simp
    have hj2 : Fin.natAdd offset j = ⟨offset + j.1, Nat.add_lt_add_left j.2 offset⟩ := by
      ext
      simp
    rw [hj1, hj2]
  rw [hleft, hright, zero_add]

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

/-- Zero-gate circuit outputting constant `c : ZMod 2`. -/
def constCircuit (I : Type) (c : ZMod 2) : XorAndCircuit I Unit where
  numGates := 0
  leftIn := fun r => Fin.elim0 r
  rightIn := fun r => Fin.elim0 r
  outComb := fun _ =>
    { const := c
      inCoeff := fun _ => 0
      gateCoeff := fun r => Fin.elim0 r }

lemma eval_constCircuit {I : Type} [Fintype I] (c : ZMod 2) (x : I → ZMod 2) :
    (constCircuit I c).eval x () = c := by
  unfold XorAndCircuit.eval
  have hoc : (constCircuit I c).outComb () =
      { const := c, inCoeff := fun _ => 0, gateCoeff := fun r => Fin.elim0 r } := rfl
  rw [hoc]
  unfold WireComb.eval
  have hg0 : (∑ j : Fin (constCircuit I c).numGates,
      (Fin.elim0 j : ZMod 2) * (constCircuit I c).gateVal x j) = 0 :=
    Finset.sum_eq_zero fun j _ => Fin.elim0 j
  dsimp only
  rw [hg0]
  simp

/-- Zero-gate circuit outputting `1 + b + x i` (`1` if `x i = b`, `0` otherwise). -/
def varLitCircuit {I : Type} [DecidableEq I] (i₀ : I) (b : ZMod 2) : XorAndCircuit I Unit where
  numGates := 0
  leftIn := fun r => Fin.elim0 r
  rightIn := fun r => Fin.elim0 r
  outComb := fun _ =>
    { const := 1 + b
      inCoeff := Pi.single i₀ 1
      gateCoeff := fun r => Fin.elim0 r }

lemma eval_varLitCircuit {I : Type} [Fintype I] [DecidableEq I]
    (i₀ : I) (b : ZMod 2) (x : I → ZMod 2) :
    (varLitCircuit i₀ b).eval x () = 1 + b + x i₀ := by
  unfold XorAndCircuit.eval
  have hoc : (varLitCircuit i₀ b).outComb () =
      { const := 1 + b, inCoeff := Pi.single i₀ 1, gateCoeff := fun r => Fin.elim0 r } := rfl
  rw [hoc]
  unfold WireComb.eval
  have hg0 : (∑ j : Fin (varLitCircuit i₀ b).numGates,
      (Fin.elim0 j : ZMod 2) * (varLitCircuit i₀ b).gateVal x j) = 0 :=
    Finset.sum_eq_zero fun j _ => Fin.elim0 j
  dsimp only
  rw [hg0]
  simp [Pi.single_apply]

/-- `XOR` sum of two single-output `{∧, ⊕, 1}`-DAG circuits with `C₁.numGates + C₂.numGates`
`AND` gates. -/
def xorCircuits {I : Type} (C₁ C₂ : XorAndCircuit I Unit) : XorAndCircuit I Unit where
  numGates := C₁.numGates + C₂.numGates
  leftIn := fun r =>
    if hr : r.1 < C₁.numGates then
      C₁.leftIn ⟨r.1, hr⟩
    else
      ((C₂.leftIn ⟨r.1 - C₁.numGates, by omega⟩).shiftGatesRight C₁.numGates).castGates
        (Nat.add_sub_of_le (Nat.le_of_not_lt hr))
  rightIn := fun r =>
    if hr : r.1 < C₁.numGates then
      C₁.rightIn ⟨r.1, hr⟩
    else
      ((C₂.rightIn ⟨r.1 - C₁.numGates, by omega⟩).shiftGatesRight C₁.numGates).castGates
        (Nat.add_sub_of_le (Nat.le_of_not_lt hr))
  outComb := fun _ =>
    ((C₁.outComb ()).padGatesRight C₂.numGates).add
      ((C₂.outComb ()).shiftGatesRight C₁.numGates)

lemma gateVal_xorCircuits_left {I : Type} [Fintype I]
    (C₁ C₂ : XorAndCircuit I Unit) (x : I → ZMod 2) :
    ∀ r : Fin C₁.numGates,
      (xorCircuits C₁ C₂).gateVal x
        ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.le_add_right _ _)⟩ = C₁.gateVal x r := by
  intro ⟨r, hr⟩
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hr_both : r < (xorCircuits C₁ C₂).numGates :=
      Nat.lt_of_lt_of_le hr (Nat.le_add_right _ _)
    change (xorCircuits C₁ C₂).gateVal x ⟨r, hr_both⟩ = C₁.gateVal x ⟨r, hr⟩
    rw [(xorCircuits C₁ C₂).gateVal_eq, C₁.gateVal_eq]
    have hL : (xorCircuits C₁ C₂).leftIn ⟨r, hr_both⟩ = C₁.leftIn ⟨r, hr⟩ := by
      simp [xorCircuits, hr]
    have hR : (xorCircuits C₁ C₂).rightIn ⟨r, hr_both⟩ = C₁.rightIn ⟨r, hr⟩ := by
      simp [xorCircuits, hr]
    have hprev :
        (fun j : Fin r =>
          (xorCircuits C₁ C₂).gateVal x ⟨j.1, Nat.lt_trans j.2 hr_both⟩) =
        (fun j : Fin r => C₁.gateVal x ⟨j.1, Nat.lt_trans j.2 hr⟩) := by
      funext j
      exact ih j.1 j.2 (Nat.lt_trans j.2 hr)
    rw [hL, hR, hprev]

lemma gateVal_xorCircuits_right {I : Type} [Fintype I]
    (C₁ C₂ : XorAndCircuit I Unit) (x : I → ZMod 2) :
    ∀ r : Fin C₂.numGates,
      (xorCircuits C₁ C₂).gateVal x
        ⟨C₁.numGates + r.1, Nat.add_lt_add_left r.2 C₁.numGates⟩ = C₂.gateVal x r := by
  intro ⟨r, hr⟩
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hr_both : C₁.numGates + r < (xorCircuits C₁ C₂).numGates :=
      Nat.add_lt_add_left hr C₁.numGates
    let r' : Fin C₂.numGates := ⟨C₁.numGates + r - C₁.numGates, by omega⟩
    have hr'_eq : r' = ⟨r, hr⟩ := by
      ext
      exact Nat.add_sub_cancel_left C₁.numGates r
    change (xorCircuits C₁ C₂).gateVal x ⟨C₁.numGates + r, hr_both⟩ = C₂.gateVal x ⟨r, hr⟩
    rw [← hr'_eq]
    rw [(xorCircuits C₁ C₂).gateVal_eq, C₂.gateVal_eq]
    have hnot : ¬ (C₁.numGates + r < C₁.numGates) := by omega
    have hL :
        (xorCircuits C₁ C₂).leftIn ⟨C₁.numGates + r, hr_both⟩ =
        ((C₂.leftIn r').shiftGatesRight C₁.numGates).castGates
          (Nat.add_sub_of_le (Nat.le_of_not_lt hnot)) := by
      simp [xorCircuits, hnot, r']
    have hR :
        (xorCircuits C₁ C₂).rightIn ⟨C₁.numGates + r, hr_both⟩ =
        ((C₂.rightIn r').shiftGatesRight C₁.numGates).castGates
          (Nat.add_sub_of_le (Nat.le_of_not_lt hnot)) := by
      simp [xorCircuits, hnot, r']
    rw [hL, hR, WireComb.eval_castGates, WireComb.eval_castGates,
      WireComb.eval_shiftGatesRight, WireComb.eval_shiftGatesRight]
    have hprev :
        (fun j : Fin r'.1 =>
          (xorCircuits C₁ C₂).gateVal x
            ⟨C₁.numGates + j.1, Nat.lt_trans (by have hj2 := j.2; dsimp [r'] at hj2; omega) hr_both⟩) =
        (fun j : Fin r'.1 => C₂.gateVal x ⟨j.1, Nat.lt_trans j.2 r'.2⟩) := by
      funext j
      have hj_lt : j.1 < r := by
        have hj2 := j.2
        dsimp [r'] at hj2
        omega
      exact ih j.1 hj_lt (Nat.lt_trans hj_lt hr)
    rw [hprev]

lemma eval_xorCircuits {I : Type} [Fintype I]
    (C₁ C₂ : XorAndCircuit I Unit) (x : I → ZMod 2) :
    (xorCircuits C₁ C₂).eval x () = C₁.eval x () + C₂.eval x () := by
  let gv : Fin (C₁.numGates + C₂.numGates) → ZMod 2 := (xorCircuits C₁ C₂).gateVal x
  change (((C₁.outComb ()).padGatesRight C₂.numGates).add
    ((C₂.outComb ()).shiftGatesRight C₁.numGates)).eval x gv = _
  rw [WireComb.eval_add, WireComb.eval_padGatesRight, WireComb.eval_shiftGatesRight]
  have h1 :
      (fun j : Fin C₁.numGates =>
        gv ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _)⟩) = C₁.gateVal x := by
    funext j
    exact gateVal_xorCircuits_left C₁ C₂ x j
  have h2 :
      (fun j : Fin C₂.numGates =>
        gv ⟨C₁.numGates + j.1, Nat.add_lt_add_left j.2 C₁.numGates⟩) = C₂.gateVal x := by
    funext j
    exact gateVal_xorCircuits_right C₁ C₂ x j
  rw [h1, h2]
  rfl

/-- `AND` product of two single-output `{∧, ⊕, 1}`-DAG circuits using
`C₁.numGates + C₂.numGates + 1` `AND` gates. -/
def andCircuits {I : Type} [DecidableEq I]
    (C₁ C₂ : XorAndCircuit I Unit) : XorAndCircuit I Unit :=
  let base := xorCircuits C₁ C₂
  { numGates := base.numGates + 1
    leftIn := fun r =>
      if hr : r.1 < base.numGates then
        base.leftIn ⟨r.1, hr⟩
      else
        ((C₁.outComb ()).padGatesRight C₂.numGates).castGates (by
          have : r.1 = base.numGates := by omega
          exact this.symm)
    rightIn := fun r =>
      if hr : r.1 < base.numGates then
        base.rightIn ⟨r.1, hr⟩
      else
        ((C₂.outComb ()).shiftGatesRight C₁.numGates).castGates (by
          have : r.1 = base.numGates := by omega
          exact this.symm)
    outComb := fun _ =>
      { const := 0
        inCoeff := fun _ => 0
        gateCoeff := Pi.single ⟨base.numGates, Nat.lt_succ_self _⟩ 1 } }

lemma gateVal_andCircuits_prefix {I : Type} [Fintype I] [DecidableEq I]
    (C₁ C₂ : XorAndCircuit I Unit) (x : I → ZMod 2) :
    ∀ r : Fin (C₁.numGates + C₂.numGates),
      (andCircuits C₁ C₂).gateVal x ⟨r.1, Nat.lt_succ_of_lt r.2⟩ =
        (xorCircuits C₁ C₂).gateVal x r := by
  intro ⟨r, hr⟩
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hr' : r < (xorCircuits C₁ C₂).numGates := hr
    have hr_and : r < (andCircuits C₁ C₂).numGates := Nat.lt_succ_of_lt hr
    change (andCircuits C₁ C₂).gateVal x ⟨r, hr_and⟩ = (xorCircuits C₁ C₂).gateVal x ⟨r, hr'⟩
    rw [(andCircuits C₁ C₂).gateVal_eq, (xorCircuits C₁ C₂).gateVal_eq]
    have hL : (andCircuits C₁ C₂).leftIn ⟨r, hr_and⟩ = (xorCircuits C₁ C₂).leftIn ⟨r, hr'⟩ := by
      simp [andCircuits, hr']
    have hR : (andCircuits C₁ C₂).rightIn ⟨r, hr_and⟩ = (xorCircuits C₁ C₂).rightIn ⟨r, hr'⟩ := by
      simp [andCircuits, hr']
    have hprev :
        (fun j : Fin r =>
          (andCircuits C₁ C₂).gateVal x ⟨j.1, Nat.lt_trans j.2 hr_and⟩) =
        (fun j : Fin r => (xorCircuits C₁ C₂).gateVal x ⟨j.1, Nat.lt_trans j.2 hr'⟩) := by
      funext j
      exact ih j.1 j.2 (Nat.lt_trans j.2 hr)
    rw [hL, hR, hprev]

lemma eval_andCircuits {I : Type} [Fintype I] [DecidableEq I]
    (C₁ C₂ : XorAndCircuit I Unit) (x : I → ZMod 2) :
    (andCircuits C₁ C₂).eval x () = C₁.eval x () * C₂.eval x () := by
  have hnum_and : (andCircuits C₁ C₂).numGates = C₁.numGates + C₂.numGates + 1 := rfl
  let topAnd : Fin (andCircuits C₁ C₂).numGates :=
    ⟨C₁.numGates + C₂.numGates, Nat.lt_succ_self _⟩
  let topCoeff : Fin (andCircuits C₁ C₂).numGates → ZMod 2 := Pi.single topAnd 1
  have hout :
      (andCircuits C₁ C₂).eval x () = (andCircuits C₁ C₂).gateVal x topAnd := by
    unfold XorAndCircuit.eval
    have hoc : (andCircuits C₁ C₂).outComb () =
        { const := 0, inCoeff := fun _ => 0, gateCoeff := topCoeff } := rfl
    rw [hoc]
    unfold WireComb.eval
    dsimp only
    rw [Fintype.sum_eq_single topAnd]
    · simp [topCoeff]
    · intro j hj
      simp [topCoeff, Pi.single_eq_of_ne hj]
  rw [hout]
  rw [(andCircuits C₁ C₂).gateVal_eq]
  have hnot : ¬ (C₁.numGates + C₂.numGates < (xorCircuits C₁ C₂).numGates) := Nat.lt_irrefl _
  have hL :
      (andCircuits C₁ C₂).leftIn topAnd = (C₁.outComb ()).padGatesRight C₂.numGates := by
    simp [andCircuits, topAnd, hnot, WireComb.castGates]
  have hR :
      (andCircuits C₁ C₂).rightIn topAnd = (C₂.outComb ()).shiftGatesRight C₁.numGates := by
    simp [andCircuits, topAnd, hnot, WireComb.castGates]
  rw [hL, hR, WireComb.eval_padGatesRight, WireComb.eval_shiftGatesRight]
  have h1 :
      (fun j : Fin C₁.numGates =>
        (andCircuits C₁ C₂).gateVal x ⟨j.1, by rw [hnum_and]; have := j.2; omega⟩) =
      C₁.gateVal x := by
    funext j
    rw [gateVal_andCircuits_prefix C₁ C₂ x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _)⟩]
    exact gateVal_xorCircuits_left C₁ C₂ x j
  have h2 :
      (fun j : Fin C₂.numGates =>
        (andCircuits C₁ C₂).gateVal x ⟨C₁.numGates + j.1, by rw [hnum_and]; have := j.2; omega⟩) =
      C₂.gateVal x := by
    funext j
    rw [gateVal_andCircuits_prefix C₁ C₂ x ⟨C₁.numGates + j.1, Nat.add_lt_add_left j.2 _⟩]
    exact gateVal_xorCircuits_right C₁ C₂ x j
  rw [h1, h2]
  rfl

/-- List product of single-output circuits using `andCircuits`, starting from `constCircuit I 1`. -/
def listProdCircuit {I : Type} [DecidableEq I] :
    List (XorAndCircuit I Unit) → XorAndCircuit I Unit
  | [] => constCircuit I 1
  | C :: Cs => andCircuits C (listProdCircuit Cs)

lemma eval_listProdCircuit {I : Type} [Fintype I] [DecidableEq I]
    (Cs : List (XorAndCircuit I Unit)) (x : I → ZMod 2) :
    (listProdCircuit Cs).eval x () = (Cs.map fun C => C.eval x ()).prod := by
  induction Cs with
  | nil =>
    simp [listProdCircuit, eval_constCircuit]
  | cons C Cs ih =>
    simp [listProdCircuit, eval_andCircuits, ih]

/-- List `XOR` sum of single-output circuits using `xorCircuits`, starting from
`constCircuit I 0`. -/
def listSumCircuit {I : Type} :
    List (XorAndCircuit I Unit) → XorAndCircuit I Unit
  | [] => constCircuit I 0
  | C :: Cs => xorCircuits C (listSumCircuit Cs)

lemma eval_listSumCircuit {I : Type} [Fintype I]
    (Cs : List (XorAndCircuit I Unit)) (x : I → ZMod 2) :
    (listSumCircuit Cs).eval x () = (Cs.map fun C => C.eval x ()).sum := by
  induction Cs with
  | nil =>
    simp [listSumCircuit, eval_constCircuit]
  | cons C Cs ih =>
    simp [listSumCircuit, eval_xorCircuits, ih]

lemma list_sum_ite_nodup {α : Type} [DecidableEq α] (g : α → ZMod 2) (x : α) :
    ∀ {l : List α}, l.Nodup →
      (l.map fun a => if x = a then g a else 0).sum = if x ∈ l then g x else 0
  | [], _ => by simp
  | a :: tl, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, list_sum_ite_nodup g x hnd.2, List.mem_cons]
    by_cases hxa : x = a
    · subst hxa
      simp [hnd.1]
    · simp [hxa]

/-- Every Boolean function `f : (I → ZMod 2) → ZMod 2` on a finite domain `[Fintype I]` is
computed by some `{∧, ⊕, 1}`-DAG circuit (via its minterm `XOR` expansion). -/
lemma exists_circuit_single {I : Type} [Fintype I]
    (f : (I → ZMod 2) → ZMod 2) :
    ∃ C : XorAndCircuit I Unit, C.Computes (fun x _ => f x) := by
  classical
  let elemsI : List I := Finset.univ.toList
  let pointCirc : (I → ZMod 2) → XorAndCircuit I Unit := fun a =>
    andCircuits (constCircuit I (f a))
      (listProdCircuit (elemsI.map fun i => varLitCircuit i (a i)))
  have hpoint : ∀ (a x : I → ZMod 2),
      (pointCirc a).eval x () = if x = a then f a else 0 := by
    intro a x
    dsimp [pointCirc]
    rw [eval_andCircuits, eval_constCircuit, eval_listProdCircuit, List.map_map]
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte]
      have hones :
          (elemsI.map ((fun C : XorAndCircuit I Unit => C.eval x ()) ∘
            fun i => varLitCircuit i (x i))) =
          elemsI.map (fun _ => (1 : ZMod 2)) := by
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_apply, eval_varLitCircuit]
        have hself : x i + x i = 0 := zmod2_add_self (x i)
        calc
          1 + x i + x i = 1 + (x i + x i) := by ring
          _ = 1 := by rw [hself, add_zero]
      rw [hones]
      have hprod1 : (elemsI.map fun _ => (1 : ZMod 2)).prod = 1 := by
        induction elemsI with
        | nil => rfl
        | cons _ _ _ => simp
      rw [hprod1, mul_one]
    · simp only [hxa, ↓reduceIte]
      have hex : ∃ i : I, x i ≠ a i := by
        by_contra h
        apply hxa
        funext i
        by_contra hne
        exact h ⟨i, hne⟩
      rcases hex with ⟨i₀, hi₀⟩
      have hmem : (0 : ZMod 2) ∈
          elemsI.map ((fun C : XorAndCircuit I Unit => C.eval x ()) ∘
            fun i => varLitCircuit i (a i)) := by
        rw [List.mem_map]
        refine ⟨i₀, Finset.mem_toList.mpr (Finset.mem_univ i₀), ?_⟩
        simp only [Function.comp_apply, eval_varLitCircuit]
        rcases zmod2_eq_zero_or_one (x i₀) with hx | hx <;>
          rcases zmod2_eq_zero_or_one (a i₀) with ha | ha
        · exfalso; exact hi₀ (hx.trans ha.symm)
        · rw [hx, ha]; decide
        · rw [hx, ha]; decide
        · exfalso; exact hi₀ (hx.trans ha.symm)
      rw [List.prod_eq_zero hmem, mul_zero]
  let allPts : List (I → ZMod 2) := Finset.univ.toList
  refine ⟨listSumCircuit (allPts.map pointCirc), ?_⟩
  intro x u
  cases u
  rw [eval_listSumCircuit, List.map_map]
  have hmap :
      allPts.map ((fun C : XorAndCircuit I Unit => C.eval x ()) ∘ pointCirc) =
      allPts.map (fun a => if x = a then f a else 0) := by
    refine List.map_congr_left fun a _ => ?_
    exact hpoint a x
  rw [hmap, list_sum_ite_nodup f x (Finset.nodup_toList _)]
  have hxmem : x ∈ Finset.univ.toList := Finset.mem_toList.mpr (Finset.mem_univ x)
  simp only [hxmem, ↓reduceIte]

lemma MCLe_multComplexitySingle {I : Type} [Fintype I]
    (f : (I → ZMod 2) → ZMod 2) :
    MCLe (fun x (_ : Unit) => f x) (multComplexitySingle f) := by
  rcases exists_circuit_single f with ⟨C, hC⟩
  have hne : {s : ℕ | MCLe (fun x (_ : Unit) => f x) s}.Nonempty :=
    ⟨C.numGates, ⟨C, le_rfl, hC⟩⟩
  exact Nat.sInf_mem hne

lemma multComplexitySingle_le {I : Type} [Fintype I]
    {f : (I → ZMod 2) → ZMod 2} {s : ℕ}
    (hs : MCLe (fun x (_ : Unit) => f x) s) :
    multComplexitySingle f ≤ s :=
  Nat.sInf_le hs

lemma le_multComplexitySingle {I : Type} [Fintype I]
    {f : (I → ZMod 2) → ZMod 2} {b : ℕ}
    (hb : ∀ C : XorAndCircuit I Unit, C.Computes (fun x _ => f x) → b ≤ C.numGates) :
    b ≤ multComplexitySingle f := by
  rcases MCLe_multComplexitySingle f with ⟨C, hCs, hC⟩
  exact le_trans (hb C hC) hCs

/-- Chain `{∧, ⊕, 1}`-DAG circuit on `Fin (m + 1)` computing `∏_{j < m + 1} x_j` with `m` `AND`
gates. -/
def conjunctionSuccCircuit : (m : ℕ) → XorAndCircuit (Fin (m + 1)) Unit
  | 0 => varLitCircuit 0 1
  | m + 1 =>
    let prev := (conjunctionSuccCircuit m).substInputs
      (fun j : Fin (m + 1) => Sum.inr j.castSucc)
    let lastVar := varLitCircuit (Fin.last (m + 1)) 1
    andCircuits prev lastVar

lemma numGates_conjunctionSuccCircuit :
    ∀ m : ℕ, (conjunctionSuccCircuit m).numGates = m
  | 0 => rfl
  | m + 1 => by
    simp [conjunctionSuccCircuit, andCircuits, xorCircuits, XorAndCircuit.substInputs,
      varLitCircuit, numGates_conjunctionSuccCircuit m]

lemma eval_conjunctionSuccCircuit :
    ∀ (m : ℕ) (x : Fin (m + 1) → ZMod 2),
      (conjunctionSuccCircuit m).eval x () = ∏ j : Fin (m + 1), x j
  | 0, x => by
    rw [conjunctionSuccCircuit, eval_varLitCircuit]
    have h1 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h1, zero_add, Fin.prod_univ_one]
  | m + 1, x => by
    simp only [conjunctionSuccCircuit, eval_andCircuits, XorAndCircuit.eval_substInputs,
      eval_varLitCircuit]
    have h1 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h1, zero_add]
    have hsub : (fun j : Fin (m + 1) => Sum.elim id x (Sum.inr j.castSucc)) =
        (fun j : Fin (m + 1) => x j.castSucc) := rfl
    rw [hsub, eval_conjunctionSuccCircuit m, ← Fin.prod_univ_castSucc]

/-! ## One-Variable Topological Gate Elimination -/

/-- Swap the left and right operand wires of gate `r₀`, preserving `numGates` and `.eval`. -/
def XorAndCircuit.swapGateOperands {I O : Type} (C : XorAndCircuit I O)
    (r₀ : Fin C.numGates) : XorAndCircuit I O where
  numGates := C.numGates
  leftIn := fun r => if h : r = r₀ then h ▸ C.rightIn r₀ else C.leftIn r
  rightIn := fun r => if h : r = r₀ then h ▸ C.leftIn r₀ else C.rightIn r
  outComb := C.outComb

lemma XorAndCircuit.gateVal_swapGateOperands {I O : Type} [Fintype I]
    (C : XorAndCircuit I O) (r₀ : Fin C.numGates) (x : I → ZMod 2) :
    ∀ r : Fin C.numGates, (C.swapGateOperands r₀).gateVal x r = C.gateVal x r := by
  intro ⟨r, hr⟩
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hr' : r < (C.swapGateOperands r₀).numGates := hr
    change (C.swapGateOperands r₀).gateVal x ⟨r, hr'⟩ = C.gateVal x ⟨r, hr⟩
    rw [(C.swapGateOperands r₀).gateVal_eq, C.gateVal_eq]
    have hprev :
        (fun j : Fin r => (C.swapGateOperands r₀).gateVal x ⟨j.1, Nat.lt_trans j.2 hr'⟩) =
        (fun j : Fin r => C.gateVal x ⟨j.1, Nat.lt_trans j.2 hr⟩) := by
      funext j
      exact ih j.1 j.2 (Nat.lt_trans j.2 hr)
    rw [hprev]
    by_cases hEq : (⟨r, hr⟩ : Fin C.numGates) = r₀
    · cases hEq
      have hL : (C.swapGateOperands ⟨r, hr⟩).leftIn ⟨r, hr'⟩ = C.rightIn ⟨r, hr⟩ := by
        simp [XorAndCircuit.swapGateOperands]
      have hR : (C.swapGateOperands ⟨r, hr⟩).rightIn ⟨r, hr'⟩ = C.leftIn ⟨r, hr⟩ := by
        simp [XorAndCircuit.swapGateOperands]
      rw [hL, hR, mul_comm]
    · have hL : (C.swapGateOperands r₀).leftIn ⟨r, hr'⟩ = C.leftIn ⟨r, hr⟩ := by
        change (if h : (⟨r, hr⟩ : Fin C.numGates) = r₀ then h ▸ C.rightIn r₀ else C.leftIn ⟨r, hr⟩) =
          C.leftIn ⟨r, hr⟩
        simp only [hEq, ↓reduceDIte]
      have hR : (C.swapGateOperands r₀).rightIn ⟨r, hr'⟩ = C.rightIn ⟨r, hr⟩ := by
        change (if h : (⟨r, hr⟩ : Fin C.numGates) = r₀ then h ▸ C.leftIn r₀ else C.rightIn ⟨r, hr⟩) =
          C.rightIn ⟨r, hr⟩
        simp only [hEq, ↓reduceDIte]
      rw [hL, hR]

lemma XorAndCircuit.eval_swapGateOperands {I O : Type} [Fintype I]
    (C : XorAndCircuit I O) (r₀ : Fin C.numGates) (x : I → ZMod 2) (o : O) :
    (C.swapGateOperands r₀).eval x o = C.eval x o := by
  unfold XorAndCircuit.eval
  have hg : (C.swapGateOperands r₀).gateVal x = C.gateVal x := by
    funext r
    exact C.gateVal_swapGateOperands r₀ x r
  change (C.outComb o).eval x ((C.swapGateOperands r₀).gateVal x) = _
  rw [hg]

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

/-! ## Bijective Input Reindexing (`comapEquiv`) -/

/-- Pull back primary inputs of a wire combination along an equivalence `e : I' ≃ I`. -/
def WireComb.comapEquiv {I I' : Type} {k : ℕ}
    (e : I' ≃ I) (w : WireComb I k) : WireComb I' k where
  const := w.const
  inCoeff := w.inCoeff ∘ e
  gateCoeff := w.gateCoeff

lemma WireComb.eval_comapEquiv {I I' : Type} [Fintype I] [Fintype I'] {k : ℕ}
    (e : I' ≃ I) (w : WireComb I k) (x' : I' → ZMod 2) (g : Fin k → ZMod 2) :
    (w.comapEquiv e).eval x' g = w.eval (x' ∘ e.symm) g := by
  unfold WireComb.eval WireComb.comapEquiv
  dsimp only [Function.comp_apply]
  congr 2
  have h1 :
      (∑ i' : I', w.inCoeff (e i') * x' i') =
        ∑ i' : I', w.inCoeff (e i') * x' (e.symm (e i')) := by
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp
  rw [h1]
  exact Equiv.sum_comp e (fun i => w.inCoeff i * x' (e.symm i))

/-- Pull back primary inputs of a circuit along an equivalence `e : I' ≃ I`. -/
def XorAndCircuit.comapEquiv {I I' O : Type}
    (e : I' ≃ I) (C : XorAndCircuit I O) : XorAndCircuit I' O where
  numGates := C.numGates
  leftIn := fun r => (C.leftIn r).comapEquiv e
  rightIn := fun r => (C.rightIn r).comapEquiv e
  outComb := fun o => (C.outComb o).comapEquiv e

lemma XorAndCircuit.gateVal_comapEquiv {I I' O : Type} [Fintype I] [Fintype I']
    (e : I' ≃ I) (C : XorAndCircuit I O) (x' : I' → ZMod 2) :
    ∀ r : Fin C.numGates,
      (C.comapEquiv e).gateVal x' r = C.gateVal (x' ∘ e.symm) r := by
  intro ⟨r, hr⟩
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hr' : r < (C.comapEquiv e).numGates := hr
    change (C.comapEquiv e).gateVal x' ⟨r, hr'⟩ = C.gateVal (x' ∘ e.symm) ⟨r, hr⟩
    rw [(C.comapEquiv e).gateVal_eq, C.gateVal_eq]
    have hL : (C.comapEquiv e).leftIn ⟨r, hr'⟩ = (C.leftIn ⟨r, hr⟩).comapEquiv e := rfl
    have hR : (C.comapEquiv e).rightIn ⟨r, hr'⟩ = (C.rightIn ⟨r, hr⟩).comapEquiv e := rfl
    rw [hL, hR, WireComb.eval_comapEquiv, WireComb.eval_comapEquiv]
    have hprev :
        (fun j : Fin r => (C.comapEquiv e).gateVal x' ⟨j.1, Nat.lt_trans j.2 hr'⟩) =
        (fun j : Fin r => C.gateVal (x' ∘ e.symm) ⟨j.1, Nat.lt_trans j.2 hr⟩) := by
      funext j
      exact ih j.1 j.2 (Nat.lt_trans j.2 hr)
    rw [hprev]

lemma XorAndCircuit.eval_comapEquiv {I I' O : Type} [Fintype I] [Fintype I']
    (e : I' ≃ I) (C : XorAndCircuit I O) (x' : I' → ZMod 2) (o : O) :
    (C.comapEquiv e).eval x' o = C.eval (x' ∘ e.symm) o := by
  unfold XorAndCircuit.eval
  have hg : (C.comapEquiv e).gateVal x' = C.gateVal (x' ∘ e.symm) := by
    funext r
    exact C.gateVal_comapEquiv e x' r
  change ((C.outComb o).comapEquiv e).eval x' ((C.comapEquiv e).gateVal x') = _
  rw [hg, WireComb.eval_comapEquiv]

/-! ## Topologically-First-Gate `{0, 1}`-Bifurcation Theorem -/

/-- Equivalence `(U ⊕ Fin m) ⊕ Unit ≃ U ⊕ Fin (m + 1)` isolating coordinate `j₀ : Fin (m + 1)` at
`Sum.inr ()` and mapping `Sum.inl (Sum.inr t)` to `Sum.inr (j₀.succAbove t)`. -/
def splitFinEquiv (U : Type) {m : ℕ} (j₀ : Fin (m + 1)) :
    (U ⊕ Fin m) ⊕ Unit ≃ U ⊕ Fin (m + 1) where
  toFun
    | Sum.inl (Sum.inl u) => Sum.inl u
    | Sum.inl (Sum.inr t) => Sum.inr (j₀.succAbove t)
    | Sum.inr () => Sum.inr j₀
  invFun
    | Sum.inl u => Sum.inl (Sum.inl u)
    | Sum.inr j =>
      if h : j.1 < j₀.1 then
        Sum.inl (Sum.inr ⟨j.1, by have := j₀.2; omega⟩)
      else if hEq : j = j₀ then
        Sum.inr ()
      else
        Sum.inl (Sum.inr ⟨j.1 - 1, by
          have hj := j.2
          have hne : j.1 ≠ j₀.1 := fun hv => hEq (Fin.ext hv)
          omega⟩)
  left_inv x := by
    rcases x with (u | t) | ⟨⟩
    · rfl
    · by_cases ht : t.1 < j₀.1
      · have hsa : j₀.succAbove t = ⟨t.1, Nat.lt_succ_of_lt t.2⟩ := by
          rw [Fin.succAbove_of_castSucc_lt]
          · rfl
          · exact ht
        simp [hsa, ht]
      · have hsa : j₀.succAbove t = ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ := by
          rw [Fin.succAbove_of_le_castSucc]
          · rfl
          · exact Nat.le_of_not_lt ht
        have hnot_lt : ¬ (t.1 + 1 < j₀.1) := by omega
        have hne : (⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ : Fin (m + 1)) ≠ j₀ := by
          intro hEq
          have : t.1 + 1 = j₀.1 := congrArg Fin.val hEq
          omega
        simp [hsa, hnot_lt, hne]
    · simp
  right_inv y := by
    rcases y with u | j
    · rfl
    · by_cases hj : j.1 < j₀.1
      · simp only [hj, ↓reduceDIte]
        have ht_lt : (⟨j.1, by have := j₀.2; omega⟩ : Fin m).1 < j₀.1 := hj
        have hsa :
            j₀.succAbove ⟨j.1, by have := j₀.2; omega⟩ = j := by
          rw [Fin.succAbove_of_castSucc_lt]
          · rfl
          · exact ht_lt
        simp [hsa]
      · simp only [hj, ↓reduceDIte]
        by_cases hEq : j = j₀
        · subst hEq
          simp
        · simp only [hEq, ↓reduceDIte]
          have hne_val : j.1 ≠ j₀.1 := fun hv => hEq (Fin.ext hv)
          have hge : j₀.1 ≤ j.1 - 1 := by omega
          have hsa :
              j₀.succAbove ⟨j.1 - 1, by have := j.2; omega⟩ = j := by
            rw [Fin.succAbove_of_le_castSucc]
            · ext
              dsimp
              omega
            · exact hge
          simp [hsa]

@[simp]
lemma splitFinEquiv_inl_inl {U : Type} {m : ℕ} (j₀ : Fin (m + 1)) (u : U) :
    splitFinEquiv U j₀ (Sum.inl (Sum.inl u)) = Sum.inl u := rfl

@[simp]
lemma splitFinEquiv_inl_inr {U : Type} {m : ℕ} (j₀ : Fin (m + 1)) (t : Fin m) :
    splitFinEquiv U j₀ (Sum.inl (Sum.inr t)) = Sum.inr (j₀.succAbove t) := rfl

@[simp]
lemma splitFinEquiv_inr {U : Type} {m : ℕ} (j₀ : Fin (m + 1)) (u : Unit) :
    splitFinEquiv U j₀ (Sum.inr u) = Sum.inr j₀ := by
  cases u
  rfl

/-- Boolean idempotence product collapse: multiplying an affine form in `x'` by the full conjunction
`∏ t, x' t` collapses every `x' t` in the factor to `1`. -/
lemma zmod2_affine_mul_conjunction {m : ℕ} (c₀ : ZMod 2) (c : Fin m → ZMod 2)
    (x' : Fin m → ZMod 2) :
    (c₀ + ∑ t : Fin m, c t * x' t) * (∏ t : Fin m, x' t) =
      (c₀ + ∑ t : Fin m, c t) * (∏ t : Fin m, x' t) := by
  by_cases hzero : ∃ t : Fin m, x' t = 0
  · rcases hzero with ⟨t₀, ht₀⟩
    have hprod : (∏ t : Fin m, x' t) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t₀) ht₀
    rw [hprod, mul_zero, mul_zero]
  · have hones : ∀ t : Fin m, x' t = 1 := fun t =>
      (zmod2_ne_zero_iff (x' t)).mp fun ht0 => hzero ⟨t, ht0⟩
    have hsum : (∑ t : Fin m, c t * x' t) = ∑ t : Fin m, c t := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hones t, mul_one]
    rw [hsum]

/-- Every circuit computing `gatedMonomialFn g a (m + 1)` (`1 ≤ m`, `a ≠ 0`) has at least one `AND`
gate with a nonzero syntactic input coefficient on `{Sum.inr j | j : Fin (m + 1)}`. -/
lemma exists_active_monomial_gate {U : Type} [Fintype U] {m : ℕ} (hm : 1 ≤ m)
    {g a : (U → ZMod 2) → ZMod 2} (ha : a ≠ 0)
    (C : XorAndCircuit (U ⊕ Fin (m + 1)) Unit)
    (hC : C.Computes (fun ux _ => gatedMonomialFn g a (m + 1) ux)) :
    ∃ (r : Fin C.numGates) (j : Fin (m + 1)),
      (C.leftIn r).inCoeff (Sum.inr j) ≠ 0 ∨ (C.rightIn r).inCoeff (Sum.inr j) ≠ 0 := by
  by_contra hnone_ex
  have hnone : ∀ (r : Fin C.numGates) (j : Fin (m + 1)),
      (C.leftIn r).inCoeff (Sum.inr j) = 0 ∧ (C.rightIn r).inCoeff (Sum.inr j) = 0 := by
    intro r j
    refine ⟨?_, ?_⟩
    · by_contra h1
      exact hnone_ex ⟨r, j, Or.inl h1⟩
    · by_contra h2
      exact hnone_ex ⟨r, j, Or.inr h2⟩
  have hu₀ : ∃ u₀ : U → ZMod 2, a u₀ = 1 := by
    by_contra hall
    apply ha
    funext u
    rcases zmod2_eq_zero_or_one (a u) with hz | ho
    · exact hz
    · exfalso; exact hall ⟨u, ho⟩
  rcases hu₀ with ⟨u₀, hau₀⟩
  have hgate_indep :
      ∀ (x : Fin (m + 1) → ZMod 2) (r : Fin C.numGates),
        C.gateVal (Sum.elim u₀ x) r = C.gateVal (Sum.elim u₀ 0) r := by
    intro x ⟨r, hr⟩
    induction r using Nat.strong_induction_on with
    | h r ih =>
      rw [C.gateVal_eq, C.gateVal_eq]
      have hprev :
          (fun t : Fin r => C.gateVal (Sum.elim u₀ x) ⟨t.1, Nat.lt_trans t.2 hr⟩) =
          (fun t : Fin r => C.gateVal (Sum.elim u₀ 0) ⟨t.1, Nat.lt_trans t.2 hr⟩) := by
        funext t
        exact ih t.1 t.2 (Nat.lt_trans t.2 hr)
      rw [hprev]
      have hL : (C.leftIn ⟨r, hr⟩).eval (Sum.elim u₀ x)
          (fun t : Fin r => C.gateVal (Sum.elim u₀ 0) ⟨t.1, Nat.lt_trans t.2 hr⟩) =
        (C.leftIn ⟨r, hr⟩).eval (Sum.elim u₀ 0)
          (fun t : Fin r => C.gateVal (Sum.elim u₀ 0) ⟨t.1, Nat.lt_trans t.2 hr⟩) := by
        unfold WireComb.eval
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero, add_zero]
        have hx0 : (∑ j : Fin (m + 1), (C.leftIn ⟨r, hr⟩).inCoeff (Sum.inr j) * x j) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [(hnone ⟨r, hr⟩ j).1, zero_mul]
        rw [hx0, add_zero]
      have hR : (C.rightIn ⟨r, hr⟩).eval (Sum.elim u₀ x)
          (fun t : Fin r => C.gateVal (Sum.elim u₀ 0) ⟨t.1, Nat.lt_trans t.2 hr⟩) =
        (C.rightIn ⟨r, hr⟩).eval (Sum.elim u₀ 0)
          (fun t : Fin r => C.gateVal (Sum.elim u₀ 0) ⟨t.1, Nat.lt_trans t.2 hr⟩) := by
        unfold WireComb.eval
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero, add_zero]
        have hx0 : (∑ j : Fin (m + 1), (C.rightIn ⟨r, hr⟩).inCoeff (Sum.inr j) * x j) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [(hnone ⟨r, hr⟩ j).2, zero_mul]
        rw [hx0, add_zero]
      rw [hL, hR]
  let idx0 : Fin (m + 1) := ⟨0, by omega⟩
  let idx1 : Fin (m + 1) := ⟨1, by omega⟩
  let x00 : Fin (m + 1) → ZMod 2 := fun j => if j.1 = 0 ∨ j.1 = 1 then 0 else 1
  let x10 : Fin (m + 1) → ZMod 2 := fun j => if j.1 = 1 then 0 else 1
  let x01 : Fin (m + 1) → ZMod 2 := fun j => if j.1 = 0 then 0 else 1
  let x11 : Fin (m + 1) → ZMod 2 := fun _ => 1
  have hpointwise : ∀ j : Fin (m + 1), x11 j + x10 j + x01 j + x00 j = 0 := by
    intro j
    dsimp [x00, x10, x01, x11]
    by_cases h0 : j.1 = 0
    · simp [h0]; decide
    · by_cases h1 : j.1 = 1
      · simp [h1]; decide
      · simp [h0, h1]; decide
  have hlhs :
      C.eval (Sum.elim u₀ x11) () + C.eval (Sum.elim u₀ x10) () +
        C.eval (Sum.elim u₀ x01) () + C.eval (Sum.elim u₀ x00) () = 0 := by
    have heval : ∀ x : Fin (m + 1) → ZMod 2,
        C.eval (Sum.elim u₀ x) () =
          (C.outComb ()).eval (Sum.elim u₀ 0) (C.gateVal (Sum.elim u₀ 0)) +
            ∑ j : Fin (m + 1), (C.outComb ()).inCoeff (Sum.inr j) * x j := by
      intro x
      unfold XorAndCircuit.eval
      have hg : C.gateVal (Sum.elim u₀ x) = C.gateVal (Sum.elim u₀ 0) :=
        funext (hgate_indep x)
      rw [hg]
      unfold WireComb.eval
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero]
      ring
    rw [heval x11, heval x10, heval x01, heval x00]
    set base := (C.outComb ()).eval (Sum.elim u₀ 0) (C.gateVal (Sum.elim u₀ 0))
    have hbase : base + base = 0 := zmod2_add_self base
    have hcomb :
        (∑ j : Fin (m + 1), (C.outComb ()).inCoeff (Sum.inr j) * x11 j) +
          (∑ j : Fin (m + 1), (C.outComb ()).inCoeff (Sum.inr j) * x10 j) +
          (∑ j : Fin (m + 1), (C.outComb ()).inCoeff (Sum.inr j) * x01 j) +
          (∑ j : Fin (m + 1), (C.outComb ()).inCoeff (Sum.inr j) * x00 j) =
        ∑ j : Fin (m + 1),
          (C.outComb ()).inCoeff (Sum.inr j) * (x11 j + x10 j + x01 j + x00 j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hzero_sum :
        (∑ j : Fin (m + 1),
          (C.outComb ()).inCoeff (Sum.inr j) * (x11 j + x10 j + x01 j + x00 j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hpointwise j, mul_zero]
    calc
      (base + ∑ j, (C.outComb ()).inCoeff (Sum.inr j) * x11 j) +
          (base + ∑ j, (C.outComb ()).inCoeff (Sum.inr j) * x10 j) +
          (base + ∑ j, (C.outComb ()).inCoeff (Sum.inr j) * x01 j) +
          (base + ∑ j, (C.outComb ()).inCoeff (Sum.inr j) * x00 j)
        = (base + base) + (base + base) +
            ((∑ j, (C.outComb ()).inCoeff (Sum.inr j) * x11 j) +
              (∑ j, (C.outComb ()).inCoeff (Sum.inr j) * x10 j) +
              (∑ j, (C.outComb ()).inCoeff (Sum.inr j) * x01 j) +
              (∑ j, (C.outComb ()).inCoeff (Sum.inr j) * x00 j)) := by ring
      _ = 0 := by rw [hbase, hcomb, hzero_sum]; ring
  have hrhs :
      C.eval (Sum.elim u₀ x11) () + C.eval (Sum.elim u₀ x10) () +
        C.eval (Sum.elim u₀ x01) () + C.eval (Sum.elim u₀ x00) () = 1 := by
    rw [hC (Sum.elim u₀ x11) (), hC (Sum.elim u₀ x10) (),
      hC (Sum.elim u₀ x01) (), hC (Sum.elim u₀ x00) ()]
    change gatedMonomialFn g a (m + 1) (Sum.elim u₀ x11) +
        gatedMonomialFn g a (m + 1) (Sum.elim u₀ x10) +
        gatedMonomialFn g a (m + 1) (Sum.elim u₀ x01) +
        gatedMonomialFn g a (m + 1) (Sum.elim u₀ x00) = 1
    unfold gatedMonomialFn
    have hcomp : ∀ x : Fin (m + 1) → ZMod 2, (Sum.elim u₀ x ∘ Sum.inl) = u₀ := fun _ => rfl
    rw [hcomp x11, hcomp x10, hcomp x01, hcomp x00, hau₀]
    simp only [Sum.elim_inr]
    have hp11 : (∏ j : Fin (m + 1), x11 j) = 1 := by simp [x11]
    have hp10 : (∏ j : Fin (m + 1), x10 j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ idx1) (by simp [x10, idx1])
    have hp01 : (∏ j : Fin (m + 1), x01 j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ idx0) (by simp [x01, idx0])
    have hp00 : (∏ j : Fin (m + 1), x00 j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ idx0) (by simp [x00, idx0])
    rw [hp11, hp10, hp01, hp00]
    have hg0 : g u₀ + g u₀ = 0 := zmod2_add_self (g u₀)
    calc
      (g u₀ + 1 * 1) + (g u₀ + 1 * 0) + (g u₀ + 1 * 0) + (g u₀ + 1 * 0)
        = (g u₀ + g u₀) + (g u₀ + g u₀) + 1 := by ring
      _ = 1 := by rw [hg0]; ring
  exact zero_ne_one (hlhs.symm.trans hrhs)

/-- Ensure gate `r₀` has nonzero syntactic coefficient on `i₀` in its left operand while keeping
`numGates` syntactically equal to `C.numGates`. -/
def ensureLeftActive {I O : Type} (C : XorAndCircuit I O)
    (r₀ : Fin C.numGates) (i₀ : I) : XorAndCircuit I O where
  numGates := C.numGates
  leftIn := fun r =>
    if (C.leftIn r₀).inCoeff i₀ = 0 then (C.swapGateOperands r₀).leftIn r else C.leftIn r
  rightIn := fun r =>
    if (C.leftIn r₀).inCoeff i₀ = 0 then (C.swapGateOperands r₀).rightIn r else C.rightIn r
  outComb := C.outComb

lemma eval_ensureLeftActive {I O : Type} [Fintype I] (C : XorAndCircuit I O)
    (r₀ : Fin C.numGates) (i₀ : I) (x : I → ZMod 2) (o : O) :
    (ensureLeftActive C r₀ i₀).eval x o = C.eval x o := by
  by_cases h0 : (C.leftIn r₀).inCoeff i₀ = 0
  · have hEq : ensureLeftActive C r₀ i₀ = C.swapGateOperands r₀ := by
      cases C
      dsimp only at h0
      simp [ensureLeftActive, XorAndCircuit.swapGateOperands, h0]
    rw [hEq]
    exact C.eval_swapGateOperands r₀ x o
  · have hEq : ensureLeftActive C r₀ i₀ = C := by
      cases C
      dsimp only at h0
      simp [ensureLeftActive, h0]
    rw [hEq]

lemma leftIn_ensureLeftActive_one {I O : Type} (C : XorAndCircuit I O)
    (r₀ : Fin C.numGates) (i₀ : I)
    (hact : (C.leftIn r₀).inCoeff i₀ ≠ 0 ∨ (C.rightIn r₀).inCoeff i₀ ≠ 0) :
    ((ensureLeftActive C r₀ i₀).leftIn r₀).inCoeff i₀ = 1 := by
  apply (zmod2_ne_zero_iff _).mp
  unfold ensureLeftActive
  dsimp only
  by_cases h0 : (C.leftIn r₀).inCoeff i₀ = 0
  · simp only [h0, ↓reduceIte, XorAndCircuit.swapGateOperands, ↓reduceDIte]
    rcases hact with h1 | h2
    · exact absurd h0 h1
    · exact h2
  · simp only [h0, ↓reduceIte]
    exact h0

lemma prefix_ensureLeftActive {I O : Type} (C : XorAndCircuit I O)
    (r₀ : Fin C.numGates) (i₀ : I) {t : ℕ} (ht : t < r₀.1) :
    ((ensureLeftActive C r₀ i₀).leftIn ⟨t, Nat.lt_trans ht r₀.2⟩ =
      C.leftIn ⟨t, Nat.lt_trans ht r₀.2⟩) ∧
    ((ensureLeftActive C r₀ i₀).rightIn ⟨t, Nat.lt_trans ht r₀.2⟩ =
      C.rightIn ⟨t, Nat.lt_trans ht r₀.2⟩) := by
  unfold ensureLeftActive
  dsimp only
  have hne : (⟨t, Nat.lt_trans ht r₀.2⟩ : Fin C.numGates) ≠ r₀ := by
    intro hEq
    exact Nat.ne_of_lt ht (congrArg Fin.val hEq)
  by_cases h0 : (C.leftIn r₀).inCoeff i₀ = 0
  · simp [h0, XorAndCircuit.swapGateOperands, hne]
  · simp [h0]

/-- Single topologically-first-gate `{0, 1}`-bifurcation step on `U ⊕ Fin (m + 1)` (`1 ≤ m`):
given `C` computing `gatedMonomialFn g a (m + 1)` (`a ≠ 0`), `1 ≤ C.numGates`, and there exists a
pure-`U` function `p₀ : (U → ZMod 2) → ZMod 2` such that for **each** `ε : ZMod 2`, some circuit
`C_ε : XorAndCircuit (U ⊕ Fin m) Unit` with `C_ε.numGates = C.numGates - 1` computes
`(u, x') ↦ g u + (a u * (p₀ u + ε)) * ∏_{t < m} x'_t` when `2 ≤ m`, and computes
`(u, x') ↦ g u` after plugging `x' ← 0` when `m = 1` and `ε = 0`. -/
lemma first_gate_bifurcation_step {U : Type} [Fintype U] {m : ℕ} (hm : 1 ≤ m)
    {g a : (U → ZMod 2) → ZMod 2} (ha : a ≠ 0)
    (C : XorAndCircuit (U ⊕ Fin (m + 1)) Unit)
    (hC : C.Computes (fun ux _ => gatedMonomialFn g a (m + 1) ux)) :
    1 ≤ C.numGates ∧
      ∃ p₀ : (U → ZMod 2) → ZMod 2,
        ∀ ε : ZMod 2,
          ∃ Cε : XorAndCircuit (U ⊕ Fin m) Unit,
            Cε.numGates = C.numGates - 1 ∧
            ∀ (u : U → ZMod 2) (x' : Fin m → ZMod 2),
              Cε.eval (Sum.elim u x') () =
                g u + (a u * (p₀ u + ε)) * ∏ t : Fin m, x' t := by
  classical
  have hex := exists_active_monomial_gate hm ha C hC
  let P : ℕ → Prop := fun r =>
    ∃ (hr : r < C.numGates) (j : Fin (m + 1)),
      (C.leftIn ⟨r, hr⟩).inCoeff (Sum.inr j) ≠ 0 ∨ (C.rightIn ⟨r, hr⟩).inCoeff (Sum.inr j) ≠ 0
  have hexP : ∃ r, P r := by
    rcases hex with ⟨r, j, hj⟩
    exact ⟨r.1, r.2, j, hj⟩
  let r₀val := Nat.find hexP
  rcases Nat.find_spec hexP with ⟨hr₀, j₀, hj₀⟩
  let r₀ : Fin C.numGates := ⟨r₀val, hr₀⟩
  have hpos : 1 ≤ C.numGates := by omega
  have hmin : ∀ (t : Fin r₀.1) (j : Fin (m + 1)),
      (C.leftIn ⟨t.1, Nat.lt_trans t.2 r₀.2⟩).inCoeff (Sum.inr j) = 0 ∧
      (C.rightIn ⟨t.1, Nat.lt_trans t.2 r₀.2⟩).inCoeff (Sum.inr j) = 0 := by
    intro t j
    have hnotP : ¬ P t.1 := Nat.find_min hexP t.2
    refine ⟨?_, ?_⟩
    · by_contra h1
      exact hnotP ⟨Nat.lt_trans t.2 r₀.2, j, Or.inl h1⟩
    · by_contra h2
      exact hnotP ⟨Nat.lt_trans t.2 r₀.2, j, Or.inr h2⟩
  let C₁ := ensureLeftActive C r₀ (Sum.inr j₀)
  have hC₁_eval : ∀ ux, C₁.eval ux () = C.eval ux () := fun ux =>
    eval_ensureLeftActive C r₀ (Sum.inr j₀) ux ()
  have hC₁_left_one : (C₁.leftIn r₀).inCoeff (Sum.inr j₀) = 1 :=
    leftIn_ensureLeftActive_one C r₀ (Sum.inr j₀) hj₀
  have hC₁_min : ∀ (t : Fin r₀.1) (j : Fin (m + 1)),
      (C₁.leftIn ⟨t.1, Nat.lt_trans t.2 r₀.2⟩).inCoeff (Sum.inr j) = 0 ∧
      (C₁.rightIn ⟨t.1, Nat.lt_trans t.2 r₀.2⟩).inCoeff (Sum.inr j) = 0 := by
    intro t j
    have hpr := prefix_ensureLeftActive C r₀ (Sum.inr j₀) t.2
    rw [hpr.1, hpr.2]
    exact hmin t j
  let e := splitFinEquiv U j₀
  let C₂ : XorAndCircuit ((U ⊕ Fin m) ⊕ Unit) Unit := C₁.comapEquiv e
  let r₀₂ : Fin C₂.numGates := r₀
  have hC₂_left_one : (C₂.leftIn r₀₂).inCoeff (Sum.inr ()) = 1 := by
    change (C₁.leftIn r₀).inCoeff (e (Sum.inr ())) = 1
    simpa [e] using hC₁_left_one
  have hC₂_prefix : ∀ t : Fin r₀₂.1,
      (C₂.leftIn ⟨t.1, Nat.lt_trans t.2 r₀₂.2⟩).inCoeff (Sum.inr ()) = 0 ∧
      (C₂.rightIn ⟨t.1, Nat.lt_trans t.2 r₀₂.2⟩).inCoeff (Sum.inr ()) = 0 := by
    intro t
    change (C₁.leftIn ⟨t.1, Nat.lt_trans t.2 r₀.2⟩).inCoeff (e (Sum.inr ())) = 0 ∧
      (C₁.rightIn ⟨t.1, Nat.lt_trans t.2 r₀.2⟩).inCoeff (e (Sum.inr ())) = 0
    simpa [e] using hC₁_min t j₀
  have hC₂_prefix_fin : ∀ (t : Fin r₀₂.1) (s : Fin m),
      (C₂.leftIn ⟨t.1, Nat.lt_trans t.2 r₀₂.2⟩).inCoeff (Sum.inl (Sum.inr s)) = 0 ∧
      (C₂.rightIn ⟨t.1, Nat.lt_trans t.2 r₀₂.2⟩).inCoeff (Sum.inl (Sum.inr s)) = 0 := by
    intro t s
    change (C₁.leftIn ⟨t.1, Nat.lt_trans t.2 r₀.2⟩).inCoeff (e (Sum.inl (Sum.inr s))) = 0 ∧
      (C₁.rightIn ⟨t.1, Nat.lt_trans t.2 r₀.2⟩).inCoeff (e (Sum.inl (Sum.inr s))) = 0
    simpa [e] using hC₁_min t (j₀.succAbove s)
  have hC₂_gate_u_only :
      ∀ (u : U → ZMod 2) (x' : Fin m → ZMod 2) (t : Fin r₀₂.1),
        C₂.gateVal (Sum.elim (Sum.elim u x') (fun _ => 0)) ⟨t.1, Nat.lt_trans t.2 r₀₂.2⟩ =
        C₂.gateVal (Sum.elim (Sum.elim u 0) (fun _ => 0)) ⟨t.1, Nat.lt_trans t.2 r₀₂.2⟩ := by
    intro u x' ⟨t, ht⟩
    induction t using Nat.strong_induction_on with
    | h t ih =>
      rw [C₂.gateVal_eq, C₂.gateVal_eq]
      have hprev :
          (fun k : Fin t =>
            C₂.gateVal (Sum.elim (Sum.elim u x') (fun _ => 0))
              ⟨k.1, Nat.lt_trans k.2 (Nat.lt_trans ht r₀₂.2)⟩) =
          (fun k : Fin t =>
            C₂.gateVal (Sum.elim (Sum.elim u 0) (fun _ => 0))
              ⟨k.1, Nat.lt_trans k.2 (Nat.lt_trans ht r₀₂.2)⟩) := by
        funext k
        exact ih k.1 k.2 (Nat.lt_trans k.2 ht)
      rw [hprev]
      have hLw :
          (C₂.leftIn ⟨t, Nat.lt_trans ht r₀₂.2⟩).eval (Sum.elim (Sum.elim u x') (fun _ => 0))
            (fun k : Fin t => C₂.gateVal (Sum.elim (Sum.elim u 0) (fun _ => 0))
              ⟨k.1, Nat.lt_trans k.2 (Nat.lt_trans ht r₀₂.2)⟩) =
          (C₂.leftIn ⟨t, Nat.lt_trans ht r₀₂.2⟩).eval (Sum.elim (Sum.elim u 0) (fun _ => 0))
            (fun k : Fin t => C₂.gateVal (Sum.elim (Sum.elim u 0) (fun _ => 0))
              ⟨k.1, Nat.lt_trans k.2 (Nat.lt_trans ht r₀₂.2)⟩) := by
        unfold WireComb.eval
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_zero,
          add_zero, Pi.zero_apply, Finset.sum_const_zero]
        have hfx : (∑ s : Fin m,
            (C₂.leftIn ⟨t, Nat.lt_trans ht r₀₂.2⟩).inCoeff (Sum.inl (Sum.inr s)) * x' s) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          rw [(hC₂_prefix_fin ⟨t, ht⟩ s).1, zero_mul]
        rw [hfx, add_zero]
      have hRw :
          (C₂.rightIn ⟨t, Nat.lt_trans ht r₀₂.2⟩).eval (Sum.elim (Sum.elim u x') (fun _ => 0))
            (fun k : Fin t => C₂.gateVal (Sum.elim (Sum.elim u 0) (fun _ => 0))
              ⟨k.1, Nat.lt_trans k.2 (Nat.lt_trans ht r₀₂.2)⟩) =
          (C₂.rightIn ⟨t, Nat.lt_trans ht r₀₂.2⟩).eval (Sum.elim (Sum.elim u 0) (fun _ => 0))
            (fun k : Fin t => C₂.gateVal (Sum.elim (Sum.elim u 0) (fun _ => 0))
              ⟨k.1, Nat.lt_trans k.2 (Nat.lt_trans ht r₀₂.2)⟩) := by
        unfold WireComb.eval
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_zero,
          add_zero, Pi.zero_apply, Finset.sum_const_zero]
        have hfx : (∑ s : Fin m,
            (C₂.rightIn ⟨t, Nat.lt_trans ht r₀₂.2⟩).inCoeff (Sum.inl (Sum.inr s)) * x' s) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          rw [(hC₂_prefix_fin ⟨t, ht⟩ s).2, zero_mul]
        rw [hfx, add_zero]
      rw [hLw, hRw]
  let L := C₂.leftIn r₀₂
  let R := C₂.rightIn r₀₂
  let p₀ : (U → ZMod 2) → ZMod 2 := fun u =>
    L.const + (∑ iu : U, L.inCoeff (Sum.inl (Sum.inl iu)) * u iu) +
      (∑ t : Fin r₀₂.1,
        L.gateCoeff t * C₂.gateVal (Sum.elim (Sum.elim u 0) (fun _ => 0))
          ⟨t.1, Nat.lt_trans t.2 r₀₂.2⟩) +
      (∑ s : Fin m, L.inCoeff (Sum.inl (Sum.inr s)))
  refine ⟨hpos, p₀, fun ε => ?_⟩
  let sub : WireComb (U ⊕ Fin m) r₀₂.1 :=
    { const := L.const + ε
      inCoeff := fun y => L.inCoeff (Sum.inl y)
      gateCoeff := L.gateCoeff }
  let repl : WireComb (U ⊕ Fin m) r₀₂.1 :=
    { const := ε * (R.const + R.inCoeff (Sum.inr ()) * sub.const)
      inCoeff := fun y => ε * (R.inCoeff (Sum.inl y) + R.inCoeff (Sum.inr ()) * sub.inCoeff y)
      gateCoeff := fun t => ε * (R.gateCoeff t + R.inCoeff (Sum.inr ()) * sub.gateCoeff t) }
  have hCollapse :
      ∀ y : U ⊕ Fin m → ZMod 2,
        let prev₀ : Fin r₀₂.1 → ZMod 2 := fun j =>
          C₂.gateVal (Sum.elim y (fun _ => 0)) ⟨j.1, Nat.lt_trans j.2 r₀₂.2⟩
        C₂.gateVal (Sum.elim y (fun _ => sub.eval y prev₀)) r₀₂ = repl.eval y prev₀ := by
    intro y prev₀
    rw [C₂.gateVal_eq]
    have hprev_eq :
        (fun j : Fin r₀₂.1 =>
          C₂.gateVal (Sum.elim y (fun _ => sub.eval y prev₀)) ⟨j.1, Nat.lt_trans j.2 r₀₂.2⟩) =
        prev₀ := by
      funext j
      exact C₂.prefix_gateVal_indep r₀₂ hC₂_prefix y (sub.eval y prev₀) 0 j
    rw [hprev_eq]
    have hL_eval : L.eval (Sum.elim y (fun _ => sub.eval y prev₀)) prev₀ = ε := by
      unfold WireComb.eval
      simp only [Fintype.sum_sum_type, sum_unit_zmod2, Sum.elim_inl, Sum.elim_inr]
      rw [hC₂_left_one, one_mul]
      dsimp only [sub]
      set S_val := L.const +
        ((∑ a₁ : U, L.inCoeff (Sum.inl (Sum.inl a₁)) * y (Sum.inl a₁)) +
          (∑ a₂ : Fin m, L.inCoeff (Sum.inl (Sum.inr a₂)) * y (Sum.inr a₂))) +
        (∑ j : Fin r₀₂.1, L.gateCoeff j * prev₀ j)
      have hself : S_val + S_val = 0 := zmod2_add_self S_val
      calc
        L.const +
            (((∑ a₁ : U, L.inCoeff (Sum.inl (Sum.inl a₁)) * y (Sum.inl a₁)) +
              (∑ a₂ : Fin m, L.inCoeff (Sum.inl (Sum.inr a₂)) * y (Sum.inr a₂))) +
              (L.const + ε +
                ((∑ a₁ : U, L.inCoeff (Sum.inl (Sum.inl a₁)) * y (Sum.inl a₁)) +
                  (∑ a₂ : Fin m, L.inCoeff (Sum.inl (Sum.inr a₂)) * y (Sum.inr a₂))) +
                (∑ j : Fin r₀₂.1, L.gateCoeff j * prev₀ j))) +
            (∑ j : Fin r₀₂.1, L.gateCoeff j * prev₀ j)
          = (S_val + S_val) + ε := by dsimp only [S_val]; ring
        _ = ε := by rw [hself, zero_add]
    have hR_eval :
        ε * R.eval (Sum.elim y (fun _ => sub.eval y prev₀)) prev₀ = repl.eval y prev₀ := by
      unfold WireComb.eval
      simp only [Fintype.sum_sum_type, sum_unit_zmod2, Sum.elim_inl, Sum.elim_inr]
      dsimp only [repl]
      simp only [mul_add, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    change L.eval (Sum.elim y (fun _ => sub.eval y prev₀)) prev₀ *
        R.eval (Sum.elim y (fun _ => sub.eval y prev₀)) prev₀ = repl.eval y prev₀
    rw [hL_eval, hR_eval]
  refine ⟨C₂.eliminateGateAt r₀₂ sub repl, rfl, ?_⟩
  intro u x'
  let y : U ⊕ Fin m → ZMod 2 := Sum.elim u x'
  rw [C₂.eval_eliminateGateAt r₀₂ sub repl hC₂_prefix y (hCollapse y)]
  let prev₀ : Fin r₀₂.1 → ZMod 2 := fun j =>
    C₂.gateVal (Sum.elim y (fun _ => 0)) ⟨j.1, Nat.lt_trans j.2 r₀₂.2⟩
  let z : ZMod 2 := sub.eval y prev₀
  change C₂.eval (Sum.elim y (fun _ => z)) () = _
  rw [C₁.eval_comapEquiv e (Sum.elim y (fun _ => z)) (), hC₁_eval, hC _ ()]
  change gatedMonomialFn g a (m + 1) (Sum.elim y (fun _ => z) ∘ e.symm) = _
  unfold gatedMonomialFn
  have hleft_inp : ((Sum.elim y (fun _ => z) ∘ e.symm) ∘ Sum.inl) = u := by
    funext iu
    have he : e.symm (Sum.inl iu) = Sum.inl (Sum.inl iu) :=
      e.symm_apply_eq.mpr (splitFinEquiv_inl_inl j₀ iu).symm
    simp [y, he]
  rw [hleft_inp]
  congr 1
  have hprod_split :
      (∏ j : Fin (m + 1), (Sum.elim y (fun _ => z) ∘ e.symm) (Sum.inr j)) =
        z * ∏ s : Fin m, x' s := by
    rw [Fin.prod_univ_succAbove _ j₀]
    have hj0 : e.symm (Sum.inr j₀) = Sum.inr () :=
      e.symm_apply_eq.mpr (splitFinEquiv_inr j₀ ()).symm
    have hsa : ∀ s : Fin m,
        e.symm (Sum.inr (j₀.succAbove s)) = Sum.inl (Sum.inr s) := fun s =>
      e.symm_apply_eq.mpr (splitFinEquiv_inl_inr j₀ s).symm
    simp [y, hj0, hsa]
  rw [hprod_split]
  have hprev₀_u :
      prev₀ = fun j : Fin r₀₂.1 =>
        C₂.gateVal (Sum.elim (Sum.elim u 0) (fun _ => 0))
          ⟨j.1, Nat.lt_trans j.2 r₀₂.2⟩ := by
    funext j
    exact hC₂_gate_u_only u x' j
  have hz_val :
      z = (L.const + (∑ iu : U, L.inCoeff (Sum.inl (Sum.inl iu)) * u iu) +
            (∑ t : Fin r₀₂.1, L.gateCoeff t *
              C₂.gateVal (Sum.elim (Sum.elim u 0) (fun _ => 0))
                ⟨t.1, Nat.lt_trans t.2 r₀₂.2⟩) + ε) +
          ∑ s : Fin m, L.inCoeff (Sum.inl (Sum.inr s)) * x' s := by
    dsimp [z, sub]
    rw [hprev₀_u]
    unfold WireComb.eval
    simp only [y, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    ring
  have hcollapse_prod :
      z * (∏ s : Fin m, x' s) = (p₀ u + ε) * (∏ s : Fin m, x' s) := by
    rw [hz_val, zmod2_affine_mul_conjunction]
    dsimp [p₀]
    ring
  calc
    a u * (z * ∏ s : Fin m, x' s) = a u * ((p₀ u + ε) * ∏ s : Fin m, x' s) := by
      rw [hcollapse_prod]
    _ = (a u * (p₀ u + ε)) * ∏ s : Fin m, x' s := by ring

/-- Universal arbitrary-degree gated-monomial circuit lower bound (`Theorem 3AR.2(1)`). -/
lemma gatedMonomial_circuit_lower {U : Type} [Fintype U] :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ (g a : (U → ZMod 2) → ZMod 2), a ≠ 0 →
        ∀ C : XorAndCircuit (U ⊕ Fin (m + 1)) Unit,
          C.Computes (fun ux _ => gatedMonomialFn g a (m + 1) ux) →
          ∃ Cg : XorAndCircuit U Unit,
            Cg.Computes (fun u _ => g u) ∧ Cg.numGates + m ≤ C.numGates
  | 0, hm, _, _, _, _, _ => absurd hm (by omega)
  | 1, _, g, a, ha, C, hC => by
    classical
    rcases first_gate_bifurcation_step (le_refl 1) ha C hC with ⟨hpos, p₀, hstep⟩
    rcases hstep 0 with ⟨C₀, hC₀_num, hC₀_eval⟩
    let φ : U ⊕ Fin 1 → ZMod 2 ⊕ U
      | Sum.inl u => Sum.inr u
      | Sum.inr _ => Sum.inl 0
    refine ⟨C₀.substInputs φ, ?_, ?_⟩
    · intro u outUnit
      cases outUnit
      rw [C₀.eval_substInputs φ u ()]
      have hinp : (fun i : U ⊕ Fin 1 => Sum.elim id u (φ i)) = Sum.elim u (fun _ : Fin 1 => 0) := by
        funext i
        cases i <;> rfl
      rw [hinp, hC₀_eval u (fun _ => 0)]
      simp
    · simp only [XorAndCircuit.substInputs, hC₀_num]
      omega
  | m + 2, _, g, a, ha, C, hC => by
    rcases first_gate_bifurcation_step (by omega : 1 ≤ m + 2) ha C hC with ⟨hpos, p₀, hstep⟩
    let a₀ : (U → ZMod 2) → ZMod 2 := fun u => a u * (p₀ u + 0)
    let a₁ : (U → ZMod 2) → ZMod 2 := fun u => a u * (p₀ u + 1)
    have hsum_a : a₀ ≠ 0 ∨ a₁ ≠ 0 := by
      by_cases h0 : a₀ = 0
      · by_cases h1 : a₁ = 0
        · exfalso
          apply ha
          funext u
          have hu0 : a₀ u = 0 := congrFun h0 u
          have hu1 : a₁ u = 0 := congrFun h1 u
          have hadd : a₀ u + a₁ u = a u := by
            dsimp [a₀, a₁]
            have hp : p₀ u + p₀ u = 0 := zmod2_add_self (p₀ u)
            calc
              a u * (p₀ u + 0) + a u * (p₀ u + 1)
                = a u * ((p₀ u + p₀ u) + 1) := by ring
              _ = a u := by rw [hp, zero_add, mul_one]
          rw [← hadd, hu0, hu1, add_zero]
          rfl
        · exact Or.inr h1
      · exact Or.inl h0
    have runBranch :
        ∀ (ε : ZMod 2), (fun u => a u * (p₀ u + ε)) ≠ 0 →
          ∃ Cg : XorAndCircuit U Unit,
            Cg.Computes (fun u _ => g u) ∧ Cg.numGates + (m + 2) ≤ C.numGates := by
      intro ε haε
      rcases hstep ε with ⟨Cε, hCε_num, hCε_eval⟩
      have hcompε : Cε.Computes (fun ux _ =>
          gatedMonomialFn g (fun u => a u * (p₀ u + ε)) (m + 2) ux) := by
        intro ux outUnit
        cases outUnit
        have hux : ux = Sum.elim (ux ∘ Sum.inl) (ux ∘ Sum.inr) := by
          funext i
          cases i <;> rfl
        rw [hux, hCε_eval]
        rfl
      rcases gatedMonomial_circuit_lower (m + 1) (by omega) g
        (fun u => a u * (p₀ u + ε)) haε Cε hcompε with ⟨Cg, hCg_comp, hCg_le⟩
      refine ⟨Cg, hCg_comp, ?_⟩
      omega
    rcases hsum_a with ha0 | ha1
    · exact runBranch 0 ha0
    · exact runBranch 1 ha1

/-- Equivalence `(U ⊕ (Σ i : Fin k, Fin (d i.castSucc))) ⊕ Fin (d (Fin.last k)) ≃
U ⊕ (Σ i : Fin (k + 1), Fin (d i))` splitting off the last monomial block. -/
def splitLastMonomialEquiv (U : Type) {k : ℕ} (d : Fin (k + 1) → ℕ) :
    (U ⊕ (Σ i : Fin k, Fin (d i.castSucc))) ⊕ Fin (d (Fin.last k)) ≃
      U ⊕ (Σ i : Fin (k + 1), Fin (d i)) where
  toFun
    | Sum.inl (Sum.inl u) => Sum.inl u
    | Sum.inl (Sum.inr ⟨i, j⟩) => Sum.inr ⟨i.castSucc, j⟩
    | Sum.inr j => Sum.inr ⟨Fin.last k, j⟩
  invFun
    | Sum.inl u => Sum.inl (Sum.inl u)
    | Sum.inr ⟨i, j⟩ =>
      if h : i.1 < k then
        Sum.inl (Sum.inr ⟨⟨i.1, h⟩, by
          have hi : (⟨i.1, h⟩ : Fin k).castSucc = i := by ext; rfl
          exact hi.symm ▸ j⟩)
      else
        Sum.inr (by
          have hi : i = Fin.last k := by ext; dsimp [Fin.last]; omega
          exact hi ▸ j)
  left_inv x := by
    rcases x with (u | ⟨i, j⟩) | j
    · rfl
    · simp [i.2]
    · simp
  right_inv y := by
    rcases y with u | ⟨i, j⟩
    · rfl
    · by_cases h : i.1 < k
      · simp only [h, ↓reduceDIte]
        have hi : (⟨i.1, h⟩ : Fin k).castSucc = i := by ext; rfl
        cases hi
        rfl
      · simp only [h, ↓reduceDIte]
        have hi : i = Fin.last k := by ext; dsimp [Fin.last]; omega
        cases hi
        rfl

/-- Chain `{∧, ⊕, 1}`-DAG circuit on `Fin d` (`1 ≤ d`) computing `∏_{j < d} x_j` with `d - 1`
`AND` gates. -/
def conjunctionCircuit (d : ℕ) (hd : 1 ≤ d) : XorAndCircuit (Fin d) Unit :=
  (conjunctionSuccCircuit (d - 1)).comapEquiv (finCongr (by omega : d = (d - 1) + 1))

lemma numGates_conjunctionCircuit (d : ℕ) (hd : 1 ≤ d) :
    (conjunctionCircuit d hd).numGates = d - 1 :=
  numGates_conjunctionSuccCircuit (d - 1)

lemma eval_conjunctionCircuit (d : ℕ) (hd : 1 ≤ d) (x : Fin d → ZMod 2) :
    (conjunctionCircuit d hd).eval x () = ∏ j : Fin d, x j := by
  unfold conjunctionCircuit
  rw [XorAndCircuit.eval_comapEquiv, eval_conjunctionSuccCircuit]
  let e : Fin d ≃ Fin ((d - 1) + 1) := finCongr (by omega : d = (d - 1) + 1)
  exact Equiv.prod_comp e.symm x

theorem gated_monomial_bifurcation_and_polymonomial_additivity_holds :
    Claim.gatedMonomialBifurcationAndPolymonomialAdditivity := by
  refine ⟨?_, ?_⟩
  · intro U _ d hd g a ha
    have hm : 1 ≤ d - 1 := by omega
    have hd_eq : (d - 1) + 1 = d := by omega
    have hcirc :
        ∀ C : XorAndCircuit (U ⊕ Fin d) Unit,
          C.Computes (fun ux _ => gatedMonomialFn g a d ux) →
          ∃ Cg : XorAndCircuit U Unit,
            Cg.Computes (fun u _ => g u) ∧ Cg.numGates + (d - 1) ≤ C.numGates := by
      intro C hC
      let C' := C.comapEquiv (Equiv.sumCongr (Equiv.refl U) (finCongr hd_eq))
      have hC' : C'.Computes (fun ux _ => gatedMonomialFn g a ((d - 1) + 1) ux) := by
        intro ux outUnit
        cases outUnit
        rw [C.eval_comapEquiv _ ux (), hC _ ()]
        change gatedMonomialFn g a d (ux ∘ (Equiv.sumCongr (Equiv.refl U) (finCongr hd_eq)).symm) =
          gatedMonomialFn g a ((d - 1) + 1) ux
        unfold gatedMonomialFn
        congr 1
        congr 1
        let eF : Fin ((d - 1) + 1) ≃ Fin d := finCongr hd_eq
        have hprod :
            (∏ j : Fin d, (ux ∘ (Equiv.sumCongr (Equiv.refl U) eF).symm) (Sum.inr j)) =
              ∏ j : Fin d, ux (Sum.inr (eF.symm j)) := rfl
        rw [hprod]
        exact Equiv.prod_comp eF.symm (fun j : Fin ((d - 1) + 1) => ux (Sum.inr j))
      rcases gatedMonomial_circuit_lower (d - 1) hm g a ha C' hC' with ⟨Cg, hCg_comp, hCg_le⟩
      exact ⟨Cg, hCg_comp, hCg_le⟩
    refine ⟨hcirc, ?_⟩
    apply le_multComplexitySingle
    intro C hC
    rcases hcirc C hC with ⟨Cg, hCg_comp, hCg_le⟩
    have hg_le : multComplexitySingle g ≤ Cg.numGates :=
      multComplexitySingle_le ⟨Cg, le_rfl, hCg_comp⟩
    omega
  · intro U _ g k
    induction k generalizing U with
    | zero =>
      intro d _
      have hg_att : MCLe (fun u (_ : Unit) => g u) (multComplexitySingle g) :=
        MCLe_multComplexitySingle g
      let e0 : U ⊕ (Σ i : Fin 0, Fin (d i)) ≃ U :=
        { toFun := fun
            | Sum.inl u => u
            | Sum.inr ⟨i, _⟩ => Fin.elim0 i
          invFun := Sum.inl
          left_inv := fun
            | Sum.inl _ => rfl
            | Sum.inr ⟨i, _⟩ => Fin.elim0 i
          right_inv := fun _ => rfl }
      have hup : MCLe (fun ux (_ : Unit) => polymonomialDirectSum g d ux)
          (multComplexitySingle g + ∑ i : Fin 0, (d i - 1)) := by
        rcases hg_att with ⟨Cg, hCg_le, hCg_comp⟩
        refine ⟨Cg.comapEquiv e0, ?_, ?_⟩
        · simpa [XorAndCircuit.comapEquiv] using hCg_le
        · intro ux outUnit
          cases outUnit
          rw [Cg.eval_comapEquiv e0 ux (), hCg_comp]
          unfold polymonomialDirectSum
          simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
          rfl
      have hlow : multComplexitySingle g ≤
          multComplexitySingle (polymonomialDirectSum g d) := by
        apply le_multComplexitySingle
        intro C hC
        refine le_trans (multComplexitySingle_le ⟨C.comapEquiv e0.symm, le_rfl, ?_⟩) (by rfl)
        intro u outUnit
        cases outUnit
        rw [C.eval_comapEquiv e0.symm u (), hC]
        unfold polymonomialDirectSum
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        rfl
      have hle := multComplexitySingle_le hup
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hle ⊢
      exact ⟨hg_att, by simpa using hup, le_antisymm hle hlow⟩
    | succ k ih =>
      intro d hd
      have hg_att : MCLe (fun u (_ : Unit) => g u) (multComplexitySingle g) :=
        MCLe_multComplexitySingle g
      let dInit : Fin k → ℕ := fun i => d i.castSucc
      have hdInit : ∀ i : Fin k, 2 ≤ dInit i := fun i => hd i.castSucc
      rcases ih (U := U) g dInit hdInit with ⟨_, hInit_up, hInit_eq⟩
      let dLast : ℕ := d (Fin.last k)
      have hdLast : 2 ≤ dLast := hd (Fin.last k)
      let eSplit := splitLastMonomialEquiv U d
      let gInit : (U ⊕ (Σ i : Fin k, Fin (dInit i)) → ZMod 2) → ZMod 2 :=
        polymonomialDirectSum g dInit
      have hFactor :
          ∀ w : (U ⊕ (Σ i : Fin k, Fin (dInit i))) ⊕ Fin dLast → ZMod 2,
            polymonomialDirectSum g d (w ∘ eSplit.symm) =
              gatedMonomialFn gInit (fun _ => 1) dLast w := by
        intro w
        unfold gatedMonomialFn gInit
        unfold polymonomialDirectSum
        simp only [one_mul]
        rw [Fin.sum_univ_castSucc]
        have hl : ((w ∘ eSplit.symm) ∘ Sum.inl) = ((w ∘ Sum.inl) ∘ Sum.inl) := rfl
        have hmid : ∀ (i : Fin k) (j : Fin (d i.castSucc)),
            (w ∘ eSplit.symm) (Sum.inr ⟨i.castSucc, j⟩) = w (Sum.inl (Sum.inr ⟨i, j⟩)) := by
          intro i j
          have he : eSplit.symm (Sum.inr ⟨i.castSucc, j⟩) = Sum.inl (Sum.inr ⟨i, j⟩) :=
            eSplit.symm_apply_eq.mpr rfl
          simp [he]
        have hr : ∀ j : Fin dLast,
            (w ∘ eSplit.symm) (Sum.inr ⟨Fin.last k, j⟩) = w (Sum.inr j) := by
          intro j
          have he : eSplit.symm (Sum.inr ⟨Fin.last k, j⟩) = Sum.inr j :=
            eSplit.symm_apply_eq.mpr rfl
          simp [he]
        rw [hl]
        simp only [hmid, hr, Function.comp_apply]
        dsimp only [dInit, dLast]
        ring
      -- Upper bound: xorCircuits of lifted C_init and lifted conjunctionCircuit
      have hUpper :
          MCLe (fun ux (_ : Unit) => polymonomialDirectSum g d ux)
            (multComplexitySingle g + ∑ i : Fin (k + 1), (d i - 1)) := by
        classical
        rcases hInit_up with ⟨CInit, hCInit_le, hCInit_comp⟩
        let CConj0 := conjunctionCircuit dLast (by omega)
        have hCConj0_num : CConj0.numGates = dLast - 1 :=
          numGates_conjunctionCircuit dLast (by omega)
        have hCConj0_eval : ∀ x : Fin dLast → ZMod 2, CConj0.eval x () = ∏ j : Fin dLast, x j :=
          eval_conjunctionCircuit dLast (by omega)
        let CLeft := CInit.substInputs
          (fun p : U ⊕ (Σ i : Fin k, Fin (dInit i)) =>
            (Sum.inr (Sum.inl p) :
              ZMod 2 ⊕ ((U ⊕ (Σ i : Fin k, Fin (dInit i))) ⊕ Fin dLast)))
        let CRight := CConj0.substInputs
          (fun j : Fin dLast =>
            (Sum.inr (Sum.inr j) :
              ZMod 2 ⊕ ((U ⊕ (Σ i : Fin k, Fin (dInit i))) ⊕ Fin dLast)))
        let CBoth := (xorCircuits CLeft CRight).comapEquiv eSplit.symm
        refine ⟨CBoth, ?_, ?_⟩
        · simp only [CBoth, XorAndCircuit.comapEquiv, xorCircuits, CLeft, CRight,
            XorAndCircuit.substInputs, hCConj0_num]
          rw [Fin.sum_univ_castSucc]
          change CInit.numGates + (dLast - 1) ≤
            multComplexitySingle g + ((∑ i : Fin k, (dInit i - 1)) + (dLast - 1))
          omega
        · intro ux outUnit
          cases outUnit
          dsimp [CBoth]
          rw [(xorCircuits CLeft CRight).eval_comapEquiv eSplit.symm ux (),
            eval_xorCircuits, CInit.eval_substInputs, CConj0.eval_substInputs]
          have hL_in :
              (fun p : U ⊕ (Σ i : Fin k, Fin (dInit i)) =>
                Sum.elim id (ux ∘ eSplit) (Sum.inr (Sum.inl p))) =
              ((ux ∘ eSplit) ∘ Sum.inl) := rfl
          have hR_in :
              (fun j : Fin dLast =>
                Sum.elim id (ux ∘ eSplit) (Sum.inr (Sum.inr j))) =
              ((ux ∘ eSplit) ∘ Sum.inr) := rfl
          simp only [Equiv.symm_symm]
          rw [hL_in, hCInit_comp _ (), hR_in, hCConj0_eval]
          have hfact := hFactor (ux ∘ eSplit)
          have hcan : (ux ∘ eSplit) ∘ eSplit.symm = ux := by
            funext z
            simp
          rw [hcan] at hfact
          rw [hfact]
          simp [gatedMonomialFn, gInit]
      -- Lower bound from gatedMonomial_circuit_lower
      have hLower :
          multComplexitySingle g + ∑ i : Fin (k + 1), (d i - 1) ≤
            multComplexitySingle (polymonomialDirectSum g d) := by
        apply le_multComplexitySingle
        intro C hC
        let eLast : Fin ((dLast - 1) + 1) ≃ Fin dLast := finCongr (by omega)
        let eAll := (Equiv.sumCongr (Equiv.refl (U ⊕ (Σ i : Fin k, Fin (dInit i)))) eLast).trans
          eSplit
        let Cw := C.comapEquiv eAll
        have hCw : Cw.Computes (fun w _ => gatedMonomialFn gInit (fun _ => 1) ((dLast - 1) + 1) w) := by
          intro w outUnit
          cases outUnit
          rw [C.eval_comapEquiv eAll w (), hC _ ()]
          dsimp only [eAll]
          have hcomp_eq :
              (w ∘ (Equiv.sumCongr (Equiv.refl _) eLast |>.trans eSplit).symm) =
              ((w ∘ (Equiv.sumCongr (Equiv.refl _) eLast).symm) ∘ eSplit.symm) := rfl
          rw [hcomp_eq, hFactor]
          unfold gatedMonomialFn
          congr 1
          congr 1
          have hprod :
              (∏ j : Fin dLast,
                (w ∘ (Equiv.sumCongr (Equiv.refl _) eLast).symm) (Sum.inr j)) =
              ∏ j : Fin dLast, w (Sum.inr (eLast.symm j)) := rfl
          rw [hprod]
          exact Equiv.prod_comp eLast.symm (fun j : Fin ((dLast - 1) + 1) => w (Sum.inr j))
        have ha1 : (fun _ : (U ⊕ (Σ i : Fin k, Fin (dInit i)) → ZMod 2) => (1 : ZMod 2)) ≠ 0 := by
          intro h0
          have : (1 : ZMod 2) = 0 := congrFun h0 (fun _ => 0)
          exact one_ne_zero this
        rcases gatedMonomial_circuit_lower (dLast - 1) (by omega) gInit (fun _ => 1) ha1 Cw hCw
          with ⟨CgInit, hCgInit_comp, hCgInit_le⟩
        have hInit_le : multComplexitySingle gInit ≤ CgInit.numGates :=
          multComplexitySingle_le ⟨CgInit, le_rfl, hCgInit_comp⟩
        have hInit_eq' : multComplexitySingle gInit = multComplexitySingle g + ∑ i : Fin k, (dInit i - 1) :=
          hInit_eq
        rw [Fin.sum_univ_castSucc]
        change multComplexitySingle g + ((∑ i : Fin k, (dInit i - 1)) + (dLast - 1)) ≤ C.numGates
        have hCw_num : Cw.numGates = C.numGates := rfl
        omega
      exact ⟨hg_att, hUpper, le_antisymm (multComplexitySingle_le hUpper) hLower⟩

end TruthMines.Results.ReedMullerDefectPersistence
