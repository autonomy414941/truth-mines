/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import TruthMines.Results.UnboundedAncillaMagicHamiltonians.Statement

/-!
# Pauli String Algebra, Symplectic Form Over `𝔽₂`, and Clifford Group Foundations

Core algebraic helpers for `TruthMines.Results.UnboundedAncillaMagicHamiltonians`:
* Single-qubit Pauli multiplication table `(pauliMulPhase, pauliMulIdx)` and `𝔽₂²` symplectic
  representation `pauliSympPair : Fin 4 → ZMod 2 × ZMod 2`.
* Multi-qubit `pauliString` multiplication, involutivity, commutation parity, trace orthogonality,
  and `4^M`-term Pauli-basis Parseval expansion.
* Density-matrix, partial-trace, and Clifford-group foundations.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.UnboundedAncillaMagicHamiltonians

open Matrix
open scoped BigOperators ComplexOrder Kronecker
open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum

/-! ## 1. Single-Qubit Pauli Multiplication Table and `𝔽₂` Symplectic Representation -/

/-- Index of the Pauli matrix appearing in `pauliMatrix a * pauliMatrix b`. -/
def pauliMulIdx (a b : Fin 4) : Fin 4 :=
  if a = 0 then b
  else if b = 0 then a
  else if a = b then 0
  else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 3
  else if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 1
  else 2

/-- Fourth-root-of-unity phase in `pauliMatrix a * pauliMatrix b = pauliMulPhase a b • pauliMatrix _`. -/
def pauliMulPhase (a b : Fin 4) : ℂ :=
  if a = 0 ∨ b = 0 ∨ a = b then 1
  else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then Complex.I
  else -Complex.I

/-- Symplectic `𝔽₂²` coordinate `(x_bit, z_bit)` of `Fin 4` (`0 ↦ (0,0)`, `1 ↦ (1,0)`,
`2 ↦ (1,1)`, `3 ↦ (0,1)`). -/
def pauliSympPair (a : Fin 4) : ZMod 2 × ZMod 2 :=
  if a = 0 then (0, 0)
  else if a = 1 then (1, 0)
  else if a = 2 then (1, 1)
  else (0, 1)

/-- Inverse of `pauliSympPair`. -/
def sympPairToPauli (p : ZMod 2 × ZMod 2) : Fin 4 :=
  if p.1 = 0 then
    if p.2 = 0 then 0 else 3
  else
    if p.2 = 0 then 1 else 2

/-- Single-qubit symplectic form `ω((x₁, z₁), (x₂, z₂)) = x₁ z₂ + z₁ x₂` over `ZMod 2`. -/
def sympForm1 (u v : ZMod 2 × ZMod 2) : ZMod 2 :=
  u.1 * v.2 + u.2 * v.1

theorem pauliMatrix_mul_eq (a b : Fin 4) :
    pauliMatrix a * pauliMatrix b = pauliMulPhase a b • pauliMatrix (pauliMulIdx a b) := by
  fin_cases a <;> fin_cases b <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauliMatrix, pauliMulPhase, pauliMulIdx, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_mul_I]

theorem pauliMulPhase_norm (a b : Fin 4) : ‖pauliMulPhase a b‖ = 1 := by
  fin_cases a <;> fin_cases b <;> simp [pauliMulPhase]

theorem pauliMulPhase_self (a : Fin 4) : pauliMulPhase a a = 1 := by
  fin_cases a <;> simp [pauliMulPhase]

theorem pauliMulIdx_self (a : Fin 4) : pauliMulIdx a a = 0 := by
  fin_cases a <;> decide

theorem pauliMulIdx_comm (a b : Fin 4) : pauliMulIdx a b = pauliMulIdx b a := by
  fin_cases a <;> fin_cases b <;> decide

theorem pauliMulIdx_eq_zero_iff (a b : Fin 4) : pauliMulIdx a b = 0 ↔ a = b := by
  fin_cases a <;> fin_cases b <;> decide

theorem pauliMulPhase_comm_sympForm1 (a b : Fin 4) :
    pauliMulPhase a b =
      (if sympForm1 (pauliSympPair a) (pauliSympPair b) = 1 then (-1 : ℂ) else 1) *
        pauliMulPhase b a := by
  fin_cases a <;> fin_cases b <;>
    simp [pauliMulPhase, pauliSympPair, sympForm1]

theorem sympPairToPauli_left_inv (a : Fin 4) :
    sympPairToPauli (pauliSympPair a) = a := by
  fin_cases a <;> decide

theorem sympPairToPauli_right_inv (p : ZMod 2 × ZMod 2) :
    pauliSympPair (sympPairToPauli p) = p := by
  rcases p with ⟨x, z⟩
  fin_cases x <;> fin_cases z <;> decide

theorem pauliMatrix_trace_split (a : Fin 4) :
    pauliMatrix a 0 0 + pauliMatrix a 1 1 = if a = 0 then (2 : ℂ) else 0 := by
  fin_cases a <;> norm_num [pauliMatrix]

/-! ## 2. Multi-Qubit Pauli String Algebra, Symplectic Form, and Parseval Identity -/

/-- Canonical equivalence between `Bool` (`false = |0⟩`, `true = |1⟩`) and `Fin 2`. -/
def equivBitFin2 : Bool ≃ Fin 2 where
  toFun := bitToFin2
  invFun i := decide (i = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem bitToFin2_false : bitToFin2 false = 0 := rfl

theorem bitToFin2_true : bitToFin2 true = 1 := rfl

theorem pauliString_apply {M : ℕ} (p : Fin M → Fin 4) (x y : QubitBasis M) :
    pauliString p x y =
      ∏ i : Fin M, pauliMatrix (p i) (bitToFin2 (x i)) (bitToFin2 (y i)) := rfl

theorem pauliString_zero (M : ℕ) :
    pauliString (fun _ : Fin M => (0 : Fin 4)) = 1 := by
  ext x y
  rw [pauliString_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.one_apply_eq, pauliMatrix_zero]
    exact Finset.prod_eq_one fun i _ => by simp
  · have hne : ∃ i : Fin M, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    rcases hne with ⟨i₀, hi₀⟩
    rw [Matrix.one_apply_ne hxy]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [pauliMatrix_zero]
    have hbit : bitToFin2 (x i₀) ≠ bitToFin2 (y i₀) :=
      fun h => hi₀ (equivBitFin2.injective h)
    exact Matrix.one_apply_ne hbit

theorem pauliString_conjTranspose {M : ℕ} (p : Fin M → Fin 4) :
    (pauliString p)ᴴ = pauliString p := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliString_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := congr_fun (congr_fun (pauliMatrix_conjTranspose (p i)) (bitToFin2 (x i)))
    (bitToFin2 (y i))
  simpa [Matrix.conjTranspose_apply] using h

theorem pauliString_isHermitian {M : ℕ} (p : Fin M → Fin 4) :
    (pauliString p).IsHermitian :=
  pauliString_conjTranspose p

theorem sum_qubitBasis_prod {M : ℕ} (f : Fin M → Bool → ℂ) :
    (∑ y : Fin M → Bool, ∏ i : Fin M, f i (y i)) =
      ∏ i : Fin M, (f i false + f i true) := by
  rw [(Fintype.prod_sum f).symm]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [add_comm]

theorem pauliString_mul_eq {M : ℕ} (p q : Fin M → Fin 4) :
    pauliString p * pauliString q =
      (∏ i : Fin M, pauliMulPhase (p i) (q i)) •
        pauliString (fun i => pauliMulIdx (p i) (q i)) := by
  ext x z
  simp only [Matrix.mul_apply, pauliString_apply, Matrix.smul_apply, smul_eq_mul,
    ← Finset.prod_mul_distrib]
  have hsum := sum_qubitBasis_prod (M := M) (fun i b =>
    pauliMatrix (p i) (bitToFin2 (x i)) (bitToFin2 b) *
      pauliMatrix (q i) (bitToFin2 b) (bitToFin2 (z i)))
  change (∑ y : Fin M → Bool, ∏ i : Fin M,
    pauliMatrix (p i) (bitToFin2 (x i)) (bitToFin2 (y i)) *
      pauliMatrix (q i) (bitToFin2 (y i)) (bitToFin2 (z i))) = _
  rw [hsum]
  have hprod :
      (∏ i : Fin M,
        (pauliMatrix (p i) (bitToFin2 (x i)) 0 * pauliMatrix (q i) 0 (bitToFin2 (z i)) +
         pauliMatrix (p i) (bitToFin2 (x i)) 1 * pauliMatrix (q i) 1 (bitToFin2 (z i)))) =
      ∏ i : Fin M,
        pauliMulPhase (p i) (q i) *
          pauliMatrix (pauliMulIdx (p i) (q i)) (bitToFin2 (x i)) (bitToFin2 (z i)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hm := congr_fun (congr_fun (pauliMatrix_mul_eq (p i) (q i)) (bitToFin2 (x i)))
      (bitToFin2 (z i))
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] using hm
  simpa [bitToFin2_false, bitToFin2_true, Finset.prod_mul_distrib] using hprod

theorem pauliString_sq {M : ℕ} (p : Fin M → Fin 4) :
    pauliString p * pauliString p = 1 := by
  rw [pauliString_mul_eq]
  have hphase : (∏ i : Fin M, pauliMulPhase (p i) (p i)) = 1 :=
    Finset.prod_eq_one fun i _ => pauliMulPhase_self (p i)
  have hidx : (fun i : Fin M => pauliMulIdx (p i) (p i)) = (fun _ => 0) :=
    funext fun i => pauliMulIdx_self (p i)
  rw [hphase, hidx, one_smul, pauliString_zero]

theorem pauliString_mem_unitaryGroup {M : ℕ} (p : Fin M → Fin 4) :
    pauliString p ∈ Matrix.unitaryGroup (QubitBasis M) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliString_conjTranspose,
    pauliString_sq]

/-- Multi-qubit symplectic form `ω(p, q) = ∑_i ω_1(v(p_i), v(q_i)) ∈ ZMod 2`. -/
def sympForm {M : ℕ} (p q : Fin M → Fin 4) : ZMod 2 :=
  ∑ i : Fin M, sympForm1 (pauliSympPair (p i)) (pauliSympPair (q i))

private theorem zmod2_sign_mul (a b : ZMod 2) :
    (if a = 1 then (-1 : ℂ) else 1) * (if b = 1 then (-1 : ℂ) else 1) =
      if a + b = 1 then (-1 : ℂ) else 1 := by
  by_cases ha : a = 1
  · subst ha
    by_cases hb : b = 1
    · subst hb
      have h11 : ((1 : ZMod 2) + 1 = 1) ↔ False := by decide
      simp [h11]
    · have hb0 : b = 0 := by fin_cases b <;> first | rfl | exact (hb rfl).elim
      subst hb0
      norm_num
  · have ha0 : a = 0 := by fin_cases a <;> first | rfl | exact (ha rfl).elim
    subst ha0
    by_cases hb : b = 1
    · subst hb
      norm_num
    · have hb0 : b = 0 := by fin_cases b <;> first | rfl | exact (hb rfl).elim
      subst hb0
      have h00 : ((0 : ZMod 2) = 1) ↔ False := by decide
      simp [h00]

theorem zmod2_neg_one_pow_sum {ι : Type*} [Fintype ι] (f : ι → ZMod 2) :
    (∏ i : ι, (if f i = 1 then (-1 : ℂ) else 1)) =
      if (∑ i : ι, f i) = 1 then (-1 : ℂ) else 1 := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
      have h0 : ((0 : ZMod 2) = 1) ↔ False := by decide
      simp [h0]
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zmod2_sign_mul]

theorem pauliString_comm_eq {M : ℕ} (p q : Fin M → Fin 4) :
    pauliString p * pauliString q =
      (if sympForm p q = 1 then (-1 : ℂ) else 1) • (pauliString q * pauliString p) := by
  have hidx : (fun i : Fin M => pauliMulIdx (p i) (q i)) =
      (fun i : Fin M => pauliMulIdx (q i) (p i)) :=
    funext fun i => pauliMulIdx_comm (p i) (q i)
  rw [pauliString_mul_eq p q, pauliString_mul_eq q p, hidx, smul_smul]
  congr 1
  calc (∏ i : Fin M, pauliMulPhase (p i) (q i))
      = ∏ i : Fin M,
          ((if sympForm1 (pauliSympPair (p i)) (pauliSympPair (q i)) = 1 then (-1 : ℂ) else 1) *
            pauliMulPhase (q i) (p i)) :=
        Finset.prod_congr rfl fun i _ => pauliMulPhase_comm_sympForm1 (p i) (q i)
    _ = (∏ i : Fin M,
          (if sympForm1 (pauliSympPair (p i)) (pauliSympPair (q i)) = 1 then (-1 : ℂ) else 1)) *
          (∏ i : Fin M, pauliMulPhase (q i) (p i)) := Finset.prod_mul_distrib
    _ = (if sympForm p q = 1 then (-1 : ℂ) else 1) *
          (∏ i : Fin M, pauliMulPhase (q i) (p i)) := by
        rw [zmod2_neg_one_pow_sum]; rfl

theorem card_qubitBasis (M : ℕ) : Fintype.card (QubitBasis M) = 2 ^ M := by
  simp [QubitBasis]

theorem pauliString_trace_eq {M : ℕ} (p : Fin M → Fin 4) :
    (pauliString p).trace = if p = (fun _ => 0) then (2 : ℂ) ^ M else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, pauliString_apply]
  have hsum := sum_qubitBasis_prod (M := M) (fun i b =>
    pauliMatrix (p i) (bitToFin2 b) (bitToFin2 b))
  change (∑ y : Fin M → Bool, ∏ i : Fin M,
    pauliMatrix (p i) (bitToFin2 (y i)) (bitToFin2 (y i))) = _
  rw [hsum]
  simp only [bitToFin2_false, bitToFin2_true, pauliMatrix_trace_split]
  by_cases hp : p = fun _ => 0
  · subst hp
    simp
  · simp only [hp, ↓reduceIte]
    have hne : ∃ i : Fin M, p i ≠ 0 := by
      by_contra h
      push Not at h
      exact hp (funext h)
    rcases hne with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [hi₀]

theorem pauliString_trace_mul {M : ℕ} (p q : Fin M → Fin 4) :
    (pauliString p * pauliString q).trace = if p = q then (2 : ℂ) ^ M else 0 := by
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, pauliString_sq, Matrix.trace_one, card_qubitBasis, Nat.cast_pow,
      Nat.cast_ofNat]
  · simp only [hpq, ↓reduceIte, pauliString_mul_eq, Matrix.trace_smul, pauliString_trace_eq]
    have hne : (fun i => pauliMulIdx (p i) (q i)) ≠ (fun _ => 0) := by
      intro h
      apply hpq
      funext i
      exact (pauliMulIdx_eq_zero_iff (p i) (q i)).mp (congr_fun h i)
    simp [hne]

theorem pauliMatrix_complete_entry (b₁ b₂ c₁ c₂ : Fin 2) :
    (∑ a : Fin 4, star (pauliMatrix a b₁ b₂) * pauliMatrix a c₁ c₂) =
      if b₁ = c₁ ∧ b₂ = c₂ then (2 : ℂ) else 0 := by
  fin_cases b₁ <;> fin_cases b₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
    norm_num [Fin.sum_univ_four, pauliMatrix, Complex.I_mul_I]

theorem pauliString_complete_entry {M : ℕ} (x₁ y₁ x₂ y₂ : QubitBasis M) :
    (∑ p : Fin M → Fin 4, star (pauliString p y₁ x₁) * pauliString p y₂ x₂) =
      if x₁ = x₂ ∧ y₁ = y₂ then (2 : ℂ) ^ M else 0 := by
  have hfactor :
      (∑ p : Fin M → Fin 4, star (pauliString p y₁ x₁) * pauliString p y₂ x₂) =
      ∏ i : Fin M, ∑ a : Fin 4,
        star (pauliMatrix a (bitToFin2 (y₁ i)) (bitToFin2 (x₁ i))) *
          pauliMatrix a (bitToFin2 (y₂ i)) (bitToFin2 (x₂ i)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [pauliString_apply, star_prod, Finset.prod_mul_distrib]
  rw [hfactor]
  simp_rw [pauliMatrix_complete_entry]
  by_cases hxy : x₁ = x₂ ∧ y₁ = y₂
  · rcases hxy with ⟨rfl, rfl⟩
    simp
  · simp only [hxy, ↓reduceIte]
    have hne : ∃ i : Fin M, ¬ (bitToFin2 (y₁ i) = bitToFin2 (y₂ i) ∧
        bitToFin2 (x₁ i) = bitToFin2 (x₂ i)) := by
      by_contra h
      push Not at h
      apply hxy
      exact ⟨funext fun i => equivBitFin2.injective (h i).2,
        funext fun i => equivBitFin2.injective (h i).1⟩
    rcases hne with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [hi₀]

/-- **Pauli-Basis Parseval Identity**: for every `2^M × 2^M` matrix `A`,
`∑_{p ∈ Fin 4^M} |Tr(A P_p)|² = 2^M ∑_{x, y} |A_{x, y}|²`. -/
theorem sum_norm_sq_trace_mul_pauliString {M : ℕ}
    (A : Matrix (QubitBasis M) (QubitBasis M) ℂ) :
    (∑ p : Fin M → Fin 4, ‖(A * pauliString p).trace‖ ^ 2) =
      (2 : ℝ) ^ M * ∑ x : QubitBasis M, ∑ y : QubitBasis M, ‖A x y‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hnorm : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = star z * z := fun z => by
    exact_mod_cast (complex_star_mul_eq_norm_sq z).symm
  simp_rw [hnorm]
  have htr : ∀ p : Fin M → Fin 4,
      (A * pauliString p).trace =
        ∑ x : QubitBasis M, ∑ y : QubitBasis M, A x y * pauliString p y x := by
    intro p
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp_rw [htr, star_sum, star_mul]
  calc (∑ p : Fin M → Fin 4,
        (∑ x₁ : QubitBasis M, ∑ y₁ : QubitBasis M,
          star (pauliString p y₁ x₁) * star (A x₁ y₁)) *
        (∑ x₂ : QubitBasis M, ∑ y₂ : QubitBasis M,
          A x₂ y₂ * pauliString p y₂ x₂))
      = ∑ x₁ : QubitBasis M, ∑ y₁ : QubitBasis M,
          ∑ x₂ : QubitBasis M, ∑ y₂ : QubitBasis M,
            star (A x₁ y₁) * A x₂ y₂ *
              (∑ p : Fin M → Fin 4, star (pauliString p y₁ x₁) * pauliString p y₂ x₂) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        refine Finset.sum_congr rfl fun p _ => by ring
    _ = (2 : ℂ) ^ M * ∑ x : QubitBasis M, ∑ y : QubitBasis M, star (A x y) * A x y := by
        simp_rw [pauliString_complete_entry]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_eq_single x₁]
        · rw [Finset.sum_eq_single y₁]
          · simp [mul_comm, mul_left_comm]
          · intro y₂ _ hy₂; simp [Ne.symm hy₂]
          · intro h; exact (h (Finset.mem_univ y₁)).elim
        · intro x₂ _ hx₂
          refine Finset.sum_eq_zero fun y₂ _ => ?_
          simp [Ne.symm hx₂]
        · intro h; exact (h (Finset.mem_univ x₁)).elim

/-- Two `M`-qubit matrices with identical Pauli-string trace expectations are equal. -/
theorem eq_of_trace_mul_pauliString_eq {M : ℕ}
    {A B : Matrix (QubitBasis M) (QubitBasis M) ℂ}
    (h : ∀ p : Fin M → Fin 4, (A * pauliString p).trace = (B * pauliString p).trace) :
    A = B := by
  have hzero : (∑ p : Fin M → Fin 4, ‖((A - B) * pauliString p).trace‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [sub_mul, Matrix.trace_sub, h p, sub_self, norm_zero, sq, mul_zero]
  rw [sum_norm_sq_trace_mul_pauliString] at hzero
  have hpow : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hsum0 : (∑ x : QubitBasis M, ∑ y : QubitBasis M, ‖(A - B) x y‖ ^ 2) = 0 := by
    rcases mul_eq_zero.mp hzero with h1 | h2
    · linarith
    · exact h2
  have hentry : ∀ x y : QubitBasis M, (A - B) x y = 0 := by
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
      Finset.sum_nonneg (fun y _ => sq_nonneg ‖(A - B) x y‖))).mp hsum0
    intro x y
    have hcol := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
      sq_nonneg ‖(A - B) x y‖)).mp (hrow x (Finset.mem_univ x))
    have hxy := hcol y (Finset.mem_univ y)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hxy)
  ext x y
  exact sub_eq_zero.mp (hentry x y)

/-! ## 3. Pure Projectors, Ancilla Partial Trace, and Density Matrix Constructors -/

/-- All-zero computational basis state vector `|0^M⟩ : QubitBasis M → ℂ`. -/
def allZeroVec (M : ℕ) : QubitBasis M → ℂ :=
  fun x => if x = allZeroBasis M then 1 else 0

theorem sum_norm_sq_allZeroVec (M : ℕ) :
    (∑ x : QubitBasis M, ‖allZeroVec M x‖ ^ 2) = 1 := by
  rw [Finset.sum_eq_single (allZeroBasis M)]
  · simp [allZeroVec]
  · intro x _ hx; simp [allZeroVec, hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem mulVec_allZeroVec {M : ℕ} (C : Matrix (QubitBasis M) (QubitBasis M) ℂ) :
    C *ᵥ allZeroVec M = fun x => C x (allZeroBasis M) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, allZeroVec]
  rw [Finset.sum_eq_single (allZeroBasis M)]
  · simp
  · intro y _ hy; simp [hy]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem pureProjMat_apply {ι : Type*} (ψ : ι → ℂ) (i j : ι) :
    pureProjMat ψ i j = ψ i * star (ψ j) := rfl

theorem pureProjMat_conjTranspose {ι : Type*} (ψ : ι → ℂ) :
    (pureProjMat ψ)ᴴ = pureProjMat ψ := by
  ext i j
  simp [pureProjMat_apply, Matrix.conjTranspose_apply, mul_comm]

theorem trace_mul_pureProjMat {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    (H * pureProjMat ψ).trace = star ψ ⬝ᵥ (H *ᵥ ψ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureProjMat_apply,
    dotProduct, Pi.star_apply, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem trace_pureProjMat_mul {ι : Type*} [Fintype ι]
    (ψ : ι → ℂ) (H : Matrix ι ι ℂ) :
    (pureProjMat ψ * H).trace = star ψ ⬝ᵥ (H *ᵥ ψ) := by
  rw [Matrix.trace_mul_comm, trace_mul_pureProjMat]

theorem mul_pureProjMat_conjTranspose {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    U * pureProjMat ψ * Uᴴ = pureProjMat (U *ᵥ ψ) := by
  ext i j
  simp only [Matrix.mul_apply, pureProjMat_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul']
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => by ring

theorem sum_norm_sq_unitary_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (ψ : ι → ℂ) :
    (∑ i : ι, ‖(U *ᵥ ψ) i‖ ^ 2) = ∑ i : ι, ‖ψ i‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hnorm : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = star z * z := fun z => by
    exact_mod_cast (complex_star_mul_eq_norm_sq z).symm
  simp_rw [hnorm]
  change star (U *ᵥ ψ) ⬝ᵥ (U *ᵥ ψ) = star ψ ⬝ᵥ ψ
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  rw [hUU, Matrix.vecMul_one]

/-- Density matrix `Tr_A(|Ψ⟩⟨Ψ|)` obtained by tracing out `A` ancilla qubits from a unit vector `Ψ`. -/
def densityOfPureAncilla (N A : ℕ) {Ψ : QubitBasis (N + A) → ℂ}
    (hΨ : ∑ x : QubitBasis (N + A), ‖Ψ x‖ ^ 2 = 1) :
    DensityMatrix (QubitBasis N) where
  mat := partialTraceAncillaMat N A (pureProjMat Ψ)
  posSemidef := by
    unfold partialTraceAncillaMat
    refine posSemidef_partialTraceRight ?_
    exact (Matrix.posSemidef_vecMulVec_self_star Ψ).submatrix (splitBasis N A)
  trace_one := by
    unfold partialTraceAncillaMat
    rw [trace_partialTraceRight]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, pureProjMat_apply]
    have hcomp := (splitBasis N A).sum_comp (fun x => Ψ x * star (Ψ x))
    rw [hcomp]
    simpa [DensityMatrix.pureVec, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply] using
      (DensityMatrix.pureVec hΨ).trace_one

/-- Pad an `N`-qubit Pauli index string with `A` trailing identities (`0`). -/
def padPauli (N A : ℕ) (p : Fin N → Fin 4) : Fin (N + A) → Fin 4 :=
  fun i => if h : i.1 < N then p ⟨i.1, h⟩ else 0

theorem pauliString_padPauli_split (N A : ℕ) (p : Fin N → Fin 4)
    (x₁ y₁ : QubitBasis N) (x₂ y₂ : QubitBasis A) :
    pauliString (padPauli N A p) (splitBasis N A (x₁, x₂)) (splitBasis N A (y₁, y₂)) =
      if x₂ = y₂ then pauliString p x₁ y₁ else 0 := by
  rw [pauliString_apply]
  let e : Fin N ⊕ Fin A ≃ Fin (N + A) := finSumFinEquiv
  rw [← Equiv.prod_comp e]
  rw [Fintype.prod_sum_type]
  have hL : (∏ i : Fin N,
      pauliMatrix (padPauli N A p (e (Sum.inl i)))
        (bitToFin2 (splitBasis N A (x₁, x₂) (e (Sum.inl i))))
        (bitToFin2 (splitBasis N A (y₁, y₂) (e (Sum.inl i))))) = pauliString p x₁ y₁ := by
    rw [pauliString_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : (e (Sum.inl i)).1 = i.1 := rfl
    have hlt : i.1 < N := i.2
    simp [e, padPauli, splitBasis, hlt]
  have hR : (∏ j : Fin A,
      pauliMatrix (padPauli N A p (e (Sum.inr j)))
        (bitToFin2 (splitBasis N A (x₁, x₂) (e (Sum.inr j))))
        (bitToFin2 (splitBasis N A (y₁, y₂) (e (Sum.inr j))))) =
      if x₂ = y₂ then (1 : ℂ) else 0 := by
    have hterm : ∀ j : Fin A,
        pauliMatrix (padPauli N A p (e (Sum.inr j)))
          (bitToFin2 (splitBasis N A (x₁, x₂) (e (Sum.inr j))))
          (bitToFin2 (splitBasis N A (y₁, y₂) (e (Sum.inr j)))) =
        pauliMatrix 0 (bitToFin2 (x₂ j)) (bitToFin2 (y₂ j)) := by
      intro j
      have hj : (e (Sum.inr j)).1 = N + j.1 := rfl
      have hnlt : ¬ (N + j.1 < N) := by omega
      simp [e, padPauli, splitBasis, hnlt]
    simp_rw [hterm]
    have h0 := congr_fun (congr_fun (pauliString_zero A) x₂) y₂
    rw [pauliString_apply] at h0
    rw [h0]
    by_cases hxy : x₂ = y₂
    · subst hxy; simp
    · simp [hxy, Matrix.one_apply_ne hxy]
  rw [hL, hR]
  by_cases hxy : x₂ = y₂ <;> simp [hxy]

/-- Lift an `N`-qubit operator `H` to `N + A` qubits as `H ⊗ I_{2^A}` via `splitBasis N A`. -/
def liftSystemMat (N A : ℕ) (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) :
    Matrix (QubitBasis (N + A)) (QubitBasis (N + A)) ℂ :=
  (H ⊗ₖ (1 : Matrix (QubitBasis A) (QubitBasis A) ℂ)).submatrix
    (splitBasis N A).symm (splitBasis N A).symm

theorem trace_partialTraceAncillaMat_mul (N A : ℕ)
    (M : Matrix (QubitBasis (N + A)) (QubitBasis (N + A)) ℂ)
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) :
    (partialTraceAncillaMat N A M * H).trace = (M * liftSystemMat N A H).trace := by
  unfold partialTraceAncillaMat liftSystemMat
  have h1 : (partialTraceRight (M.submatrix (splitBasis N A) (splitBasis N A)) * H).trace =
      hsInner Hᴴ (partialTraceRight (M.submatrix (splitBasis N A) (splitBasis N A))) := by
    rw [Matrix.trace_mul_comm]; simp [hsInner]
  rw [h1, hsInner_partialTraceRight]
  simp only [hsInner, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_one, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.submatrix_apply]
  have hcomp1 := ((splitBasis N A).sum_comp (fun u : QubitBasis (N + A) =>
    (∑ v : QubitBasis (N + A),
      M u v * (H ⊗ₖ (1 : Matrix (QubitBasis A) (QubitBasis A) ℂ))
        ((splitBasis N A).symm v) ((splitBasis N A).symm u) : ℂ))).symm
  rw [hcomp1]
  have hcomp2 : ∀ p : QubitBasis N × QubitBasis A,
      (∑ v : QubitBasis (N + A),
        M (splitBasis N A p) v * (H ⊗ₖ (1 : Matrix (QubitBasis A) (QubitBasis A) ℂ))
          ((splitBasis N A).symm v) ((splitBasis N A).symm (splitBasis N A p))) =
      ∑ q : QubitBasis N × QubitBasis A,
        M (splitBasis N A p) (splitBasis N A q) *
          (H ⊗ₖ (1 : Matrix (QubitBasis A) (QubitBasis A) ℂ)) q p := by
    intro p
    rw [← (splitBasis N A).sum_comp (fun v : QubitBasis (N + A) =>
      (M (splitBasis N A p) v * (H ⊗ₖ (1 : Matrix (QubitBasis A) (QubitBasis A) ℂ))
        ((splitBasis N A).symm v) ((splitBasis N A).symm (splitBasis N A p)) : ℂ))]
    refine Finset.sum_congr rfl fun q _ => by simp only [Equiv.symm_apply_apply]
  simp_rw [hcomp2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => mul_comm _ _

theorem liftSystemMat_pauliString (N A : ℕ) (p : Fin N → Fin 4) :
    liftSystemMat N A (pauliString p) = pauliString (padPauli N A p) := by
  ext u v
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ := (splitBasis N A).surjective u
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (splitBasis N A).surjective v
  rw [pauliString_padPauli_split]
  simp only [liftSystemMat, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h : x₂ = y₂ <;> simp [h]

theorem trace_partialTraceAncillaMat_mul_pauliString (N A : ℕ)
    (M : Matrix (QubitBasis (N + A)) (QubitBasis (N + A)) ℂ) (p : Fin N → Fin 4) :
    (partialTraceAncillaMat N A M * pauliString p).trace =
      (M * pauliString (padPauli N A p)).trace := by
  rw [trace_partialTraceAncillaMat_mul, liftSystemMat_pauliString]

/-! ## 4. Clifford Group Closure, Diagonal Unitaries, and `GL(M, 𝔽₂)` Permutation Cliffords -/

theorem isCliffordUnitary_one (M : ℕ) :
    IsCliffordUnitary M (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ) := by
  refine ⟨one_mem _, fun p => ⟨false, p, ?_⟩⟩
  simp

theorem isCliffordUnitary_mul {M : ℕ}
    {U V : Matrix (QubitBasis M) (QubitBasis M) ℂ}
    (hU : IsCliffordUnitary M U) (hV : IsCliffordUnitary M V) :
    IsCliffordUnitary M (U * V) := by
  refine ⟨Submonoid.mul_mem _ hU.1 hV.1, fun p => ?_⟩
  rcases hV.2 p with ⟨s₁, q₁, hq₁⟩
  rcases hU.2 q₁ with ⟨s₂, q₂, hq₂⟩
  refine ⟨xor s₁ s₂, q₂, ?_⟩
  have hassoc : (U * V) * pauliString p * (U * V)ᴴ = U * (V * pauliString p * Vᴴ) * Uᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hassoc, hq₁, Matrix.mul_smul, Matrix.smul_mul, hq₂, smul_smul]
  congr 1
  cases s₁ <;> cases s₂ <;> norm_num

theorem isCliffordUnitary_conjTranspose {M : ℕ}
    {U : Matrix (QubitBasis M) (QubitBasis M) ℂ}
    (hU : IsCliffordUnitary M U) :
    IsCliffordUnitary M Uᴴ := by
  have hU_inv : Uᴴ ∈ Matrix.unitaryGroup (QubitBasis M) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU.1)
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU.1)
  have hUU' : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU.1)
  refine ⟨hU_inv, fun q => ?_⟩
  -- Map `p ↦ q_p` under `U` is injective on the finite type `Fin M → Fin 4`, hence surjective!
  let f : (Fin M → Fin 4) → (Fin M → Fin 4) := fun p => (hU.2 p).choose_spec.choose
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ hfp
    have h1 := (hU.2 p₁).choose_spec.choose_spec
    have h2 := (hU.2 p₂).choose_spec.choose_spec
    change U * pauliString p₁ * Uᴴ = _ • pauliString (f p₁) at h1
    change U * pauliString p₂ * Uᴴ = _ • pauliString (f p₂) at h2
    rw [← hfp] at h2
    set s₁ := (hU.2 p₁).choose
    set s₂ := (hU.2 p₂).choose
    have hprod : (U * pauliString p₁ * Uᴴ) * (U * pauliString p₂ * Uᴴ) =
        U * (pauliString p₁ * pauliString p₂) * Uᴴ := by
      calc (U * pauliString p₁ * Uᴴ) * (U * pauliString p₂ * Uᴴ)
          = U * pauliString p₁ * (Uᴴ * U) * pauliString p₂ * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (pauliString p₁ * pauliString p₂) * Uᴴ := by
              rw [hUU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    have htr1 : ((U * (pauliString p₁ * pauliString p₂) * Uᴴ)).trace =
        (pauliString p₁ * pauliString p₂).trace := by
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    have htr2 : ((U * pauliString p₁ * Uᴴ) * (U * pauliString p₂ * Uᴴ)).trace ≠ 0 := by
      rw [h1, h2, smul_mul_smul_comm, pauliString_sq, Matrix.trace_smul, Matrix.trace_one,
        card_qubitBasis]
      have hs : (if s₁ = true then (-1 : ℂ) else 1) * (if s₂ = true then (-1 : ℂ) else 1) ≠ 0 := by
        cases s₁ <;> cases s₂ <;> norm_num
      have h2M : ((2 ^ M : ℕ) : ℂ) ≠ 0 := by positivity
      exact mul_ne_zero hs h2M
    rw [hprod, htr1, pauliString_trace_mul] at htr2
    by_contra hne
    simp [hne] at htr2
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  rcases hf_surj q with ⟨p, rfl⟩
  set s := (hU.2 p).choose
  have hp : U * pauliString p * Uᴴ = (if s then (-1 : ℂ) else 1) • pauliString (f p) :=
    (hU.2 p).choose_spec.choose_spec
  refine ⟨s, p, ?_⟩
  have hconj : Uᴴ * (U * pauliString p * Uᴴ) * U = pauliString p := by
    calc Uᴴ * (U * pauliString p * Uᴴ) * U
        = (Uᴴ * U) * pauliString p * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = pauliString p := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  rw [hp, Matrix.mul_smul, Matrix.smul_mul] at hconj
  have hsign : (if s then (-1 : ℂ) else 1) • ((if s then (-1 : ℂ) else 1) •
      (Uᴴ * pauliString (f p) * U)) = Uᴴ * pauliString (f p) * U := by
    rw [smul_smul]
    have hsq : (if s then (-1 : ℂ) else 1) * (if s then (-1 : ℂ) else 1) = 1 := by
      cases s <;> norm_num
    rw [hsq, one_smul]
  rw [Matrix.conjTranspose_conjTranspose]
  rw [← hsign, hconj]

theorem isStabilizerVec_norm_sq {M : ℕ} {ψ : QubitBasis M → ℂ}
    (hψ : IsStabilizerVec M ψ) :
    (∑ x : QubitBasis M, ‖ψ x‖ ^ 2) = 1 := by
  rcases hψ with ⟨C, hC, rfl⟩
  rw [← mulVec_allZeroVec C, sum_norm_sq_unitary_mulVec hC.1, sum_norm_sq_allZeroVec]

theorem isStabilizerVec_clifford_mulVec {M : ℕ}
    {U : Matrix (QubitBasis M) (QubitBasis M) ℂ} (hU : IsCliffordUnitary M U)
    {ψ : QubitBasis M → ℂ} (hψ : IsStabilizerVec M ψ) :
    IsStabilizerVec M (U *ᵥ ψ) := by
  rcases hψ with ⟨C, hC, rfl⟩
  refine ⟨U * C, isCliffordUnitary_mul hU hC, ?_⟩
  rw [← mulVec_allZeroVec C, Matrix.mulVec_mulVec, mulVec_allZeroVec]

theorem isDiagonalUnitary_mem_unitaryGroup {M : ℕ}
    {Φ : Matrix (QubitBasis M) (QubitBasis M) ℂ}
    (hΦ : IsDiagonalUnitary M Φ) :
    Φ ∈ Matrix.unitaryGroup (QubitBasis M) ℂ := by
  rcases hΦ with ⟨θ, rfl⟩
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Pi.star_def, Matrix.diagonal_mul_diagonal]
  have h1 : (fun x : QubitBasis M =>
      Complex.exp ((θ x : ℂ) * Complex.I) * star (Complex.exp ((θ x : ℂ) * Complex.I))) =
      fun _ => (1 : ℂ) := by
    funext x
    rw [complex_mul_star_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [h1, Matrix.diagonal_one]

theorem isDiagonalUnitary_one (M : ℕ) :
    IsDiagonalUnitary M (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ) := by
  refine ⟨fun _ => 0, ?_⟩
  simp [Matrix.diagonal_one]

theorem clifford_conj_sympForm {M : ℕ}
    {U : Matrix (QubitBasis M) (QubitBasis M) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (QubitBasis M) ℂ)
    {p₁ p₂ q₁ q₂ : Fin M → Fin 4} {s₁ s₂ : Bool}
    (h₁ : U * pauliString p₁ * Uᴴ = (if s₁ then (-1 : ℂ) else 1) • pauliString q₁)
    (h₂ : U * pauliString p₂ * Uᴴ = (if s₂ then (-1 : ℂ) else 1) • pauliString q₂) :
    sympForm q₁ q₂ = sympForm p₁ p₂ := by
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hmul : ∀ a b : Fin M → Fin 4,
      (U * pauliString a * Uᴴ) * (U * pauliString b * Uᴴ) =
        U * (pauliString a * pauliString b) * Uᴴ := by
    intro a b
    calc (U * pauliString a * Uᴴ) * (U * pauliString b * Uᴴ)
        = U * pauliString a * (Uᴴ * U) * pauliString b * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (pauliString a * pauliString b) * Uᴴ := by
          rw [hUU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hL : (U * pauliString p₁ * Uᴴ) * (U * pauliString p₂ * Uᴴ) =
      (if sympForm p₁ p₂ = 1 then (-1 : ℂ) else 1) •
        ((U * pauliString p₂ * Uᴴ) * (U * pauliString p₁ * Uᴴ)) := by
    rw [hmul p₁ p₂, hmul p₂ p₁, pauliString_comm_eq p₁ p₂, Matrix.mul_smul, Matrix.smul_mul]
  have hR : (U * pauliString p₁ * Uᴴ) * (U * pauliString p₂ * Uᴴ) =
      (if sympForm q₁ q₂ = 1 then (-1 : ℂ) else 1) •
        ((U * pauliString p₂ * Uᴴ) * (U * pauliString p₁ * Uᴴ)) := by
    have h12 : (U * pauliString p₁ * Uᴴ) * (U * pauliString p₂ * Uᴴ) =
        ((if s₁ then (-1 : ℂ) else 1) * (if s₂ then (-1 : ℂ) else 1)) •
          (pauliString q₁ * pauliString q₂) := by
      rw [h₁, h₂, smul_mul_smul_comm]
    have h21 : (U * pauliString p₂ * Uᴴ) * (U * pauliString p₁ * Uᴴ) =
        ((if s₂ then (-1 : ℂ) else 1) * (if s₁ then (-1 : ℂ) else 1)) •
          (pauliString q₂ * pauliString q₁) := by
      rw [h₂, h₁, smul_mul_smul_comm]
    rw [h12, h21, pauliString_comm_eq q₁ q₂, smul_smul, smul_smul]
    congr 1
    ring
  rw [hR] at hL
  set A := (U * pauliString p₂ * Uᴴ) * (U * pauliString p₁ * Uᴴ)
  have hU_inv : Uᴴ ∈ Matrix.unitaryGroup (QubitBasis M) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hA_unit : A ∈ Matrix.unitaryGroup (QubitBasis M) ℂ :=
    Submonoid.mul_mem _
      (Submonoid.mul_mem _ (Submonoid.mul_mem _ hU (pauliString_mem_unitaryGroup p₂)) hU_inv)
      (Submonoid.mul_mem _ (Submonoid.mul_mem _ hU (pauliString_mem_unitaryGroup p₁)) hU_inv)
  have hAA : A * Aᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hA_unit)
  have htr_eq := congr_arg (fun X => (X * Aᴴ).trace) hL
  simp only [Matrix.smul_mul, hAA, Matrix.trace_smul, Matrix.trace_one, card_qubitBasis] at htr_eq
  have h2M : ((2 ^ M : ℕ) : ℂ) ≠ 0 := by positivity
  have hsc : (if sympForm q₁ q₂ = 1 then (-1 : ℂ) else 1) =
      if sympForm p₁ p₂ = 1 then (-1 : ℂ) else 1 :=
    mul_right_cancel₀ h2M htr_eq
  generalize sympForm q₁ q₂ = hq at hsc ⊢
  generalize sympForm p₁ p₂ = hp at hsc ⊢
  by_cases hq1 : hq = 1
  · subst hq1
    by_cases hp1 : hp = 1
    · subst hp1; rfl
    · simp [hp1] at hsc; norm_num at hsc
  · have hq0 : hq = 0 := by fin_cases hq <;> first | rfl | exact (hq1 rfl).elim
    by_cases hp1 : hp = 1
    · subst hp1; simp [hq1] at hsc; norm_num at hsc
    · have hp0 : hp = 0 := by fin_cases hp <;> first | rfl | exact (hp1 rfl).elim
      rw [hq0, hp0]

theorem isCliffordUnitary_pauliString {M : ℕ} (r : Fin M → Fin 4) :
    IsCliffordUnitary M (pauliString r) := by
  refine ⟨pauliString_mem_unitaryGroup r, fun p => ?_⟩
  refine ⟨decide (sympForm r p = 1), p, ?_⟩
  rw [pauliString_conjTranspose, pauliString_comm_eq r p, Matrix.smul_mul, Matrix.mul_assoc,
    pauliString_sq, Matrix.mul_one]
  by_cases h : sympForm r p = 1 <;> simp [h]

/-- Embed a single-qubit `2 × 2` matrix `u` on wire `q : Fin M` tensored with `I_2` elsewhere. -/
def embedSingleGate {M : ℕ} (q : Fin M) (u : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (QubitBasis M) (QubitBasis M) ℂ :=
  Matrix.of fun x y =>
    ∏ i : Fin M, (if i = q then u else 1) (bitToFin2 (x i)) (bitToFin2 (y i))

theorem embedSingleGate_conjTranspose {M : ℕ} (q : Fin M) (u : Matrix (Fin 2) (Fin 2) ℂ) :
    (embedSingleGate q u)ᴴ = embedSingleGate q uᴴ := by
  ext x y
  simp only [embedSingleGate, Matrix.of_apply, Matrix.conjTranspose_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i = q
  · subst hi; simp [Matrix.conjTranspose_apply]
  · simp [hi, Matrix.one_apply, eq_comm]

theorem embedSingleGate_mul {M : ℕ} (q : Fin M) (u v : Matrix (Fin 2) (Fin 2) ℂ) :
    embedSingleGate q u * embedSingleGate q v = embedSingleGate q (u * v) := by
  ext x z
  simp only [Matrix.mul_apply, embedSingleGate, Matrix.of_apply, ← Finset.prod_mul_distrib]
  have hsum := sum_qubitBasis_prod (M := M) (fun i b =>
    (if i = q then u else 1) (bitToFin2 (x i)) (bitToFin2 b) *
      (if i = q then v else 1) (bitToFin2 b) (bitToFin2 (z i)))
  change (∑ y : Fin M → Bool, ∏ i : Fin M,
    (if i = q then u else 1) (bitToFin2 (x i)) (bitToFin2 (y i)) *
      (if i = q then v else 1) (bitToFin2 (y i)) (bitToFin2 (z i))) = _
  rw [hsum]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i = q
  · subst hi
    simp [Matrix.mul_apply, Fin.sum_univ_two, bitToFin2_false, bitToFin2_true]
  · simp only [hi, ↓reduceIte]
    have h1 := congr_fun (congr_fun (Matrix.one_mul (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (bitToFin2 (x i))) (bitToFin2 (z i))
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h1
    exact h1

theorem embedSingleGate_one {M : ℕ} (q : Fin M) :
    embedSingleGate q (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  have h : embedSingleGate q (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      pauliString (fun _ : Fin M => (0 : Fin 4)) := by
    ext x y
    simp only [embedSingleGate, pauliString_apply, Matrix.of_apply, pauliMatrix_zero]
    refine Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl
  rw [h, pauliString_zero]

theorem embedSingleGate_conj_pauliString {M : ℕ} (q : Fin M)
    (u : Matrix (Fin 2) (Fin 2) ℂ)
    (p : Fin M → Fin 4) (s : Bool) (b : Fin 4)
    (hconj : u * pauliMatrix (p q) * uᴴ = (if s then (-1 : ℂ) else 1) • pauliMatrix b) :
    embedSingleGate q u * pauliString p * (embedSingleGate q u)ᴴ =
      (if s then (-1 : ℂ) else 1) • pauliString (Function.update p q b) := by
  have h1 : ∀ (v : Matrix (Fin 2) (Fin 2) ℂ) (r : Fin M → Fin 4) (x z : QubitBasis M),
      (embedSingleGate q v * pauliString r) x z =
        ∏ i : Fin M, ((if i = q then v else 1) * pauliMatrix (r i))
          (bitToFin2 (x i)) (bitToFin2 (z i)) := by
    intro v r x z
    simp only [Matrix.mul_apply, embedSingleGate, pauliString_apply, Matrix.of_apply,
      ← Finset.prod_mul_distrib]
    have hsum := sum_qubitBasis_prod (M := M) (fun i b₀ =>
      (if i = q then v else 1) (bitToFin2 (x i)) (bitToFin2 b₀) *
        pauliMatrix (r i) (bitToFin2 b₀) (bitToFin2 (z i)))
    change (∑ y : Fin M → Bool, ∏ i : Fin M,
      (if i = q then v else 1) (bitToFin2 (x i)) (bitToFin2 (y i)) *
        pauliMatrix (r i) (bitToFin2 (y i)) (bitToFin2 (z i))) = _
    rw [hsum]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Fin.sum_univ_two, bitToFin2_false, bitToFin2_true]
  ext x z
  rw [embedSingleGate_conjTranspose]
  rw [Matrix.mul_apply]
  simp_rw [h1, embedSingleGate, Matrix.of_apply, ← Finset.prod_mul_distrib]
  have hsum := sum_qubitBasis_prod (M := M) (fun i b₀ =>
    ((if i = q then u else 1) * pauliMatrix (p i)) (bitToFin2 (x i)) (bitToFin2 b₀) *
      (if i = q then uᴴ else 1) (bitToFin2 b₀) (bitToFin2 (z i)))
  change (∑ y : Fin M → Bool, ∏ i : Fin M,
    ((if i = q then u else 1) * pauliMatrix (p i)) (bitToFin2 (x i)) (bitToFin2 (y i)) *
      (if i = q then uᴴ else 1) (bitToFin2 (y i)) (bitToFin2 (z i))) = _
  rw [hsum]
  have hfactor : ∀ i : Fin M,
      (((if i = q then u else 1) * pauliMatrix (p i)) (bitToFin2 (x i)) 0 *
          (if i = q then uᴴ else 1) 0 (bitToFin2 (z i)) +
       ((if i = q then u else 1) * pauliMatrix (p i)) (bitToFin2 (x i)) 1 *
          (if i = q then uᴴ else 1) 1 (bitToFin2 (z i))) =
      (if i = q then (if s then (-1 : ℂ) else 1) else 1) *
        pauliMatrix (Function.update p q b i) (bitToFin2 (x i)) (bitToFin2 (z i)) := by
    intro i
    have hm :
        (((if i = q then u else 1) * pauliMatrix (p i)) (bitToFin2 (x i)) 0 *
            (if i = q then uᴴ else 1) 0 (bitToFin2 (z i)) +
         ((if i = q then u else 1) * pauliMatrix (p i)) (bitToFin2 (x i)) 1 *
            (if i = q then uᴴ else 1) 1 (bitToFin2 (z i))) =
        ((if i = q then u else 1) * pauliMatrix (p i) * (if i = q then uᴴ else 1))
          (bitToFin2 (x i)) (bitToFin2 (z i)) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hm]
    by_cases hi : i = q
    · subst hi
      simp [hconj]
    · simp [hi]
  simp only [bitToFin2_false, bitToFin2_true]
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib]
  have hsc : (∏ i : Fin M, (if i = q then (if s then (-1 : ℂ) else 1) else 1)) =
      if s then (-1 : ℂ) else 1 := by
    rw [Finset.prod_eq_single q]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact (h (Finset.mem_univ q)).elim
  rw [hsc]
  rfl

/-- Single-qubit phase gate `S = diag(1, i)`. -/
def singleQubitS : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 0; 0, Complex.I]

theorem isCliffordUnitary_embedSingleH {M : ℕ} (q : Fin M) :
    IsCliffordUnitary M (embedSingleGate q singleQubitH) := by
  set H₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 1; 1, -1]
  have hc2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
    have hR : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    have hC := congr_arg (Complex.ofReal) hR
    push_cast at hC ⊢
    exact hC
  have hH_sym : singleQubitHᴴ = singleQubitH := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [singleQubitH, Matrix.conjTranspose_apply]
  have hHH : singleQubitH * singleQubitHᴴ = 1 := by
    rw [hH_sym]
    change (((1 / Real.sqrt 2 : ℝ) : ℂ) • H₀) * (((1 / Real.sqrt 2 : ℝ) : ℂ) • H₀) = 1
    rw [smul_mul_smul_comm, hc2]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [H₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hunit : embedSingleGate q singleQubitH ∈ Matrix.unitaryGroup (QubitBasis M) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, embedSingleGate_conjTranspose,
      embedSingleGate_mul, hHH, embedSingleGate_one]
  refine ⟨hunit, fun p => ?_⟩
  let hMap : Fin 4 → Bool × Fin 4 := fun a =>
    if a = 0 then (false, 0)
    else if a = 1 then (false, 3)
    else if a = 2 then (true, 2)
    else (false, 1)
  refine ⟨(hMap (p q)).1, Function.update p q (hMap (p q)).2,
    embedSingleGate_conj_pauliString q singleQubitH p _ _ ?_⟩
  generalize p q = ha
  rw [hH_sym]
  change (((1 / Real.sqrt 2 : ℝ) : ℂ) • H₀) * pauliMatrix ha *
      (((1 / Real.sqrt 2 : ℝ) : ℂ) • H₀) = _
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2]
  fin_cases ha <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [hMap, H₀, pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem isCliffordUnitary_embedSingleS {M : ℕ} (q : Fin M) :
    IsCliffordUnitary M (embedSingleGate q singleQubitS) := by
  have hSS : singleQubitS * singleQubitSᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [singleQubitS, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Complex.I_mul_I]
  have hunit : embedSingleGate q singleQubitS ∈ Matrix.unitaryGroup (QubitBasis M) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, embedSingleGate_conjTranspose,
      embedSingleGate_mul, hSS, embedSingleGate_one]
  refine ⟨hunit, fun p => ?_⟩
  let sMap : Fin 4 → Bool × Fin 4 := fun a =>
    if a = 0 then (false, 0)
    else if a = 1 then (false, 2)
    else if a = 2 then (true, 1)
    else (false, 3)
  refine ⟨(sMap (p q)).1, Function.update p q (sMap (p q)).2,
    embedSingleGate_conj_pauliString q singleQubitS p _ _ ?_⟩
  generalize p q = ha
  fin_cases ha <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [sMap, singleQubitS, pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.I_mul_I]

/-- Bijection between `Bool` and `ZMod 2`. -/
def bitEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> decide
  right_inv z := by
    by_cases hz : z = 1
    · subst hz; rfl
    · have hz0 : z = 0 := by fin_cases z <;> first | rfl | exact (hz rfl).elim
      subst hz0
      decide

/-- Coordinatewise bijection between `QubitBasis M` and `Fin M → ZMod 2`. -/
def qubitEquivZMod2 (M : ℕ) : QubitBasis M ≃ (Fin M → ZMod 2) where
  toFun x i := bitEquivZMod2 (x i)
  invFun v i := bitEquivZMod2.symm (v i)
  left_inv x := funext fun i => bitEquivZMod2.left_inv (x i)
  right_inv v := funext fun i => bitEquivZMod2.right_inv (v i)

/-- `X`-component vector `(x_0, ..., x_{M-1}) ∈ Fin M → ZMod 2` of a Pauli index string `p`. -/
def pauliXVec {M : ℕ} (p : Fin M → Fin 4) : Fin M → ZMod 2 :=
  fun i => (pauliSympPair (p i)).1

/-- `Z`-component vector `(z_0, ..., z_{M-1}) ∈ Fin M → ZMod 2` of a Pauli index string `p`. -/
def pauliZVec {M : ℕ} (p : Fin M → Fin 4) : Fin M → ZMod 2 :=
  fun i => (pauliSympPair (p i)).2

theorem pauliMatrix_entry_zmod2 (a : Fin 4) (b₁ b₂ : Bool) :
    pauliMatrix a (bitToFin2 b₁) (bitToFin2 b₂) =
      (if bitEquivZMod2 b₁ = bitEquivZMod2 b₂ + (pauliSympPair a).1 then (1 : ℂ) else 0) *
      (if (pauliSympPair a).1 = 1 ∧ (pauliSympPair a).2 = 1 then Complex.I else 1) *
      (if (pauliSympPair a).2 * bitEquivZMod2 b₂ = 1 then (-1 : ℂ) else 1) := by
  fin_cases a <;> cases b₁ <;> cases b₂ <;>
    simp only [pauliMatrix, pauliSympPair, bitToFin2, bitEquivZMod2, Equiv.coe_fn_mk] <;>
    norm_num [show ((0 : ZMod 2) = 1) ↔ False by decide,
      show ((1 : ZMod 2) + 1 = 0) by decide,
      show ((0 : ZMod 2) + 1 = 1) by decide,
      show ((1 : ZMod 2) + 0 = 1) by decide,
      show ((0 : ZMod 2) + 0 = 0) by decide,
      show ((1 : ZMod 2) = 0) ↔ False by decide]

theorem pauliString_entry_zmod2 {M : ℕ} (p : Fin M → Fin 4) (x y : QubitBasis M) :
    pauliString p x y =
      (if qubitEquivZMod2 M x = qubitEquivZMod2 M y + pauliXVec p then (1 : ℂ) else 0) *
      (∏ i : Fin M, if pauliXVec p i = 1 ∧ pauliZVec p i = 1 then Complex.I else 1) *
      (if (∑ i : Fin M, pauliZVec p i * qubitEquivZMod2 M y i) = 1 then (-1 : ℂ) else 1) := by
  rw [pauliString_apply]
  simp_rw [pauliMatrix_entry_zmod2, Finset.prod_mul_distrib]
  congr 2
  · by_cases hxy : qubitEquivZMod2 M x = qubitEquivZMod2 M y + pauliXVec p
    · simp only [hxy, ↓reduceIte]
      refine Finset.prod_eq_one fun i _ => ?_
      have hi := congr_fun hxy i
      simp [qubitEquivZMod2, pauliXVec] at hi
      simp [hi]
    · simp only [hxy, ↓reduceIte]
      have hne : ∃ i : Fin M,
          bitEquivZMod2 (x i) ≠ bitEquivZMod2 (y i) + (pauliSympPair (p i)).1 := by
        by_contra h
        push Not at h
        exact hxy (funext h)
      rcases hne with ⟨i₀, hi₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  · rw [← zmod2_neg_one_pow_sum]
    rfl

/-- Computational-basis permutation unitary `W_L |y⟩ = |L y⟩` induced by an invertible `𝔽₂`-linear
map `L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2)`. -/
def linearPermUnitary {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2)) :
    Matrix (QubitBasis M) (QubitBasis M) ℂ :=
  Matrix.of fun x y =>
    if qubitEquivZMod2 M x = L (qubitEquivZMod2 M y) then 1 else 0

theorem linearPermUnitary_conjTranspose {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2)) :
    (linearPermUnitary L)ᴴ = linearPermUnitary L.symm := by
  ext x y
  simp only [linearPermUnitary, Matrix.of_apply, Matrix.conjTranspose_apply]
  by_cases h : qubitEquivZMod2 M y = L (qubitEquivZMod2 M x)
  · have h' : qubitEquivZMod2 M x = L.symm (qubitEquivZMod2 M y) := by
      rw [h, LinearEquiv.symm_apply_apply]
    have h1 : (if qubitEquivZMod2 M y = L (qubitEquivZMod2 M x) then (1 : ℂ) else 0) = 1 := by simp [h]
    have h2 : (if qubitEquivZMod2 M x = L.symm (qubitEquivZMod2 M y) then (1 : ℂ) else 0) = 1 := by simp [h']
    rw [h1, h2]; norm_num
  · have h' : qubitEquivZMod2 M x ≠ L.symm (qubitEquivZMod2 M y) := by
      intro hc
      apply h
      rw [hc, LinearEquiv.apply_symm_apply]
    have h1 : (if qubitEquivZMod2 M y = L (qubitEquivZMod2 M x) then (1 : ℂ) else 0) = 0 := by simp [h]
    have h2 : (if qubitEquivZMod2 M x = L.symm (qubitEquivZMod2 M y) then (1 : ℂ) else 0) = 0 := by simp [h']
    rw [h1, h2]; norm_num

theorem linearPermUnitary_mul {M : ℕ}
    (L₁ L₂ : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2)) :
    linearPermUnitary L₁ * linearPermUnitary L₂ = linearPermUnitary (L₂.trans L₁) := by
  ext x z
  simp only [Matrix.mul_apply, linearPermUnitary, Matrix.of_apply, LinearEquiv.trans_apply]
  let y₀ : QubitBasis M := (qubitEquivZMod2 M).symm (L₂ (qubitEquivZMod2 M z))
  rw [Finset.sum_eq_single y₀]
  · have hy₀ : qubitEquivZMod2 M y₀ = L₂ (qubitEquivZMod2 M z) :=
      (qubitEquivZMod2 M).apply_symm_apply _
    split_ifs with h1 h2 <;> simp_all
  · intro y _ hy
    have hne : qubitEquivZMod2 M y ≠ L₂ (qubitEquivZMod2 M z) := by
      intro hc
      apply hy
      apply (qubitEquivZMod2 M).injective
      simpa [y₀] using hc
    simp [hne]
  · intro h; exact (h (Finset.mem_univ y₀)).elim

theorem linearPermUnitary_refl (M : ℕ) :
    linearPermUnitary (LinearEquiv.refl (ZMod 2) (Fin M → ZMod 2)) = 1 := by
  ext x y
  simp only [linearPermUnitary, Matrix.of_apply, LinearEquiv.refl_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · have hne : qubitEquivZMod2 M x ≠ qubitEquivZMod2 M y :=
      fun hc => h ((qubitEquivZMod2 M).injective hc)
    simp [h, hne]

theorem linearPermUnitary_mem_unitaryGroup {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2)) :
    linearPermUnitary L ∈ Matrix.unitaryGroup (QubitBasis M) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, linearPermUnitary_conjTranspose,
    linearPermUnitary_mul, LinearEquiv.symm_trans_self, linearPermUnitary_refl]

theorem linearPermUnitary_conj_apply {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2))
    (A : Matrix (QubitBasis M) (QubitBasis M) ℂ) (x y : QubitBasis M) :
    (linearPermUnitary L * A * (linearPermUnitary L)ᴴ) x y =
      A ((qubitEquivZMod2 M).symm (L.symm (qubitEquivZMod2 M x)))
        ((qubitEquivZMod2 M).symm (L.symm (qubitEquivZMod2 M y))) := by
  rw [linearPermUnitary_conjTranspose]
  simp only [Matrix.mul_apply, linearPermUnitary, Matrix.of_apply]
  set x' : QubitBasis M := (qubitEquivZMod2 M).symm (L.symm (qubitEquivZMod2 M x))
  set y' : QubitBasis M := (qubitEquivZMod2 M).symm (L.symm (qubitEquivZMod2 M y))
  rw [Finset.sum_eq_single y']
  · have hy' : qubitEquivZMod2 M y' = L.symm (qubitEquivZMod2 M y) :=
      (qubitEquivZMod2 M).apply_symm_apply _
    simp only [hy', ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single x']
    · have hx' : qubitEquivZMod2 M x = L (qubitEquivZMod2 M x') := by
        dsimp only [x']
        rw [(qubitEquivZMod2 M).apply_symm_apply, LinearEquiv.apply_symm_apply]
      have h1 : (if qubitEquivZMod2 M x = L (qubitEquivZMod2 M x') then (1 : ℂ) else 0) = 1 := by simp [hx']
      rw [h1, one_mul]
    · intro u _ hu
      have hne : qubitEquivZMod2 M x ≠ L (qubitEquivZMod2 M u) := by
        intro hc
        apply hu
        apply (qubitEquivZMod2 M).injective
        rw [show qubitEquivZMod2 M x' = L.symm (qubitEquivZMod2 M x) from
          (qubitEquivZMod2 M).apply_symm_apply _, hc, LinearEquiv.symm_apply_apply]
      simp [hne]
    · intro h; exact (h (Finset.mem_univ x')).elim
  · intro v _ hv
    have hne : qubitEquivZMod2 M v ≠ L.symm (qubitEquivZMod2 M y) := by
      intro hc
      apply hv
      apply (qubitEquivZMod2 M).injective
      simpa [y'] using hc
    simp [hne]
  · intro h; exact (h (Finset.mem_univ y')).elim

theorem isDiagonalUnitary_conj_linearPermUnitary {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2))
    {Φ : Matrix (QubitBasis M) (QubitBasis M) ℂ} (hΦ : IsDiagonalUnitary M Φ) :
    IsDiagonalUnitary M (linearPermUnitary L * Φ * (linearPermUnitary L)ᴴ) := by
  rcases hΦ with ⟨θ, rfl⟩
  refine ⟨fun x => θ ((qubitEquivZMod2 M).symm (L.symm (qubitEquivZMod2 M x))), ?_⟩
  ext x y
  rw [linearPermUnitary_conj_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : (qubitEquivZMod2 M).symm (L.symm (qubitEquivZMod2 M x)) ≠
        (qubitEquivZMod2 M).symm (L.symm (qubitEquivZMod2 M y)) := by
      intro hc
      apply hxy
      exact (qubitEquivZMod2 M).injective (L.symm.injective ((qubitEquivZMod2 M).symm.injective hc))
    simp [hxy, hne]

/-- Dual inverse `L⁻ᵀ` of `L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2)`. -/
def dualInvZMod2 {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2))
    (c : Fin M → ZMod 2) : Fin M → ZMod 2 :=
  fun i => ∑ j : Fin M, c j * L.symm (Pi.single i 1) j

theorem dualInvZMod2_dot {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2))
    (c y : Fin M → ZMod 2) :
    (∑ i : Fin M, dualInvZMod2 L c i * y i) = ∑ j : Fin M, c j * L.symm y j := by
  unfold dualInvZMod2
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hy : y = ∑ i : Fin M, y i • Pi.single i (1 : ZMod 2) := by
    ext k
    simp [Pi.single_apply]
  have hLy : L.symm y j = ∑ i : Fin M, y i * L.symm (Pi.single i 1) j := by
    conv_lhs => rw [hy]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul]
  rw [hLy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem prod_I_if_eq_pow {M : ℕ} (a c : Fin M → ZMod 2) :
    (∏ i : Fin M, if a i = 1 ∧ c i = 1 then Complex.I else 1) =
      Complex.I ^ ((Finset.univ.filter (fun i : Fin M => a i = 1 ∧ c i = 1)).card) := by
  rw [← Finset.prod_filter]
  simp

private theorem card_filter_and_mod2 {M : ℕ} (a c : Fin M → ZMod 2) :
    (((Finset.univ.filter (fun i : Fin M => a i = 1 ∧ c i = 1)).card : ℕ) : ZMod 2) =
      ∑ i : Fin M, a i * c i := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize a i = hai
  generalize c i = hci
  by_cases h1 : hai = 1
  · subst h1
    by_cases h2 : hci = 1
    · subst h2; norm_num
    · have h20 : hci = 0 := by fin_cases hci <;> first | rfl | exact (h2 rfl).elim
      subst h20; simp
  · have h10 : hai = 0 := by fin_cases hai <;> first | rfl | exact (h1 rfl).elim
    subst h10; simp [h1]

private theorem I_pow_eq_sign_mul_of_zmod2_eq {k₁ k₂ : ℕ}
    (h : (k₁ : ZMod 2) = (k₂ : ZMod 2)) :
    ∃ s : Bool, Complex.I ^ k₁ = (if s then (-1 : ℂ) else 1) * Complex.I ^ k₂ := by
  have hmod : k₁ % 2 = k₂ % 2 := by
    have hval := congr_arg ZMod.val h
    simpa [ZMod.val_natCast] using hval
  have hdecomp : ∀ k : ℕ, Complex.I ^ k = ((-1 : ℂ) ^ (k / 2)) * Complex.I ^ (k % 2) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k 2]
    rw [pow_add, pow_mul, Complex.I_sq]
  rw [hdecomp k₁, hdecomp k₂, hmod]
  rcases Int.even_or_odd ((k₁ / 2 : ℕ) + (k₂ / 2 : ℕ) : ℤ) with ⟨m, hm⟩ | ⟨m, hm⟩
  · refine ⟨false, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    have hpow : (-1 : ℂ) ^ (k₁ / 2) = (-1 : ℂ) ^ (k₂ / 2) := by
      have h1 : (-1 : ℂ) ^ (k₁ / 2) * (-1 : ℂ) ^ (k₂ / 2) = 1 := by
        rw [← pow_add]
        have hev : Even (k₁ / 2 + k₂ / 2) := by
          refine ⟨m.toNat, ?_⟩
          omega
        exact Even.neg_one_pow hev
      have h2 : (-1 : ℂ) ^ (k₂ / 2) * (-1 : ℂ) ^ (k₂ / 2) = 1 := by
        rw [← pow_add]
        exact Even.neg_one_pow ⟨k₂ / 2, rfl⟩
      exact mul_right_cancel₀ (fun hc => by
        rw [hc, zero_mul] at h2; norm_num at h2) (h1.trans h2.symm)
    rw [hpow]
  · refine ⟨true, ?_⟩
    simp only [↓reduceIte]
    have hpow : (-1 : ℂ) ^ (k₁ / 2) = -((-1 : ℂ) ^ (k₂ / 2)) := by
      have h1 : (-1 : ℂ) ^ (k₁ / 2) * (-1 : ℂ) ^ (k₂ / 2) = -1 := by
        rw [← pow_add]
        have hodd : Odd (k₁ / 2 + k₂ / 2) := by
          refine ⟨m.toNat, ?_⟩
          omega
        exact Odd.neg_one_pow hodd
      have h2 : (-((-1 : ℂ) ^ (k₂ / 2))) * (-1 : ℂ) ^ (k₂ / 2) = -1 := by
        rw [neg_mul, ← pow_add, Even.neg_one_pow ⟨k₂ / 2, rfl⟩]
      exact mul_right_cancel₀ (fun hc => by
        rw [hc, mul_zero] at h2; norm_num at h2) (h1.trans h2.symm)
    rw [hpow]; ring

theorem linearPermUnitary_conj_pauliString {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2))
    (p : Fin M → Fin 4) :
    ∃ s : Bool,
      linearPermUnitary L * pauliString p * (linearPermUnitary L)ᴴ =
        (if s then (-1 : ℂ) else 1) •
          pauliString (fun i => sympPairToPauli (L (pauliXVec p) i, dualInvZMod2 L (pauliZVec p) i)) := by
  set q : Fin M → Fin 4 :=
    fun i => sympPairToPauli (L (pauliXVec p) i, dualInvZMod2 L (pauliZVec p) i)
  have hqX : pauliXVec q = L (pauliXVec p) := by
    funext i
    simp [pauliXVec, q, sympPairToPauli_right_inv]
  have hqZ : pauliZVec q = dualInvZMod2 L (pauliZVec p) := by
    funext i
    simp [pauliZVec, q, sympPairToPauli_right_inv]
  have hmod :
      (((Finset.univ.filter (fun i : Fin M => pauliXVec p i = 1 ∧ pauliZVec p i = 1)).card : ℕ) :
        ZMod 2) =
      (((Finset.univ.filter (fun i : Fin M => pauliXVec q i = 1 ∧ pauliZVec q i = 1)).card : ℕ) :
        ZMod 2) := by
    rw [card_filter_and_mod2, card_filter_and_mod2, hqX, hqZ]
    calc (∑ i : Fin M, pauliXVec p i * pauliZVec p i)
        = ∑ i : Fin M, pauliZVec p i * L.symm (L (pauliXVec p)) i := by
            simp [mul_comm]
      _ = ∑ i : Fin M, dualInvZMod2 L (pauliZVec p) i * L (pauliXVec p) i :=
            (dualInvZMod2_dot L (pauliZVec p) (L (pauliXVec p))).symm
      _ = ∑ i : Fin M, L (pauliXVec p) i * dualInvZMod2 L (pauliZVec p) i := by
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rcases I_pow_eq_sign_mul_of_zmod2_eq hmod with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  ext x y
  rw [linearPermUnitary_conj_apply, pauliString_entry_zmod2, Matrix.smul_apply, smul_eq_mul,
    pauliString_entry_zmod2]
  simp only [Equiv.apply_symm_apply]
  have hcond : (L.symm (qubitEquivZMod2 M x) = L.symm (qubitEquivZMod2 M y) + pauliXVec p) ↔
      (qubitEquivZMod2 M x = qubitEquivZMod2 M y + pauliXVec q) := by
    rw [hqX]
    constructor
    · intro h
      have h' := congr_arg L h
      simpa [map_add] using h'
    · intro h
      have h' := congr_arg L.symm h
      simpa [map_add] using h'
  have hdot : (∑ i : Fin M, pauliZVec p i * L.symm (qubitEquivZMod2 M y) i) =
      ∑ i : Fin M, pauliZVec q i * qubitEquivZMod2 M y i := by
    rw [hqZ, dualInvZMod2_dot]
  rw [prod_I_if_eq_pow (pauliXVec p) (pauliZVec p),
    prod_I_if_eq_pow (pauliXVec q) (pauliZVec q), hs, hdot]
  by_cases hc : qubitEquivZMod2 M x = qubitEquivZMod2 M y + pauliXVec q
  · have hc' : L.symm (qubitEquivZMod2 M x) = L.symm (qubitEquivZMod2 M y) + pauliXVec p :=
      hcond.mpr hc
    have hL1 : (if L.symm (qubitEquivZMod2 M x) = L.symm (qubitEquivZMod2 M y) + pauliXVec p
        then (1 : ℂ) else 0) = 1 := by simp [hc']
    have hR1 : (if qubitEquivZMod2 M x = qubitEquivZMod2 M y + pauliXVec q
        then (1 : ℂ) else 0) = 1 := by simp [hc]
    rw [hL1, hR1]
    ring
  · have hc' : ¬ (L.symm (qubitEquivZMod2 M x) = L.symm (qubitEquivZMod2 M y) + pauliXVec p) :=
      fun h => hc (hcond.mp h)
    simp [hc, hc']

theorem isCliffordUnitary_linearPermUnitary {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2)) :
    IsCliffordUnitary M (linearPermUnitary L) :=
  ⟨linearPermUnitary_mem_unitaryGroup L, fun p =>
    let ⟨s, hs⟩ := linearPermUnitary_conj_pauliString L p
    ⟨s, _, hs⟩⟩

end TruthMines.Results.UnboundedAncillaMagicHamiltonians
