/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import TruthMines.Core.InformationTheory.Quantum.Stabilizer.Basic

/-!
# Hermitian Pauli strings and binary symplectic algebra

Pauli multiplication and phases, the symplectic commutation rule, orthogonality and complete Parseval expansion. The scalar-label and symplectic-multiplication lemmas are shared rather than repeated in the magic-state proofs.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.InformationTheory.Quantum

open Matrix
open scoped BigOperators ComplexOrder Kronecker
open TruthMines.Core
open TruthMines.Core.LinearAlgebra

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
  rw [← show (pauliMatrix a).trace = pauliMatrix a 0 0 + pauliMatrix a 1 1 by
    simp [Matrix.trace, Fin.sum_univ_two]]
  by_cases h : a = 0
  · subst a
    simp [pauliMatrix_zero]
  · simp [h, pauliMatrix_trace_of_ne_zero h]

/-! ## 2. Multi-Qubit Pauli String Algebra, Symplectic Form, and Parseval Identity -/

/-- The computational-basis conversion is injective by the existing finite two-element equivalence. -/
theorem bitToFin2_injective : Function.Injective bitToFin2 := by
  have he : ∀ b : Bool, bitToFin2 b = finTwoEquiv.symm b := by
    intro b
    cases b <;> rfl
  intro x y h
  apply finTwoEquiv.symm.injective
  exact (he x).symm.trans (h.trans (he y))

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
      fun h => hi₀ (bitToFin2_injective h)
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
      exact ⟨funext fun i => bitToFin2_injective (h i).2,
        funext fun i => bitToFin2_injective (h i).1⟩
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


/-- A scalar multiple of one Pauli string can equal another only at the same label. -/
theorem eq_pauliIdx_of_pauliString_eq_smul {M : ℕ}
    {p q : Fin M → Fin 4} {c : ℂ}
    (h : pauliString p = c • pauliString q) : p = q := by
  by_contra hpq
  have htr := congr_arg (fun X => (X * pauliString p).trace) h
  rw [pauliString_sq, Matrix.trace_one, card_qubitBasis, Matrix.smul_mul, Matrix.trace_smul,
    pauliString_trace_mul] at htr
  simp only [Ne.symm hpq, ↓reduceIte, smul_zero] at htr
  have hne : ((2 ^ M : ℕ) : ℂ) ≠ 0 := by positivity
  exact hne htr


/-- Multiplication of Pauli labels is addition of their binary symplectic coordinates. -/
theorem sympPair_pauliMulIdx (a b : Fin 4) :
    pauliSympPair (pauliMulIdx a b) = pauliSympPair a + pauliSympPair b := by
  fin_cases a <;> fin_cases b <;> decide

end TruthMines.Core.InformationTheory.Quantum
