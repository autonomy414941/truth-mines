/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.UnboundedAncillaMagicHamiltonians.SymplecticStabilizerSlices
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Stabilizer Computational-Basis Slices, Exact Convex-Hull Ancilla-Saturation, and Universal Hermitian Extremal Saturation

Proves Parts 1 and 2 of `Claim.subspaceAncillaSaturationAndSharpThreshold`:
1. `stabilizerVec_slice`: every nonzero computational-basis slice of an `(u + r)`-qubit stabilizer
   state vector normalizes up to a global phase `e^{i γ}` to a `u`-qubit stabilizer state vector.
2. `observable_xspan_rank_and_align`: Rank–Nullity + symplectic isotropy over `𝔽₂` proves that the
   `X`-projection of `m₀` Darboux pairs on `m₀ + A` qubits has `𝔽₂`-dimension `u = m₀ + A₀` with
   `A₀ ≤ m₀` and `u ≤ m₀ + A`, and aligns onto the first `u` wires via `GL(m₀ + A, 𝔽₂)`.
3. `oneSandwichDiag_convex_saturation`: every `ρ ∈ OneSandwichDiagStates m₀ A` (`A ∈ ℕ`) decomposes
   as an exact finite convex combination of states in `OneSandwichDiagStates m₀ A₀` at a single
   `A₀ ≤ m₀`.
4. `hermitian_extremal_saturation`: universal pointwise witness bracketing and exact `sInf` / `sSup`
   saturation across `A ∈ ℕ` vs. `A₀ ≤ m₀` for every Hermitian Hamiltonian/observable `H`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.UnboundedAncillaMagicHamiltonians

open Matrix
open scoped BigOperators ComplexOrder
open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum

private instance instFactPrimeTwoSat : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem zmod2_add_self_sat (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem eq_pauliIdx_of_pauliString_eq_smul_sat {M : ℕ}
    {p q : Fin M → Fin 4} {c : ℂ}
    (h : pauliString p = c • pauliString q) : p = q := by
  by_contra hpq
  have htr := congr_arg (fun X => (X * pauliString p).trace) h
  rw [pauliString_sq, Matrix.trace_one, card_qubitBasis, Matrix.smul_mul, Matrix.trace_smul,
    pauliString_trace_mul] at htr
  simp only [Ne.symm hpq, ↓reduceIte, smul_zero] at htr
  have hne : ((2 ^ M : ℕ) : ℂ) ≠ 0 := by positivity
  exact hne htr

/-! ## 1. Pauli Projector of `|0^M⟩` and Computational-Basis Slices of Stabilizer Vectors -/

/-- `Z`-only Pauli index string associated with `w : Fin M → ZMod 2`. -/
def zVecPauli {M : ℕ} (w : Fin M → ZMod 2) : Fin M → Fin 4 :=
  fun i => if w i = 1 then 3 else 0

theorem zVecPauli_zero (M : ℕ) : zVecPauli (0 : Fin M → ZMod 2) = fun _ => 0 := by
  funext i
  have h0 : ((0 : ZMod 2) = 1) ↔ False := by decide
  simp [zVecPauli, h0]

theorem pauliString_zVecPauli_add {M : ℕ} (w₁ w₂ : Fin M → ZMod 2) :
    pauliString (zVecPauli (w₁ + w₂)) =
      pauliString (zVecPauli w₁) * pauliString (zVecPauli w₂) := by
  rw [pauliString_mul_eq]
  have hph : (∏ i : Fin M, pauliMulPhase (zVecPauli w₁ i) (zVecPauli w₂ i)) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    dsimp [zVecPauli]
    split_ifs <;> simp [pauliMulPhase]
  have hid : (fun i : Fin M => pauliMulIdx (zVecPauli w₁ i) (zVecPauli w₂ i)) =
      zVecPauli (w₁ + w₂) := by
    funext i
    change pauliMulIdx (if w₁ i = 1 then 3 else 0) (if w₂ i = 1 then 3 else 0) =
      if w₁ i + w₂ i = 1 then 3 else 0
    generalize w₁ i = a
    generalize w₂ i = b
    fin_cases a <;> fin_cases b <;> decide
  rw [hph, hid, one_smul]

theorem pureProjMat_allZeroVec (M : ℕ) :
    pureProjMat (allZeroVec M) =
      ((1 / ((2 : ℝ) ^ M) : ℝ) : ℂ) • ∑ w : Fin M → ZMod 2, pauliString (zVecPauli w) := by
  ext x y
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, pureProjMat_apply]
  rw [← (qubitEquivZMod2 M).sum_comp]
  by_cases hxy : x = y
  · subst hxy
    have hdiag : ∀ b : QubitBasis M,
        pauliString (zVecPauli (qubitEquivZMod2 M b)) x x =
          ∏ i : Fin M, (if b i then (if x i then (-1 : ℂ) else 1) else 1) := by
      intro b
      rw [pauliString_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases hb : b i <;> cases x i <;>
        simp [zVecPauli, qubitEquivZMod2, bitEquivZMod2, pauliMatrix, bitToFin2, hb]
    simp_rw [hdiag]
    have hsum := sum_qubitBasis_prod (M := M) (fun i bi =>
      (if bi then (if x i then (-1 : ℂ) else 1) else 1))
    change _ = _ * (∑ b : Fin M → Bool, ∏ i : Fin M, _)
    rw [hsum]
    by_cases hx0 : x = allZeroBasis M
    · subst hx0
      simp only [allZeroVec, ↓reduceIte, star_one, mul_one, allZeroBasis, Bool.false_eq_true]
      have h2 : (∏ _i : Fin M, ((1 : ℂ) + 1)) = (2 : ℂ) ^ M := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        norm_num
      rw [h2]
      push_cast
      have hne : (2 : ℂ) ^ M ≠ 0 := by positivity
      exact (one_div_mul_cancel hne).symm
    · simp only [allZeroVec, hx0, ↓reduceIte, star_zero, mul_zero]
      have hex : ∃ i₀ : Fin M, x i₀ = true := by
        by_contra hall
        push Not at hall
        apply hx0
        funext i
        cases h : x i
        · rfl
        · exact absurd h (hall i)
      rcases hex with ⟨i₀, hi₀⟩
      symm
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_)
      simp [hi₀]
  · have hzero : (∑ b : QubitBasis M,
        pauliString (zVecPauli (qubitEquivZMod2 M b)) x y) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [pauliString_apply]
      have hex : ∃ i₀ : Fin M, x i₀ ≠ y i₀ := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      cases hb : b i₀ <;> cases hx : x i₀ <;> cases hy : y i₀ <;>
        try (rw [hx, hy] at hi₀; exact (hi₀ rfl).elim)
      all_goals simp [zVecPauli, qubitEquivZMod2, bitEquivZMod2, pauliMatrix, bitToFin2, hb]
    rw [hzero, mul_zero]
    by_cases hx0 : x = allZeroBasis M
    · subst hx0
      have hy0 : y ≠ allZeroBasis M := fun h => hxy h.symm
      simp [allZeroVec, hy0]
    · simp [allZeroVec, hx0]

/-- First `u` Pauli indices of an `(u + r)`-qubit Pauli index string. -/
def fstPauli {u r : ℕ} (q : Fin (u + r) → Fin 4) : Fin u → Fin 4 :=
  fun i => q (finSumFinEquiv (Sum.inl i))

/-- Last `r` Pauli indices of an `(u + r)`-qubit Pauli index string. -/
def sndPauli {u r : ℕ} (q : Fin (u + r) → Fin 4) : Fin r → Fin 4 :=
  fun j => q (finSumFinEquiv (Sum.inr j))

theorem pauliString_split_apply {u r : ℕ} (q : Fin (u + r) → Fin 4)
    (x₁ y₁ : QubitBasis u) (x₂ y₂ : QubitBasis r) :
    pauliString q (splitBasis u r (x₁, x₂)) (splitBasis u r (y₁, y₂)) =
      pauliString (fstPauli q) x₁ y₁ * pauliString (sndPauli q) x₂ y₂ := by
  rw [pauliString_apply, pauliString_apply, pauliString_apply,
    ← finSumFinEquiv.prod_comp, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hi : i.1 < u := i.2
    simp [fstPauli, finSumFinEquiv, splitBasis, hi]
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hj : ¬ (u + j.1 < u) := by omega
    simp [sndPauli, finSumFinEquiv, splitBasis, hj]

/-- `(x₂, x₂)` computational-basis block of an `(u + r)`-qubit matrix. -/
def sliceBlock {u r : ℕ} (x₂ : QubitBasis r)
    (A : Matrix (QubitBasis (u + r)) (QubitBasis (u + r)) ℂ) :
    Matrix (QubitBasis u) (QubitBasis u) ℂ :=
  Matrix.of fun x₁ y₁ => A (splitBasis u r (x₁, x₂)) (splitBasis u r (y₁, x₂))

theorem sliceBlock_smul {u r : ℕ} (x₂ : QubitBasis r) (c : ℂ)
    (A : Matrix (QubitBasis (u + r)) (QubitBasis (u + r)) ℂ) :
    sliceBlock x₂ (c • A) = c • sliceBlock x₂ A := by
  ext x₁ y₁; rfl

theorem sliceBlock_sum {u r : ℕ} {ι : Type*} (x₂ : QubitBasis r) (S : Finset ι)
    (f : ι → Matrix (QubitBasis (u + r)) (QubitBasis (u + r)) ℂ) :
    sliceBlock x₂ (∑ a ∈ S, f a) = ∑ a ∈ S, sliceBlock x₂ (f a) := by
  ext x₁ y₁
  simp [sliceBlock, Matrix.sum_apply]

theorem sliceBlock_one {u r : ℕ} (x₂ : QubitBasis r) :
    sliceBlock x₂ (1 : Matrix (QubitBasis (u + r)) (QubitBasis (u + r)) ℂ) = 1 := by
  ext x₁ y₁
  simp only [sliceBlock, Matrix.of_apply, Matrix.one_apply, (splitBasis u r).injective.eq_iff,
    Prod.mk.injEq, and_true]

/-- An `(u + r)`-qubit matrix `A` is block-diagonal across the last `r` computational-basis wires
if `A_{(x₁, x₂), (y₁, y₂)} = 0` whenever `x₂ ≠ y₂`. -/
def IsAncillaBlockDiag {u r : ℕ}
    (A : Matrix (QubitBasis (u + r)) (QubitBasis (u + r)) ℂ) : Prop :=
  ∀ (x₁ y₁ : QubitBasis u) (x₂ y₂ : QubitBasis r),
    x₂ ≠ y₂ → A (splitBasis u r (x₁, x₂)) (splitBasis u r (y₁, y₂)) = 0

theorem sliceBlock_mul_of_left {u r : ℕ} (x₂ : QubitBasis r)
    {A B : Matrix (QubitBasis (u + r)) (QubitBasis (u + r)) ℂ}
    (hA : IsAncillaBlockDiag A) :
    sliceBlock x₂ (A * B) = sliceBlock x₂ A * sliceBlock x₂ B := by
  ext x₁ y₁
  simp only [sliceBlock, Matrix.of_apply, Matrix.mul_apply]
  rw [← (splitBasis u r).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single x₂]
  · intro z₂ _ hz₂
    refine Finset.sum_eq_zero fun z₁ _ => ?_
    rw [hA x₁ z₁ x₂ z₂ hz₂.symm, zero_mul]
  · intro h; exact (h (Finset.mem_univ x₂)).elim

theorem isAncillaBlockDiag_one (u r : ℕ) :
    IsAncillaBlockDiag (1 : Matrix (QubitBasis (u + r)) (QubitBasis (u + r)) ℂ) := by
  intro x₁ y₁ x₂ y₂ hne
  have hne' : splitBasis u r (x₁, x₂) ≠ splitBasis u r (y₁, y₂) := fun h =>
    hne (congr_arg Prod.snd ((splitBasis u r).injective h))
  exact Matrix.one_apply_ne hne'

theorem isAncillaBlockDiag_smul {u r : ℕ} (c : ℂ)
    {A : Matrix (QubitBasis (u + r)) (QubitBasis (u + r)) ℂ} (hA : IsAncillaBlockDiag A) :
    IsAncillaBlockDiag (c • A) := by
  intro x₁ y₁ x₂ y₂ hne
  simp [hA x₁ y₁ x₂ y₂ hne]

theorem isAncillaBlockDiag_mul {u r : ℕ}
    {A B : Matrix (QubitBasis (u + r)) (QubitBasis (u + r)) ℂ}
    (hA : IsAncillaBlockDiag A) (hB : IsAncillaBlockDiag B) :
    IsAncillaBlockDiag (A * B) := by
  intro x₁ y₁ x₂ y₂ hne
  rw [Matrix.mul_apply, ← (splitBasis u r).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun z₁ _ => Finset.sum_eq_zero fun z₂ _ => ?_
  by_cases hxz : x₂ = z₂
  · subst hxz; rw [hB z₁ y₁ x₂ y₂ hne, mul_zero]
  · rw [hA x₁ z₁ x₂ z₂ hxz, zero_mul]

theorem pauliString_diag_of_pauliXVec_zero {r : ℕ} {q₂ : Fin r → Fin 4}
    (hX : pauliXVec q₂ = 0) (x₂ y₂ : QubitBasis r) :
    (x₂ ≠ y₂ → pauliString q₂ x₂ y₂ = 0) ∧
    ∃ s₂ : Bool, pauliString q₂ x₂ x₂ = if s₂ then (-1 : ℂ) else 1 := by
  refine ⟨fun hne => ?_, ?_⟩
  · rw [pauliString_entry_zmod2, hX, add_zero]
    have hne' : qubitEquivZMod2 r x₂ ≠ qubitEquivZMod2 r y₂ :=
      fun h => hne ((qubitEquivZMod2 r).injective h)
    simp [hne']
  · refine ⟨decide ((∑ j : Fin r, pauliZVec q₂ j * qubitEquivZMod2 r x₂ j) = 1), ?_⟩
    rw [pauliString_entry_zmod2, hX, add_zero]
    have hprod1 : (∏ j : Fin r, if (0 : Fin r → ZMod 2) j = 1 ∧ pauliZVec q₂ j = 1
        then Complex.I else 1) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      have h0 : ((0 : ZMod 2) = 1) ↔ False := by decide
      simp [h0]
    rw [hprod1]
    simp

theorem pauliString_diag_zero_of_pauliXVec_ne_zero {r : ℕ} {q₂ : Fin r → Fin 4}
    (hX : pauliXVec q₂ ≠ 0) (x₂ : QubitBasis r) :
    pauliString q₂ x₂ x₂ = 0 := by
  rw [pauliString_entry_zmod2]
  have hne : qubitEquivZMod2 r x₂ ≠ qubitEquivZMod2 r x₂ + pauliXVec q₂ := by
    intro h
    apply hX
    funext j
    have hj := congr_fun h j
    simp only [Pi.add_apply] at hj
    have hadd := congr_arg (fun t => qubitEquivZMod2 r x₂ j + t) hj
    rw [← add_assoc, zmod2_add_self_sat, zero_add] at hadd
    exact hadd.symm
  simp [hne]

theorem isAncillaBlockDiag_signed_pauliString {u r : ℕ} (s : Bool)
    {q : Fin (u + r) → Fin 4} (hX : pauliXVec (sndPauli q) = 0) :
    IsAncillaBlockDiag ((if s then (-1 : ℂ) else 1) • pauliString q) := by
  refine isAncillaBlockDiag_smul _ fun x₁ y₁ x₂ y₂ hne => ?_
  rw [pauliString_split_apply, (pauliString_diag_of_pauliXVec_zero hX x₂ y₂).1 hne, mul_zero]

theorem sliceBlock_signed_pauliString_of_xvec_zero {u r : ℕ} (x₂ : QubitBasis r)
    (s : Bool) {q : Fin (u + r) → Fin 4} (hX : pauliXVec (sndPauli q) = 0) :
    ∃ s' : Bool,
      sliceBlock x₂ ((if s then (-1 : ℂ) else 1) • pauliString q) =
        (if s' then (-1 : ℂ) else 1) • pauliString (fstPauli q) := by
  rcases (pauliString_diag_of_pauliXVec_zero hX x₂ x₂).2 with ⟨s₂, hs₂⟩
  refine ⟨xor s s₂, ?_⟩
  ext x₁ y₁
  simp only [sliceBlock, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    pauliString_split_apply, hs₂]
  cases s <;> cases s₂ <;> norm_num

theorem sliceBlock_signed_pauliString_of_xvec_ne_zero {u r : ℕ} (x₂ : QubitBasis r)
    (s : Bool) {q : Fin (u + r) → Fin 4} (hX : pauliXVec (sndPauli q) ≠ 0) :
    sliceBlock x₂ ((if s then (-1 : ℂ) else 1) • pauliString q) = 0 := by
  ext x₁ y₁
  simp only [sliceBlock, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    pauliString_split_apply, pauliString_diag_zero_of_pauliXVec_ne_zero hX x₂,
    mul_zero, Matrix.zero_apply]

private theorem eq_exp_mul_of_pureProjMat_eq {ι : Type*} [Fintype ι]
    {ψ φ : ι → ℂ} (hφ_norm : ∑ i : ι, ‖φ i‖ ^ 2 = 1)
    (heq : pureProjMat ψ = pureProjMat φ) :
    ∃ γ : ℝ, ∀ i : ι, ψ i = Complex.exp ((γ : ℂ) * Complex.I) * φ i := by
  have hex : ∃ i₀ : ι, φ i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : (∑ i : ι, ‖φ i‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hall i]
    linarith
  rcases hex with ⟨i₀, hi₀⟩
  have hdiag : ψ i₀ * star (ψ i₀) = φ i₀ * star (φ i₀) :=
    congr_fun (congr_fun heq i₀) i₀
  have hnorm_sq : ‖ψ i₀‖ ^ 2 = ‖φ i₀‖ ^ 2 := by
    have h1 := complex_mul_star_eq_norm_sq (ψ i₀)
    have h2 := complex_mul_star_eq_norm_sq (φ i₀)
    rw [h1, h2] at hdiag
    exact Complex.ofReal_injective hdiag
  have hnorm_eq : ‖ψ i₀‖ = ‖φ i₀‖ := by
    nlinarith [norm_nonneg (ψ i₀), norm_nonneg (φ i₀)]
  have hψ_ne : ψ i₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm_eq
    exact hi₀ (norm_eq_zero.mp hnorm_eq.symm)
  set α : ℂ := ψ i₀ / φ i₀
  have hα_norm : ‖α‖ = 1 := by
    simp [α, hnorm_eq, div_self (norm_ne_zero_iff.mpr hi₀)]
  refine ⟨Complex.arg α, fun i => ?_⟩
  have hexp : Complex.exp ((Complex.arg α : ℂ) * Complex.I) = α := by
    have h := Complex.norm_mul_exp_arg_mul_I α
    rwa [hα_norm, Complex.ofReal_one, one_mul] at h
  rw [hexp]
  have hij : ψ i * star (ψ i₀) = φ i * star (φ i₀) :=
    congr_fun (congr_fun heq i) i₀
  have hstar_ne : star (ψ i₀) ≠ 0 := star_ne_zero.mpr hψ_ne
  have hα_eq : α = star (φ i₀) / star (ψ i₀) := by
    change ψ i₀ / φ i₀ = star (φ i₀) / star (ψ i₀)
    rw [div_eq_div_iff hi₀ hstar_ne]
    linear_combination hdiag
  rw [hα_eq, div_mul_eq_mul_div, eq_div_iff hstar_ne]
  linear_combination hij
private theorem sympPair_pauliMulIdx_sat (a b : Fin 4) :
    pauliSympPair (pauliMulIdx a b) = pauliSympPair a + pauliSympPair b := by
  fin_cases a <;> fin_cases b <;> decide

private theorem list_ofFn_hom_prod {G M : Type*} [AddCommMonoid G] [Module (ZMod 2) G]
    [Monoid M] (Q : G → M) (h0 : Q 0 = 1) (hadd : ∀ x y : G, Q (x + y) = Q x * Q y) :
    ∀ (n : ℕ) (f : Fin n → G) (c : Fin n → ZMod 2),
      Q (∑ a : Fin n, c a • f a) =
        (List.ofFn fun a : Fin n => if c a = 1 then Q (f a) else 1).prod
  | 0, _, _ => by simp [h0]
  | n + 1, f, c => by
      rw [Fin.sum_univ_succ, List.ofFn_succ, List.prod_cons, hadd,
        list_ofFn_hom_prod Q h0 hadd n (fun i => f i.succ) (fun i => c i.succ)]
      congr 1
      generalize c 0 = c0
      fin_cases c0
      · change Q ((0 : ZMod 2) • f 0) = if (0 : ZMod 2) = 1 then Q (f 0) else 1
        have hne : ((0 : ZMod 2) = 1) ↔ False := by decide
        simp [hne, h0]
      · change Q ((1 : ZMod 2) • f 0) = if (1 : ZMod 2) = 1 then Q (f 0) else 1
        simp

private theorem list_ofFn_singleSite_zVecPauli {u : ℕ} :
    ∀ (n : ℕ) (idx : Fin n → Fin u) (c : Fin n → ZMod 2),
      (List.ofFn fun a : Fin n =>
        if c a = 1 then pauliString (singleSitePauli u (idx a) 3) else 1).prod =
      pauliString (zVecPauli (∑ a : Fin n, c a • (Pi.single (idx a) 1 : Fin u → ZMod 2)))
  | 0, _, _ => by
      simp [zVecPauli_zero, pauliString_zero]
  | n + 1, idx, c => by
      rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ,
        pauliString_zVecPauli_add,
        ← list_ofFn_singleSite_zVecPauli n (fun i => idx i.succ) (fun i => c i.succ)]
      congr 1
      generalize c 0 = c0
      fin_cases c0
      · change (if (0 : ZMod 2) = 1 then _ else 1) =
          pauliString (zVecPauli ((0 : ZMod 2) • (Pi.single (idx 0) 1 : Fin u → ZMod 2)))
        have hne : ((0 : ZMod 2) = 1) ↔ False := by decide
        simp [hne, zVecPauli_zero, pauliString_zero]
      · change (if (1 : ZMod 2) = 1 then pauliString (singleSitePauli u (idx 0) 3) else 1) =
          pauliString (zVecPauli ((1 : ZMod 2) • (Pi.single (idx 0) 1 : Fin u → ZMod 2)))
        simp only [↓reduceIte, one_smul]
        congr 1
        funext i
        by_cases hi : i = idx 0
        · subst hi; simp [singleSitePauli, zVecPauli]
        · simp [singleSitePauli, zVecPauli, Function.update_of_ne hi, Pi.single_eq_of_ne hi,
            show ((0 : ZMod 2) = 1) ↔ False by decide]

/-- **Stabilizer Computational-Basis Slice Theorem**:
Every nonzero computational-basis slice `x₁ ↦ S'(x₁, x₂)` of an `(u + r)`-qubit stabilizer state
vector `S'` equals `√p · e^{i γ} · S_u` for some `u`-qubit stabilizer state vector `S_u` and real
phase `γ`, where `p = ∑_{x₁} |S'(x₁, x₂)|² > 0` is the slice probability weight. -/
theorem stabilizerVec_slice {u r : ℕ}
    {S' : QubitBasis (u + r) → ℂ} (hS' : IsStabilizerVec (u + r) S')
    (x₂ : QubitBasis r)
    (hp_pos : 0 < ∑ x₁ : QubitBasis u, ‖S' (splitBasis u r (x₁, x₂))‖ ^ 2) :
    ∃ (γ : ℝ) (S_u : QubitBasis u → ℂ),
      IsStabilizerVec u S_u ∧
      ∀ x₁ : QubitBasis u,
        S' (splitBasis u r (x₁, x₂)) =
          ((Real.sqrt (∑ y₁ : QubitBasis u, ‖S' (splitBasis u r (y₁, x₂))‖ ^ 2) : ℝ) : ℂ) *
            Complex.exp ((γ : ℂ) * Complex.I) * S_u x₁ := by
  classical
  set p : ℝ := ∑ y₁ : QubitBasis u, ‖S' (splitBasis u r (y₁, x₂))‖ ^ 2
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  let ψ : QubitBasis u → ℂ := fun x₁ =>
    ((1 / Real.sqrt p : ℝ) : ℂ) * S' (splitBasis u r (x₁, x₂))
  have hψ_norm : (∑ x₁ : QubitBasis u, ‖ψ x₁‖ ^ 2) = 1 := by
    have hterm : ∀ x₁ : QubitBasis u,
        ‖ψ x₁‖ ^ 2 = (1 / p) * ‖S' (splitBasis u r (x₁, x₂))‖ ^ 2 := by
      intro x₁
      simp only [ψ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr hsqrt_pos), mul_pow, div_pow, one_pow,
        Real.sq_sqrt hp_pos.le]
    simp_rw [hterm, ← Finset.mul_sum]
    exact one_div_mul_cancel hp_ne
  rcases hS' with ⟨C, hC, hS'_eq⟩
  have hCC : C * Cᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hC.1)
  have hC'C : Cᴴ * C = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hC.1)
  have hS'_mulVec : S' = C *ᵥ allZeroVec (u + r) := by
    rw [mulVec_allZeroVec, hS'_eq]
  let P : (Fin (u + r) → ZMod 2) → Matrix (QubitBasis (u + r)) (QubitBasis (u + r)) ℂ :=
    fun w => C * pauliString (zVecPauli w) * Cᴴ
  have hP_zero : P 0 = 1 := by
    dsimp [P]; rw [zVecPauli_zero, pauliString_zero, Matrix.mul_one, hCC]
  have hP_add : ∀ w₁ w₂ : Fin (u + r) → ZMod 2, P (w₁ + w₂) = P w₁ * P w₂ := by
    intro w₁ w₂
    dsimp [P]
    rw [pauliString_zVecPauli_add]
    calc C * (pauliString (zVecPauli w₁) * pauliString (zVecPauli w₂)) * Cᴴ
        = C * pauliString (zVecPauli w₁) * (Cᴴ * C) * pauliString (zVecPauli w₂) * Cᴴ := by
            rw [hC'C, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (C * pauliString (zVecPauli w₁) * Cᴴ) * (C * pauliString (zVecPauli w₂) * Cᴴ) := by
            simp only [Matrix.mul_assoc]
  have hS'_proj : pureProjMat S' =
      ((1 / ((2 : ℝ) ^ (u + r)) : ℝ) : ℂ) • ∑ w : Fin (u + r) → ZMod 2, P w := by
    rw [hS'_mulVec, ← mul_pureProjMat_conjTranspose, pureProjMat_allZeroVec,
      Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  let σ : (Fin (u + r) → ZMod 2) → Bool := fun w => (hC.2 (zVecPauli w)).choose
  let π : (Fin (u + r) → ZMod 2) → (Fin (u + r) → Fin 4) :=
    fun w => (hC.2 (zVecPauli w)).choose_spec.choose
  have hP_pauli : ∀ w : Fin (u + r) → ZMod 2,
      P w = (if σ w then (-1 : ℂ) else 1) • pauliString (π w) :=
    fun w => (hC.2 (zVecPauli w)).choose_spec.choose_spec
  have hπ_zero : π 0 = fun _ => 0 := by
    have h1 : pauliString (fun _ : Fin (u + r) => (0 : Fin 4)) =
        (if σ 0 then (-1 : ℂ) else 1) • pauliString (π 0) := by
      rw [pauliString_zero, ← hP_zero, hP_pauli 0]
    exact (eq_pauliIdx_of_pauliString_eq_smul_sat h1).symm
  have hπ_add : ∀ w₁ w₂ : Fin (u + r) → ZMod 2,
      π (w₁ + w₂) = fun i => pauliMulIdx (π w₁ i) (π w₂ i) := by
    intro w₁ w₂
    have h1 := hP_add w₁ w₂
    rw [hP_pauli (w₁ + w₂), hP_pauli w₁, hP_pauli w₂, smul_mul_smul_comm,
      pauliString_mul_eq, smul_smul] at h1
    have h2 := congr_arg (fun X => (if σ (w₁ + w₂) then (-1 : ℂ) else 1) • X) h1
    simp only [smul_smul] at h2
    have hss : (if σ (w₁ + w₂) then (-1 : ℂ) else 1) *
        (if σ (w₁ + w₂) then (-1 : ℂ) else 1) = 1 := by
      cases σ (w₁ + w₂) <;> norm_num
    rw [hss, one_smul] at h2
    exact eq_pauliIdx_of_pauliString_eq_smul_sat h2
  let f_sndX : (Fin (u + r) → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    { toFun := fun w => pauliXVec (sndPauli (π w))
      map_add' := fun w₁ w₂ => by
        funext j
        simp [pauliXVec, sndPauli, hπ_add, sympPair_pauliMulIdx_sat]
      map_smul' := fun c w => by
        fin_cases c
        · change pauliXVec (sndPauli (π ((0 : ZMod 2) • w))) =
            (0 : ZMod 2) • pauliXVec (sndPauli (π w))
          funext j; simp [zero_smul, hπ_zero, pauliXVec, sndPauli, pauliSympPair]
        · change pauliXVec (sndPauli (π ((1 : ZMod 2) • w))) =
            (1 : ZMod 2) • pauliXVec (sndPauli (π w))
          simp }
  let W_comp : Submodule (ZMod 2) (Fin (u + r) → ZMod 2) := LinearMap.ker f_sndX
  let Q : W_comp → Matrix (QubitBasis u) (QubitBasis u) ℂ :=
    fun w => sliceBlock x₂ (P w.1)
  have hQ_zero : Q 0 = 1 := by
    change sliceBlock x₂ (P 0) = 1
    rw [hP_zero, sliceBlock_one]
  have hW_diag : ∀ w : W_comp, IsAncillaBlockDiag (P w.1) := by
    intro w
    rw [hP_pauli w.1]
    exact isAncillaBlockDiag_signed_pauliString (σ w.1) (LinearMap.mem_ker.mp w.2)
  have hQ_add : ∀ w₁ w₂ : W_comp, Q (w₁ + w₂) = Q w₁ * Q w₂ := by
    intro w₁ w₂
    change sliceBlock x₂ (P (w₁.1 + w₂.1)) = sliceBlock x₂ (P w₁.1) * sliceBlock x₂ (P w₂.1)
    rw [hP_add, sliceBlock_mul_of_left x₂ (hW_diag w₁)]
  have hQ_pauli : ∀ w : W_comp, ∃ s' : Bool,
      Q w = (if s' then (-1 : ℂ) else 1) • pauliString (fstPauli (π w.1)) := by
    intro w
    dsimp [Q]
    rw [hP_pauli w.1]
    exact sliceBlock_signed_pauliString_of_xvec_zero x₂ (σ w.1) (LinearMap.mem_ker.mp w.2)
  -- Relate `B := sliceBlock x₂ (pureProjMat S')` to `pureProjMat ψ` and `∑ w : W_comp, Q w`
  let B : Matrix (QubitBasis u) (QubitBasis u) ℂ := sliceBlock x₂ (pureProjMat S')
  have hB_proj : B = (p : ℂ) • pureProjMat ψ := by
    ext x₁ y₁
    simp only [B, sliceBlock, Matrix.of_apply, pureProjMat_apply, Matrix.smul_apply,
      smul_eq_mul, ψ, star_mul', Complex.star_def, Complex.conj_ofReal]
    have h1 : (p : ℂ) * (((1 / Real.sqrt p : ℝ) : ℂ) * ((1 / Real.sqrt p : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hR : p * (1 / Real.sqrt p * (1 / Real.sqrt p)) = 1 := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hp_pos.le, mul_one_div_cancel hp_ne]
      exact_mod_cast hR
    calc S' (splitBasis u r (x₁, x₂)) * (starRingEnd ℂ) (S' (splitBasis u r (y₁, x₂)))
        = ((p : ℂ) * (((1 / Real.sqrt p : ℝ) : ℂ) * ((1 / Real.sqrt p : ℝ) : ℂ))) *
            (S' (splitBasis u r (x₁, x₂)) * (starRingEnd ℂ) (S' (splitBasis u r (y₁, x₂)))) := by
            rw [h1, one_mul]
      _ = _ := by ring
  have hψ_idem : pureProjMat ψ * pureProjMat ψ = pureProjMat ψ := by
    ext x₁ y₁
    simp only [Matrix.mul_apply, pureProjMat_apply]
    have h1 : (∑ z₁ : QubitBasis u, ψ x₁ * star (ψ z₁) * (ψ z₁ * star (ψ y₁))) =
        ψ x₁ * (∑ z₁ : QubitBasis u, star (ψ z₁) * ψ z₁) * star (ψ y₁) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => by ring
    have hsum1 : (∑ z₁ : QubitBasis u, star (ψ z₁) * ψ z₁) = 1 := by
      have hc := congr_arg Complex.ofReal hψ_norm
      push_cast at hc
      rw [← hc]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      simpa using complex_star_mul_eq_norm_sq (ψ z₁)
    rw [h1, hsum1, mul_one]
  have hψ_tr : (pureProjMat ψ).trace = 1 := (DensityMatrix.pureVec hψ_norm).trace_one
  have hB_tr : B.trace = (p : ℂ) := by
    rw [hB_proj, Matrix.trace_smul, hψ_tr, smul_eq_mul, mul_one]
  have hB_sq : B * B = (p : ℂ) • B := by
    rw [hB_proj, smul_mul_smul_comm, hψ_idem, smul_smul]
  have hB_sum : B = ((1 / ((2 : ℝ) ^ (u + r)) : ℝ) : ℂ) • ∑ w : W_comp, Q w := by
    dsimp [B]
    rw [hS'_proj, sliceBlock_smul, sliceBlock_sum]
    congr 1
    have hfilter : (∑ w : Fin (u + r) → ZMod 2, sliceBlock x₂ (P w)) =
        ∑ w ∈ Finset.univ.filter (fun w => w ∈ W_comp), sliceBlock x₂ (P w) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hnot => ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have hne : pauliXVec (sndPauli (π w)) ≠ 0 := hnot
      rw [hP_pauli w]
      exact sliceBlock_signed_pauliString_of_xvec_ne_zero x₂ (σ w) hne
    rw [hfilter]
    simpa [Q] using (Finset.sum_subtype (Finset.univ.filter (fun w => w ∈ W_comp))
      (p := fun w => w ∈ (W_comp : Set (Fin (u + r) → ZMod 2)))
      (fun w => by simp) (fun w => sliceBlock x₂ (P w)))
  -- Compute `B * B` from `hB_sum` to obtain `p = |W_comp| / 2^{u + r}`
  have hsumQ_sq : (∑ w₁ : W_comp, Q w₁) * (∑ w₂ : W_comp, Q w₂) =
      (Fintype.card W_comp : ℂ) • ∑ w : W_comp, Q w := by
    rw [Finset.sum_mul]
    have hinner : ∀ w₁ : W_comp,
        Q w₁ * (∑ w₂ : W_comp, Q w₂) = ∑ w : W_comp, Q w := by
      intro w₁
      rw [Finset.mul_sum]
      simp_rw [← hQ_add w₁]
      exact Equiv.sum_comp (Equiv.addLeft w₁) Q
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  have hp_W : p = (Fintype.card W_comp : ℝ) / ((2 : ℝ) ^ (u + r)) := by
    have hsq2 : B * B =
        (((Fintype.card W_comp : ℝ) / ((2 : ℝ) ^ (u + r)) : ℝ) : ℂ) • B := by
      conv_lhs => rw [hB_sum]
      rw [smul_mul_smul_comm, hsumQ_sq, smul_smul]
      have hB_inv : ∑ w : W_comp, Q w = (((2 : ℝ) ^ (u + r) : ℝ) : ℂ) • B := by
        rw [hB_sum, smul_smul]
        have hne : (2 : ℝ) ^ (u + r) ≠ 0 := by positivity
        have h1 : (((2 : ℝ) ^ (u + r) : ℝ) : ℂ) * ((1 / ((2 : ℝ) ^ (u + r)) : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, mul_one_div_cancel hne, Complex.ofReal_one]
        rw [h1, one_smul]
      rw [hB_inv, smul_smul]
      congr 1
      push_cast
      have hne : (2 : ℂ) ^ (u + r) ≠ 0 := by positivity
      field_simp [hne]
    have htr_eq := congr_arg Matrix.trace (hB_sq.symm.trans hsq2)
    rw [Matrix.trace_smul, Matrix.trace_smul, hB_tr, smul_eq_mul, smul_eq_mul] at htr_eq
    have hpC_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_ne
    exact Complex.ofReal_injective (mul_right_cancel₀ hpC_ne htr_eq)
  -- Kernel `ker φ₁` has trivial phase `Q k = 1`, yielding `|W_comp| = |ker φ₁| * 2^u`
  let φ₁ : W_comp →ₗ[ZMod 2] (Fin u → ZMod 2 × ZMod 2) :=
    { toFun := fun w i => pauliSympPair (fstPauli (π w.1) i)
      map_add' := fun w₁ w₂ => by
        funext i
        simp [fstPauli, Submodule.coe_add, hπ_add, sympPair_pauliMulIdx_sat]
      map_smul' := fun c w => by
        fin_cases c
        · change (fun i => pauliSympPair (fstPauli (π (((0 : ZMod 2) • w).1)) i)) =
            (0 : ZMod 2) • (fun i => pauliSympPair (fstPauli (π w.1) i))
          funext i; simp [zero_smul, hπ_zero, fstPauli, pauliSympPair]
        · change (fun i => pauliSympPair (fstPauli (π (((1 : ZMod 2) • w).1)) i)) =
            (1 : ZMod 2) • (fun i => pauliSympPair (fstPauli (π w.1) i))
          simp }
  have hker_fst0 : ∀ w : W_comp, w ∈ LinearMap.ker φ₁ ↔ fstPauli (π w.1) = fun _ => 0 := by
    intro w
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      funext i
      have hi := congr_fun h i
      change pauliSympPair (fstPauli (π w.1) i) = (0, 0) at hi
      generalize fstPauli (π w.1) i = b at hi ⊢
      fin_cases b <;> first | rfl | (simp [pauliSympPair] at hi)
    · intro h
      funext i
      change pauliSympPair (fstPauli (π w.1) i) = (0, 0)
      simp only [h]; decide
  have hQ_ker_one : ∀ k : LinearMap.ker φ₁, Q k.1 = 1 := by
    intro k
    rcases hQ_pauli k.1 with ⟨sk, hsk⟩
    rw [(hker_fst0 k.1).mp k.2, pauliString_zero] at hsk
    cases sk
    · simpa using hsk
    · exfalso
      have hsk' : Q k.1 = -1 := by
        change Q k.1 = (-1 : ℂ) • (1 : Matrix (QubitBasis u) (QubitBasis u) ℂ) at hsk
        rwa [neg_one_smul] at hsk
      have hneg : (∑ w : W_comp, Q w) = -(∑ w : W_comp, Q w) := by
        conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight k.1) Q]
        have hterm_neg : ∀ w : W_comp, Q ((Equiv.addRight k.1) w) = -Q w := by
          intro w
          change Q (w + k.1) = -Q w
          rw [hQ_add, hsk', mul_neg, mul_one]
        simp_rw [hterm_neg, Finset.sum_neg_distrib]
      have hB_neg : B.trace = -B.trace := by
        have h1 : B = -B := by
          conv_lhs => rw [hB_sum, hneg, smul_neg]
          rw [← hB_sum]
        exact congr_arg Matrix.trace h1 |>.trans (Matrix.trace_neg B)
      rw [hB_tr] at hB_neg
      have hp0 : (p : ℂ) = 0 := by
        have h2 : (2 : ℂ) * (p : ℂ) = 0 := by linear_combination hB_neg
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      exact Complex.ofReal_ne_zero.mpr hp_ne hp0
  have hp_K : p = (Fintype.card (LinearMap.ker φ₁) : ℝ) * ((2 : ℝ) ^ u) /
      ((2 : ℝ) ^ (u + r)) := by
    have htr_sum : (∑ w : W_comp, (Q w).trace) =
        ((Fintype.card (LinearMap.ker φ₁) : ℝ) * ((2 : ℝ) ^ u) : ℝ) := by
      have hterm : ∀ w : W_comp,
          (Q w).trace = if w ∈ LinearMap.ker φ₁ then ((2 : ℂ) ^ u) else 0 := by
        intro w
        by_cases hw : w ∈ LinearMap.ker φ₁
        · simp only [hw, ↓reduceIte, hQ_ker_one ⟨w, hw⟩, Matrix.trace_one, card_qubitBasis]
          norm_cast
        · simp only [hw, ↓reduceIte]
          rcases hQ_pauli w with ⟨sw, hsw⟩
          rw [hsw, Matrix.trace_smul, pauliString_trace_eq]
          have hne0 : fstPauli (π w.1) ≠ fun _ => 0 := fun h => hw ((hker_fst0 w).mpr h)
          simp [hne0]
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const]
      have hcard_eq : (Finset.univ.filter (fun w : W_comp => w ∈ LinearMap.ker φ₁)).card =
          Fintype.card (LinearMap.ker φ₁) := by
        rw [Fintype.card_of_subtype (Finset.univ.filter (fun w : W_comp => w ∈ LinearMap.ker φ₁))
          (fun w => by simp)]
      rw [hcard_eq, nsmul_eq_mul]
      push_cast; rfl
    have htrB : B.trace =
        (((Fintype.card (LinearMap.ker φ₁) : ℝ) * ((2 : ℝ) ^ u) /
          ((2 : ℝ) ^ (u + r)) : ℝ) : ℂ) := by
      rw [hB_sum, Matrix.trace_smul, Matrix.trace_sum, htr_sum, smul_eq_mul]
      push_cast
      ring
    exact Complex.ofReal_injective (hB_tr.symm.trans htrB)
  have hcard_W : Fintype.card W_comp = Fintype.card (LinearMap.ker φ₁) * 2 ^ u := by
    have hR : (Fintype.card W_comp : ℝ) =
        (Fintype.card (LinearMap.ker φ₁) : ℝ) * (2 : ℝ) ^ u := by
      have h1 := hp_W.symm.trans hp_K
      have hne : (2 : ℝ) ^ (u + r) ≠ 0 := by positivity
      exact (div_left_inj' hne).mp h1
    exact_mod_cast hR
  have hrank_u : Module.finrank (ZMod 2) (LinearMap.range φ₁) = u := by
    have hW2 := zmod2_card_eq_two_pow_finrank (V := W_comp)
    have hK2 := zmod2_card_eq_two_pow_finrank (V := LinearMap.ker φ₁)
    rw [hW2, hK2, ← pow_add] at hcard_W
    have hexp : Module.finrank (ZMod 2) W_comp =
        Module.finrank (ZMod 2) (LinearMap.ker φ₁) + u :=
      Nat.pow_right_injective (by norm_num : 2 ≤ 2) hcard_W
    have hrn := LinearMap.finrank_range_add_finrank_ker φ₁
    omega
  -- Direct-sum decomposition `W_comp ≃ (Fin u → ZMod 2) × ker φ₁`
  let B_rng : Module.Basis (Fin u) (ZMod 2) (LinearMap.range φ₁) :=
    (zmod2FinBasis (LinearMap.range φ₁)).reindex (finCongr hrank_u)
  let w_base : Fin u → W_comp := fun a => (B_rng a).2.choose
  have hw_base : ∀ a : Fin u, φ₁ (w_base a) = (B_rng a).1 :=
    fun a => (B_rng a).2.choose_spec
  let e_split : (Fin u → ZMod 2) × LinearMap.ker φ₁ ≃ W_comp :=
    { toFun := fun ck => (∑ a : Fin u, ck.1 a • w_base a) + ck.2.1
      invFun := fun w =>
        let c : Fin u → ZMod 2 := B_rng.repr ⟨φ₁ w, LinearMap.mem_range_self φ₁ w⟩
        (c, ⟨w - ∑ a : Fin u, c a • w_base a, by
          rw [LinearMap.mem_ker, map_sub, map_sum]
          have hsum : (∑ a : Fin u, φ₁ (c a • w_base a)) = φ₁ w := by
            have h1 := congr_arg Subtype.val
              (B_rng.sum_repr ⟨φ₁ w, LinearMap.mem_range_self φ₁ w⟩)
            simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h1
            convert h1 using 1
            refine Finset.sum_congr rfl fun a _ => by rw [map_smul, hw_base]
          rw [hsum, sub_self]⟩)
      left_inv := fun ⟨c, k⟩ => by
        have hφ : φ₁ ((∑ a : Fin u, c a • w_base a) + k.1) =
            (∑ a : Fin u, c a • B_rng a).1 := by
          rw [map_add, LinearMap.mem_ker.mp k.2, add_zero, map_sum,
            AddSubmonoidClass.coe_finsetSum]
          refine Finset.sum_congr rfl fun a _ => by rw [map_smul, hw_base, SetLike.val_smul]
        have hc_eq : B_rng.repr ⟨φ₁ ((∑ a : Fin u, c a • w_base a) + k.1),
            LinearMap.mem_range_self _ _⟩ = c := by
          have hsub_eq : (⟨φ₁ ((∑ a : Fin u, c a • w_base a) + k.1),
              LinearMap.mem_range_self _ _⟩ : LinearMap.range φ₁) =
              ∑ a : Fin u, c a • B_rng a := Subtype.ext hφ
          rw [hsub_eq, map_sum]
          ext b
          simp [Module.Basis.repr_self, Finsupp.single_apply]
        refine Prod.ext hc_eq ?_
        dsimp only
        congr 1
        rw [hc_eq, add_sub_cancel_left]
      right_inv := fun w => by
        simp }
  -- Express `pureProjMat ψ` as `2^{-u} • ∑ c : Fin u → ZMod 2, ∏_a Q(w_base a)^{c_a}`
  have hψ_prod_sum : pureProjMat ψ =
      ((1 / ((2 : ℝ) ^ u) : ℝ) : ℂ) •
        ∑ c : Fin u → ZMod 2,
          (List.ofFn fun a : Fin u => if c a = 1 then Q (w_base a) else 1).prod := by
    have hsumW : (∑ w : W_comp, Q w) =
        (Fintype.card (LinearMap.ker φ₁) : ℂ) •
          ∑ c : Fin u → ZMod 2,
            (List.ofFn fun a : Fin u => if c a = 1 then Q (w_base a) else 1).prod := by
      rw [← e_split.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ (c : Fin u → ZMod 2) (k : LinearMap.ker φ₁),
          Q (e_split (c, k)) =
            (List.ofFn fun a : Fin u => if c a = 1 then Q (w_base a) else 1).prod := by
        intro c k
        change Q ((∑ a : Fin u, c a • w_base a) + k.1) = _
        rw [hQ_add, hQ_ker_one k, Matrix.mul_one]
        exact list_ofFn_hom_prod Q hQ_zero hQ_add u w_base c
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
        ← Finset.smul_sum]
    have h1 := hB_proj.symm.trans hB_sum
    rw [hsumW, smul_smul] at h1
    have hp_inv := congr_arg (fun X => ((1 / p : ℝ) : ℂ) • X) h1
    simp only [smul_smul] at hp_inv
    have hpp : ((1 / p : ℝ) : ℂ) * (p : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, one_div_mul_cancel hp_ne, Complex.ofReal_one]
    rw [hpp, one_smul] at hp_inv
    rw [hp_inv]
    congr 1
    rw [hp_K]
    have hK_pos : (0 : ℝ) < Fintype.card (LinearMap.ker φ₁) := by
      have : 0 < Fintype.card (LinearMap.ker φ₁) := Fintype.card_pos
      exact Nat.cast_pos.mpr this
    have hK_ne : (Fintype.card (LinearMap.ker φ₁) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hK_pos.ne'
    have h2u_ne : (2 : ℂ) ^ u ≠ 0 := by positivity
    have h2M_ne : (2 : ℂ) ^ (u + r) ≠ 0 := by positivity
    push_cast
    field_simp [hK_ne, h2u_ne, h2M_ne]
  -- Apply `isotropic_frame_to_clifford` to `Q (w_base a)` (`a : Fin u`)
  let s_frame : Fin u → Bool := fun a => (hQ_pauli (w_base a)).choose
  let p_frame : Fin u → Fin u → Fin 4 := fun a => fstPauli (π (w_base a).1)
  have hQ_frame : ∀ a : Fin u,
      Q (w_base a) = (if s_frame a then (-1 : ℂ) else 1) • pauliString (p_frame a) :=
    fun a => (hQ_pauli (w_base a)).choose_spec
  have hframe_comm : ∀ a b : Fin u, sympForm (p_frame a) (p_frame b) = 0 := by
    intro a b
    have hcommQ : Q (w_base a) * Q (w_base b) = Q (w_base b) * Q (w_base a) := by
      rw [← hQ_add, ← hQ_add, add_comm]
    rw [hQ_frame a, hQ_frame b, smul_mul_smul_comm, smul_mul_smul_comm,
      pauliString_comm_eq (p_frame a) (p_frame b), smul_smul] at hcommQ
    by_cases hs : sympForm (p_frame a) (p_frame b) = 1
    · exfalso
      simp only [hs, ↓reduceIte] at hcommQ
      have htr := congr_arg (fun X => (X * (pauliString (p_frame a) * pauliString (p_frame b))).trace)
        hcommQ
      simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at htr
      have hsq1 : (pauliString (p_frame b) * pauliString (p_frame a)) *
          (pauliString (p_frame a) * pauliString (p_frame b)) = 1 := by
        calc (pauliString (p_frame b) * pauliString (p_frame a)) *
              (pauliString (p_frame a) * pauliString (p_frame b))
            = pauliString (p_frame b) * (pauliString (p_frame a) * pauliString (p_frame a)) *
                pauliString (p_frame b) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [pauliString_sq, Matrix.mul_one, pauliString_sq]
      rw [hsq1, Matrix.trace_one, card_qubitBasis] at htr
      have hsc_ne : ((if s_frame a then (-1 : ℂ) else 1) * (if s_frame b then (-1 : ℂ) else 1)) ≠ 0 := by
        cases s_frame a <;> cases s_frame b <;> norm_num
      have h2u_ne : ((2 ^ u : ℕ) : ℂ) ≠ 0 := by positivity
      have hlin : (2 : ℂ) * (((if s_frame a then (-1 : ℂ) else 1) *
          (if s_frame b then (-1 : ℂ) else 1)) * ((2 ^ u : ℕ) : ℂ)) = 0 := by
        linear_combination -htr
      exact mul_ne_zero (by norm_num) (mul_ne_zero hsc_ne h2u_ne) hlin
    · generalize sympForm (p_frame a) (p_frame b) = z at hs ⊢
      fin_cases z <;> first | rfl | exact (hs rfl).elim
  have hframe_ind : LinearIndependent (ZMod 2)
      (fun a : Fin u => fun i : Fin u => pauliSympPair (p_frame a i)) := by
    have heq_fn : (fun a : Fin u => fun i : Fin u => pauliSympPair (p_frame a i)) =
        fun a : Fin u => (B_rng a).1 := by
      funext a
      exact hw_base a
    rw [heq_fn]
    exact B_rng.linearIndependent.map' (Submodule.subtype (LinearMap.range φ₁))
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  rcases isotropic_frame_to_clifford s_frame p_frame hframe_comm hframe_ind with
    ⟨C_u, hC_u, hC_u_align⟩
  have hCu_CC : C_u * C_uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hC_u.1)
  have hCu_C'C : C_uᴴ * C_u = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hC_u.1)
  have hlist_conj : ∀ L : List (Matrix (QubitBasis u) (QubitBasis u) ℂ),
      C_u * L.prod * C_uᴴ = (L.map fun A => C_u * A * C_uᴴ).prod := by
    intro L
    induction L with
    | nil => simp [hCu_CC]
    | cons A L ih =>
      simp only [List.prod_cons, List.map_cons, ← ih]
      calc C_u * (A * L.prod) * C_uᴴ
          = C_u * A * (C_uᴴ * C_u) * L.prod * C_uᴴ := by
              rw [hCu_C'C, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (C_u * A * C_uᴴ) * (C_u * L.prod * C_uᴴ) := by simp only [Matrix.mul_assoc]
  have hconj_ψ : C_u * pureProjMat ψ * C_uᴴ = pureProjMat (allZeroVec u) := by
    rw [hψ_prod_sum, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul,
      pureProjMat_allZeroVec]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hlist_conj, List.map_ofFn]
    have hfn : ((fun A => C_u * A * C_uᴴ) ∘ fun a : Fin u =>
        if c a = 1 then Q (w_base a) else 1) =
        fun a : Fin u => if c a = 1 then pauliString (singleSitePauli u a 3) else 1 := by
      funext a
      dsimp only [Function.comp_apply]
      by_cases hc : c a = 1
      · simp only [hc, ↓reduceIte, hQ_frame a, hC_u_align a]
      · simp only [hc, ↓reduceIte, Matrix.mul_one, hCu_CC]
    rw [hfn]
    have hprod := list_ofFn_singleSite_zVecPauli u id c
    dsimp only [id] at hprod
    rw [hprod]
    congr 2
    funext i
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  let S_u : QubitBasis u → ℂ := fun x₁ => C_uᴴ x₁ (allZeroBasis u)
  have hSu_stab : IsStabilizerVec u S_u := ⟨C_uᴴ, isCliffordUnitary_conjTranspose hC_u, rfl⟩
  have hSu_mulVec : S_u = C_uᴴ *ᵥ allZeroVec u := (mulVec_allZeroVec C_uᴴ).symm
  have hSu_norm : (∑ x₁ : QubitBasis u, ‖S_u x₁‖ ^ 2) = 1 := by
    rw [hSu_mulVec, sum_norm_sq_unitary_mulVec (isCliffordUnitary_conjTranspose hC_u).1,
      sum_norm_sq_allZeroVec]
  have hψ_eq_Su : pureProjMat ψ = pureProjMat S_u := by
    rw [hSu_mulVec, ← mul_pureProjMat_conjTranspose, ← hconj_ψ,
      Matrix.conjTranspose_conjTranspose]
    calc pureProjMat ψ
        = (C_uᴴ * C_u) * pureProjMat ψ * (C_uᴴ * C_u) := by
            rw [hCu_C'C, Matrix.one_mul, Matrix.mul_one]
      _ = C_uᴴ * (C_u * pureProjMat ψ * C_uᴴ) * C_u := by simp only [Matrix.mul_assoc]
  rcases eq_exp_mul_of_pureProjMat_eq hSu_norm hψ_eq_Su with ⟨γ, hγ⟩
  refine ⟨γ, S_u, hSu_stab, fun x₁ => ?_⟩
  have h1 := hγ x₁
  dsimp [ψ] at h1
  have h2 := congr_arg (fun z => (Real.sqrt p : ℂ) * z) h1
  have hcancel : (Real.sqrt p : ℂ) * (((1 / Real.sqrt p : ℝ) : ℂ) * S' (splitBasis u r (x₁, x₂))) =
      S' (splitBasis u r (x₁, x₂)) := by
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel hsqrt_pos.ne',
      Complex.ofReal_one, one_mul]
  rw [hcancel] at h2
  rw [h2]
  ring

/-! ## 2. Symplectic Isotropy, Rank–Nullity Bound `A₀ ≤ m₀`, and `GL(m₀ + A, 𝔽₂)` Wire Alignment -/

private abbrev DarbouxParamSpace (m₀ : ℕ) : Type :=
  (Fin m₀ → ZMod 2) × (Fin m₀ → ZMod 2)

private def darbouxStdForm {m₀ : ℕ} (w₁ w₂ : DarbouxParamSpace m₀) : ZMod 2 :=
  ∑ a : Fin m₀, (w₁.1 a * w₂.2 a + w₁.2 a * w₂.1 a)

private theorem sympForm_eq_sum_pauliXZ {M : ℕ} (p q : Fin M → Fin 4) :
    sympForm p q =
      ∑ i : Fin M, (pauliXVec p i * pauliZVec q i + pauliZVec p i * pauliXVec q i) := by
  dsimp [sympForm, pauliXVec, pauliZVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize p i = a
  generalize q i = b
  fin_cases a <;> fin_cases b <;> decide

private def joinFinLinearEquiv {u r M : ℕ} (h : u + r = M) :
    ((Fin u → ZMod 2) × (Fin r → ZMod 2)) ≃ₗ[ZMod 2] (Fin M → ZMod 2) where
  toFun vr i :=
    if hi : i.1 < u then vr.1 ⟨i.1, hi⟩
    else vr.2 ⟨i.1 - u, by omega⟩
  map_add' vr₁ vr₂ := by
    funext i
    dsimp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    split_ifs <;> rfl
  map_smul' c vr := by
    funext i
    dsimp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    split_ifs <;> rfl
  invFun v :=
    (fun i => v ⟨i.1, by omega⟩, fun j => v ⟨u + j.1, by omega⟩)
  left_inv vr := by
    ext i
    · dsimp only
      simp [i.2]
    · dsimp only
      have hnot : ¬ (u + i.1 < u) := by omega
      have hsub : u + i.1 - u = i.1 := by omega
      simp [hnot, hsub]
  right_inv v := by
    funext i
    dsimp only
    by_cases hi : i.1 < u
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      congr 1
      ext
      dsimp only
      omega

/-- **Symplectic `X`-Span Rank Bound and `GL(m₀ + A, 𝔽₂)` Alignment**:
For any `m₀` symplectic Darboux pairs `(pM a, pH a)_{a < m₀}` on `m₀ + A` qubits, the `𝔽₂`-span of
their `2 m₀` `X`-projection vectors has dimension `u = m₀ + A₀` with `A₀ ≤ m₀` and
`m₀ + A₀ ≤ m₀ + A`, and some `L ∈ GL(m₀ + A, 𝔽₂)` maps all `2 m₀` `X`-vectors onto the first
`m₀ + A₀` wires. -/
theorem observable_xspan_rank_and_align {m₀ A : ℕ}
    (pM pH : Fin m₀ → Fin (m₀ + A) → Fin 4)
    (hMM : ∀ a b : Fin m₀, sympForm (pM a) (pM b) = 0)
    (hHH : ∀ a b : Fin m₀, sympForm (pH a) (pH b) = 0)
    (hMH : ∀ a b : Fin m₀, sympForm (pM a) (pH b) = if a = b then 1 else 0) :
    ∃ (A₀ : ℕ) (_ : A₀ ≤ m₀) (_ : m₀ + A₀ ≤ m₀ + A)
      (L : (Fin (m₀ + A) → ZMod 2) ≃ₗ[ZMod 2] (Fin (m₀ + A) → ZMod 2)),
      ∀ (a : Fin m₀) (i : Fin (m₀ + A)),
        m₀ + A₀ ≤ i.1 →
          L (pauliXVec (pM a)) i = 0 ∧ L (pauliXVec (pH a)) i = 0 := by
  classical
  have hfin_W : Module.finrank (ZMod 2) (DarbouxParamSpace m₀) = 2 * m₀ := by
    have hcard := zmod2_card_eq_two_pow_finrank (V := DarbouxParamSpace m₀)
    have hcard2 : Fintype.card (DarbouxParamSpace m₀) = 2 ^ (2 * m₀) := by
      simp only [DarbouxParamSpace, Fintype.card_prod, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, ← pow_add, ← two_mul]
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) (hcard.symm.trans hcard2)

  let f_X : DarbouxParamSpace m₀ →ₗ[ZMod 2] (Fin (m₀ + A) → ZMod 2) :=
    { toFun := fun w =>
        (∑ a : Fin m₀, w.1 a • pauliXVec (pM a)) +
        (∑ a : Fin m₀, w.2 a • pauliXVec (pH a))
      map_add' := fun w₁ w₂ => by
        funext i
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Prod.fst_add, Prod.snd_add, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun c w => by
        funext i
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, mul_add, Finset.mul_sum, mul_assoc] }
  let f_Z : DarbouxParamSpace m₀ → (Fin (m₀ + A) → ZMod 2) :=
    fun w =>
      (∑ a : Fin m₀, w.1 a • pauliZVec (pM a)) +
      (∑ a : Fin m₀, w.2 a • pauliZVec (pH a))
  have hpair : ∀ w₁ w₂ : DarbouxParamSpace m₀,
      (∑ i : Fin (m₀ + A), (f_X w₁ i * f_Z w₂ i + f_Z w₁ i * f_X w₂ i)) =
        darbouxStdForm w₁ w₂ := by
    intro w₁ w₂
    have hexpand : ∀ i : Fin (m₀ + A),
        f_X w₁ i * f_Z w₂ i + f_Z w₁ i * f_X w₂ i =
          ∑ a : Fin m₀, ∑ b : Fin m₀,
            (w₁.1 a * w₂.1 b *
                (pauliXVec (pM a) i * pauliZVec (pM b) i +
                  pauliZVec (pM a) i * pauliXVec (pM b) i) +
             w₁.1 a * w₂.2 b *
                (pauliXVec (pM a) i * pauliZVec (pH b) i +
                  pauliZVec (pM a) i * pauliXVec (pH b) i) +
             w₁.2 a * w₂.1 b *
                (pauliXVec (pH a) i * pauliZVec (pM b) i +
                  pauliZVec (pH a) i * pauliXVec (pM b) i) +
             w₁.2 a * w₂.2 b *
                (pauliXVec (pH a) i * pauliZVec (pH b) i +
                  pauliZVec (pH a) i * pauliXVec (pH b) i)) := by
      intro i
      dsimp [f_X, f_Z]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : (∑ a : Fin m₀, w₁.1 a * pauliXVec (pM a) i +
            ∑ a : Fin m₀, w₁.2 a * pauliXVec (pH a) i) =
          ∑ a : Fin m₀, (w₁.1 a * pauliXVec (pM a) i + w₁.2 a * pauliXVec (pH a) i) :=
        Finset.sum_add_distrib.symm
      have h2 : (∑ b : Fin m₀, w₂.1 b * pauliZVec (pM b) i +
            ∑ b : Fin m₀, w₂.2 b * pauliZVec (pH b) i) =
          ∑ b : Fin m₀, (w₂.1 b * pauliZVec (pM b) i + w₂.2 b * pauliZVec (pH b) i) :=
        Finset.sum_add_distrib.symm
      have h3 : (∑ a : Fin m₀, w₁.1 a * pauliZVec (pM a) i +
            ∑ a : Fin m₀, w₁.2 a * pauliZVec (pH a) i) =
          ∑ a : Fin m₀, (w₁.1 a * pauliZVec (pM a) i + w₁.2 a * pauliZVec (pH a) i) :=
        Finset.sum_add_distrib.symm
      have h4 : (∑ b : Fin m₀, w₂.1 b * pauliXVec (pM b) i +
            ∑ b : Fin m₀, w₂.2 b * pauliXVec (pH b) i) =
          ∑ b : Fin m₀, (w₂.1 b * pauliXVec (pM b) i + w₂.2 b * pauliXVec (pH b) i) :=
        Finset.sum_add_distrib.symm
      rw [h1, h2, h3, h4, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    dsimp [darbouxStdForm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ b : Fin m₀,
        (∑ i : Fin (m₀ + A),
          (w₁.1 a * w₂.1 b *
              (pauliXVec (pM a) i * pauliZVec (pM b) i +
                pauliZVec (pM a) i * pauliXVec (pM b) i) +
           w₁.1 a * w₂.2 b *
              (pauliXVec (pM a) i * pauliZVec (pH b) i +
                pauliZVec (pM a) i * pauliXVec (pH b) i) +
           w₁.2 a * w₂.1 b *
              (pauliXVec (pH a) i * pauliZVec (pM b) i +
                pauliZVec (pH a) i * pauliXVec (pM b) i) +
           w₁.2 a * w₂.2 b *
              (pauliXVec (pH a) i * pauliZVec (pH b) i +
                pauliZVec (pH a) i * pauliXVec (pH b) i))) =
        w₁.1 a * w₂.2 b * (if a = b then 1 else 0) +
        w₁.2 a * w₂.1 b * (if b = a then 1 else 0) := by
      intro b
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← sympForm_eq_sum_pauliXZ, ← sympForm_eq_sum_pauliXZ,
        ← sympForm_eq_sum_pauliXZ, ← sympForm_eq_sum_pauliXZ,
        hMM a b, hHH a b, hMH a b, sympForm_comm_zmod2 (pH a) (pM b), hMH b a]
      ring
    simp_rw [hinner]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Ne.symm hba]
      · intro h; exact (h (Finset.mem_univ a)).elim
    · rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba]
      · intro h; exact (h (Finset.mem_univ a)).elim
  let K : Submodule (ZMod 2) (DarbouxParamSpace m₀) := LinearMap.ker f_X
  have hK_iso : ∀ w₁ ∈ K, ∀ w₂ ∈ K, darbouxStdForm w₁ w₂ = 0 := by
    intro w₁ hw₁ w₂ hw₂
    rw [← hpair w₁ w₂, LinearMap.mem_ker.mp hw₁, LinearMap.mem_ker.mp hw₂]
    simp
  let k := Module.finrank (ZMod 2) K
  let B_K : Module.Basis (Fin k) (ZMod 2) K := zmod2FinBasis K
  let Φ_K : DarbouxParamSpace m₀ →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    { toFun := fun w α => darbouxStdForm w (B_K α).1
      map_add' := fun w₁ w₂ => by
        funext α
        dsimp [darbouxStdForm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      map_smul' := fun c w => by
        funext α
        dsimp [darbouxStdForm]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring }
  have hK_le_ker : ∀ u ∈ K, u ∈ LinearMap.ker Φ_K := by
    intro u hu
    rw [LinearMap.mem_ker]
    funext α
    exact hK_iso u hu (B_K α).1 (B_K α).2
  have hk_le_ker : k ≤ Module.finrank (ZMod 2) (LinearMap.ker Φ_K) := by
    have hcard_le : Fintype.card K ≤ Fintype.card (LinearMap.ker Φ_K) :=
      Fintype.card_le_of_injective
        (fun x : K => (⟨x.1, hK_le_ker x.1 x.2⟩ : LinearMap.ker Φ_K))
        (fun _ _ h => Subtype.ext (by simpa using congr_arg Subtype.val h))
    rw [zmod2_card_eq_two_pow_finrank, zmod2_card_eq_two_pow_finrank] at hcard_le
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard_le
  have hΦ_surj : Function.Surjective Φ_K := by
    intro t
    let φ_t : Module.Dual (ZMod 2) K := ∑ α : Fin k, t α • B_K.coord α
    let g : Module.Dual (ZMod 2) (DarbouxParamSpace m₀) := Subspace.dualLift K φ_t
    let eL : Fin m₀ → DarbouxParamSpace m₀ :=
      fun a => (Pi.single a 1, 0)
    let eR : Fin m₀ → DarbouxParamSpace m₀ :=
      fun a => (0, Pi.single a 1)
    let w_g : DarbouxParamSpace m₀ := (fun a => g (eR a), fun a => g (eL a))
    have hω_eq_g : ∀ u : DarbouxParamSpace m₀, darbouxStdForm w_g u = g u := by
      intro u
      have hu_decomp : u = (∑ a : Fin m₀, u.1 a • eL a) + (∑ a : Fin m₀, u.2 a • eR a) := by
        ext a
        · simp [eL, eR, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [eL, eR, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hu_decomp]
      rw [map_add, map_sum, map_sum, ← Finset.sum_add_distrib]
      dsimp [darbouxStdForm, w_g]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    refine ⟨w_g, ?_⟩
    funext β
    change darbouxStdForm w_g (B_K β).1 = t β
    rw [hω_eq_g (B_K β).1]
    have hlift : g (B_K β).1 = φ_t (B_K β) := Subspace.dualLift_of_mem (B_K β).2
    rw [hlift]
    dsimp [φ_t]
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hfin_rngΦ : Module.finrank (ZMod 2) (LinearMap.range Φ_K) = k := by
    have hcard_eq : Fintype.card (LinearMap.range Φ_K) = Fintype.card (Fin k → ZMod 2) := by
      refine le_antisymm
        (Fintype.card_le_of_injective Subtype.val Subtype.val_injective) ?_
      exact Fintype.card_le_of_surjective (fun x : LinearMap.range Φ_K => x.1)
        (fun t => let ⟨w, hw⟩ := hΦ_surj t; ⟨⟨t, ⟨w, hw⟩⟩, rfl⟩)
    rw [zmod2_card_eq_two_pow_finrank, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard_eq
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hcard_eq
  have hk_le_m0 : k ≤ m₀ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ_K
    rw [hfin_rngΦ, hfin_W] at hrn
    omega
  let R : Submodule (ZMod 2) (Fin (m₀ + A) → ZMod 2) := LinearMap.range f_X
  let u := Module.finrank (ZMod 2) R
  have hu_rn : u + k = 2 * m₀ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f_X
    rwa [hfin_W] at hrn
  have hm_le_u : m₀ ≤ u := by omega
  have hu_le_2m : u ≤ 2 * m₀ := by omega
  have hu_le_V : u ≤ m₀ + A := by
    have hcard_le : Fintype.card R ≤ Fintype.card (Fin (m₀ + A) → ZMod 2) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [zmod2_card_eq_two_pow_finrank, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard_le
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard_le
  let A₀ := u - m₀
  have hA₀_le : A₀ ≤ m₀ := by omega
  have hu_eq : m₀ + A₀ = u := by omega
  have hu_le' : m₀ + A₀ ≤ m₀ + A := by omega
  rcases Submodule.exists_isCompl R with ⟨C_sub, hCompl⟩
  let e_prod := Submodule.prodEquivOfIsCompl R C_sub hCompl
  let r := Module.finrank (ZMod 2) C_sub
  have h_ur : u + r = m₀ + A := by
    have hcard_eq : Fintype.card (R × C_sub) = Fintype.card (Fin (m₀ + A) → ZMod 2) :=
      Fintype.card_congr e_prod.toEquiv
    rw [Fintype.card_prod, zmod2_card_eq_two_pow_finrank, zmod2_card_eq_two_pow_finrank,
      ← pow_add, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard_eq
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hcard_eq
  let B_R : Module.Basis (Fin u) (ZMod 2) R := zmod2FinBasis R
  let B_C : Module.Basis (Fin r) (ZMod 2) C_sub := zmod2FinBasis C_sub
  let L : (Fin (m₀ + A) → ZMod 2) ≃ₗ[ZMod 2] (Fin (m₀ + A) → ZMod 2) :=
    e_prod.symm.trans ((B_R.equivFun.prodCongr B_C.equivFun).trans (joinFinLinearEquiv h_ur))
  have hL_on_R : ∀ (v : Fin (m₀ + A) → ZMod 2), v ∈ R →
      ∀ (i : Fin (m₀ + A)), u ≤ i.1 → L v i = 0 := by
    intro v hv i hi
    have hsymm : e_prod.symm v = (⟨v, hv⟩, 0) := by
      apply e_prod.injective
      rw [LinearEquiv.apply_symm_apply]
      change v = (⟨v, hv⟩ : R).1 + (0 : C_sub).1
      simp
    change joinFinLinearEquiv h_ur ((B_R.equivFun.prodCongr B_C.equivFun) (e_prod.symm v)) i = 0
    rw [hsymm]
    have hnot : ¬ (i.1 < u) := by omega
    simp [joinFinLinearEquiv, hnot]
  refine ⟨A₀, hA₀_le, hu_le', L, fun a i hi => ?_⟩
  have hi' : u ≤ i.1 := by omega
  have hM_in : pauliXVec (pM a) ∈ R := by
    refine ⟨(Pi.single a 1, 0), ?_⟩
    funext j
    simp [f_X, Pi.single_apply]
  have hH_in : pauliXVec (pH a) ∈ R := by
    refine ⟨(0, Pi.single a 1), ?_⟩
    funext j
    simp [f_X, Pi.single_apply]
  exact ⟨hL_on_R _ hM_in i hi', hL_on_R _ hH_in i hi'⟩

/-! ## 3. Exact Convex-Hull Ancilla-Saturation (`oneSandwichDiag_convex_saturation`) -/

private def qCast {M₁ M₂ : ℕ} (h : M₁ = M₂) : QubitBasis M₁ ≃ QubitBasis M₂ :=
  Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)

private theorem qCast_refl (M : ℕ) : qCast (rfl : M = M) = Equiv.refl (QubitBasis M) := by
  ext x i; rfl

private theorem isStabilizerVec_qCast {M₁ M₂ : ℕ} (h : M₁ = M₂)
    {S : QubitBasis M₁ → ℂ} (hS : IsStabilizerVec M₁ S) :
    IsStabilizerVec M₂ (S ∘ (qCast h).symm) := by
  subst h; simpa [qCast_refl] using hS

private theorem isDiagonalUnitary_qCast {M₁ M₂ : ℕ} (h : M₁ = M₂)
    {Φ : Matrix (QubitBasis M₁) (QubitBasis M₁) ℂ} (hΦ : IsDiagonalUnitary M₁ Φ) :
    IsDiagonalUnitary M₂ (Matrix.reindex (qCast h) (qCast h) Φ) := by
  subst h; simpa [qCast_refl] using hΦ

private theorem isCliffordUnitary_qCast {M₁ M₂ : ℕ} (h : M₁ = M₂)
    {C : Matrix (QubitBasis M₁) (QubitBasis M₁) ℂ} (hC : IsCliffordUnitary M₁ C) :
    IsCliffordUnitary M₂ (Matrix.reindex (qCast h) (qCast h) C) := by
  subst h; simpa [qCast_refl] using hC

private theorem pauliString_qCast {M₁ M₂ : ℕ} (h : M₁ = M₂) (p : Fin M₁ → Fin 4) :
    Matrix.reindex (qCast h) (qCast h) (pauliString p) =
      pauliString (p ∘ (finCongr h).symm) := by
  subst h; ext x y; simp [qCast_refl]

private theorem reindex_qCast_refl {M : ℕ}
    (Y : Matrix (QubitBasis M) (QubitBasis M) ℂ) :
    Matrix.reindex (qCast (rfl : M = M)) (qCast (rfl : M = M)) Y = Y := by
  ext x y; simp [qCast_refl]

private theorem reindex_qCast_conj {M₁ M₂ : ℕ} (h : M₁ = M₂)
    (U P : Matrix (QubitBasis M₁) (QubitBasis M₁) ℂ) :
    (Matrix.reindex (qCast h) (qCast h) U)ᴴ *
        Matrix.reindex (qCast h) (qCast h) P *
        Matrix.reindex (qCast h) (qCast h) U =
      Matrix.reindex (qCast h) (qCast h) (Uᴴ * P * U) := by
  subst h
  simp only [reindex_qCast_refl]

private theorem reindex_qCast_singleSitePauli {M₁ M₂ : ℕ} (h : M₁ = M₂)
    {a : ℕ} (ha₁ : a < M₁) (ha₂ : a < M₂) (b : Fin 4) :
    pauliString (singleSitePauli M₂ ⟨a, ha₂⟩ b) =
      Matrix.reindex (qCast h) (qCast h) (pauliString (singleSitePauli M₁ ⟨a, ha₁⟩ b)) := by
  subst h
  rw [reindex_qCast_refl]

private theorem trace_qCast_sandwich {M₁ M₂ : ℕ} (h : M₁ = M₂)
    (S : QubitBasis M₁ → ℂ)
    (Φ U P : Matrix (QubitBasis M₁) (QubitBasis M₁) ℂ) :
    (((U * Φ) * pureProjMat S * (U * Φ)ᴴ) * P).trace =
      (((Matrix.reindex (qCast h) (qCast h) Φ) *
          pureProjMat (S ∘ (qCast h).symm) *
          (Matrix.reindex (qCast h) (qCast h) Φ)ᴴ) *
        ((Matrix.reindex (qCast h) (qCast h) U)ᴴ *
          Matrix.reindex (qCast h) (qCast h) P *
          Matrix.reindex (qCast h) (qCast h) U)).trace := by
  subst h
  have hS : S ∘ (qCast (rfl : M₁ = M₁)).symm = S := by funext x; simp [qCast_refl]
  simp only [reindex_qCast_refl, hS, Matrix.conjTranspose_mul]
  calc ((U * Φ * pureProjMat S * (Φᴴ * Uᴴ)) * P).trace
      = (U * ((Φ * pureProjMat S * Φᴴ) * (Uᴴ * P))).trace := by
          simp only [Matrix.mul_assoc]
    _ = (((Φ * pureProjMat S * Φᴴ) * (Uᴴ * P)) * U).trace := Matrix.trace_mul_comm _ _
    _ = ((Φ * pureProjMat S * Φᴴ) * (Uᴴ * P * U)).trace := by
          simp only [Matrix.mul_assoc]

private def embedSysPauli (m₀ N : ℕ) (p : Fin m₀ → Fin 4) : Fin N → Fin 4 :=
  fun i => if hi : i.1 < m₀ then p ⟨i.1, hi⟩ else 0

private def genFactor {α : Type*} [One α] [Mul α] [SMul ℂ α]
    (Z X : α) (b : Fin 4) : α :=
  match b with
  | 0 => 1
  | 1 => X
  | 2 => (-Complex.I) • (Z * X)
  | 3 => Z

private def prefixGenProd {m₀ : ℕ} {α : Type*} [One α] [Mul α] [SMul ℂ α]
    (Z X : Fin m₀ → α) (p : Fin m₀ → Fin 4) : (k : ℕ) → k ≤ m₀ → α
  | 0, _ => 1
  | k + 1, hk =>
      prefixGenProd Z X p k (Nat.le_of_succ_le hk) *
        genFactor (Z ⟨k, hk⟩) (X ⟨k, hk⟩) (p ⟨k, hk⟩)

private theorem genFactor_singleSitePauli {N : ℕ} (q : Fin N) (b : Fin 4) :
    genFactor (pauliString (singleSitePauli N q 3))
      (pauliString (singleSitePauli N q 1)) b =
      pauliString (singleSitePauli N q b) := by
  fin_cases b
  · change (1 : Matrix (QubitBasis N) (QubitBasis N) ℂ) = pauliString (singleSitePauli N q 0)
    have h0 : singleSitePauli N q 0 = fun _ => 0 := by
      funext i; by_cases hi : i = q
      · subst hi; simp [singleSitePauli]
      · simp [singleSitePauli, Function.update_of_ne hi]
    rw [h0, pauliString_zero]
  · rfl
  · change (-Complex.I) •
        (pauliString (singleSitePauli N q 3) * pauliString (singleSitePauli N q 1)) =
      pauliString (singleSitePauli N q 2)
    rw [pauliString_mul_eq, smul_smul]
    have hph : (∏ i : Fin N,
        pauliMulPhase (singleSitePauli N q 3 i) (singleSitePauli N q 1 i)) = Complex.I := by
      rw [Finset.prod_eq_single q]
      · simp [singleSitePauli, pauliMulPhase]
      · intro i _ hiq
        simp [singleSitePauli, Function.update_of_ne hiq, pauliMulPhase]
      · intro h; exact (h (Finset.mem_univ q)).elim
    have hid : (fun i : Fin N =>
        pauliMulIdx (singleSitePauli N q 3 i) (singleSitePauli N q 1 i)) =
        singleSitePauli N q 2 := by
      funext i
      by_cases hiq : i = q
      · subst hiq; simp [singleSitePauli, pauliMulIdx]
      · simp [singleSitePauli, Function.update_of_ne hiq, pauliMulIdx]
    rw [hph, hid]
    have hI : (-Complex.I) * Complex.I = 1 := by simp [Complex.I_mul_I]
    rw [hI, one_smul]
  · rfl

private theorem pauliString_embedSysPauli_eq_prefixGenProd {m₀ N : ℕ} (hm : m₀ ≤ N)
    (p : Fin m₀ → Fin 4) :
    pauliString (embedSysPauli m₀ N p) =
      prefixGenProd
        (fun a => pauliString (singleSitePauli N ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 3))
        (fun a => pauliString (singleSitePauli N ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 1))
        p m₀ le_rfl := by
  suffices hstep : ∀ (k : ℕ) (hk : k ≤ m₀),
      pauliString (fun i : Fin N =>
        if hik : i.1 < k then p ⟨i.1, Nat.lt_of_lt_of_le hik hk⟩ else 0) =
      prefixGenProd
        (fun a => pauliString (singleSitePauli N ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 3))
        (fun a => pauliString (singleSitePauli N ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 1))
        p k hk by
    exact hstep m₀ le_rfl
  intro k
  induction k with
  | zero =>
      intro _
      simp [prefixGenProd, pauliString_zero]
  | succ k ih =>
      intro hk1
      simp only [prefixGenProd]
      rw [← ih (Nat.le_of_succ_le hk1),
        genFactor_singleSitePauli ⟨k, Nat.lt_of_lt_of_le hk1 hm⟩ (p ⟨k, hk1⟩),
        pauliString_mul_eq]
      have hph : (∏ i : Fin N,
          pauliMulPhase
            (if hik : i.1 < k then p ⟨i.1, Nat.lt_of_lt_of_le hik (Nat.le_of_succ_le hk1)⟩ else 0)
            (singleSitePauli N ⟨k, Nat.lt_of_lt_of_le hk1 hm⟩ (p ⟨k, hk1⟩) i)) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        by_cases hik : i.1 = k
        · have hnot : ¬ (i.1 < k) := by omega
          have hiq : i = ⟨k, Nat.lt_of_lt_of_le hk1 hm⟩ := Fin.ext hik
          subst hiq
          simp only [hnot, ↓reduceDIte, singleSitePauli, Function.update_self]
          generalize p ⟨k, hk1⟩ = b
          fin_cases b <;> simp [pauliMulPhase]
        · have hiq : i ≠ ⟨k, Nat.lt_of_lt_of_le hk1 hm⟩ := fun h => hik (congr_arg Fin.val h)
          simp only [singleSitePauli, Function.update_of_ne hiq]
          generalize
            (if hik' : i.1 < k then p ⟨i.1, Nat.lt_of_lt_of_le hik' (Nat.le_of_succ_le hk1)⟩
             else 0) = b
          fin_cases b <;> simp [pauliMulPhase]
      have hid : (fun i : Fin N =>
          pauliMulIdx
            (if hik : i.1 < k then p ⟨i.1, Nat.lt_of_lt_of_le hik (Nat.le_of_succ_le hk1)⟩ else 0)
            (singleSitePauli N ⟨k, Nat.lt_of_lt_of_le hk1 hm⟩ (p ⟨k, hk1⟩) i)) =
          (fun i : Fin N =>
            if hik : i.1 < k + 1 then p ⟨i.1, Nat.lt_of_lt_of_le hik hk1⟩ else 0) := by
        funext i
        by_cases hik_lt : i.1 < k
        · have hiq : i ≠ ⟨k, Nat.lt_of_lt_of_le hk1 hm⟩ := by
            intro h
            have hval : i.1 = k := congr_arg Fin.val h
            omega
          have hik1 : i.1 < k + 1 := by omega
          simp only [hik_lt, hik1, ↓reduceDIte, singleSitePauli, Function.update_of_ne hiq]
          generalize p ⟨i.1, Nat.lt_of_lt_of_le hik_lt (Nat.le_of_succ_le hk1)⟩ = b
          fin_cases b <;> decide
        · by_cases hik_eq : i.1 = k
          · have hiq : i = ⟨k, Nat.lt_of_lt_of_le hk1 hm⟩ := Fin.ext hik_eq
            subst hiq
            have hik1 : k < k + 1 := lt_add_one k
            simp only [hik_lt, hik1, ↓reduceDIte, singleSitePauli, Function.update_self]
            generalize p ⟨k, hk1⟩ = b
            fin_cases b <;> decide
          · have hiq : i ≠ ⟨k, Nat.lt_of_lt_of_le hk1 hm⟩ := fun h => hik_eq (congr_arg Fin.val h)
            have hnot1 : ¬ (i.1 < k + 1) := by omega
            simp only [hik_lt, hnot1, ↓reduceDIte, singleSitePauli, Function.update_of_ne hiq]
            decide
      rw [hph, hid, one_smul]

private theorem conj_genFactor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hUU' : U * Uᴴ = 1) (hU'U : Uᴴ * U = 1)
    (Z X : Matrix ι ι ℂ) (b : Fin 4) :
    U * genFactor Z X b * Uᴴ = genFactor (U * Z * Uᴴ) (U * X * Uᴴ) b := by
  fin_cases b
  · simp [genFactor, hUU']
  · rfl
  · change U * ((-Complex.I) • (Z * X)) * Uᴴ =
      (-Complex.I) • ((U * Z * Uᴴ) * (U * X * Uᴴ))
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc U * (Z * X) * Uᴴ
        = U * Z * (Uᴴ * U) * X * Uᴴ := by rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U * Z * Uᴴ) * (U * X * Uᴴ) := by simp only [Matrix.mul_assoc]
  · rfl

private theorem conj_prefixGenProd {m₀ : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hUU' : U * Uᴴ = 1) (hU'U : Uᴴ * U = 1)
    (Z X : Fin m₀ → Matrix ι ι ℂ) (p : Fin m₀ → Fin 4) :
    ∀ (k : ℕ) (hk : k ≤ m₀),
      U * prefixGenProd Z X p k hk * Uᴴ =
        prefixGenProd (fun a => U * Z a * Uᴴ) (fun a => U * X a * Uᴴ) p k hk
  | 0, _ => by simp [prefixGenProd, hUU']
  | k + 1, hk => by
      simp only [prefixGenProd]
      rw [← conj_prefixGenProd hUU' hU'U Z X p k (Nat.le_of_succ_le hk),
        ← conj_genFactor hUU' hU'U]
      calc U * (prefixGenProd Z X p k (Nat.le_of_succ_le hk) *
              genFactor (Z ⟨k, hk⟩) (X ⟨k, hk⟩) (p ⟨k, hk⟩)) * Uᴴ
          = U * prefixGenProd Z X p k (Nat.le_of_succ_le hk) * (Uᴴ * U) *
              genFactor (Z ⟨k, hk⟩) (X ⟨k, hk⟩) (p ⟨k, hk⟩) * Uᴴ := by
              rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]

private theorem isAncillaBlockDiag_genFactor {u r : ℕ}
    {Z X : Matrix (QubitBasis (u + r)) (QubitBasis (u + r)) ℂ}
    (hZ : IsAncillaBlockDiag Z) (hX : IsAncillaBlockDiag X) (b : Fin 4) :
    IsAncillaBlockDiag (genFactor Z X b) := by
  fin_cases b
  · exact isAncillaBlockDiag_one u r
  · exact hX
  · exact isAncillaBlockDiag_smul (-Complex.I) (isAncillaBlockDiag_mul hZ hX)
  · exact hZ

private theorem isAncillaBlockDiag_prefixGenProd {m₀ u r : ℕ}
    {Z X : Fin m₀ → Matrix (QubitBasis (u + r)) (QubitBasis (u + r)) ℂ}
    (hZ : ∀ a, IsAncillaBlockDiag (Z a)) (hX : ∀ a, IsAncillaBlockDiag (X a))
    (p : Fin m₀ → Fin 4) :
    ∀ (k : ℕ) (hk : k ≤ m₀), IsAncillaBlockDiag (prefixGenProd Z X p k hk)
  | 0, _ => isAncillaBlockDiag_one u r
  | k + 1, hk =>
      isAncillaBlockDiag_mul
        (isAncillaBlockDiag_prefixGenProd hZ hX p k (Nat.le_of_succ_le hk))
        (isAncillaBlockDiag_genFactor (hZ ⟨k, hk⟩) (hX ⟨k, hk⟩) (p ⟨k, hk⟩))

private theorem sliceBlock_genFactor {u r : ℕ} (x₂ : QubitBasis r)
    {Z X : Matrix (QubitBasis (u + r)) (QubitBasis (u + r)) ℂ}
    (hZ : IsAncillaBlockDiag Z) (b : Fin 4) :
    sliceBlock x₂ (genFactor Z X b) =
      genFactor (sliceBlock x₂ Z) (sliceBlock x₂ X) b := by
  fin_cases b
  · exact sliceBlock_one x₂
  · rfl
  · change sliceBlock x₂ ((-Complex.I) • (Z * X)) =
      (-Complex.I) • (sliceBlock x₂ Z * sliceBlock x₂ X)
    rw [sliceBlock_smul, sliceBlock_mul_of_left x₂ hZ]
  · rfl

private theorem sliceBlock_prefixGenProd {m₀ u r : ℕ} (x₂ : QubitBasis r)
    {Z X : Fin m₀ → Matrix (QubitBasis (u + r)) (QubitBasis (u + r)) ℂ}
    (hZ : ∀ a, IsAncillaBlockDiag (Z a)) (hX : ∀ a, IsAncillaBlockDiag (X a))
    (p : Fin m₀ → Fin 4) :
    ∀ (k : ℕ) (hk : k ≤ m₀),
      sliceBlock x₂ (prefixGenProd Z X p k hk) =
        prefixGenProd (fun a => sliceBlock x₂ (Z a)) (fun a => sliceBlock x₂ (X a)) p k hk
  | 0, _ => sliceBlock_one x₂
  | k + 1, hk => by
      simp only [prefixGenProd]
      rw [sliceBlock_mul_of_left x₂
          (isAncillaBlockDiag_prefixGenProd hZ hX p k (Nat.le_of_succ_le hk)),
        sliceBlock_prefixGenProd x₂ hZ hX p k (Nat.le_of_succ_le hk),
        sliceBlock_genFactor x₂ (hZ ⟨k, hk⟩)]

private theorem sympForm_fstPauli_of_sndX_zero {u r : ℕ}
    {q₁ q₂ : Fin (u + r) → Fin 4}
    (h₁ : pauliXVec (sndPauli q₁) = 0) (h₂ : pauliXVec (sndPauli q₂) = 0) :
    sympForm (fstPauli q₁) (fstPauli q₂) = sympForm q₁ q₂ := by
  rw [sympForm_eq_sum_pauliXZ, sympForm_eq_sum_pauliXZ]
  conv_rhs => rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  have hsnd0 : (∑ j : Fin r,
      (pauliXVec q₁ (finSumFinEquiv (Sum.inr j)) * pauliZVec q₂ (finSumFinEquiv (Sum.inr j)) +
       pauliZVec q₁ (finSumFinEquiv (Sum.inr j)) * pauliXVec q₂ (finSumFinEquiv (Sum.inr j)))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hx1 : pauliXVec q₁ (finSumFinEquiv (Sum.inr j)) = 0 := congr_fun h₁ j
    have hx2 : pauliXVec q₂ (finSumFinEquiv (Sum.inr j)) = 0 := congr_fun h₂ j
    rw [hx1, hx2]
    ring
  rw [hsnd0, add_zero]
  rfl

/-- Canonical computational-basis `|0^N⟩⟨0^N|` witness inside `OneSandwichDiagStates N A`. -/
def defaultOneSandwichState (N A : ℕ) : DensityMatrix (QubitBasis N) :=
  densityOfPureAncilla N A (sum_norm_sq_allZeroVec (N + A))

theorem defaultOneSandwichState_mem (N A : ℕ) :
    defaultOneSandwichState N A ∈ OneSandwichDiagStates N A := by
  refine ⟨allZeroVec (N + A), 1, 1, ?_, isDiagonalUnitary_one (N + A),
    isCliffordUnitary_one (N + A), ?_⟩
  · refine ⟨1, isCliffordUnitary_one (N + A), ?_⟩
    funext x
    simp [allZeroVec, Matrix.one_apply]
  · simp [defaultOneSandwichState, densityOfPureAncilla]

/-- Construct a `DensityMatrix (QubitBasis N)` belonging to `OneSandwichDiagStates N A` from a
triple `(S, Φ, C)`. -/
def mkOneSandwichState (N A : ℕ)
    (S : QubitBasis (N + A) → ℂ) (hS : IsStabilizerVec (N + A) S)
    (Φ C : Matrix (QubitBasis (N + A)) (QubitBasis (N + A)) ℂ)
    (hΦ : IsDiagonalUnitary (N + A) Φ) (hC : IsCliffordUnitary (N + A) C) :
    DensityMatrix (QubitBasis N) :=
  densityOfPureAncilla N A (Ψ := (C * Φ) *ᵥ S) (by
    have hU : C * Φ ∈ Matrix.unitaryGroup (QubitBasis (N + A)) ℂ :=
      Submonoid.mul_mem _ hC.1 (isDiagonalUnitary_mem_unitaryGroup hΦ)
    rw [sum_norm_sq_unitary_mulVec hU, isStabilizerVec_norm_sq hS])

theorem mkOneSandwichState_mem (N A : ℕ)
    (S : QubitBasis (N + A) → ℂ) (hS : IsStabilizerVec (N + A) S)
    (Φ C : Matrix (QubitBasis (N + A)) (QubitBasis (N + A)) ℂ)
    (hΦ : IsDiagonalUnitary (N + A) Φ) (hC : IsCliffordUnitary (N + A) C) :
    mkOneSandwichState N A S hS Φ C hΦ hC ∈ OneSandwichDiagStates N A := by
  refine ⟨S, Φ, C, hS, hΦ, hC, ?_⟩
  dsimp [mkOneSandwichState, densityOfPureAncilla]
  rw [mul_pureProjMat_conjTranspose]

private theorem trace_pureProjMat_blockDiag {u r : ℕ}
    (Ψ : QubitBasis (u + r) → ℂ)
    {Op : Matrix (QubitBasis (u + r)) (QubitBasis (u + r)) ℂ}
    (hOp : IsAncillaBlockDiag Op) :
    (pureProjMat Ψ * Op).trace =
      ∑ x₂ : QubitBasis r,
        (pureProjMat (fun x₁ : QubitBasis u => Ψ (splitBasis u r (x₁, x₂))) *
          sliceBlock x₂ Op).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureProjMat_apply,
    sliceBlock, Matrix.of_apply]
  rw [← (splitBasis u r).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [← (splitBasis u r).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single x₂]
  · intro y₂ _ hy₂
    refine Finset.sum_eq_zero fun y₁ _ => ?_
    rw [hOp y₁ x₁ y₂ x₂ hy₂, mul_zero]
  · intro h; exact (h (Finset.mem_univ x₂)).elim

/-- **Exact Convex-Hull Ancilla-Saturation Theorem (`Part 1` of Claim 1)**:
For every `m₀ ≥ 1`, every discarded-ancilla count `A ∈ ℕ`, and every
`ρ ∈ OneSandwichDiagStates m₀ A`, there exist `A₀ ≤ m₀` and a finite convex combination of states
`σ_j ∈ OneSandwichDiagStates m₀ A₀` whose density matrix equals `ρ.mat`. -/
theorem oneSandwichDiag_convex_saturation (m₀ : ℕ) (_hm₀ : 0 < m₀)
    (A : ℕ) (ρ : DensityMatrix (QubitBasis m₀))
    (hρ : ρ ∈ OneSandwichDiagStates m₀ A) :
    ∃ A₀ ≤ m₀, ∃ (k : ℕ) (w : Fin k → ℝ) (σ : Fin k → DensityMatrix (QubitBasis m₀)),
      (∀ j : Fin k, 0 ≤ w j) ∧
      (∑ j : Fin k, w j = 1) ∧
      (∀ j : Fin k, σ j ∈ OneSandwichDiagStates m₀ A₀) ∧
      ρ.mat = ∑ j : Fin k, (w j : ℂ) • (σ j).mat := by
  classical
  rcases hρ with ⟨S₀, Φ, C₁, hS₀, hΦ, hC₁, hρ_mat⟩
  have hC₁' : IsCliffordUnitary (m₀ + A) C₁ᴴ := isCliffordUnitary_conjTranspose hC₁
  let zSys : Fin m₀ → Fin (m₀ + A) → Fin 4 :=
    fun a => singleSitePauli (m₀ + A) ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.le_add_right m₀ A)⟩ 3
  let xSys : Fin m₀ → Fin (m₀ + A) → Fin 4 :=
    fun a => singleSitePauli (m₀ + A) ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.le_add_right m₀ A)⟩ 1
  let sM₀ : Fin m₀ → Bool := fun a => (hC₁'.2 (zSys a)).choose
  let pM₀ : Fin m₀ → Fin (m₀ + A) → Fin 4 := fun a => (hC₁'.2 (zSys a)).choose_spec.choose
  have hpM₀ : ∀ a : Fin m₀,
      C₁ᴴ * pauliString (zSys a) * (C₁ᴴ)ᴴ =
        (if sM₀ a then (-1 : ℂ) else 1) • pauliString (pM₀ a) :=
    fun a => (hC₁'.2 (zSys a)).choose_spec.choose_spec
  let sH₀ : Fin m₀ → Bool := fun a => (hC₁'.2 (xSys a)).choose
  let pH₀ : Fin m₀ → Fin (m₀ + A) → Fin 4 := fun a => (hC₁'.2 (xSys a)).choose_spec.choose
  have hpH₀ : ∀ a : Fin m₀,
      C₁ᴴ * pauliString (xSys a) * (C₁ᴴ)ᴴ =
        (if sH₀ a then (-1 : ℂ) else 1) • pauliString (pH₀ a) :=
    fun a => (hC₁'.2 (xSys a)).choose_spec.choose_spec
  have hMM₀ : ∀ a b : Fin m₀, sympForm (pM₀ a) (pM₀ b) = 0 := by
    intro a b
    rw [clifford_conj_sympForm hC₁'.1 (hpM₀ a) (hpM₀ b)]
    dsimp [zSys]
    rw [sympForm_singleSitePauli_three_left, pauliXVec_singleSitePauli_three, Pi.zero_apply]
  have hHH₀ : ∀ a b : Fin m₀, sympForm (pH₀ a) (pH₀ b) = 0 := by
    intro a b
    rw [clifford_conj_sympForm hC₁'.1 (hpH₀ a) (hpH₀ b)]
    dsimp [xSys]
    rw [sympForm_singleSitePauli_one_left, pauliZVec_singleSitePauli_one, Pi.zero_apply]
  have hMH₀ : ∀ a b : Fin m₀, sympForm (pM₀ a) (pH₀ b) = if a = b then 1 else 0 := by
    intro a b
    rw [clifford_conj_sympForm hC₁'.1 (hpM₀ a) (hpH₀ b)]
    dsimp [zSys, xSys]
    rw [sympForm_singleSitePauli_three_left, pauliXVec_singleSitePauli_one]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.le_add_right m₀ A)⟩ : Fin (m₀ + A)) ≠
          ⟨b.1, Nat.lt_of_lt_of_le b.2 (Nat.le_add_right m₀ A)⟩ :=
        fun h => hab (Fin.ext (by simpa using congr_arg Fin.val h))
      simp [hab, Pi.single_eq_of_ne hne]
  rcases observable_xspan_rank_and_align pM₀ pH₀ hMM₀ hHH₀ hMH₀ with
    ⟨A₀, hA₀_le, hu_le, L, hL_align⟩
  let W : Matrix (QubitBasis (m₀ + A)) (QubitBasis (m₀ + A)) ℂ := linearPermUnitary L
  have hW_clif : IsCliffordUnitary (m₀ + A) W := isCliffordUnitary_linearPermUnitary L
  have hWW' : W * Wᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hW_clif.1)
  have hW'W : Wᴴ * W = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hW_clif.1)
  let S_L : QubitBasis (m₀ + A) → ℂ := W *ᵥ S₀
  have hSL_stab : IsStabilizerVec (m₀ + A) S_L := isStabilizerVec_clifford_mulVec hW_clif hS₀
  let Φ_L : Matrix (QubitBasis (m₀ + A)) (QubitBasis (m₀ + A)) ℂ := W * Φ * Wᴴ
  have hΦL_diag : IsDiagonalUnitary (m₀ + A) Φ_L := isDiagonalUnitary_conj_linearPermUnitary L hΦ
  let U_L : Matrix (QubitBasis (m₀ + A)) (QubitBasis (m₀ + A)) ℂ := C₁ * Wᴴ
  have hUL_clif : IsCliffordUnitary (m₀ + A) U_L :=
    isCliffordUnitary_mul hC₁ (isCliffordUnitary_conjTranspose hW_clif)
  have hsandwich_L : (C₁ * Φ) * pureProjMat S₀ * (C₁ * Φ)ᴴ =
      (U_L * Φ_L) * pureProjMat S_L * (U_L * Φ_L)ᴴ := by
    have hvec : (U_L * Φ_L) *ᵥ S_L = (C₁ * Φ) *ᵥ S₀ := by
      dsimp [U_L, Φ_L, S_L]
      rw [Matrix.mulVec_mulVec]
      congr 1
      calc C₁ * Wᴴ * (W * Φ * Wᴴ) * W
          = C₁ * (Wᴴ * W) * Φ * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
        _ = C₁ * Φ := by rw [hW'W, Matrix.mul_one, Matrix.mul_one]
    rw [mul_pureProjMat_conjTranspose, mul_pureProjMat_conjTranspose, hvec]
  -- Reindex `m₀ + A` to `u + r` (`u := m₀ + A₀`, `r := (m₀ + A) - u`)
  let u := m₀ + A₀
  let r := (m₀ + A) - u
  have hm_u : m₀ ≤ u := Nat.le_add_right m₀ A₀
  have hM : m₀ + A = u + r := by omega
  let S' : QubitBasis (u + r) → ℂ := S_L ∘ (qCast hM).symm
  have hS' : IsStabilizerVec (u + r) S' := isStabilizerVec_qCast hM hSL_stab
  let Φ' : Matrix (QubitBasis (u + r)) (QubitBasis (u + r)) ℂ :=
    Matrix.reindex (qCast hM) (qCast hM) Φ_L
  have hΦ' : IsDiagonalUnitary (u + r) Φ' := isDiagonalUnitary_qCast hM hΦL_diag
  let U' : Matrix (QubitBasis (u + r)) (QubitBasis (u + r)) ℂ :=
    Matrix.reindex (qCast hM) (qCast hM) U_L
  have hU' : IsCliffordUnitary (u + r) U' := isCliffordUnitary_qCast hM hUL_clif
  have hU'_clif' : IsCliffordUnitary (u + r) U'ᴴ := isCliffordUnitary_conjTranspose hU'
  have hU'U_1 : U'ᴴ * U' = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU'.1)
  have hUU'_1 : U' * U'ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU'.1)
  -- Define `(u + r)`-qubit observable map `Op p := U'ᴴ * pauliString (embedSysPauli m₀ (u + r) p) * U'`
  let Op : (Fin m₀ → Fin 4) → Matrix (QubitBasis (u + r)) (QubitBasis (u + r)) ℂ :=
    fun p => U'ᴴ * pauliString (embedSysPauli m₀ (u + r) p) * U'
  have hpad_reindex : ∀ p : Fin m₀ → Fin 4,
      Matrix.reindex (qCast hM) (qCast hM) (pauliString (padPauli m₀ A p)) =
        pauliString (embedSysPauli m₀ (u + r) p) := by
    intro p
    rw [pauliString_qCast hM]
    congr 1
  let zUR : Fin m₀ → Fin (u + r) → Fin 4 :=
    fun a => singleSitePauli (u + r) ⟨a.1, Nat.lt_of_lt_of_le a.2 (by omega)⟩ 3
  let xUR : Fin m₀ → Fin (u + r) → Fin 4 :=
    fun a => singleSitePauli (u + r) ⟨a.1, Nat.lt_of_lt_of_le a.2 (by omega)⟩ 1
  let OpZ : Fin m₀ → Matrix (QubitBasis (u + r)) (QubitBasis (u + r)) ℂ :=
    fun a => U'ᴴ * pauliString (zUR a) * U'
  let OpX : Fin m₀ → Matrix (QubitBasis (u + r)) (QubitBasis (u + r)) ℂ :=
    fun a => U'ᴴ * pauliString (xUR a) * U'
  have hOp_eq_prod : ∀ p : Fin m₀ → Fin 4,
      Op p = prefixGenProd OpZ OpX p m₀ le_rfl := by
    intro p
    dsimp [Op]
    rw [pauliString_embedSysPauli_eq_prefixGenProd (by omega : m₀ ≤ u + r) p]
    have hconj := conj_prefixGenProd (U := U'ᴴ)
      (by simpa using hU'U_1) (by simpa using hUU'_1)
      (fun a => pauliString (zUR a)) (fun a => pauliString (xUR a)) p m₀ le_rfl
    simpa [OpZ, OpX] using hconj
  -- Show `OpZ a` and `OpX a` are signed Paulis with zero `X`-projection on the last `r` wires
  have hOpZ_pauli : ∀ a : Fin m₀,
      ∃ (s : Bool) (q : Fin (u + r) → Fin 4),
        OpZ a = (if s then (-1 : ℂ) else 1) • pauliString q ∧
        pauliXVec (sndPauli q) = 0 := by
    intro a
    rcases linearPermUnitary_conj_pauliString L (pM₀ a) with ⟨sL, hsL⟩
    let rM : Fin (m₀ + A) → Fin 4 :=
      fun i => sympPairToPauli (L (pauliXVec (pM₀ a)) i, dualInvZMod2 L (pauliZVec (pM₀ a)) i)
    have hUL_conj : U_Lᴴ * pauliString (zSys a) * U_L =
        (if xor (sM₀ a) sL then (-1 : ℂ) else 1) • pauliString rM := by
      have h1 : U_Lᴴ * pauliString (zSys a) * U_L =
          W * (C₁ᴴ * pauliString (zSys a) * (C₁ᴴ)ᴴ) * Wᴴ := by
        dsimp [U_L]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [h1, hpM₀ a, Matrix.mul_smul, Matrix.smul_mul, hsL, smul_smul]
      congr 1
      cases sM₀ a <;> cases sL <;> norm_num
    let q : Fin (u + r) → Fin 4 := rM ∘ (finCongr hM).symm
    refine ⟨xor (sM₀ a) sL, q, ?_, ?_⟩
    · have hz_eq : pauliString (zUR a) =
          Matrix.reindex (qCast hM) (qCast hM) (pauliString (zSys a)) :=
        reindex_qCast_singleSitePauli hM _ _ 3
      have hre : OpZ a =
          Matrix.reindex (qCast hM) (qCast hM) (U_Lᴴ * pauliString (zSys a) * U_L) := by
        dsimp only [OpZ]
        rw [hz_eq]
        exact reindex_qCast_conj hM U_L (pauliString (zSys a))
      rw [hre, hUL_conj]
      have hsmul : Matrix.reindex (qCast hM) (qCast hM)
          ((if xor (sM₀ a) sL then (-1 : ℂ) else 1) • pauliString rM) =
          (if xor (sM₀ a) sL then (-1 : ℂ) else 1) •
            Matrix.reindex (qCast hM) (qCast hM) (pauliString rM) := by
        ext x y; rfl
      rw [hsmul, pauliString_qCast hM]
    · funext j
      dsimp [pauliXVec, sndPauli, q, rM, finCongr, finSumFinEquiv]
      rw [sympPairToPauli_right_inv]
      exact (hL_align a ⟨u + j.1, by omega⟩ (by dsimp only; omega)).1
  have hOpX_pauli : ∀ a : Fin m₀,
      ∃ (s : Bool) (q : Fin (u + r) → Fin 4),
        OpX a = (if s then (-1 : ℂ) else 1) • pauliString q ∧
        pauliXVec (sndPauli q) = 0 := by
    intro a
    rcases linearPermUnitary_conj_pauliString L (pH₀ a) with ⟨sL, hsL⟩
    let rH : Fin (m₀ + A) → Fin 4 :=
      fun i => sympPairToPauli (L (pauliXVec (pH₀ a)) i, dualInvZMod2 L (pauliZVec (pH₀ a)) i)
    have hUL_conj : U_Lᴴ * pauliString (xSys a) * U_L =
        (if xor (sH₀ a) sL then (-1 : ℂ) else 1) • pauliString rH := by
      have h1 : U_Lᴴ * pauliString (xSys a) * U_L =
          W * (C₁ᴴ * pauliString (xSys a) * (C₁ᴴ)ᴴ) * Wᴴ := by
        dsimp [U_L]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [h1, hpH₀ a, Matrix.mul_smul, Matrix.smul_mul, hsL, smul_smul]
      congr 1
      cases sH₀ a <;> cases sL <;> norm_num
    let q : Fin (u + r) → Fin 4 := rH ∘ (finCongr hM).symm
    refine ⟨xor (sH₀ a) sL, q, ?_, ?_⟩
    · have hx_eq : pauliString (xUR a) =
          Matrix.reindex (qCast hM) (qCast hM) (pauliString (xSys a)) :=
        reindex_qCast_singleSitePauli hM _ _ 1
      have hre : OpX a =
          Matrix.reindex (qCast hM) (qCast hM) (U_Lᴴ * pauliString (xSys a) * U_L) := by
        dsimp only [OpX]
        rw [hx_eq]
        exact reindex_qCast_conj hM U_L (pauliString (xSys a))
      rw [hre, hUL_conj]
      have hsmul : Matrix.reindex (qCast hM) (qCast hM)
          ((if xor (sH₀ a) sL then (-1 : ℂ) else 1) • pauliString rH) =
          (if xor (sH₀ a) sL then (-1 : ℂ) else 1) •
            Matrix.reindex (qCast hM) (qCast hM) (pauliString rH) := by
        ext x y; rfl
      rw [hsmul, pauliString_qCast hM]
    · funext j
      dsimp [pauliXVec, sndPauli, q, rH, finCongr, finSumFinEquiv]
      rw [sympPairToPauli_right_inv]
      exact (hL_align a ⟨u + j.1, by omega⟩ (by dsimp only; omega)).2
  let sZ : Fin m₀ → Bool := fun a => (hOpZ_pauli a).choose
  let qZ : Fin m₀ → Fin (u + r) → Fin 4 := fun a => (hOpZ_pauli a).choose_spec.choose
  have hqZ_eq : ∀ a : Fin m₀, OpZ a = (if sZ a then (-1 : ℂ) else 1) • pauliString (qZ a) :=
    fun a => (hOpZ_pauli a).choose_spec.choose_spec.1
  have hqZ_snd0 : ∀ a : Fin m₀, pauliXVec (sndPauli (qZ a)) = 0 :=
    fun a => (hOpZ_pauli a).choose_spec.choose_spec.2
  let sX : Fin m₀ → Bool := fun a => (hOpX_pauli a).choose
  let qX : Fin m₀ → Fin (u + r) → Fin 4 := fun a => (hOpX_pauli a).choose_spec.choose
  have hqX_eq : ∀ a : Fin m₀, OpX a = (if sX a then (-1 : ℂ) else 1) • pauliString (qX a) :=
    fun a => (hOpX_pauli a).choose_spec.choose_spec.1
  have hqX_snd0 : ∀ a : Fin m₀, pauliXVec (sndPauli (qX a)) = 0 :=
    fun a => (hOpX_pauli a).choose_spec.choose_spec.2
  have hOpZ_diag : ∀ a : Fin m₀, IsAncillaBlockDiag (OpZ a) := fun a => by
    rw [hqZ_eq a]; exact isAncillaBlockDiag_signed_pauliString (sZ a) (hqZ_snd0 a)
  have hOpX_diag : ∀ a : Fin m₀, IsAncillaBlockDiag (OpX a) := fun a => by
    rw [hqX_eq a]; exact isAncillaBlockDiag_signed_pauliString (sX a) (hqX_snd0 a)
  have hOp_diag : ∀ p : Fin m₀ → Fin 4, IsAncillaBlockDiag (Op p) := fun p => by
    rw [hOp_eq_prod p]
    exact isAncillaBlockDiag_prefixGenProd hOpZ_diag hOpX_diag p m₀ le_rfl
  -- Symplectic Darboux relations on `fstPauli (qZ a)` and `fstPauli (qX a)`
  have hfst_ZZ : ∀ a b : Fin m₀, sympForm (fstPauli (qZ a)) (fstPauli (qZ b)) = 0 := by
    intro a b
    rw [sympForm_fstPauli_of_sndX_zero (hqZ_snd0 a) (hqZ_snd0 b)]
    have h1 : U'ᴴ * pauliString (zUR a) * (U'ᴴ)ᴴ =
        (if sZ a then (-1 : ℂ) else 1) • pauliString (qZ a) := by
      simpa [OpZ] using hqZ_eq a
    have h2 : U'ᴴ * pauliString (zUR b) * (U'ᴴ)ᴴ =
        (if sZ b then (-1 : ℂ) else 1) • pauliString (qZ b) := by
      simpa [OpZ] using hqZ_eq b
    rw [clifford_conj_sympForm hU'_clif'.1 h1 h2]
    dsimp [zUR]
    rw [sympForm_singleSitePauli_three_left, pauliXVec_singleSitePauli_three, Pi.zero_apply]
  have hfst_XX : ∀ a b : Fin m₀, sympForm (fstPauli (qX a)) (fstPauli (qX b)) = 0 := by
    intro a b
    rw [sympForm_fstPauli_of_sndX_zero (hqX_snd0 a) (hqX_snd0 b)]
    have h1 : U'ᴴ * pauliString (xUR a) * (U'ᴴ)ᴴ =
        (if sX a then (-1 : ℂ) else 1) • pauliString (qX a) := by
      simpa [OpX] using hqX_eq a
    have h2 : U'ᴴ * pauliString (xUR b) * (U'ᴴ)ᴴ =
        (if sX b then (-1 : ℂ) else 1) • pauliString (qX b) := by
      simpa [OpX] using hqX_eq b
    rw [clifford_conj_sympForm hU'_clif'.1 h1 h2]
    dsimp [xUR]
    rw [sympForm_singleSitePauli_one_left, pauliZVec_singleSitePauli_one, Pi.zero_apply]
  have hfst_ZX : ∀ a b : Fin m₀,
      sympForm (fstPauli (qZ a)) (fstPauli (qX b)) = if a = b then 1 else 0 := by
    intro a b
    rw [sympForm_fstPauli_of_sndX_zero (hqZ_snd0 a) (hqX_snd0 b)]
    have h1 : U'ᴴ * pauliString (zUR a) * (U'ᴴ)ᴴ =
        (if sZ a then (-1 : ℂ) else 1) • pauliString (qZ a) := by
      simpa [OpZ] using hqZ_eq a
    have h2 : U'ᴴ * pauliString (xUR b) * (U'ᴴ)ᴴ =
        (if sX b then (-1 : ℂ) else 1) • pauliString (qX b) := by
      simpa [OpX] using hqX_eq b
    rw [clifford_conj_sympForm hU'_clif'.1 h1 h2]
    dsimp [zUR, xUR]
    rw [sympForm_singleSitePauli_three_left, pauliXVec_singleSitePauli_one]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (⟨a.1, Nat.lt_of_lt_of_le a.2 (by omega)⟩ : Fin (u + r)) ≠
          ⟨b.1, Nat.lt_of_lt_of_le b.2 (by omega)⟩ :=
        fun h => hab (Fin.ext (by simpa using congr_arg Fin.val h))
      simp [hab, Pi.single_eq_of_ne hne]
  -- For each `x₂ : QubitBasis r`, align `sliceBlock x₂ (Op p)` via `darboux_pairs_to_clifford`
  have hslice_clifford : ∀ x₂ : QubitBasis r,
      ∃ C_u : Matrix (QubitBasis u) (QubitBasis u) ℂ,
        IsCliffordUnitary u C_u ∧
        ∀ p : Fin m₀ → Fin 4,
          C_uᴴ * pauliString (padPauli m₀ A₀ p) * C_u = sliceBlock x₂ (Op p) := by
    intro x₂
    have hz_sl : ∀ a : Fin m₀, ∃ sz : Bool,
        sliceBlock x₂ (OpZ a) = (if sz then (-1 : ℂ) else 1) • pauliString (fstPauli (qZ a)) := by
      intro a; rw [hqZ_eq a]
      exact sliceBlock_signed_pauliString_of_xvec_zero x₂ (sZ a) (hqZ_snd0 a)
    have hx_sl : ∀ a : Fin m₀, ∃ sx : Bool,
        sliceBlock x₂ (OpX a) = (if sx then (-1 : ℂ) else 1) • pauliString (fstPauli (qX a)) := by
      intro a; rw [hqX_eq a]
      exact sliceBlock_signed_pauliString_of_xvec_zero x₂ (sX a) (hqX_snd0 a)
    let sz_fn : Fin m₀ → Bool := fun a => (hz_sl a).choose
    let sx_fn : Fin m₀ → Bool := fun a => (hx_sl a).choose
    rcases darboux_pairs_to_clifford hm_u sz_fn sx_fn
        (fun a => fstPauli (qZ a)) (fun a => fstPauli (qX a))
        hfst_ZZ hfst_XX hfst_ZX with ⟨C_u, hCu, hCu_align⟩
    have hCu_CC : C_u * C_uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hCu.1)
    have hCu_C'C : C_uᴴ * C_u = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hCu.1)
    refine ⟨C_u, hCu, fun p => ?_⟩
    have hfwd : C_u * sliceBlock x₂ (Op p) * C_uᴴ = pauliString (padPauli m₀ A₀ p) := by
      rw [hOp_eq_prod p, sliceBlock_prefixGenProd x₂ hOpZ_diag hOpX_diag p m₀ le_rfl,
        conj_prefixGenProd hCu_CC hCu_C'C]
      have hpad_u : padPauli m₀ A₀ p = embedSysPauli m₀ u p := rfl
      rw [hpad_u, pauliString_embedSysPauli_eq_prefixGenProd hm_u p]
      have hZ_eq : (fun a : Fin m₀ => C_u * sliceBlock x₂ (OpZ a) * C_uᴴ) =
          fun a : Fin m₀ => pauliString (singleSitePauli u ⟨a.1, Nat.lt_of_lt_of_le a.2 hm_u⟩ 3) := by
        funext a; rw [(hz_sl a).choose_spec]; exact (hCu_align a).1
      have hX_eq : (fun a : Fin m₀ => C_u * sliceBlock x₂ (OpX a) * C_uᴴ) =
          fun a : Fin m₀ => pauliString (singleSitePauli u ⟨a.1, Nat.lt_of_lt_of_le a.2 hm_u⟩ 1) := by
        funext a; rw [(hx_sl a).choose_spec]; exact (hCu_align a).2
      rw [hZ_eq, hX_eq]
    rw [← hfwd]
    calc C_uᴴ * (C_u * sliceBlock x₂ (Op p) * C_uᴴ) * C_u
        = (C_uᴴ * C_u) * sliceBlock x₂ (Op p) * (C_uᴴ * C_u) := by simp only [Matrix.mul_assoc]
      _ = sliceBlock x₂ (Op p) := by rw [hCu_C'C, Matrix.one_mul, Matrix.mul_one]
  -- Extract diagonal phase function `θ'` of `Φ'` and slice weights `w_sl x₂`
  rcases hΦ' with ⟨θ', hΦ'_eq⟩
  let w_sl : QubitBasis r → ℝ :=
    fun x₂ => ∑ x₁ : QubitBasis u, ‖S' (splitBasis u r (x₁, x₂))‖ ^ 2
  have hw_nonneg : ∀ x₂ : QubitBasis r, 0 ≤ w_sl x₂ :=
    fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw_sum : (∑ x₂ : QubitBasis r, w_sl x₂) = 1 := by
    dsimp [w_sl]
    rw [Finset.sum_comm]
    have h1 := (splitBasis u r).sum_comp (fun z => ‖S' z‖ ^ 2)
    rw [Fintype.sum_prod_type] at h1
    exact h1.trans (isStabilizerVec_norm_sq hS')
  -- Build per-slice state `σ_sl x₂ ∈ OneSandwichDiagStates m₀ A₀` matching every Pauli expectation
  have hslice_state : ∀ x₂ : QubitBasis r,
      ∃ σ_x₂ : DensityMatrix (QubitBasis m₀),
        σ_x₂ ∈ OneSandwichDiagStates m₀ A₀ ∧
        ∀ p : Fin m₀ → Fin 4,
          (w_sl x₂ : ℂ) * (σ_x₂.mat * pauliString p).trace =
            (pureProjMat (fun x₁ : QubitBasis u => (Φ' *ᵥ S') (splitBasis u r (x₁, x₂))) *
              sliceBlock x₂ (Op p)).trace := by
    intro x₂
    by_cases hw_pos : 0 < w_sl x₂
    · rcases stabilizerVec_slice hS' x₂ hw_pos with ⟨γ, S_u, hSu, hS'_sl⟩
      rcases hslice_clifford x₂ with ⟨C_u, hCu, hCu_op⟩
      let Φ_u : Matrix (QubitBasis u) (QubitBasis u) ℂ :=
        Matrix.diagonal fun x₁ =>
          Complex.exp (((θ' (splitBasis u r (x₁, x₂)) + γ : ℝ) : ℂ) * Complex.I)
      have hΦu : IsDiagonalUnitary u Φ_u :=
        ⟨fun x₁ => θ' (splitBasis u r (x₁, x₂)) + γ, rfl⟩
      let σ_x₂ := mkOneSandwichState m₀ A₀ S_u hSu Φ_u C_u hΦu hCu
      refine ⟨σ_x₂, mkOneSandwichState_mem m₀ A₀ S_u hSu Φ_u C_u hΦu hCu, fun p => ?_⟩
      have hψ_sl : (fun x₁ : QubitBasis u => (Φ' *ᵥ S') (splitBasis u r (x₁, x₂))) =
          fun x₁ : QubitBasis u =>
            ((Real.sqrt (w_sl x₂) : ℝ) : ℂ) * (Φ_u *ᵥ S_u) x₁ := by
        funext x₁
        simp only [hΦ'_eq, Matrix.mulVec_diagonal, Φ_u, hS'_sl x₁]
        push_cast
        rw [add_mul, Complex.exp_add]
        ring
      have hproj_sl : pureProjMat (fun x₁ : QubitBasis u => (Φ' *ᵥ S') (splitBasis u r (x₁, x₂))) =
          (w_sl x₂ : ℂ) • (Φ_u * pureProjMat S_u * Φ_uᴴ) := by
        rw [hψ_sl, mul_pureProjMat_conjTranspose]
        ext x₁ y₁
        simp only [pureProjMat_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
          Complex.star_def, Complex.conj_ofReal]
        have hsq : ((Real.sqrt (w_sl x₂) : ℝ) : ℂ) * ((Real.sqrt (w_sl x₂) : ℝ) : ℂ) =
            (w_sl x₂ : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw_pos.le]
        calc ((Real.sqrt (w_sl x₂) : ℝ) : ℂ) * (Φ_u *ᵥ S_u) x₁ *
              (((Real.sqrt (w_sl x₂) : ℝ) : ℂ) * (starRingEnd ℂ) ((Φ_u *ᵥ S_u) y₁))
            = (((Real.sqrt (w_sl x₂) : ℝ) : ℂ) * ((Real.sqrt (w_sl x₂) : ℝ) : ℂ)) *
                ((Φ_u *ᵥ S_u) x₁ * (starRingEnd ℂ) ((Φ_u *ᵥ S_u) y₁)) := by ring
          _ = (w_sl x₂ : ℂ) * ((Φ_u *ᵥ S_u) x₁ * (starRingEnd ℂ) ((Φ_u *ᵥ S_u) y₁)) := by
                rw [hsq]
      rw [hproj_sl, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      dsimp [σ_x₂, mkOneSandwichState, densityOfPureAncilla]
      rw [trace_partialTraceAncillaMat_mul_pauliString, ← mul_pureProjMat_conjTranspose,
        ← hCu_op p]
      have hassoc : (C_u * Φ_u) * pureProjMat S_u * (C_u * Φ_u)ᴴ =
          C_u * (Φ_u * pureProjMat S_u * Φ_uᴴ) * C_uᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hassoc]
      calc ((C_u * (Φ_u * pureProjMat S_u * Φ_uᴴ) * C_uᴴ) *
              pauliString (padPauli m₀ A₀ p)).trace
          = (C_u * ((Φ_u * pureProjMat S_u * Φ_uᴴ) *
              (C_uᴴ * pauliString (padPauli m₀ A₀ p)))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (((Φ_u * pureProjMat S_u * Φ_uᴴ) *
              (C_uᴴ * pauliString (padPauli m₀ A₀ p))) * C_u).trace := Matrix.trace_mul_comm _ _
        _ = ((Φ_u * pureProjMat S_u * Φ_uᴴ) *
              (C_uᴴ * pauliString (padPauli m₀ A₀ p) * C_u)).trace := by
              simp only [Matrix.mul_assoc]
    · have hw0 : w_sl x₂ = 0 := le_antisymm (not_lt.mp hw_pos) (hw_nonneg x₂)
      refine ⟨defaultOneSandwichState m₀ A₀, defaultOneSandwichState_mem m₀ A₀, fun p => ?_⟩
      rw [hw0, Complex.ofReal_zero, zero_mul]
      have hS'_zero : ∀ x₁ : QubitBasis u, S' (splitBasis u r (x₁, x₂)) = 0 := by
        intro x₁
        have hsq0 : ‖S' (splitBasis u r (x₁, x₂))‖ ^ 2 = 0 :=
          le_antisymm
            ((Finset.single_le_sum (fun y₁ _ => sq_nonneg ‖S' (splitBasis u r (y₁, x₂))‖)
              (Finset.mem_univ x₁)).trans hw0.le)
            (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hψ0 : (fun x₁ : QubitBasis u => (Φ' *ᵥ S') (splitBasis u r (x₁, x₂))) = 0 := by
        funext x₁
        simp [hΦ'_eq, Matrix.mulVec_diagonal, hS'_zero x₁]
      have hproj0 : pureProjMat (0 : QubitBasis u → ℂ) = 0 := by
        ext x₁ y₁; simp [pureProjMat_apply]
      rw [hψ0, hproj0, Matrix.zero_mul, Matrix.trace_zero]
  -- Reindex `QubitBasis r` onto `Fin (2 ^ r)` and conclude by Pauli completeness
  let e_fin : Fin (2 ^ r) ≃ QubitBasis r :=
    (Fintype.equivFinOfCardEq (card_qubitBasis r)).symm
  let w_out : Fin (2 ^ r) → ℝ := fun j => w_sl (e_fin j)
  let σ_out : Fin (2 ^ r) → DensityMatrix (QubitBasis m₀) :=
    fun j => (hslice_state (e_fin j)).choose
  refine ⟨A₀, hA₀_le, 2 ^ r, w_out, σ_out,
    fun j => hw_nonneg (e_fin j),
    by dsimp [w_out]; rw [e_fin.sum_comp]; exact hw_sum,
    fun j => (hslice_state (e_fin j)).choose_spec.1, ?_⟩
  refine eq_of_trace_mul_pauliString_eq fun p => ?_
  rw [hρ_mat, trace_partialTraceAncillaMat_mul_pauliString, hsandwich_L,
    trace_qCast_sandwich hM S_L Φ_L U_L (pauliString (padPauli m₀ A p))]
  change ((Φ' * pureProjMat S' * Φ'ᴴ) *
      (U'ᴴ * Matrix.reindex (qCast hM) (qCast hM) (pauliString (padPauli m₀ A p)) * U')).trace = _
  rw [hpad_reindex p, mul_pureProjMat_conjTranspose]
  change (pureProjMat (Φ' *ᵥ S') * Op p).trace = _
  rw [trace_pureProjMat_blockDiag (Φ' *ᵥ S') (hOp_diag p)]
  rw [Matrix.sum_mul, Matrix.trace_sum, ← e_fin.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  exact ((hslice_state (e_fin j)).choose_spec.2 p).symm

/-! ## 4. Universal Hermitian Hamiltonian / Observable Extremal Saturation -/

private theorem abs_trace_re_le_entry_norm_sum {m₀ A : ℕ}
    {ρ : DensityMatrix (QubitBasis m₀)} (hρ : ρ ∈ OneSandwichDiagStates m₀ A)
    (H : Matrix (QubitBasis m₀) (QubitBasis m₀) ℂ) :
    |(ρ.mat * H).trace.re| ≤
      ∑ x : QubitBasis m₀, ∑ y : QubitBasis m₀, ‖H y x‖ := by
  rcases hρ with ⟨S₀, Φ, C₁, hS₀, hΦ, hC₁, hρ_mat⟩
  let Ψ : QubitBasis (m₀ + A) → ℂ := (C₁ * Φ) *ᵥ S₀
  have hΨ_norm : (∑ z : QubitBasis (m₀ + A), ‖Ψ z‖ ^ 2) = 1 := by
    have hU : C₁ * Φ ∈ Matrix.unitaryGroup (QubitBasis (m₀ + A)) ℂ :=
      Submonoid.mul_mem _ hC₁.1 (isDiagonalUnitary_mem_unitaryGroup hΦ)
    rw [sum_norm_sq_unitary_mulVec hU, isStabilizerVec_norm_sq hS₀]
  have hmat_Ψ : ρ.mat = partialTraceAncillaMat m₀ A (pureProjMat Ψ) := by
    rw [hρ_mat, mul_pureProjMat_conjTranspose]
  have hslice_le : ∀ x : QubitBasis m₀,
      (∑ a : QubitBasis A, ‖Ψ (splitBasis m₀ A (x, a))‖ ^ 2) ≤ 1 := by
    intro x
    have h1 : (∑ y : QubitBasis m₀, ∑ a : QubitBasis A, ‖Ψ (splitBasis m₀ A (y, a))‖ ^ 2) = 1 := by
      have hc := (splitBasis m₀ A).sum_comp (fun z => ‖Ψ z‖ ^ 2)
      rw [Fintype.sum_prod_type] at hc
      exact hc.trans hΨ_norm
    rw [← h1]
    exact Finset.single_le_sum
      (f := fun y : QubitBasis m₀ => ∑ a : QubitBasis A, ‖Ψ (splitBasis m₀ A (y, a))‖ ^ 2)
      (fun y _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  have hentry_le : ∀ x y : QubitBasis m₀, ‖ρ.mat x y‖ ≤ 1 := by
    intro x y
    rw [hmat_Ψ]
    unfold partialTraceAncillaMat
    simp only [partialTraceRight_apply, Matrix.submatrix_apply, pureProjMat_apply]
    calc ‖∑ a : QubitBasis A,
            Ψ (splitBasis m₀ A (x, a)) * star (Ψ (splitBasis m₀ A (y, a)))‖
        ≤ ∑ a : QubitBasis A,
            ‖Ψ (splitBasis m₀ A (x, a)) * star (Ψ (splitBasis m₀ A (y, a)))‖ := norm_sum_le _ _
      _ ≤ ∑ a : QubitBasis A,
            (‖Ψ (splitBasis m₀ A (x, a))‖ ^ 2 + ‖Ψ (splitBasis m₀ A (y, a))‖ ^ 2) / 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [norm_mul, norm_star]
          nlinarith [sq_nonneg (‖Ψ (splitBasis m₀ A (x, a))‖ - ‖Ψ (splitBasis m₀ A (y, a))‖)]
      _ = ((∑ a : QubitBasis A, ‖Ψ (splitBasis m₀ A (x, a))‖ ^ 2) +
           (∑ a : QubitBasis A, ‖Ψ (splitBasis m₀ A (y, a))‖ ^ 2)) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ (1 + 1) / 2 := by linarith [hslice_le x, hslice_le y]
      _ = 1 := by norm_num
  calc |(ρ.mat * H).trace.re|
      ≤ ‖(ρ.mat * H).trace‖ := Complex.abs_re_le_norm _
    _ = ‖∑ x : QubitBasis m₀, ∑ y : QubitBasis m₀, ρ.mat x y * H y x‖ := by
          rfl
    _ ≤ ∑ x : QubitBasis m₀, ‖∑ y : QubitBasis m₀, ρ.mat x y * H y x‖ := norm_sum_le _ _
    _ ≤ ∑ x : QubitBasis m₀, ∑ y : QubitBasis m₀, ‖ρ.mat x y * H y x‖ :=
          Finset.sum_le_sum fun x _ => norm_sum_le _ _
    _ ≤ ∑ x : QubitBasis m₀, ∑ y : QubitBasis m₀, ‖H y x‖ := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hentry_le x y)

/-- **Universal Hermitian Extremal Ancilla-Saturation Theorem (`Part 2` of Claim 1)**:
For every `m₀ ≥ 1` and every Hermitian Hamiltonian/observable `H` on `m₀` qubits, every
`ρ ∈ OneSandwichDiagStates m₀ A` (`A ∈ ℕ`) is bracketed below and above by expectation values in
`OneSandwichDiagStates m₀ A₀` at `A₀ ≤ m₀`, and both `sInf` and `sSup` across all `A ∈ ℕ` equal
their bounded-ancilla `A₀ ≤ m₀` values. -/
theorem hermitian_extremal_saturation (m₀ : ℕ) (hm₀ : 0 < m₀)
    (H : Matrix (QubitBasis m₀) (QubitBasis m₀) ℂ) (_hH : H.IsHermitian) :
    (∀ (A : ℕ), ∀ ρ ∈ OneSandwichDiagStates m₀ A,
      (∃ A₀ ≤ m₀, ∃ σ_min ∈ OneSandwichDiagStates m₀ A₀,
        (σ_min.mat * H).trace.re ≤ (ρ.mat * H).trace.re) ∧
      (∃ A₀ ≤ m₀, ∃ σ_max ∈ OneSandwichDiagStates m₀ A₀,
        (ρ.mat * H).trace.re ≤ (σ_max.mat * H).trace.re)) ∧
    sInf { x : ℝ | ∃ (A : ℕ), ∃ ρ ∈ OneSandwichDiagStates m₀ A,
        x = (ρ.mat * H).trace.re } =
      sInf { x : ℝ | ∃ A₀ ≤ m₀, ∃ ρ ∈ OneSandwichDiagStates m₀ A₀,
        x = (ρ.mat * H).trace.re } ∧
    sSup { x : ℝ | ∃ (A : ℕ), ∃ ρ ∈ OneSandwichDiagStates m₀ A,
        x = (ρ.mat * H).trace.re } =
      sSup { x : ℝ | ∃ A₀ ≤ m₀, ∃ ρ ∈ OneSandwichDiagStates m₀ A₀,
        x = (ρ.mat * H).trace.re } := by
  have hbracket : ∀ (A : ℕ), ∀ ρ ∈ OneSandwichDiagStates m₀ A,
      (∃ A₀ ≤ m₀, ∃ σ_min ∈ OneSandwichDiagStates m₀ A₀,
        (σ_min.mat * H).trace.re ≤ (ρ.mat * H).trace.re) ∧
      (∃ A₀ ≤ m₀, ∃ σ_max ∈ OneSandwichDiagStates m₀ A₀,
        (ρ.mat * H).trace.re ≤ (σ_max.mat * H).trace.re) := by
    intro A ρ hρ
    rcases oneSandwichDiag_convex_saturation m₀ hm₀ A ρ hρ with
      ⟨A₀, hA₀_le, k, w, σ, hw_nonneg, hw_sum, hσ_mem, hρ_eq⟩
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
      subst hk0'
      simp at hw_sum
    have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk_pos)
    let f : Fin k → ℝ := fun j => ((σ j).mat * H).trace.re
    have htr_conv : (ρ.mat * H).trace.re = ∑ j : Fin k, w j * f j := by
      rw [hρ_eq, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    constructor
    · rcases Finset.exists_min_image Finset.univ f huniv_ne with ⟨j_min, _, hj_min⟩
      refine ⟨A₀, hA₀_le, σ j_min, hσ_mem j_min, ?_⟩
      change f j_min ≤ (ρ.mat * H).trace.re
      rw [htr_conv]
      calc f j_min
          = (∑ j : Fin k, w j) * f j_min := by rw [hw_sum, one_mul]
        _ = ∑ j : Fin k, w j * f j_min := Finset.sum_mul _ _ _
        _ ≤ ∑ j : Fin k, w j * f j :=
              Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hj_min j hj) (hw_nonneg j)
    · rcases Finset.exists_max_image Finset.univ f huniv_ne with ⟨j_max, _, hj_max⟩
      refine ⟨A₀, hA₀_le, σ j_max, hσ_mem j_max, ?_⟩
      change (ρ.mat * H).trace.re ≤ f j_max
      rw [htr_conv]
      calc (∑ j : Fin k, w j * f j)
          ≤ ∑ j : Fin k, w j * f j_max :=
              Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hj_max j hj) (hw_nonneg j)
        _ = (∑ j : Fin k, w j) * f j_max := (Finset.sum_mul _ _ _).symm
        _ = f j_max := by rw [hw_sum, one_mul]
  let S_all : Set ℝ :=
    { x : ℝ | ∃ (A : ℕ), ∃ ρ ∈ OneSandwichDiagStates m₀ A, x = (ρ.mat * H).trace.re }
  let S_bdd : Set ℝ :=
    { x : ℝ | ∃ A₀ ≤ m₀, ∃ ρ ∈ OneSandwichDiagStates m₀ A₀, x = (ρ.mat * H).trace.re }
  have hsub : S_bdd ⊆ S_all := by
    rintro x ⟨A₀, _, ρ, hρ, rfl⟩
    exact ⟨A₀, ρ, hρ, rfl⟩
  have hne_bdd : S_bdd.Nonempty :=
    ⟨((defaultOneSandwichState m₀ 0).mat * H).trace.re,
      0, Nat.zero_le m₀, defaultOneSandwichState m₀ 0, defaultOneSandwichState_mem m₀ 0, rfl⟩
  have hne_all : S_all.Nonempty := hne_bdd.mono hsub
  let B : ℝ := ∑ x : QubitBasis m₀, ∑ y : QubitBasis m₀, ‖H y x‖
  have hBelow_all : BddBelow S_all := by
    refine ⟨-B, ?_⟩
    rintro x ⟨A, ρ, hρ, rfl⟩
    exact neg_le_of_abs_le (abs_trace_re_le_entry_norm_sum hρ H)
  have hAbove_all : BddAbove S_all := by
    refine ⟨B, ?_⟩
    rintro x ⟨A, ρ, hρ, rfl⟩
    exact le_of_abs_le (abs_trace_re_le_entry_norm_sum hρ H)
  have hBelow_bdd : BddBelow S_bdd := hBelow_all.mono hsub
  have hAbove_bdd : BddAbove S_bdd := hAbove_all.mono hsub
  refine ⟨hbracket, ?_, ?_⟩
  · refine le_antisymm (csInf_le_csInf hBelow_all hne_bdd hsub) ?_
    refine le_csInf hne_all ?_
    rintro x ⟨A, ρ, hρ, rfl⟩
    rcases (hbracket A ρ hρ).1 with ⟨A₀, hA₀, σ_min, hσ_min, hle⟩
    exact (csInf_le hBelow_bdd ⟨A₀, hA₀, σ_min, hσ_min, rfl⟩).trans hle
  · refine le_antisymm ?_ (csSup_le_csSup hAbove_all hne_bdd hsub)
    refine csSup_le hne_all ?_
    rintro x ⟨A, ρ, hρ, rfl⟩
    rcases (hbracket A ρ hρ).2 with ⟨A₀, hA₀, σ_max, hσ_max, hle⟩
    exact hle.trans (le_csSup hAbove_bdd ⟨A₀, hA₀, σ_max, hσ_max, rfl⟩)

end TruthMines.Results.UnboundedAncillaMagicHamiltonians
