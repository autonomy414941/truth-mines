/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.InformationTheory.Quantum.Stabilizer.PauliAlgebra

/-!
# Native Clifford closure and embedded one-qubit gates

Closure of the actual signed-Pauli normalizer under products and adjoints, stabilizer-vector normalization, symplectic invariance, and the embedded physical Hadamard and S gates.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.InformationTheory.Quantum

open Matrix
open scoped BigOperators ComplexOrder Kronecker
open TruthMines.Core
open TruthMines.Core.LinearAlgebra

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

private theorem hadamard_scale_sq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
  have hR : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  have hC := congr_arg Complex.ofReal hR
  push_cast at hC ⊢; exact hC

private theorem hadamard_conjTranspose : singleQubitHᴴ = singleQubitH := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [singleQubitH, Matrix.conjTranspose_apply]

theorem singleQubitH_mul_conjTranspose : singleQubitH * singleQubitHᴴ = 1 := by
  rw [hadamard_conjTranspose]
  set H₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 1; 1, -1]
  change (((1 / Real.sqrt 2 : ℝ) : ℂ) • H₀) * (((1 / Real.sqrt 2 : ℝ) : ℂ) • H₀) = 1
  rw [smul_mul_smul_comm, hadamard_scale_sq]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [H₀, Matrix.mul_apply, Fin.sum_univ_two]

theorem singleQubitS_mul_conjTranspose : singleQubitS * singleQubitSᴴ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [singleQubitS, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.I_mul_I]

theorem embedSingleH_conj_pauliString_explicit {M : ℕ} (q : Fin M) (p : Fin M → Fin 4) :
    embedSingleGate q singleQubitH * pauliString p * (embedSingleGate q singleQubitH)ᴴ =
      (if p q = 2 then (-1 : ℂ) else 1) •
        pauliString (Function.update p q
          (if p q = 0 then 0 else if p q = 1 then 3 else if p q = 2 then 2 else 1)) := by
  have h := embedSingleGate_conj_pauliString q singleQubitH p (decide (p q = 2))
    (if p q = 0 then 0 else if p q = 1 then 3 else if p q = 2 then 2 else 1) (by
      rw [hadamard_conjTranspose]
      set H₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 1; 1, -1]
      change (((1 / Real.sqrt 2 : ℝ) : ℂ) • H₀) * pauliMatrix (p q) *
          (((1 / Real.sqrt 2 : ℝ) : ℂ) • H₀) = _
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hadamard_scale_sq]
      generalize p q = b
      fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        norm_num [H₀, pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
  simpa using h

theorem embedSingleS_conj_pauliString_explicit {M : ℕ} (q : Fin M) (p : Fin M → Fin 4) :
    embedSingleGate q singleQubitS * pauliString p * (embedSingleGate q singleQubitS)ᴴ =
      (if p q = 2 then (-1 : ℂ) else 1) •
        pauliString (Function.update p q
          (if p q = 0 then 0 else if p q = 1 then 2 else if p q = 2 then 1 else 3)) := by
  have h := embedSingleGate_conj_pauliString q singleQubitS p (decide (p q = 2))
    (if p q = 0 then 0 else if p q = 1 then 2 else if p q = 2 then 1 else 3) (by
      generalize p q = b
      fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        norm_num [singleQubitS, pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.conjTranspose_apply, Complex.I_mul_I])
  simpa using h

theorem isCliffordUnitary_embedSingleH {M : ℕ} (q : Fin M) :
    IsCliffordUnitary M (embedSingleGate q singleQubitH) := by
  refine ⟨?_, fun p => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, embedSingleGate_conjTranspose,
      embedSingleGate_mul, singleQubitH_mul_conjTranspose, embedSingleGate_one]
  · refine ⟨decide (p q = 2), Function.update p q
      (if p q = 0 then 0 else if p q = 1 then 3 else if p q = 2 then 2 else 1), ?_⟩
    simpa using embedSingleH_conj_pauliString_explicit q p

theorem isCliffordUnitary_embedSingleS {M : ℕ} (q : Fin M) :
    IsCliffordUnitary M (embedSingleGate q singleQubitS) := by
  refine ⟨?_, fun p => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, embedSingleGate_conjTranspose,
      embedSingleGate_mul, singleQubitS_mul_conjTranspose, embedSingleGate_one]
  · refine ⟨decide (p q = 2), Function.update p q
      (if p q = 0 then 0 else if p q = 1 then 2 else if p q = 2 then 1 else 3), ?_⟩
    simpa using embedSingleS_conj_pauliString_explicit q p

end TruthMines.Core.InformationTheory.Quantum
