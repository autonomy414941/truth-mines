/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import TruthMines.Core.LinearAlgebra.PauliOperators
public import TruthMines.Core.LinearAlgebra.Unitary

/-!
# Multi-Pair Bell Basis, Rayleigh Kernel Bounds, and Teleportation Preimage Domination

Foundational quantum-teleportation and Hermitian operator bounds underlying the spectral
soundness analysis of distributed tensor-network parent Hamiltonians
(Bafna, Nguyen, and Zhang, *Gap Amplification for Local Hamiltonians with Combinatorial
Soundness*, FOCS 2026, `arXiv:2610.04952`, Section 8):

- Finite-dimensional complex Euclidean inner product `vecInner`, squared norm `vecNormSq`,
  Cauchy–Schwarz inequality `norm_vecInner_sq_le`, and the kernel-witness Rayleigh bound
  `rayleigh_le_one_sub_overlap_of_mem_ker` valid for every positive-semidefinite contraction
  `0 ≤ h ≤ 1` (covering both exact range projectors and Loewner-dominated parent terms);
- Canonical 2-qubit and `s`-pair Bell states `bellVec` and `multiBellVec` built directly from
  `TruthMines.Core.pauliMatrix`, with exact orthonormality, completeness, and multi-pair
  Bell-Parseval identity;
- Arbitrary non-uniform complex Bell-diagonal deformations `bellDiagLift`, their exact algebraic
  inverses, and the outgoing-EPR teleportation preimage domination theorem proving that every
  faulty Pauli branch weight is bounded above by the fault-free vacuum overlap.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder
open Matrix TruthMines.Core

namespace TruthMines.DistributedPEPSGapObstruction

noncomputable section

/-! ## Complex Euclidean vector inner product, Cauchy–Schwarz, and Rayleigh kernel bound -/

section VectorInner

variable {α : Type*} [Fintype α]

/-- Complex Euclidean inner product `⟨ψ, φ⟩ = ∑ x, conj(ψ x) * φ x`. -/
def vecInner (ψ φ : α → ℂ) : ℂ :=
  star ψ ⬝ᵥ φ

/-- Real squared Euclidean norm `‖ψ‖² = ∑ x, ‖ψ x‖²`. -/
def vecNormSq (ψ : α → ℂ) : ℝ :=
  ∑ x : α, ‖ψ x‖ ^ 2

theorem vecInner_apply (ψ φ : α → ℂ) :
    vecInner ψ φ = ∑ x : α, star (ψ x) * φ x := rfl

theorem vecNormSq_nonneg (ψ : α → ℂ) : 0 ≤ vecNormSq ψ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem vecInner_self_eq_vecNormSq (ψ : α → ℂ) :
    vecInner ψ ψ = ((vecNormSq ψ : ℝ) : ℂ) := by
  unfold vecInner vecNormSq dotProduct
  simp only [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simpa only [Pi.star_apply] using complex_star_mul_eq_norm_sq (ψ x)

theorem vecInner_self_re (ψ : α → ℂ) :
    (vecInner ψ ψ).re = vecNormSq ψ := by
  rw [vecInner_self_eq_vecNormSq, Complex.ofReal_re]

theorem vecInner_conj_symm (ψ φ : α → ℂ) :
    star (vecInner ψ φ) = vecInner φ ψ := by
  rw [vecInner_apply, vecInner_apply, star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_mul', star_star, mul_comm]

theorem vecInner_add_left (ψ₁ ψ₂ φ : α → ℂ) :
    vecInner (ψ₁ + ψ₂) φ = vecInner ψ₁ φ + vecInner ψ₂ φ := by
  simp [vecInner, star_add, add_dotProduct]

theorem vecInner_add_right (ψ φ₁ φ₂ : α → ℂ) :
    vecInner ψ (φ₁ + φ₂) = vecInner ψ φ₁ + vecInner ψ φ₂ := by
  simp [vecInner, dotProduct_add]

theorem vecInner_sub_left (ψ₁ ψ₂ φ : α → ℂ) :
    vecInner (ψ₁ - ψ₂) φ = vecInner ψ₁ φ - vecInner ψ₂ φ := by
  simp [vecInner, star_sub, sub_dotProduct]

theorem vecInner_sub_right (ψ φ₁ φ₂ : α → ℂ) :
    vecInner ψ (φ₁ - φ₂) = vecInner ψ φ₁ - vecInner ψ φ₂ := by
  simp [vecInner, dotProduct_sub]

theorem vecInner_smul_left (c : ℂ) (ψ φ : α → ℂ) :
    vecInner (c • ψ) φ = star c * vecInner ψ φ := by
  simp [vecInner, star_smul, smul_dotProduct, smul_eq_mul]

theorem vecInner_smul_right (c : ℂ) (ψ φ : α → ℂ) :
    vecInner ψ (c • φ) = c * vecInner ψ φ := by
  simp [vecInner, dotProduct_smul, smul_eq_mul]

theorem vecNormSq_eq_zero_iff (ψ : α → ℂ) :
    vecNormSq ψ = 0 ↔ ψ = 0 := by
  constructor
  · intro h
    ext x
    have hx : ‖ψ x‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h x (Finset.mem_univ x)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · rintro rfl
    simp [vecNormSq]

theorem vecNormSq_pos_iff (ψ : α → ℂ) :
    0 < vecNormSq ψ ↔ ψ ≠ 0 := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun h h0 => h.2 ((vecNormSq_eq_zero_iff ψ).mpr h0).symm,
    fun h => ⟨vecNormSq_nonneg ψ, fun h0 => h ((vecNormSq_eq_zero_iff ψ).mp h0.symm)⟩⟩

/-- Complex Cauchy–Schwarz inequality `‖⟨ψ, φ⟩‖² ≤ ‖ψ‖² · ‖φ‖²`. -/
theorem norm_vecInner_sq_le (ψ φ : α → ℂ) :
    ‖vecInner ψ φ‖ ^ 2 ≤ vecNormSq ψ * vecNormSq φ := by
  by_cases hψ : vecNormSq ψ = 0
  · have h0 : ψ = 0 := (vecNormSq_eq_zero_iff ψ).mp hψ
    subst h0
    simp [vecInner, vecNormSq]
  · have hψ_pos : 0 < vecNormSq ψ := lt_of_le_of_ne (vecNormSq_nonneg ψ) (Ne.symm hψ)
    let c : ℂ := vecInner ψ φ / ((vecNormSq ψ : ℝ) : ℂ)
    have hc_def : c = vecInner ψ φ / ((vecNormSq ψ : ℝ) : ℂ) := rfl
    have hexp : ((vecNormSq (φ - c • ψ) : ℝ) : ℂ) =
        ((vecNormSq φ : ℝ) : ℂ) -
          star (vecInner ψ φ) * vecInner ψ φ / ((vecNormSq ψ : ℝ) : ℂ) := by
      rw [← vecInner_self_eq_vecNormSq, vecInner_sub_left, vecInner_sub_right, vecInner_sub_right,
        vecInner_smul_left, vecInner_smul_right, vecInner_smul_left, vecInner_smul_right,
        vecInner_self_eq_vecNormSq, vecInner_self_eq_vecNormSq]
      have hnz : ((vecNormSq ψ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hψ
      have hsym : vecInner φ ψ = star (vecInner ψ φ) := (vecInner_conj_symm ψ φ).symm
      have hc_star : star c = star (vecInner ψ φ) / ((vecNormSq ψ : ℝ) : ℂ) := by
        rw [hc_def, star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      rw [hsym, hc_star, hc_def]
      field_simp [hnz]
      ring
    have hre : 0 ≤ vecNormSq φ - ‖vecInner ψ φ‖ ^ 2 / vecNormSq ψ := by
      have h1 : star (vecInner ψ φ) * vecInner ψ φ = ((‖vecInner ψ φ‖ ^ 2 : ℝ) : ℂ) :=
        complex_star_mul_eq_norm_sq _
      rw [h1, ← Complex.ofReal_div, ← Complex.ofReal_sub] at hexp
      have h2 : vecNormSq (φ - c • ψ) = vecNormSq φ - ‖vecInner ψ φ‖ ^ 2 / vecNormSq ψ :=
        Complex.ofReal_injective hexp
      have hdiff : 0 ≤ vecNormSq (φ - c • ψ) := vecNormSq_nonneg _
      linarith
    have hmul := mul_le_mul_of_nonneg_left hre (le_of_lt hψ_pos)
    have hcancel : vecNormSq ψ * (‖vecInner ψ φ‖ ^ 2 / vecNormSq ψ) = ‖vecInner ψ φ‖ ^ 2 :=
      mul_div_cancel₀ _ hψ
    nlinarith

theorem vecInner_mulVec_conjTranspose (A : Matrix α α ℂ) (ψ φ : α → ℂ) :
    vecInner (A *ᵥ ψ) φ = vecInner ψ (Aᴴ *ᵥ φ) := by
  unfold vecInner
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

/-- Any Hermitian idempotent projector `P` satisfies `0 ≤ P` and `0 ≤ 1 - P`. -/
theorem posSemidef_and_one_sub_of_isProj [DecidableEq α]
    {P : Matrix α α ℂ} (hH : P.IsHermitian) (hIdem : P * P = P) :
    P.PosSemidef ∧ (1 - P).PosSemidef := by
  have hP : P.PosSemidef := by
    have h1 : Pᴴ * P = P := by rw [hH.eq, hIdem]
    rw [← h1]
    exact Matrix.posSemidef_conjTranspose_mul_self P
  have h1P_H : (1 - P).IsHermitian := Matrix.IsHermitian.sub Matrix.isHermitian_one hH
  have h1P_idem : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hIdem]
    abel
  have h1P : (1 - P).PosSemidef := by
    have h2 : (1 - P)ᴴ * (1 - P) = 1 - P := by rw [h1P_H.eq, h1P_idem]
    rw [← h2]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  exact ⟨hP, h1P⟩

/-- **Kernel-Witness Rayleigh Upper Bound.**
For any Hermitian contraction `0 ≤ h ≤ 1`, any unit state `ψ` (`‖ψ‖² = 1`), and any nonzero
vector `χ ∈ ker h` (`h *ᵥ χ = 0`), the expected energy satisfies
`⟨ψ, h ψ⟩ ≤ 1 - ‖⟨χ, ψ⟩‖² / ‖χ‖²`. -/
theorem rayleigh_le_one_sub_overlap_of_mem_ker [DecidableEq α]
    {h : Matrix α α ℂ} (hh : h.PosSemidef) (h1h : (1 - h).PosSemidef)
    {ψ χ : α → ℂ} (hψ : vecNormSq ψ = 1) (hχ_pos : 0 < vecNormSq χ)
    (hker : h *ᵥ χ = 0) :
    0 ≤ (vecInner ψ (h *ᵥ ψ)).re ∧
      (vecInner ψ (h *ᵥ ψ)).re ≤ 1 - ‖vecInner χ ψ‖ ^ 2 / vecNormSq χ := by
  have hnonneg_c : (0 : ℂ) ≤ star ψ ⬝ᵥ (h *ᵥ ψ) := hh.dotProduct_mulVec_nonneg ψ
  have hnonneg : 0 ≤ (vecInner ψ (h *ᵥ ψ)).re := (Complex.le_def.mp hnonneg_c).1
  refine ⟨hnonneg, ?_⟩
  let c : ℂ := vecInner χ ψ / ((vecNormSq χ : ℝ) : ℂ)
  have hc_def : c = vecInner χ ψ / ((vecNormSq χ : ℝ) : ℂ) := rfl
  let ψ_perp : α → ℂ := ψ - c • χ
  have hperp_def : ψ_perp = ψ - c • χ := rfl
  have h_act : h *ᵥ ψ_perp = h *ᵥ ψ := by
    rw [hperp_def, Matrix.mulVec_sub, Matrix.mulVec_smul, hker, smul_zero, sub_zero]
  have h_quad : vecInner ψ_perp (h *ᵥ ψ_perp) = vecInner ψ (h *ᵥ ψ) := by
    rw [h_act, hperp_def, vecInner_sub_left, vecInner_smul_left]
    have h_orth : vecInner χ (h *ᵥ ψ) = 0 := by
      rw [← hh.isHermitian.eq, ← vecInner_mulVec_conjTranspose, hker]
      simp [vecInner]
    rw [h_orth, mul_zero, sub_zero]
  have h1h_c : (0 : ℂ) ≤ star ψ_perp ⬝ᵥ ((1 - h) *ᵥ ψ_perp) :=
    h1h.dotProduct_mulVec_nonneg ψ_perp
  have h1h_re : 0 ≤ (vecInner ψ_perp ((1 - h) *ᵥ ψ_perp)).re :=
    (Complex.le_def.mp h1h_c).1
  have h_le_norm : (vecInner ψ (h *ᵥ ψ)).re ≤ vecNormSq ψ_perp := by
    have hexp : vecInner ψ_perp ((1 - h) *ᵥ ψ_perp) =
        vecInner ψ_perp ψ_perp - vecInner ψ (h *ᵥ ψ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, vecInner_sub_right, h_quad]
    rw [hexp, vecInner_self_eq_vecNormSq] at h1h_re
    simp only [Complex.sub_re, Complex.ofReal_re] at h1h_re
    linarith
  have h_perp_norm : vecNormSq ψ_perp = 1 - ‖vecInner χ ψ‖ ^ 2 / vecNormSq χ := by
    have hnz : ((vecNormSq χ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hχ_pos)
    have hexp : ((vecNormSq ψ_perp : ℝ) : ℂ) =
        ((vecNormSq ψ : ℝ) : ℂ) -
          star (vecInner χ ψ) * vecInner χ ψ / ((vecNormSq χ : ℝ) : ℂ) := by
      rw [← vecInner_self_eq_vecNormSq, hperp_def, vecInner_sub_left, vecInner_sub_right,
        vecInner_sub_right, vecInner_smul_left, vecInner_smul_right, vecInner_smul_left,
        vecInner_smul_right, vecInner_self_eq_vecNormSq, vecInner_self_eq_vecNormSq]
      have hsym : vecInner ψ χ = star (vecInner χ ψ) := (vecInner_conj_symm χ ψ).symm
      have hc_star : star c = star (vecInner χ ψ) / ((vecNormSq χ : ℝ) : ℂ) := by
        rw [hc_def, star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      rw [hsym, hc_star, hc_def]
      field_simp [hnz]
      ring
    rw [complex_star_mul_eq_norm_sq, hψ, Complex.ofReal_one, ← Complex.ofReal_div] at hexp
    have hexp' : ((vecNormSq ψ_perp : ℝ) : ℂ) =
        (((1 - ‖vecInner χ ψ‖ ^ 2 / vecNormSq χ : ℝ)) : ℂ) := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_one] using hexp
    exact Complex.ofReal_injective hexp'
  linarith

end VectorInner

/-! ## Canonical 2-qubit and `s`-pair Bell states from `TruthMines.Core.pauliMatrix` -/

section BellBasis

/-- Real-valued normalization constant `1 / √2` coerced to `ℂ`. -/
def invSqrt2C : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

theorem star_invSqrt2C : star invSqrt2C = invSqrt2C := by
  simp [invSqrt2C]

theorem invSqrt2C_mul_self : invSqrt2C * invSqrt2C = (1 / 2 : ℂ) := by
  unfold invSqrt2C
  rw [← Complex.ofReal_mul]
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hr]
  push_cast
  rfl

/-- Entry helper shielding `pauliMatrix` from premature unfolding during `k`-qubit proofs. -/
def pauliEntry (a : Fin 4) (x y : Fin 2) : ℂ :=
  pauliMatrix a x y

theorem pauliEntry_orth (a : Fin 4) (y₁ y₂ : Fin 2) :
    (∑ b : Fin 2, star (pauliEntry a b y₁) * pauliEntry a b y₂) =
      if y₁ = y₂ then 1 else 0 := by
  have hsq := congrFun (congrFun (pauliMatrix_sq a) y₁) y₂
  have hcj := pauliMatrix_conjTranspose a
  have hmul : (pauliMatrix a * pauliMatrix a) y₁ y₂ =
      ∑ b : Fin 2, star (pauliEntry a b y₁) * pauliEntry a b y₂ := by
    nth_rw 1 [← hcj]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauliEntry]
  rw [← hmul, hsq, Matrix.one_apply]

/-- Canonical two-qubit Bell state `|Φ_a⟩ = (I ⊗ σ_a)|Φ_I⟩` (`a ∈ Fin 4`), with `a = 0` giving
`|Φ_I⟩ = (|00⟩ + |11⟩) / √2`. -/
def bellVec (a : Fin 4) (p : Fin 2 × Fin 2) : ℂ :=
  invSqrt2C * pauliEntry a p.2 p.1

theorem vecInner_bellVec (a b : Fin 4) :
    vecInner (bellVec a) (bellVec b) = if a = b then 1 else 0 := by
  rw [vecInner_apply]
  have hsum : (∑ p : Fin 2 × Fin 2, star (bellVec a p) * bellVec b p) =
      ((1 / 2 : ℂ)) * (pauliMatrix a * pauliMatrix b).trace := by
    rw [Fintype.sum_prod_type]
    have htr : (pauliMatrix a * pauliMatrix b).trace =
        ∑ x : Fin 2, ∑ y : Fin 2, star (pauliEntry a y x) * pauliEntry b y x := by
      have ha : pauliMatrix a = (pauliMatrix a)ᴴ := (pauliMatrix_conjTranspose a).symm
      calc (pauliMatrix a * pauliMatrix b).trace
          = ((pauliMatrix a)ᴴ * pauliMatrix b).trace := by rw [← ha]
        _ = ∑ x : Fin 2, ∑ y : Fin 2, star (pauliEntry a y x) * pauliEntry b y x := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
              Matrix.conjTranspose_apply, pauliEntry]
    rw [htr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold bellVec
    rw [star_mul', star_invSqrt2C]
    calc (invSqrt2C * star (pauliEntry a y x)) * (invSqrt2C * pauliEntry b y x)
        = (invSqrt2C * invSqrt2C) * (star (pauliEntry a y x) * pauliEntry b y x) := by ring
      _ = (1 / 2 : ℂ) * (star (pauliEntry a y x) * pauliEntry b y x) := by
          rw [invSqrt2C_mul_self]
  rw [hsum, pauliMatrix_trace_mul]
  split_ifs <;> norm_num

theorem vecNormSq_bellVec (a : Fin 4) : vecNormSq (bellVec a) = 1 := by
  have h := congrArg Complex.re (vecInner_bellVec a a)
  simpa [vecInner_self_re] using h

/-- Multi-pair Bell basis vector `|Φ_F⟩ = ⨂_{i < s} |Φ_{F i}⟩` on `s` EPR locations. -/
def multiBellVec {s : ℕ} (F : Fin s → Fin 4) (w : Fin s → Fin 2 × Fin 2) : ℂ :=
  ∏ i : Fin s, bellVec (F i) (w i)

theorem vecInner_multiBellVec {s : ℕ} (F G : Fin s → Fin 4) :
    vecInner (multiBellVec F) (multiBellVec G) = if F = G then 1 else 0 := by
  rw [vecInner_apply]
  have hfact : (∑ w : Fin s → Fin 2 × Fin 2, star (multiBellVec F w) * multiBellVec G w) =
      ∏ i : Fin s, vecInner (bellVec (F i)) (bellVec (G i)) := by
    have h1 : ∀ w : Fin s → Fin 2 × Fin 2,
        star (multiBellVec F w) * multiBellVec G w =
          ∏ i : Fin s, (star (bellVec (F i) (w i)) * bellVec (G i) (w i)) := by
      intro w
      unfold multiBellVec
      rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [h1, vecInner_apply]
    exact (Fintype.prod_sum fun i p => star (bellVec (F i) p) * bellVec (G i) p).symm
  rw [hfact]
  by_cases hFG : F = G
  · subst hFG
    simp [vecInner_bellVec]
  · simp only [hFG, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hFG
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [vecInner_bellVec, hi₀]

theorem vecNormSq_multiBellVec {s : ℕ} (F : Fin s → Fin 4) :
    vecNormSq (multiBellVec F) = 1 := by
  have h := congrArg Complex.re (vecInner_multiBellVec F F)
  simpa [vecInner_self_re] using h

/-- Completeness of the single-pair Bell projectors `∑_a |Φ_a⟩⟨Φ_a| = I_4`. -/
theorem sum_bellVec_outer_eq_one (p q : Fin 2 × Fin 2) :
    (∑ a : Fin 4, bellVec a p * star (bellVec a q)) = if p = q then 1 else 0 := by
  have hfactor : (∑ a : Fin 4, bellVec a p * star (bellVec a q)) =
      (1 / 2 : ℂ) * ∑ a : Fin 4, pauliEntry a p.2 p.1 * star (pauliEntry a q.2 q.1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold bellVec
    rw [star_mul', star_invSqrt2C]
    calc (invSqrt2C * pauliEntry a p.2 p.1) * (invSqrt2C * star (pauliEntry a q.2 q.1))
        = (invSqrt2C * invSqrt2C) * (pauliEntry a p.2 p.1 * star (pauliEntry a q.2 q.1)) := by
          ring
      _ = (1 / 2 : ℂ) * (pauliEntry a p.2 p.1 * star (pauliEntry a q.2 q.1)) := by
          rw [invSqrt2C_mul_self]
  rw [hfactor]
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;>
    norm_num [Fin.sum_univ_four, pauliEntry, pauliMatrix, Complex.star_def, Complex.I_mul_I]

/-- Completeness of the `s`-pair Bell projectors `∑_F |Φ_F⟩⟨Φ_F| = I_{4^s}`. -/
theorem sum_multiBellVec_outer_eq_one {s : ℕ} (w₁ w₂ : Fin s → Fin 2 × Fin 2) :
    (∑ F : Fin s → Fin 4, multiBellVec F w₁ * star (multiBellVec F w₂)) =
      if w₁ = w₂ then 1 else 0 := by
  have hfact : (∑ F : Fin s → Fin 4, multiBellVec F w₁ * star (multiBellVec F w₂)) =
      ∏ i : Fin s, (∑ a : Fin 4, bellVec a (w₁ i) * star (bellVec a (w₂ i))) := by
    have h1 : ∀ F : Fin s → Fin 4,
        multiBellVec F w₁ * star (multiBellVec F w₂) =
          ∏ i : Fin s, (bellVec (F i) (w₁ i) * star (bellVec (F i) (w₂ i))) := by
      intro F
      unfold multiBellVec
      rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [h1]
    exact (Fintype.prod_sum fun i a => bellVec a (w₁ i) * star (bellVec a (w₂ i))).symm
  rw [hfact]
  simp_rw [sum_bellVec_outer_eq_one]
  by_cases hw : w₁ = w₂
  · subst hw
    simp
  · simp only [hw, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [hi₀]

/-- Multi-pair Bell-Parseval identity with an arbitrary ancilla/output fiber `β`. -/
theorem sum_multiBell_fiber_normSq {s : ℕ} {β : Type*} [Fintype β]
    (Ψ : (Fin s → Fin 2 × Fin 2) × β → ℂ) :
    (∑ F : Fin s → Fin 4, ∑ b : β,
      ‖∑ w : Fin s → Fin 2 × Fin 2, star (multiBellVec F w) * Ψ (w, b)‖ ^ 2) =
      vecNormSq Ψ := by
  have h_b : ∀ b : β,
      (∑ F : Fin s → Fin 4,
        (((‖∑ w : Fin s → Fin 2 × Fin 2, star (multiBellVec F w) * Ψ (w, b)‖ ^ 2 : ℝ)) : ℂ)) =
      ∑ w : Fin s → Fin 2 × Fin 2, (((‖Ψ (w, b)‖ ^ 2 : ℝ)) : ℂ) := by
    intro b
    simp_rw [← complex_star_mul_eq_norm_sq]
    calc (∑ F : Fin s → Fin 4,
            star (∑ w₁, star (multiBellVec F w₁) * Ψ (w₁, b)) *
              (∑ w₂, star (multiBellVec F w₂) * Ψ (w₂, b)))
        = ∑ F : Fin s → Fin 4, ∑ w₁, ∑ w₂,
            (multiBellVec F w₁ * star (multiBellVec F w₂)) * (star (Ψ (w₁, b)) * Ψ (w₂, b)) := by
          refine Finset.sum_congr rfl fun F _ => ?_
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w₂ _ => ?_
          rw [star_mul', star_star]
          ring
      _ = ∑ w₁, ∑ w₂, (∑ F : Fin s → Fin 4, multiBellVec F w₁ * star (multiBellVec F w₂)) *
            (star (Ψ (w₁, b)) * Ψ (w₂, b)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w₂ _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ w₁, star (Ψ (w₁, b)) * Ψ (w₁, b) := by
          refine Finset.sum_congr rfl fun w₁ _ => ?_
          simp_rw [sum_multiBellVec_outer_eq_one]
          rw [Finset.sum_eq_single w₁]
          · simp
          · intro w₂ _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ w₁) h
  have htot : (((∑ F : Fin s → Fin 4, ∑ b : β,
      ‖∑ w : Fin s → Fin 2 × Fin 2, star (multiBellVec F w) * Ψ (w, b)‖ ^ 2 : ℝ)) : ℂ) =
      ((vecNormSq Ψ : ℝ) : ℂ) := by
    rw [Finset.sum_comm]
    simp only [Complex.ofReal_sum]
    calc (∑ b : β, ∑ F : Fin s → Fin 4,
            (((‖∑ w, star (multiBellVec F w) * Ψ (w, b)‖ ^ 2 : ℝ)) : ℂ))
        = ∑ b : β, ∑ w : Fin s → Fin 2 × Fin 2, (((‖Ψ (w, b)‖ ^ 2 : ℝ)) : ℂ) :=
          Finset.sum_congr rfl fun b _ => h_b b
      _ = ((vecNormSq Ψ : ℝ) : ℂ) := by
          rw [Finset.sum_comm, vecNormSq, Fintype.sum_prod_type]
          simp only [Complex.ofReal_sum]
  exact Complex.ofReal_injective htot

end BellBasis

/-! ## Bell-diagonal operators and outgoing-EPR teleportation preimage domination -/

section TeleportationPreimage

/-- General (possibly non-uniform, correlated, complex-weighted) Bell-diagonal operator
`L = ∑_F λ_F |Φ_F⟩⟨Φ_F|` acting on `s` gray-box EPR pairs (`(Fin s → Fin 2 × Fin 2)`) and as the
identity on an arbitrary local ancilla/output fiber `β`. -/
def bellDiagLift {s : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (lam : (Fin s → Fin 4) → ℂ) :
    Matrix ((Fin s → Fin 2 × Fin 2) × β) ((Fin s → Fin 2 × Fin 2) × β) ℂ :=
  Matrix.of fun ⟨w₁, b₁⟩ ⟨w₂, b₂⟩ =>
    if b₁ = b₂ then ∑ F : Fin s → Fin 4, lam F * multiBellVec F w₁ * star (multiBellVec F w₂)
    else 0

theorem bellDiagLift_one {s : ℕ} {β : Type*} [Fintype β] [DecidableEq β] :
    bellDiagLift (s := s) (β := β) (fun _ => 1) = 1 := by
  ext ⟨w₁, b₁⟩ ⟨w₂, b₂⟩
  simp only [bellDiagLift, Matrix.of_apply, one_mul, sum_multiBellVec_outer_eq_one,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases hb : b₁ = b₂ <;> by_cases hw : w₁ = w₂ <;> simp [hb, hw]

theorem bellDiagLift_mul {s : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (lam₁ lam₂ : (Fin s → Fin 4) → ℂ) :
    bellDiagLift (β := β) lam₁ * bellDiagLift (β := β) lam₂ =
      bellDiagLift (β := β) (fun F => lam₁ F * lam₂ F) := by
  ext ⟨w₁, b₁⟩ ⟨w₂, b₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, bellDiagLift, Matrix.of_apply]
  by_cases hb : b₁ = b₂
  · subst hb
    have h1 : (∑ w : Fin s → Fin 2 × Fin 2, ∑ b : β,
          (if b₁ = b then ∑ F, lam₁ F * multiBellVec F w₁ * star (multiBellVec F w) else 0) *
            (if b = b₁ then ∑ G, lam₂ G * multiBellVec G w * star (multiBellVec G w₂) else 0)) =
        ∑ w : Fin s → Fin 2 × Fin 2,
          (∑ F, lam₁ F * multiBellVec F w₁ * star (multiBellVec F w)) *
            (∑ G, lam₂ G * multiBellVec G w * star (multiBellVec G w₂)) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_eq_single b₁]
      · simp
      · intro b _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ b₁) h
    rw [h1]
    simp only [↓reduceIte]
    have hexpand : (∑ w : Fin s → Fin 2 × Fin 2,
          (∑ F : Fin s → Fin 4, lam₁ F * multiBellVec F w₁ * star (multiBellVec F w)) *
            (∑ G : Fin s → Fin 4, lam₂ G * multiBellVec G w * star (multiBellVec G w₂))) =
        ∑ F : Fin s → Fin 4, ∑ G : Fin s → Fin 4,
          (lam₁ F * lam₂ G * multiBellVec F w₁ * star (multiBellVec G w₂)) *
            (∑ w : Fin s → Fin 2 × Fin 2, star (multiBellVec F w) * multiBellVec G w) := by
      calc (∑ w, (∑ F, lam₁ F * multiBellVec F w₁ * star (multiBellVec F w)) *
              (∑ G, lam₂ G * multiBellVec G w * star (multiBellVec G w₂)))
          = ∑ w, ∑ F, ∑ G,
              (lam₁ F * lam₂ G * multiBellVec F w₁ * star (multiBellVec G w₂)) *
                (star (multiBellVec F w) * multiBellVec G w) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun F _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun G _ => by ring
        _ = ∑ F, ∑ G, (lam₁ F * lam₂ G * multiBellVec F w₁ * star (multiBellVec G w₂)) *
              (∑ w, star (multiBellVec F w) * multiBellVec G w) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun F _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun G _ => ?_
            rw [← Finset.mul_sum]
    rw [hexpand]
    refine Finset.sum_congr rfl fun F _ => ?_
    simp_rw [← vecInner_apply, vecInner_multiBellVec]
    rw [Finset.sum_eq_single F]
    · simp only [↓reduceIte, mul_one]
    · intro G _ hGF; simp [Ne.symm hGF]
    · intro h; exact absurd (Finset.mem_univ F) h
  · simp only [hb, ↓reduceIte]
    refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : b₁ = b
    · subst h1; simp [hb]
    · simp [h1]

/-- Exact algebraic inverse of any nowhere-vanishing Bell-diagonal operator (`L ∈ GL`). -/
theorem bellDiagLift_mul_inv {s : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    {lam : (Fin s → Fin 4) → ℂ} (hlam : ∀ F, lam F ≠ 0) :
    bellDiagLift (β := β) lam * bellDiagLift (β := β) (fun F => (lam F)⁻¹) = 1 := by
  rw [bellDiagLift_mul]
  have h1 : (fun F => lam F * (lam F)⁻¹) = fun _ => (1 : ℂ) := by
    funext F; exact mul_inv_cancel₀ (hlam F)
  rw [h1, bellDiagLift_one]

/-- Bell-fiber projection of `bellDiagLift lam *ᵥ Ψ` scales each Bell branch `F` by `lam F`. -/
theorem bellFiber_bellDiagLift_mulVec {s : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (lam : (Fin s → Fin 4) → ℂ) (Ψ : (Fin s → Fin 2 × Fin 2) × β → ℂ)
    (F : Fin s → Fin 4) (b : β) :
    (∑ w : Fin s → Fin 2 × Fin 2,
      star (multiBellVec F w) * (bellDiagLift (β := β) lam *ᵥ Ψ) (w, b)) =
      lam F * ∑ w : Fin s → Fin 2 × Fin 2, star (multiBellVec F w) * Ψ (w, b) := by
  have hmul : ∀ w : Fin s → Fin 2 × Fin 2,
      (bellDiagLift (β := β) lam *ᵥ Ψ) (w, b) =
        ∑ w₂ : Fin s → Fin 2 × Fin 2,
          (∑ G : Fin s → Fin 4, lam G * multiBellVec G w * star (multiBellVec G w₂)) *
            Ψ (w₂, b) := by
    intro w
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, bellDiagLift, Matrix.of_apply]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro b₂ _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ b) h
  simp_rw [hmul]
  have hexp : (∑ w₁ : Fin s → Fin 2 × Fin 2, star (multiBellVec F w₁) *
        ∑ w₂ : Fin s → Fin 2 × Fin 2,
          (∑ G : Fin s → Fin 4, lam G * multiBellVec G w₁ * star (multiBellVec G w₂)) *
            Ψ (w₂, b)) =
      ∑ G : Fin s → Fin 4, (lam G * ∑ w₂ : Fin s → Fin 2 × Fin 2,
        star (multiBellVec G w₂) * Ψ (w₂, b)) *
        (∑ w₁ : Fin s → Fin 2 × Fin 2, star (multiBellVec F w₁) * multiBellVec G w₁) := by
    calc (∑ w₁, star (multiBellVec F w₁) *
            ∑ w₂, (∑ G, lam G * multiBellVec G w₁ * star (multiBellVec G w₂)) * Ψ (w₂, b))
        = ∑ w₁, ∑ w₂, ∑ G,
            (lam G * (star (multiBellVec G w₂) * Ψ (w₂, b))) *
              (star (multiBellVec F w₁) * multiBellVec G w₁) := by
          refine Finset.sum_congr rfl fun w₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w₂ _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun G _ => by ring
      _ = ∑ w₁, ∑ G, ∑ w₂,
            (lam G * (star (multiBellVec G w₂) * Ψ (w₂, b))) *
              (star (multiBellVec F w₁) * multiBellVec G w₁) := by
          refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_comm
      _ = ∑ G, ∑ w₁, (lam G * ∑ w₂, star (multiBellVec G w₂) * Ψ (w₂, b)) *
            (star (multiBellVec F w₁) * multiBellVec G w₁) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun G _ => Finset.sum_congr rfl fun w₁ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ G, (lam G * ∑ w₂, star (multiBellVec G w₂) * Ψ (w₂, b)) *
            (∑ w₁, star (multiBellVec F w₁) * multiBellVec G w₁) := by
          refine Finset.sum_congr rfl fun G _ => (Finset.mul_sum _ _ _).symm
  rw [hexp]
  simp_rw [← vecInner_apply, vecInner_multiBellVec]
  rw [Finset.sum_eq_single F]
  · simp
  · intro G _ hGF; simp [Ne.symm hGF]
  · intro h; exact absurd (Finset.mem_univ F) h

/-- Multi-qubit Pauli kernel `∏_{j < k} σ_{G j}(x_j, y_j)`. -/
def multiPauliKernel {k : ℕ} (G : Fin k → Fin 4) (x y : Fin k → Fin 2) : ℂ :=
  ∏ j : Fin k, pauliEntry (G j) (x j) (y j)

theorem multiPauliKernel_orth {k : ℕ} (G : Fin k → Fin 4) (y₁ y₂ : Fin k → Fin 2) :
    (∑ x : Fin k → Fin 2, star (multiPauliKernel G x y₁) * multiPauliKernel G x y₂) =
      if y₁ = y₂ then 1 else 0 := by
  have hfact : (∑ x : Fin k → Fin 2, star (multiPauliKernel G x y₁) * multiPauliKernel G x y₂) =
      ∏ j : Fin k, ∑ b : Fin 2, star (pauliEntry (G j) b (y₁ j)) * pauliEntry (G j) b (y₂ j) := by
    have h1 : ∀ x : Fin k → Fin 2,
        star (multiPauliKernel G x y₁) * multiPauliKernel G x y₂ =
          ∏ j : Fin k,
            (star (pauliEntry (G j) (x j) (y₁ j)) * pauliEntry (G j) (x j) (y₂ j)) := by
      intro x
      unfold multiPauliKernel
      rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [h1]
    exact (Fintype.prod_sum fun j b =>
      star (pauliEntry (G j) b (y₁ j)) * pauliEntry (G j) b (y₂ j)).symm
  rw [hfact]
  simp_rw [pauliEntry_orth]
  by_cases hy : y₁ = y₂
  · subst hy; simp
  · simp only [hy, ↓reduceIte]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- Multi-qubit Pauli operator `⨂_{j < k} σ_{G j}` acting on a `k`-qubit state `τ`. -/
def multiPauliAct {k : ℕ} (G : Fin k → Fin 4) (τ : (Fin k → Fin 2) → ℂ) :
    (Fin k → Fin 2) → ℂ :=
  fun x => ∑ y : Fin k → Fin 2, multiPauliKernel G x y * τ y

/-- Unitarity (norm preservation) of `multiPauliAct G`. -/
theorem vecNormSq_multiPauliAct {k : ℕ} (G : Fin k → Fin 4) (τ : (Fin k → Fin 2) → ℂ) :
    vecNormSq (multiPauliAct G τ) = vecNormSq τ := by
  have hc : ((vecNormSq (multiPauliAct G τ) : ℝ) : ℂ) = ((vecNormSq τ : ℝ) : ℂ) := by
    rw [← vecInner_self_eq_vecNormSq, ← vecInner_self_eq_vecNormSq, vecInner_apply, vecInner_apply]
    unfold multiPauliAct
    calc (∑ x, star (∑ y₁, multiPauliKernel G x y₁ * τ y₁) *
            (∑ y₂, multiPauliKernel G x y₂ * τ y₂))
        = ∑ x, ∑ y₁, ∑ y₂,
            (star (τ y₁) * τ y₂) * (star (multiPauliKernel G x y₁) * multiPauliKernel G x y₂) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₂ _ => ?_
          rw [star_mul']
          ring
      _ = ∑ y₁, ∑ y₂, (star (τ y₁) * τ y₂) *
            (∑ x, star (multiPauliKernel G x y₁) * multiPauliKernel G x y₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₂ _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ y₁, star (τ y₁) * τ y₁ := by
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          simp_rw [multiPauliKernel_orth]
          rw [Finset.sum_eq_single y₁]
          · simp
          · intro y₂ _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ y₁) h
  exact Complex.ofReal_injective hc

/-- **Universal Outgoing-EPR Pauli Overlap Domination.**
When an internal computation branch produces a normalized bipartite state
`ψ : β × (Fin k_out → Fin 2) → ℂ` (`‖ψ‖² = 1`) on `out × F_out` and the `k_out` outgoing wires
are Bell-projected onto `|Φ_{F_out}⟩` against the conjugate boundary witness `star τ` (`‖τ‖² = 1`),
the resulting `β`-fiber vector has squared norm bounded by `1`. -/
theorem outgoing_pauli_fiber_normSq_le {k_out : ℕ} {β : Type*} [Fintype β]
    {ψ : β × (Fin k_out → Fin 2) → ℂ} (hψ : vecNormSq ψ = 1)
    {τ : (Fin k_out → Fin 2) → ℂ} (hτ : vecNormSq τ = 1)
    (F_out : Fin k_out → Fin 4) :
    (∑ b : β, ‖∑ y : Fin k_out → Fin 2,
      star (multiPauliAct F_out τ y) * ψ (b, y)‖ ^ 2) ≤ 1 := by
  let φ := multiPauliAct F_out τ
  have hφ : vecNormSq φ = 1 := by change vecNormSq (multiPauliAct F_out τ) = 1; rw [vecNormSq_multiPauliAct, hτ]
  calc (∑ b : β, ‖∑ y, star (φ y) * ψ (b, y)‖ ^ 2)
      ≤ ∑ b : β, vecNormSq φ * (∑ y, ‖ψ (b, y)‖ ^ 2) := by
        refine Finset.sum_le_sum fun b _ => ?_
        simpa [vecInner_apply, vecNormSq] using norm_vecInner_sq_le φ (fun y => ψ (b, y))
    _ = vecNormSq φ * vecNormSq ψ := by
        rw [← Finset.mul_sum]
        congr 1
        rw [vecNormSq, Fintype.sum_prod_type]
    _ = 1 := by rw [hφ, hψ, mul_one]

end TeleportationPreimage

end
end TruthMines.DistributedPEPSGapObstruction
