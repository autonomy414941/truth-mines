module

public import TruthMines.Results.RankedTwoGroupSmith.Profile
import Mathlib.Tactic.Ring

/-! Separating the initial diagonal relations without dividing by them. -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.RankedTwoGroupSmith

open scoped Classical BigOperators Matrix
open Matrix Submodule

variable {G : Type*} [AddCommGroup G] [Module F₂ G] [Fintype G]

private theorem diag_pow_sub_mul (n : ℕ) {r : ℕ} (e : Fin r → ℕ)
    (a : ℕ) (he : ∀ i, e i ≤ a) :
    (Matrix.diagonal fun i => (2 : RingAt n G)^e i) *
      (Matrix.diagonal fun i => (2 : RingAt n G)^(a-e i)) =
      (2 : RingAt n G)^a • (1 : Matrix (Fin r) (Fin r) (RingAt n G)) := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [← pow_add, Nat.add_sub_of_le (he i)]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private theorem diag_pow_sub_mul_rev (n : ℕ) {r : ℕ} (e : Fin r → ℕ)
    (a : ℕ) (he : ∀ i, e i ≤ a) :
    (Matrix.diagonal fun i => (2 : RingAt n G)^(a-e i)) *
      (Matrix.diagonal fun i => (2 : RingAt n G)^e i) =
      (2 : RingAt n G)^a • (1 : Matrix (Fin r) (Fin r) (RingAt n G)) := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [← pow_add, Nat.sub_add_cancel (he i)]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private theorem map_inverse_of_unit {R S : Type*} [CommRing R] [CommRing S]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : R →+* S) (P : Matrix ι ι R) (h : IsUnit P) :
    P⁻¹.map f = (P.map f)⁻¹ := by
  have hu : IsUnit (P.map f) := h.map f.mapMatrix
  have h1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have h2 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h)
  calc
    _ = P⁻¹.map f * ((P.map f) * (P.map f)⁻¹) := by rw [h1, mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.map_mul, h2, Matrix.map_one, one_mul] <;> simp

/-- The diagonal and Schur remainder after any scalar specialization.
The lower-right coefficient residuals are unchanged. -/
theorem top_kernel_split (n : ℕ) {m r t : ℕ}
    (e : Fin r → ℕ) (v : Fin m → G) (a : Fin m → ℕ)
    (C : Fin m → Matrix (Fin r ⊕ Fin t) (Fin r ⊕ Fin t) (RingAt n G))
    (he : ∀ i j, e i ≤ a j) :
    ∃ C' : Fin m → Matrix (Fin t) (Fin t) (RingAt n G),
      (∀ j, (C' j).map (residualAugmentation n G) =
        ((C j).submatrix Sum.inr Sum.inr).map (residualAugmentation n G)) ∧
      (∀ {S : Type*} [CommRing S] [Finite S] (φ : RingAt n G →+* S),
        kernelCard ((presentation n e v a C).map φ) =
          kernelCard (Matrix.diagonal fun i => φ ((2 : RingAt n G)^e i)) *
            kernelCard ((weighted n v a C').map φ)) := by
  let D : Matrix (Fin r) (Fin r) (RingAt n G) := diagonal fun i => (2 : RingAt n G)^e i
  let E (j : Fin m) : Matrix (Fin r) (Fin r) (RingAt n G) :=
    diagonal fun i => (2 : RingAt n G)^(a j-e i)
  let c11 j := (C j).toBlocks₁₁
  let c12 j := (C j).toBlocks₁₂
  let c21 j := (C j).toBlocks₂₁
  let c22 j := (C j).toBlocks₂₂
  let P : Matrix (Fin r) (Fin r) (RingAt n G) :=
    1 + ∑ j, difference n (v j) • (E j * c11 j)
  let P' : Matrix (Fin r) (Fin r) (RingAt n G) :=
    1 + ∑ j, difference n (v j) • (c11 j * E j)
  let Q : Matrix (Fin r) (Fin t) (RingAt n G) :=
    ∑ j, difference n (v j) • (E j * c12 j)
  let S : Matrix (Fin t) (Fin r) (RingAt n G) :=
    ∑ j, difference n (v j) • (c21 j * E j)
  have hDE j : D * E j = (2 : RingAt n G)^a j • 1 :=
    diag_pow_sub_mul n e (a j) (fun i => he i j)
  have hED j : E j * D = (2 : RingAt n G)^a j • 1 :=
    diag_pow_sub_mul_rev n e (a j) (fun i => he i j)
  have hDP : D * P = D + weighted n v a c11 := by
    simp only [P, mul_add, mul_one, Finset.mul_sum, weighted]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hDE, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, mul_comm]
  have hP'D : P' * D = D + weighted n v a c11 := by
    simp only [P', add_mul, one_mul, Finset.sum_mul, weighted]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.smul_mul, Matrix.mul_assoc, hED, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, mul_comm]
  have hDQ : D * Q = weighted n v a c12 := by
    simp only [Q, Matrix.mul_sum, weighted]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hDE, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, mul_comm]
  have hSD : S * D = weighted n v a c21 := by
    simp only [S, Matrix.sum_mul, weighted]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.smul_mul, Matrix.mul_assoc, hED, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, mul_comm]
  have hPres : P.map (residualAugmentation n G) = 1 := by
    ext i j
    simp [P, Matrix.sum_apply, smul_eq_mul, Matrix.one_apply]
  have hP'res : P'.map (residualAugmentation n G) = 1 := by
    ext i j
    simp [P', Matrix.sum_apply, smul_eq_mul, Matrix.one_apply]
  have hQres : Q.map (residualAugmentation n G) = 0 := by
    ext i j
    simp [Q, Matrix.sum_apply, smul_eq_mul]
  have hP : IsUnit P := unit_matrix_of_residual_det n P (by simp [hPres])
  have hP' : IsUnit P' := unit_matrix_of_residual_det n P' (by simp [hP'res])
  let C' : Fin m → Matrix (Fin t) (Fin t) (RingAt n G) :=
    fun j => c22 j - c21 j * P⁻¹ * Q
  have hH : weighted n v a c22 - S * D * P⁻¹ * Q =
      weighted n v a C' := by
    rw [hSD]
    simp only [weighted, Matrix.sum_mul, Matrix.smul_mul, ← Finset.sum_sub_distrib,
      C', smul_sub, Matrix.mul_assoc]
  have hA : presentation n e v a C =
      fromBlocks (D*P) (D*Q) (S*D) (weighted n v a c22) := by
    rw [hDP,hDQ,hSD]
    ext i j
    cases i <;> cases j <;>
      simp [presentation, initialBlock, D, weighted, Matrix.sum_apply, smul_eq_mul,
        c11, c12, c21, c22, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
        Matrix.toBlocks₂₂]
  refine ⟨C', ?_, ?_⟩
  · intro j
    simp [C', c21, c22, Matrix.map_sub, Matrix.map_mul, hQres]
    rfl
  · intro T _ _ φ
    have hp : IsUnit (P.map φ) := hP.map φ.mapMatrix
    have hp' : IsUnit (P'.map φ) := hP'.map φ.mapMatrix
    have hd : D.map φ * P.map φ = P'.map φ * D.map φ := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, hDP,hP'D]
    have hAmap : (presentation n e v a C).map φ =
        fromBlocks (D.map φ * P.map φ) (D.map φ * Q.map φ)
          (S.map φ * D.map φ) ((weighted n v a c22).map φ) := by
      rw [hA]
      ext i j
      cases i <;> cases j <;> simp [← Matrix.map_mul]
    rw [hAmap, kernelCard_split_top _ _ _ _ _ _ hp hp' hd]
    have hHmap : (weighted n v a c22).map φ -
        S.map φ * D.map φ * (P.map φ)⁻¹ * Q.map φ =
          (weighted n v a C').map φ := by
      rw [← map_inverse_of_unit φ P hP, ← Matrix.map_mul, ← Matrix.map_mul,
        ← Matrix.map_mul, ← Matrix.map_sub, hH] <;> simp
    rw [hHmap]
    have hdmap : D.map φ = Matrix.diagonal (fun i => φ ((2 : RingAt n G)^e i)) := by
      ext i j : 1
      by_cases hij : i=j
      · subst j; simp [D]
      · simp [D, Matrix.diagonal_apply_ne _ hij]
    rw [hdmap]

theorem ranked_kernel_profile (n : ℕ) {m r t : ℕ}
    (e : Fin r → ℕ) (v : Fin m → G) (a : Fin m → ℕ)
    (C : Fin m → Matrix (Fin r ⊕ Fin t) (Fin r ⊕ Fin t) (RingAt n G))
    (hs : span F₂ (Set.range v) = ⊤) (ha : StrictMono a)
    (he : ∀ i j, e i ≤ a j)
    (hC : ∀ j, v j ∉ previousSpan v j →
      (((C j).submatrix Sum.inr Sum.inr).map (residualAugmentation n G)).det ≠ 0) :
    kernelCard (presentation n e v a C) =
      2 ^ profileExponent (Module.finrank F₂ G) t n e v a := by
  obtain ⟨C', hr, hsplit⟩ := top_kernel_split n e v a C he
  have hC' j (hj : v j ∉ previousSpan v j) :
      ((C' j).map (residualAugmentation n G)).det ≠ 0 := by rw [hr]; exact hC j hj
  have hk := weighted_kernel_profile m n 0 v a C' hs ha hC'
  have h0 : kernelCard (weighted n v a C') =
      2 ^ singularExponent (Module.finrank F₂ G) t n 0 v a := by simpa using hk
  have hsplit' := hsplit (RingHom.id (RingAt n G))
  simp only [RingHom.coe_id, Matrix.map_id, RingHom.id_apply] at hsplit'
  rw [hsplit', kernelCard_diagonal_powTwo, h0, ← pow_add, card_binarySpace G]
  simp [profileExponent, singularExponent]
  ring

end TruthMines.Results.RankedTwoGroupSmith
