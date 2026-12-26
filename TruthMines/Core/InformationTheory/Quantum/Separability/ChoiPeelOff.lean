module

public import TruthMines.Core.InformationTheory.Quantum.Separability.ConeSeparation
public import TruthMines.Core.InformationTheory.Quantum.Separability.SchurReduction

/-!
# Moore–Penrose Schur Complements and Choi–Yang–Leung–Tang `k`-Positive Peel-Off

Establishes the finite-dimensional positive-semidefinite Moore–Penrose pseudoinverse, general
block Schur-complement characterization, and the Choi / Yang–Leung–Tang `(r + 1)`-positive
peel-off theorem:

## Main definitions
* `psdPseudoInv A`: Moore–Penrose pseudoinverse of a positive semidefinite matrix `A`.
* `congruenceMap V Φ`, `trivialLift ι κ`, and `choiPeelMap Φ p`: matrix-algebra congruences,
  coordinate zero-padded liftings, and the rank-peeled Choi map around a pivot basis vector `p`.

## Main theorems
* `posSemidef_fromBlocks_iff_schur`: general PSD block-matrix Schur-complement characterization
  (with range condition `B = A * A⁺ * B` and Schur complement `D - Bᴴ * A⁺ * B ≥ 0`).
* `choi_peelOff_kPositive` (**Choi 1975 / Yang–Leung–Tang 2016**): every `(r + 1)`-positive map
  `Φ : M_m(ℂ) →ₗ[ℂ] M_n(ℂ)` (`1 ≤ r`) splits around any pivot `p : m` as
  `Φ = choiPeelMap Φ p + trivialLift ι κ`, where `choiPeelMap Φ p` is completely positive and
  `κ : M_{m'}(ℂ) →ₗ[ℂ] M_n(ℂ)` is `r`-positive.
* `twoPositive_decomposable_of_onePositive_decomposable` (**Yang–Leung–Tang 2016, Theorem 3.2**):
  if every `1`-positive map `M_d(ℂ) →ₗ[ℂ] M_n(ℂ)` is decomposable, then every `2`-positive map
  `M_{d+1}(ℂ) →ₗ[ℂ] M_n(ℂ)` is decomposable and every `(d + 1) ⊗ n` PPT operator lies in
  `InSchmidtCone 2`.
* `exists_unitary_mulVec_single_last`: complex pseudo-reflection aligning `Pi.single (Fin.last d) 1`
  to the unit normalization of any nonzero vector `v : Fin (d + 1) → ℂ`.
-/

@[expose] public section

set_option autoImplicit false

open scoped ComplexOrder Matrix BigOperators Kronecker

namespace TruthMines.Core.InformationTheory.Quantum

/-! ### Section 1: Spectral Moore–Penrose pseudoinverse and generalized block-PSD Schur complement -/

/-- Spectral Moore–Penrose pseudoinverse of a Hermitian complex matrix `A` (returning `0` when `A`
is not Hermitian). -/
noncomputable def psdPseudoInv {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) : Matrix α α ℂ :=
  if hA : A.IsHermitian then
    let U : Matrix α α ℂ := (hA.eigenvectorUnitary : Matrix α α ℂ)
    U * Matrix.diagonal (fun a =>
      ((if hA.eigenvalues a = 0 then (0 : ℝ) else (hA.eigenvalues a)⁻¹ : ℝ) : ℂ)) * Uᴴ
  else 0

private theorem unitary_mul_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    ((hA.eigenvectorUnitary : Matrix α α ℂ) * (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ = 1) ∧
      ((hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix α α ℂ) = 1) :=
  ⟨Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2,
   Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2⟩

private theorem spectral_decomp_eq {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun a => (hA.eigenvalues a : ℂ)) *
      (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
  have hspec := hA.spectral_theorem
  have hU : ((Unitary.conjStarAlgAut ℂ (Matrix α α ℂ)) hA.eigenvectorUnitary)
      (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) =
      (hA.eigenvectorUnitary : Matrix α α ℂ) *
        Matrix.diagonal (fun a => (hA.eigenvalues a : ℂ)) *
        (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ := rfl
  exact hspec.trans hU

theorem psdPseudoInv_isHermitian {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) :
    (psdPseudoInv A).IsHermitian := by
  unfold psdPseudoInv
  split_ifs with hA
  · change (_ * _ * _)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hdiag : (Matrix.diagonal (fun a =>
        ((if hA.eigenvalues a = 0 then (0 : ℝ) else (hA.eigenvalues a)⁻¹ : ℝ) : ℂ)))ᴴ =
        Matrix.diagonal (fun a =>
          ((if hA.eigenvalues a = 0 then (0 : ℝ) else (hA.eigenvalues a)⁻¹ : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [hdiag, Matrix.mul_assoc]
  · exact Matrix.isHermitian_zero

theorem psdPseudoInv_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) :
    (psdPseudoInv A).PosSemidef := by
  have hdef : psdPseudoInv A =
      (hA.1.eigenvectorUnitary : Matrix α α ℂ) *
        Matrix.diagonal (fun a =>
          ((if hA.1.eigenvalues a = 0 then (0 : ℝ) else (hA.1.eigenvalues a)⁻¹ : ℝ) : ℂ)) *
        (hA.1.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
    unfold psdPseudoInv
    simp [hA.1]
  rw [hdef]
  let U : Matrix α α ℂ := (hA.1.eigenvectorUnitary : Matrix α α ℂ)
  let d : α → ℝ := fun a =>
    if hA.1.eigenvalues a = 0 then (0 : ℝ) else (hA.1.eigenvalues a)⁻¹
  have hd_nn : ∀ a : α, 0 ≤ d a := fun a => by
    dsimp [d]
    split_ifs
    · exact le_rfl
    · exact inv_nonneg.mpr (hA.eigenvalues_nonneg a)
  let S : Matrix α α ℂ := U * Matrix.diagonal (fun a => (Real.sqrt (d a) : ℂ))
  have hEq : U * Matrix.diagonal (fun a => (d a : ℂ)) * Uᴴ = S * Sᴴ := by
    dsimp [S]
    rw [Matrix.conjTranspose_mul]
    have hD : (Matrix.diagonal (fun a => (Real.sqrt (d a) : ℂ)))ᴴ =
        Matrix.diagonal (fun a => (Real.sqrt (d a) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [hD]
    calc
      U * Matrix.diagonal (fun a => (d a : ℂ)) * Uᴴ
          = U * (Matrix.diagonal (fun a => (Real.sqrt (d a) : ℂ)) *
              Matrix.diagonal (fun a => (Real.sqrt (d a) : ℂ))) * Uᴴ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            refine congr_arg Matrix.diagonal (funext fun a => ?_)
            norm_cast
            exact (Real.mul_self_sqrt (hd_nn a)).symm
      _ = U * Matrix.diagonal (fun a => (Real.sqrt (d a) : ℂ)) *
            (Matrix.diagonal (fun a => (Real.sqrt (d a) : ℂ)) * Uᴴ) := by
            simp only [Matrix.mul_assoc]
  change (U * Matrix.diagonal (fun a => (d a : ℂ)) * Uᴴ).PosSemidef
  rw [hEq]
  exact Matrix.posSemidef_self_mul_conjTranspose S

theorem mul_psdPseudoInv_comm {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) :
    A * psdPseudoInv A = psdPseudoInv A * A := by
  unfold psdPseudoInv
  split_ifs with hA
  · let U : Matrix α α ℂ := (hA.eigenvectorUnitary : Matrix α α ℂ)
    obtain ⟨_, hUtU⟩ := unitary_mul_conjTranspose hA
    let d₁ : α → ℂ := fun a => (hA.eigenvalues a : ℂ)
    let d₂ : α → ℂ := fun a =>
      ((if hA.eigenvalues a = 0 then (0 : ℝ) else (hA.eigenvalues a)⁻¹ : ℝ) : ℂ)
    have hAeq : A = U * Matrix.diagonal d₁ * Uᴴ := spectral_decomp_eq hA
    change A * (U * Matrix.diagonal d₂ * Uᴴ) = (U * Matrix.diagonal d₂ * Uᴴ) * A
    conv_lhs => rw [hAeq]
    conv_rhs => rw [hAeq]
    have h1 : (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ) =
        U * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Uᴴ := by
      calc
        (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ)
            = U * Matrix.diagonal d₁ * (Uᴴ * U) * Matrix.diagonal d₂ * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Uᴴ := by
              rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h2 : (U * Matrix.diagonal d₂ * Uᴴ) * (U * Matrix.diagonal d₁ * Uᴴ) =
        U * (Matrix.diagonal d₂ * Matrix.diagonal d₁) * Uᴴ := by
      calc
        (U * Matrix.diagonal d₂ * Uᴴ) * (U * Matrix.diagonal d₁ * Uᴴ)
            = U * Matrix.diagonal d₂ * (Uᴴ * U) * Matrix.diagonal d₁ * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal d₂ * Matrix.diagonal d₁) * Uᴴ := by
              rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, h2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 2
    exact congr_arg Matrix.diagonal (funext fun a => mul_comm (d₁ a) (d₂ a))
  · simp

theorem self_mul_psdPseudoInv_mul_self {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    A * psdPseudoInv A * A = A := by
  let U : Matrix α α ℂ := (hA.eigenvectorUnitary : Matrix α α ℂ)
  obtain ⟨_, hUtU⟩ := unitary_mul_conjTranspose hA
  let d₁ : α → ℂ := fun a => (hA.eigenvalues a : ℂ)
  let d₂ : α → ℂ := fun a =>
    ((if hA.eigenvalues a = 0 then (0 : ℝ) else (hA.eigenvalues a)⁻¹ : ℝ) : ℂ)
  have hdef : psdPseudoInv A = U * Matrix.diagonal d₂ * Uᴴ := by
    unfold psdPseudoInv; simp [hA, U, d₂]
  have hAeq : A = U * Matrix.diagonal d₁ * Uᴴ := spectral_decomp_eq hA
  rw [hdef]
  conv_lhs => rw [hAeq]
  calc
    (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ) *
        (U * Matrix.diagonal d₁ * Uᴴ)
        = U * Matrix.diagonal d₁ * (Uᴴ * U) * Matrix.diagonal d₂ * (Uᴴ * U) *
            Matrix.diagonal d₁ * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d₁ * Matrix.diagonal d₂ * Matrix.diagonal d₁) * Uᴴ := by
          rw [hUtU, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal d₁ * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          refine congr_arg Matrix.diagonal (funext fun a => ?_)
          dsimp [d₁, d₂]
          split_ifs with h0
          · simp [h0]
          · norm_cast
            rw [mul_inv_cancel₀ h0, one_mul]
    _ = A := hAeq.symm

theorem psdPseudoInv_mul_self_mul_psdPseudoInv {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) :
    psdPseudoInv A * A * psdPseudoInv A = psdPseudoInv A := by
  unfold psdPseudoInv
  split_ifs with hA
  · let U : Matrix α α ℂ := (hA.eigenvectorUnitary : Matrix α α ℂ)
    obtain ⟨_, hUtU⟩ := unitary_mul_conjTranspose hA
    let d₁ : α → ℂ := fun a => (hA.eigenvalues a : ℂ)
    let d₂ : α → ℂ := fun a =>
      ((if hA.eigenvalues a = 0 then (0 : ℝ) else (hA.eigenvalues a)⁻¹ : ℝ) : ℂ)
    have hAeq : A = U * Matrix.diagonal d₁ * Uᴴ := spectral_decomp_eq hA
    change (U * Matrix.diagonal d₂ * Uᴴ) * A * (U * Matrix.diagonal d₂ * Uᴴ) =
      U * Matrix.diagonal d₂ * Uᴴ
    rw [hAeq]
    calc
      (U * Matrix.diagonal d₂ * Uᴴ) * (U * Matrix.diagonal d₁ * Uᴴ) *
          (U * Matrix.diagonal d₂ * Uᴴ)
          = U * Matrix.diagonal d₂ * (Uᴴ * U) * Matrix.diagonal d₁ * (Uᴴ * U) *
              Matrix.diagonal d₂ * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d₂ * Matrix.diagonal d₁ * Matrix.diagonal d₂) * Uᴴ := by
            rw [hUtU, Matrix.mul_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d₂ * Uᴴ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            refine congr_arg Matrix.diagonal (funext fun a => ?_)
            dsimp [d₁, d₂]
            split_ifs with h0
            · simp [h0]
            · norm_cast
              rw [inv_mul_cancel₀ h0, one_mul]
  · simp

private theorem star_sumElim_dotProduct_fromBlocks_mulVec {α β : Type*}
    [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix α β ℂ) (C : Matrix β β ℂ)
    (u : α → ℂ) (v : β → ℂ) :
    star (Sum.elim u v) ⬝ᵥ (Matrix.fromBlocks A B Bᴴ C).mulVec (Sum.elim u v) =
      star u ⬝ᵥ A.mulVec u + star u ⬝ᵥ B.mulVec v +
        star v ⬝ᵥ Bᴴ.mulVec u + star v ⬝ᵥ C.mulVec v := by
  have hinl : Sum.elim u v ∘ Sum.inl = u := funext fun _ => rfl
  have hinr : Sum.elim u v ∘ Sum.inr = v := funext fun _ => rfl
  simp only [Matrix.fromBlocks_mulVec, hinl, hinr, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.star_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private theorem star_mulVec_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℂ) (y : α → ℂ) (z : β → ℂ) :
    star (M.mulVec z) ⬝ᵥ y = star z ⬝ᵥ Mᴴ.mulVec y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- **Generalized Block-PSD Schur Complement Theorem**:
for any (possibly singular) `A : Matrix α α ℂ`, `B : Matrix α β ℂ`, and `C : Matrix β β ℂ`,
`Matrix.fromBlocks A B Bᴴ C` is positive semidefinite if and only if `A.PosSemidef`,
`A * psdPseudoInv A * B = B`, and `(C - Bᴴ * psdPseudoInv A * B).PosSemidef`. -/
theorem posSemidef_fromBlocks_iff_schur {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix α β ℂ) (C : Matrix β β ℂ) :
    (Matrix.fromBlocks A B Bᴴ C).PosSemidef ↔
      A.PosSemidef ∧ A * psdPseudoInv A * B = B ∧ (C - Bᴴ * psdPseudoInv A * B).PosSemidef := by
  constructor
  · intro hM
    have hA : A.PosSemidef := by
      refine posSemidef_of_dotProduct_mulVec_nonneg fun u => ?_
      have hquad := hM.dotProduct_mulVec_nonneg (Sum.elim u 0)
      rw [star_sumElim_dotProduct_fromBlocks_mulVec] at hquad
      simpa using hquad
    let P : Matrix α α ℂ := 1 - A * psdPseudoInv A
    have hPHerm : Pᴴ = P := by
      dsimp [P]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        (psdPseudoInv_isHermitian A).eq, hA.1.eq, ← mul_psdPseudoInv_comm]
    have hAP : A * P = 0 := by
      dsimp [P]
      rw [Matrix.mul_sub, Matrix.mul_one, mul_psdPseudoInv_comm A, ← Matrix.mul_assoc,
        self_mul_psdPseudoInv_mul_self hA.1, sub_self]
    have hB : A * psdPseudoInv A * B = B := by
      have hPB_re : ∀ (w : α → ℂ) (v : β → ℂ),
          (star (P.mulVec w) ⬝ᵥ B.mulVec v).re = 0 := by
        intro w v
        let z : ℂ := star (P.mulVec w) ⬝ᵥ B.mulVec v
        have hlin : ∀ t : ℝ, 0 ≤ 2 * t * z.re + (star v ⬝ᵥ C.mulVec v).re := by
          intro t
          let u : α → ℂ := ((t : ℝ) : ℂ) • P.mulVec w
          have hAu : A.mulVec u = 0 := by
            dsimp [u]
            rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAP, Matrix.zero_mulVec, smul_zero]
          have hnn := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg (Sum.elim u v))).1
          have hconj : star v ⬝ᵥ Bᴴ.mulVec (P.mulVec w) = star z := by
            dsimp [z]
            rw [← star_mulVec_dotProduct B (P.mulVec w) v]
            simp [dotProduct, mul_comm]
          have h1 : star u ⬝ᵥ B.mulVec v = (t : ℂ) * z := by
            have hsu : star u = ((t : ℝ) : ℂ) • star (P.mulVec w) := by
              ext i; simp [u]
            rw [hsu, smul_dotProduct, smul_eq_mul]
          have h2 : star v ⬝ᵥ Bᴴ.mulVec u = (t : ℂ) * star z := by
            have hu_eq : u = ((t : ℝ) : ℂ) • P.mulVec w := rfl
            rw [hu_eq, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hconj]
          rw [star_sumElim_dotProduct_fromBlocks_mulVec, hAu, dotProduct_zero, zero_add,
            h1, h2] at hnn
          simpa [Complex.add_re, Complex.mul_re, Complex.star_def, two_mul, add_mul,
            mul_assoc] using hnn
        by_contra hne
        let t₀ : ℝ := -((star v ⬝ᵥ C.mulVec v).re + 1) / (2 * z.re)
        have hbad := hlin t₀
        have hcalc : 2 * t₀ * z.re + (star v ⬝ᵥ C.mulVec v).re = -1 := by
          dsimp [t₀]
          have h2ne : 2 * z.re ≠ 0 := mul_ne_zero two_ne_zero hne
          calc
            2 * (-((star v ⬝ᵥ C.mulVec v).re + 1) / (2 * z.re)) * z.re +
                (star v ⬝ᵥ C.mulVec v).re
                = (-((star v ⬝ᵥ C.mulVec v).re + 1) / (2 * z.re)) * (2 * z.re) +
                    (star v ⬝ᵥ C.mulVec v).re := by ring
            _ = -((star v ⬝ᵥ C.mulVec v).re + 1) + (star v ⬝ᵥ C.mulVec v).re := by
                  rw [div_mul_cancel₀ _ h2ne]
            _ = -1 := by ring
        linarith
      have hPB_zero : ∀ (w : α → ℂ) (v : β → ℂ), star (P.mulVec w) ⬝ᵥ B.mulVec v = 0 := by
        intro w v
        apply Complex.ext
        · exact hPB_re w v
        · have him := hPB_re (Complex.I • w) v
          have hIw : star (P.mulVec (Complex.I • w)) ⬝ᵥ B.mulVec v =
              -Complex.I * (star (P.mulVec w) ⬝ᵥ B.mulVec v) := by
            have hst : star (P.mulVec (Complex.I • w)) = -Complex.I • star (P.mulVec w) := by
              rw [Matrix.mulVec_smul]
              ext i; simp
            rw [hst, smul_dotProduct, smul_eq_mul]
          rw [hIw] at him
          simpa [Complex.mul_re] using him
      have hPB_mat : P * B = 0 := by
        ext i j
        have h0 := hPB_zero (Pi.single i 1) (Pi.single j 1)
        have hval : star (P.mulVec (Pi.single i (1 : ℂ))) ⬝ᵥ B.mulVec (Pi.single j (1 : ℂ)) =
            (P * B) i j := by
          rw [star_mulVec_dotProduct P (B.mulVec (Pi.single j 1)) (Pi.single i 1), hPHerm,
            Matrix.mulVec_mulVec]
          simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        rwa [hval] at h0
      have hsub : B - A * psdPseudoInv A * B = 0 := by
        simpa [P, Matrix.sub_mul] using hPB_mat
      exact (sub_eq_zero.mp hsub).symm
    have hSchur : (C - Bᴴ * psdPseudoInv A * B).PosSemidef := by
      refine posSemidef_of_dotProduct_mulVec_nonneg fun v => ?_
      let u : α → ℂ := -((psdPseudoInv A * B).mulVec v)
      have hAu : A.mulVec u = -(B.mulVec v) := by
        dsimp [u]
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hB]
      have hBu : Bᴴ.mulVec u = -((Bᴴ * psdPseudoInv A * B).mulVec v) := by
        dsimp [u]
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      have hnn := hM.dotProduct_mulVec_nonneg (Sum.elim u v)
      rw [star_sumElim_dotProduct_fromBlocks_mulVec, hAu, hBu] at hnn
      have hEq : star u ⬝ᵥ -(B.mulVec v) + star u ⬝ᵥ B.mulVec v +
          star v ⬝ᵥ -((Bᴴ * psdPseudoInv A * B).mulVec v) + star v ⬝ᵥ C.mulVec v =
          star v ⬝ᵥ (C - Bᴴ * psdPseudoInv A * B).mulVec v := by
        rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_neg, dotProduct_neg]
        ring
      rwa [hEq] at hnn
    exact ⟨hA, hB, hSchur⟩
  · rintro ⟨hA, hB, hSchur⟩
    refine posSemidef_of_dotProduct_mulVec_nonneg fun x => ?_
    let u : α → ℂ := x ∘ Sum.inl
    let v : β → ℂ := x ∘ Sum.inr
    let w : α → ℂ := u + (psdPseudoInv A * B).mulVec v
    have hx : x = Sum.elim u v := by
      ext (i | j) <;> rfl
    have hBh : Bᴴ * psdPseudoInv A * A = Bᴴ := by
      have h1 : (A * psdPseudoInv A * B)ᴴ = Bᴴ := by rw [hB]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (psdPseudoInv_isHermitian A).eq,
        hA.1.eq] at h1
      exact (Matrix.mul_assoc _ _ _).trans h1
    have hAw : A.mulVec w = A.mulVec u + B.mulVec v := by
      dsimp [w]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hB]
    have hwA : star w ⬝ᵥ A.mulVec w =
        star u ⬝ᵥ A.mulVec u + star u ⬝ᵥ B.mulVec v +
          star v ⬝ᵥ Bᴴ.mulVec u + star v ⬝ᵥ (Bᴴ * psdPseudoInv A * B).mulVec v := by
      rw [hAw]
      dsimp [w]
      rw [star_add, add_dotProduct, dotProduct_add,
        star_mulVec_dotProduct (psdPseudoInv A * B) (A.mulVec u + B.mulVec v) v]
      have hK : (psdPseudoInv A * B)ᴴ = Bᴴ * psdPseudoInv A := by
        rw [Matrix.conjTranspose_mul, (psdPseudoInv_isHermitian A).eq]
      have hrhs : ((psdPseudoInv A * B)ᴴ).mulVec (A.mulVec u + B.mulVec v) =
          Bᴴ.mulVec u + (Bᴴ * psdPseudoInv A * B).mulVec v := by
        rw [hK, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          show Bᴴ * psdPseudoInv A * B = (Bᴴ * psdPseudoInv A) * B from rfl,
          show (Bᴴ * psdPseudoInv A) * A = Bᴴ from hBh]
      rw [hrhs, dotProduct_add]
      ring
    have hEq : star (Sum.elim u v) ⬝ᵥ (Matrix.fromBlocks A B Bᴴ C).mulVec (Sum.elim u v) =
        star w ⬝ᵥ A.mulVec w + star v ⬝ᵥ (C - Bᴴ * psdPseudoInv A * B).mulVec v := by
      rw [star_sumElim_dotProduct_fromBlocks_mulVec, hwA, Matrix.sub_mulVec, dotProduct_sub]
      ring
    rw [hx, hEq]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg w) (hSchur.dotProduct_mulVec_nonneg v)

/-! ### Section 2: General matrix-algebra congruences, trivial liftings, and Choi peel-off -/

/-- Matrix-algebra congruence `Y ↦ Φ(V Y Vᴴ)` between arbitrary finite matrix algebras. -/
def congruenceMap {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (V : Matrix m₁ m₂ ℂ)
    (Φ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Y := Φ (V * Y * Vᴴ)
  map_add' Y₁ Y₂ := by rw [Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' c Y := by rw [Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply]

@[simp]
theorem congruenceMap_apply {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (V : Matrix m₁ m₂ ℂ) (Φ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n n ℂ) (Y : Matrix m₂ m₂ ℂ) :
    congruenceMap V Φ Y = Φ (V * Y * Vᴴ) := rfl

theorem compressMap_congruenceMap {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] {k : ℕ}
    (V : Matrix m₁ m₂ ℂ) (W : Matrix m₂ (Fin k) ℂ)
    (Φ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n n ℂ) :
    compressMap W (congruenceMap V Φ) = compressMap (V * W) Φ := by
  ext Y j₁ j₂
  change Φ (V * (W * Y * Wᴴ) * Vᴴ) j₁ j₂ = Φ ((V * W) * Y * (V * W)ᴴ) j₁ j₂
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem choiMatrix_congruenceMap {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n]
    (V : Matrix m₁ m₂ ℂ) (Φ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choiMatrix (congruenceMap V Φ) =
      localCongruence Vᵀ (1 : Matrix n n ℂ) (choiMatrix Φ) := by
  ext ⟨r, j₁⟩ ⟨s, j₂⟩
  rw [choiMatrix_apply, congruenceMap_apply, apply_eq_sum_choiMatrix]
  have hsingle : ∀ i₁ i₂ : m₁,
      (V * Matrix.single r s (1 : ℂ) * Vᴴ) i₁ i₂ = V i₁ r * star (V i₂ s) := by
    intro i₁ i₂
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single s]
    · simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single r]
      · simp
      · intro a _ ha; simp [ha.symm]
      · intro h; exact absurd (Finset.mem_univ r) h
    · intro b _ hb
      have h0 : (∑ x : m₂, V i₁ x * (if r = x ∧ s = b then (1 : ℂ) else 0)) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [hb.symm]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ s) h
  simp_rw [hsingle]
  unfold localCongruence
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, star_mul']
  calc
    (∑ i₁ : m₁, ∑ i₂ : m₁, V i₁ r * star (V i₂ s) * choiMatrix Φ (i₁, j₁) (i₂, j₂))
        = ∑ i₂ : m₁, (∑ i₁ : m₁, V i₁ r * choiMatrix Φ (i₁, j₁) (i₂, j₂)) * star (V i₂ s) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₂ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i₁ _ => by ring
    _ = ∑ x : m₁ × n,
          (∑ y : m₁ × n, (V y.1 r * if j₁ = y.2 then (1 : ℂ) else 0) * choiMatrix Φ y x) *
            (star (V x.1 s) * star (if j₂ = x.2 then (1 : ℂ) else 0)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i₂ _ => ?_
          rw [Finset.sum_eq_single j₂]
          · simp only [↓reduceIte, star_one, mul_one]
            congr 1
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i₁ _ => ?_
            rw [Finset.sum_eq_single j₁]
            · simp
            · intro b₁ _ hb₁; simp [hb₁.symm]
            · intro h; exact absurd (Finset.mem_univ j₁) h
          · intro b₂ _ hb₂; simp [hb₂.symm]
          · intro h; exact absurd (Finset.mem_univ j₂) h

theorem isCompletelyPositive_congruenceMap {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n] [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n]
    (V : Matrix m₁ m₂ ℂ) {Φ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsCompletelyPositive Φ) :
    IsCompletelyPositive (congruenceMap V Φ) := by
  rw [isCompletelyPositive_iff_choiMatrix_posSemidef] at hΦ ⊢
  rw [choiMatrix_congruenceMap]
  exact localCongruence_posSemidef Vᵀ (1 : Matrix n n ℂ) hΦ

theorem isDecomposableMap_congruenceMap {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n] [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n]
    (V : Matrix m₁ m₂ ℂ) {Φ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsDecomposableMap Φ) :
    IsDecomposableMap (congruenceMap V Φ) := by
  rcases hΦ with ⟨Φ₁, Φ₂, hCP₁, hCP₂, rfl⟩
  refine ⟨congruenceMap V Φ₁, congruenceMap (Vᴴ)ᵀ Φ₂,
    isCompletelyPositive_congruenceMap V hCP₁,
    isCompletelyPositive_congruenceMap (Vᴴ)ᵀ hCP₂, ?_⟩
  ext Y j₁ j₂
  have hmat : (V * Y * Vᴴ)ᵀ = (Vᴴ)ᵀ * Yᵀ * ((Vᴴ)ᵀ)ᴴ := by
    ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, star_star]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  change Φ₁ (V * Y * Vᴴ) j₁ j₂ + Φ₂ (V * Y * Vᴴ)ᵀ j₁ j₂ =
    Φ₁ (V * Y * Vᴴ) j₁ j₂ + Φ₂ ((Vᴴ)ᵀ * Yᵀ * ((Vᴴ)ᵀ)ᴴ) j₁ j₂
  rw [hmat]

/-- Trivial zero-padded lifting `X ↦ κ(Eᴴ X E)` of a linear map `κ : M_{m'}(ℂ) →ₗ[ℂ] M_n(ℂ)`
along an injection `ι : m' ↪ m` (Yang–Leung–Tang 2016, Definition 2.4). -/
def trivialLift {m' m n : Type*} [Fintype m'] [Fintype m] [DecidableEq m]
    (ι : m' ↪ m) (κ : Matrix m' m' ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ :=
  congruenceMap (embedMatrix ι)ᴴ κ

@[simp]
theorem congruenceMap_embedMatrix_trivialLift {m' m n : Type*}
    [Fintype m'] [Fintype m] [DecidableEq m'] [DecidableEq m]
    (ι : m' ↪ m) (κ : Matrix m' m' ℂ →ₗ[ℂ] Matrix n n ℂ) :
    congruenceMap (embedMatrix ι) (trivialLift ι κ) = κ := by
  ext Y j₁ j₂
  change κ ((embedMatrix ι)ᴴ * (embedMatrix ι * Y * (embedMatrix ι)ᴴ) *
      ((embedMatrix ι)ᴴ)ᴴ) j₁ j₂ = κ Y j₁ j₂
  rw [Matrix.conjTranspose_conjTranspose]
  have h : (embedMatrix ι)ᴴ * (embedMatrix ι * Y * (embedMatrix ι)ᴴ) * embedMatrix ι =
      ((embedMatrix ι)ᴴ * embedMatrix ι) * Y * ((embedMatrix ι)ᴴ * embedMatrix ι) := by
    simp only [Matrix.mul_assoc]
  rw [h, conjTranspose_embedMatrix_mul_self, Matrix.one_mul, Matrix.mul_one]

theorem isDecomposableMap_trivialLift_iff {m' m n : Type*}
    [Fintype m'] [Fintype m] [Fintype n] [DecidableEq m'] [DecidableEq m] [DecidableEq n]
    (ι : m' ↪ m) (κ : Matrix m' m' ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsDecomposableMap (trivialLift ι κ) ↔ IsDecomposableMap κ := by
  constructor
  · intro h
    rw [← congruenceMap_embedMatrix_trivialLift ι κ]
    exact isDecomposableMap_congruenceMap (embedMatrix ι) h
  · exact isDecomposableMap_congruenceMap (embedMatrix ι)ᴴ

/-- The completely positive Choi peel-off component `Ψ` at coordinate `p : m`, with Choi blocks
`C_Ψ(i, j) = Φ(E_{i, p}) Φ(E_{p, p})⁺ Φ(E_{p, j})` (Yang–Leung–Tang 2016, Theorem 2.7). -/
noncomputable def choiPeelMap {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (p : m) :
    Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ :=
  mapOfChoi (Matrix.of fun q₁ q₂ =>
    (Φ (Matrix.single q₁.1 p 1) * psdPseudoInv (Φ (Matrix.single p p 1)) *
      Φ (Matrix.single p q₂.1 1)) q₁.2 q₂.2)

@[simp]
theorem choiPeelMap_single {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (p i j : m) :
    choiPeelMap Φ p (Matrix.single i j 1) =
      Φ (Matrix.single i p 1) * psdPseudoInv (Φ (Matrix.single p p 1)) *
        Φ (Matrix.single p j 1) := by
  ext a b
  rw [← choiMatrix_apply, choiPeelMap, choiMatrix_mapOfChoi]
  rfl

theorem apply_single_self_posSemidef_of_isKPositive {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m]
    {k : ℕ} (hk : 1 ≤ k) {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsKPositive k Φ) (p : m) :
    (Φ (Matrix.single p p 1)).PosSemidef := by
  have h1 : IsKPositive 1 Φ := isKPositive_anti hk hΦ
  have hquad := (isKPositive_iff_choiMatrix_dotProduct_nonneg 1 Φ).mp h1
  refine posSemidef_of_dotProduct_mulVec_nonneg fun v => ?_
  have hEq : star v ⬝ᵥ (Φ (Matrix.single p p 1)).mulVec v =
      star (vecTensor (Pi.single p (1 : ℂ)) v) ⬝ᵥ
        (choiMatrix Φ).mulVec (vecTensor (Pi.single p (1 : ℂ)) v) := by
    simp only [dotProduct, Matrix.mulVec, vecTensor_apply, Pi.star_apply, star_mul',
      Fintype.sum_prod_type, Pi.single_apply, apply_ite star, star_one, star_zero]
    symm
    rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte, one_mul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      congr 1
      rw [Finset.sum_eq_single p]
      · simp [choiMatrix]
      · intro i₂ _ hi₂; simp [hi₂]
      · intro h; exact absurd (Finset.mem_univ p) h
    · intro i₁ _ hi₁; simp [hi₁]
    · intro h; exact absurd (Finset.mem_univ p) h
  rw [hEq]
  exact hquad _ (hasSchmidtRankAtMost_vecTensor _ _)

theorem apply_single_conjTranspose_of_isKPositive {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m]
    {k : ℕ} (hk : 1 ≤ k) {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsKPositive k Φ) (i j : m) :
    (Φ (Matrix.single i j 1))ᴴ = Φ (Matrix.single j i 1) := by
  have hHerm := isHermitian_choiMatrix_of_isKPositive hk hΦ
  ext a b
  have h := congr_fun (congr_fun hHerm.eq (j, a)) (i, b)
  simpa [Matrix.conjTranspose_apply, choiMatrix] using h

theorem isCompletelyPositive_choiPeelMap {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {k : ℕ} (hk : 1 ≤ k) {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsKPositive k Φ) (p : m) :
    IsCompletelyPositive (choiPeelMap Φ p) := by
  rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiPeelMap, choiMatrix_mapOfChoi]
  have hApp := apply_single_self_posSemidef_of_isKPositive hk hΦ p
  have hPin := psdPseudoInv_posSemidef hApp
  refine posSemidef_of_dotProduct_mulVec_nonneg fun ξ => ?_
  let Pin : Matrix n n ℂ := psdPseudoInv (Φ (Matrix.single p p 1))
  let w : n → ℂ := ∑ j : m, (Φ (Matrix.single p j 1)).mulVec (fun b => ξ (j, b))
  have hEq : star ξ ⬝ᵥ (Matrix.of fun q₁ q₂ : m × n =>
      (Φ (Matrix.single q₁.1 p 1) * Pin * Φ (Matrix.single p q₂.1 1)) q₁.2 q₂.2).mulVec ξ =
      star w ⬝ᵥ Pin.mulVec w := by
    have hst : ∀ i : m, ∀ a c : n,
        Φ (Matrix.single i p 1) a c = star (Φ (Matrix.single p i 1) c a) := by
      intro i a c
      have := congr_fun (congr_fun (apply_single_conjTranspose_of_isKPositive hk hΦ p i) a) c
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hL : star ξ ⬝ᵥ (Matrix.of fun q₁ q₂ : m × n =>
        (Φ (Matrix.single q₁.1 p 1) * Pin * Φ (Matrix.single p q₂.1 1)) q₁.2 q₂.2).mulVec ξ =
        ∑ i : m, ∑ a : n, ∑ j : m, ∑ b : n, ∑ d : n, ∑ c : n,
          star (ξ (i, a)) * (star (Φ (Matrix.single p i 1) c a) * Pin c d *
            Φ (Matrix.single p j 1) d b * ξ (j, b)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Matrix.mul_apply, Pi.star_apply,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum, hst]
    have hR : star w ⬝ᵥ Pin.mulVec w =
        ∑ c : n, ∑ i : m, ∑ a : n, ∑ d : n, ∑ j : m, ∑ b : n,
          star (Φ (Matrix.single p i 1) c a) * star (ξ (i, a)) *
            (Pin c d * (Φ (Matrix.single p j 1) d b * ξ (j, b))) := by
      simp only [dotProduct, Matrix.mulVec, w, Finset.sum_apply, Pi.star_apply, star_sum,
        star_mul']
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hL, hR]
    calc
      (∑ i : m, ∑ a : n, ∑ j : m, ∑ b : n, ∑ d : n, ∑ c : n,
        star (ξ (i, a)) * (star (Φ (Matrix.single p i 1) c a) * Pin c d *
          Φ (Matrix.single p j 1) d b * ξ (j, b)))
          = ∑ i : m, ∑ a : n, ∑ c : n, ∑ d : n, ∑ j : m, ∑ b : n,
              star (Φ (Matrix.single p i 1) c a) * star (ξ (i, a)) *
                (Pin c d * (Φ (Matrix.single p j 1) d b * ξ (j, b))) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
            calc
              (∑ j : m, ∑ b : n, ∑ d : n, ∑ c : n, _)
                  = ∑ j : m, ∑ d : n, ∑ c : n, ∑ b : n,
                      star (Φ (Matrix.single p i 1) c a) * star (ξ (i, a)) *
                        (Pin c d * (Φ (Matrix.single p j 1) d b * ξ (j, b))) := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun d _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun c _ =>
                      Finset.sum_congr rfl fun b _ => by ring
              _ = ∑ d : n, ∑ c : n, ∑ j : m, ∑ b : n, _ := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
              _ = ∑ c : n, ∑ d : n, ∑ j : m, ∑ b : n, _ := Finset.sum_comm
      _ = ∑ c : n, ∑ i : m, ∑ a : n, ∑ d : n, ∑ j : m, ∑ b : n, _ := by
            calc
              (∑ i : m, ∑ a : n, ∑ c : n, _)
                  = ∑ i : m, ∑ c : n, ∑ a : n, _ :=
                    Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ c : n, ∑ i : m, ∑ a : n, _ := Finset.sum_comm
  rw [hEq]
  exact hPin.dotProduct_mulVec_nonneg w

@[simp]
theorem choiPeelMap_single_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {k : ℕ} (hk : 1 ≤ k) {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsKPositive k Φ) (p : m) :
    choiPeelMap Φ p (Matrix.single p p 1) = Φ (Matrix.single p p 1) := by
  rw [choiPeelMap_single]
  exact self_mul_psdPseudoInv_mul_self (apply_single_self_posSemidef_of_isKPositive hk hΦ p).1

/-- Core augmented `(1 + r) × (1 + r)` block-Choi Schur identity connecting `compressMap V Φ` and
`compressMap V (choiPeelMap Φ p)` via `Matrix.fromBlocks`. -/
private theorem posSemidef_augmented_choi_blocks {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {r : ℕ} {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsKPositive (r + 1) Φ) (p : m) (V : Matrix m (Fin r) ℂ) :
    let App : Matrix n n ℂ := Φ (Matrix.single p p 1)
    let B : Matrix n (Fin r × n) ℂ := fun a q =>
      ∑ i₂ : m, star (V i₂ q.1) * Φ (Matrix.single p i₂ 1) a q.2
    let C : Matrix (Fin r × n) (Fin r × n) ℂ := choiMatrix (compressMap V Φ)
    App.PosSemidef ∧ App * psdPseudoInv App * B = B ∧
      (C - choiMatrix (compressMap V (choiPeelMap Φ p))).PosSemidef := by
  intro App B C
  have hk1 : 1 ≤ r + 1 := Nat.le_add_left 1 r
  let W : Matrix m (Fin (r + 1)) ℂ := fun i => Fin.cases (if i = p then (1 : ℂ) else 0) (V i)
  have hCPW : IsCompletelyPositive (compressMap W Φ) :=
    (isKPositive_iff_forall_compressMap_isCompletelyPositive (r + 1) Φ).mp hΦ W
  have hMW : (choiMatrix (compressMap W Φ)).PosSemidef :=
    (isCompletelyPositive_iff_choiMatrix_posSemidef _).mp hCPW
  let e : n ⊕ (Fin r × n) → Fin (r + 1) × n
    | Sum.inl a => (0, a)
    | Sum.inr (s, b) => (s.succ, b)
  have hSub : ((choiMatrix (compressMap W Φ)).submatrix e e).PosSemidef := hMW.submatrix e
  have hEntry : ∀ (s₁ s₂ : Fin (r + 1)) (j₁ j₂ : n),
      choiMatrix (compressMap W Φ) (s₁, j₁) (s₂, j₂) =
        ∑ i₁ : m, ∑ i₂ : m, W i₁ s₁ * star (W i₂ s₂) * Φ (Matrix.single i₁ i₂ 1) j₁ j₂ := by
    intro s₁ s₂ j₁ j₂
    rw [choiMatrix_compressMap]
    unfold localCongruence
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply, Matrix.one_apply, star_mul', Fintype.sum_prod_type]
    calc
      (∑ i₂ : m, ∑ b₂ : n,
        (∑ i₁ : m, ∑ b₁ : n, (W i₁ s₁ * if j₁ = b₁ then (1 : ℂ) else 0) *
          choiMatrix Φ (i₁, b₁) (i₂, b₂)) *
        (star (W i₂ s₂) * star (if j₂ = b₂ then (1 : ℂ) else 0)))
          = ∑ i₂ : m, (∑ i₁ : m, W i₁ s₁ * choiMatrix Φ (i₁, j₁) (i₂, j₂)) * star (W i₂ s₂) := by
            refine Finset.sum_congr rfl fun i₂ _ => ?_
            rw [Finset.sum_eq_single j₂]
            · simp only [↓reduceIte, star_one, mul_one]
              congr 1
              refine Finset.sum_congr rfl fun i₁ _ => ?_
              rw [Finset.sum_eq_single j₁]
              · simp
              · intro b₁ _ hb₁; simp [hb₁.symm]
              · intro h; exact absurd (Finset.mem_univ j₁) h
            · intro b₂ _ hb₂; simp [hb₂.symm]
            · intro h; exact absurd (Finset.mem_univ j₂) h
      _ = ∑ i₁ : m, ∑ i₂ : m, W i₁ s₁ * star (W i₂ s₂) * Φ (Matrix.single i₁ i₂ 1) j₁ j₂ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i₁ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i₂ _ => by simp [choiMatrix]; ring
  have hBlocks : (choiMatrix (compressMap W Φ)).submatrix e e =
      Matrix.fromBlocks App B Bᴴ C := by
    ext (a₁ | ⟨s₁, b₁⟩) (a₂ | ⟨s₂, b₂⟩)
    · -- Top-left `n × n` block
      change choiMatrix (compressMap W Φ) (0, a₁) (0, a₂) = App a₁ a₂
      rw [hEntry]
      simp only [W, Fin.cases_zero]
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single p]
        · simp [App]
        · intro i₂ _ hi₂; simp [hi₂]
        · intro h; exact absurd (Finset.mem_univ p) h
      · intro i₁ _ hi₁; simp [hi₁]
      · intro h; exact absurd (Finset.mem_univ p) h
    · -- Top-right `n × (Fin r × n)` block
      change choiMatrix (compressMap W Φ) (0, a₁) (s₂.succ, b₂) = B a₁ (s₂, b₂)
      rw [hEntry]
      simp only [W, Fin.cases_zero, Fin.cases_succ]
      rw [Finset.sum_eq_single p]
      · simp [B]
      · intro i₁ _ hi₁; simp [hi₁]
      · intro h; exact absurd (Finset.mem_univ p) h
    · -- Bottom-left `(Fin r × n) × n` block
      change choiMatrix (compressMap W Φ) (s₁.succ, b₁) (0, a₂) = Bᴴ (s₁, b₁) a₂
      rw [hEntry]
      have hBL : Bᴴ (s₁, b₁) a₂ =
          ∑ i₁ : m, V i₁ s₁ * star (Φ (Matrix.single p i₁ 1) a₂ b₁) := by
        change star (B a₂ (s₁, b₁)) = _
        simp only [B, star_sum, star_mul', star_star]
      rw [hBL]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_eq_single p]
      · have hW1 : W i₁ s₁.succ = V i₁ s₁ := rfl
        have hW0 : W p 0 = 1 := by simp [W]
        rw [hW1, hW0, star_one, mul_one]
        have hst := congr_fun (congr_fun (apply_single_conjTranspose_of_isKPositive hk1 hΦ p i₁) b₁) a₂
        simpa [Matrix.conjTranspose_apply] using congr_arg (V i₁ s₁ * ·) hst.symm
      · intro i₂ _ hi₂
        have hW0 : W i₂ 0 = 0 := by simp [W, hi₂]
        rw [hW0, star_zero, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ p) h
    · -- Bottom-right `(Fin r × n) × (Fin r × n)` block
      change choiMatrix (compressMap W Φ) (s₁.succ, b₁) (s₂.succ, b₂) = C (s₁, b₁) (s₂, b₂)
      rw [hEntry]
      have hCR : C (s₁, b₁) (s₂, b₂) =
          ∑ i₁ : m, ∑ i₂ : m, (V * Matrix.single s₁ s₂ (1 : ℂ) * Vᴴ) i₁ i₂ *
            Φ (Matrix.single i₁ i₂ 1) b₁ b₂ := by
        dsimp only [C]
        rw [choiMatrix_apply, compressMap_apply, apply_eq_sum_choiMatrix]
        simp only [choiMatrix_apply]
      rw [hCR]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
      have hV : (V * Matrix.single s₁ s₂ (1 : ℂ) * Vᴴ) i₁ i₂ = V i₁ s₁ * star (V i₂ s₂) := by
        simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
        rw [Finset.sum_eq_single s₂]
        · simp only [mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single s₁]
          · simp
          · intro x _ hx; simp [hx.symm]
          · intro h; exact absurd (Finset.mem_univ s₁) h
        · intro y _ hy
          have h0 : (∑ x : Fin r, V i₁ x * (if s₁ = x ∧ s₂ = y then (1 : ℂ) else 0)) = 0 :=
            Finset.sum_eq_zero fun x _ => by simp [hy.symm]
          rw [h0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ s₂) h
      have hW1 : W i₁ s₁.succ = V i₁ s₁ := rfl
      have hW2 : W i₂ s₂.succ = V i₂ s₂ := rfl
      rw [hV, hW1, hW2]
  rw [hBlocks] at hSub
  obtain ⟨hApp, hB, hSchur⟩ := (posSemidef_fromBlocks_iff_schur App B C).mp hSub
  have hPeelEq : Bᴴ * psdPseudoInv App * B = choiMatrix (compressMap V (choiPeelMap Φ p)) := by
    ext ⟨s₁, b₁⟩ ⟨s₂, b₂⟩
    have hRHS : choiMatrix (compressMap V (choiPeelMap Φ p)) (s₁, b₁) (s₂, b₂) =
        ∑ i₁ : m, ∑ i₂ : m, (V * Matrix.single s₁ s₂ (1 : ℂ) * Vᴴ) i₁ i₂ *
          (Φ (Matrix.single i₁ p 1) * psdPseudoInv App * Φ (Matrix.single p i₂ 1)) b₁ b₂ := by
      rw [choiMatrix_apply, compressMap_apply, apply_eq_sum_choiMatrix]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
      rw [choiMatrix_apply, choiPeelMap_single]
    rw [hRHS]
    have hV : ∀ i₁ i₂ : m,
        (V * Matrix.single s₁ s₂ (1 : ℂ) * Vᴴ) i₁ i₂ = V i₁ s₁ * star (V i₂ s₂) := by
      intro i₁ i₂
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single s₂]
      · simp only [mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single s₁]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ s₁) h
      · intro y _ hy
        have h0 : (∑ x : Fin r, V i₁ x * (if s₁ = x ∧ s₂ = y then (1 : ℂ) else 0)) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [hy.symm]
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ s₂) h
    have hst : ∀ i₁ : m, ∀ a : n,
        star (Φ (Matrix.single p i₁ 1) a b₁) = Φ (Matrix.single i₁ p 1) b₁ a := by
      intro i₁ a
      have := congr_fun (congr_fun (apply_single_conjTranspose_of_isKPositive hk1 hΦ p i₁) b₁) a
      simpa [Matrix.conjTranspose_apply] using this
    have hLHS : (Bᴴ * psdPseudoInv App * B) (s₁, b₁) (s₂, b₂) =
        ∑ d : n, ∑ c : n, ∑ i₁ : m, ∑ i₂ : m,
          V i₁ s₁ * Φ (Matrix.single i₁ p 1) b₁ c * psdPseudoInv App c d *
            (star (V i₂ s₂) * Φ (Matrix.single p i₂ 1) d b₂) := by
      change ∑ d : n, (∑ c : n, star (B c (s₁, b₁)) * psdPseudoInv App c d) * B d (s₂, b₂) = _
      dsimp only [B]
      simp only [star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ => by rw [hst]
    have hRHS2 : (∑ i₁ : m, ∑ i₂ : m, (V * Matrix.single s₁ s₂ (1 : ℂ) * Vᴴ) i₁ i₂ *
        (Φ (Matrix.single i₁ p 1) * psdPseudoInv App * Φ (Matrix.single p i₂ 1)) b₁ b₂) =
        ∑ i₁ : m, ∑ i₂ : m, ∑ d : n, ∑ c : n,
          V i₁ s₁ * star (V i₂ s₂) *
            (Φ (Matrix.single i₁ p 1) b₁ c * psdPseudoInv App c d *
              Φ (Matrix.single p i₂ 1) d b₂) := by
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
      rw [hV]
      change V i₁ s₁ * star (V i₂ s₂) *
          (∑ d : n, (∑ c : n, Φ (Matrix.single i₁ p 1) b₁ c * psdPseudoInv App c d) *
            Φ (Matrix.single p i₂ 1) d b₂) = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
    rw [hLHS, hRHS2]
    calc
      (∑ d : n, ∑ c : n, ∑ i₁ : m, ∑ i₂ : m,
        V i₁ s₁ * Φ (Matrix.single i₁ p 1) b₁ c * psdPseudoInv App c d *
          (star (V i₂ s₂) * Φ (Matrix.single p i₂ 1) d b₂))
          = ∑ d : n, ∑ i₁ : m, ∑ i₂ : m, ∑ c : n,
              V i₁ s₁ * star (V i₂ s₂) *
                (Φ (Matrix.single i₁ p 1) b₁ c * psdPseudoInv App c d *
                  Φ (Matrix.single p i₂ 1) d b₂) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            calc
              (∑ c : n, ∑ i₁ : m, ∑ i₂ : m, _)
                  = ∑ i₁ : m, ∑ c : n, ∑ i₂ : m, _ := Finset.sum_comm
              _ = ∑ i₁ : m, ∑ i₂ : m, ∑ c : n, _ :=
                    Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
                    Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ i₁ : m, ∑ i₂ : m, ∑ d : n, ∑ c : n, _ := by
            calc
              (∑ d : n, ∑ i₁ : m, ∑ i₂ : m, _)
                  = ∑ i₁ : m, ∑ d : n, ∑ i₂ : m, _ := Finset.sum_comm
              _ = ∑ i₁ : m, ∑ i₂ : m, ∑ d : n, _ :=
                    Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
  rw [hPeelEq] at hSchur
  exact ⟨hApp, hB, hSchur⟩

theorem choiPeelMap_single_row {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {k : ℕ} (hk : 2 ≤ k) {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsKPositive k Φ) (p j : m) :
    choiPeelMap Φ p (Matrix.single p j 1) = Φ (Matrix.single p j 1) := by
  have h2 : IsKPositive (1 + 1) Φ := isKPositive_anti hk hΦ
  let V : Matrix m (Fin 1) ℂ := fun i _ => if i = j then (1 : ℂ) else 0
  obtain ⟨_, hB, _⟩ := posSemidef_augmented_choi_blocks h2 p V
  rw [choiPeelMap_single]
  ext a b
  have h := congr_fun (congr_fun hB a) (0, b)
  have hV : ∀ c : n, (∑ i₂ : m, star (V i₂ 0) * Φ (Matrix.single p i₂ 1) c b) =
      Φ (Matrix.single p j 1) c b := by
    intro c
    rw [Finset.sum_eq_single j]
    · simp [V]
    · intro i₂ _ hi₂; simp [V, hi₂]
    · intro h'; exact absurd (Finset.mem_univ j) h'
  let Bmat : Matrix n (Fin 1 × n) ℂ := fun a₁ q =>
    ∑ i₂ : m, star (V i₂ q.1) * Φ (Matrix.single p i₂ 1) a₁ q.2
  have hB' : (Φ (Matrix.single p p 1) * psdPseudoInv (Φ (Matrix.single p p 1)) * Bmat) a (0, b) =
      Bmat a (0, b) := h
  have hL : (Φ (Matrix.single p p 1) * psdPseudoInv (Φ (Matrix.single p p 1)) * Bmat) a (0, b) =
      (Φ (Matrix.single p p 1) * psdPseudoInv (Φ (Matrix.single p p 1)) *
        Φ (Matrix.single p j 1)) a b := by
    change ∑ c : n, (Φ (Matrix.single p p 1) * psdPseudoInv (Φ (Matrix.single p p 1))) a c *
        Bmat c (0, b) =
      ∑ c : n, (Φ (Matrix.single p p 1) * psdPseudoInv (Φ (Matrix.single p p 1))) a c *
        Φ (Matrix.single p j 1) c b
    refine Finset.sum_congr rfl fun c _ => ?_
    change _ * (∑ i₂ : m, star (V i₂ 0) * Φ (Matrix.single p i₂ 1) c b) = _
    rw [hV c]
  have hR : Bmat a (0, b) = Φ (Matrix.single p j 1) a b := hV a
  rw [← hL, hB', hR]

theorem choiPeelMap_single_col {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {k : ℕ} (hk : 2 ≤ k) {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsKPositive k Φ) (p i : m) :
    choiPeelMap Φ p (Matrix.single i p 1) = Φ (Matrix.single i p 1) := by
  have hk1 : 1 ≤ k := by omega
  have hrow := choiPeelMap_single_row hk hΦ p i
  have h1 : (choiPeelMap Φ p (Matrix.single p i 1))ᴴ = (Φ (Matrix.single p i 1))ᴴ :=
    congr_arg Matrix.conjTranspose hrow
  rw [apply_single_conjTranspose_of_isKPositive hk1 hΦ p i] at h1
  have hpeel_st : (choiPeelMap Φ p (Matrix.single p i 1))ᴴ =
      choiPeelMap Φ p (Matrix.single i p 1) := by
    rw [choiPeelMap_single, choiPeelMap_single, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, (psdPseudoInv_isHermitian _).eq,
      apply_single_conjTranspose_of_isKPositive hk1 hΦ p i,
      apply_single_conjTranspose_of_isKPositive hk1 hΦ p p, Matrix.mul_assoc]
  rwa [hpeel_st] at h1

/-- **Choi–Yang–Leung–Tang `(r + 1)`-Positive Peel-Off Decomposition Theorem**
(Yang–Leung–Tang 2016, Theorem 2.7):
for any `(r + 1)`-positive linear map `Φ : M_m(ℂ) →ₗ[ℂ] M_n(ℂ)` (`1 ≤ r`), any coordinate `p : m`,
and any complementary embedding `ι : m' ↪ m` covering `{i : m | i ≠ p}`, setting
`κ := congruenceMap (embedMatrix ι) (Φ - choiPeelMap Φ p)` yields an exact decomposition
`Φ = choiPeelMap Φ p + trivialLift ι κ` where `choiPeelMap Φ p` is completely positive,
`choiPeelMap Φ p (E_{p, p}) = Φ(E_{p, p})`, and `κ : M_{m'}(ℂ) →ₗ[ℂ] M_n(ℂ)` is `r`-positive. -/
theorem choi_peelOff_kPositive {m' m n : Type*}
    [Fintype m'] [Fintype m] [Fintype n] [DecidableEq m'] [DecidableEq m] [DecidableEq n]
    {r : ℕ} (hr : 1 ≤ r) {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsKPositive (r + 1) Φ) (p : m) (ι : m' ↪ m)
    (hcover : ∀ i : m, i ≠ p → i ∈ Set.range ι) :
    let κ : Matrix m' m' ℂ →ₗ[ℂ] Matrix n n ℂ :=
      congruenceMap (embedMatrix ι) (Φ - choiPeelMap Φ p)
    IsCompletelyPositive (choiPeelMap Φ p) ∧
      choiPeelMap Φ p (Matrix.single p p 1) = Φ (Matrix.single p p 1) ∧
      IsKPositive r κ ∧
      Φ = choiPeelMap Φ p + trivialLift ι κ := by
  intro κ
  have hk1 : 1 ≤ r + 1 := by omega
  have hk2 : 2 ≤ r + 1 := by omega
  refine ⟨isCompletelyPositive_choiPeelMap hk1 hΦ p,
    choiPeelMap_single_self hk1 hΦ p, ?_, ?_⟩
  · -- `IsKPositive r κ`
    rw [isKPositive_iff_forall_compressMap_isCompletelyPositive]
    intro V'
    rw [isCompletelyPositive_iff_choiMatrix_posSemidef]
    have hcomp : compressMap V' κ =
        compressMap (embedMatrix ι * V') Φ -
          compressMap (embedMatrix ι * V') (choiPeelMap Φ p) := by
      have h1 : compressMap V' κ = compressMap (embedMatrix ι * V') (Φ - choiPeelMap Φ p) :=
        compressMap_congruenceMap (embedMatrix ι) V' (Φ - choiPeelMap Φ p)
      rw [h1]
      ext Y j₁ j₂
      simp [compressMap]
    have hchoi : choiMatrix (compressMap V' κ) =
        choiMatrix (compressMap (embedMatrix ι * V') Φ) -
          choiMatrix (compressMap (embedMatrix ι * V') (choiPeelMap Φ p)) := by
      rw [hcomp]
      ext ⟨s₁, b₁⟩ ⟨s₂, b₂⟩
      simp [choiMatrix_apply]
    rw [hchoi]
    exact (posSemidef_augmented_choi_blocks hΦ p (embedMatrix ι * V')).2.2
  · -- `Φ = choiPeelMap Φ p + trivialLift ι κ`
    classical
    apply_fun choiMatrix using fun Ψ₁ Ψ₂ h => by
      rw [← mapOfChoi_choiMatrix Ψ₁, ← mapOfChoi_choiMatrix Ψ₂, h]
    let E : Matrix m m' ℂ := embedMatrix ι
    let P_proj : Matrix m m ℂ := E * Eᴴ
    have hEE : ∀ u v : m, P_proj u v =
        if u = v ∧ u ∈ Set.range ι then (1 : ℂ) else 0 := by
      intro u v
      simp only [P_proj, E, embedMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
        apply_ite star, star_one, star_zero]
      by_cases huv : u = v
      · subst huv
        by_cases hmem : u ∈ Set.range ι
        · rcases hmem with ⟨k₀, rfl⟩
          rw [Finset.sum_eq_single k₀]
          · simp
          · intro k₁ _ hk₁
            have hne : ι k₁ ≠ ι k₀ := fun h => hk₁ (ι.injective h)
            simp [hne]
          · intro h'; exact absurd (Finset.mem_univ k₀) h'
        · simp only [true_and, hmem, ↓reduceIte]
          refine Finset.sum_eq_zero fun k₁ _ => ?_
          have hne : ι k₁ ≠ u := fun h => hmem ⟨k₁, h⟩
          simp [hne]
      · simp only [huv, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun k₁ _ => ?_
        by_cases h1 : ι k₁ = u
        · simp [h1, huv]
        · simp [h1]
    have hP_single : ∀ i' j' : m,
        P_proj * Matrix.single i' j' (1 : ℂ) * P_projᴴ =
          if i' ∈ Set.range ι ∧ j' ∈ Set.range ι then Matrix.single i' j' 1 else 0 := by
      intro i' j'
      have hPh : P_projᴴ = P_proj := by
        dsimp [P_proj]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [hPh]
      ext x y
      simp only [Matrix.mul_apply, hEE]
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single x]
        · by_cases hx : x = i' <;> by_cases hy : y = j'
          · subst hx; subst hy
            by_cases hi' : x ∈ Set.range ι <;> by_cases hj' : y ∈ Set.range ι <;> simp [hi', hj']
          · have h0 : Matrix.single i' j' (1 : ℂ) x y = 0 := by
              have hnot : ¬ (i' = x ∧ j' = y) := fun h => hy h.2.symm
              rw [Matrix.single_apply]; simp [hnot]
            split_ifs <;> simp [h0]
          · have h0 : Matrix.single i' j' (1 : ℂ) x y = 0 := by
              have hnot : ¬ (i' = x ∧ j' = y) := fun h => hx h.1.symm
              rw [Matrix.single_apply]; simp [hnot]
            split_ifs <;> simp [h0]
          · have h0 : Matrix.single i' j' (1 : ℂ) x y = 0 := by
              have hnot : ¬ (i' = x ∧ j' = y) := fun h => hx h.1.symm
              rw [Matrix.single_apply]; simp [hnot]
            split_ifs <;> simp [h0]
        · intro z _ hz; simp [hz.symm]
        · intro h'; exact absurd (Finset.mem_univ x) h'
      · intro w _ hw; simp [hw]
      · intro h'; exact absurd (Finset.mem_univ y) h'
    have hsingle_eq : ∀ i j : m,
        Φ (Matrix.single i j 1) =
          choiPeelMap Φ p (Matrix.single i j 1) + trivialLift ι κ (Matrix.single i j 1) := by
      intro i j
      have hlift : trivialLift ι κ (Matrix.single i j 1) =
          (Φ - choiPeelMap Φ p) (P_proj * Matrix.single i j 1 * P_projᴴ) := by
        dsimp [trivialLift, κ, P_proj, E]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hlift, hP_single i j]
      by_cases hip : i = p
      · rw [hip]
        split_ifs
        · simp [choiPeelMap_single_row hk2 hΦ p j]
        · simp [choiPeelMap_single_row hk2 hΦ p j]
      · by_cases hjp : j = p
        · rw [hjp]
          split_ifs
          · simp [choiPeelMap_single_col hk2 hΦ p i]
          · simp [choiPeelMap_single_col hk2 hΦ p i]
        · have hcond : i ∈ Set.range ι ∧ j ∈ Set.range ι := ⟨hcover i hip, hcover j hjp⟩
          simp [hcond]
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [choiMatrix_apply, choiMatrix_apply, LinearMap.add_apply, hsingle_eq i j, Matrix.add_apply]

/-! ### Section 3: `Fin (d + 1)` dimension-drop theorem -/

/-- Decomposability is closed under addition. -/
theorem isDecomposableMap_add {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {Φ Ψ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsDecomposableMap Φ) (hΨ : IsDecomposableMap Ψ) :
    IsDecomposableMap (Φ + Ψ) := by
  rw [isDecomposableMap_iff_exists_posSemidef] at hΦ hΨ ⊢
  rcases hΦ with ⟨P₁, Q₁, hP₁, hQ₁, hC₁⟩
  rcases hΨ with ⟨P₂, Q₂, hP₂, hQ₂, hC₂⟩
  refine ⟨P₁ + P₂, Q₁ + Q₂, hP₁.add hP₂, hQ₁.add hQ₂, ?_⟩
  rw [choiMatrix_add, hC₁, hC₂]
  ext p q; simp [partialTransposeA]; ring

theorem isDecomposableMap_of_isCompletelyPositive {m n : Type*} [Fintype m] [Fintype n]
    {Ψ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΨ : IsCompletelyPositive Ψ) :
    IsDecomposableMap Ψ :=
  ⟨Ψ, 0, hΨ, fun _ _ _ => Matrix.PosSemidef.zero, by ext X i j; simp⟩

private theorem mem_range_castSuccEmb_of_ne_last {d : ℕ} {i : Fin (d + 1)}
    (hi : i ≠ Fin.last d) :
    i ∈ Set.range (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)) := by
  refine ⟨⟨i.1, ?_⟩, Fin.ext rfl⟩
  have hle : i.1 ≤ d := Nat.le_of_lt_succ i.2
  exact lt_of_le_of_ne hle fun h => hi (Fin.ext h)

/-- **Abstract Yang–Leung–Tang Dimension-Drop Theorem** (Yang–Leung–Tang 2016, Theorem 3.2):
if every `1`-positive linear map `M_d(ℂ) →ₗ[ℂ] M_n(ℂ)` is decomposable, then every `2`-positive
linear map `M_{d+1}(ℂ) →ₗ[ℂ] M_n(ℂ)` is decomposable (and consequently every `(d + 1) ⊗ n` PPT
operator lies in `InSchmidtCone 2`). -/
theorem twoPositive_decomposable_of_onePositive_decomposable {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (h1 : ∀ κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ,
      IsKPositive 1 κ → IsDecomposableMap κ) :
    (∀ Φ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix n n ℂ,
      IsKPositive 2 Φ → IsDecomposableMap Φ) ∧
      (∀ ρ : Matrix (Fin (d + 1) × n) (Fin (d + 1) × n) ℂ, IsPPT ρ → InSchmidtCone 2 ρ) := by
  have hMap : ∀ Φ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix n n ℂ,
      IsKPositive 2 Φ → IsDecomposableMap Φ := by
    intro Φ hΦ
    obtain ⟨hCP, _, hκ1, hEq⟩ :=
      choi_peelOff_kPositive (le_refl 1) hΦ (Fin.last d) Fin.castSuccEmb
        (fun _ hi => mem_range_castSuccEmb_of_ne_last hi)
    rw [hEq]
    exact isDecomposableMap_add (isDecomposableMap_of_isCompletelyPositive hCP)
      ((isDecomposableMap_trivialLift_iff Fin.castSuccEmb _).mpr (h1 _ hκ1))
  exact ⟨hMap,
    (forall_isKPositive_isDecomposableMap_iff_forall_isPPT_inSchmidtCone
      (by decide : 1 ≤ 2)).mp hMap⟩

/-! ### Section 4: Unitary basis alignment -/

/-- Complex pseudo-reflection aligning `Pi.single (Fin.last d) 1` to the unit normalization of any
nonzero vector `v : Fin (d + 1) → ℂ`. -/
theorem exists_unitary_mulVec_single_last {d : ℕ}
    {v : Fin (d + 1) → ℂ} (hv : v ≠ 0) :
    ∃ (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (nv : ℝ),
      0 < nv ∧
      U * Uᴴ = 1 ∧
      Uᴴ * U = 1 ∧
      U.mulVec (Pi.single (Fin.last d) (1 : ℂ)) = ((nv⁻¹ : ℝ) : ℂ) • v ∧
      U * Matrix.single (Fin.last d) (Fin.last d) (1 : ℂ) * Uᴴ =
        (((nv ^ 2)⁻¹ : ℝ) : ℂ) • pureProj v := by
  let s : ℝ := ∑ i : Fin (d + 1), Complex.normSq (v i)
  have hs_pos : 0 < s := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _) ?_
    intro h0
    apply hv
    ext i
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp h0.symm i
        (Finset.mem_univ i))
  let nv : ℝ := Real.sqrt s
  have hnv_pos : 0 < nv := Real.sqrt_pos.mpr hs_pos
  have hnv_ne : nv ≠ 0 := ne_of_gt hnv_pos
  have hnv_sq : nv ^ 2 = s := Real.sq_sqrt (le_of_lt hs_pos)
  let e₀ : Fin (d + 1) → ℂ := Pi.single (Fin.last d) (1 : ℂ)
  let cInv : ℂ := ((nv⁻¹ : ℝ) : ℂ)
  let u₀ : Fin (d + 1) → ℂ := cInv • v
  have he₀_norm : star e₀ ⬝ᵥ e₀ = 1 := by
    simp [dotProduct, e₀, Pi.single_apply]
  have hu₀_norm : star u₀ ⬝ᵥ u₀ = 1 := by
    have hv_dot : star v ⬝ᵥ v = (s : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, s]
      norm_cast
    change star (cInv • v) ⬝ᵥ (cInv • v) = 1
    rw [star_smul, smul_dotProduct, dotProduct_smul, hv_dot, smul_eq_mul, smul_eq_mul]
    have hc : star cInv = ((nv⁻¹ : ℝ) : ℂ) := by
      dsimp [cInv]; simp
    rw [hc]
    dsimp [cInv]
    have h1 : nv⁻¹ * (nv⁻¹ * s) = 1 := by
      rw [← hnv_sq]
      field_simp [hnv_ne]
    exact_mod_cast h1
  have hsingle_pure : Matrix.single (Fin.last d) (Fin.last d) (1 : ℂ) = pureProj e₀ := by
    ext i j
    simp only [Matrix.single_apply, pureProj_apply, e₀, Pi.single_apply, apply_ite star,
      star_one, star_zero]
    by_cases hi : i = Fin.last d <;> by_cases hj : j = Fin.last d <;> simp [hi, hj, eq_comm]
  have hpure_u₀ : pureProj u₀ = (((nv ^ 2)⁻¹ : ℝ) : ℂ) • pureProj v := by
    change pureProj (cInv • v) = (((nv ^ 2)⁻¹ : ℝ) : ℂ) • pureProj v
    rw [pureProj_smul]
    have hns : Complex.normSq cInv = (nv ^ 2)⁻¹ := by
      dsimp [cInv]
      rw [Complex.normSq_ofReal]
      field_simp [hnv_ne]
    rw [hns]
  by_cases heu : e₀ = u₀
  · refine ⟨1, nv, hnv_pos, by simp, by simp, ?_, ?_⟩
    · rw [Matrix.one_mulVec]
      exact heu
    · rw [hsingle_pure, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, heu, hpure_u₀]
  · let w : Fin (d + 1) → ℂ := e₀ - u₀
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr heu
    have hw_norm_ne : star w ⬝ᵥ w ≠ 0 := by
      intro h0
      have hsum : (∑ i : Fin (d + 1), Complex.normSq (w i)) = 0 := by
        have h1 : star w ⬝ᵥ w = ∑ i : Fin (d + 1), ((Complex.normSq (w i) : ℝ) : ℂ) := by
          simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
        rw [h0] at h1
        exact_mod_cast h1.symm
      apply hw_ne
      ext i
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp hsum i
          (Finset.mem_univ i))
    let β : ℂ := star w ⬝ᵥ e₀
    have hβ_add : β + star β = star w ⬝ᵥ w := by
      have hconj : star β = star e₀ ⬝ᵥ w := by
        dsimp [β]; simp [dotProduct, mul_comm]
      rw [hconj]
      dsimp [β, w]
      simp only [star_sub, sub_dotProduct, dotProduct_sub, he₀_norm, hu₀_norm]
      ring
    have hβ_ne : β ≠ 0 := fun h0 => hw_norm_ne (by rw [← hβ_add, h0, star_zero, add_zero])
    let U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := 1 - β⁻¹ • pureProj w
    have hp_herm : (pureProj w)ᴴ = pureProj w := (pureProj_isHermitian w).eq
    have hp_sq : pureProj w * pureProj w = (β + star β) • pureProj w := by
      rw [hβ_add]
      ext i j
      simp only [Matrix.mul_apply, pureProj_apply, Matrix.smul_apply, dotProduct, Pi.star_apply,
        smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hUUh : U * Uᴴ = 1 := by
      have hcoef : β⁻¹ + (star β)⁻¹ - β⁻¹ * ((star β)⁻¹ * (β + star β)) = 0 := by
        have hβs : star β ≠ 0 := star_ne_zero.mpr hβ_ne
        field_simp [hβ_ne, hβs]; ring
      have hexp : U * Uᴴ =
          1 - (β⁻¹ + (star β)⁻¹ - β⁻¹ * ((star β)⁻¹ * (β + star β))) • pureProj w := by
        dsimp [U]
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hp_herm]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, hp_sq, star_inv₀, Complex.star_def]
        module
      rw [hexp, hcoef, zero_smul, sub_zero]
    have hUhU : Uᴴ * U = 1 := by
      have hcoef : (star β)⁻¹ + β⁻¹ - (star β)⁻¹ * (β⁻¹ * (β + star β)) = 0 := by
        have hβs : star β ≠ 0 := star_ne_zero.mpr hβ_ne
        field_simp [hβ_ne, hβs]; ring
      have hexp : Uᴴ * U =
          1 - ((star β)⁻¹ + β⁻¹ - (star β)⁻¹ * (β⁻¹ * (β + star β))) • pureProj w := by
        dsimp [U]
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hp_herm]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, hp_sq, star_inv₀, Complex.star_def]
        module
      rw [hexp, hcoef, zero_smul, sub_zero]
    have hUe₀ : U.mulVec e₀ = u₀ := by
      dsimp [U]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pureProj_mulVec]
      change e₀ - β⁻¹ • (β • w) = u₀
      rw [smul_smul, inv_mul_cancel₀ hβ_ne, one_smul]
      dsimp [w]; abel
    refine ⟨U, nv, hnv_pos, hUUh, hUhU, hUe₀, ?_⟩
    rw [hsingle_pure, mul_pureProj_mul_conjTranspose, hUe₀, hpure_u₀]

end TruthMines.Core.InformationTheory.Quantum
