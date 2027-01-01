module

public import TruthMines.Core.LinearAlgebra.Unitary
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # The unitary spectral theorem

Diagonalization of an actual complex unitary matrix by a unitary change
of basis, using Mathlib's joint eigenspaces of its commuting Hermitian
real and imaginary parts. In particular every diagonal entry has
unit norm. This is the shared spectral input for compact-group class
integration and unitary connectedness.
-/

set_option autoImplicit false

open scoped Matrix InnerProductSpace
open Matrix
@[expose] public section
noncomputable section

namespace TruthMines.Core.LinearAlgebra

/-- The existing permutation unitary, with its canonical linear-algebra home. -/
def permUnitary {k : ℕ} (e : Fin k ≃ Fin k) : Matrix.unitaryGroup (Fin k) ℂ :=
  ⟨Matrix.permMatrixHom e, by
    have heq : Matrix.permMatrixHom (n := Fin k) (R := ℂ) e =
        (1 : Matrix (Fin k) (Fin k) ℂ).submatrix e.symm (Equiv.refl _) := by
      ext i j
      simp [Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix, Matrix.one_apply, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply, eq_comm]
    rw [heq, Matrix.submatrix_equiv_mem_unitary]
    exact one_mem _⟩

/-- Every complex unitary matrix is unitarily diagonalizable. -/
theorem unitary_spectral_diagonalization {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ∃ (W : Matrix.unitaryGroup (Fin N) ℂ) (d : Fin N → ℂ),
      (∀ i, ‖d i‖ = 1) ∧ U.val = W.val * Matrix.diagonal d * W.valᴴ := by
  let E := EuclideanSpace ℂ (Fin N)
  let H : Matrix (Fin N) (Fin N) ℂ := realPart U.val
  let J : Matrix (Fin N) (Fin N) ℂ := imaginaryPart U.val
  let A : E →ₗ[ℂ] E := H.toEuclideanLin
  let B : E →ₗ[ℂ] E := J.toEuclideanLin
  have hH : H.IsHermitian := (realPart U.val).prop
  have hJ : J.IsHermitian := (imaginaryPart U.val).prop
  have hc : Commute H J :=
    isStarNormal_iff_commute_realPart_imaginaryPart.mp (isStarNormal_of_mem_unitary U.prop)
  have hHA : A.IsSymmetric := by
    intro x y
    have he : A.adjoint = A := by rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]
    rw [← LinearMap.adjoint_inner_right, he]
  have hJB : B.IsSymmetric := by
    intro x y
    have he : B.adjoint = B := by rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hJ.eq]
    rw [← LinearMap.adjoint_inner_right, he]
  have hAB : Commute A B := by
    exact hc.map (Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin N) ℂ).toBasis)
  let V (p : ℂ × ℂ) : Submodule ℂ E := Module.End.eigenspace A p.2 ⊓ Module.End.eigenspace B p.1
  let I := {p : ℂ × ℂ // V p ≠ ⊥}
  have : Finite I := by
    let e (p : I) : Module.End.Eigenvalues B × Module.End.Eigenvalues A :=
      (⟨p.val.1, Module.End.hasEigenvalue_iff.mpr (fun h => p.prop (by simp [V,h]))⟩,
       ⟨p.val.2, Module.End.hasEigenvalue_iff.mpr (fun h => p.prop (by simp [V,h]))⟩)
    exact Finite.of_injective e (fun x y h => Subtype.ext (Prod.ext
      (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h)))
  let _ := Fintype.ofFinite I
  let V' (i : I) := V i.val
  have ho : OrthogonalFamily ℂ (fun p => V' p) (fun p => (V' p).subtypeₗᵢ) := by
    intro i j hij
    exact hHA.orthogonalFamily_eigenspace_inf_eigenspace hJB
      (Subtype.coe_injective.ne hij)
  have htop : (⨆ p : I, V' p) = ⊤ := by
    change (⨆ p : {p // V p ≠ ⊥}, V p.val) = ⊤
    rw [iSup_ne_bot_subtype, iSup_prod, iSup_comm]
    exact hHA.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute hJB hAB
  have hi : DirectSum.IsInternal V' := ho.isInternal_iff.mpr (by
    rw [htop, Submodule.top_orthogonal_eq_bot])
  have hdim : Module.finrank ℂ E = N := by simp [E]
  let b := hi.subordinateOrthonormalBasis hdim ho
  let idx (i : Fin N) := (hi.subordinateOrthonormalBasisIndex hdim i ho).val
  let d (i : Fin N) := (idx i).2 + Complex.I * (idx i).1
  have ha (i : Fin N) : A (b i) = (idx i).2 • b i :=
    Module.End.mem_eigenspace_iff.mp (hi.subordinateOrthonormalBasis_subordinate hdim i ho).1
  have hb (i : Fin N) : B (b i) = (idx i).1 • b i :=
    Module.End.mem_eigenspace_iff.mp (hi.subordinateOrthonormalBasis_subordinate hdim i ho).2
  have huv (i : Fin N) : U.val.toEuclideanLin (b i) = d i • b i := by
    have hdecomp : U.val = H + Complex.I • J := (realPart_add_I_smul_imaginaryPart U.val).symm
    let q := Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin N) ℂ).toBasis
    change q U.val (b i) = _
    rw [hdecomp, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    change A (b i) + Complex.I • B (b i) = _
    rw [ha, hb, smul_smul, ← add_smul]
  let std := EuclideanSpace.basisFun (Fin N) ℂ
  let W : Matrix.unitaryGroup (Fin N) ℂ :=
    ⟨std.toBasis.toMatrix b.toBasis, std.toMatrix_orthonormalBasis_mem_unitary b⟩
  have hW (i j : Fin N) : W.val i j = b j i := by
    change (std.toBasis.toMatrix b.toBasis) i j = _
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis]
    simp [std, EuclideanSpace.basisFun_repr]
  have hUW : U.val * W.val = W.val * Matrix.diagonal d := by
    ext i j
    have h := congrArg (fun v : E => v i) (huv j)
    change (U.val *ᵥ fun r => b j r) i = d j * b j i at h
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simpa only [hW, Matrix.mulVec, dotProduct, mul_comm (b j i)] using h
  have hunit : W.val * W.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp W.prop
  have hdiag : U.val = W.val * Matrix.diagonal d * W.valᴴ := by
    have hh := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M * W.valᴴ) hUW
    rwa [Matrix.mul_assoc U.val, hunit, mul_one] at hh
  have hdU : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    let M := W⁻¹ * U * W
    have he : M.val = Matrix.diagonal d := by
      change W.valᴴ * U.val * W.val = _
      rw [Matrix.mul_assoc, hUW, ← Matrix.mul_assoc,
        show W.valᴴ * W.val = 1 from Matrix.mem_unitaryGroup_iff'.mp W.prop, one_mul]
    exact he ▸ M.prop
  have hdd : ∀ i, ‖d i‖ = 1 := by
    intro i
    have hs := Matrix.mem_unitaryGroup_iff.mp hdU
    have hz := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) hs
    change (Matrix.diagonal d * (Matrix.diagonal d)ᴴ) i i = _ at hz
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal] at hz
    have hh : d i * star (d i) = 1 := by simpa using hz
    rw [TruthMines.Core.LinearAlgebra.complex_mul_star_eq_norm_sq] at hh
    have hh' : ‖d i‖ ^ 2 = 1 := by exact_mod_cast hh
    nlinarith [norm_nonneg (d i)]
  exact ⟨W,d,hdd,hdiag⟩

end TruthMines.Core.LinearAlgebra
