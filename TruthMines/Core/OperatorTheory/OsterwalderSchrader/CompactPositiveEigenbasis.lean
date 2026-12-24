module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap

/-!
# Orthonormal Eigenbasis of a Compact Positive Hilbert-Space Operator

Combines Mathlib's eigenspace orthogonal-complement completeness for compact symmetric operators
(`ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`), sigma-indexed eigenspace
orthonormality (`OrthogonalFamily.orthonormal_sigma_orthonormal`), and symmetric/nonnegative
eigenvalue lemmas (`LinearMap.IsSymmetric.conj_eigenvalue_eq_self`,
`eigenvalue_nonneg_of_nonneg`) to construct a global orthonormal `HilbertBasis` of eigenvectors
with real nonnegative eigenvalues for any compact positive continuous linear operator on a complex
Hilbert space (Reed–Simon, *Methods of Modern Mathematical Physics I: Functional Analysis* (1980),
Theorem VI.16).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader

open Set InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

/-- Every compact positive continuous linear operator `T` on a complex Hilbert space `E` admits
an orthonormal `HilbertBasis ι ℂ E` of eigenvectors with real nonnegative eigenvalues `λ j ≥ 0`. -/
theorem exists_hilbertBasis_eigenvectors_of_isCompact_isPositive.{u}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} (hT_comp : IsCompactOperator T) (hT_pos : T.IsPositive) :
    ∃ (ι : Type u) (e : HilbertBasis ι ℂ E) (lam : ι → ℝ),
      (∀ j, 0 ≤ lam j) ∧ (∀ j, T (e j) = (lam j : ℂ) • e j) := by
  classical
  let eigSub (μ : ℂ) : Submodule ℂ E := Module.End.eigenspace (T : Module.End ℂ E) μ
  have hcomp_sub : ∀ μ : ℂ, CompleteSpace (eigSub μ) :=
    fun μ => (T.isClosed_eigenspace μ).completeSpace_coe
  choose w b _ using fun μ : ℂ =>
    @exists_hilbertBasis ℂ _ (eigSub μ) _ _ (hcomp_sub μ)
  let ι : Type u := Σ μ : ℂ, w μ
  let v : ι → E := fun j => (eigSub j.1).subtypeₗᵢ (b j.1 j.2)
  have hv_ortho : Orthonormal ℂ v :=
    hT_pos.isSymmetric.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (fun μ => (b μ).orthonormal)
  have hv_bot : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hle_z : (⨆ μ : ℂ, eigSub μ) ≤ (Submodule.span ℂ ({z} : Set E))ᗮ := by
      refine iSup_le fun μ y hy => ?_
      let _ : CompleteSpace (eigSub μ) := hcomp_sub μ
      let z_μ : eigSub μ := (eigSub μ).orthogonalProjectionOnto z
      have hz_μ_zero : z_μ = 0 := by
        apply (b μ).repr.injective
        rw [map_zero]
        ext x
        rw [(b μ).repr_apply_apply, lp.coeFn_zero, Pi.zero_apply]
        apply inner_eq_zero_symm.mp
        dsimp only [z_μ]
        rw [(eigSub μ).inner_orthogonalProjectionOnto_eq_of_mem_right (b μ x) z]
        have hmem : v ⟨μ, x⟩ ∈ Submodule.span ℂ (Set.range v) :=
          Submodule.subset_span ⟨⟨μ, x⟩, rfl⟩
        exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hz _ hmem)
      have hzy : ⟪z, y⟫_ℂ = 0 := by
        have hproj : ⟪z_μ, (⟨y, hy⟩ : eigSub μ)⟫_ℂ = ⟪z, y⟫_ℂ :=
          (eigSub μ).inner_orthogonalProjectionOnto_eq_of_mem_right ⟨y, hy⟩ z
        rw [← hproj, hz_μ_zero, inner_zero_left]
      rw [Submodule.mem_orthogonal]
      intro u hu
      rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
      rw [inner_smul_left, hzy, mul_zero]
    have hz_all : z ∈ (⨆ μ : ℂ, eigSub μ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hzw : ⟪z, w⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp (hle_z hw) z (Submodule.mem_span_singleton_self z)
      exact inner_eq_zero_symm.mp hzw
    have hbot : (⨆ μ : ℂ, eigSub μ)ᗮ = ⊥ :=
      T.orthogonalComplement_iSup_eigenspaces_eq_bot hT_comp hT_pos.isSymmetric
    rw [hbot] at hz_all
    exact hz_all
  let e : HilbertBasis ι ℂ E := HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_bot
  have he_apply : ∀ j : ι, e j = v j := fun j =>
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv_ortho hv_bot) j
  have hev : ∀ j : ι, Module.End.HasEigenvector (T : Module.End ℂ E) j.1 (e j) := by
    rintro ⟨μ, x⟩
    refine ⟨?_, e.orthonormal.ne_zero ⟨μ, x⟩⟩
    rw [he_apply]
    exact (b μ x).2
  let lam : ι → ℝ := fun j => j.1.re
  have hreal : ∀ j : ι, ((lam j : ℝ) : ℂ) = j.1 := fun j =>
    RCLike.conj_eq_iff_re.mp
      (hT_pos.isSymmetric.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector (hev j)))
  have hnn_quad : ∀ x : E, 0 ≤ RCLike.re ⟪x, (T : Module.End ℂ E) x⟫_ℂ := fun x => by
    have h1 := (hT_pos.re_inner_nonneg_right x)
    simpa using h1
  refine ⟨ι, e, lam, fun j => ?_, fun j => ?_⟩
  · have heig_re : Module.End.HasEigenvalue (T : Module.End ℂ E) ((lam j : ℝ) : ℂ) := by
      rw [hreal j]
      exact Module.End.hasEigenvalue_of_hasEigenvector (hev j)
    exact eigenvalue_nonneg_of_nonneg heig_re hnn_quad
  · rw [hreal j]
    exact Module.End.mem_eigenspace_iff.mp (hev j).1

end TruthMines.Core.OperatorTheory.OsterwalderSchrader
