module

public import TruthMines.Results.ModularIsomorphismVarieties.FrobeniusDescent

/-!
# Main Theorems: García-Lucas–Margolis Problem 5.6 and Characteristic-2 Parity Classification

This file exports the main theorems directly on `Fin (2 * r) → F`, matching the coordinate
presentation `(x_1, y_1, ..., x_r, y_r)` of García-Lucas and Margolis (`arXiv:2306.06957`,
Problem 5.6) and Kao and Sun (`arXiv:2611.38589`):

- `no_halfDim_subspace_in_elliptic_variety_proof`: over every field `F` of characteristic `2` and
  every `r ≥ 1`, `commonZeros evalElliptic` contains no `r`-dimensional `F`-linear subspace.
- `no_linearEquiv_modularIsomorphism_varieties_proof`: over every field `F` of characteristic `2` and
  every `r ≥ 1`, `commonZeros evalHyperbolic` and `commonZeros evalElliptic` are not
  `GL_{2r}(F)`-equivalent.
- `garciaLucas_margolis_problem_5_6_proof`: exact resolution of Problem 5.6 of
  García-Lucas and Margolis (`arXiv:2306.06957`) over every characteristic-2 field containing a
  primitive cube root of unity and every `r ≥ 2`.
- `linearEquiv_shiftedVarieties_iff_parity_proof`: complete `GL_{2r}(F)` classification of Kao and
  Sun's varieties `V_F(g_{r,k}, h_r)` for all `0 ≤ kLeft, kRight ≤ r` (`r ≥ 1`) over every
  field `F` of characteristic `2`: linear equivalence holds iff `kLeft % 2 = kRight % 2`.
-/

set_option autoImplicit false

@[expose] public section


namespace TruthMines.Results.ModularIsomorphismVarieties

private theorem linearEquiv_commonZeros_iff_variety {F : Type*} [Semiring F] {r kLeft kRight : ℕ} :
    (∃ φ : (Fin (2 * r) → F) ≃ₗ[F] (Fin (2 * r) → F),
      φ '' commonZeros (evalShifted kLeft) = commonZeros (evalShifted kRight)) ↔
    (∃ ψ : PairVec F r ≃ₗ[F] PairVec F r,
      ψ '' variety (shiftedQuad kLeft) = variety (shiftedQuad kRight)) := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨((coordEquiv F r).symm.trans φ).trans (coordEquiv F r), ?_⟩
    rw [← coordEquiv_image_commonZeros_evalShifted kLeft,
      ← coordEquiv_image_commonZeros_evalShifted kRight, ← hφ,
      Set.image_image, Set.image_image]
    simp [LinearEquiv.trans_apply]
  · rintro ⟨ψ, hψ⟩
    refine ⟨((coordEquiv F r).trans ψ).trans (coordEquiv F r).symm, ?_⟩
    have hPre :
        (coordEquiv F r).symm '' variety (shiftedQuad kRight) =
          commonZeros (evalShifted kRight) := by
      rw [← coordEquiv_image_commonZeros_evalShifted kRight, Set.image_image]
      simp
    rw [← hPre, ← hψ, ← coordEquiv_image_commonZeros_evalShifted kLeft,
      Set.image_image, Set.image_image]
    rfl

/-- Over every field `F` of characteristic `2` and every `r ≥ 1`, `commonZeros evalElliptic`
contains no `r`-dimensional `F`-linear subspace. -/
theorem no_halfDim_subspace_in_elliptic_variety_proof {F : Type*} [Field F] [CharP F 2] {r : ℕ}
    (hr : 1 ≤ r) :
    ¬ ∃ L : Submodule F (Fin (2 * r) → F),
      Module.finrank F L = r ∧ ∀ x ∈ L, x ∈ commonZeros (evalElliptic (F := F) (r := r)) := by
  rintro ⟨L, hDim, hSub⟩
  apply not_exists_isotropic_subspace_ellipticQuad (F := F) hr
  refine ⟨Submodule.map (coordEquiv F r).toLinearMap L, ?_, ?_⟩
  · rw [LinearEquiv.finrank_map_eq, hDim]
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
    rw [← coordEquiv_image_commonZeros_evalElliptic]
    exact ⟨x, hSub x hx, rfl⟩

/-- Over every field `F` of characteristic `2` and every `r ≥ 1`, the varieties
`commonZeros evalHyperbolic` and `commonZeros evalElliptic` are not `GL_{2r}(F)`-equivalent. -/
theorem no_linearEquiv_modularIsomorphism_varieties_proof {F : Type*} [Field F] [CharP F 2] {r : ℕ}
    (hr : 1 ≤ r) :
    ¬ ∃ φ : (Fin (2 * r) → F) ≃ₗ[F] (Fin (2 * r) → F),
      φ '' commonZeros (evalHyperbolic (F := F) (r := r)) =
        commonZeros (evalElliptic (F := F) (r := r)) := by
  rw [commonZeros_evalHyperbolic_eq, commonZeros_evalElliptic_eq,
    linearEquiv_commonZeros_iff_variety]
  exact no_linearEquiv_hyperbolic_elliptic hr

/-- Resolution of García-Lucas and Margolis (`arXiv:2306.06957`, Problem 5.6): for every field
`F` of characteristic `2` containing a root of `ω ^ 2 + ω + 1 = 0` and every `r ≥ 2`, the
varieties `V_F(f_r, h_r)` and `V_F(g_r, h_r)` are not `GL_{2r}(F)`-equivalent. -/
theorem garciaLucas_margolis_problem_5_6_proof {F : Type*} [Field F] [CharP F 2] {r : ℕ}
    (hr : 2 ≤ r) (_hCube : ∃ ω : F, ω ^ 2 + ω + 1 = 0) :
    ¬ ∃ φ : (Fin (2 * r) → F) ≃ₗ[F] (Fin (2 * r) → F),
      φ '' commonZeros (evalHyperbolic (F := F) (r := r)) =
        commonZeros (evalElliptic (F := F) (r := r)) :=
  no_linearEquiv_modularIsomorphism_varieties_proof (by omega)

/-- Complete `GL_{2r}(F)` parity classification of Kao and Sun's characteristic-2 varieties
`V_F(g_{r,k}, h_r)`: over every field `F` of characteristic `2` and for all `1 ≤ r` and
`kLeft, kRight ≤ r`, `commonZeros (evalShifted kLeft)` and `commonZeros (evalShifted kRight)` are
linearly equivalent if and only if `kLeft % 2 = kRight % 2`. -/
theorem linearEquiv_shiftedVarieties_iff_parity_proof {F : Type*} [Field F] [CharP F 2]
    {r kLeft kRight : ℕ} (hr : 1 ≤ r) (hLeft : kLeft ≤ r) (hRight : kRight ≤ r) :
    (∃ φ : (Fin (2 * r) → F) ≃ₗ[F] (Fin (2 * r) → F),
      φ '' commonZeros (evalShifted kLeft) = commonZeros (evalShifted kRight)) ↔
      kLeft % 2 = kRight % 2 := by
  rw [linearEquiv_commonZeros_iff_variety]
  constructor
  · rintro ⟨ψ, hψ⟩
    by_contra hParNe
    obtain ⟨ψLeft, hψLeft⟩ :=
      exists_linearEquiv_of_parity_eq (F := F) (r := r) (kLeft := kLeft % 2) (kRight := kLeft)
        (by omega) hLeft (by omega)
    obtain ⟨ψRight, hψRight⟩ :=
      exists_linearEquiv_of_parity_eq (F := F) (r := r) (kLeft := kRight) (kRight := kRight % 2)
        hRight (by omega) (by omega)
    let ψMod : PairVec F r ≃ₗ[F] PairVec F r := (ψLeft.trans ψ).trans ψRight
    have hModImg :
        ψMod '' variety (shiftedQuad (kLeft % 2)) = variety (shiftedQuad (kRight % 2)) := by
      rw [show (ψMod : PairVec F r → PairVec F r) = ψRight ∘ (ψ ∘ ψLeft) from rfl,
        Set.image_comp, Set.image_comp, hψLeft, hψ, hψRight]
    have hCases : (kLeft % 2 = 0 ∧ kRight % 2 = 1) ∨ (kLeft % 2 = 1 ∧ kRight % 2 = 0) := by
      omega
    rcases hCases with ⟨hZero, hOne⟩ | ⟨hOne, hZero⟩
    · rw [hZero, hOne] at hModImg
      exact no_linearEquiv_hyperbolic_elliptic hr ⟨ψMod, hModImg⟩
    · rw [hOne, hZero] at hModImg
      refine no_linearEquiv_hyperbolic_elliptic hr ⟨ψMod.symm, ?_⟩
      rw [← hModImg, ← Set.image_comp]
      have hCancel : (ψMod.symm : PairVec F r → PairVec F r) ∘ ψMod = id :=
        funext ψMod.symm_apply_apply
      rw [hCancel, Set.image_id]
  · intro hPar
    exact exists_linearEquiv_of_parity_eq hLeft hRight hPar

end TruthMines.Results.ModularIsomorphismVarieties
