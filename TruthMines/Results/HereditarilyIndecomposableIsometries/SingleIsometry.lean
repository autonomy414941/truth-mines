module

public import TruthMines.Results.HereditarilyIndecomposableIsometries.Essential
public import TruthMines.Results.HereditarilyIndecomposableIsometries.Gelfand
public import TruthMines.Results.HereditarilyIndecomposableIsometries.Lacunary
public import Mathlib.RingTheory.Finiteness.Cofinite

/-!
# Single isometries of a hereditarily indecomposable space

Every surjective linear isometry of a complex hereditarily indecomposable space is a unimodular
scalar plus a finite-rank operator (Ferenczi and Rosendal, *On isometry groups and maximal
symmetry*, Theorem 6.6).

Remove the finitely many eigenvalues `μ` for which `T - μ` is bounded below on a closed subspace of
finite codimension: this leaves a closed `T`-invariant subspace `X₀` of finite codimension on which
`T - μ` is bijective for all but at most one `μ`. By Gelfand's theorem `T` is scalar on `X₀`.
-/

@[expose] public section

open Module Set

namespace TruthMines.Results.HereditarilyIndecomposableIsometries

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The isometry `x ↦ c • T x` for a unimodular scalar `c`. -/
noncomputable def scaleIsometry (T : X ≃ₗᵢ[ℂ] X) (c : ℂ) (hc : ‖c‖ = 1) : X ≃ₗᵢ[ℂ] X where
  toLinearEquiv := T.toLinearEquiv.trans
    (LinearEquiv.smulOfNeZero ℂ X c fun h => by simp [h] at hc)
  norm_map' x := by
    change ‖c • T x‖ = ‖x‖
    rw [norm_smul, hc, one_mul, T.norm_map]

@[simp] theorem scaleIsometry_apply (T : X ≃ₗᵢ[ℂ] X) (c : ℂ) (hc : ‖c‖ = 1) (x : X) :
    scaleIsometry T c hc x = c • T x := rfl

/-- The restriction of an isometry to a subspace invariant under it and its inverse. -/
def restrictInvariant {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (T : E ≃ₗᵢ[𝕜] E) (M : Submodule 𝕜 E) (h : ∀ x ∈ M, T x ∈ M) (h' : ∀ x ∈ M, T.symm x ∈ M) :
    M ≃ₗᵢ[𝕜] M where
  toFun x := ⟨T x, h x x.2⟩
  invFun x := ⟨T.symm x, h' x x.2⟩
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  norm_map' x := by simp

/-- The operator `T - μ`. -/
noncomputable def subScalar (T : X ≃ₗᵢ[ℂ] X) (μ : ℂ) : X →L[ℂ] X := (T : X →L[ℂ] X) - μ • 1

@[simp] theorem subScalar_apply (T : X ≃ₗᵢ[ℂ] X) (μ : ℂ) (x : X) :
    subScalar T μ x = T x - μ • x := rfl

theorem BoundedBelowCofinite.subOne_scale {T : X ≃ₗᵢ[ℂ] X} {μ : ℂ}
    (h : BoundedBelowCofinite (subScalar T μ)) (hμ : ‖μ⁻¹‖ = 1) :
    BoundedBelowCofinite (subOne (scaleIsometry T μ⁻¹ hμ)) := by
  obtain ⟨H, hH, hfin, c, hc, hcH⟩ := h
  refine ⟨H, hH, hfin, c, hc, fun x hx => (hcH x hx).trans_eq ?_⟩
  have hμ0 : μ ≠ 0 := fun h0 => by simp [h0] at hμ
  have h1 : subOne (scaleIsometry T μ⁻¹ hμ) x = μ⁻¹ • subScalar T μ x := by
    simp [smul_sub, smul_smul, inv_mul_cancel₀ hμ0]
  rw [h1, norm_smul, hμ, one_mul]

/-- Riesz decomposition for `T - μ`, where `μ` is unimodular. -/
theorem BoundedBelowCofinite.exists_eigenvector_add [CompleteSpace X] {T : X ≃ₗᵢ[ℂ] X} {μ : ℂ}
    (h : BoundedBelowCofinite (subScalar T μ)) (hμ : ‖μ‖ = 1) (x : X) :
    ∃ z y, T z = μ • z ∧ x = z + subScalar T μ y := by
  have hμ' : ‖μ⁻¹‖ = 1 := by rw [norm_inv, hμ, inv_one]
  have hμ0 : μ ≠ 0 := fun h0 => by simp [h0] at hμ
  obtain ⟨z, y, hz, hx⟩ := exists_fixed_add _ (h.subOne_scale hμ') x
  refine ⟨z, μ⁻¹ • y, ?_, ?_⟩
  · rw [scaleIsometry_apply, inv_smul_eq_iff₀ hμ0] at hz
    exact hz
  · rw [hx, scaleIsometry_apply, subScalar_apply, map_smul, smul_smul, mul_inv_cancel₀ hμ0,
      one_smul]

/-- An eigenvector of `T` for `μ` lying in the range of `T - μ` is zero. -/
theorem eq_zero_of_eigenvector_of_mem_range {T : X ≃ₗᵢ[ℂ] X} {μ : ℂ} (hμ : ‖μ‖ = 1) {y z : X}
    (hz : T z = μ • z) (hy : subScalar T μ y = z) : z = 0 := by
  have hμ' : ‖μ⁻¹‖ = 1 := by rw [norm_inv, hμ, inv_one]
  have hμ0 : μ ≠ 0 := fun h0 => by simp [h0] at hμ
  refine eq_zero_of_mem_ker_of_mem_range (scaleIsometry T μ⁻¹ hμ') (y := μ • y) ?_ ?_
  · rw [scaleIsometry_apply, hz, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
  · rw [← hy, scaleIsometry_apply, map_smul, smul_smul, inv_mul_cancel₀ hμ0, one_smul,
      subScalar_apply]

/-- **Isometries of hereditarily indecomposable spaces** (Ferenczi–Rosendal): every surjective
linear isometry of a complex hereditarily indecomposable space is a unimodular scalar plus a
finite-rank operator. -/
theorem IsHereditarilyIndecomposable.exists_scalar_add_finiteRank [CompleteSpace X]
    (hX : IsHereditarilyIndecomposable X) (T : X ≃ₗᵢ[ℂ] X) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∃ M : Submodule ℂ X, FiniteDimensional ℂ M ∧ ∀ x, T x - ω • x ∈ M := by
  classical
  -- the eigenvalues to be removed
  let Λ : Finset ℂ := (hX.finite_eigenvalues T).toFinset.filter
    fun μ => BoundedBelowCofinite (subScalar T μ)
  have hΛ : ∀ μ, μ ∈ Λ ↔ (∃ x : X, x ≠ 0 ∧ T x = μ • x) ∧ BoundedBelowCofinite (subScalar T μ) :=
    fun μ => by simp [Λ]
  have hunit : ∀ μ : ℂ, (∃ x : X, x ≠ 0 ∧ T x = μ • x) → ‖μ‖ = 1 := by
    rintro μ ⟨x, hx, hTx⟩
    have h1 : ‖μ‖ * ‖x‖ = 1 * ‖x‖ := by rw [← norm_smul, ← hTx, T.norm_map, one_mul]
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) h1
  let X₀ : Submodule ℂ X := ⨅ μ ∈ Λ, (subScalar T μ).range
  have hmem : ∀ x, x ∈ X₀ ↔ ∀ μ ∈ Λ, ∃ y, subScalar T μ y = x := fun x => by
    simp [X₀, Submodule.mem_iInf]
  have hX₀cl : IsClosed (X₀ : Set X) := by
    simp only [X₀, Submodule.coe_iInf]
    exact isClosed_biInter fun μ hμ => ((hΛ μ).mp hμ).2.isClosed_range
  have hX₀fin : X₀.CoFG := by
    have h1 : X₀ = sInf ((fun μ => (subScalar T μ).range) '' (Λ : Set ℂ)) := by
      simp [X₀, sInf_image]
    rw [h1]
    refine Submodule.CoFG.sInf_of_finite (Λ.finite_toSet.image _) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    obtain ⟨hμe, hμb⟩ := (hΛ μ).mp hμ
    have hker : FiniteDimensional ℂ (subScalar T μ).ker := hμb.finiteDimensional_ker
    refine Submodule.FG.cofg_of_codisjoint (S := (subScalar T μ).ker) ?_
      (Module.Finite.iff_fg.mp hker)
    rw [codisjoint_iff, eq_top_iff]
    intro x _
    obtain ⟨z, y, hz, rfl⟩ := hμb.exists_eigenvector_add (hunit μ hμe) x
    exact Submodule.add_mem_sup (by
      change subScalar T μ z = 0
      rw [subScalar_apply, hz, sub_self]) ⟨y, rfl⟩
  have hinv : ∀ x ∈ X₀, T x ∈ X₀ := fun x hx => by
    rw [hmem] at hx ⊢
    intro μ hμ
    obtain ⟨y, rfl⟩ := hx μ hμ
    exact ⟨T y, by simp⟩
  have hinv' : ∀ x ∈ X₀, T.symm x ∈ X₀ := fun x hx => by
    rw [hmem] at hx ⊢
    intro μ hμ
    obtain ⟨y, rfl⟩ := hx μ hμ
    exact ⟨T.symm y, by simp⟩
  have hcomp : CompleteSpace X₀ := hX₀cl.completeSpace_coe
  let T₀ : X₀ ≃ₗᵢ[ℂ] X₀ := restrictInvariant T X₀ hinv hinv'
  -- off the essential scalars, `T₀ - μ` is bijective
  have hbij : ∀ μ, BoundedBelowCofinite (subScalar T μ) →
      Function.Bijective fun x => T₀ x - μ • x := by
    intro μ hμ
    by_cases hμ1 : ‖μ‖ = 1
    swap
    · exact bijective_sub_smul_of_norm_ne_one T₀ hμ1
    have hzero : ∀ z : X₀, T₀ z = μ • z → z = 0 := by
      intro z hz
      by_contra hz0
      have hz' : T (z : X) = μ • (z : X) := congrArg Subtype.val hz
      have hz0' : (z : X) ≠ 0 := fun h => hz0 (Subtype.ext h)
      obtain ⟨y, hy⟩ := (hmem _).mp z.2 μ ((hΛ μ).mpr ⟨⟨z, hz0', hz'⟩, hμ⟩)
      exact hz0' (eq_zero_of_eigenvector_of_mem_range hμ1 hz' hy)
    refine ⟨fun x y hxy => ?_, fun x => ?_⟩
    · have h1 : T₀ (x - y) = μ • (x - y) := by
        have h2 : T₀ x - μ • x = T₀ y - μ • y := hxy
        rw [map_sub, smul_sub, sub_eq_sub_iff_sub_eq_sub]
        exact h2
      exact sub_eq_zero.mp (hzero _ h1)
    · have hμ₀ : BoundedBelowCofinite (subScalar T₀ μ) := by
        obtain ⟨H, hH, hfin, c, hc, hcH⟩ := hμ
        refine ⟨H.comap X₀.subtype, hH.preimage continuous_subtype_val, ?_, c, hc, fun x hx => ?_⟩
        · refine FiniteDimensional.of_injective
            ((H.comap X₀.subtype).mapQ H X₀.subtype le_rfl) ?_
          rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, Submodule.mkQ_map_self]
        · exact hcH x hx
      obtain ⟨z, y, hz, hx⟩ := hμ₀.exists_eigenvector_add hμ1 x
      rw [hzero z hz, zero_add] at hx
      exact ⟨y, hx.symm⟩
  -- a unimodular scalar `ω` such that `T₀ - μ` is bijective for all `μ ≠ ω` is all that is needed
  have hfinish : ∀ ω : ℂ, ‖ω‖ = 1 → (∀ μ, μ ≠ ω → BoundedBelowCofinite (subScalar T μ)) →
      ∀ x ∈ X₀, T x = ω • x := by
    intro ω hω hμ x hx
    have hω0 : ω ≠ 0 := fun h0 => by simp [h0] at hω
    have hω' : ‖ω⁻¹‖ = 1 := by rw [norm_inv, hω, inv_one]
    have h1 : scaleIsometry T₀ ω⁻¹ hω' = 1 := by
      refine eq_one_of_forall_bijective _ fun ν hν => ?_
      have h2 : ω * ν ≠ ω := fun h => hν (by
        have : ω * ν = ω * 1 := by rw [h, mul_one]
        exact mul_left_cancel₀ hω0 this)
      have h3 : (fun x => scaleIsometry T₀ ω⁻¹ hω' x - ν • x) =
          (fun x => ω⁻¹ • x) ∘ fun x => T₀ x - (ω * ν) • x := by
        ext x
        simp [smul_sub, smul_smul, inv_mul_cancel_left₀ hω0]
      rw [h3]
      exact (MulAction.bijective₀ (inv_ne_zero hω0)).comp (hbij _ (hμ _ h2))
    have h2 : ω⁻¹ • T₀ ⟨x, hx⟩ = ⟨x, hx⟩ := congrArg (fun S : X₀ ≃ₗᵢ[ℂ] X₀ => S ⟨x, hx⟩) h1
    rw [inv_smul_eq_iff₀ hω0] at h2
    exact congrArg Subtype.val h2
  by_cases hess : ∃ ω, ¬ BoundedBelowCofinite (subScalar T ω)
  · obtain ⟨ω, hω⟩ := hess
    have hω1 : ‖ω‖ = 1 := by
      by_contra hne
      refine hω ⟨⊤, isClosed_univ, inferInstance, |1 - ‖ω‖|,
        abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne)),
        fun x _ => ?_⟩
      calc |1 - ‖ω‖| * ‖x‖ = |‖T x‖ - ‖ω • x‖| := by
            rw [T.norm_map, norm_smul, ← one_sub_mul, abs_mul, abs_of_nonneg (norm_nonneg x)]
        _ ≤ ‖subScalar T ω x‖ := abs_norm_sub_norm_le _ _
    have huniq : ∀ μ, μ ≠ ω → BoundedBelowCofinite (subScalar T μ) := fun μ hμ => by
      by_contra hcon
      exact hμ (hX.eq_of_not_boundedBelowCofinite (T : X →L[ℂ] X) hcon hω)
    have hT := hfinish ω hω1 huniq
    refine ⟨ω, hω1, (subScalar T ω).range, ?_, fun x => ⟨x, rfl⟩⟩
    have h1 : X₀ ≤ (subScalar T ω).toLinearMap.ker := fun x hx => by
      change subScalar T ω x = 0
      rw [subScalar_apply, hT x hx, sub_self]
    exact Module.Finite.iff_fg.mpr (Submodule.range_fg_iff_ker_cofg.mpr (hX₀fin.of_le h1))
  · -- no essential scalar at all: `T₀` is both `1` and `-1`, so `X₀ = 0`
    push Not at hess
    have h1 := hfinish 1 (by simp) fun μ _ => hess μ
    have h2 := hfinish (-1) (by simp) fun μ _ => hess μ
    exfalso
    have h3 : X₀ = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have h4 : (1 : ℂ) • x = (-1 : ℂ) • x := by rw [← h1 x hx, ← h2 x hx]
      have h5 : (2 : ℂ) • x = 0 := by
        rw [show (2 : ℂ) = 1 - (-1) by norm_num, sub_smul, h4, sub_self]
      exact (smul_eq_zero.mp h5).resolve_left two_ne_zero
    rw [h3] at hX₀fin
    exact hX.infinite ((Submodule.quotEquivOfEqBot (⊥ : Submodule ℂ X) rfl).finiteDimensional)

end TruthMines.Results.HereditarilyIndecomposableIsometries
