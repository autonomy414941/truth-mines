module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.BundleSectionSplitting
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ProjectiveModuleKZero

/-!
# From native smooth bundles to the Grothendieck Chern character

The genuine smooth sections of a native bundle realize its positive class
over the actual smooth-function ring. The native bundle direct sum is the
module direct sum on sections, giving the additive de Rham Chern formula.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open Bundle
open scoped ContDiff Manifold TensorProduct

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {V : M → Type*}
  [TopologicalSpace (TotalSpace (κ → ℂ) V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle (κ → ℂ) V] [VectorBundle ℝ (κ → ℂ) V] [VectorBundle ℂ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ,E)]

attribute [local instance] nativeComplexSectionModule

local notation "S" => SmoothProjectorRep.SmoothScalarRing E M
local notation "Γ₁" => ContMDiffSection 𝓘(ℝ,E) (κ → ℂ) ∞ V

/-- The positive class of the actual module of smooth sections is the
geometric class of the original complex bundle. -/
theorem ofProjectiveModule_nativeSections :
    let h := WeightedBundleCharts.finite_projective_smoothSections (E := E) (κ := κ) (V := V)
    SmoothProjectorRep.ofProjectiveModule (E := E) (M := M) Γ₁ h.1 h.2 =
      bundleGrothendieckClass (E := E) (κ := κ) (V := V) := by
  classical
  dsimp only
  let q := chosenWeightedBundleCharts (E := E) (κ := κ) (V := V)
  let c := q.2
  let p := SmoothProjectorRep.ofFinite c.projector c.isProjector
  let e := Fintype.equivFin (↥q.1 × κ)
  have he : p.scalarMatrix = Matrix.reindex e e c.scalarProjectorMatrix := by
    exact smoothZeroMatrixEquiv_reindex (E := E) (M := M) e e c.projector
  have hIso : p.projectiveImage ≃ₗ[S] Γ₁ := by
    change (Matrix.toLin' p.scalarMatrix).range ≃ₗ[S] Γ₁
    rw [he]
    exact (reindex_imageEquiv e c.scalarProjectorMatrix).trans c.smoothSectionsEquiv_projectorImage.symm
  rw [bundleGrothendieckClass_eq c]
  exact SmoothProjectorRep.ofProjectiveModule_eq Γ₁ _ _ p hIso

variable {η : Type*} [Fintype η] [DecidableEq η] {W : M → Type*}
  [TopologicalSpace (TotalSpace (η → ℂ) W)] [∀ x, TopologicalSpace (W x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)]
  [FiberBundle (η → ℂ) W] [VectorBundle ℝ (η → ℂ) W] [VectorBundle ℂ (η → ℂ) W]
  [ContMDiffVectorBundle ∞ (η → ℂ) W 𝓘(ℝ,E)]

local notation "Γ₂" => ContMDiffSection 𝓘(ℝ,E) (η → ℂ) ∞ W
local notation "Γ⊕" => ContMDiffSection 𝓘(ℝ,E) ((κ → ℂ) × (η → ℂ)) ∞ (V ×ᵇ W)

local notation "I₁" => (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,κ → ℂ))
local notation "I₂" => (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,η → ℂ))

/-- A genuine smooth bundle isomorphism and its inverse induce a linear
isomorphism of the actual modules of smooth sections. -/
def nativeSmoothIsoSectionsEquiv (φ : ∀ x, V x ≃ₗ[ℂ] W x)
    (hφ : ContMDiff I₁ I₂ ∞ (complexBundleMapTotal (κ := κ) (η := η) (fun x => (φ x).toLinearMap)))
    (hψ : ContMDiff I₂ I₁ ∞ (complexBundleMapTotal (κ := η) (η := κ) (fun x => (φ x).symm.toLinearMap))) :
    Γ₁ ≃ₗ[S] Γ₂ where
  toFun s := ⟨fun x => φ x (s x), hφ.comp s.contMDiff⟩
  invFun s := ⟨fun x => (φ x).symm (s x), hψ.comp s.contMDiff⟩
  left_inv s := ContMDiffSection.ext fun x => (φ x).symm_apply_apply (s x)
  right_inv s := ContMDiffSection.ext fun x => (φ x).apply_symm_apply (s x)
  map_add' s t := ContMDiffSection.ext fun x => (φ x).map_add (s x) (t x)
  map_smul' a s := ContMDiffSection.ext fun x => (φ x).map_smul (a x) (s x)

/-- The geometric Grothendieck class, not merely its Chern character, is
invariant under genuine smooth complex bundle isomorphisms. -/
theorem bundleGrothendieckClass_eq_of_smoothIso (φ : ∀ x, V x ≃ₗ[ℂ] W x)
    (hφ : ContMDiff I₁ I₂ ∞ (complexBundleMapTotal (κ := κ) (η := η) (fun x => (φ x).toLinearMap)))
    (hψ : ContMDiff I₂ I₁ ∞ (complexBundleMapTotal (κ := η) (η := κ) (fun x => (φ x).symm.toLinearMap))) :
    bundleGrothendieckClass (E := E) (κ := κ) (V := V) =
      bundleGrothendieckClass (E := E) (κ := η) (V := W) := by
  let h₁ := WeightedBundleCharts.finite_projective_smoothSections (E := E) (κ := κ) (V := V)
  let h₂ := WeightedBundleCharts.finite_projective_smoothSections (E := E) (κ := η) (V := W)
  let _ : Module.Finite S Γ₁ := h₁.1
  let _ : Module.Projective S Γ₁ := h₁.2
  let _ : Module.Finite S Γ₂ := h₂.1
  let _ : Module.Projective S Γ₂ := h₂.2
  rw [← ofProjectiveModule_nativeSections (E := E) (κ := κ) (V := V),
    ← ofProjectiveModule_nativeSections (E := E) (κ := η) (V := W)]
  exact SmoothProjectorRep.ofProjectiveModule_eq_of_iso Γ₁ Γ₂ (nativeSmoothIsoSectionsEquiv φ hφ hψ)

omit [DecidableEq κ] [DecidableEq η] in
/-- The actual smooth section module of the native Mathlib direct sum is
finite projective. No change of its product model fibre is needed. -/
theorem finite_projective_nativeDirectSumSections :
    Module.Finite S Γ⊕ ∧ Module.Projective S Γ⊕ := by
  have h₁ := WeightedBundleCharts.finite_projective_smoothSections (E := E) (κ := κ) (V := V)
  have h₂ := WeightedBundleCharts.finite_projective_smoothSections (E := E) (κ := η) (V := W)
  let _ : Module.Finite S Γ₁ := h₁.1
  let _ : Module.Projective S Γ₁ := h₁.2
  let _ : Module.Finite S Γ₂ := h₂.1
  let _ : Module.Projective S Γ₂ := h₂.2
  let e : Γ⊕ ≃ₗ[S] Γ₁ × Γ₂ := nativeProdSectionsLinearEquiv
  exact ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective, Module.Projective.of_equiv' e.symm⟩

/-- The class of the original Mathlib direct sum of bundles is the sum of
the two native bundle classes. -/
theorem ofProjectiveModule_nativeDirectSum :
    let h := finite_projective_nativeDirectSumSections (E := E) (κ := κ) (V := V) (η := η) (W := W)
    SmoothProjectorRep.ofProjectiveModule (E := E) (M := M) Γ⊕ h.1 h.2 =
      bundleGrothendieckClass (E := E) (κ := κ) (V := V) +
        bundleGrothendieckClass (E := E) (κ := η) (V := W) := by
  let h₁ := WeightedBundleCharts.finite_projective_smoothSections (E := E) (κ := κ) (V := V)
  let h₂ := WeightedBundleCharts.finite_projective_smoothSections (E := E) (κ := η) (V := W)
  let h := finite_projective_nativeDirectSumSections (E := E) (κ := κ) (V := V) (η := η) (W := W)
  let _ : Module.Finite S Γ₁ := h₁.1
  let _ : Module.Projective S Γ₁ := h₁.2
  let _ : Module.Finite S Γ₂ := h₂.1
  let _ : Module.Projective S Γ₂ := h₂.2
  let _ : Module.Finite S Γ⊕ := h.1
  let _ : Module.Projective S Γ⊕ := h.2
  have hIso := SmoothProjectorRep.ofProjectiveModule_eq_of_iso Γ⊕ (Γ₁ × Γ₂) nativeProdSectionsLinearEquiv
  change SmoothProjectorRep.ofProjectiveModule (E := E) (M := M) Γ⊕ h.1 h.2 = _
  rw [hIso, SmoothProjectorRep.ofProjectiveModule_add Γ₁ Γ₂,
    ofProjectiveModule_nativeSections (E := E) (κ := κ) (V := V),
    ofProjectiveModule_nativeSections (E := E) (κ := η) (V := W)]

/-- The Chern character of the actual Mathlib direct sum is the sum of the
two genuine even de Rham Chern characters. -/
theorem grothendieckChernCharacter_nativeDirectSum :
    let h := finite_projective_nativeDirectSumSections (E := E) (κ := κ) (V := V) (η := η) (W := W)
    SmoothProjectorRep.grothendieckChernCharacter (SmoothProjectorRep.ofProjectiveModule (E := E) (M := M) Γ⊕ h.1 h.2) =
      bundleTotalChernCharacter (E := E) (κ := κ) (V := V) +
        bundleTotalChernCharacter (E := E) (κ := η) (V := W) := by
  dsimp only
  rw [ofProjectiveModule_nativeDirectSum, map_add, grothendieckChernCharacter_bundle,
    grothendieckChernCharacter_bundle]

section IntrinsicTensor

variable {ι ι' τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype τ] [DecidableEq τ] {T : M → Type*}
  [TopologicalSpace (TotalSpace (τ → ℂ) T)] [∀ x, TopologicalSpace (T x)]
  [∀ x, AddCommGroup (T x)] [∀ x, Module ℝ (T x)] [∀ x, Module ℂ (T x)]
  [FiberBundle (τ → ℂ) T] [VectorBundle ℝ (τ → ℂ) T] [VectorBundle ℂ (τ → ℂ) T]
  [ContMDiffVectorBundle ∞ (τ → ℂ) T 𝓘(ℝ,E)]

local notation "IT" => (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,τ → ℂ))
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,(κ × η) → ℂ))

/-- The class of any smoothly identified native tensor bundle is the
product of classes of its two factors. The weighted charts only express
smoothness of the given identification and do not occur in the equality. -/
theorem bundleGrothendieckClass_tensor_of_smoothIso
    (c : WeightedBundleCharts (E := E) (κ := κ) V ι)
    (d : WeightedBundleCharts (E := E) (κ := η) W ι')
    (φ : ∀ x, T x ≃ₗ[ℂ] (V x ⊗[ℂ] W x))
    (hφ : ContMDiff IT IP ∞ (complexBundleMapTotal (κ := τ) (η := κ × η) (fun x =>
      ((φ x).trans (weightedTensorCore_fiberEquiv c d x)).toLinearMap)))
    (hψ : ContMDiff IP IT ∞ (complexBundleMapTotal (κ := κ × η) (η := τ) (fun x =>
      ((φ x).trans (weightedTensorCore_fiberEquiv c d x)).symm.toLinearMap))) :
    bundleGrothendieckClass (E := E) (κ := τ) (V := T) =
      bundleGrothendieckClass (E := E) (κ := κ) (V := V) *
        bundleGrothendieckClass (E := E) (κ := η) (V := W) := by
  exact (bundleGrothendieckClass_eq_of_smoothIso
    (fun x => (φ x).trans (weightedTensorCore_fiberEquiv c d x)) hφ hψ).trans
      (weightedTensorCore_bundleGrothendieckClass c d)

/-- The total Chern character of a smoothly identified native tensor
bundle is multiplicative in the genuine even de Rham ring. -/
theorem bundleTotalChernCharacter_tensor_of_smoothIso
    (c : WeightedBundleCharts (E := E) (κ := κ) V ι)
    (d : WeightedBundleCharts (E := E) (κ := η) W ι')
    (φ : ∀ x, T x ≃ₗ[ℂ] (V x ⊗[ℂ] W x))
    (hφ : ContMDiff IT IP ∞ (complexBundleMapTotal (κ := τ) (η := κ × η) (fun x =>
      ((φ x).trans (weightedTensorCore_fiberEquiv c d x)).toLinearMap)))
    (hψ : ContMDiff IP IT ∞ (complexBundleMapTotal (κ := κ × η) (η := τ) (fun x =>
      ((φ x).trans (weightedTensorCore_fiberEquiv c d x)).symm.toLinearMap))) :
    bundleTotalChernCharacter (E := E) (κ := τ) (V := T) =
      bundleTotalChernCharacter (E := E) (κ := κ) (V := V) *
        bundleTotalChernCharacter (E := E) (κ := η) (V := W) := by
  rw [← grothendieckChernCharacter_bundle (E := E) (κ := τ) (V := T),
    bundleGrothendieckClass_tensor_of_smoothIso c d φ hφ hψ, map_mul,
    grothendieckChernCharacter_bundle, grothendieckChernCharacter_bundle]

end IntrinsicTensor

end
end TruthMines.Core.AlgebraicGeometry.Hodge
