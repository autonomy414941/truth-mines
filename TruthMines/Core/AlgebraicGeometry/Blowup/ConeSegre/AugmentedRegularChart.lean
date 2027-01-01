/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.SymmetricAdjoin
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.RegularCompletionGrading
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.AffineConeInFamily
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorBundleOpenChart

/-! # The regular completion chart uses the augmented conormal sheaf itself
The regular sequence is only local; all comparisons use the actual induced
coordinate homomorphism and fix the extra scalar coordinate. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory SymmetricAlgebra Polynomial
open scoped Polynomial
open TruthMines.Core.AlgebraicGeometry.EtaleMotives TruthMines.Core.Algebra.SymmetricGrading
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
open Projectivization
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
def symReindex {A M N : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) : SymmetricAlgebra A M ≃ₐ[A] SymmetricAlgebra A N := by
  let f := SymmetricAlgebra.lift ((ι A N).comp e.toLinearMap)
  let g := SymmetricAlgebra.lift ((ι A M).comp e.symm.toLinearMap)
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro n; simp [f,g,LinearMap.comp_apply]
  · apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro m; simp [f,g,LinearMap.comp_apply]

theorem symReindex_generator {A M N : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) (v : M) :
    symReindex e (ι A M v) = ι A N (e v) := SymmetricAlgebra.lift_ι_apply _ v

private theorem scalarVariable_mem {R : Type u} [CommRing R] (K : Ideal R) (r : R ⧸ K) :
    Polynomial.C (normalOverCenter K r) * Polynomial.X ∈ completionComponent K 1 := by
  have hr := (completionComponent K 1).smul_mem r (completionVariable_mem_one K)
  rw [Algebra.smul_def] at hr
  exact hr

variable {X : Scheme.{u}} (I : X.IdealSheafData) (c : ℕ) (h : LocallyRegularSequence I c)
  (U : X.affineOpens) (b : OpenVectorFrame (conormalModule I) (centerOpen I U) c)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "J" => I.ideal U
local notation "A" => Γ(I.subscheme,centerOpen I U)
local notation "M" => Γ(conormalModule I,centerOpen I U)
local notation "V" => Γ(VectorTotalSpace.augmented (conormalModule I),centerOpen I U)
local notation "q" => comparisonRing I c h U b
local notation "ε" => VectorTotalSpace.augmentedSections (conormalModule I) (centerOpen I U)
attribute [local instance] completionRing

def chartPolynomialEquiv : SymmetricAlgebra A V ≃+* (normalRing J)[X] :=
  (symReindex ε).toRingEquiv.trans ((augmentedSymmetricEquiv A M).toRingEquiv.trans
    (Polynomial.mapEquiv (framedEquiv I c h U b)))

theorem chartPolynomial_generator (w : V) :
    chartPolynomialEquiv I c h U b (ι A V w) =
      C (q (ι A M (ε w).1)) + C (normalOverCenter J ((baseRead I U).hom (ε w).2)) * Polynomial.X := by
  change (augmentedSymmetricEquiv A M ((symReindex ε) (ι A V w))).map (q).hom = _
  rw [symReindex_generator,map_augmented_generator,comparison_commutes_base]

theorem chartPolynomial_scalar (r : A) :
    chartPolynomialEquiv I c h U b (algebraMap A (SymmetricAlgebra A V) r) =
      C (normalOverCenter J ((baseRead I U).hom r)) := by
  change ((augmentedSymmetricEquiv A M) ((symReindex ε) (algebraMap _ _ r))).map (q).hom = _
  rw [AlgEquiv.commutes,AlgEquiv.commutes,Polynomial.algebraMap_apply,Polynomial.map_C,comparison_commutes_base]

/-- The true projective charts use the total grading and retain the scalar S. -/
def completedRegularGraded : gradedPiece A V →+*ᵍ completionComponent J where
  __ := (chartPolynomialEquiv I c h U b).toRingHom
  map_mem := by
    intro n z hz
    change chartPolynomialEquiv I c h U b z ∈ completionComponent J n
    induction hz using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [chartPolynomial_scalar]
      rw [completionComponent,pow_zero,Submodule.mem_one]
      exact ⟨(baseRead I U).hom r,rfl⟩
    | add x y n hx hy ihx ihy =>
      rw [map_add]; exact (completionComponent J n).add_mem ihx ihy
    | mem_mul x hx n y hy ih =>
      obtain ⟨v,rfl⟩ := hx
      have h1 : chartPolynomialEquiv I c h U b (ι A V v) ∈ completionComponent J 1 := by
        rw [chartPolynomial_generator]
        apply Submodule.add_mem
        · apply C_mem_component
          apply (regularChartGraded I c h U b).map_mem
          change _ ∈ (ι A M).range^1
          rw [pow_one]; exact LinearMap.mem_range_self _ _
        · exact scalarVariable_mem J ((baseRead I U).hom (ε v).2)
      rw [map_mul]
      rw [show n.succ = 1 + n by omega]
      exact SetLike.mul_mem_graded h1 ih

/-- Generator equation written entirely with the native conormal ring map.
It separates naturality of the two biproduct projections from chart restriction. -/
theorem completedRegular_generator (w : V) :
    completedRegularGraded I c h U b (ι A V w) =
      C (q (ι A M (ε w).1)) + C (q (algebraMap A (SymmetricAlgebra A M) (ε w).2)) * Polynomial.X := by
  change chartPolynomialEquiv I c h U b (ι A V w) = _
  rw [chartPolynomial_generator,comparison_commutes_base]

theorem completedRegular_scalar (r : A) :
    completedRegularGraded I c h U b (algebraMap A (SymmetricAlgebra A V) r) =
      C (q (algebraMap A (SymmetricAlgebra A M) r)) := by
  change chartPolynomialEquiv I c h U b (algebraMap A (SymmetricAlgebra A V) r) = _
  rw [chartPolynomial_scalar,comparison_commutes_base]

theorem completedRegular_bijective : Function.Bijective (completedRegularGraded I c h U b) :=
  (chartPolynomialEquiv I c h U b).bijective

end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end
