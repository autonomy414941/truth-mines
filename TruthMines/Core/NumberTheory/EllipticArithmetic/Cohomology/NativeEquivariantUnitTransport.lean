/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousGroupEquivalence
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeContinuousLongExact

/-! Functorial transport along an actual topological group equivalence
and an equivariant coefficient isomorphism. The forward map is the
native cohomology map, not merely an abstract group identification. -/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

set_option backward.isDefEq.respectTransparency false
universe u
variable {k G H : Type u} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

theorem nativeCohomologyMap_congr {X : TopRep.{u,u,u} k G} {Y : TopRep.{u,u,u} k H}
    {φ ψ : H →ₜ* G} (f : TopRep.res φ X ⟶ Y) (g : TopRep.res ψ X ⟶ Y)
    (hφ : φ = ψ) (hfg : ∀ a : X, f.hom a = g.hom a) (n : ℕ) :
    _root_.ContinuousCohomology.map φ f n = _root_.ContinuousCohomology.map ψ g n := by
  subst ψ
  have h : f = g := by ext a; exact hfg a
  rw [h]

variable [DiscreteTopology k]
variable {A : Rep.{u,u,u} k G} {B : Rep.{u,u,u} k H}
variable (e : H ≃ₜ* G) (f : A ≃ₗ[k] B)
  (hf : ∀ (g : H) (a : A), f (A.ρ (e g) a) = B.ρ g (f a))

/-- The coefficient intertwiner of a native equivalence. -/
def nativeEquivariantRepMap : Rep.res e.toMonoidHom A ⟶ B :=
  Rep.ofHom ⟨f.toLinearMap,fun g => LinearMap.ext fun a => hf g a⟩

include hf in
theorem inverseEquivariant (g : G) (b : B) :
    f.symm (B.ρ (e.symm g) b) = A.ρ g (f.symm b) := by
  apply f.injective
  rw [LinearEquiv.apply_symm_apply]
  calc
    _ = B.ρ (e.symm g) (f (f.symm b)) := by rw [LinearEquiv.apply_symm_apply]
    _ = f (A.ρ (e (e.symm g)) (f.symm b)) := (hf _ _).symm
    _ = _ := by rw [e.apply_symm_apply]

/-- Transport along the actual group and linear coefficient equivalences,
with an inverse induced by the inverse group and coefficient maps. -/
def nativeEquivariantCohomologyIso (n : ℕ) :
    continuousCohomology n (discreteTopRep A) ≅ continuousCohomology n (discreteTopRep B) where
  hom := _root_.ContinuousCohomology.map (ContinuousMonoidHom.toContinuousMonoidHom e)
    (discreteTopHom (nativeEquivariantRepMap e f hf)) n
  inv := _root_.ContinuousCohomology.map (ContinuousMonoidHom.toContinuousMonoidHom e.symm)
    (discreteTopHom (nativeEquivariantRepMap e.symm f.symm (inverseEquivariant e f hf))) n
  hom_inv_id := by
    rw [← _root_.ContinuousCohomology.map_comp]
    rw [← _root_.ContinuousCohomology.map_id (discreteTopRep A) n]
    apply nativeCohomologyMap_congr
    · ext x; exact e.apply_symm_apply x
    · intro a; exact f.symm_apply_apply a
  inv_hom_id := by
    rw [← _root_.ContinuousCohomology.map_comp]
    rw [← _root_.ContinuousCohomology.map_id (discreteTopRep B) n]
    apply nativeCohomologyMap_congr
    · ext x; exact e.symm_apply_apply x
    · intro b; exact f.apply_symm_apply b

/-- The additive form of the actual native equivalence. -/
def nativeEquivariantCohomologyEquiv (n : ℕ) :
    continuousCohomology n (discreteTopRep A) ≃+
      continuousCohomology n (discreteTopRep B) :=
  (((forget₂ (TopModuleCat k) (ModuleCat k)).mapIso
    (nativeEquivariantCohomologyIso e f hf n)).toLinearEquiv.toAddEquiv)

section Discrete

variable {R Γ : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ]
  {X Y Z : Rep.{0} R Γ}

/-- Genuine coefficient maps on native discrete cohomology compose. -/
theorem nativeDiscreteCohomologyMap_comp_apply (a : X ⟶ Y) (b : Y ⟶ Z) (n : ℕ)
    (x : continuousCohomology n (discreteTopRep X)) :
    nativeDiscreteCohomologyMap (a ≫ b) n x =
      nativeDiscreteCohomologyMap b n (nativeDiscreteCohomologyMap a n x) := by
  apply (nativeDiscreteHomologyEquiv Z n).injective
  rw [nativeDiscreteHomologyEquiv_natural,nativeDiscreteHomologyEquiv_natural,
    nativeDiscreteHomologyEquiv_natural]
  let F := nativeDiscreteCochainsFunctor (k := R) (G := Γ) ⋙
    homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) n
  change F.map (a ≫ b) (nativeDiscreteHomologyEquiv X n x) =
    F.map b (F.map a (nativeDiscreteHomologyEquiv X n x))
  rw [F.map_comp]
  rfl

theorem nativeDiscreteCohomologyMap_id_apply (n : ℕ)
    (x : continuousCohomology n (discreteTopRep X)) :
    nativeDiscreteCohomologyMap (𝟙 X) n x = x := by
  apply (nativeDiscreteHomologyEquiv X n).injective
  rw [nativeDiscreteHomologyEquiv_natural]
  let F := nativeDiscreteCochainsFunctor (k := R) (G := Γ) ⋙
    homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) n
  change F.map (𝟙 X) (nativeDiscreteHomologyEquiv X n x) = _
  rw [F.map_id]
  rfl

theorem nativeDiscreteCohomologyMap_zero_apply (n : ℕ)
    (x : continuousCohomology n (discreteTopRep X)) :
    nativeDiscreteCohomologyMap (0 : X ⟶ Y) n x = 0 := by
  apply (nativeDiscreteHomologyEquiv Y n).injective
  rw [nativeDiscreteHomologyEquiv_natural]
  let F := nativeDiscreteCochainsFunctor (k := R) (G := Γ) ⋙
    homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) n
  change F.map (0 : X ⟶ Y) (nativeDiscreteHomologyEquiv X n x) =
    nativeDiscreteHomologyEquiv Y n 0
  rw [F.map_zero]; simp

theorem nativeDiscreteCohomologyMap_neg_apply (a : X ⟶ Y) (n : ℕ)
    (x : continuousCohomology n (discreteTopRep X)) :
    nativeDiscreteCohomologyMap (-a) n x = - nativeDiscreteCohomologyMap a n x := by
  apply (nativeDiscreteHomologyEquiv Y n).injective
  rw [map_neg,nativeDiscreteHomologyEquiv_natural,nativeDiscreteHomologyEquiv_natural]
  let F := nativeDiscreteCochainsFunctor (k := R) (G := Γ) ⋙
    homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) n
  change F.map (-a) (nativeDiscreteHomologyEquiv X n x) =
    - F.map a (nativeDiscreteHomologyEquiv X n x)
  rw [F.map_neg]; rfl

end Discrete

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
