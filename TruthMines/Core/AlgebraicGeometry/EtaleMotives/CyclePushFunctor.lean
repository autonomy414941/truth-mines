/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperPrincipalCycle
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ExteriorClosedPush

/-! # Functoriality of the native dimension-graded proper cycle pushforward
The dimensions are attached to the common base field; their monotonicity
matters because an intermediate dimension drop cannot later be recovered.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush

universe u
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] {X Y Z : Scheme.{u}}

/-- The native cycle pushforward is additive; the source cycles have finite
support even when the morphism has positive-dimensional fibres. -/
def nativePushHom [CompactSpace X] (f : X ⟶ Y) [QuasiCompact f]
    (δ : X → ℤ) (ε : Y → ℤ) : AlgebraicCycle X ℤ →+ AlgebraicCycle Y ℤ where
  toFun := AlgebraicCycle.map f δ ε
  map_zero' := by ext y; simp [AlgebraicCycle.map,Function.locallyFinsupp.map_apply]
  map_add' a b := by
    ext y
    let w (x : X) : ℤ := AlgebraicCycle.mapCoeff f δ ε x
    change (∑ᶠ x ∈ f ⁻¹' {y}, (a x + b x) * w x) =
      (∑ᶠ x ∈ f ⁻¹' {y}, a x * w x) + (∑ᶠ x ∈ f ⁻¹' {y}, b x * w x)
    simp_rw [add_mul]
    have hfin (c : AlgebraicCycle X ℤ) : (Function.support (fun x ↦ c x * w x)).Finite :=
      c.finite_support.subset (fun x hx hc ↦ hx (by simp [hc]))
    exact finsum_mem_add_distrib' ((hfin a).inter_of_right _) ((hfin b).inter_of_right _)

/-- The true point multiplicity for a single input point. -/
theorem nativePushHom_single [CompactSpace X] [CompactSpace Y]
    (f : X ⟶ Y) [QuasiCompact f] (δ : X → ℤ) (ε : Y → ℤ) (a : X) (n : ℤ) :
    nativePushHom f δ ε ((cycleFiniteEquiv X).symm (Finsupp.single a n)) =
      (cycleFiniteEquiv Y).symm (Finsupp.single (f a) (n * AlgebraicCycle.mapCoeff f δ ε a)) := by
  classical
  ext y
  change (∑ᶠ x ∈ f ⁻¹' {y}, Finsupp.single a n x * (AlgebraicCycle.mapCoeff f δ ε x : ℤ)) =
    Finsupp.single (f a) (n * _) y
  rw [finsum_mem_def,finsum_eq_single _ a (by
    intro x hne
    by_cases hx : x ∈ f ⁻¹' {y} <;> simp [Set.indicator,hx,Ne.symm hne])]
  by_cases he : f a = y <;> simp [Set.indicator,he]

/-- The cycle coefficient of a composite is the product of the two
individual coefficients for the native field dimensions. -/
theorem mapCoeff_comp_ofField (f : X ⟶ Y) (g : Y ⟶ Z) (s : Z ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] [LocallyOfFiniteType s] (x : X) :
    AlgebraicCycle.mapCoeff (f ≫ g) (CycleDimensionFunction.ofField (f ≫ g ≫ s)).dim
      (CycleDimensionFunction.ofField s).dim x =
    AlgebraicCycle.mapCoeff f (CycleDimensionFunction.ofField (f ≫ g ≫ s)).dim
      (CycleDimensionFunction.ofField (g ≫ s)).dim x *
    AlgebraicCycle.mapCoeff g (CycleDimensionFunction.ofField (g ≫ s)).dim
      (CycleDimensionFunction.ofField s).dim (f x) := by
  let a := (CycleDimensionFunction.ofField (f ≫ g ≫ s)).dim x
  let b := (CycleDimensionFunction.ofField (g ≫ s)).dim (f x)
  let c := (CycleDimensionFunction.ofField s).dim (g (f x))
  have hb : b ≤ a := fieldDimension_image_le f (g ≫ s) x
  have hc : c ≤ b := fieldDimension_image_le g s (f x)
  change (if a = c then (f ≫ g).residueDegree x else 0) =
    (if a = b then f.residueDegree x else 0) * (if b = c then g.residueDegree (f x) else 0)
  by_cases h : a = c
  · have hab : a = b := by omega
    have hbc : b = c := by omega
    simp [h,hbc,scheme_residueDegree_comp,Nat.mul_comm]
  · by_cases hab : a = b
    · have hbc : b ≠ c := fun he ↦ h (hab.trans he)
      simp [hab,hbc]
    · simp [h,hab]

/-- Functoriality of Mathlib's cycle map for finite-type morphisms, with
the actual residue-field dimensions. The intermediate scheme need not be
equidimensional. -/
theorem nativePushHom_comp_ofField [CompactSpace X] [CompactSpace Y] [CompactSpace Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) (s : Z ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] [LocallyOfFiniteType s]
    [QuasiCompact f] [QuasiCompact g] (v : AlgebraicCycle X ℤ) :
    nativePushHom g (CycleDimensionFunction.ofField (g ≫ s)).dim (CycleDimensionFunction.ofField s).dim
      (nativePushHom f (CycleDimensionFunction.ofField (f ≫ g ≫ s)).dim
        (CycleDimensionFunction.ofField (g ≫ s)).dim v) =
    nativePushHom (f ≫ g) (CycleDimensionFunction.ofField (f ≫ g ≫ s)).dim
      (CycleDimensionFunction.ofField s).dim v := by
  apply cycle_induction_on v
  · simp
  · intro a b ha hb
    simp only [map_add,ha,hb]
  · intro x n
    simp only [nativePushHom_single,mapCoeff_comp_ofField,Nat.cast_mul,mul_assoc]
    rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
