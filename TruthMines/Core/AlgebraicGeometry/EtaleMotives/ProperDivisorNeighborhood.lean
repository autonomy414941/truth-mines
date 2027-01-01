/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteSchemeDivisor
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldCycleDimension
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Finiteness around a prime divisor of an equidimensional proper map
For a dominant proper morphism of integral varieties of the same dimension,
fibres at codimension one are finite. Restricting to a neighbourhood therefore
reduces the principal-divisor calculation to the scheme-theoretic finite norm. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Algebra Cardinal

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush

universe u
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] {X Y : Scheme.{u}}

/-- Dimension over the common field cannot increase under the map on points. -/
theorem fieldDimension_image_le (f : X ⟶ Y) (s : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [LocallyOfFiniteType s] (x : X) :
    (CycleDimensionFunction.ofField s).dim (f x) ≤ (CycleDimensionFunction.ofField (f ≫ s)).dim x := by
  let := (pointScalar s (f x)).hom.toAlgebra
  let := (pointScalar (f ≫ s) x).hom.toAlgebra
  let g : Y.residueField (f x) →ₐ[K] X.residueField x :=
    { (f.residueFieldMap x).hom with
      commutes' := fun k ↦ congrArg (fun t : CommRingCat.of K ⟶ X.residueField x ↦ t k)
        (pointScalar_comp f s x) }
  exact Nat.cast_le.mpr <| Cardinal.toNat_le_toNat (trdeg_le_of_injective g g.injective)
    (pointTranscendenceDegree_lt_aleph0 (f ≫ s) x)

/-- Over a prime divisor, dimensions of all points in the fibre are exactly
the target dimension for an equal-dimensional dominant map. -/
theorem fieldDimension_eq_above_divisor [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [IsDominant f] (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s]
    (hd : (CycleDimensionFunction.ofField (f ≫ s)).dim (genericPoint X) =
      (CycleDimensionFunction.ofField s).dim (genericPoint Y))
    {y : Y} (hy : coheight y = 1) {x : X} (hx : f x = y) :
    (CycleDimensionFunction.ofField (f ≫ s)).dim x = (CycleDimensionFunction.ofField s).dim y := by
  let δ := CycleDimensionFunction.ofField (f ≫ s)
  let ε := CycleDimensionFunction.ofField s
  have hstep : ε.dim (genericPoint Y) = ε.dim y + 1 := ε.step (codimensionOne_covBy_generic hy)
  have hyη : y ≠ genericPoint Y := (codimensionOne_covBy_generic hy).1.ne
  have hxη : x ≠ genericPoint X := fun e ↦ hyη (hx.symm.trans ((congrArg f e).trans (map_generic_of_dominant f)))
  have ηx : genericPoint X ⤳ x := (genericPoint_spec X).specializes (Set.mem_univ x)
  have hlt : x < genericPoint X := lt_of_le_not_ge ηx (fun hx ↦ hxη (Specializes.antisymm hx ηx).eq)
  have hl := δ.strictMono hlt
  have hh := fieldDimension_image_le f s x
  change ε.dim (f x) ≤ δ.dim x at hh
  rw [hx] at hh
  change δ.dim (genericPoint X) = ε.dim (genericPoint Y) at hd
  change δ.dim x = ε.dim y
  omega

/-- A proper dominant generically equidimensional map is finite near every
prime divisor of the target (Stacks 42.16.2). The dimensions used here are
transcendence degrees of the actual residue fields. -/
theorem proper_finite_near_divisor [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsProper f] [IsDominant f] (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s]
    (hd : (CycleDimensionFunction.ofField (f ≫ s)).dim (genericPoint X) =
      (CycleDimensionFunction.ofField s).dim (genericPoint Y))
    (y : Y) (hy : coheight y = 1) : ∃ V : Y.Opens, y ∈ V ∧ IsFinite (f ∣_ V) := by
  let δ := CycleDimensionFunction.ofField (f ≫ s)
  have heq (x : X) (hx : f x = y) := fieldDimension_eq_above_divisor f s hd hy hx
  let : T1Space (f.fiber y) := t1Space_iff_specializes_imp_eq.mpr (by
    intro a b hab
    apply (f.fiberι y).isEmbedding.injective
    have hb : f (f.fiberι y b) = y := (f.fiberHomeo y b).prop
    have ha : f (f.fiberι y a) = y := (f.fiberHomeo y a).prop
    have hle : f.fiberι y b ≤ f.fiberι y a := hab.map (f.fiberι y).continuous
    by_contra hne
    have hstrict : f.fiberι y b < f.fiberι y a := lt_of_le_not_ge hle (fun hh ↦
      hne ((show f.fiberι y a ⤳ f.fiberι y b from hle).antisymm hh).eq)
    have hlt := δ.strictMono hstrict
    rw [heq _ ha,heq _ hb] at hlt
    exact lt_irrefl _ hlt)
  have : LocallyOfFiniteType (f.fiberToSpecResidueField y) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  have : _root_.AlgebraicGeometry.IsNoetherian (f.fiber y) :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField y) }
  have huniv : (Set.univ : Set (f.fiber y)).Finite := by
    rw [← sUnion_irreducibleComponents]
    apply NoetherianSpace.finite_irreducibleComponents.sUnion
    intro C hC
    have hgc := hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hC)
    rw [← hgc.def,closure_singleton]
    exact Set.finite_singleton _
  apply exists_isFinite_morphismRestrict_of_finite_preimage_singleton f y
  simpa only [Set.image_univ,Scheme.Hom.range_fiberι] using huniv.image (f.fiberι y)

/-- The principal-divisor norm formula at codimension one for arbitrary
proper dominant equal-dimensional varieties, not just finite morphisms. -/
theorem proper_norm_order [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [IsProper f] [IsDominant f] (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s]
    (hd : (CycleDimensionFunction.ofField (f ≫ s)).dim (genericPoint X) =
      (CycleDimensionFunction.ofField s).dim (genericPoint Y))
    (z : X.functionField) (hz : z ≠ 0) (y : Y) (hy : coheight y = 1) :
    Y.ord (schemeFieldNorm f z) y =
      ∑ᶠ x : f ⁻¹' {y}, (f.residueDegree x.1 : ℤ) * X.ord z x.1 := by
  obtain ⟨U,hyU,hf⟩ := proper_finite_near_divisor f s hd y hy
  let V := f ⁻¹ᵁ U
  let j := U.ι
  let i := V.ι
  let f' := f ∣_ U
  let y' : U := ⟨y,hyU⟩
  let : Nonempty U := ⟨y'⟩
  obtain ⟨x,hx⟩ := f.surjective y
  let : Nonempty V := ⟨⟨x, show f x ∈ U from hx ▸ hyU⟩⟩
  let : IsFinite f' := hf
  let : IsDominant f' := IsZariskiLocalAtTarget.restrict (inferInstanceAs (IsDominant f)) U
  have h : f' ≫ j = i ≫ f := morphismRestrict_ι f U
  have hr : Set.range i = f ⁻¹' Set.range j := by rw [V.range_ι,U.range_ι]; rfl
  have hy' : coheight (show U.toScheme from y') = 1 := (j.isOpenEmbedding.coheight_eq j).symm.trans hy
  have hz' := ((isUnit_iff_ne_zero.mpr hz).map (openFunctionFieldIso i).hom.hom).ne_zero
  exact norm_order_of_chart f f' i j h hr z y' (finite_norm_order f' _ hz' y' hy')

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
