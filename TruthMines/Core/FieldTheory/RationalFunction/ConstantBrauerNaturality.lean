/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.RationalFunction.ConstantStageMaps
public import TruthMines.Core.Algebra.BrauerGroup.GaloisCohomology
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeEquivariantUnitTransport

/-! The genuine relative Brauer comparison commutes with adjoining a
rational indeterminate. We compare actual finite quotient factor sets,
then use the native directed-limit continuous cohomology comparison. -/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation groupCohomology
open scoped RatFunc
open TruthMines.Core.Algebra.BrauerGroup
open TruthMines.Core.Algebra.CentralSimple.CrossedProduct
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.FieldTheory.RationalFunction

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]
attribute [local instance] Polynomial.algebra
local instance : IsGalois (RatFunc K) (RatFunc L) := constant_isGalois
local notation "Γ" => (Gal(L/K))
local notation "Γt" => (Gal(RatFunc L/RatFunc K))
local notation "e" => (constantGaloisHomeomorph (K := K) (L := L))
local notation "Au" => (factorRep K L)
local notation "Atu" => (factorRep (RatFunc K) (RatFunc L))

/-- The actual constant unit inclusion, equivariant for the
restriction of rational-function Galois automorphisms. -/
def constantUnitRepMap : Rep.res (e).symm.toMonoidHom Au ⟶ Atu := by
  let f : Additive Lˣ →+ Additive (RatFunc L)ˣ :=
    (Units.map (algebraMap L (RatFunc L)).toMonoidHom).toAdditive
  refine Rep.ofHom ⟨{toFun := f, map_add' := f.map_add, map_smul' := fun r x => f.map_zsmul r.down x},?_⟩
  intro g
  apply LinearMap.ext
  intro a
  apply congrArg Additive.ofMul
  apply Units.ext
  change algebraMap L (RatFunc L) ((e).symm g a.toMul.val) =
    g (algebraMap L (RatFunc L) a.toMul.val)
  exact restrictConstantAut_apply g a.toMul.val

/-- The actual native continuous map obtained by scalar extension of
the coefficient units and restriction along the constant Galois
group equivalence. -/
abbrev constantUnitCohomologyMap (n : ℕ) :
    continuousCohomology n (galoisBrauerUnitTop K L) ⟶
      continuousCohomology n (galoisBrauerUnitTop (RatFunc K) (RatFunc L)) :=
  _root_.ContinuousCohomology.map (ContinuousMonoidHom.toContinuousMonoidHom (e).symm)
    (discreteTopHom (constantUnitRepMap (K := K) (L := L))) n

variable (N : OpenNormalSubgroup (Gal(L/K)))
local notation "Nt" => (constantStage (K := K) (L := L) N)

/-- Extension of the actual finite quotient cohomology class. -/
abbrev constantQuotientH2Map :
    H2 (galoisStageRep (K := K) (L := L) N) ⟶ H2 (galoisStageRep (K := RatFunc K) (L := RatFunc L) Nt) :=
  groupCohomology.map (constantQuotientEquiv N).symm.toMonoidHom
    (constantQuotientCoeffMap N) 2

/-- At a finite quotient, the canonical stage cocycle identifies the
extended class with the actual extended field factor set. -/
theorem constantStage_factorSet (z : cocycles₂ (galoisStageRep (K := K) (L := L) N)) :
    galoisStageToFieldCocycle Nt (mapCocycles₂ (constantQuotientEquiv N).symm.toMonoidHom
      (constantQuotientCoeffMap N) z) =
    baseChangeFactorSet (K := K) (F := RatFunc K)
      (L := galoisFixedField N) (M := galoisFixedField Nt) (constantStageCoeffAlgHom N) (constantStageAutEquiv N)
      (constantStageCoeffAlgHom_equivariant N) (galoisStageToFieldCocycle N z) := by
  apply Subtype.ext
  funext gh
  rcases gh with ⟨g,h⟩
  change (galoisFixedUnitLinearEquiv Nt).symm
    ((constantQuotientCoeffMap N).hom
      (z ((constantQuotientEquiv N).symm ((galoisQuotientEquiv Nt).symm g),
        (constantQuotientEquiv N).symm ((galoisQuotientEquiv Nt).symm h)))) = _
  let a := z ((constantQuotientEquiv N).symm ((galoisQuotientEquiv Nt).symm g),
    (constantQuotientEquiv N).symm ((galoisQuotientEquiv Nt).symm h))
  apply congrArg Additive.ofMul
  apply Units.ext
  apply Subtype.ext
  change ((galoisFixedUnitLinearEquiv Nt).symm ((constantQuotientCoeffMap N).hom a)).toMul.val.val =
    (constantStageCoeffAlgHom N ((galoisStageToFieldCocycle N z
      ((constantStageAutEquiv N).symm g,(constantStageAutEquiv N).symm h)).toMul.val)).val
  rw [galoisFixedUnitLinearEquiv_symm_val, constantQuotientCoeffMap_value,
    constantStageCoeffAlgHom_val, galoisStageToFieldCocycle_apply,
    galoisFixedUnitLinearEquiv_symm_val]
  congr 2 <;> simp [a,constantStageAutEquiv]

/-- At a finite stage the actual crossed-product map preserves the
scalar-extension square. -/
theorem constantStage_brauer_natural (x : H2 (galoisStageRep (K := K) (L := L) N)) :
    brauerBaseChange (K := K) (L := RatFunc K)
      (relativeBrauerMap ((galoisStageH2Iso N).hom x)).val =
        (relativeBrauerMap ((galoisStageH2Iso Nt).hom (constantQuotientH2Map N x))).val := by
  induction x using H2_induction_on with
  | h z =>
    rw [galoisStageH2Iso_π,relativeBrauerMap_π]
    have hz := H2π_comp_map_apply (constantQuotientEquiv N).symm.toMonoidHom
      (constantQuotientCoeffMap N) z
    change constantQuotientH2Map N (H2π _ z) = _ at hz
    rw [hz,galoisStageH2Iso_π,relativeBrauerMap_π,constantStage_factorSet]
    exact baseChangeCrossedBrauerClass (K := K) (F := RatFunc K)
      (L := galoisFixedField N) (M := galoisFixedField Nt) (constantStageCoeffAlgHom N) (constantStageAutEquiv N)
      (constantStageCoeffAlgHom_equivariant N) (galoisStageToFieldCocycle N z) (constantStage_degree N)

/-- Inflation of an actual finite ordinary cohomology class into the
native continuous cohomology on the original Galois group. -/
abbrev stageInflationH2 {F M : Type u} [Field F] [Field M] [Algebra F M] [IsGalois F M]
    (U : OpenNormalSubgroup (Gal(M/F))) (x : H2 (galoisStageRep U)) :
    continuousCohomology 2 (galoisBrauerUnitTop F M) :=
  _root_.ContinuousCohomology.map (openNormalProjection U)
    (discreteTopHom (finiteQuotientIncl (factorRep F M) U)) 2
      ((discreteContinuousCohomologyEquiv
        (finiteQuotientTop (factorRep F M) U) 2).symm x)

/-- The relative continuous comparison on an actual inflated finite
stage class. -/
theorem relativeBrauer_stageInflation {F M : Type u} [Field F] [Field M] [Algebra F M] [IsGalois F M]
    (U : OpenNormalSubgroup (Gal(M/F))) (x : H2 (galoisStageRep U)) :
    (relativeGaloisBrauerAddEquiv F M (stageInflationH2 U x)).toMul.val =
      (relativeBrauerMap ((galoisStageH2Iso U).hom x)).val := by
  classical
  have h := finiteQuotientCohomologyEquiv_of (factorRep F M) 2 (OrderDual.toDual U) x
  change _ = stageInflationH2 U x at h
  exact (congrArg (fun y => (relativeGaloisBrauerAddEquiv F M y).toMul.val) h.symm).trans
    (relativeGaloisBrauerAddEquiv_stage F M (OrderDual.toDual U) x)


/-- Native inflation commutes with the actual maps of finite quotient
groups and invariant coefficient units. -/
theorem constantStageInflation_natural (x : H2 (galoisStageRep (K := K) (L := L) N)) :
    constantUnitCohomologyMap (K := K) (L := L) 2 (stageInflationH2 (F := K) (M := L) N x) =
      stageInflationH2 (F := RatFunc K) (M := RatFunc L) Nt (constantQuotientH2Map N x) := by
  let φ := openNormalProjection N
  let φt := openNormalProjection Nt
  let ψ := ContinuousMonoidHom.toContinuousMonoidHom (e).symm
  let θ : (Γt ⧸ ((Nt).toSubgroup : Subgroup Γt)) →ₜ* (Γ ⧸ (N.toSubgroup : Subgroup Γ)) :=
    ⟨(constantQuotientEquiv N).symm.toMonoidHom,continuous_of_discreteTopology⟩
  let f := discreteTopHom (finiteQuotientIncl Au N)
  let g := discreteTopHom (constantUnitRepMap (K := K) (L := L))
  let f' := discreteTopHom (constantQuotientCoeffMap N)
  let g' := discreteTopHom (finiteQuotientIncl Atu Nt)
  let a := (discreteContinuousCohomologyEquiv (finiteQuotientTop Au N) 2).symm x
  have hstage :
      (discreteContinuousCohomologyEquiv (finiteQuotientTop Atu Nt) 2).symm
        (constantQuotientH2Map N x) = _root_.ContinuousCohomology.map θ f' 2 a := by
    apply (discreteContinuousCohomologyEquiv (finiteQuotientTop Atu Nt) 2).injective
    rw [LinearEquiv.apply_symm_apply, discreteContinuousCohomologyEquiv_natural]
    change _ = groupCohomology.map θ.toMonoidHom
      (Rep.ofHom f'.hom.toIntertwiningMap) 2
      (discreteContinuousCohomologyEquiv (finiteQuotientTop Au N) 2 a)
    have ha : discreteContinuousCohomologyEquiv (finiteQuotientTop Au N) 2 a = x :=
      LinearEquiv.apply_symm_apply _ _
    rw [ha]
    rfl
  change _root_.ContinuousCohomology.map ψ g 2
    (_root_.ContinuousCohomology.map φ f 2 a) =
      _root_.ContinuousCohomology.map φt g' 2
      ((discreteContinuousCohomologyEquiv (finiteQuotientTop Atu Nt) 2).symm (constantQuotientH2Map N x))
  rw [hstage]
  have hc : _root_.ContinuousCohomology.map (φ.comp ψ) ((TopRep.resFunctor ψ.toMonoidHom).map f ≫ g) 2 =
      _root_.ContinuousCohomology.map (θ.comp φt) ((TopRep.resFunctor φt.toMonoidHom).map f' ≫ g') 2 := by
    apply nativeCohomologyMap_congr
    · ext h
      change openNormalProjection N ((e).symm h) = (constantQuotientEquiv N).symm (openNormalProjection Nt h)
      apply (constantQuotientEquiv N).injective
      rw [constantQuotientEquiv_projection, MulEquiv.apply_symm_apply, (e).apply_symm_apply]
    · intro b
      apply congrArg Additive.ofMul
      apply Units.ext
      change algebraMap L (RatFunc L) b.val.toMul.val =
        ((constantQuotientCoeffMap N).hom b).val.toMul.val
      exact (constantQuotientCoeffMap_value N b).symm
  have h₁ := _root_.ContinuousCohomology.map_comp φ ψ f g 2
  have h₂ := _root_.ContinuousCohomology.map_comp θ φt f' g' 2
  exact congrArg (fun t => t a) (h₁.symm.trans (hc.trans h₂))

/-- The genuine continuous Brauer comparison respects scalar extension
to the rational function field. Every cohomology class descends to a
finite quotient, where the claim is the crossed-product base-change
identity. -/
theorem constantBrauer_natural (x : continuousCohomology 2 (galoisBrauerUnitTop K L)) :
    brauerBaseChange (K := K) (L := RatFunc K) (relativeGaloisBrauerAddEquiv K L x).toMul.val =
      (relativeGaloisBrauerAddEquiv (RatFunc K) (RatFunc L)
        (constantUnitCohomologyMap 2 x)).toMul.val := by
  classical
  let F := finiteQuotientCohomologyEquiv Au 2
  obtain ⟨i,b,hb⟩ := Module.DirectLimit.exists_of (F.symm x)
  have hx : x = stageInflationH2 (OrderDual.ofDual i) b := by
    rw [← F.apply_symm_apply x, ← hb]
    exact finiteQuotientCohomologyEquiv_of Au 2 i b
  rw [hx,constantStageInflation_natural,relativeBrauer_stageInflation,relativeBrauer_stageInflation]
  exact constantStage_brauer_natural (OrderDual.ofDual i) b

end TruthMines.Core.FieldTheory.RationalFunction
