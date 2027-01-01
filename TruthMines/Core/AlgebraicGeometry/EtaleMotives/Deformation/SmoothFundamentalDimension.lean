/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.SmoothGeometricDiagonal
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineBundleChow
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FundamentalChowCap
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteFlatChowTrace
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldChowNormalization
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # Dimension of the fundamental class of a smooth scheme over a field
Smooth charts have an étale morphism to polynomial affine space over a base
chart. An étale morphism has pure relative dimension zero. We obtain the
canonical Chow degree from the true residue-field dimension function. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open TruthMines.Core.AlgebraicGeometry.Hodge
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k]
private theorem smoothChart_fundamental {T : Scheme.{u}} (t : T ⟶ Spec (.of k))
    [_root_.AlgebraicGeometry.IsNoetherian T] [LocallyOfFiniteType t] [QuasiCompact t]
    (d : ℕ) (hp : FibersOfPureDimension t d) :
    fundamentalCycle T ∈ degreeCycles (.ofField t) (d:ℤ) := by
  have hb : fundamentalCycle (Spec (.of k)) ∈ degreeCycles (.ofField (𝟙 _)) 0 := by
    rw [point_degreeCycles_top]; trivial
  have hp' := (fiberPullGraded t (𝟙 _) hp 0 ⟨_,hb⟩).prop
  change fiberPullCycle t (fundamentalCycle (Spec (.of k))) ∈ degreeCycles _ _ at hp'
  simpa only [fiberPullCycle_fundamental,Category.comp_id,zero_add] using hp'

private instance polyLft (R : Type u) [CommRing R] (d : ℕ) :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin d) R))) :=
  (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
private instance polyFlat (R : Type u) [CommRing R] (d : ℕ) :
    Flat (Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin d) R))) :=
  _root_.AlgebraicGeometry.Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

private theorem polyFibers (R : Type u) [CommRing R] (d : ℕ) :
    FibersOfPureDimension (Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin d) R))) d := by
  let N := ULift.{u} (Fin d)
  let eRing : MvPolynomial N R ≃ₐ[R] MvPolynomial (Fin d) R := MvPolynomial.renameEquiv R Equiv.ulift
  let b := Scheme.Spec.mapIso (eRing.toRingEquiv.toCommRingCatIso.op)
  let e := b.hom ≫ (AffineSpace.SpecIso N (.of R)).inv
  have he : e ≫ 𝔸(N; Spec (.of R)) ↘ Spec (.of R) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin d) R)) := by
    dsimp only [e]
    rw [Category.assoc,AffineSpace.SpecIso_inv_over]
    change Spec.map (CommRingCat.ofHom eRing.toRingHom) ≫ Spec.map _ = _
    rw [←Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext eRing.commutes)
  have ha := FibersOfPureDimension.comp e (𝔸(N; Spec (.of R)) ↘ Spec (.of R))
    (affineBundle_pureDimension N _) (ChowPush.quasiFinite_pureDimension_zero e)
  simpa only [he,Nat.add_zero,N,Nat.card_ulift,Nat.card_fin] using ha

/-- The fundamental cycle of any smooth finite-type k-scheme of constant
relative dimension d is a genuine homogeneous cycle of degree d. -/
theorem smoothFundamental_degree {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [_root_.AlgebraicGeometry.IsNoetherian X]
    (d : ℕ) [SmoothOfRelativeDimension d s] :
    fundamentalCycle X ∈ degreeCycles (.ofField s) (d:ℤ) := by
  apply fundamentalCycle_mem_of_genericDegree
  intro η
  obtain ⟨U,hU,V,hV,hη,e,hα⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n:=d) (f:=s) η.val
  let R := Γ(Spec (.of k),U)
  let B := Γ(X,V)
  let A := MvPolynomial (Fin d) R
  let α := (s.appLE U V e).hom
  let _ : Algebra R B := α.toAlgebra
  obtain ⟨a,wa,ha⟩ := hα.exists_etale_mvPolynomial
  let l : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom a)
  let _ : Algebra A B := a.toAlgebra
  have : Algebra.Etale A B := RingHom.etale_algebraMap.mp ha
  have : LocallyQuasiFinite l := (HasRingHomProperty.Spec_iff (P:=@LocallyQuasiFinite)).mpr (RingHom.quasiFinite_algebraMap.mpr inferInstance)
  have : Etale l := (HasRingHomProperty.Spec_iff (P:=@Etale)).mpr ha
  let q : Spec (.of A) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom MvPolynomial.C)
  have hq : LocallyOfFiniteType q := by dsimp [q,A]; infer_instance
  have hfactor : (l ≫ q) ≫ hU.fromSpec = hV.fromSpec ≫ s := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec s hU hV e]
    dsimp only [l,q]
    rw [← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext wa
  have hl := FibersOfPureDimension.comp l q (polyFibers R d) (ChowPush.quasiFinite_pureDimension_zero l)
  have hfull := FibersOfPureDimension.comp (l≫q) hU.fromSpec (ChowPush.quasiFinite_pureDimension_zero _) hl
  have hp' : FibersOfPureDimension (hV.fromSpec ≫ s) d := by simpa only [hfactor,Nat.add_zero,Nat.zero_add] using hfull
  let := noetherianOverField (hV.fromSpec ≫ s)
  have hb := smoothChart_fundamental (hV.fromSpec ≫ s) d hp'
  obtain ⟨w,hw⟩ : η.val ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hη
  have hn : fundamentalCycle X η.val ≠ 0 := by
    rw [fundamentalCycle_apply,if_pos η.prop]; exact_mod_cast (genericMultiplicity_pos η.prop).ne'
  have hc := (fiberPullCycle_apply_open hV.fromSpec (fundamentalCycle X) w).symm.trans
    (congrArg (fun z : AlgebraicCycle _ ℤ ↦ z w) (fiberPullCycle_fundamental hV.fromSpec))
  rw [hw] at hc
  have hw' := (mem_degreeCycles _ _ _).mp hb w (hc ▸ hn)
  rw [← ofField_onOpen] at hw'
  change (CycleDimensionFunction.ofField s).dim (hV.fromSpec w) = _ at hw'
  rwa [hw] at hw'
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
