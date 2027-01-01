module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCompactCechAcyclicity
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleFieldGmDirectVanishing
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FundamentalDivisorSequence
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleClosedImmersionCohomology
public import TruthMines.Core.AlgebraicGeometry.SmoothRegular
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricSurfaceBalance
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGenericGraphField
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowCodimension
public import TruthMines.Core.FieldTheory.C1.Tsen
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# EtaleCurveGmHigherVanishing

The higher vanishing theorem of Stacks Project, Étale Cohomology, Theorem 59.68.5: in all degrees at least two the actual small étale multiplicative-group cohomology of a smooth algebraic curve over an algebraically closed field vanishes. The proof combines the fundamental exact sequence, C1-field acyclicity, and cohomology of the native coproduct of closed-point divisor sheaves.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 600000

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry Order
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveDivisorSupport
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.FundamentalDivisorSequence
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleGlobalSupportExt
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveDivisorStalk
open TruthMines.Core.FieldTheory.C1
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleDirectSumModel TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCompactCoproduct TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCoproductCohomology TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleFieldDirectGlobal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCurveGmVanishing
variable (X : Scheme.{0}) [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
  (hd : krullDim X = 1) (hreg : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))
  (hC1 : IsC1Field X.functionField)
  (hres : ∀ p : ClosedPoint (X:=X), IsSepClosed (X.residueField p.val))
include hres in
theorem pointDivisorCohomZero (p : ClosedPoint (X:=X)) (n : ℕ) :
    Subsingleton (etaleH X (pointDivisorSheaf X p) (n+1)) := by
  letI := hres p
  letI := subsingleton_etaleH_succ_of_isSepClosed (X.residueField p.val) n (constantGenerator _)
  exact (closedCohomologyEquiv (i p) (constantGenerator _) (n+1)).injective.subsingleton

def divSumIso : divisorSheaf X ≅ sumSheaf (pointDivisorSheaf X) :=
  (colimit.isColimit (Discrete.functor (pointDivisorSheaf X))).coconePointUniqueUpToIso
    (sumSheafIsColimit (pointDivisorSheaf X))

include hres in
theorem divisorCohomZero (n : ℕ) : Subsingleton (etaleH X (divisorSheaf X) (n+1)) := by
  letI := sumGlobalAcyclic n (pointDivisorSheaf X) (pointDivisorCohomZero X hres)
  let e := Sheaf.H.map (divSumIso X).hom (n+1)
  have hinj : Function.Injective e := by
    intro a b hab
    have hleft (x : etaleH X (divisorSheaf X) (n+1)) :
        Sheaf.H.map (divSumIso X).inv (n+1) (e x) = x := by
      change Sheaf.H.map (divSumIso X).inv (n+1)
        (Sheaf.H.map (divSumIso X).hom (n+1) x) = x
      rw [← Sheaf.H.map_comp_apply, Iso.hom_inv_id,Sheaf.H.map_id_apply]
    rw [← hleft a,← hleft b,hab]
  exact hinj.subsingleton

include hd hreg hC1 hres in
theorem gmCurveHigherVanishing (n : ℕ) :
    Subsingleton (etaleH X (gmSheaf X) (n+2)) := by
  let S := fundamentalDivisorSequence hd hreg
  have hS := fundamentalDivisorSequence_shortExact hd hreg
  have hgen : Subsingleton (etaleH X S.X₂ (n+2)) :=
    fieldDirectGmGlobalZero X.functionField (ChowPush.genericMap X) hC1 (n+1)
  have hdiv : Subsingleton (etaleH X S.X₃ (n+1)) := divisorCohomZero X hres n
  refine subsingleton_of_forall_eq 0 (fun x => ?_)
  have hz : Sheaf.H.map S.f (n+2) x = 0 := hgen.elim _ _
  obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₁ hS x hz rfl
  rw [← hy,hdiv.elim y 0,map_zero]
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCurveGmVanishing
end

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open Algebra Cardinal Order
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.RegularCurve
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveDivisorSupport
open TruthMines.Core.FieldTheory.C1
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCurveGmVanishing

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleAlgebraicCurveGmVanishing
variable {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
  [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X] (f : X ⟶ Spec (.of k))
  [LocallyOfFiniteType f] (hd : krullDim X = 1)
private theorem closedScalarIso (x : X) (hx : IsClosed ({x} : Set X)) :
    (residueFieldIsoBase f x hx).inv = pointScalar f x := by
  apply Spec.map_inj.mp
  rw [SpecMap_residueFieldIsoBase_inv,specMap_pointScalar]
private theorem closedTranscendenceZero (x : X) (hx : IsClosed ({x} : Set X)) :
    pointTranscendenceDegree f x = 0 := by
  letI := (pointScalar f x).hom.toAlgebra
  let e : k ≃ₐ[k] X.residueField x :=
    {(residueFieldIsoBase f x hx).symm.commRingCatIsoToRingEquiv with
      commutes' := fun a => congrArg (fun g : CommRingCat.of k ⟶ X.residueField x => g a)
        (closedScalarIso f x hx)}
  change trdeg k (X.residueField x) = 0
  rw [← e.trdeg_eq]
  exact trdeg_eq_zero
include hd in
private theorem closedPointExists : ∃ x : X, x ≠ genericPoint X := by
  by_contra! h
  letI : Subsingleton X := ⟨fun x y => (h x).trans (h y).symm⟩
  have hle := krullDim_nonpos_of_subsingleton (α:=X)
  rw [hd] at hle
  norm_num at hle
include hd in
theorem genericTrdegOne :
    letI := (ChowPush.genericScalar f).hom.toAlgebra
    trdeg k X.functionField = 1 := by
  letI := (ChowPush.genericScalar f).hom.toAlgebra
  rw [← ChowPush.generic_trdeg f]
  let d := (pointTranscendenceDegree f (genericPoint X)).toNat
  have hp : PureFieldDimension f d := by
    intro η
    have e : η.val = genericPoint X := by simpa [genericPoints_eq_singleton] using η.prop
    change ((pointTranscendenceDegree f η.val).toNat : ℤ) = d
    rw [e]
  obtain ⟨x,hx⟩ := closedPointExists hd
  have hcl := (closed_iff hd).2 hx
  have hc := coheight_eq_complement_degree f hp x
  rw [coheight_one hd hx] at hc
  change (1 : ℕ∞) = (Int.toNat ((d : ℤ) - ((pointTranscendenceDegree f x).toNat : ℤ)) : ℕ) at hc
  rw [closedTranscendenceZero f x hcl] at hc
  simp only [Cardinal.zero_toNat,Nat.cast_zero,sub_zero,Int.toNat_natCast] at hc
  have hd' : d = 1 := by exact_mod_cast hc.symm
  exact (Cardinal.toNat_eq_iff one_ne_zero).mp hd'
include f hd in
theorem algebraicCurveHigherVanishing
    (hreg : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) (n : ℕ) :
    Subsingleton (etaleH X (gmSheaf X) (n+2)) := by
  letI := (ChowPush.genericScalar f).hom.toAlgebra
  letI : Algebra.EssFiniteType k X.functionField :=
    SingularTame.stalkScalar_essentiallyFiniteType f (genericPoint X)
  have hC1 := isC1Field_of_trdeg_one k X.functionField (genericTrdegOne f hd)
  have hres (p : ClosedPoint (X:=X)) : IsSepClosed (X.residueField p.val) :=
    TruthMines.Core.NumberTheory.Transcendence.isSepClosed_transfer
      (residueFieldIsoBase f p.val p.property).commRingCatIsoToRingEquiv
  exact gmCurveHigherVanishing X hd hreg hC1 hres n
include f hd in
theorem smoothCurveHigherVanishing [Smooth f] (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (etaleH X (gmSheaf X) q) := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hq
  rw [hn,Nat.add_comm]
  exact algebraicCurveHigherVanishing f hd (TruthMines.Core.AlgebraicGeometry.SmoothRegular.smoothStalkRegular f) n
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleAlgebraicCurveGmVanishing
end
section

open CategoryTheory _root_.AlgebraicGeometry Order
open TruthMines.Core.AlgebraicGeometry.EtaleMotives

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleAlgebraicCurveGmVanishing

/-- Higher multiplicative-group cohomology vanishes for a smooth integral
curve of finite type over an algebraically closed field, in all degrees
at least two (Stacks Project, Étale Cohomology, Theorem 59.68.5). -/
theorem smoothFiniteTypeCurveHigherVanishing {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme.{0}} [IsIntegral X] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [Smooth f]
    (hd : krullDim X = 1) (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (etaleH X (gmSheaf X) q) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : _root_.AlgebraicGeometry.IsNoetherian X := ⟨⟩
  exact smoothCurveHigherVanishing f hd q hq

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleAlgebraicCurveGmVanishing
end
