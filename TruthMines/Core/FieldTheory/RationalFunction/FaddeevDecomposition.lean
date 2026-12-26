/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.RationalFunction.ClosedPointFields
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeProductCohomology
public import TruthMines.Core.FieldTheory.C1.BrauerTriviality
public import TruthMines.Core.FieldTheory.RationalFunction.ConstantBrauerNaturality

/-! The Brauer decomposition of a rational function field over perfect
constants, from the actual relative Galois cohomology comparison,
Tsen's theorem, linear factors, and continuous Shapiro. -/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation
open scoped RatFunc DirectSum
open TruthMines.Core.Algebra.BrauerGroup
open TruthMines.Core.Algebra.CentralSimple.CrossedProduct
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.FieldTheory.RationalFunction

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

variable (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L] [IsAlgClosed L]
attribute [local instance] Polynomial.algebra

/-- When the extension has trivial Brauer group, the genuine relative
kernel is the entire ordinary Brauer group. -/
def relativeBrauerWholeEquiv (F E : Type) [Field F] [Field E] [Algebra F E]
    [Subsingleton (_root_.BrauerGroup.{0,0} E)] :
    relativeBrauerGroup F E ≃* _root_.BrauerGroup.{0,0} F :=
  MulEquiv.ofBijective (relativeBrauerGroup F E).subtype
    ⟨Subtype.val_injective, fun x => ⟨⟨x,Subsingleton.elim _ _⟩,rfl⟩⟩

/-- The actual Brauer group of the rational function field is computed
by its Galois constant extension, since Tsen kills the Brauer group
over the algebraically closed constants. -/
def rationalBrauerRelativeCohomology :
    Additive (_root_.BrauerGroup.{0,0} (RatFunc K)) ≃+
      continuousCohomology 2 (galoisBrauerUnitTop (RatFunc K) (RatFunc L)) := by
  letI := constant_isGalois (K := K) (L := L)
  letI := TruthMines.Core.FieldTheory.C1.brauerGroup_subsingleton_of_isC1Field
    (TruthMines.Core.FieldTheory.C1.isC1Field_ratFunc (K := L))
  exact (relativeBrauerWholeEquiv (RatFunc K) (RatFunc L)).toAdditive.symm.trans
    (relativeGaloisBrauerAddEquiv (RatFunc K) (RatFunc L)).symm

/-- The additive form of the genuine divisor decomposition. -/
def additiveRationalDivisorEquiv :
    Additive (RatFunc L)ˣ ≃+ Additive Lˣ × (L →₀ ℤ) where
  toFun x := (Additive.ofMul (leadingUnit x.toMul), finiteDivisor x.toMul)
  invFun x := Additive.ofMul (divisorEquiv.symm (x.1.toMul, Multiplicative.ofAdd x.2))
  left_inv x := divisorEquiv.symm_apply_apply x.toMul
  right_inv x := by
    have h := divisorEquiv.apply_symm_apply (x.1.toMul, Multiplicative.ofAdd x.2)
    exact Prod.ext (congrArg (fun q : Lˣ × Multiplicative (L →₀ ℤ) => Additive.ofMul q.1) h)
      (congrArg (fun q : Lˣ × Multiplicative (L →₀ ℤ) => Multiplicative.toAdd q.2) h)
  map_add' x y := by
    change (Additive.ofMul (leadingUnit (x.toMul*y.toMul)), finiteDivisor (x.toMul*y.toMul)) = _
    rw [leadingUnit_mul,finiteDivisor_mul]
    rfl

local instance : IsGalois (RatFunc K) (RatFunc L) := constant_isGalois

/-- The concrete unit and divisor splitting is linear over the lifted
integer scalar ring. -/
def rationalDivisorLinearEquiv :
    factorRep (RatFunc K) (RatFunc L) ≃ₗ[ULift.{0} ℤ]
      concreteProductRep (factorRep K L) (divisorRep K L) where
  toAddEquiv := additiveRationalDivisorEquiv L
  map_smul' r x := (additiveRationalDivisorEquiv L).toAddMonoidHom.map_zsmul r.down x

theorem rationalDivisorEquivariant (g : Gal(L/K)) (x : factorRep (RatFunc K) (RatFunc L)) :
    rationalDivisorLinearEquiv K L ((factorRep (RatFunc K) (RatFunc L)).ρ
      (constantGaloisHomeomorph g) x) =
      (concreteProductRep (factorRep K L) (divisorRep K L)).ρ g (rationalDivisorLinearEquiv K L x) := by
  apply Prod.ext
  · change Additive.ofMul (leadingUnit (Units.map (extendConstantAut g).toRingEquiv.toRingHom.toMonoidHom x.toMul)) =
      Additive.ofMul (Units.map g.toRingEquiv.toRingHom.toMonoidHom (leadingUnit x.toMul))
    exact congrArg Additive.ofMul (leadingUnit_map g x.toMul)
  · change finiteDivisor (Units.map (extendConstantAut g).toRingEquiv.toRingHom.toMonoidHom x.toMul) =
      (divisorRep K L).ρ g (finiteDivisor x.toMul)
    exact divisorRep_map g x.toMul

/-- The divisor decomposition respects actual constant Galois actions
and induces the actual native cohomology comparison. -/
def rationalUnitCohomologyEquiv (n : ℕ) :
    continuousCohomology n (galoisBrauerUnitTop (RatFunc K) (RatFunc L)) ≃+
      continuousCohomology n (galoisBrauerUnitTop K L) ×
        continuousCohomology n (discreteTopRep (divisorRep K L)) :=
  (nativeEquivariantCohomologyEquiv (constantGaloisHomeomorph (K := K) (L := L))
    (rationalDivisorLinearEquiv K L) (rationalDivisorEquivariant K L) n).trans
      (nativeProductCohomologyEquiv (factorRep K L) (divisorRep K L) n)
/-- The native cohomology of the finite divisor group is precisely
the direct sum of the closed-point character groups. -/
def finiteDivisorResidueEquiv :
    continuousCohomology 2 (discreteTopRep (divisorRep K L)) ≃+
      (⨁ c : ConjRootClass K L, closedPointResidueCohomology c) :=
  (closedPointCohomologyEquiv (K := K) (L := L) 2).symm.trans
    (DirectSum.congrAddEquiv (fun c =>
      (closedPointShapiroEquiv c 2).trans (closedPointIntegerResidueEquiv c)))

/-- The split affine Faddeev decomposition, with the closed-point
character group on every actual geometric orbit. -/
def affineFaddeevAddEquiv :
    Additive (_root_.BrauerGroup.{0,0} (RatFunc K)) ≃+
      Additive (_root_.BrauerGroup.{0,0} K) ×
        (⨁ c : ConjRootClass K L, closedPointResidueCohomology c) := by
  letI := brauerGroup_subsingleton_of_isAlgClosed (K := L)
  let e := (relativeGaloisBrauerAddEquiv K L).trans
    (relativeBrauerWholeEquiv K L).toAdditive
  exact (rationalBrauerRelativeCohomology K L).trans
    ((rationalUnitCohomologyEquiv K L 2).trans (e.prodCongr (finiteDivisorResidueEquiv K L)))

/-- Constant unit classes go to the first summand under the actual
native divisor decomposition. -/
theorem rationalUnitCohomologyEquiv_constant (n : ℕ)
    (x : continuousCohomology n (galoisBrauerUnitTop K L)) :
    rationalUnitCohomologyEquiv K L n (constantUnitCohomologyMap n x) = (x,0) := by
  let e := constantGaloisHomeomorph (K := K) (L := L)
  let A := factorRep K L
  let B := divisorRep K L
  let φ := ContinuousMonoidHom.toContinuousMonoidHom e
  let ψ := ContinuousMonoidHom.toContinuousMonoidHom e.symm
  let f := discreteTopHom (constantUnitRepMap (K := K) (L := L))
  let g := discreteTopHom (nativeEquivariantRepMap e (rationalDivisorLinearEquiv K L)
    (rationalDivisorEquivariant K L))
  let h := discreteTopHom (f := MonoidHom.id (Gal(L/K))) (X := A) (Y := concreteProductRep A B) (Rep.binaryBicone A B).inl
  have hc :
      _root_.ContinuousCohomology.map (ψ.comp φ) ((TopRep.resFunctor φ.toMonoidHom).map f ≫ g) n =
      _root_.ContinuousCohomology.map (ContinuousMonoidHom.id _) h n := by
    apply nativeCohomologyMap_congr
    · ext g a; exact congrArg (fun t : Gal(L/K) => t a) (e.symm_apply_apply g)
    · intro a
      change additiveRationalDivisorEquiv L (Additive.ofMul (constantUnit a.toMul)) = (a,0)
      have ha := divisorHom_constant a.toMul
      exact Prod.ext (congrArg (fun z : Lˣ × Multiplicative (L →₀ ℤ) => Additive.ofMul z.1) ha)
        (congrArg (fun z : Lˣ × Multiplicative (L →₀ ℤ) => Multiplicative.toAdd z.2) ha)
  have hm := _root_.ContinuousCohomology.map_comp ψ φ f g n
  have he := congrArg (fun t => t x) (hm.symm.trans hc)
  change nativeProductCohomologyEquiv A B n (_root_.ContinuousCohomology.map φ g n
    (_root_.ContinuousCohomology.map ψ f n x)) = _
  exact (congrArg (nativeProductCohomologyEquiv A B n) he).trans
    (nativeProductCohomologyEquiv_inl A B n x)

/-- The first summand of Faddeev's decomposition is exactly the actual
Brauer scalar extension, not merely an abstract group of the same type. -/
theorem affineFaddeevAddEquiv_baseChange (x : Additive (_root_.BrauerGroup.{0,0} K)) :
    affineFaddeevAddEquiv K L (Additive.ofMul (brauerBaseChange (K := K) (L := RatFunc K) x.toMul)) =
      (x,0) := by
  letI := brauerGroup_subsingleton_of_isAlgClosed (K := L)
  letI := TruthMines.Core.FieldTheory.C1.brauerGroup_subsingleton_of_isC1Field
    (TruthMines.Core.FieldTheory.C1.isC1Field_ratFunc (K := L))
  let e := (relativeGaloisBrauerAddEquiv K L).trans (relativeBrauerWholeEquiv K L).toAdditive
  let y := e.symm x
  have hy : (relativeGaloisBrauerAddEquiv K L y).toMul.val = x.toMul :=
    congrArg Additive.toMul (e.apply_symm_apply x)
  have h := constantBrauer_natural y
  rw [hy] at h
  have hm : rationalBrauerRelativeCohomology K L
      (Additive.ofMul (brauerBaseChange (K := K) (L := RatFunc K) x.toMul)) =
        constantUnitCohomologyMap 2 y := by
    apply (rationalBrauerRelativeCohomology K L).symm.injective
    rw [AddEquiv.symm_apply_apply]
    exact congrArg Additive.ofMul h
  change (e.prodCongr (finiteDivisorResidueEquiv K L)) (rationalUnitCohomologyEquiv K L 2
    (rationalBrauerRelativeCohomology K L (Additive.ofMul
      (brauerBaseChange (K := K) (L := RatFunc K) x.toMul)))) = _
  rw [hm, rationalUnitCohomologyEquiv_constant]
  exact Prod.ext (e.apply_symm_apply x) (map_zero (finiteDivisorResidueEquiv K L).toAddMonoidHom)

/-- The actual Faddeev residue map on the rational-function Brauer group. -/
def affineFaddeevResidueMap :
    Additive (_root_.BrauerGroup.{0,0} (RatFunc K)) →+
      (⨁ c : ConjRootClass K L, closedPointResidueCohomology c) :=
  (AddMonoidHom.snd _ _).comp (affineFaddeevAddEquiv K L).toAddMonoidHom

/-- The individual affine residue is the actual order map after
restriction to the root stabilizer, followed by the inverse connecting
isomorphism for the integer--rational--circle sequence. -/
theorem finiteDivisorResidueEquiv_component (c : ConjRootClass K L)
    (x : continuousCohomology 2 (discreteTopRep (divisorRep K L))) :
    finiteDivisorResidueEquiv K L x c =
      closedPointIntegerResidueEquiv c
        (_root_.ContinuousCohomology.map (openSubgroupInclusion (closedPointStabilizer c))
          (discreteTopHom (closedPointOrderMap c)) 2 x) := by
  change closedPointIntegerResidueEquiv c (closedPointShapiroEquiv c 2
    ((closedPointCohomologyEquiv (K := K) (L := L) 2).symm x c)) = _
  rw [closedPointCohomologyEquiv_symm_apply]
  exact congrArg (closedPointIntegerResidueEquiv c) (closedPointShapiroEquiv_projection c 2 x)

/-- Faddeev's first exact sequence is split exact. The first map is
the genuine scalar extension, the second is the sum of the actual
closed-point residues, and the latter is onto. -/
theorem affineFaddeev_exact :
    Function.Injective ((brauerBaseChange (K := K) (L := RatFunc K)).toAdditive) ∧
    Function.Exact ((brauerBaseChange (K := K) (L := RatFunc K)).toAdditive)
      (affineFaddeevResidueMap K L) ∧ Function.Surjective (affineFaddeevResidueMap K L) := by
  let e := affineFaddeevAddEquiv K L
  refine ⟨?_,?_,?_⟩
  · intro a b h
    have hh := congrArg (fun x => (e x).1) h
    change (e (Additive.ofMul (brauerBaseChange a.toMul))).1 =
      (e (Additive.ofMul (brauerBaseChange b.toMul))).1 at hh
    rw [affineFaddeevAddEquiv_baseChange,affineFaddeevAddEquiv_baseChange] at hh
    exact hh
  · intro a
    constructor
    · intro h
      refine ⟨(e a).1, e.injective ?_⟩
      change affineFaddeevAddEquiv K L (Additive.ofMul
        (brauerBaseChange (K := K) (L := RatFunc K) (e a).1.toMul)) = e a
      rw [affineFaddeevAddEquiv_baseChange]
      exact Prod.ext rfl h.symm
    · rintro ⟨b,hb⟩
      rw [← hb]
      change (affineFaddeevAddEquiv K L (Additive.ofMul
        (brauerBaseChange (K := K) (L := RatFunc K) b.toMul))).2 = 0
      rw [affineFaddeevAddEquiv_baseChange]
  · intro b
    refine ⟨e.symm (0,b),?_⟩
    change (e (e.symm (0,b))).2 = b
    rw [AddEquiv.apply_symm_apply]

end TruthMines.Core.FieldTheory.RationalFunction
