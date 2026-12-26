/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.RationalFunction.FaddeevDecomposition
public import TruthMines.Core.FieldTheory.RationalFunction.ProjectiveDivisor
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousCorestriction

/-! The projective residue at infinity and the finite transfer identity
for the genuine Faddeev decomposition. -/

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
set_option maxHeartbeats 400000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]

local notation "Γ" => (Gal(L/K))
local notation "Z" => (Rep.trivial IntRing0 Γ ℤ)
local instance : DecidableEq (ConjRootClass K L) := Classical.decEq _
variable (c : ConjRootClass K L)
local notation "S" => (closedPointStabilizer c)

/-- The actual trace of the coinduced constant integer module is the
sum of the coefficients on the chosen finite geometric fiber. -/
theorem closedPointDegree_trace :
    closedPointInclusion c ≫ divisorDegreeRep (K := K) (L := L) =
      closedPointCoinducedMap c ≫ openCoinducedTrace S Z := by
  classical
  ext d
  letI := Fintype.ofFinite (Γ ⧸ (S).toSubgroup)
  letI := Fintype.ofFinite c.carrier
  change divisorDegree (Finsupp.mapDomain Subtype.val (show c.carrier →₀ ℤ from d)) =
    ∑ q : Γ ⧸ (S).toSubgroup, (show c.carrier →₀ ℤ from d) ((rightCosetSection S q)⁻¹ • closedPointRoot c)
  change (Finsupp.mapDomain Subtype.val (show c.carrier →₀ ℤ from d)).sum (fun _ n => n) = _
  rw [Finsupp.sum_mapDomain_index (by simp) (by simp)]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact (Equiv.sum_comp (closedPointCosetEquiv c) (fun b => (show c.carrier →₀ ℤ from d) b)).symm

/-- The group-cohomology transfer for one closed point is induced by
the actual sum of the corresponding geometric divisors. -/
theorem closedPointDegree_corestriction (n : ℕ)
    (x : continuousCohomology n (discreteTopRep (closedPointRep c))) :
    nativeDiscreteCohomologyMap (divisorDegreeRep (K := K) (L := L)) n
        (nativeDiscreteCohomologyMap (closedPointInclusion c) n x) =
      continuousCorestriction S Z n (closedPointShapiroEquiv c n x) := by
  rw [closedPointShapiroEquiv_apply]
  change _ = nativeDiscreteCohomologyMap (openCoinducedTrace S Z) n
    ((continuousShapiroEquiv S (Rep.trivial IntRing0 S ℤ) n).symm
      (continuousShapiroEquiv S (Rep.trivial IntRing0 S ℤ) n
        (nativeDiscreteCohomologyMap (closedPointCoinducedMap c) n x)))
  rw [LinearEquiv.symm_apply_apply]
  calc
    _ = nativeDiscreteCohomologyMap (closedPointInclusion c ≫ divisorDegreeRep) n x :=
      (nativeDiscreteCohomologyMap_comp_apply (closedPointInclusion c) divisorDegreeRep n x).symm
    _ = nativeDiscreteCohomologyMap (closedPointCoinducedMap c ≫ openCoinducedTrace S Z) n x :=
      congrArg (fun f => nativeDiscreteCohomologyMap f n x) (closedPointDegree_trace c)
    _ = _ := nativeDiscreteCohomologyMap_comp_apply (closedPointCoinducedMap c) (openCoinducedTrace S Z) n x

/-- Sum of the actual integer-cohomology corestrictions from all
finite closed points. -/
def finiteIntegerTransferSum (n : ℕ) :
    (⨁ c : ConjRootClass K L,
      (continuousCohomology n (discreteTopRep (closedPointRep c)) : Type)) →+
      continuousCohomology n (discreteTopRep Z) :=
  DirectSum.toAddMonoid (fun c =>
    (continuousCorestriction (closedPointStabilizer c) Z n).toAddMonoidHom.comp
      (closedPointShapiroEquiv c n).toAddMonoidHom)

/-- The actual degree morphism on native cohomology is the sum of
the genuine finite closed-point corestrictions. -/
theorem divisorDegreeCohomology_transfer (n : ℕ)
    (x : continuousCohomology n (discreteTopRep (divisorRep K L))) :
    nativeDiscreteCohomologyMap (divisorDegreeRep (K := K) (L := L)) n x =
      finiteIntegerTransferSum (K := K) (L := L) n
        ((closedPointCohomologyEquiv (K := K) (L := L) n).symm x) := by
  let e := closedPointCohomologyEquiv (K := K) (L := L) n
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [e.symm_apply_apply]
  induction y using DirectSum.induction_on with
  | zero => simp
  | of c y =>
    rw [closedPointCohomologyEquiv_of,finiteIntegerTransferSum, DirectSum.toAddMonoid_of]
    exact closedPointDegree_corestriction c n y
  | add y z hy hz => rw [map_add,map_add,map_add,hy,hz]

variable [IsAlgClosed L]
attribute [local instance] Polynomial.algebra
local instance : IsGalois (RatFunc K) (RatFunc L) := constant_isGalois

local notation "At" => (factorRep (RatFunc K) (RatFunc L))
local notation "Au" => (factorRep K L)
local notation "Dp" => (divisorRep K L)
local notation "e" => (constantGaloisHomeomorph (K := K) (L := L))

/-- The genuine finite-divisor morphism, after restriction along the
constant-field Galois equivalence. -/
def finiteDivisorRepMap : Rep.res (e).toMonoidHom At ⟶ Dp :=
  nativeEquivariantRepMap e (rationalDivisorLinearEquiv K L) (rationalDivisorEquivariant K L) ≫
    (Rep.binaryBicone Au Dp).snd

theorem finiteDivisorRepMap_apply (x : At) :
    (finiteDivisorRepMap (K := K) (L := L)).hom x = finiteDivisor x.toMul := rfl

/-- Projection onto the divisor part is the native cohomology map
induced by the actual finite orders. -/
theorem rationalUnitCohomologyEquiv_snd (n : ℕ)
    (x : continuousCohomology n (galoisBrauerUnitTop (RatFunc K) (RatFunc L))) :
    (rationalUnitCohomologyEquiv K L n x).2 =
      _root_.ContinuousCohomology.map (ContinuousMonoidHom.toContinuousMonoidHom e)
        (discreteTopHom (finiteDivisorRepMap (K := K) (L := L))) n x := by
  let φ := ContinuousMonoidHom.toContinuousMonoidHom e
  let f := discreteTopHom (nativeEquivariantRepMap e (rationalDivisorLinearEquiv K L)
    (rationalDivisorEquivariant K L))
  let g := discreteTopHom (f := MonoidHom.id Γ) (X := concreteProductRep Au Dp) (Y := Dp) (Rep.binaryBicone Au Dp).snd
  change (nativeProductCohomologyEquiv Au Dp n (_root_.ContinuousCohomology.map φ f n x)).2 = _
  rw [nativeProductCohomologyEquiv_snd]
  have h := _root_.ContinuousCohomology.map_comp φ (ContinuousMonoidHom.id Γ) f g n
  have h' : _root_.ContinuousCohomology.map (φ.comp (ContinuousMonoidHom.id Γ))
    ((TopRep.resFunctor (MonoidHom.id Γ)).map f ≫ g) n =
      _root_.ContinuousCohomology.map φ (discreteTopHom (finiteDivisorRepMap (K := K) (L := L))) n := by
    apply nativeCohomologyMap_congr
    · ext a; rfl
    · intro a; rfl
  exact congrArg (fun t => t x) (h.symm.trans h')

/-- The genuine infinity valuation representation morphism. Its
coefficient value is the ordinary negative rational-function degree. -/
def orderInfinityRepMap : Rep.res (e).toMonoidHom At ⟶ Z :=
  finiteDivisorRepMap (K := K) (L := L) ≫ (-divisorDegreeRep)

theorem orderInfinityRepMap_apply (x : At) :
    (orderInfinityRepMap (K := K) (L := L)).hom x = orderInfinity x :=
  (orderInfinity_eq_neg_degree x.toMul).symm

/-- The actual infinity valuation's cohomology class is the negative
of the degree of the finite divisor class. -/
theorem orderInfinityCohomology_degree (n : ℕ)
    (x : continuousCohomology n (galoisBrauerUnitTop (RatFunc K) (RatFunc L))) :
    _root_.ContinuousCohomology.map (ContinuousMonoidHom.toContinuousMonoidHom e)
      (discreteTopHom (orderInfinityRepMap (K := K) (L := L))) n x =
      - nativeDiscreteCohomologyMap (divisorDegreeRep (K := K) (L := L)) n
        ((rationalUnitCohomologyEquiv K L n x).2) := by
  let φ := ContinuousMonoidHom.toContinuousMonoidHom e
  let f := discreteTopHom (finiteDivisorRepMap (K := K) (L := L))
  let g := discreteTopHom (f := MonoidHom.id Γ) (X := Dp) (Y := Z) (-divisorDegreeRep)
  rw [rationalUnitCohomologyEquiv_snd,← nativeDiscreteCohomologyMap_neg_apply]
  have h := _root_.ContinuousCohomology.map_comp φ (ContinuousMonoidHom.id Γ) f g n
  have h' : _root_.ContinuousCohomology.map (φ.comp (ContinuousMonoidHom.id Γ))
    ((TopRep.resFunctor (MonoidHom.id Γ)).map f ≫ g) n =
      _root_.ContinuousCohomology.map φ (discreteTopHom (orderInfinityRepMap (K := K) (L := L))) n := by
    apply nativeCohomologyMap_congr
    · ext a; rfl
    · intro a; rfl
  exact congrArg (fun t => t x) (h'.symm.trans h)

/-- The finite residue-character transfer, computed in integer H²
through the canonical connecting isomorphisms. -/
def finiteResidueIntegerTransferSum :
    (⨁ c : ConjRootClass K L, closedPointResidueCohomology c) →+
      continuousCohomology 2 (discreteTopRep Z) :=
  (finiteIntegerTransferSum (K := K) (L := L) 2).comp
    (DirectSum.congrAddEquiv (fun c =>
      (closedPointShapiroEquiv c 2).trans (closedPointIntegerResidueEquiv c))).symm.toAddMonoidHom

theorem finiteDivisorResidueEquiv_transfer
    (x : continuousCohomology 2 (discreteTopRep Dp)) :
    finiteResidueIntegerTransferSum (K := K) (L := L) (finiteDivisorResidueEquiv K L x) =
      nativeDiscreteCohomologyMap (divisorDegreeRep (K := K) (L := L)) 2 x := by
  rw [divisorDegreeCohomology_transfer]
  change finiteIntegerTransferSum (K := K) (L := L) 2
    ((DirectSum.congrAddEquiv (fun c =>
      (closedPointShapiroEquiv c 2).trans (closedPointIntegerResidueEquiv c))).symm
      ((DirectSum.congrAddEquiv (fun c =>
        (closedPointShapiroEquiv c 2).trans (closedPointIntegerResidueEquiv c)))
        ((closedPointCohomologyEquiv (K := K) (L := L) 2).symm x))) = _
  rw [AddEquiv.symm_apply_apply]

/-- The genuine residue at infinity, expressed in native integer H²
(the corresponding character is given by the inverse connecting
isomorphism). -/
def infinityFaddeevIntegerResidue :
    Additive (_root_.BrauerGroup.{0,0} (RatFunc K)) →+
      continuousCohomology 2 (discreteTopRep Z) :=
  (_root_.ContinuousCohomology.map (ContinuousMonoidHom.toContinuousMonoidHom e)
    (discreteTopHom (orderInfinityRepMap (K := K) (L := L))) 2).hom.toLinearMap.toAddMonoidHom.comp
      (rationalBrauerRelativeCohomology K L).toAddMonoidHom

/-- The residue at infinity is exactly the negative sum of the finite
residue corestrictions, in the actual integer H² comparison. -/
theorem infinityFaddeevIntegerResidue_sum
    (b : Additive (_root_.BrauerGroup.{0,0} (RatFunc K))) :
    infinityFaddeevIntegerResidue (K := K) (L := L) b =
      - finiteResidueIntegerTransferSum (K := K) (L := L) (affineFaddeevResidueMap K L b) := by
  change _root_.ContinuousCohomology.map (ContinuousMonoidHom.toContinuousMonoidHom e)
    (discreteTopHom (orderInfinityRepMap (K := K) (L := L))) 2
      (rationalBrauerRelativeCohomology K L b) =
        - finiteResidueIntegerTransferSum (K := K) (L := L)
          (finiteDivisorResidueEquiv K L ((rationalUnitCohomologyEquiv K L 2
            (rationalBrauerRelativeCohomology K L b)).2))
  rw [orderInfinityCohomology_degree,finiteDivisorResidueEquiv_transfer]

/-- Projective-line Faddeev exactness at the whole residue target,
using Q/Z characters at the finite points and their canonically
equivalent native integer H² at infinity. -/
theorem projectiveFaddeev_residue_image
    (y : ⨁ c : ConjRootClass K L, closedPointResidueCohomology c)
    (z : continuousCohomology 2 (discreteTopRep Z)) :
    (∃ b : Additive (_root_.BrauerGroup.{0,0} (RatFunc K)),
      affineFaddeevResidueMap K L b = y ∧ infinityFaddeevIntegerResidue (K := K) (L := L) b = z) ↔
        finiteResidueIntegerTransferSum (K := K) (L := L) y + z = 0 := by
  constructor
  · rintro ⟨b,rfl,rfl⟩
    rw [infinityFaddeevIntegerResidue_sum]; simp
  · intro h
    obtain ⟨b,hb⟩ := (affineFaddeev_exact K L).2.2 y
    refine ⟨b,hb,?_⟩
    rw [infinityFaddeevIntegerResidue_sum,hb]
    exact (eq_neg_of_add_eq_zero_right h).symm

/-- The combined actual projective residue, with the integer
cohomology realization of the infinity summand. -/
def projectiveFaddeevIntegerResidueMap :
    Additive (_root_.BrauerGroup.{0,0} (RatFunc K)) →+
      ((⨁ c : ConjRootClass K L, closedPointResidueCohomology c) ×
        continuousCohomology 2 (discreteTopRep Z)) :=
  (affineFaddeevResidueMap K L).prod (infinityFaddeevIntegerResidue (K := K) (L := L))

/-- Total corestriction on the actual projective residue target. -/
def projectiveFaddeevIntegerTransferMap :
    ((⨁ c : ConjRootClass K L, closedPointResidueCohomology c) ×
      continuousCohomology 2 (discreteTopRep Z)) →+
        continuousCohomology 2 (discreteTopRep Z) :=
  (finiteResidueIntegerTransferSum (K := K) (L := L)).coprod (AddMonoidHom.id _)

/-- The projective residue sequence is exact, and total corestriction
is onto. Infinity is canonically integer H² of the constant Galois
group, equivalently its rational-circle H¹. -/
theorem projectiveFaddeevInteger_exact :
    Function.Exact ((brauerBaseChange (K := K) (L := RatFunc K)).toAdditive)
      (projectiveFaddeevIntegerResidueMap (K := K) (L := L)) ∧
    Function.Exact (projectiveFaddeevIntegerResidueMap (K := K) (L := L))
      (projectiveFaddeevIntegerTransferMap (K := K) (L := L)) ∧
    Function.Surjective (projectiveFaddeevIntegerTransferMap (K := K) (L := L)) := by
  refine ⟨?_,?_,?_⟩
  · intro b
    have h := (affineFaddeev_exact K L).2.1 b
    constructor
    · intro hb
      exact h.mp (congrArg Prod.fst hb)
    · intro hb
      have h' := h.mpr hb
      apply Prod.ext h'
      change infinityFaddeevIntegerResidue (K := K) (L := L) b = 0
      rw [infinityFaddeevIntegerResidue_sum,h',map_zero,neg_zero]
  · rintro ⟨y,z⟩
    change finiteResidueIntegerTransferSum (K := K) (L := L) y + z = 0 ↔ _
    constructor
    · intro h
      obtain ⟨b,hy,hz⟩ := (projectiveFaddeev_residue_image y z).2 h
      exact ⟨b,Prod.ext hy hz⟩
    · rintro ⟨b,hb⟩
      exact (projectiveFaddeev_residue_image y z).1 ⟨b,congrArg Prod.fst hb,congrArg Prod.snd hb⟩
  · intro z
    refine ⟨(0,z),?_⟩
    change finiteResidueIntegerTransferSum (K := K) (L := L) 0 + z = z
    simp

local notation "QZ" => (Rep.trivial IntRing0 Γ (AddCircle (1:ℚ)))

/-- The integer realization of the infinity residue is canonically
equivalent to its actual continuous Q/Z character group. -/
def projectiveFaddeevCharacterEquiv :
    ((⨁ c : ConjRootClass K L, closedPointResidueCohomology c) ×
      continuousCohomology 2 (discreteTopRep Z)) ≃+
      ((⨁ c : ConjRootClass K L, closedPointResidueCohomology c) ×
        continuousCohomology 1 (discreteTopRep QZ)) :=
  (AddEquiv.refl _).prodCongr (integerCircleConnectingEquiv Γ 0).symm

/-- All projective residues as actual continuous character classes. -/
def projectiveFaddeevCharacterResidueMap :
    Additive (_root_.BrauerGroup.{0,0} (RatFunc K)) →+
      ((⨁ c : ConjRootClass K L, closedPointResidueCohomology c) ×
        continuousCohomology 1 (discreteTopRep QZ)) :=
  (projectiveFaddeevCharacterEquiv (K := K) (L := L)).toAddMonoidHom.comp
    (projectiveFaddeevIntegerResidueMap (K := K) (L := L))

/-- Total projective character transfer, calculated in the canonical
integer-cohomology model using the actual native corestrictions. -/
def projectiveFaddeevCharacterTransferMap :
    ((⨁ c : ConjRootClass K L, closedPointResidueCohomology c) ×
      continuousCohomology 1 (discreteTopRep QZ)) →+
      continuousCohomology 1 (discreteTopRep QZ) :=
  (integerCircleConnectingEquiv Γ 0).symm.toAddMonoidHom.comp
    ((projectiveFaddeevIntegerTransferMap (K := K) (L := L)).comp
      (projectiveFaddeevCharacterEquiv (K := K) (L := L)).symm.toAddMonoidHom)

/-- The projective Faddeev sequence in its character realization,
with the genuine total corestriction computed through the canonical
integer connecting isomorphisms. -/
theorem projectiveFaddeevCharacter_exact :
    Function.Exact ((brauerBaseChange (K := K) (L := RatFunc K)).toAdditive)
      (projectiveFaddeevCharacterResidueMap (K := K) (L := L)) ∧
    Function.Exact (projectiveFaddeevCharacterResidueMap (K := K) (L := L))
      (projectiveFaddeevCharacterTransferMap (K := K) (L := L)) ∧
    Function.Surjective (projectiveFaddeevCharacterTransferMap (K := K) (L := L)) := by
  let E := projectiveFaddeevCharacterEquiv (K := K) (L := L)
  let C := integerCircleConnectingEquiv Γ 0
  let R := projectiveFaddeevIntegerResidueMap (K := K) (L := L)
  let T := projectiveFaddeevIntegerTransferMap (K := K) (L := L)
  obtain ⟨hR,hT,hs⟩ := projectiveFaddeevInteger_exact (K := K) (L := L)
  refine ⟨?_,?_,?_⟩
  · intro b
    change E (R b) = 0 ↔ _
    rw [← E.map_zero,E.injective.eq_iff]
    exact hR b
  · intro y
    change C.symm (T (E.symm y)) = 0 ↔ _
    rw [← C.symm.map_zero,C.symm.injective.eq_iff]
    constructor
    · intro h
      obtain ⟨b,hb⟩ := (hT (E.symm y)).1 h
      refine ⟨b,?_⟩
      change E (R b) = y
      rw [hb,E.apply_symm_apply]
    · rintro ⟨b,hb⟩
      have hh : R b = E.symm y := E.injective (hb.trans (E.apply_symm_apply y).symm)
      exact (hT (E.symm y)).2 ⟨b,hh⟩
  · intro y
    obtain ⟨z,hz⟩ := hs (C y)
    refine ⟨E z,?_⟩
    change C.symm (T (E.symm (E z))) = y
    rw [E.symm_apply_apply,hz,C.symm_apply_apply]

end TruthMines.Core.FieldTheory.RationalFunction
