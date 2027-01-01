/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ReesRegularStep
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ConeCartesian

/-! # Special fibre of successive regular Rees deformations -/

open Polynomial
open scoped Polynomial
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
variable {R : Type u} [CommRing R] (J : Ideal R) (x : R)
local notation "K" => J ⊔ Ideal.span (singleton x : Set R)
local notation "incl" => extendedReesIncl (le_sup_left : J ≤ K)
local notation "a" => algebraMap R (normalRing J) x
local notation "P" => Ideal.span (singleton a : Set (normalRing J))
abbrev scalarQuot {A : Type*} [CommRing A] (b : A) := A ⧸ Ideal.span (singleton b : Set A)
abbrev scalarRed {A : Type*} [CommRing A] (b : A) : A →+* scalarQuot b := Ideal.Quotient.mk _
private theorem scalarRed_self {A : Type*} [CommRing A] (b : A) : scalarRed b b = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton b))

private theorem scalarRed_surj {A : Type*} [CommRing A] (b : A) : Function.Surjective (scalarRed b) :=
  Ideal.Quotient.mk_surjective

def scalarDesc {A D : Type*} [CommRing A] [CommRing D] (b : A) (f : A →+* D) (h : f b = 0) :
    scalarQuot b →+* D :=
  Ideal.Quotient.lift _ f fun _ hz ↦ (Ideal.span_le.mpr
    (show (singleton b : Set A) ⊆ RingHom.ker f from fun _ e ↦ (Set.mem_singleton_iff.mp e) ▸ h)) hz

local notation "red" => scalarRed a
local notation "uJ" => algebraMap R (extendedRees J) x
local notation "rel" => Polynomial.C (parameter J) * Polynomial.X - Polynomial.C uJ

def normalIncl : normalRing J →+* normalRing K :=
  normalDesc (T := normalRing K) J ((specialize K).comp (incl).toRingHom) (specialize_parameter K)

@[simp] theorem normalIncl_specialize (b : extendedRees J) :
    normalIncl J x (specialize J b) = specialize K (incl b) :=
  normalDesc_specialize ..

theorem normalIncl_kill : normalIncl J x a = 0 := by
  rw [← specialize_constant,normalIncl_specialize,AlgHom.commutes,
    ← newDirection_times_parameter,map_mul]
  change _ * specialize K (parameter K) = 0
  rw [specialize_parameter,mul_zero]

def normalStepCoeff : (scalarQuot a) →+* normalRing K :=
  scalarDesc (D := normalRing K) a (normalIncl J x) (normalIncl_kill J x)

@[simp] theorem normalStepCoeff_mk (b : normalRing J) :
    normalStepCoeff J x (red b) = normalIncl J x b := rfl

def normalStepPoly : (scalarQuot a)[X] →+* normalRing K :=
  Polynomial.eval₂RingHom (normalStepCoeff J x) (specialize K (newDirection J x))

@[simp] theorem normalStepPoly_C (b : scalarQuot a) :
    normalStepPoly J x (Polynomial.C b) = normalStepCoeff J x b := Polynomial.eval₂_C ..

@[simp] theorem normalStepPoly_X :
    normalStepPoly J x Polynomial.X = specialize K (newDirection J x) := Polynomial.eval₂_X ..

local notation "coeffMap" => RingHom.comp Polynomial.C (RingHom.comp red (specialize J))

def normalStepAdjoined : AdjoinRoot rel →+* (scalarQuot a)[X] :=
  AdjoinRoot.lift coeffMap Polynomial.X (by
    simp only [Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X,
      RingHom.comp_apply,specialize_parameter,map_zero,zero_mul,specialize_constant]
    rw [scalarRed_self,map_zero,sub_zero])



def normalStepLift (hx : IsRegular a) : extendedRees K →+* (scalarQuot a)[X] :=
  (normalStepAdjoined J x).comp (stepReesEquiv J x hx).symm.toRingHom

@[simp] theorem normalStepLift_incl (hx : IsRegular a) (b : extendedRees J) :
    normalStepLift J x hx (incl b) = Polynomial.C (red (specialize J b)) := by
  change normalStepAdjoined J x ((stepReesEquiv J x hx).symm _) = _
  have h : incl b = stepReesEquiv J x hx (AdjoinRoot.of rel b) := (stepReesMap_of J x b).symm
  rw [h,RingEquiv.symm_apply_apply]
  exact AdjoinRoot.lift_of ..

@[simp] theorem normalStepLift_direction (hx : IsRegular a) :
    normalStepLift J x hx (newDirection J x) = Polynomial.X := by
  change normalStepAdjoined J x ((stepReesEquiv J x hx).symm _) = _
  have h : newDirection J x = stepReesEquiv J x hx (AdjoinRoot.root rel) := (stepReesMap_root J x).symm
  rw [h,RingEquiv.symm_apply_apply]
  exact AdjoinRoot.lift_root ..

def normalStepBack (hx : IsRegular a) : normalRing K →+* (scalarQuot a)[X] :=
  normalDesc K (normalStepLift J x hx) (by
    change normalStepLift J x hx (incl (parameter J)) = 0
    rw [normalStepLift_incl,specialize_parameter,map_zero,map_zero])

@[simp] theorem normalStepBack_specialize (hx : IsRegular a) (b : extendedRees K) :
    normalStepBack J x hx (specialize K b) = normalStepLift J x hx b := normalDesc_specialize ..

theorem normalStep_left (hx : IsRegular a) : (normalStepBack J x hx).comp (normalStepPoly J x) = RingHom.id _ := by
  apply Polynomial.ringHom_ext
  · intro b
    obtain ⟨c,rfl⟩ := scalarRed_surj a b
    obtain ⟨d,rfl⟩ := specialize_surjective J c
    simp only [RingHom.comp_apply,normalStepPoly_C,normalStepCoeff_mk,normalIncl_specialize,
      normalStepBack_specialize,normalStepLift_incl,RingHom.id_apply]
  · simp

theorem normalStep_right (hx : IsRegular a) : (normalStepPoly J x).comp (normalStepBack J x hx) = RingHom.id _ := by
  have e : ((normalStepPoly J x).comp (normalStepLift J x hx)).comp (stepReesMap J x) =
      (specialize K).comp (stepReesMap J x) := by
    apply AdjoinRoot.ringHom_ext
    · ext1 b
      simp only [RingHom.comp_apply,stepReesMap_of,normalStepLift_incl,normalStepPoly_C,
        normalStepCoeff_mk,normalIncl_specialize]
    · simp
  apply RingHom.ext
  intro z
  obtain ⟨b,rfl⟩ := specialize_surjective K z
  obtain ⟨c,rfl⟩ := stepReesMap_surjective J x b
  simp only [RingHom.comp_apply,RingHom.id_apply,normalStepBack_specialize]
  exact DFunLike.congr_fun e c

/-- The canonical normal algebra after adjoining a regular normal direction is a polynomial
ring over the quotient of the preceding normal algebra. The variable maps to the actual
initial form of the new equation. -/
def normalStepEquiv (hx : IsRegular a) : (scalarQuot a)[X] ≃+* normalRing K :=
  RingEquiv.ofRingHom (normalStepPoly J x) (normalStepBack J x hx)
    (normalStep_right J x hx) (normalStep_left J x hx)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation