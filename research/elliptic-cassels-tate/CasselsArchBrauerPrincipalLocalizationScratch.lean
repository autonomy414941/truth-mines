import CasselsArchBrauerInvariantComparisonScratch
import CasselsArchBrauerReciprocityScratch
import CasselsScalarBocksteinNaturalityScratch

set_option autoImplicit false
noncomputable section

namespace CasselsArchBrauerPrincipalLocalizationScratch

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Arith.Place.Infinity
open CasselsArchBrauerInvariantComparisonScratch CasselsArchBrauerReciprocityScratch
open CasselsArchRelativeBrauerInvariantScratch CasselsRelativeBrauerDetectionScratch
open CasselsArchBrauerCanonicalEvaluationScratch
open CasselsRelativeLocalCharacterScratch CasselsRationalCircleTorsionScratch
open CasselsBrauerCompletionBaseChangeScratch CasselsH2ActualGaloisTowerScratch
open CasselsScalarBocksteinNaturalityScratch CasselsCanonicalBrauerKernelScratch
open CasselsNativeCyclicBaseChangeScratch CasselsFiniteTateCharacterScratch
open CasselsRationalHeckeReciprocityScratch
open CategoryTheory groupCohomology

section Definition

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [IsGalois K L]
variable {v : NumberField.InfinitePlace K} {w : NumberField.InfinitePlace L}
variable (h : (Place.inf w).comap (algebraMap K L) = Place.inf v)

/-- The normalized archimedean invariant of the genuinely localized
scalar class from a finite number-field stage. -/
def archScalarInvariantAt (x : relativeH2 K L) : rationalModIntegers :=
  letI := Place.mapAlgebra (algebraMap K L) h
  (archRelativeInvariant h (Multiplicative.ofAdd (relativeLocalizationAt (Place.inf w) (Place.inf v) h x))).toAdd

end Definition

section Tower

variable {K C W : Type} [Field K] [NumberField K] [Field C] [NumberField C]
variable [Field W] [NumberField W]
variable [Algebra K C] [Algebra C W] [Algebra K W] [IsScalarTower K C W]
variable [IsGalois K C] [IsGalois K W] [IsGalois C W]

set_option maxHeartbeats 115000 in
/-- Enlarging the actual finite global Galois stage does not change
the archimedean invariant. A local inflation is injective, and there
is only one possible nonzero archimedean value. -/
theorem archScalarInvariant_towerInflation (u : NumberField.InfinitePlace W)
    (x : relativeH2 K C) :
    archScalarInvariantAt (v := u.comap (algebraMap K W)) (w := u) rfl
      (towerInflation K C W x) =
    archScalarInvariantAt (placeCompletion_comap (K := K) (C := C) (Place.inf u)) x := by
  let t := Place.inf u
  let s := topPlaceOverMiddle (C := C) t
  let v := topPlaceOverBase (K := K) t
  let B := v.Completion
  let E := s.Completion
  let T := t.Completion
  let h : s.comap (algebraMap K C) = v := placeCompletion_comap (K := K) (C := C) t
  let aBE := Place.mapAlgebra (algebraMap K C) h
  let aET := Place.mapAlgebra (algebraMap C W) (w := t) (v := s) rfl
  let aBT := Place.mapAlgebra (algebraMap K W) (w := t) (v := v) rfl
  let tBET : IsScalarTower B E T := placeCompletion_isScalarTower (K := K) (C := C) t
  let gBE := Place.mapAlgebra_isGalois h
  let gET := Place.mapAlgebra_isGalois (K := C) (L := W) (w := t) (v := s) rfl
  let gBT := Place.mapAlgebra_isGalois (K := K) (L := W) (w := t) (v := v) rfl
  let fBT := Place.mapAlgebra_finite (algebraMap K W) (w := t) (v := v) rfl
  let fET := Place.mapAlgebra_finite (algebraMap C W) (w := t) (v := s) rfl
  let fBE := Place.mapAlgebra_finite (algebraMap K C) h
  let I := towerInflation B E T
  let i := towerInflation K C W
  let y := relativeLocalizationAt s v h x
  let z := relativeLocalizationAt t v rfl (i x)
  have hi : z = I y := calc
    _ = relativeBrauerLocalization (K := K) t (i x) :=
      congrArg (fun f : relativeH2 K W ⟶ relativeH2 B T => f (i x)) (relativeLocalizationAt_self t)
    _ = _ :=
      congrArg (fun f : relativeH2 K C ⟶ relativeH2 B T => f x)
        (relativeLocalization_towerInflation (K := K) (C := C) t)
  have hI : Function.Injective I := (actual_tower_H2_inflation_restriction B E T).1
  have hz : Multiplicative.ofAdd z = 1 ↔ Multiplicative.ofAdd y = 1 := by
    change z = 0 ↔ y = 0
    refine (Iff.of_eq (congrArg (fun a : relativeH2 B T => a = 0) hi)).trans ?_
    have h0 : I (0 : relativeH2 B E) = (0 : relativeH2 B T) := I.hom.map_zero
    exact ⟨fun h₀ => hI (h₀.trans h0.symm),fun h₀ => (congrArg I h₀).trans h0⟩
  exact congrArg Multiplicative.toAdd
    (archRelativeInvariant_eq_of_same_vanishing (v := u.comap (algebraMap K W))
      (w := u) (u := u.comap (algebraMap C W)) rfl h (Multiplicative.ofAdd z)
      (Multiplicative.ofAdd y) hz)

/-- Same compatibility with the places and their comap equalities
given separately. -/
theorem archScalarInvariant_towerInflation_at
    {v : NumberField.InfinitePlace K} {s : NumberField.InfinitePlace C}
    {u : NumberField.InfinitePlace W}
    (hT : (Place.inf u).comap (algebraMap K W) = Place.inf v)
    (hE : (Place.inf u).comap (algebraMap C W) = Place.inf s)
    (h : (Place.inf s).comap (algebraMap K C) = Place.inf v) (x : relativeH2 K C) :
    archScalarInvariantAt hT (towerInflation K C W x) = archScalarInvariantAt h x := by
  have hv : u.comap (algebraMap K W) = v := Place.inf.inj hT
  have hs : u.comap (algebraMap C W) = s := Place.inf.inj hE
  subst v
  subst s
  exact archScalarInvariant_towerInflation u x

end Tower

section Principal

variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K)
variable {v : NumberField.InfinitePlace K} {w : NumberField.InfinitePlace χ.H}
variable (h : (Place.inf w).comap (algebraMap K χ.H) = Place.inf v)
local notation "B" => Place.Completion (Place.inf v)
local notation "T" => Place.Completion (Place.inf w)

private theorem archLocalization_on_cyclicScalar (a : Kˣ) :
    letI := Place.mapAlgebra (algebraMap K χ.H) h
    letI := Place.mapAlgebra_finite (algebraMap K χ.H) h
    letI := Place.mapAlgebra_isGalois h
    relativeLocalizationAt (Place.inf w) (Place.inf v) h
      (scalarCyclicClass K χ.H (characterOnCutout χ) a) =
    scalarCyclicClass B T (archCutoutCharacter χ h) (Units.map (algebraMap K B).toMonoidHom a) := by
  let aBT := (Place.mapAlgebra (algebraMap K χ.H) h).toAlgebra
  let fBT := Place.mapAlgebra_finite (algebraMap K χ.H) h
  let gBT := Place.mapAlgebra_isGalois h
  let r := placeAutToGlobalAt (Place.inf w) (Place.inf v) h
  let f := algebraMap K B
  let g := algebraMap χ.H T
  let hf (z : K) : g (algebraMap K χ.H z) = algebraMap B T (f z) :=
    (Place.map_algebraMap (algebraMap K χ.H) h z).symm
  let hg := localAutomorphismAt_commutes (Place.inf w) (Place.inf v) h
  let c := coefficientUnitMap r g hg
  have hM : relativeLocalizationAt (Place.inf w) (Place.inf v) h = groupCohomology.map r c 2 := by
    unfold relativeLocalizationAt
    apply groupCohomology.map_congr rfl
    apply LinearMap.ext
    intro z
    apply congrArg Additive.ofMul
    apply Units.ext
    exact completionUnitCoeffAt_val (Place.inf w) (Place.inf v) h z
  exact (congrArg (fun f => f (scalarCyclicClass K χ.H (characterOnCutout χ) a)) hM).trans
    (scalarCyclicClass_map r f g hf hg (characterOnCutout χ) a)

/-- The infinite-place invariant of an actual principal cyclic
scalar equals the matched principal Hecke value. -/
theorem archScalarInvariant_on_principal (a : Kˣ) :
    archScalarInvariantAt h (scalarCyclicClass K χ.H (characterOnCutout χ) a) =
      (rationalComponent χ.hecke (Place.inf v) (Units.map (algebraMap K B).toMonoidHom a)).toAdd := by
  let aBT := Place.mapAlgebra (algebraMap K χ.H) h
  let fBT := Place.mapAlgebra_finite (algebraMap K χ.H) h
  let gBT := Place.mapAlgebra_isGalois h
  have he := archLocalization_on_cyclicScalar χ h a
  exact (congrArg (fun x : relativeH2 B T => (archRelativeInvariant h (Multiplicative.ofAdd x)).toAdd) he).trans
    (arch_cyclicBrauer_matched_value χ h (Units.map (algebraMap K B).toMonoidHom a))

end Principal

#print axioms archScalarInvariant_towerInflation
#print axioms archScalarInvariant_on_principal

end CasselsArchBrauerPrincipalLocalizationScratch
