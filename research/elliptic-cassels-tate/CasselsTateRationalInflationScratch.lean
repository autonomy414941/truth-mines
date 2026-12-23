import CasselsTateGlobalLineInflationScratch
import CasselsTateSameStagePairingScratch
import CasselsTateInflatedLocalPointScratch
import CasselsNativeLineScalarNaturalityScratch

set_option autoImplicit false
set_option maxHeartbeats 160000
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateRationalInflationScratch

open TruthMines.Core.NumberTheory.Arith
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology MulAction
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch
open CasselsTateNativeCompletionTowerScratch CasselsBrauerCompletionBaseChangeScratch
open CasselsWeierstrassFunctionFieldMapScratch CasselsCorrectedLineCocycleScratch
open CasselsLocalScalarFiniteDescentScratch CasselsTwistedLineCochainScratch
open CasselsActualCompletionLineClassScratch CasselsGeometricLocalResidualScratch
open CasselsNativeLineScalarNaturalityScratch CasselsTateNativeResidualFamilyScratch
open CasselsCompletionScalarInflationScratch
open CasselsGeometricLineScalarCocycleScratch
open CasselsTateSameStagePairingScratch CasselsTateInflatedLocalPointScratch
open CasselsTateGlobalLineInflationScratch

open scoped Classical

variable {K C T : Type} [Field K] [Field C] [Field T]
variable [NumberField K] [NumberField C] [NumberField T]
variable [Algebra K C] [Algebra C T] [Algebra K T] [IsScalarTower K C T]
variable [IsGalois K C] [IsGalois C T] [IsGalois K T]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]

local notation "G" => Gal(C/K)
local notation "J" => Gal(T/K)
local notation "q" => (quotient (K := K) (C := C) (T := T))
local notation "ν" => (coefficientInclusion (K := K) (C := C) (T := T))

section Local

variable (u : Place T) (a : CasselsWeierstrassRestrictedTwistScratch.PointCocycle W (MonoidHom.id Gal(C/K)))
local notation "U" => topPlaceOverMiddle (C := C) u
local notation "D" => stabilizer G U
local notation "H" => stabilizer J u
local instance middleCompletionAlg : Algebra K (U).Completion := completionAlg (K := K) U
local instance topCompletionAlg : Algebra K u.Completion := completionAlg (K := K) u
local notation "p" => (nativeTowerProjection (K := K) (C := C) u)
local notation "i" => (nativeCompletionInclusion (K := K) (C := C) u)
local notation "σ" => (completionAutHom (K := K) (L := C) U)
local notation "τ" => (completionAutHom (K := K) (L := T) u)
local notation "a₀" => localCocycle (K := K) (L := C) W a U
local notation "a₁" => localCocycle (K := K) (L := T) W (extendPointCocycle W (C := C) (T := T) a) u

/-- On local rational coefficients the two tower maps are the actual
function-field map of the completion inclusion. -/
def nativeTowerLineCoeff :
    res p (twistUnitRep W σ a₀) ⟶ twistUnitRep W τ a₁ := by
  let I := rationalCoverCoeff W σ τ p i (nativeCompletionInclusion_equivariant (K := K) (C := C) u) a₀
  let e := localCocycle_extendPointCocycle (K := K) (C := C) (T := T) W u a
  exact (show _ from I ≫ eqToHom (congrArg (twistUnitRep W τ) e.symm))

def nativeTowerLineCoeffDirect :
    res p (twistUnitRep W σ a₀) ⟶ twistUnitRep W τ a₁ :=
  Rep.ofHom ⟨(Units.map (functionFieldMap W i).toMonoidHom).toAdditive.toIntLinearMap,fun g => by
    apply LinearMap.ext
    intro x
    apply congrArg Additive.ofMul
    apply Units.ext
    change functionFieldMap W i (twistMap W σ a₀ (p g) (show Additive (W.baseChange (U).Completion).FunctionFieldˣ from x).toMul.val) =
      twistMap W τ a₁ g (functionFieldMap W i (show Additive (W.baseChange (U).Completion).FunctionFieldˣ from x).toMul.val)
    rw [localCocycle_extendPointCocycle (K := K) (C := C) (T := T) W u a]
    exact twistMap_push W σ τ p i (nativeCompletionInclusion_equivariant (K := K) (C := C) u) a₀ g _⟩

/-- Complete after inflating, or inflate after completing: the
cohomology maps of the native Galois tower are identical. -/
theorem completionLineH2_tower :
    groupCohomology.map q (inflateLineCoeff (K := K) (C := C) (T := T) W a) 2 ≫
      groupCohomology.map (stabilizer J u).subtype
        (completionLineCoeff (K := K) (C := T) W u
          (extendPointCocycle (K := K) (C := C) (T := T) W a)) 2 =
    groupCohomology.map (stabilizer G U).subtype
      (completionLineCoeff (K := K) (C := C) W U a) 2 ≫
      groupCohomology.map p (nativeTowerLineCoeffDirect (K := K) (C := C) (T := T) W u a) 2 := by
  rw [← groupCohomology.map_comp,← groupCohomology.map_comp]
  apply groupCohomology.map_congr
  · exact (nativeTowerProjection_val (K := K) (C := C) u).symm
  · apply LinearMap.ext
    intro x
    apply congrArg Additive.ofMul
    apply Units.ext
    let v := (show Additive (W.baseChange C).FunctionFieldˣ from x).toMul.val
    change functionFieldMap W (completionInclusion (K := K) u) (functionFieldMap W ν v) =
      functionFieldMap W i (functionFieldMap W (completionInclusion (K := K) U) v)
    have he : (functionFieldMap W (completionInclusion (K := K) u)).comp (functionFieldMap W ν) =
        (functionFieldMap W i).comp (functionFieldMap W (completionInclusion (K := K) U)) := by
      rw [← functionFieldMap_comp,← functionFieldMap_comp,nativeCompletionInclusion_commutes (K := K) (C := C) u]
    exact DFunLike.congr_fun he v

/-- The coefficient map on the actual upper completion preserves
the inclusion of scalar units. -/
theorem nativeTowerLine_scalar_square :
    ScalarSquare p (scalarCoefficient W σ a₀) (scalarCoefficient W τ a₁)
      (scalarOnCover σ τ p i (nativeCompletionInclusion_equivariant (K := K) (C := C) u))
      (nativeTowerLineCoeffDirect (K := K) (C := C) (T := T) W u a) := by
  unfold ScalarSquare
  rw [← groupCohomology.map_comp,← groupCohomology.map_comp]
  apply groupCohomology.map_congr rfl
  apply LinearMap.ext
  intro x
  exact congrArg Additive.ofMul
    (CasselsLocalScalarFiniteDescentScratch.map_constant_natural W i
      (show Additive (U).Completionˣ from x).toMul)

end Local

#print axioms nativeTowerLineCoeff
#print axioms nativeTowerLineCoeffDirect
#print axioms completionLineH2_tower
#print axioms nativeTowerLine_scalar_square

end CasselsTateRationalInflationScratch
