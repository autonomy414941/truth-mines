import CasselsLocalScalarFiniteDescentScratch
import CasselsActualShaLineWitnessScratch
import CasselsPlaceEmbeddingComparisonScratch

set_option autoImplicit false
noncomputable section

namespace CasselsActualCompletionLineClassScratch

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology MulAction
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassFunctionFieldMapScratch
open CasselsWeierstrassTwistScratch (pointCoeff)
open CasselsWeierstrassCompletionTwistScratch CasselsPlaceEmbeddingComparisonScratch
open CasselsCorrectedLineCocycleScratch CasselsActualShaLineWitnessScratch
open CasselsTwistedLineCochainScratch CasselsGeometricLocalResidualScratch
open CasselsLocalScalarFiniteDescentScratch
open scoped Classical

variable {K C : Type} [Field K] [NumberField K] [Field C] [NumberField C]
variable [Algebra K C] [IsGalois K C]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "G" => Gal(C/K)
local notation "L" => Affine.FunctionField (W.baseChange C)

section Completion

variable (w : Place C)
local notation "D" => stabilizer G w
local notation "E" => w.Completion

attribute [local instance] completionAlg

/-- Actual pullback to the decomposition group with scalar
extension to the original upper completion. -/
def completionLineCoeff (a : PointCocycle W (MonoidHom.id G)) :
    res (stabilizer G w).subtype (twistUnitRep W (MonoidHom.id G) a) ⟶
      twistUnitRep W (completionAutHom w) (localCocycle W a w) :=
  rationalCoverCoeff W (MonoidHom.id G) (completionAutHom w) (stabilizer G w).subtype
    (completionInclusion (K := K) w) (completionInclusion_equivariant (K := K) w) a

abbrev completionLineCocycle (a : PointCocycle W (MonoidHom.id G))
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) :
    cocycles₂ (twistUnitRep W (completionAutHom w) (localCocycle W a w)) :=
  mapCocycles₂ (stabilizer G w).subtype (completionLineCoeff W w a) f

private theorem completionLineCocycle_eq (a b : PointCocycle W (MonoidHom.id G))
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) (t : G → G → Cˣ)
    (hf : ∀ g h, f (g,h) = Additive.ofMul (lineCochain W (MonoidHom.id G) a b g h /
      Units.map (algebraMap C L).toMonoidHom (t g h))) (g h : D) :
    completionLineCocycle W w a f (g,h) =
      Additive.ofMul (lineCochain W (completionAutHom w) (localCocycle W a w) (localCocycle W b w) g h /
        Units.map (algebraMap E (W.baseChange E).FunctionField).toMonoidHom
          (Units.map (completionInclusion (K := K) w).toMonoidHom (t g.val h.val))) := by
  change (completionLineCoeff W w a).hom (f (g.val,h.val)) = _
  rw [hf]
  change Additive.ofMul (Units.map (functionFieldMap W (completionInclusion (K := K) w)).toMonoidHom
    (lineCochain W (MonoidHom.id G) a b g.val h.val /
      Units.map (algebraMap C L).toMonoidHom (t g.val h.val))) = _
  have hl : Units.map (functionFieldMap W (completionInclusion (K := K) w)).toMonoidHom
        (lineCochain W (MonoidHom.id G) a b g.val h.val) =
      lineCochain W (completionAutHom w) (localCocycle W a w) (localCocycle W b w) g h :=
    lineCochain_push W (MonoidHom.id G) (completionAutHom w) (stabilizer G w).subtype
      (completionInclusion (K := K) w) (completionInclusion_equivariant (K := K) w) a b g h
  rw [map_div,hl,map_constant_natural W]

variable {v : Place K} (hw : w.comap (algebraMap K C) = v)
local notation "J" => Field.absoluteGaloisGroup v.Completion
local notation "T" => AlgebraicClosure v.Completion

private def absoluteAction : J →* Gal(T/K) where
  toFun := absAutOver K v.Completion
  map_one' := rfl
  map_mul' _ _ := rfl

include hw in
/-- The local homogeneous-space preimage exists uniquely in the
actual decomposition-group cohomology at this completion. It is
independent of either choice of the local points; angular evaluation
at any point of the first twist recovers it. -/
theorem exists_unique_completion_line_class
    (a b : PointCocycle W (MonoidHom.id G))
    (ha : hasLocalTwistedPoint W a w) (hb : hasLocalTwistedPoint W b w)
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) (t : G → G → Cˣ)
    (hf : ∀ g h, f (g,h) = Additive.ofMul (lineCochain W (MonoidHom.id G) a b g h /
      Units.map (algebraMap C L).toMonoidHom (t g h))) :
    ∃! z : H2 (scalarUnitRep (completionAutHom (K := K) w)),
      ((groupCohomology.functor ℤ D 2).map
        (scalarCoefficient W (completionAutHom w) (localCocycle W a w))) z =
        H2π _ (completionLineCocycle W w a f) := by
  obtain ⟨Q,hQ⟩ := ha
  obtain ⟨R,hR⟩ := hb
  let aw := localCocycle W a w
  let bw := localCocycle W b w
  let σ := completionAutHom (K := K) w
  let τ := absoluteAction (v := v)
  let j := upperStabilizerMap hw
  let ν := upperCompletionRestrictedEmbedding hw
  let fw := completionLineCocycle W w a f
  let tw (g h : D) := Units.map (completionInclusion (K := K) w).toMonoidHom (t g.val h.val)
  have hν : ∀ g, ν.comp (σ (j g)).toAlgHom = (τ g).toAlgHom.comp ν :=
    upperCompletionRestricted_equivariant hw
  obtain ⟨z,hz⟩ := exists_scalar_class_of_geometric_cover W σ τ j ν hν
    (upperStabilizerMap_surjective hw) aw bw R hR fw tw (completionLineCocycle_eq W w a b f t hf)
  exact ⟨z,hz,fun z' hz' => scalarH2_injective W σ aw Q hQ (hz'.trans hz.symm)⟩

end Completion

#print axioms exists_unique_completion_line_class

end CasselsActualCompletionLineClassScratch
