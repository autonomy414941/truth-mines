import CasselsPAdicUnramifiedClassPullbackScratch
import CasselsUnramifiedRationalInvariantScratch
import CasselsPAdicRelativeInflationImagesScratch

open Rep
open TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnramifiedResidueLiftsScratch CasselsUnramifiedCyclicStagesScratch
open CasselsUnramifiedFrobeniusGeneratorScratch CasselsUnramifiedFrobeniusRestrictionScratch
open CasselsPAdicUnramifiedClassPullbackScratch CasselsUnramifiedRelativeInvariantScratch
open CasselsUnramifiedRationalInvariantScratch CasselsPAdicRelativeInflationImagesScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPAdicLiftBarOrderScratch

variable (p : ℕ) [Fact p.Prime]

abbrev liftUniformizer (F : QStage p) (R : RStage p) (π : integers F) :
    integers (relativeResidueLiftStage p F R) :=
  algebraMap (integers F) (integers (relativeResidueLiftStage p F R)) π

theorem liftStageDVR (F : QStage p) [FiniteDimensional ℚ_[p] F]
    (R : RStage p) [Finite R] :
    IsDiscreteValuationRing (integers (relativeResidueLiftStage p F R)) := by
  let V : QStage p := F ⊔ residueLift p R
  let : FiniteDimensional ℚ_[p] V := finiteDimensional_lift_ambient p F R
  let : ProperSpace V := FiniteDimensional.proper ℚ_[p] V
  exact inferInstanceAs (IsDiscreteValuationRing (integers V))

theorem liftUniformizer_irreducible (F : QStage p) [FiniteDimensional ℚ_[p] F]
    (R : RStage p) [Finite R] (π : integers F) (hπ : Irreducible π) :
    Irreducible (liftUniformizer p F R π) := by
  let U := relativeResidueLiftStage p F R
  let : ProperSpace F := FiniteDimensional.proper ℚ_[p] F
  let : IsDiscreteValuationRing (integers U) := liftStageDVR p F R
  have hπM := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  apply (IsDiscreteValuationRing.irreducible_iff_uniformizer (liftUniformizer p F R π)).2
  have hM : (IsLocalRing.maximalIdeal (integers F)).map
      (algebraMap (integers F) (integers U)) = IsLocalRing.maximalIdeal (integers U) :=
    map_maximalIdeal_sup_residueLift p F R
  simpa only [hπM,Ideal.map_span,Set.image_singleton,liftUniformizer] using hM.symm

variable (F : QStage p) [FiniteDimensional ℚ_[p] F] (R : RStage p) [Finite R]
variable (π : integers F) (hπ : Irreducible π)

/-- Actual integer order on the coefficient units of the unramified
stage, measured by the image of a base uniformizer. -/
def liftBarOrder : Additive (relativeResidueLiftStage p F R)ˣ →+ ℤ :=
  letI := liftStageDVR p F R
  (normalizedOrderHom (liftUniformizer p F R π) (liftUniformizer_irreducible p F R π hπ)).toAdditive

theorem liftBarOrder_spec (x : Additive (relativeResidueLiftStage p F R)ˣ) :
    ‖(x.toMul.val : Qpbar p)‖ = ‖((π : F) : Qpbar p)‖ ^ liftBarOrder p F R π hπ x := by
  let : IsDiscreteValuationRing (integers (relativeResidueLiftStage p F R)) := liftStageDVR p F R
  exact normalizedOrder_spec (liftUniformizer p F R π) (liftUniformizer_irreducible p F R π hπ) x.toMul

theorem liftBarOrder_invariant (s : Gal(relativeResidueLiftStage p F R/F))
    (x : Rep.ofAlgebraAutOnUnits F (relativeResidueLiftStage p F R)) :
    liftBarOrder p F R π hπ ((Rep.ofAlgebraAutOnUnits F (relativeResidueLiftStage p F R)).ρ s x) =
      liftBarOrder p F R π hπ x := by
  let U := relativeResidueLiftStage p F R
  let : IsDiscreteValuationRing (integers U) := liftStageDVR p F R
  let : CompleteSpace F := FiniteDimensional.complete ℚ_[p] F
  let : FiniteDimensional F U := relativeLift_finiteDimensional p F R
  let τ := liftUniformizer p F R π
  let hτ := liftUniformizer_irreducible p F R π hπ
  let u : Uˣ := (show Additive Uˣ from x).toMul
  let v : Additive Uˣ := (Rep.ofAlgebraAutOnUnits F U).ρ s x
  change normalizedOrder τ hτ v.toMul = normalizedOrder τ hτ u
  apply normalizedOrder_eq_of_norm τ hτ
  change ‖s u.val‖ = _
  exact (norm_gal_apply F U s u.val).trans (normalizedOrder_spec τ hτ u)

/-- The image of the base uniformizer as an actual nonzero field unit
in the unramified stage. -/
def liftBaseUniformizerUnit : (relativeResidueLiftStage p F R)ˣ :=
  let τ := liftUniformizer p F R π
  Units.mk0 (τ : relativeResidueLiftStage p F R)
    (fun hz => (liftUniformizer_irreducible p F R π hπ).ne_zero (Subtype.ext hz))

theorem liftBarOrder_uniformizer_value :
    liftBarOrder p F R π hπ (Additive.ofMul (liftBaseUniformizerUnit p F R π hπ)) = 1 := by
  let U := relativeResidueLiftStage p F R
  let : IsDiscreteValuationRing (integers U) := liftStageDVR p F R
  let τ := liftUniformizer p F R π
  let hτ := liftUniformizer_irreducible p F R π hπ
  change normalizedOrder τ hτ (liftBaseUniformizerUnit p F R π hπ) = 1
  apply normalizedOrder_eq_of_norm τ hτ
  change ‖(τ : U)‖ = ‖(τ : U)‖ ^ (1 : ℤ)
  rw [zpow_one]

#print axioms liftBarOrder_invariant
#print axioms liftBarOrder_uniformizer_value

end CasselsPAdicLiftBarOrderScratch
