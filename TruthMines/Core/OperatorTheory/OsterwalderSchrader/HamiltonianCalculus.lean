module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.HamiltonianModel

/-!
# Bounded logarithmic resolvent and inverse functional calculus

The transfer and its resolvent parameter are related by a genuine homeomorphism
of the interval. Uniqueness of the continuous functional calculus proves exact
recovery without any inverse for the zero transfer.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.LogHamiltonian

open CyclicSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem boundedLogResolvent_positive (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) :
    (boundedLogResolvent T hT hn).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (realCalculus_nonneg T hT hn resolventCoordinate
    (fun t => (logarithmicCoordinates t).property.1))

theorem boundedLogResolvent_le_one (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) :
    boundedLogResolvent T hT hn ≤ 1 := by
  have h := realCalculus_nonneg T hT hn (1-resolventCoordinate)
    (fun t => sub_nonneg.mpr (logarithmicCoordinates t).property.2)
  simpa [boundedLogResolvent, map_sub, map_one] using h

theorem norm_boundedLogResolvent (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) :
    ‖boundedLogResolvent T hT hn‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg _ (ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (boundedLogResolvent_positive T hT hn))).mpr (boundedLogResolvent_le_one T hT hn)

/-- Evaluate the inverse homeomorphism at the resolvent operator: this recovers the
original transfer, including its entire zero eigenspace. -/
theorem recoverHeat_boundedLogResolvent (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) :
    recoverHeat (boundedLogResolvent T hT hn) (boundedLogResolvent_positive T hT hn)
      (norm_boundedLogResolvent T hT hn) = T := by
  let R := boundedLogResolvent T hT hn
  let hR := boundedLogResolvent_positive T hT hn
  let hRnorm := norm_boundedLogResolvent T hT hn
  let c : C(unitInterval,unitInterval) := ⟨logarithmicCoordinates, logarithmicCoordinates.continuous⟩
  let pre := ContinuousMap.compStarAlgHom' ℝ ℝ c
  let φ := realCalculus T hT hn
  let ψ := realCalculus R hR hRnorm
  have hcomp : ψ = φ.comp pre := by
    apply ContinuousMap.UniqueHom.eq_of_continuous_of_map_id (Set.Icc (0:ℝ) 1)
    · exact cfcHomSuperset_continuous _ _
    · exact (cfcHomSuperset_continuous _ _).comp (ContinuousMap.continuous_precomp c)
    · change ψ timeCoordinate = φ resolventCoordinate
      exact realCalculus_coordinate R hR hRnorm
  change ψ heatCoordinate = T
  rw [hcomp]
  have hc : pre heatCoordinate = timeCoordinate := by
    ext t
    change ((logarithmicCoordinates.symm (logarithmicCoordinates t) : unitInterval) : ℝ) = (t:ℝ)
    rw [Homeomorph.symm_apply_apply]
  change φ (pre heatCoordinate) = T
  rw [hc]
  exact realCalculus_coordinate T hT hn

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.LogHamiltonian
