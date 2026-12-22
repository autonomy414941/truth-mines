module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTimeBoundary
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTimeContinuity
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTimeHolomorphy
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicTheorem

/-!
# Holomorphic OS evolution in the actual cyclic Hilbert space

Use the cyclic spectral unitary of a positive Hilbert contraction to transport
the analytic and strongly continuous semigroup to its original space. The discrete
transfer may have a kernel; no generator, spectral lower bound or projection
identity is added as a hypothesis.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime

open MeasureTheory CyclicSpectrum

/-- The full spectral semigroup theorem on the honest L² space of every finite Borel measure.
No condition on the atom at zero or on accumulation of positive spectral points is imposed. -/
theorem power_semigroup (ν : Measure unitInterval) [IsFiniteMeasure ν] :
    IsSupportedHolomorphicSemigroup (power ν) := by
  have hn : ∀ z ∈ closedHalf, ‖power ν z‖ ≤ 1 := fun _ h => power_contracts ν h
  have ha : ∀ z ∈ closedHalf, ∀ w ∈ closedHalf, power ν (z+w) = power ν z * power ν w :=
    fun _ hz _ hw => power_add ν hz hw
  exact ⟨hn, ha, fun _ hz => power_star ν hz, power_holomorphic ν, power_strongContinuous ν,
    unitary_boundary (power ν) hn ha (power_strongContinuous ν)⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Supported holomorphic continuation of every discrete positive Hilbert contraction on
its actual closed cyclic subspace, including the precise kernel and the unitary boundary. -/
theorem cyclic_continuation (T : H →L[ℂ] H) (hT : T.IsPositive) (hnT : ‖T‖ ≤ 1) (x : H) :
    HasCyclicContinuation T x (vectorMeasure T hT hnT x) := by
  let ν := vectorMeasure T hT hnT x
  let S := timeCyclicSubspace T x
  let : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨modelNorm, modelAdd, modelStar, modelHol, modelStrong, _⟩ := power_semigroup ν
  have ex := cyclic_time_model T hT hnT x
  refine Exists.elim ex ?_
  intro J hJ
  have hstep := hJ.2
  let B (z : ℂ) : S →L[ℂ] S := J.conjStarAlgEquiv (power ν z)
  have hb (z : ℂ) (y : S) : B z y = J (power ν z (J.symm y)) := rfl
  have law : ∀ z ∈ closedHalf, ∀ w ∈ closedHalf, B (z+w) = B z * B w := by
    intro z hz w hw
    simp only [B, modelAdd z hz w hw, map_mul]
  have hc : ∀ y : S, ContinuousOn (fun z => B z y) closedHalf := by
    intro y
    exact J.continuous.comp_continuousOn (modelStrong (J.symm y))
  have hbnd : ∀ z ∈ closedHalf, ‖B z‖ ≤ 1 := by
    intro z hz
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    rw [hb, J.norm_map, one_mul]
    calc
      _ ≤ ‖power ν z‖ * ‖J.symm y‖ := (power ν z).le_opNorm _
      _ ≤ ‖J.symm y‖ := mul_le_of_le_one_left (norm_nonneg _) (modelNorm z hz)
      _ = _ := J.symm.norm_map y
  have hone (y : S) : (B 1 y : H) = T (y : H) := by
    rw [hb, power_one, hstep, J.apply_symm_apply]
  refine ⟨J, B, hJ.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro z _ f
    simp [hb, ν]
  · refine ⟨hbnd, law, ?_, ?_, hc, unitary_boundary B hbnd law hc⟩
    · intro z hz
      change star (J.conjStarAlgEquiv (power ν z)) = J.conjStarAlgEquiv (power ν (star z))
      rw [← map_star, modelStar z hz]
    · let L := J.toContinuousLinearEquiv.conjContinuousAlgEquiv.toContinuousLinearEquiv.toContinuousLinearMap
      exact L.differentiable.comp_differentiableOn modelHol
  · intro n y
    induction n with
    | zero => simpa using hone y
    | succ n ih =>
      let m := n+1
      have hm : (m:ℂ) ∈ closedHalf := by change 0 ≤ ((m:ℂ).re); simp
      have he : ((n+1+1:ℕ):ℂ) = 1+(m:ℂ) := by dsimp [m]; push_cast; ring
      change (B ((n+1+1:ℕ):ℂ) y : H) = (T^(m+1)) (y:H)
      rw [he, law 1 one_mem_half (m:ℂ) hm]
      change (B 1 (B (m:ℂ) y) : H) = _
      rw [hone, ih, pow_succ' T m]
      rfl
  · intro y
    let f := J.symm y
    have hstep' : (J (timeMultiplication ν f) : H) = T (y:H) := by simpa [f] using hstep f
    rw [hb, ← hstep']
    change J (power ν 0 f) = 0 ↔ (J (timeMultiplication ν f) : H) = 0
    have hh (g : Lp ℂ 2 ν) : (J g : H) = 0 ↔ g = 0 := by
      change ((J g : S) : H) = ((0 : S) : H) ↔ _
      rw [Subtype.coe_inj, map_eq_zero_iff _ J.injective]
    rw [map_eq_zero_iff _ J.injective, hh, support_null_iff]
  · change J.conjStarAlgEquiv (power ν 0) = 1 ↔ _
    rw [← map_one J.conjStarAlgEquiv]
    exact Iff.trans ⟨fun h => J.conjStarAlgEquiv.injective h, fun h => congrArg J.conjStarAlgEquiv h⟩
      (support_eq_one_iff ν)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
