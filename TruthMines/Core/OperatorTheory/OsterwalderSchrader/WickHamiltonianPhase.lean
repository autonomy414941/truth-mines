module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickHamiltonianCalculus
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneGroup

/-! # The regularized imaginary-time boundary is the Stone phase of the true resolvent

On each original cyclic spectral space the analytic transfer multiplies by the supported
power. A continuous spectral weight resolves the behavior at zero without assuming that the
transfer has a spectral gap or that the unregularized phase is continuous. -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick

open MeasureTheory CyclicSpectrum ComplexTime StoneEvolution LogHamiltonian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If the supported spectral power times a continuous test is itself continuous,
the reconstructed global transfer equals the corresponding original operator calculus. -/
theorem evolution_continuous_weight (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1)
    {z : ℂ} (hz : z ∈ closedHalf) (f g : C(unitInterval, ℂ))
    (hfg : ∀ s, kernel z s * f s = g s) (x : H) :
    evolution T hT hn z (calculus T hT hn f x) = calculus T hT hn g x := by
  let ν := vectorMeasure T hT hn x
  let S := timeCyclicSubspace T x
  let : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have ex := cyclic_continuation T hT hn x
  refine Exists.elim ex ?_
  intro J hJ
  obtain ⟨B,hp,act,hB,hs,_,_⟩ := hJ
  have eq (y : S) {w : ℂ} (hw : w ∈ closedHalf) : evolution T hT hn w (y:H) = (B w y:H) :=
    evolution_agreement T hT hn S.subtypeL B hB hs y hw
  have hLp : power ν z (ContinuousMap.toLp 2 ν ℂ f) = ContinuousMap.toLp 2 ν ℂ g := by
    apply Lp.ext
    filter_upwards [power_ae ν hz (ContinuousMap.toLp 2 ν ℂ f),
      ContinuousMap.coeFn_toLp (p:=2) ν (𝕜:=ℂ) f,
      ContinuousMap.coeFn_toLp (p:=2) ν (𝕜:=ℂ) g] with s ha hf hg
    rw [ha,hf,hg,hfg]
  rw [← cyclic_calculus T hT hn x ν J hp f, eq _ hz, act z hz, hLp,
    cyclic_calculus T hT hn x ν J hp g]

private theorem kernel_weight_phase (t : ℝ) (s : unitInterval) :
    kernel ((t:ℂ)*Complex.I) s * (resolventCoordinate.realToRCLike ℂ) s =
      phase t (logarithmicCoordinates s) := by
  change kernel ((t:ℂ)*Complex.I) s * ((energyResolventVal s : ℝ) : ℂ) = _
  rw [phase_apply,logarithmicCoordinates_val]
  by_cases hs : (s:ℝ) = 0
  · simp [energyResolventVal,hs,kernel]
  · simp only [kernel,ite_eq_right hs,energyResolventVal,inv_inv,sub_sub_cancel_left]
    rw [mul_comm (Complex.exp _)]
    congr 2
    push_cast
    ring

/-- The actual imaginary-time transfer on a resolvent vector equals the continuous
resolvent-regularized Stone phase. The equality holds on the full space; both sides
vanish on the transfer kernel. -/
theorem evolution_imaginary_resolvent (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1)
    (t : ℝ) (x : H) :
    evolution T hT hn ((t:ℂ)*Complex.I) (boundedLogResolvent T hT hn x) =
    weighted (boundedLogResolvent T hT hn) (boundedLogResolvent_positive T hT hn)
      (norm_boundedLogResolvent T hT hn) t x := by
  have hz : (t:ℂ)*Complex.I ∈ closedHalf := by change 0 ≤ ((t:ℂ)*Complex.I).re; simp
  unfold weighted
  rw [calculus_log_resolvent]
  have h := evolution_continuous_weight T hT hn hz (resolventCoordinate.realToRCLike ℂ)
    ((phase t).comp (⟨logarithmicCoordinates, logarithmicCoordinates.continuous⟩ : C(unitInterval,unitInterval))) (kernel_weight_phase t) x
  simpa only [calculus_real,boundedLogResolvent] using h

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
