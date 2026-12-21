module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicDensity
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicMeasure
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicGram
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The cyclic spectral theorem for a positive time transfer

The unitary takes scalar monomials to time translates and intertwines actual multiplication
on L² with the original operator. No separability of the ambient Hilbert space is required.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicSpectrum

open MeasureTheory

private abbrev timePower (ν : Measure unitInterval) [IsFiniteMeasure ν] (n : ℕ) : Lp ℂ 2 ν :=
  ContinuousMap.toLp 2 ν ℂ (complexTime ^ n)

private theorem timePower_ae (ν : Measure unitInterval) [IsFiniteMeasure ν] (n : ℕ) :
    timePower ν n =ᵐ[ν] fun t => (t.val : ℂ)^n :=
  ContinuousMap.coeFn_toLp (p := 2) ν (𝕜 := ℂ) (complexTime^n)

private theorem timeMultiplication_power (ν : Measure unitInterval) [IsFiniteMeasure ν] (n : ℕ) :
    timeMultiplication ν (timePower ν n) = timePower ν (n+1) := by
  apply Lp.ext
  filter_upwards [timeMultiplication_ae ν (timePower ν n), timePower_ae ν n,
    timePower_ae ν (n+1)] with t hm hp hsucc
  rw [hm, hp, hsucc, pow_succ']

private theorem inner_timePower (ν : Measure unitInterval) [IsFiniteMeasure ν] (i j : ℕ) :
    inner ℂ (timePower ν i) (timePower ν j) =
      ((∫ t, t.val ^ (i+j) ∂ν : ℝ) : ℂ) := by
  calc
    _ = ∫ t, ((t.val ^ (i+j) : ℝ) : ℂ) ∂ν := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [timePower_ae ν i, timePower_ae ν j] with t hi hj
      change inner ℂ ((timePower ν i) t) ((timePower ν j) t) = _
      rw [hi, hj]
      simp [pow_add, mul_comm]
    _ = _ := integral_ofReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem transfer_timePower_gram (T : H →L[ℂ] H) (hT : T.IsPositive)
    (hn : ‖T‖ ≤ 1) (x : H) (i j : ℕ) :
    inner ℂ ((T^i) x) ((T^j) x) =
      inner ℂ (timePower (vectorMeasure T hT hn x) i) (timePower (vectorMeasure T hT hn x) j) := by
  rw [inner_timePower, moment_vectorMeasure]
  calc
    _ = inner ℂ x ((T^(i+j)) x) := by
      rw [pow_add]
      exact (hT.isSelfAdjoint.pow i).isSymmetric x ((T^j) x)
    _ = _ := ((hT.isSelfAdjoint.pow (i+j)).isSymmetric.coe_re_inner_self_apply x).symm

/-- The full cyclic representation: monomials give all time translates, their closed span is
the whole target, and time multiplication intertwines the transfer on every L² vector. -/
theorem cyclic_time_model (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) (x : H) :
    HasCyclicTimeModel T x (vectorMeasure T hT hn x) := by
  let ν := vectorMeasure T hT hn x
  let u := timePower ν
  let v := fun n : ℕ => (T^n) x
  have hd : DenseRange (Finsupp.linearCombination ℂ u) := lp_timePowers_dense ν
  obtain ⟨U, hU⟩ := exists_gram_equivalence u v hd (transfer_timePower_gram T hT hn x)
  refine ⟨U, hU, ?_⟩
  let W : Lp ℂ 2 ν →L[ℂ] H :=
    (timeCyclicSubspace T x).subtypeL.comp U.toContinuousLinearEquiv.toContinuousLinearMap
  let M := timeMultiplication ν
  have hgen (n : ℕ) : (W.comp M) (u n) = (T.comp W) (u n) := by
    change (U (timeMultiplication ν (timePower ν n)) : H) = T (U (u n))
    rw [timeMultiplication_power, hU, hU]
    change (T^(n+1)) x = T ((T^n) x)
    rw [pow_succ']
    rfl
  have hlin (p : ℕ →₀ ℂ) :
      (W.comp M) (Finsupp.linearCombination ℂ u p) = (T.comp W) (Finsupp.linearCombination ℂ u p) := by
    change (W.comp M).toLinearMap _ = (T.comp W).toLinearMap _
    rw [Finsupp.apply_linearCombination, Finsupp.apply_linearCombination]
    exact congrArg (fun f : ℕ → H => Finsupp.linearCombination ℂ f p) (funext hgen)
  exact fun f => hd.induction_on f (isClosed_eq (W.comp M).continuous (T.comp W).continuous) hlin

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicSpectrum
