module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickPoissonKernel
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickSemigroup

/-! # The Poisson representation for the supported positive-transfer evolution

The integral is taken on each vector in the original Hilbert space. Finite Bernstein
operators are contractions, so two applications of dominated convergence give the
operator action on every vector, including its component in the kernel. -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.Poisson

open _root_.MeasureTheory ProbabilityTheory Set FourierTransform
open scoped FourierTransform NNReal ENNReal
open TemporalSpectrum
open ComplexTime CyclicSpectrum StoneEvolution _root_.MeasureTheory Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1)

/-- Complex transfer time with nonnegative damping supplied separately from real time. -/
def timePoint (a t : ℝ) : ℂ := (a:ℂ)+(t:ℂ)*Complex.I
@[simp] theorem timePoint_re (a t : ℝ) : (timePoint a t).re = a := by simp [timePoint]

theorem kernel_continuous_time (a : ℝ) (s : unitInterval) :
    Continuous (fun u : ℝ => kernel (timePoint a u) s) := by
  by_cases h : (s:ℝ)=0
  · simp [kernel,h,continuous_const]
  · simp only [kernel,ite_eq_right h]
    unfold timePoint
    fun_prop

theorem finite_at (m : ℕ) (z : ℂ) (hz : 0<z.re) (x : H) :
    finiteEvolution T hT hn m z hz x =
    ∑ k : Fin (m+1), kernel z (bernstein.z k) • nodeOperator T hT hn m k x := by
  rw [finite_expansion]
  simp

theorem finite_continuous_time (m : ℕ) (d : ℝ) (hd : 0<d) (x : H) :
    Continuous (fun u : ℝ => finiteEvolution T hT hn m (timePoint d u) (by simpa using hd) x) := by
  simp_rw [finite_at]
  exact continuous_finsetSum _ fun i _ => (kernel_continuous_time d _).smul continuous_const

theorem finite_average (m : ℕ) (d : ℝ) (hd : 0<d) (a : ℝ≥0) (t : ℝ) (x : H) :
    (∫ u : ℝ, finiteEvolution T hT hn m (timePoint d u) (by simpa using hd) x ∂(cauchyMeasure t a)) =
    finiteEvolution T hT hn m (timePoint ((a:ℝ)+d) t) (by simpa using add_pos_of_nonneg_of_pos a.property hd) x := by
  simp_rw [finite_at]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_smul_const]
    exact congrArg (fun c : ℂ => c • nodeOperator T hT hn m k x) (node_average _ _ _ _)
  · intro k _
    let v := nodeOperator T hT hn m k x
    apply Integrable.of_bound ((kernel_continuous_time d _).smul (continuous_const (y:=v))).aestronglyMeasurable ‖v‖
    filter_upwards [] with u
    change ‖kernel (timePoint d u) (bernstein.z k) • v‖ ≤ ‖v‖
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg v) (norm_kernel_le_one (show 0≤(timePoint d u).re by simpa using hd.le) _)

theorem interior_average (d : ℝ) (hd : 0<d) (a : ℝ≥0) (t : ℝ) (x : H) :
    (∫ u : ℝ, evolution T hT hn (timePoint d u) x ∂(cauchyMeasure t a)) =
      evolution T hT hn (timePoint ((a:ℝ)+d) t) x := by
  let E := fun m (u : ℝ) => finiteEvolution T hT hn m (timePoint d u) (by simpa using hd) x
  have bound (m : ℕ) (u : ℝ) : ‖E m u‖ ≤ ‖x‖ :=
    ((finiteEvolution T hT hn m _ _).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x)
      (finiteEvolution_contracts T hT hn m _ _))
  have hlim (u : ℝ) : Tendsto (fun m => E m u) atTop (𝓝 (evolution T hT hn (timePoint d u) x)) :=
    (ContinuousLinearMap.apply ℂ H x).continuous.continuousAt.tendsto.comp
      (finiteEvolution_converges T hT hn (timePoint d u) (by simpa using hd))
  have h := tendsto_integral_of_dominated_convergence (μ:=cauchyMeasure t a) (fun _ : ℝ => ‖x‖)
    (fun m => (finite_continuous_time T hT hn m d hd x).aestronglyMeasurable) (integrable_const _)
    (fun m => Eventually.of_forall (bound m)) (Eventually.of_forall hlim)
  have rhs := (ContinuousLinearMap.apply ℂ H x).continuous.continuousAt.tendsto.comp
    (finiteEvolution_converges T hT hn (timePoint ((a:ℝ)+d) t) (by simpa using add_pos_of_nonneg_of_pos a.property hd))
  apply tendsto_nhds_unique h
  exact rhs.congr' (Eventually.of_forall fun m => (finite_average T hT hn m d hd a t x).symm)

private theorem orbit_time_continuous (d : ℝ) (hd : 0≤d) (x : H) :
    Continuous (fun u : ℝ => evolution T hT hn (timePoint d u) x) :=
  (evolution_strong T hT hn x).comp_continuous (by unfold timePoint; fun_prop)
    (fun u => show 0≤(timePoint d u).re by simpa using hd)

private theorem orbit_approx_right (a : ℝ) (ha : 0≤a) (t : ℝ) (x : H) :
    Tendsto (fun k : ℕ => evolution T hT hn (timePoint (a+1/((k:ℝ)+1)) t) x) atTop
      (𝓝 (evolution T hT hn (timePoint a t) x)) := by
  apply ((evolution_strong T hT hn x) _ (show 0 ≤ (timePoint a t).re by simpa using ha)).tendsto.comp
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have d := (tendsto_const_nhds (x:=a)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    have hc : Continuous (fun u : ℝ => timePoint u t) := by unfold timePoint; fun_prop
    simpa only [Function.comp_def,add_zero] using hc.continuousAt.tendsto.comp d
  · apply Eventually.of_forall
    intro k
    change 0 ≤ (timePoint (a+1/((k:ℝ)+1)) t).re
    rw [timePoint_re]
    positivity

/-- A strong-vector Poisson integral, not an operator-norm Bochner integral. -/
private theorem strong_poisson_integral (a : ℝ≥0) (t : ℝ) (x : H) :
    (∫ u : ℝ, evolution T hT hn (timePoint 0 u) x ∂(cauchyMeasure t a)) =
      evolution T hT hn (timePoint a t) x := by
  let d := fun k : ℕ => 1/((k:ℝ)+1)
  have hd (k : ℕ) : 0<d k := by dsimp [d]; positivity
  have hbc (u : ℝ) : Tendsto (fun k => evolution T hT hn (timePoint (d k) u) x) atTop
      (𝓝 (evolution T hT hn (timePoint 0 u) x)) := by
    simpa only [zero_add,d] using orbit_approx_right T hT hn 0 le_rfl u x
  have hb (k : ℕ) (u : ℝ) : ‖evolution T hT hn (timePoint (d k) u) x‖ ≤ ‖x‖ :=
    ((evolution T hT hn _).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x)
      (evolution_contracts T hT hn (show 0≤(timePoint (d k) u).re by simpa using (hd k).le)))
  have h := tendsto_integral_of_dominated_convergence (μ:=cauchyMeasure t a) (fun _ : ℝ => ‖x‖)
    (fun k => (orbit_time_continuous T hT hn (d k) (hd k).le x).aestronglyMeasurable)
    (integrable_const _) (fun k => Eventually.of_forall (hb k)) (Eventually.of_forall hbc)
  apply tendsto_nhds_unique h
  exact (orbit_approx_right T hT hn (a:ℝ) a.property t x).congr'
    (Eventually.of_forall fun k => (interior_average T hT hn (d k) (hd k) a t x).symm)

/-- Strong Poisson recovery of the supported transfer at every complex time.
The integrability is part of the result, even when the transfer has a zero eigenspace. -/
theorem strong_poisson (a : ℝ≥0) (t : ℝ) (x : H) :
    Integrable (fun u : ℝ => evolution T hT hn (timePoint 0 u) x) (cauchyMeasure t a) ∧
    (∫ u : ℝ, evolution T hT hn (timePoint 0 u) x ∂(cauchyMeasure t a)) =
      evolution T hT hn (timePoint a t) x := by
  refine ⟨Integrable.of_bound (orbit_time_continuous T hT hn 0 le_rfl x).aestronglyMeasurable ‖x‖ ?_,
    strong_poisson_integral T hT hn a t x⟩
  filter_upwards [] with u
  exact ((evolution T hT hn _).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x)
    (evolution_contracts T hT hn (show 0≤(timePoint 0 u).re by simp)))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.Poisson
