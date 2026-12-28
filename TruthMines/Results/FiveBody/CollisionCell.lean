module

public import TruthMines.Results.FiveBody.OuterMap
public import TruthMines.Results.FiveBody.Labels

/-!
# Phase volume near an isolated collision

Allow a second pair to have unbounded velocity. Its entire internal
energy window has finite volume. In the first pair a radius cutoff R
costs at most a constant times R², enough for a null estimate.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange

open Real
set_option synthInstance.maxSize 4096

def pairWindow (p : PairMass) (K R : ℝ) :=
  {z : PairPhase | ‖z.1‖ ≤ R ∧ ‖z.1‖*‖z.2‖ ≤ K ∧
    |‖z.2‖^2 / (2*p.μ) + (p.a*p.b)*newton z.1| ≤ K}

lemma measurable_pairWindow (p : PairMass) (K R : ℝ) : MeasurableSet (pairWindow p K R) := by
  simp only [pairWindow,ofPred_and,newton]
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    ((measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le (by fun_prop) measurable_const))

def windowFactor (p : PairMass) (K : ℝ) := 64*K*(4*p.μ*K)*π

theorem pairWindow_volume (p : PairMass) {K R : ℝ} (hk : 0 ≤ K) (hr : 0 < R) :
    volume (pairWindow p K R) ≤ ENNReal.ofReal (windowFactor p K * R^2) := by
  have hp := p.μ_pos
  refine binary_volume (H := 4*p.μ*K) (by positivity) hr hk _ (measurable_pairWindow p K R)
    (fun x => 2*p.μ*(-K-p.a*p.b*newton x)) ?_
  rintro x z ⟨hx,hz,he⟩
  have hu := abs_le.mp he
  dsimp only at hx hz hu
  refine ⟨hx,hz,?_,?_⟩
  · have hh := (le_div_iff₀' (by positivity : 0 < 2*p.μ)).mp
      (sub_le_iff_le_add.mpr hu.1)
    exact hh
  · have hh := (div_le_iff₀' (by positivity : 0 < 2*p.μ)).mp (le_sub_iff_add_le.mpr hu.2)
    linarith only [hh]

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} (hm : ∀ i, 0 < m i) (e : Fin 5 ≃ ι)

def paired := (pack e).trans (twoBinaries (labelMasses m hm e))

def twinWindow (K R : ℝ) : Set (FullPhase ι) :=
  let w := labelMasses m hm e
  paired hm e ⁻¹' (Metric.closedBall (0 : Centers) K ×ˢ
    (pairWindow w.outer K K ×ˢ pairWindow w.pair K R))

lemma measurable_twinWindow (K R : ℝ) : MeasurableSet (twinWindow hm e K R) :=
  (measurableSet_closedBall.prod ((measurable_pairWindow _ K K).prod
    (measurable_pairWindow _ K R))).preimage (paired hm e).toContinuousLinearEquiv.continuous.measurable

scoped instance centersHaar : Measure.IsAddHaarMeasure (volume : Measure Centers) := by
  change Measure.IsAddHaarMeasure (Measure.pi (fun _ : Fin 3 => (volume : Measure PairPhase)))
  infer_instance

theorem twin_bound {K : ℝ} (hk : 0 < K) :
    ∃ c : ENNReal, c ≠ ⊤ ∧ ∀ R : ℝ, 0 < R →
      volume (twinWindow hm e K R) ≤ c * ENNReal.ofReal (R^2) := by
  let w := labelMasses m hm e
  let j := paired hm e
  let c : ENNReal := (Measure.addHaarScalarFactor (volume.map j) volume : NNReal)
  have hc : c ≠ ⊤ := ENNReal.coe_ne_top
  let D := Metric.closedBall (0 : Centers) K
  have hd : volume D ≠ ⊤ := measure_closedBall_lt_top.ne
  refine ⟨c * (volume D * (ENNReal.ofReal (windowFactor w.outer K * K^2) *
    ENNReal.ofReal (windowFactor w.pair K))),by finiteness,?_⟩
  intro R hR
  let s := D ×ˢ (pairWindow w.outer K K ×ˢ pairWindow w.pair K R)
  have hs : MeasurableSet s := measurableSet_closedBall.prod
    ((measurable_pairWindow _ K K).prod (measurable_pairWindow _ K R))
  change volume (j ⁻¹' s) ≤ _
  have hj : Measurable j := j.toContinuousLinearEquiv.continuous.measurable
  rw [← Measure.map_apply hj hs,
    Measure.isAddLeftInvariant_eq_smul (volume.map j) volume,Measure.smul_apply,
    ENNReal.smul_def,smul_eq_mul]
  change c * volume s ≤ _
  unfold s
  rw [Measure.volume_eq_prod,Measure.prod_prod,Measure.volume_eq_prod (α := PairPhase),
    Measure.prod_prod,mul_assoc,mul_assoc (volume D),mul_assoc (ENNReal.ofReal _)]
  apply mul_le_mul_right _ c
  apply mul_le_mul_right _ (volume D)
  refine mul_le_mul' (pairWindow_volume w.outer hk.le hk) ?_
  have hp := w.pair.μ_pos
  rw [← ENNReal.ofReal_mul (by unfold windowFactor; positivity)]
  exact pairWindow_volume _ hk.le hR

end PhaseChange
end TruthMines.FiveBody
