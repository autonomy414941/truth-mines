module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.MeasurableJets


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

variable {E : Type*} [MeasurableSpace E]

@[fun_prop]
lemma line_measurable (i : Axis) {f a b : E → ℂ} (hf : Measurable f)
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun y => line i (f y) (a y) (b y)) := by
  unfold line
  fin_cases i <;> simp <;> fun_prop

@[fun_prop]
lemma phase_measurable {f : E → ℝ} (hf : Measurable f) :
    Measurable (fun y => phase (f y)) := by
  unfold phase
  fun_prop

@[fun_prop]
lemma lap_measurable {d : E → ℝ} {p : E → X} (hd : Measurable d) (hp : Measurable p) :
    Measurable (fun y => lap (d y) (p y)) := by
  unfold lap
  fun_prop

@[fun_prop]
lemma vector_measurable {d : E → ℝ} {p : E → X} (hd : Measurable d) (hp : Measurable p) :
    Measurable (fun y => vector (d y) (p y)) := by
  have hc : Continuous (fun y : ℝ × X => magnetic y.1 y.2) := by
    rw [continuous_iff_continuousAt]
    exact fun x => (show ContDiffAt ℝ 1 (fun y : ℝ × X => magnetic y.1 y.2) x
      by fun_prop).continuousAt
  have hm : Measurable (fun y => magnetic (d y) (p y)) :=
    by simpa only [Function.comp_def] using hc.measurable.comp (hd.prodMk hp)
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have h : Measurable (fun y => magnetic (d y) (p y) i j) := by fun_prop
  by_cases hij : i = j
  · have he : (fun y => vector (d y) (p y) i j) =
        fun y => magnetic (d y) (p y) i j + lap (d y) (p y) := by
      funext y
      simp [magnetic, hij]
    rw [he]
    exact h.add (lap_measurable hd hp)
  · simpa [magnetic, hij] using h

@[fun_prop]
lemma wire_measurable (n : ℕ) {d : E → ℝ} {p : E → X}
    (hd : Measurable d) (hp : Measurable p) :
    Measurable (fun y => wire n (d y) (p y)) := by
  apply Measurable.of_eval
  intro i
  unfold wire
  fun_prop

@[fun_prop]
lemma grad_measurable {d : E → ℝ} {p : E → X} (hd : Measurable d) (hp : Measurable p) :
    Measurable (fun y => grad (d y) (p y)) := by
  apply Measurable.of_eval
  intro i
  unfold grad
  fun_prop

lemma fine_continuous (n : ℕ) (h : Lattice) : Continuous (fun k => fine n k h) := by
  unfold fine
  fun_prop

lemma propagator_measurable (n : ℕ) : Measurable (propagator n) := by
  unfold propagator
  apply Finset.measurable_fun_sum
  intro h _
  have := (fine_continuous n h).measurable
  fun_prop

lemma bulk_meas : Measurable bulk := by
  unfold bulk
  fun_prop

lemma constraint_meas (n : ℕ) : Measurable (constraint n) := by
  have := propagator_measurable n
  unfold constraint
  fun_prop

lemma hom_meas (u v : ℝ) : Measurable (hom u v) := by
  unfold hom frac
  fun_prop

lemma remainder_meas (n : ℕ) : Measurable (remainder n) := by
  exact ((bulk_meas.add (constraint_meas n)).sub
    ((hom_meas _ _).indicator (ann_meas _ _))).indicator zone_meas

end

end TruthMines.Results.WilsonThinSlope
