module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Rescale


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

@[fun_prop]
lemma coord_smooth {u : E → X} (hu : ContDiffAt ℝ 1 u x) (i : Axis) :
    ContDiffAt ℝ 1 (fun y => u y i) x :=
  (EuclideanSpace.proj i : X →L[ℝ] ℝ).contDiff.contDiffAt.comp x hu

@[fun_prop]
lemma phase_smooth {f : E → ℝ} (hf : ContDiffAt ℝ 1 f x) :
    ContDiffAt ℝ 1 (fun y => phase (f y)) x := by
  unfold phase
  fun_prop

@[fun_prop]
lemma radial_smooth {t : E → ℝ} {u : E → X} (ht : ContDiffAt ℝ 1 t x)
    (hu : ContDiffAt ℝ 1 u x) :
    ContDiffAt ℝ 1 (fun y => radial (t y) (u y)) x := by
  unfold radial
  fun_prop

@[fun_prop]
lemma spin_smooth {t : E → ℝ} {u : E → X} (ht : ContDiffAt ℝ 1 t x)
    (hu : ContDiffAt ℝ 1 u x) :
    ContDiffAt ℝ 1 (fun y => spin (t y) (u y)) x := by
  unfold spin
  fun_prop

@[fun_prop]
lemma line_smooth (i : Axis) {f a b : E → ℂ} (hf : ContDiffAt ℝ 1 f x)
    (ha : ContDiffAt ℝ 1 a x) (hb : ContDiffAt ℝ 1 b x) :
    ContDiffAt ℝ 1 (fun y => line i (f y) (a y) (b y)) x := by
  unfold line
  fin_cases i <;> simp <;> fun_prop

@[fun_prop]
lemma rayLap_smooth {s t : E → ℝ} {u : E → X} (hs : ContDiffAt ℝ 1 s x)
    (ht : ContDiffAt ℝ 1 t x) (hu : ContDiffAt ℝ 1 u x) :
    ContDiffAt ℝ 1 (fun y => rayLap (s y) (t y) (u y)) x := by
  unfold rayLap
  fun_prop

@[fun_prop]
lemma rayG_smooth {t : E → ℝ} {u : E → X} (ht : ContDiffAt ℝ 1 t x)
    (hu : ContDiffAt ℝ 1 u x) :
    ContDiffAt ℝ 1 (fun y => rayG (t y) (u y)) x := by
  rw [contDiffAt_pi]
  intro i
  unfold rayG
  fun_prop

@[fun_prop]
lemma magnetic_smooth {d : E → ℝ} {p : E → X} (hd : ContDiffAt ℝ 1 d x)
    (hp : ContDiffAt ℝ 1 p x) :
    ContDiffAt ℝ 1 (fun y => magnetic (d y) (p y)) x := by
  rw [contDiffAt_pi]
  intro i
  rw [contDiffAt_pi]
  intro j
  by_cases hij : i = j
  · subst j
    simp only [magnetic, vector, ite_true, add_sub_cancel_left]
    by_cases h0 : i = 0
    · simp only [h0, ite_true]
      fun_prop
    · by_cases h1 : i = 1
      · simp only [ite_eq_right h0, ite_eq_left h1]
        fun_prop
      · simp only [ite_eq_right h0, ite_eq_right h1]
        fun_prop
  · simp only [magnetic, vector, ite_eq_right hij, sub_zero]
    by_cases h : i = 0 ∧ j = 1
    · simp only [ite_eq_left h]
      fun_prop
    · by_cases h' : i = 1 ∧ j = 0
      · simp only [ite_eq_right h, ite_eq_left h']
        rw [contDiffAt_pi]
        intro k
        fun_prop
      · simp only [ite_eq_right h, ite_eq_right h']
        fun_prop

@[fun_prop]
lemma rayA_smooth {s t : E → ℝ} {u : E → X} (hs : ContDiffAt ℝ 1 s x)
    (ht : ContDiffAt ℝ 1 t x) (hu : ContDiffAt ℝ 1 u x) :
    ContDiffAt ℝ 1 (fun y => rayA (s y) (t y) (u y)) x := by
  rw [contDiffAt_pi]
  intro i
  rw [contDiffAt_pi]
  intro j
  by_cases h : i = j
  · simp only [rayA, ite_eq_left h]
    fun_prop
  · simp only [rayA, ite_eq_right h]
    fun_prop

end

end TruthMines.Results.WilsonThinSlope
