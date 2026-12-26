module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.SmoothJets


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

def Regular (a : Block) : Prop := ∀ i, a i i 0 ≠ 0

@[fun_prop]
lemma firstInv_contDiff {a : E → Block} (ha : ContDiffAt ℝ 1 a x)
    (h : Regular (a x)) : ContDiffAt ℝ 1 (fun y => firstInv (a y)) x := by
  rw [contDiffAt_pi]
  intro i
  rw [contDiffAt_pi]
  intro j
  unfold firstInv
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    fun_prop (disch := apply h)
  · simp only [ite_eq_right hij]
    fun_prop (disch := apply h)

@[fun_prop]
lemma inv_contDiff {a : E → Block} (ha : ContDiffAt ℝ 1 a x)
    (h : Regular (a x)) : ContDiffAt ℝ 1 (fun y => inv (a y)) x := by
  rw [contDiffAt_pi]
  intro i
  rw [contDiffAt_pi]
  intro j
  simp only [inv, div_eq_mul_inv]
  fun_prop (disch := first | exact h | apply h)

@[fun_prop]
lemma sandwich_contDiff {a : E → Block} {w : E → Axis → Jet}
    (hw : ContDiffAt ℝ 1 w x) (ha : ContDiffAt ℝ 1 a x) :
    ContDiffAt ℝ 1 (fun y => sandwich (w y) (a y)) x := by
  rw [contDiffAt_pi]
  intro i
  rw [contDiffAt_pi]
  intro j
  unfold sandwich
  fun_prop

@[fun_prop]
lemma longitudinal_contDiff {a : E → Block} {g : E → Axis → Jet}
    (hg : ContDiffAt ℝ 1 g x) (ha : ContDiffAt ℝ 1 a x)
    (h : Regular (a x)) :
    ContDiffAt ℝ 1 (fun y => longitudinal (g y) (a y)) x := by
  unfold longitudinal
  fun_prop (disch := exact h)

@[fun_prop]
lemma orbital_contDiff {a : E → Jet} (ha : ContDiffAt ℝ 1 a x)
    (h : a x 0 ≠ 0) : ContDiffAt ℝ 1 (fun y => orbital (a y)) x := by
  simp only [orbital, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  fun_prop (disch := first | exact h | norm_num)

@[fun_prop]
lemma scalar_contDiff {a : E → Jet} (ha : ContDiffAt ℝ 1 a x)
    (h : a x 0 ≠ 0) : ContDiffAt ℝ 1 (fun y => scalar (a y)) x := by
  simp only [scalar, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  apply complex_re
  fun_prop (disch := first | exact h | norm_num)

@[fun_prop]
lemma trace_contDiff {a : E → Block} (ha : ContDiffAt ℝ 1 a x)
    (h : Regular (a x)) : ContDiffAt ℝ 1 (fun y => trace (a y)) x := by
  simp only [trace, div_eq_mul_inv, mul_inv_rev]
  apply ContDiffAt.sub
  · apply ContDiffAt.sum
    intro i _
    apply complex_re
    fun_prop (disch := apply h)
  · apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    apply complex_re
    fun_prop (disch := apply h)

@[fun_prop]
lemma correction_contDiff {a : E → Block} {g : E → Axis → Jet}
    (hg : ContDiffAt ℝ 1 g x) (ha : ContDiffAt ℝ 1 a x)
    (h : Regular (a x)) (h' : longitudinal (g x) (a x) 0 ≠ 0) :
    ContDiffAt ℝ 1 (fun y => correction (g y) (a y)) x := by
  unfold correction
  fun_prop (disch := assumption)

end

end TruthMines.Results.WilsonThinSlope
