module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.TrigRegular


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

variable {E : Type*} [MeasurableSpace E]

@[fun_prop]
lemma jet_measurable {a b c d e f g h i j : E → ℂ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hd : Measurable d) (he : Measurable e) (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) (hi : Measurable i)
    (hj : Measurable j) :
    Measurable
      (fun y => jet (a y) (b y) (c y) (d y) (e y) (f y) (g y) (h y) (i y) (j y)) := by
  apply Measurable.of_eval
  intro k
  fin_cases k <;> simp [jet] <;> assumption

@[fun_prop]
lemma mul_measurable {a b : E → Jet}
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun y => mul (a y) (b y)) := by
  unfold mul
  fun_prop

@[fun_prop]
lemma dagger_measurable {a : E → Jet} (ha : Measurable a) :
    Measurable (fun y => dagger (a y)) := by
  apply Measurable.of_eval
  intro k
  unfold dagger
  fun_prop

@[fun_prop]
lemma recip_measurable {a : E → Jet} (ha : Measurable a) :
    Measurable (fun y => recip (a y)) := by
  unfold recip
  fun_prop

@[fun_prop]
lemma firstInv_measurable {a : E → Block} (ha : Measurable a) :
    Measurable (fun y => firstInv (a y)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  unfold firstInv
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    fun_prop
  · simp only [ite_eq_right hij]
    fun_prop

@[fun_prop]
lemma inv_measurable {a : E → Block} (ha : Measurable a) :
    Measurable (fun y => inv (a y)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  simp only [inv, div_eq_mul_inv]
  fun_prop

@[fun_prop]
lemma sandwich_measurable {a : E → Block} {w : E → Axis → Jet}
    (hw : Measurable w) (ha : Measurable a) :
    Measurable (fun y => sandwich (w y) (a y)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  unfold sandwich
  fun_prop

@[fun_prop]
lemma longitudinal_measurable {a : E → Block} {g : E → Axis → Jet}
    (hg : Measurable g) (ha : Measurable a) :
    Measurable (fun y => longitudinal (g y) (a y)) := by
  unfold longitudinal
  fun_prop

@[fun_prop]
lemma orbital_measurable {a : E → Jet} (ha : Measurable a) :
    Measurable (fun y => orbital (a y)) := by
  simp only [orbital, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  fun_prop

@[fun_prop]
lemma scalar_measurable {a : E → Jet} (ha : Measurable a) :
    Measurable (fun y => scalar (a y)) := by
  simp only [scalar, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  apply Complex.measurable_re.comp
  fun_prop

@[fun_prop]
lemma trace_measurable {a : E → Block} (ha : Measurable a) :
    Measurable (fun y => trace (a y)) := by
  simp only [trace, div_eq_mul_inv, mul_inv_rev]
  apply Measurable.sub
  · apply Finset.measurable_fun_sum
    intro i _
    apply Complex.measurable_re.comp
    fun_prop
  · apply Finset.measurable_fun_sum
    intro i _
    apply Finset.measurable_fun_sum
    intro j _
    apply Complex.measurable_re.comp
    fun_prop

@[fun_prop]
lemma correction_measurable {a : E → Block} {g : E → Axis → Jet}
    (hg : Measurable g) (ha : Measurable a) :
    Measurable (fun y => correction (g y) (a y)) := by
  unfold correction
  fun_prop

end

end TruthMines.Results.WilsonThinSlope
