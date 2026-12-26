module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.JetLaws
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

@[fun_prop]
lemma complex_re {f : E → ℂ} (hf : ContDiffAt ℝ 1 f x) :
    ContDiffAt ℝ 1 (fun y => (f y).re) x :=
  Complex.reCLM.contDiff.contDiffAt.comp x hf

@[fun_prop]
lemma complex_conj {f : E → ℂ} (hf : ContDiffAt ℝ 1 f x) :
    ContDiffAt ℝ 1 (fun y => conj (f y)) x :=
  Complex.conjCLE.contDiff.contDiffAt.comp x hf

@[fun_prop]
lemma complex_cast {f : E → ℝ} (hf : ContDiffAt ℝ 1 f x) :
    ContDiffAt ℝ 1 (fun y => (f y : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x hf

@[fun_prop]
lemma jet_contDiff {a b c d e f g h i j : E → ℂ}
    (ha : ContDiffAt ℝ 1 a x) (hb : ContDiffAt ℝ 1 b x) (hc : ContDiffAt ℝ 1 c x)
    (hd : ContDiffAt ℝ 1 d x) (he : ContDiffAt ℝ 1 e x) (hf : ContDiffAt ℝ 1 f x)
    (hg : ContDiffAt ℝ 1 g x) (hh : ContDiffAt ℝ 1 h x) (hi : ContDiffAt ℝ 1 i x)
    (hj : ContDiffAt ℝ 1 j x) :
    ContDiffAt ℝ 1
      (fun y => jet (a y) (b y) (c y) (d y) (e y) (f y) (g y) (h y) (i y) (j y)) x := by
  rw [contDiffAt_pi]
  intro k
  fin_cases k <;> simp [jet] <;> assumption

@[fun_prop]
lemma mul_contDiff {a b : E → Jet}
    (ha : ContDiffAt ℝ 1 a x) (hb : ContDiffAt ℝ 1 b x) :
    ContDiffAt ℝ 1 (fun y => mul (a y) (b y)) x := by
  unfold mul
  fun_prop

@[fun_prop]
lemma dagger_contDiff {a : E → Jet} (ha : ContDiffAt ℝ 1 a x) :
    ContDiffAt ℝ 1 (fun y => dagger (a y)) x := by
  rw [contDiffAt_pi]
  intro k
  unfold dagger
  fun_prop

@[fun_prop]
lemma recip_contDiff {a : E → Jet} (ha : ContDiffAt ℝ 1 a x)
    (h : a x 0 ≠ 0) : ContDiffAt ℝ 1 (fun y => recip (a y)) x := by
  unfold recip
  fun_prop (disch := assumption)

end

end TruthMines.Results.WilsonThinSlope
