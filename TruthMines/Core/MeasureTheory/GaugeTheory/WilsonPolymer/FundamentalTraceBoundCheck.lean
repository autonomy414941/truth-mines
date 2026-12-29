module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.FundamentalTraceEvaluate

/-! # Exact local trace bound checks

The fourth-power comparison avoids algebraic-number approximation.
The optional no-degree-six comparison is likewise an exact rational
inequality. The verifier uses the actual Haar integral evaluation;
a supplied claimed scalar is never accepted without checking it.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

/-- The literal counts of four-valent and six-valent vertices. -/
def traceFourCount {n : ℕ} (m : Fin n→Fin n→ℕ) : ℕ :=
  (univ.filter fun i => traceGraphValence m i=4).card

def traceSixCount {n : ℕ} (m : Fin n→Fin n→ℕ) : ℕ :=
  (univ.filter fun i => traceGraphValence m i=6).card

def checkLocalTraceBound {n : ℕ} (m : Fin n→Fin n→ℕ) (j : ℕ) : Bool :=
  if 2≤n ∧ (∀ i,m i i=0 ∧ (traceGraphValence m i=4 ∨ traceGraphValence m i=6)) then
    match matrixTraceEvaluate m with
    | none => false
    | some q =>
      let a := traceFourCount m
      let b := traceSixCount m
      let C := (2:ℚ)^(n-2)*q
      decide (0≤q ∧ C^4≤(5:ℚ)^(a+2*b+2*j) ∧
        (b=0 → C≤(363/250:ℚ)^(a+2*j)))
  else false

theorem checkLocalTraceBound_sound {n : ℕ} (m : Fin n→Fin n→ℕ) (j : ℕ)
    (h : checkLocalTraceBound m j=true) :
    0≤matrixTraceGraphMoment m ∧
    ((2:ℝ)^(n-2)*matrixTraceGraphMoment m)^4 ≤
      (5:ℝ)^(traceFourCount m+2*traceSixCount m+2*j) ∧
    (traceSixCount m=0 →
      (2:ℝ)^(n-2)*matrixTraceGraphMoment m≤(363/250:ℝ)^(traceFourCount m+2*j)) := by
  unfold checkLocalTraceBound at h
  split at h
  next =>
    split at h
    next => contradiction
    next q hq =>
      have hv := matrixTraceEvaluate_sound m q hq
      have hP : 0≤q ∧
          ((2:ℚ)^(n-2)*q)^4≤(5:ℚ)^(traceFourCount m+2*traceSixCount m+2*j) ∧
          (traceSixCount m=0 → (2:ℚ)^(n-2)*q≤(363/250:ℚ)^(traceFourCount m+2*j)) :=
        of_decide_eq_true h
      rw [hv]
      refine ⟨?_,?_,?_⟩
      · exact_mod_cast hP.1
      · exact_mod_cast hP.2.1
      · intro hz
        have hr := (Rat.cast_le (K:=ℝ)).mpr (hP.2.2 hz)
        push_cast at hr
        exact hr
  next => contradiction

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
