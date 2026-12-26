module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.JetLaws


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

lemma mul_add_left (a b c : Jet) : mul (a+b) c = mul a c + mul b c := by
  funext k
  fin_cases k <;> simp [mul, jet] <;> ring

lemma mul_add_right (a b c : Jet) : mul a (b+c) = mul a b + mul a c := by
  funext k
  fin_cases k <;> simp [mul, jet] <;> ring

lemma mul_sum_left (a : Axis → Jet) (b : Jet) :
    mul (∑ i, a i) b = ∑ i, mul (a i) b := by
  simp only [Fin.sum_univ_four, mul_add_left]

lemma mul_sum_right (a : Jet) (b : Axis → Jet) :
    mul a (∑ i, b i) = ∑ i, mul a (b i) := by
  simp only [Fin.sum_univ_four, mul_add_right]

set_option maxHeartbeats 1400000 in
lemma mul_assoc_jet (a b c : Jet) : mul (mul a b) c = mul a (mul b c) := by
  funext k
  fin_cases k <;> simp [mul, jet] <;> ring_nf
  simp only [Complex.I_sq]
  ring

end

end TruthMines.Results.WilsonThinSlope
