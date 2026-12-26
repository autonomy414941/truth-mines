module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.JetAlgebra
public import TruthMines.Results.WilsonThinSlope.FlatTrace
public import TruthMines.Results.WilsonThinSlope.Shell


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

open Complex (I)

def flatG (u : X) (i : Axis) : Jet := line i (-I * u i) (-I) 0

lemma flatG_product (u : X) (i : Axis) :
    mul (dagger (flatG u i)) (flatG u i) = line i ((u i : ℂ)^2) (2*u i) 2 := by
  funext k
  fin_cases i <;> fin_cases k <;> simp [mul, jet, flatG, dagger, line] <;>
    ring_nf <;> norm_num [Complex.I_sq]

lemma flatGram {u : X} (hu : ‖u‖ = 1) :
    (∑ i, mul (dagger (flatG u i)) (flatG u i)) = flatLap (u 0) (u 1) := by
  have h0 : (u 0 : ℂ)^2 + (u 1 : ℂ)^2 + (u 2 : ℂ)^2 + (u 3 : ℂ)^2 = 1 := by
    have h := norm_sq_four u
    rw [hu, one_pow] at h
    exact_mod_cast h.symm
  simp only [flatG_product, Fin.sum_univ_four]
  funext k
  fin_cases k <;> simp [line, jet, flatLap, h0]

set_option maxHeartbeats 1800000 in
lemma flatWard (u : X) (j : Axis) :
    (∑ i, mul (dagger (flatG u i)) (flatA (u 0) (u 1) i j)) =
      mul (flatLap (u 0) (u 1)) (dagger (flatG u j)) := by
  funext k
  fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_four, mul, jet, flatG, flatA, diag, pol, flatLap, dagger, line] <;>
    ring_nf

lemma flatD {u : X} (hu : ‖u‖ = 1) :
    longitudinal (flatG u) (flatP 1 (u 0) (u 1)) =
      mul (flatLap (u 0) (u 1)) (flatLap (u 0) (u 1)) := by
  rw [longitudinal, flatP_inv, Finset.sum_comm]
  simp only [← mul_sum_left, flatWard]
  simp only [mul_assoc_jet, ← mul_sum_right, flatGram hu]

lemma flatEye {u : X} (hu : ‖u‖ = 1) :
    longitudinal (flatG u) eye = flatLap (u 0) (u 1) := by
  rw [longitudinal, eye_inv, ← flatGram hu]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [eye, ite_true, mul_one_right]
  · intro j _ h
    simp [eye, h.symm, mul_zero_right, mul_zero_left]
  · simp

end

end TruthMines.Results.WilsonThinSlope
