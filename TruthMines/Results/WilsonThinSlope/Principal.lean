module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.JetLaws


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

open Complex (I)

/-- Polarization in the two charged directions. -/
def pol (i j : Axis) : ℂ :=
  if i = 0 ∧ j = 1 then -4 * I else if i = 1 ∧ j = 0 then 4 * I else 0

def diag (i j : Axis) : ℂ := if i = j then 1 else 0
def spinSquare (i : Axis) : ℂ := if i = 0 ∨ i = 1 then 16 else 0

lemma pol_diag (i : Axis) : pol i i = 0 := by
  fin_cases i <;> simp [pol]

lemma pol_square (i j : Axis) :
    (∑ l, pol i l * pol l j) = spinSquare i * diag i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [pol, spinSquare, diag, Fin.sum_univ_four, show (4*I)*(4*I) = -16 by
      rw [mul_mul_mul_comm, Complex.I_mul_I]; norm_num]

def flatLap (x y : ℂ) := jet 1 (2*x) (2*y) 2 0 2 0 0 0 0

def flatA (x y : ℂ) : Block := fun i j =>
  let e := diag i j
  jet e (2*x*e) (2*y*e) (2*e) 0 (2*e) (pol i j) 0 0 0

def flatP (t x y : ℂ) : Block := fun i j =>
  let e := diag i j
  jet e (-(2*x*e)) (-(2*y*e)) ((8*x^2-2)*e) (8*x*y*e) ((8*y^2-2)*e)
    (-(pol i j)) (4*x*pol i j) (4*y*pol i j) (t*(spinSquare i + 8*(x^2+y^2)-4)*e)

lemma flatA_diag (x y : ℂ) (i : Axis) : flatA x y i i = flatLap x y := by
  simp [flatA, diag, pol_diag, flatLap]

lemma flatA_first (x y : ℂ) : firstInv (flatA x y) = flatP 0 x y := by
  funext i j k
  by_cases h : i = j
  · subst j
    fin_cases k <;> simp [firstInv, flatA, flatP, diag, pol_diag, jet, recip] <;> ring
  · fin_cases k <;> simp [firstInv, flatA, flatP, diag, pol_diag, h, jet, recip] <;> ring

lemma flatP_first (x y : ℂ) : firstInv (flatP 1 x y) = flatA x y := by
  funext i j k
  by_cases h : i = j
  · subst j
    fin_cases k <;> simp [firstInv, flatA, flatP, diag, pol_diag, jet, recip] <;> ring
  · fin_cases k <;> simp [firstInv, flatA, flatP, diag, pol_diag, h, jet, recip] <;> ring

lemma flatA_pair (x y : ℂ) (i l j : Axis) :
    mul (flatA x y i l) (flatP 0 x y l j) 9 =
      (4-8*(x^2+y^2))*diag i l*diag l j - pol i l * pol l j := by
  simp [flatA, flatP, mul, jet]
  ring

lemma flatP_pair (x y : ℂ) (i l j : Axis) :
    mul (flatP 1 x y i l) (flatA x y l j) 9 =
      spinSquare i * diag i l * diag l j - pol i l * pol l j := by
  simp [flatA, flatP, mul, jet]
  ring

lemma diag_sum (a : ℂ) (i j : Axis) :
    (∑ l, a * diag i l * diag l j) = a * diag i j := by
  simp [diag]

lemma flatA_inv (x y : ℂ) : inv (flatA x y) = flatP 1 x y := by
  funext i j
  simp only [inv, flatA_first, flatA_pair, Finset.sum_sub_distrib, pol_square, diag_sum]
  funext k
  fin_cases k <;> simp [flatA, flatP, jet, show diag i i = 1 by simp [diag]]
  ring

lemma flatP_inv (x y : ℂ) : inv (flatP 1 x y) = flatA x y := by
  funext i j
  simp only [inv, flatP_first, flatP_pair, Finset.sum_sub_distrib, pol_square, diag_sum,
    sub_self, zero_div, neg_zero]
  funext k
  fin_cases k <;> simp [jet]

end

end TruthMines.Results.WilsonThinSlope
