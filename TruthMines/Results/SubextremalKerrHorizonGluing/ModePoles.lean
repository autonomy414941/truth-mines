module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeInput
public import TruthMines.Results.SubextremalKerrHorizonGluing.PoleFactorization

/-! # Boundary conditions for regular helicity amplitudes -/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.ModeJet
open TruthMines.BlackHoleUniqueness Filter Set Topology


/-- A smooth pole quotient in spin zero or either helicity. -/
structure Datum where
  q : ℝ → ℂ
  smooth : Polar q

namespace Datum
variable (f g : Datum) (k : ℤ) (b : ℝ)

def spin (u v : ℤ) (z : ℝ) : ℂ :=
  ((1 - z : ℝ) : ℂ) ^ u.natAbs * ((1 + z : ℝ) : ℂ) ^ v.natAbs * f.q z

def scalar (z : ℝ) : ℂ :=
  ((1 - z ^ 2 : ℝ) : ℂ) ^ k.natAbs * f.q z

def c22 (z : ℝ) : ℂ := (cylKerrG22_1D b z : ℂ) * (f.spin (k+1) (k-1) z + g.spin (k-1) (k+1) z)
def c23 (z : ℝ) : ℂ := Complex.I * (cylKerrSdet b : ℂ) * (f.spin (k+1) (k-1) z - g.spin (k-1) (k+1) z)
def c33 (z : ℝ) : ℂ := -(cylKerrG33_1D b z : ℂ) * (f.spin (k+1) (k-1) z + g.spin (k-1) (k+1) z)

lemma spin_smooth (u v : ℤ) : Interior (f.spin u v) :=
  (((Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.sub contDiffOn_id)).pow
    u.natAbs).mul
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.add contDiffOn_id)).pow
      v.natAbs)).mul (f.smooth.mono Ioo_subset_Icc_self)

lemma scalar_smooth : Interior (f.scalar k) :=
  ((Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_const.sub (contDiffOn_id.pow 2))).pow k.natAbs).mul
    (f.smooth.mono Ioo_subset_Icc_self)

lemma c22_smooth : Interior (f.c22 g k b) := by
  have hr : ContDiffOn ℝ smoothOrder (cylKerrG22_1D b) (Ioo (-1 : ℝ) 1) := by
    unfold cylKerrG22_1D
    refine (contDiffOn_const.mul (contDiffOn_const.add
      (contDiffOn_const.mul (contDiffOn_id.pow 2)))).div
      (contDiffOn_const.mul (contDiffOn_const.sub (contDiffOn_id.pow 2))) ?_
    intro z hz
    have h : 0 < 1 - z^2 := by nlinarith [hz.1, hz.2]
    change (1 + b^2)^2 * (1 - z^2) ≠ 0
    positivity
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hr).mul
    ((f.spin_smooth (k+1) (k-1)).add (g.spin_smooth (k-1) (k+1)))

lemma c23_smooth : Interior (f.c23 g k b) :=
  contDiffOn_const.mul ((f.spin_smooth (k+1) (k-1)).sub (g.spin_smooth (k-1) (k+1)))

lemma c33_smooth : Interior (f.c33 g k b) := by
  have hr : ContDiffOn ℝ smoothOrder (cylKerrG33_1D b) (Ioo (-1 : ℝ) 1) := by
    unfold cylKerrG33_1D
    refine (contDiffOn_const.mul (contDiffOn_const.sub (contDiffOn_id.pow 2))).div
      (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.pow 2))) ?_
    intro z _
    change 1 + b^2 * z^2 ≠ 0
    positivity
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hr).neg.mul
    ((f.spin_smooth (k+1) (k-1)).add (g.spin_smooth (k-1) (k+1)))

def p := pWave b (2*k) (f.c22_smooth g k b) (f.c23_smooth g k b) (f.c33_smooth g k b)
def qSym := qWave b (2*k) (f.c22_smooth g k b) (f.c23_smooth g k b) (f.c33_smooth g k b)
def qScalar := ωWave b (2*k) (f.scalar_smooth k)

end Datum

end TruthMines.SubextremalKerrHorizonGluing.ModeJet
