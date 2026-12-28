module

public import TruthMines.Results.SubextremalKerrHorizonGluing.MomentAzimuth

/-!
# Invertibility at the second resonance
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


namespace Kerr
open Scalar


private lemma projections (e : Data) :
    (pPlus reducedP).val e = positive.fourth.val e ∧
      (pMinus reducedP).val e = negative.fourth.val e := by
  have a := yy_projection e
  have c := cross_projection e
  have d := phi_projection e
  simp only [pPlus, pMinus, diff, off, Linear.val_left, Linear.val_add, Linear.val_sub,
    Scalar.val_mul, Scalar.val_neg, Scalar.val_ofNat] at a c d ⊢
  have h4 : IsUnit (4 : A) := by
    apply unit_of_nonzero
    intro z
    rw [map_ofNat]
    norm_num
  constructor <;> apply h4.mul_right_inj.mp
  · linear_combination a + d + 2*c
  · linear_combination a + d - 2*c

theorem secondIdentities : SecondIdentities reducedP :=
  ⟨fun e => (projections e).1, fun e => (projections e).2⟩

theorem secondMomentUnique (b : ℝ) (hb : |b| < 1) : ModeJet.PUnique b hb :=
  reducedKernel secondIdentities b hb

/-- The full fourth-order shear response is invertible for every subextremal spin. -/
def secondMomentEquiv (b : ℝ) (hb : |b| < 1) (s : ℕ) :=
  ModeJet.pEquiv b hb (secondMomentUnique b hb) s


end Kerr

end TruthMines.SubextremalKerrHorizonGluing.Expansion
