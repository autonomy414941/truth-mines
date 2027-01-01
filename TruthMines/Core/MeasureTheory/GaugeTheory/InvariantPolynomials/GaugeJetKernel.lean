module

public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.ConnectionFirstJet
public import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Module

/-! # Identity-valued second gauge jets

The degree-two BCH formula gives the genuine group law in logarithmic
Taylor coordinates. The inhomogeneous transformation of the first jet
is a group action. Its value at a single connection jet determines
the gauge jet uniquely.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

variable {I L : Type*} [LieRing L] [LieAlgebra ℝ L]

namespace IdentityGaugeSecondJet

/-- Identity logarithmic two-jet. -/
def identity : IdentityGaugeSecondJet I L where
  first _ := 0
  second _ _ := 0
  symmetric _ _ := rfl

instance : Group (IdentityGaugeSecondJet I L) where
  one := identity
  mul := gaugeSecondJetCompose
  inv := gaugeSecondJetInverse
  mul_assoc w v u := by
    change gaugeSecondJetCompose (gaugeSecondJetCompose w v) u =
      gaugeSecondJetCompose w (gaugeSecondJetCompose v u)
    apply IdentityGaugeSecondJet.ext
    · funext i
      simp only [gaugeSecondJetCompose]
      abel
    · funext i j
      simp only [gaugeSecondJetCompose,add_lie,lie_add]
      module
  one_mul u := by
    change gaugeSecondJetCompose identity u = u
    apply IdentityGaugeSecondJet.ext
    · funext i
      simp [gaugeSecondJetCompose,identity]
    · funext i j
      simp [gaugeSecondJetCompose,identity]
  mul_one u := by
    change gaugeSecondJetCompose u identity = u
    apply IdentityGaugeSecondJet.ext
    · funext i
      simp [gaugeSecondJetCompose,identity]
    · funext i j
      simp [gaugeSecondJetCompose,identity]
  inv_mul_cancel u := by
    change gaugeSecondJetCompose (gaugeSecondJetInverse u) u = identity
    apply IdentityGaugeSecondJet.ext
    · funext i
      simp [gaugeSecondJetCompose,gaugeSecondJetInverse,identity]
    · funext i j
      simp [gaugeSecondJetCompose,gaugeSecondJetInverse,identity,neg_lie,lie_neg]

@[simp] theorem one_first (i : I) : (1 : IdentityGaugeSecondJet I L).first i = 0 := rfl
@[simp] theorem one_second (i j : I) : (1 : IdentityGaugeSecondJet I L).second i j = 0 := rfl

@[simp] theorem mul_first (v u : IdentityGaugeSecondJet I L) (i : I) :
    (v * u).first i = u.first i + v.first i := rfl

@[simp] theorem mul_second (v u : IdentityGaugeSecondJet I L) (i j : I) :
    (v * u).second i j = u.second i j + v.second i j +
      (1 / 2 : ℝ) • (⁅v.first i,u.first j⁆ - ⁅u.first i,v.first j⁆) := rfl

theorem gaugeFirstJetAct_one (J : ConnectionFirstJet I L) :
    gaugeFirstJetAct 1 J = J := by
  apply ConnectionFirstJet.ext
  · funext i
    simp [gaugeFirstJetAct]
  · funext i j
    simp [gaugeFirstJetAct]

instance : MulAction (IdentityGaugeSecondJet I L) (ConnectionFirstJet I L) where
  smul := gaugeFirstJetAct
  one_smul := gaugeFirstJetAct_one
  mul_smul := gaugeFirstJetAct_compose

/-- The action is faithful even when evaluated on any one fixed jet. -/
theorem gaugeFirstJetAct_injective (J : ConnectionFirstJet I L) :
    Function.Injective (fun u : IdentityGaugeSecondJet I L => gaugeFirstJetAct u J) := by
  intro u v h
  have hfirst (i : I) : u.first i = v.first i := by
    have hi := congrArg (fun K : ConnectionFirstJet I L => K.A i) h
    exact sub_right_injective hi
  apply IdentityGaugeSecondJet.ext
  · exact funext hfirst
  · funext i j
    have hij := congrArg (fun K : ConnectionFirstJet I L => K.D i j) h
    change J.D i j + ⁅u.first i,J.A j⁆ - (1/2 : ℝ) • ⁅u.first i,u.first j⁆ -
        u.second i j =
      J.D i j + ⁅v.first i,J.A j⁆ - (1/2 : ℝ) • ⁅v.first i,v.first j⁆ -
        v.second i j at hij
    rw [hfirst i,hfirst j] at hij
    exact sub_right_injective hij

end IdentityGaugeSecondJet

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials
