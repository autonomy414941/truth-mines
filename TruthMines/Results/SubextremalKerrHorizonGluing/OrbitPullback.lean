module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KillingOrbit

/-!
# Detecting tensor weights by change of angular frame
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


private lemma cancel_vec {a b c d x y u v s : ℝ} (hd : a*d - b*c ≠ 0)
    (h₁ : a*x + b*y = s * (a*u + b*v)) (h₂ : c*x + d*y = s * (c*u + d*v)) :
    x = s*u ∧ y = s*v := by
  constructor <;> apply mul_left_cancel₀ hd
  · linear_combination d*h₁ - b*h₂
  · linear_combination a*h₂ - c*h₁

private lemma cancel_sym {a b c d x y z u v w s : ℝ} (hd : a*d - b*c ≠ 0)
    (h₁ : a^2*x + 2*a*c*y + c^2*z = s * (a^2*u + 2*a*c*v + c^2*w))
    (h₂ : a*b*x + (a*d + b*c)*y + c*d*z = s * (a*b*u + (a*d + b*c)*v + c*d*w))
    (h₃ : b^2*x + 2*b*d*y + d^2*z = s * (b^2*u + 2*b*d*v + d^2*w)) :
    x = s*u ∧ y = s*v ∧ z = s*w := by
  refine ⟨?_,?_,?_⟩ <;> apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  · linear_combination d^2*h₁ - 2*c*d*h₂ + c^2*h₃
  · linear_combination -b*d*h₁ + (a*d+b*c)*h₂ - a*c*h₃
  · linear_combination b^2*h₁ - 2*a*b*h₂ + a^2*h₃

private lemma dets (c : Bool) {w : Vec4} (hw : w ∈ cylSlab4 c) :
    cylJac22 c w * cylJac33 c w - cylJac23 c w * cylJac32 c w ≠ 0 ∧
    cylInvJac22 c w * cylInvJac33 c w - cylInvJac23 c w * cylInvJac32 c w ≠ 0 := by
  obtain ⟨a,b,_,d⟩ := cylJac_inv_identities c (cylSlab4_sub_band c hw)
  have h : (cylJac22 c w * cylJac33 c w - cylJac23 c w * cylJac32 c w) *
      (cylInvJac22 c w * cylInvJac33 c w - cylInvJac23 c w * cylInvJac32 c w) = 1 := by
    linear_combination (cylJac32 c w * cylInvJac23 c w + cylJac33 c w * cylInvJac33 c w)*a +
      d - (cylJac32 c w * cylInvJac22 c w + cylJac33 c w * cylInvJac32 c w)*b
  exact ⟨left_ne_zero_of_mul_eq_one h,right_ne_zero_of_mul_eq_one h⟩

variable {κ t s : ℝ} {w : Vec4} {c : Bool} {X Y Z : Vec4 → ℝ}

lemma scale_vector (hw : w ∈ cylSlab4 c)
    (a : cylPullVec2 c X Y (boost κ t w) = s * cylPullVec2 c X Y w)
    (b : cylPullVec3 c X Y (boost κ t w) = s * cylPullVec3 c X Y w) :
    X (cylToStereo4 c (boost κ t w)) = s * X (cylToStereo4 c w) ∧
    Y (cylToStereo4 c (boost κ t w)) = s * Y (cylToStereo4 c w) := by
  apply cancel_vec (dets c hw).2
  · simpa only [cylPullVec2,cylInvJac22,cylInvJac23,boost_apply,mkVec4_two,mkVec4_three] using a
  · simpa only [cylPullVec3,cylInvJac32,cylInvJac33,boost_apply,mkVec4_two,mkVec4_three] using b

lemma scale_symmetric (hw : w ∈ cylSlab4 c)
    (a : cylPullSym22 c X Y Z (boost κ t w) = s * cylPullSym22 c X Y Z w)
    (b : cylPullSym23 c X Y Z (boost κ t w) = s * cylPullSym23 c X Y Z w)
    (d : cylPullSym33 c X Y Z (boost κ t w) = s * cylPullSym33 c X Y Z w) :
    X (cylToStereo4 c (boost κ t w)) = s * X (cylToStereo4 c w) ∧
    Y (cylToStereo4 c (boost κ t w)) = s * Y (cylToStereo4 c w) ∧
    Z (cylToStereo4 c (boost κ t w)) = s * Z (cylToStereo4 c w) := by
  apply cancel_sym (dets c hw).1
  · simpa only [cylPullSym22,cylJac22,cylJac32,boost_apply,mkVec4_two,mkVec4_three] using a
  · simpa only [cylPullSym23,cylJac22,cylJac32,cylJac23,cylJac33,
      boost_apply,mkVec4_two,mkVec4_three] using b
  · simpa only [cylPullSym33,cylJac23,cylJac33,boost_apply,mkVec4_two,mkVec4_three] using d


end TruthMines.SubextremalKerrHorizonGluing.Pulse
