/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicFrameTransportIdentity
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicFrameTorsionIdentity

/-!
# Differentiating the true radial frame equations

The commutation identity holds for literal coordinate vector
fields, including all derivative terms. Differentiating the radial
torsion and curvature equations along the generator produces
a closed linear system in the generator derivative of L and A,
and differentiation in the five scaled directions preserves
closure because their commutator with the radial derivative is
a bounded constant structure coefficient.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

theorem cylDirection_commutator {U:Set E} (hU:IsOpen U)
    {X Y:E→E}
    (hX:∀ i,ContDiffOn ℝ ∞ (fun z=>X z i) U)
    (hY:∀ i,ContDiffOn ℝ ∞ (fun z=>Y z i) U)
    {f:E→ℝ} (hf:ContDiffOn ℝ ∞ f U) {z:E} (hz:z∈U) :
    cylDirection X (cylDirection Y f) z-cylDirection Y (cylDirection X f) z=
      cylDirection (cylBracket X Y) f z := by
  have he (X Y:E→E) (hY:∀ i,ContDiffOn ℝ ∞ (fun z=>Y z i) U) :
      cylDirection X (cylDirection Y f) z=
        ∑ j:I,(cylDirection X (fun y=>Y y j) z*D j f z+
          Y z j*cylDirection X (D j f) z) := by
    change cylDirection X (fun y=>∑ j:I,Y y j*D j f y) z=_
    rw [cylDirection_sum hU (fun j=>(hY j).mul (D_smooth hU hf j)) hz]
    exact Finset.sum_congr rfl fun j _=>
      cylDirection_mul hU (hY j) (D_smooth hU hf j) hz
  rw [he X Y hY,he Y X hX]
  simp only [Finset.sum_add_distrib,cylDirection,cylBracket,sub_mul,Finset.sum_sub_distrib]
  have hsecond :
      (∑ j:I,Y z j*∑ i:I,X z i*D i (D j f) z)=
        ∑ i:I,X z i*∑ j:I,Y z j*D j (D i f) z := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by
      rw [D_commute hU hf hz i j]
      ring
  rw [hsecond]
  simp only [Finset.sum_mul]
  ring

lemma matrixDirection_commutator {U:Set E} (hU:IsOpen U) {X Y:E→E}
    (hX:∀ i,ContDiffOn ℝ ∞ (fun z=>X z i) U)
    (hY:∀ i,ContDiffOn ℝ ∞ (fun z=>Y z i) U)
    {F:MetricField} (hF:∀ i j,ContDiffOn ℝ ∞ (fun z=>F z i j) U)
    {z:E} (hz:z∈U) :
    matrixDirection X (matrixDirection Y F) z-matrixDirection Y (matrixDirection X F) z=
      matrixDirection (cylBracket X Y) F z := by
  ext i j
  exact cylDirection_commutator hU hX hY (hF i j) hz

/-- A constant generator coordinate differentiates a directional
derivative without coefficient error whenever the direction is
genuinely time independent. -/
lemma cylGenerator_commute {U:Set E} (hU:IsOpen U) {X:E→E}
    (hX:∀ i,ContDiffOn ℝ ∞ (fun z=>X z i) U)
    (hstat:∀ z∈U,∀ i:I,D 0 (fun y=>X y i) z=0)
    {f:E→ℝ} (hf:ContDiffOn ℝ ∞ f U) {z:E} (hz:z∈U) :
    D 0 (cylDirection X f) z=cylDirection X (D 0 f) z := by
  let V:E→E:=fun _=>e 0
  have hV(i:I):ContDiffOn ℝ ∞ (fun z=>V z i) U:=contDiffOn_const
  have hd (f:E→ℝ) : cylDirection V f z=D 0 f z := by
    unfold cylDirection V
    simp [e,Pi.single_apply]
  have hzbr:cylBracket V X z=0 := by
    funext i
    change cylDirection V (fun y=>X y i) z-cylDirection X (fun _=>e 0 i) z=0
    rw [hd,hstat z hz i]
    unfold cylDirection
    simp [D,Coordinate.partialAlong_const]
  have he:cylDirection V f=D 0 f := by
    funext y
    unfold cylDirection V
    simp [e,Pi.single_apply]
  have hzero:cylDirection (cylBracket V X) f z=0:=by
    unfold cylDirection
    simp [hzbr]
  -- The bracket is zero at the evaluation point; its derivatives
  -- do not occur in this first-order operator.
  exact sub_eq_zero.mp (by
    change D 0 (cylDirection X f) z-cylDirection X (D 0 f) z=0
    have hh:=cylDirection_commutator hU hV hX hf hz
    rw [hd,he,hzero] at hh
    exact hh)

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
