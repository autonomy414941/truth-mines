/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.HorizonLatitudeRigidity.Statement
import TruthMines.Results.HorizonLatitudeRigidity.Split
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Set
open scoped ContDiff
namespace TruthMines.Results.HorizonLatitudeRigidity

set_option maxHeartbeats 1200000 in
private theorem square_completion (F E B e b j J k t : ℝ) (ht : 0 < t)
    (hc : k^2 + t^2 = 1)
    (hs : (1-k)*((F+(E+e)^2+(B+b)^2)^2+4*(j+J-(e*B-b*E))^2) +
      (1+k)*((F+(E-e)^2+(B-b)^2)^2+4*(j-J-(e*B-b*E))^2) ≤ 8*F*t) :
    let q := e ^ 2 + b ^ 2
    let H := 1 + t * q
    let X := F + (E - k * e) ^ 2 + (B - k * b) ^ 2 + t ^ 2 * q
    let I := e * B - b * E
    H * ((X - 2 * t) ^ 2 + 4 * (J - k * (j - I)) ^ 2) +
      4 * t * ((H * E - k * e + t * j * b) ^ 2 +
        (H * B - k * b - t * j * e) ^ 2) ≤
      4 * t ^ 2 * (1 - j ^ 2 - q ^ 2) := by
  intro q H X I
  have hX : X = F + E^2 + B^2 + q - 2*k*(E*e+B*b) := by
    unfold X q
    linear_combination (e^2+b^2) * hc
  rw [hX]
  have hp : 0 ≤ H/2 := by unfold H q; positivity
  have hh := mul_le_mul_of_nonneg_left hs hp
  have ha := congrArg (fun r => 4 * (H * (q*(B^2+E^2) - 2*j*I + j^2) + t*q) * r) hc
  dsimp only [H,q,I] at ha hh ⊢
  linear_combination hh + ha

public theorem latitude_rigidity : Claim.latitude_rigidity := by
  intro m h x hx
  have h1 : 0 < 1+x^2 := by positivity
  have h2 : 0 < 1-x^2 := by nlinarith [hx.1, hx.2]
  apply square_completion _ _ _ _ _ _ _ _ _ (div_pos h2 h1)
  · field_simp
    ring
  · have hb := split_bound m h x hx
    dsimp only at hb
    field_simp
    linarith only [hb]

/-- A charged extremal round sphere witnesses non-vacuity. -/
private noncomputable def round : Data where
  F := fun x => 1 - x^2
  p := fun x => -x
  rot := fun _ => 0
  E := fun x => x
  B := fun _ => 0
  J := fun _ => 0
  regF := by fun_prop
  regp := by fun_prop
  regrot := by fun_prop
  regE := by fun_prop
  regB := by fun_prop
  regJ := by fun_prop
  pos := fun x hx => by nlinarith [hx.1,hx.2]
  metric := by
    intro x _
    simpa using! (((hasDerivAt_id' x).pow 2).const_sub 1)
  momentum := by intro x _; simp; exact hasDerivAt_const _ _
  axis := by norm_num
  centered := by norm_num

private theorem nonvacuous : Stable round := by
  have pos (a b : ℝ) (hab : a ≤ b) (ha : -1 ≤ a) (hb : b ≤ 1) (u : ℝ → ℝ) :
      0 ≤ energy round u a b := by
    apply intervalIntegral.integral_nonneg hab
    intro x hx
    have h : 0 ≤ 1-x^2 := by nlinarith [ha.trans hx.1, hx.2.trans hb]
    change 0 ≤ (1-x^2) * deriv u x ^ 2 -
      (deriv (fun z : ℝ => -z) x + (1-x^2) * (0:ℝ)^2 +
        deriv (fun z : ℝ => z) x ^ 2 + deriv (fun _ : ℝ => (0:ℝ)) x ^ 2) * u x ^ 2
    simpa using (mul_nonneg h (sq_nonneg (deriv u x)))
  intro c hc u v _ _ _
  exact add_nonneg (pos _ _ hc.1.le le_rfl hc.2.le u) (pos _ _ hc.2.le hc.1.le le_rfl v)

end TruthMines.Results.HorizonLatitudeRigidity
