/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.LogMean.WilsonContour
import Mathlib.Tactic.Group

/-!
# Signed coordinate-run contours on the native torus

A signed run is a consecutive walk along one coordinate, either forward
or using the inverse link variables in reverse order. A list of runs is
an actual path with its native ordered product, not a new gauge model.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge

open LogMean Function

variable {N : ℕ} {L : Fin 4 → ℕ}

/-- Add a signed displacement in one torus coordinate. -/
def shiftSiteInt (x : Site4D L) (μ : Fin 4) (n : ℤ) : Site4D L :=
  fun i => if i = μ then x i + (n : ZMod (L i)) else x i

theorem shiftSiteInt_natCast (x : Site4D L) (μ : Fin 4) (a : ℕ) :
    shiftSiteInt x μ (a : ℤ) = shiftSiteN x μ a := by
  funext i
  by_cases h : i = μ <;> simp [shiftSiteInt, shiftSiteN_coord, h]

theorem shiftSiteInt_comm (x : Site4D L) (μ ν : Fin 4) (a b : ℤ) :
    shiftSiteInt (shiftSiteInt x μ a) ν b = shiftSiteInt (shiftSiteInt x ν b) μ a := by
  funext i
  by_cases hm : i = μ <;> by_cases hn : i = ν
  · simp only [shiftSiteInt, ite_eq_left hm, ite_eq_left hn, add_right_comm]
  · simp only [shiftSiteInt, ite_eq_left hm, ite_eq_right hn]
  · simp only [shiftSiteInt, ite_eq_right hm, ite_eq_left hn]
  · simp only [shiftSiteInt, ite_eq_right hm, ite_eq_right hn]

theorem shiftSiteInt_add (x : Site4D L) (μ : Fin 4) (a b : ℤ) :
    shiftSiteInt (shiftSiteInt x μ a) μ b = shiftSiteInt x μ (a + b) := by
  funext i
  by_cases h : i = μ <;> simp [shiftSiteInt, h, Int.cast_add, add_assoc]

@[simp] theorem shiftSiteInt_zero (x : Site4D L) (μ : Fin 4) : shiftSiteInt x μ 0 = x := by
  funext i
  by_cases h : i = μ <;> simp [shiftSiteInt, h]

@[simp] theorem shiftSiteInt_neg_end (x : Site4D L) (μ : Fin 4) (a : ℕ) :
    shiftSiteInt (shiftSiteN x μ a) μ (-(a : ℤ)) = x := by
  rw [← shiftSiteInt_natCast, shiftSiteInt_add, add_neg_cancel, shiftSiteInt_zero]

@[simp] theorem shiftSiteN_neg_start (x : Site4D L) (μ : Fin 4) (a : ℕ) :
    shiftSiteN (shiftSiteInt x μ (-(a : ℤ))) μ a = x := by
  rw [← shiftSiteInt_natCast, shiftSiteInt_add, neg_add_cancel, shiftSiteInt_zero]

/-- A signed axial run, specified by its direction sign and natural length. -/
structure AxisRun where
  forward : Bool
  length : ℕ

def runShift (x : Site4D L) (μ : Fin 4) : AxisRun → Site4D L
  | ⟨true, a⟩ => shiftSiteN x μ a
  | ⟨false, a⟩ => shiftSiteInt x μ (-(a : ℤ))

def runHolonomy (U : GaugeConfig N L) (x : Site4D L) (μ : Fin 4) : AxisRun → SUN N
  | ⟨true, a⟩ => straightHolonomy U μ a x
  | ⟨false, a⟩ => (straightHolonomy U μ a (shiftSiteInt x μ (-(a : ℤ))))⁻¹

theorem runShift_comm (x : Site4D L) (μ ν : Fin 4) (u v : AxisRun) :
    runShift (runShift x μ u) ν v = runShift (runShift x ν v) μ u := by
  rcases u with ⟨s, a⟩
  rcases v with ⟨t, b⟩
  cases s <;> cases t <;> simp only [runShift, ← shiftSiteInt_natCast] <;>
    exact shiftSiteInt_comm _ _ _ _ _

theorem runHolonomy_gaugeTransform (g : Site4D L → SUN N) (U : GaugeConfig N L)
    (x : Site4D L) (μ : Fin 4) (u : AxisRun) :
    runHolonomy (gaugeTransform g U) x μ u =
      g x * runHolonomy U x μ u * (g (runShift x μ u))⁻¹ := by
  rcases u with ⟨s, a⟩
  cases s
  · simp only [runHolonomy, runShift, straightHolonomy_gaugeTransform, shiftSiteN_neg_start]
    group
  · exact straightHolonomy_gaugeTransform g U μ a x

theorem continuous_runHolonomy (x : Site4D L) (μ : Fin 4) (u : AxisRun) :
    Continuous (fun U : GaugeConfig N L => runHolonomy U x μ u) := by
  rcases u with ⟨s, a⟩
  cases s
  · exact (continuous_straightHolonomy μ a _).inv
  · exact continuous_straightHolonomy μ a x

/-- Relative holonomy of the two coordinate orders of the same pair of
signed runs. -/
def runSwapDifference (U : GaugeConfig N L) (x : Site4D L) (μ ν : Fin 4)
    (u v : AxisRun) : SUN N :=
  (runHolonomy U x μ u * runHolonomy U (runShift x μ u) ν v) *
    (runHolonomy U x ν v * runHolonomy U (runShift x ν v) μ u)⁻¹

private theorem runSwap_pos_pos (U : GaugeConfig N L) (x : Site4D L)
    (μ ν : Fin 4) (a b : ℕ) :
    runSwapDifference U x μ ν ⟨true, a⟩ ⟨true, b⟩ = rectangleHolonomy U x μ ν a b := by
  simp only [runSwapDifference, runHolonomy, runShift, rectangleHolonomy]
  group

private theorem runSwap_pos_neg (U : GaugeConfig N L) (y : Site4D L)
    (μ ν : Fin 4) (a b : ℕ) :
    runSwapDifference U (shiftSiteN y ν b) μ ν ⟨true, a⟩ ⟨false, b⟩ =
      (straightHolonomy U ν b y)⁻¹ * (rectangleHolonomy U y μ ν a b)⁻¹ *
        straightHolonomy U ν b y := by
  simp only [runSwapDifference, runHolonomy, runShift, shiftSiteN_comm y ν μ b a,
    shiftSiteInt_neg_end, rectangleHolonomy]
  group

private theorem runSwap_neg_pos (U : GaugeConfig N L) (y : Site4D L)
    (μ ν : Fin 4) (a b : ℕ) :
    runSwapDifference U (shiftSiteN y μ a) μ ν ⟨false, a⟩ ⟨true, b⟩ =
      (straightHolonomy U μ a y)⁻¹ * (rectangleHolonomy U y μ ν a b)⁻¹ *
        straightHolonomy U μ a y := by
  simp only [runSwapDifference, runHolonomy, runShift, shiftSiteN_comm y μ ν a b,
    shiftSiteInt_neg_end, rectangleHolonomy]
  group

private theorem runSwap_neg_neg (U : GaugeConfig N L) (y : Site4D L)
    (μ ν : Fin 4) (a b : ℕ) :
    runSwapDifference U (shiftSiteN (shiftSiteN y μ a) ν b) μ ν ⟨false, a⟩ ⟨false, b⟩ =
      (straightHolonomy U μ a y * straightHolonomy U ν b (shiftSiteN y μ a))⁻¹ *
        rectangleHolonomy U y μ ν a b *
        (straightHolonomy U μ a y * straightHolonomy U ν b (shiftSiteN y μ a)) := by
  have hm : shiftSiteInt (shiftSiteN (shiftSiteN y μ a) ν b) μ (-(a : ℤ)) = shiftSiteN y ν b := by
    rw [shiftSiteN_comm y μ ν a b, shiftSiteInt_neg_end]
  have hn : shiftSiteInt (shiftSiteN (shiftSiteN y μ a) ν b) ν (-(b : ℤ)) = shiftSiteN y μ a :=
    shiftSiteInt_neg_end _ _ _
  simp only [runSwapDifference, runHolonomy, runShift, hm, hn, shiftSiteInt_neg_end, rectangleHolonomy]
  group

private theorem runSwap_neg_corner (x : Site4D L) (μ ν : Fin 4) (a b : ℕ) :
    shiftSiteN (shiftSiteN (shiftSiteInt (shiftSiteInt x μ (-(a : ℤ))) ν (-(b : ℤ))) μ a) ν b =
      x := by
  rw [← shiftSiteInt_natCast, ← shiftSiteInt_natCast,
    shiftSiteInt_comm (shiftSiteInt x μ (-(a : ℤ))) ν μ (-(b : ℤ)) (a : ℤ),
    shiftSiteInt_add, neg_add_cancel, shiftSiteInt_zero, shiftSiteInt_add, neg_add_cancel,
    shiftSiteInt_zero]

/-- A true change of coordinate order is controlled by the rectangle between
the two signed runs, with exactly their product of lengths as area. -/
theorem runSwapDifference_small {δ ε : ℝ} (hδ : 0 ≤ δ) (hδs : δ ≤ 1/128)
    (hε : 0 ≤ ε) (hεs : ε ≤ 1/16) (U : GaugeConfig N L) (x : Site4D L) (μ ν : Fin 4)
    (hmn : μ ≠ ν) (u v : AxisRun)
    (hfield : ∀ p : Plaquette4D L, sunLogWithin ε 1 (plaquetteHolonomy U p))
    (harea : ((u.length * v.length : ℕ) : ℝ) * ε ≤ δ/2) :
    sunLogWithin δ 1 (runSwapDifference U x μ ν u v) := by
  have hR (y : Site4D L) :=
    sunLogWithin_rectangle_of_fine_curvature hδ hδs hε hεs U y hmn u.length v.length
      hfield harea
  rcases u with ⟨s, a⟩
  rcases v with ⟨t, b⟩
  cases s <;> cases t
  · let y := shiftSiteInt (shiftSiteInt x μ (-(a : ℤ))) ν (-(b : ℤ))
    have hx : shiftSiteN (shiftSiteN y μ a) ν b = x := runSwap_neg_corner x μ ν a b
    rw [← hx, runSwap_neg_neg]
    let g := straightHolonomy U μ a y * straightHolonomy U ν b (shiftSiteN y μ a)
    simpa only [g, mul_one, inv_mul_cancel] using sunLogWithin_mul_mul g⁻¹ g (hR y)
  · let y := shiftSiteInt x μ (-(a : ℤ))
    have hx : shiftSiteN y μ a = x := shiftSiteN_neg_start x μ a
    rw [← hx, runSwap_neg_pos]
    let g := straightHolonomy U μ a y
    simpa only [g, mul_one, inv_mul_cancel, inv_one] using
      sunLogWithin_mul_mul g⁻¹ g (sunLogWithin_inv (hR y))
  · let y := shiftSiteInt x ν (-(b : ℤ))
    have hx : shiftSiteN y ν b = x := shiftSiteN_neg_start x ν b
    rw [← hx, runSwap_pos_neg]
    let g := straightHolonomy U ν b y
    simpa only [g, mul_one, inv_mul_cancel, inv_one] using
      sunLogWithin_mul_mul g⁻¹ g (sunLogWithin_inv (hR y))
  · rw [runSwap_pos_pos]
    exact hR x

def contourEnd (d : Fin 4 → AxisRun) (x : Site4D L) : List (Fin 4) → Site4D L
  | [] => x
  | μ :: l => contourEnd d (runShift x μ (d μ)) l

def contourHolonomy (U : GaugeConfig N L) (d : Fin 4 → AxisRun) (x : Site4D L) :
    List (Fin 4) → SUN N
  | [] => 1
  | μ :: l => runHolonomy U x μ (d μ) * contourHolonomy U d (runShift x μ (d μ)) l

theorem contourEnd_perm (d : Fin 4 → AxisRun) (x : Site4D L) {l k : List (Fin 4)}
    (h : l.Perm k) : contourEnd d x l = contourEnd d x k := by
  induction h generalizing x with
  | nil => rfl
  | cons i h ih => exact ih (runShift x i (d i))
  | swap i j l => simp only [contourEnd, runShift_comm x j i (d j) (d i)]
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ x).trans (ih₂ x)

theorem contourHolonomy_gaugeTransform (g : Site4D L → SUN N) (U : GaugeConfig N L)
    (d : Fin 4 → AxisRun) (x : Site4D L) (l : List (Fin 4)) :
    contourHolonomy (gaugeTransform g U) d x l =
      g x * contourHolonomy U d x l * (g (contourEnd d x l))⁻¹ := by
  induction l generalizing x with
  | nil => simp [contourEnd, contourHolonomy]
  | cons i l ih =>
    simp only [contourHolonomy, contourEnd, runHolonomy_gaugeTransform, ih]
    group

theorem continuous_contourHolonomy (d : Fin 4 → AxisRun) (x : Site4D L) (l : List (Fin 4)) :
    Continuous (fun U : GaugeConfig N L => contourHolonomy U d x l) := by
  induction l generalizing x with
  | nil => exact continuous_const
  | cons i l ih => exact (continuous_runHolonomy x i (d i)).mul (ih (runShift x i (d i)))

end TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge
