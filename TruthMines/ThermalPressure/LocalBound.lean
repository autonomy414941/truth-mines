module

public import TruthMines.ThermalPressure.Forward
public import TruthMines.ThermalPressure.LayerError
public import TruthMines.ThermalPressure.Sandwich

/-!
# Bounded local transport in both thermal norms
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {n p : ℕ} {β b δ : ℝ}

def linkCost (s : ℕ) (q : LinkFn) : ℝ := (2 * (1 + size q))^s

def halfCost (n : ℕ) (β : ℝ) : ℝ := wallBound |β| (n*80)

def dressedCost (n : ℕ) (β b : ℝ) : ℝ := 2 * (2 * halfCost n β * b) * halfCost n β

theorem tame_layer {s : Finset (Edge L)} (hs : s.card ≤ n) {q : LinkFn} (hq : Central q) :
    Tame (layer s hq) (linkCost n q) := by
  apply (Tame.kinetic s hq).enlarge
  exact pow_le_pow_right₀ (by linarith [size_nonneg q]) hs

theorem tame_right {s : Finset (Edge L)} (hs : s.card ≤ n) (β : ℝ) :
    Tame (wall (touched s) β).M (halfCost n β) :=
  tame_wall le_rfl ((touched_card s).trans (Nat.mul_le_mul_right _ hs))

theorem tame_left {s : Finset (Edge L)} (hs : s.card ≤ n) (β : ℝ) :
    Tame (wall (touched s) (-β)).M (halfCost n β) :=
  tame_wall (abs_neg β).le ((touched_card s).trans (Nat.mul_le_mul_right _ hs))

theorem tame_dress {s : Finset (Edge L)} (hs : s.card ≤ n) {X : Op L} (hx : Inside s X)
    (ht : Tame X b) (β : ℝ) : Tame (dress β X) (dressedCost n β b) := by
  rw [dress_local hx]
  exact ((tame_left hs β).mul ht).mul (tame_right hs β)

/-- Common bound for the two local factors multiplying the error. -/
def sidesCost (n : ℕ) (β b : ℝ) := max (2 * halfCost n β * b) (halfCost n β)

def approxCost (n : ℕ) (β b δ : ℝ) : ℝ :=
  let m := sidesCost n β b
  residual m (6^n * (m*δ)) (10^n * ((1+modulus β)*δ)^2)

private theorem regroup {E : Type*} [Ring E] (U X C V : E) :
    U*(X*C)*V - U*X*V = U*X*(C-1)*V := by
  rw [mul_sub, mul_one, sub_mul, mul_assoc U X C]

theorem approx_difference {s : Finset (Edge L)} {X : Op L} (hx : Inside s X)
    (β : ℝ) {q : LinkFn} (hq : Central q) :
    smoothed s β hq X - dress β X = (wall (touched s) (-β)).M * X *
      (layer s (hq.smooth β) - 1) * (wall (touched s) β).M := by
  rw [smoothed, dress_local (hx.mul (Inside.layer_mem _ _)), dress_local hx]
  exact regroup (wall (touched s) (-β)).M X (layer s (hq.smooth β)) (wall (touched s) β).M

/-- The accuracy of a single forward step in both required thermal norms.
The large norm of the inverse filter does not enter either error. -/
theorem approx_bound (hβ : 0 ≤ β) (hp : 3 ≤ p)
    {s : Finset (Edge L)} (hs : s.card ≤ n) {X : Op L} (hx : Inside s X) (ht : Tame X b)
    {q : LinkFn} (hq : Central q) (ha : Near δ (smooth β q)) :
    let T := transfer 2 (cube L) hβ
    let E := smoothed s β hq X - dress β X
    thermalSq T p E ≤ approxCost n β b δ ∧ thermalSq T p (star E) ≤ approxCost n β b δ := by
  let T := transfer 2 (cube L) hβ
  let U := (wall (touched s) (-β)).M * X
  let V := (wall (touched s) β).M
  have hu : Tame U (sidesCost n β b) :=
    ((tame_left hs β).mul ht).enlarge (le_max_left ..)
  have hv : Tame V (sidesCost n β b) := (tame_right hs β).enlarge (le_max_right ..)
  have hp' : 0 < p := by omega
  dsimp only
  rw [approx_difference hx]
  constructor
  · exact sandwich_thermal T hp' hu.norm_le hv.norm_le (layer_error hs (hq.smooth β) ha hv)
      (thermal_layer hβ hp hs _ ha)
  refine sandwich_star T hp' hu.norm_le hv.norm_le (layer_error hs (hq.smooth β) ha hu) ?_
  rw [layer_star]
  exact thermal_layer hβ hp hs _ ha.flip

end TruthMines.ThermalPressure
