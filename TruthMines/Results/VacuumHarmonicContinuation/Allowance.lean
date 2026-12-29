module

public import TruthMines.Results.VacuumHarmonicContinuation.SeventhPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An integrable majorant for weighted remainders -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {R Λ t s T' A C σ : ℝ}
  {x : Vec3} {f j : ℝ → ℝ} {v : Direction}

def fuel (g : Sym2Field4) (p : V) := 1 + mag g 2 p^2 + mag g 3 p^2

def payK (C Λ σ : ℝ) := Λ^3*Real.exp (σ*gapK Λ*Λ)*tailK C (priceK C Λ σ)

def allowance (g : Sym2Field4) (C Λ σ A : ℝ) (p : V) :=
  payK C Λ σ * A^7 * fuel g p

def allowanceK (R C Λ σ : ℝ) := payK C Λ σ * ((2*R)^3 * diskVol + C + C)

theorem payK_nn (hc : 0 < C) (hl : 0 < Λ) (hs : 0 < σ) : 0 ≤ payK C Λ σ := by
  have := priceK_pos hc hl hs
  unfold payK tailK
  positivity

theorem allowanceK_nn (hr : 0 < R) (hc : 0 < C) (hl : 0 < Λ) (hs : 0 < σ) :
    0 ≤ allowanceK R C Λ σ := by
  have := payK_nn hc hl hs
  have := disk_pos
  unfold allowanceK
  positivity

theorem allowance_cont (b : Patch g U R Λ) (C σ A : ℝ) :
    ContinuousOn (allowance g C Λ σ A) (outer R) :=
  continuousOn_const.mul ((continuousOn_const.add
    (((mag_cont b.geo 2).mono b.inside).pow 2)).add (((mag_cont b.geo 3).mono b.inside).pow 2))

theorem slab_vol (ht : t ∈ times R) :
    cut t (fun _ => 1) ≤ (2*R)^3 * diskVol := by
  have hn := neg_pos.mpr ht.2
  unfold cut ball
  rw [setIntegral_closedBall_smul (by positivity),disk_const,mul_one]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith only [ht.1]) _) disk_pos.le

theorem Bounds.allowance_total (h : Bounds g R C) (b : Patch g U R Λ)
    (ht : t ∈ times R) (hs : 0 < σ) (ha : 0 < A) :
    cut t (allowance g C Λ σ A) ≤ allowanceK R C Λ σ*A^7 := by
  have he : cut t (fuel g) ≤ (2*R)^3 * diskVol + C + C := by
    have h₀ : onBall t (fun _ => 1) := continuousOn_const
    have h₂ := (b.on_ball ht (mag_cont b.geo 2)).pow 2
    have h₃ := (b.on_ball ht (mag_cont b.geo 3)).pow 2
    unfold fuel
    rw [cut_add (h₀.add h₂) h₃,cut_add h₀ h₂]
    exact add_le_add (add_le_add (slab_vol ht) (h.low _ ht)) (h.next _ ht)
  unfold allowance allowanceK
  rw [cut_mul]
  exact (mul_le_mul_of_nonneg_left he
    (mul_nonneg (payK_nn h.pos b.pos hs) (pow_nonneg ha.le 7))).trans_eq (by ring)

theorem Schedule.pay (a : Schedule g R Λ T' σ j) (b : Patch g U R Λ) (h : Bounds g R C)
    (ha : Capacity g R T' A) (hp : p ∈ strip R T') (hd : 0 < depth p) :
    let z := price Λ σ (mag g 2 p) (depth p)
    density g p * (cover g R Λ σ j p * (remainder g z p + mag g 3 p^3)) ≤
      allowance g C Λ σ A p := by
  intro z
  have hs := a.pos
  have hy := mag_nn g 2 p
  have hn := mag_nn g 3 p
  have hq := h.weighted ha hp hd
  have hu := a.shield_upper b hp.1
  have hv := (b.spacetime_vol hp.1).2
  have hz : 0 ≤ z := (a.weights b hp hd).pos
  have hw := shield_pos g R Λ σ j p
  have hl := b.pos
  have hm := mul_le_mul hv hu hw.le (by positivity)
  have hx : 0 ≤ remainder g z p + mag g 3 p^3 := by unfold remainder; positivity
  have he := hq.seventh hz (priceK_pos h.pos hl hs).le (hq.price_le hl hs)
  unfold cover allowance payK fuel remainder
  refine ((show density g p * (shield g R Λ σ j p * depth p^6 *
        (remainder g z p + mag g 3 p^3)) =
      density g p * shield g R Λ σ j p * (depth p^6 *
        (remainder g z p + mag g 3 p^3)) by ring).trans_le
      (mul_le_mul hm he (mul_nonneg (by positivity) hx) (by positivity))).trans_eq ?_
  ring

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
