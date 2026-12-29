module

public import TruthMines.Results.VacuumHarmonicContinuation.CubicProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise inequalities before integration on each slice -/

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

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

variable {w u : V → ℝ} {z R Λ : ℝ}
def spatialK (Λ : ℝ) := 32*tensorK (trackK Λ) + 16384 + 4

def remainder (g : Sym2Field4) (z : ℝ) (p : V) :=
  1 + (z*mag g 3 p)^3 + mag g 2 p^9

def ratio (g : Sym2Field4) (u : V → ℝ) (p : V) := ratioSq (access g p) (u p)

namespace Patch

variable (b : Patch g U R Λ) (hp : p ∈ outer R) (hw : Weights g p w u z)
include b hp hw

theorem bound_tensor :
    w p * ratioSq (side (T g 3 p)) (u p) ^ 3 ≤
      2*tensorDiv g w u p - traceCoeff * scalarDiv g w u p +
        tensorK (trackK Λ) * (w p*(highLen g p^3+(z*mag g 3 p)^3)) := by
  have hs : side (T g 3 p) ≤ mag g 3 p := side_le _
  have hq : sourceJ g p ≤ highLen g p + z*mag g 3 p :=
    add_le_add (high_le _ _) (mul_le_mul_of_nonneg_right hw.cost (mag_nn _ _ _))
  have hk : 0 ≤ trackK Λ := zero_le_one.trans (track_big b.pos).1
  have ht := scalar_absorb hw.nn (mul_nonneg hw.inv_nn (sq_nonneg (traceLen g p))) hw.pos
    hk (high_pos g p).le (mag_nn g 3 p) ((trace_len_le g p).trans hs) hq
    (b.scalar_balance hp hw)
  exact tensor_absorb hw.nn hw.inv_nn hw.pos hk (high_pos g p).le (mag_nn g 3 p) hs hq
    (b.tensor_balance hp hw) ht

theorem bound_ratio :
    w p * (ratio g u p^3 + sourceJ g p^3) ≤
      32*(2*tensorDiv g w u p - traceCoeff * scalarDiv g w u p) +
        spatialK Λ * (w p*(highLen g p^3+remainder g z p)) := by
  have hm := (high_pos g p).le
  have hq : sourceJ g p ≤ highLen g p + z*mag g 3 p :=
    add_le_add (high_le _ _) (mul_le_mul_of_nonneg_right hw.cost (mag_nn _ _ _))
  have hc := mul_nonneg hw.pos (mag_nn g 3 p)
  have h1 := mul_le_mul_of_nonneg_left (ratio_est (a := side (T g 3 p))
    (mag_nn g 2 p) hw.inv_nn hw.small) hw.nn
  have h2 := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (sourceJ_nn g p) hq 3).trans
    (Past.cubic_add hm hc)) hw.nn
  have ht : 0 ≤ tensorK (trackK Λ) := by
    have hk : 0 ≤ trackK Λ := zero_le_one.trans (track_big b.pos).1
    unfold tensorK traceK traceCoeff
    positivity
  have h3 := hw.nn
  have hy := mag_nn g 2 p
  have h4 := b.bound_tensor hp hw
  unfold ratio access remainder spatialK
  linarith only [h1,h2,h4,h3,mul_nonneg ht h3,
    mul_nonneg h3 (pow_nonneg hy 9),mul_nonneg h3 (pow_nonneg hm 3),
    mul_nonneg h3 (pow_nonneg hc 3),mul_nonneg ht (mul_nonneg h3 (pow_nonneg hy 9))]

theorem bound_cubic :
    let e := energyK Λ^2
    let k := trackK Λ
    let m := highLen g p
    let s := mag g 3 p
    w p*m^3 ≤ 4*e*cubicDiv g w p + 16*e*k * (w p*s*m*mag g 5 p) +
      cubicK e k * (w p*remainder g z p) := by
  have hm : 1 ≤ highLen g p := Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg (mag g 4 p)])
  have hk : 0 ≤ trackK Λ := zero_le_one.trans (track_big b.pos).1
  have hx := mul_nonneg hw.pos (mag_nn g 3 p)
  have he := sq_nonneg (energyK Λ)
  have hr := (b.high_recover hp).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (pow_le_pow_left₀ (mul_nonneg (mag_nn _ _ _) (mag_nn _ _ _))
      (mul_le_mul_of_nonneg_right hw.cost (mag_nn g 3 p)) 2)) (mul_nonneg (by norm_num) he)))
  have hc : 0 ≤ cubicK (energyK Λ^2) (trackK Λ) := by
    unfold cubicK cubicTerm
    positivity
  refine le_trans (cubic_absorb hw.nn hm he hk hx hr (d := cubicDiv g w p)
    (s := mag g 3 p) (l := mag g 5 p) ?_) ?_
  · exact (b.cubic_balance hp hw).trans_eq (by ring)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (pow_nonneg (mag_nn _ _ _) 9)) hw.nn) hc)

end Patch

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
