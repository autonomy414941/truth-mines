module

public import TruthMines.Results.VacuumHarmonicContinuation.MultiplierRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integration by parts for the corrected trace -/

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
theorem held {x : ℝ} (h : 0 ≤ x) : |x| ≤ x := (abs_of_nonneg h).le

theorem scalar_term {a u w z q k e d v f t : ℝ}
    (hu : 0 ≤ u) (hw : 0 ≤ w)
    (he : |e| ≤ z*w) (hd : |d + u^2*f| ≤ z*u)
    (hv : |v| ≤ k*a*q) (hf : |f| ≤ a)
    (ht : t = e * ratioSq a u^2 + w*(2 * ratioSq a u * (d*a^2+u*v))) :
    |t*f + 2*w*ratioSq a u^2*u*f^2| ≤ w*ratioSq a u^2*(3*z*a + 2*k*q) := by
  have h1 : t*f + 2*w*ratioSq a u^2*u*f^2 =
      (e * ratioSq a u^2 + w*(2 * ratioSq a u * ((d+u^2*f)*a^2+u*v)))*f := by
    rw [ht,ratioSq]
    ring
  have h2 : 0 ≤ 2*ratioSq a u := by unfold ratioSq; positivity
  rw [h1]
  refine (bound_mul (bound_add (bound_mul he (held (sq_nonneg _)))
    (bound_mul (held hw) (bound_mul (held h2)
      (bound_add (bound_mul hd (held (sq_nonneg _))) (bound_mul (held hu) hv))))) hf).trans_eq ?_
  unfold ratioSq
  ring

namespace Patch

variable (b : Patch g U R Λ) (hp : p ∈ outer R) (hw : Weights g p w u z)
include b hp hw

theorem scalar_remainder (i : J) :
    let t := ratioSq (traceLen g p) (u p)
    |derivAlong g p i.succ (scalarW g w u) * traceFlow g p i.succ +
      2*w p*t^2*u p * traceFlow g p i.succ^2| ≤
    w p*t^2*(3*z*traceLen g p + 2*trackK Λ*sourceJ g p) :=
  scalar_term hw.inv_nn hw.nn (hw.grad i) (hw.inv_grad i)
    (b.trace_square hp i.succ) (trace_entry g p i.succ)
    (scalar_rate b.geo (b.mem hp) hw.reg hw.inv_reg i.succ).rate

theorem scalar_balance :
    let t := ratioSq (traceLen g p) (u p)
    |scalarDiv g w u p + 2*w p*t^3| ≤
      w p*t^2*(9*z*traceLen g p + 8*trackK Λ*sourceJ g p) := by
  let t := ratioSq (traceLen g p) (u p)
  have he : (∑ i : J, traceFlow g p i.succ^2) = traceLen g p^2 := by
    rw [trace_len_sq,normSq,Fin.sum_univ_succ (n := 3),trace_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  have hf := sum_abs3 fun i => b.scalar_remainder hp hw i
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,he] at hf
  have eq : 2*w p*t^2*u p*traceLen g p^2 = 2*w p*t^3 := by unfold t ratioSq; ring
  rw [eq] at hf
  have hd := spatial_product b.geo (b.mem hp) (trace_step b.geo (b.mem hp))
    (trace_zero g p) (scalar_rate b.geo (b.mem hp) hw.reg hw.inv_reg 0).regular
  dsimp only [scalarDiv]
  rw [hd,add_assoc]
  refine (bound_add (bound_mul (held (mul_nonneg hw.nn (sq_nonneg t)))
    (b.trace_div hp)) hf).trans_eq ?_
  unfold t
  ring

end Patch

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
