module

public import TruthMines.Results.VacuumHarmonicContinuation.HighLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The spatial weights and three integration currents -/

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

/-- The second function is the reciprocal of the corrected trace. Only the
spatial derivatives of the two weights have to obey bounds. -/
structure Weights (g : Sym2Field4) (p : V) (w u : V → ℝ) (z : ℝ) : Prop where
  nn : 0 ≤ w p
  inv_nn : 0 ≤ u p
  cost : mag g 2 p ≤ z
  small : u p * mag g 2 p ≤ 8
  reg : ContDiffAt ℝ 1 w p
  inv_reg : ContDiffAt ℝ 1 u p
  grad : ∀ i : J, |derivAlong g p i.succ w| ≤ z * w p
  inv_grad : ∀ i : J, |derivAlong g p i.succ u + u p^2 * traceFlow g p i.succ| ≤ z * u p

variable {z : ℝ} {w u : V → ℝ}

theorem Weights.pos (h : Weights g p w u z) : 0 ≤ z := (mag_nn _ _ _).trans h.cost

theorem Weights.du_bound (h : Weights g p w u z) (i : J) :
    |derivAlong g p i.succ u| ≤ z * u p + u p^2 * traceLen g p := by
  have he := bound_sub (h.inv_grad i)
    (bound_mul (abs_of_nonneg (sq_nonneg (u p))).le (trace_entry g p i.succ))
  rwa [add_sub_cancel_right] at he

def attach (w : V → ℝ) (F : Current) : Current := fun q i => w q * F q i

def divergenceW (g : Sym2Field4) (w : V → ℝ) (F : Current) :=
  divergence g (vector g (attach w F))

theorem spatial_product {F : Current} {D : Idx → Direction} (h : Region g U) (hp : p ∈ U)
    (hd : ∀ d, VecStep g p d F (D d)) (hf : F p 0 = 0) (hw : ContDiffAt ℝ 1 w p) :
    divergenceW g w F p = w p * divergence g (vector g F) p +
      ∑ i : J, derivAlong g p i.succ w * F p i.succ := by
  have he (d : Idx) : Rate g p d w (derivAlong g p d w) := ⟨hw,rfl⟩
  unfold divergenceW attach
  rw [div_weight h hp hd he,Fin.sum_univ_succ,hf,mul_zero,zero_add]

def ratioSq (a u : ℝ) := u*a^2

def scalarW (g : Sym2Field4) (w u : V → ℝ) (p : V) :=
  w p * ratioSq (traceLen g p) (u p)^2

def tensorW (g : Sym2Field4) (w u : V → ℝ) (p : V) :=
  w p * ratioSq (side (T g 3 p)) (u p)^2 * u p

def cubicW (g : Sym2Field4) (w : V → ℝ) (p : V) := w p * highLen g p

def scalarDiv (g : Sym2Field4) (w u : V → ℝ) := divergenceW g (scalarW g w u) (traceFlow g)

def tensorDiv (g : Sym2Field4) (w u : V → ℝ) :=
  divergenceW g (tensorW g w u) (spatialFlow g 2)

def cubicDiv (g : Sym2Field4) (w : V → ℝ) := divergenceW g (cubicW g w) (spatialFlow g 3)

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
