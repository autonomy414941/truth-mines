module

public import TruthMines.Results.VacuumHarmonicContinuation.InteriorComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial estimates with regular weights on one slice -/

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

structure Localized (g : Sym2Field4) (t : ℝ) (w u E : V → ℝ) : Prop where
  reg : ∀ x ∈ ball t, ContDiffAt ℝ 1 w (point t x)
  inv_reg : ∀ x ∈ ball t, ContDiffAt ℝ 1 u (point t x)
  zero : ∀ om, w (rim t om) = 0
  cost : onBall t E
  inside : ∀ x ∈ openBall t, ∃ z, Weights g (point t x) w u z ∧
    density g (point t x) * (w (point t x) * remainder g z (point t x)) ≤ E (point t x)

def sizeP (g : Sym2Field4) (w : V → ℝ) (p : V) := density g p * (w p * highLen g p^3)

def sizeQ (g : Sym2Field4) (w u : V → ℝ) (p : V) :=
  density g p * (w p * (ratio g u p^3 + sourceJ g p^3))

def mixed (g : Sym2Field4) (w : V → ℝ) (p : V) :=
  density g p * (w p * mag g 3 p * highLen g p * mag g 5 p)

variable {g : Sym2Field4} {U : Set V} {t R Λ : ℝ} {w u E : V → ℝ}

namespace Localized

variable (b : Patch g U R Λ) (ht : t ∈ times R) (l : Localized g t w u E)
include b ht l

theorem scalar_null :
    Cancels t (fun p => density g p * scalarDiv g w u p) :=
  cancel_weight (k := scalarW g w u) b ht
    (fun _ hx => SmoothAt.from_step (trace_step b.geo (b.mem (point_outer ht hx)) 0))
    (trace_zero g) (fun x hx => (scalar_rate b.geo (b.mem (point_outer ht hx))
      (l.reg x hx) (l.inv_reg x hx) 0).regular)
    (fun om => by simp [scalarW,l.zero])

theorem tensor_null :
    Cancels t (fun p => density g p * tensorDiv g w u p) :=
  cancel_weight (k := tensorW g w u) b ht
    (fun _ hx => SmoothAt.from_step (spatial_step b.geo (b.mem (point_outer ht hx)) 2 0))
    (fun p => spatial_zero g p 2) (fun x hx => (tensor_rate b.geo (b.mem (point_outer ht hx))
      (l.reg x hx) (l.inv_reg x hx) 0).regular)
    (fun om => by simp [tensorW,l.zero])

theorem cubic_null :
    Cancels t (fun p => density g p * cubicDiv g w p) :=
  cancel_weight (k := cubicW g w) b ht
    (fun _ hx => SmoothAt.from_step (spatial_step b.geo (b.mem (point_outer ht hx)) 3 0))
    (fun p => spatial_zero g p 3) (fun x hx => (cubic_rate b.geo (b.mem (point_outer ht hx))
      (l.reg x hx) 0).regular)
    (fun om => by simp [cubicW,l.zero])

theorem cont_P : onBall t (sizeP g w) :=
  (b.on_ball ht (density_smooth b.geo).continuousOn).mul
    ((onBall.reg l.reg).mul ((b.on_ball ht (high_cont b.geo)).pow 3))

theorem cont_Q : onBall t (sizeQ g w u) :=
  (b.on_ball ht (density_smooth b.geo).continuousOn).mul ((onBall.reg l.reg).mul
    ((((onBall.reg l.inv_reg).mul ((b.on_ball ht (access_cont b.geo)).pow 2)).pow 3).add
      ((b.on_ball ht (sourceJ_cont b.geo)).pow 3)))

theorem cont_mixed : onBall t (mixed g w) :=
  (b.on_ball ht (density_smooth b.geo).continuousOn).mul ((((onBall.reg l.reg).mul
    (b.on_ball ht (mag_cont b.geo 3))).mul (b.on_ball ht (high_cont b.geo))).mul
    (b.on_ball ht (mag_cont b.geo 5)))

end Localized

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
