module

public import TruthMines.Results.VacuumHarmonicContinuation.Allowance
public import TruthMines.Results.VacuumHarmonicContinuation.PastCubic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The simultaneous weights on a fixed compact prefix -/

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

/-- All the data for an estimate on a finite strip. The multiplier
strength q can be chosen independently of the terminal time and of A. -/
structure Trial where
  g : Sym2Field4
  U : Set V
  R : ℝ
  Λ : ℝ
  C : ℝ
  stop : ℝ
  A : ℝ
  q : ℝ
  j : ℝ → ℝ
  geom : Patch g U R Λ
  bounds : Bounds g R C
  cap : Capacity g R stop A
  strength : 0 < q
  plan : Schedule g R Λ stop (Λ*q) j

namespace Trial

variable (u : Trial) {p : V} {t s : ℝ} {x : Vec3}

def σ := u.Λ*u.q
def region := strip u.R u.stop
def timespan := Icc (-u.R) u.stop

def W := cover u.g u.R u.Λ u.σ u.j
def E := allowance u.g u.C u.Λ u.σ u.A
def Z (p : V) := price u.Λ u.σ (mag u.g 2 p) (depth p)
def r := level u.g u.σ u.j
def h := level u.g u.σ (history u.R u.j)
def ir := recip u.g u.σ u.j
def ih := recip u.g u.σ (history u.R u.j)
def P := sizeP u.g u.W
def Q := sizeQ u.g u.W u.ir
def M := mixed u.g u.W
def S (p : V) := mag u.g 3 p
def Y (p : V) := mag u.g 2 p
def L (p : V) := mag u.g 5 p

theorem term : u.stop ∈ times u.R := u.cap.term

theorem at_time (ht : t ∈ u.timespan) : t ∈ times u.R := in_times u.term ht

theorem member (ht : t ∈ u.timespan) (hx : x ∈ ball t) : point t x ∈ u.region :=
  strip_slice u.term ht hx

theorem prior (ht : t ∈ u.timespan) (hx : x ∈ ball t) (hs : s ∈ Icc (-u.R) t) :
    point s x ∈ u.region := ⟨back_line (u.at_time ht) hx hs,hs.2.trans ht.2⟩

theorem W_nn (p : V) : 0 ≤ u.W p := cover_nn _ _ _ _ _ _

theorem comparison (hp : p ∈ u.region) :
    (u.Λ^3)⁻¹ ≤ density u.g p ∧ density u.g p ≤ u.Λ^3 :=
  u.geom.spacetime_vol hp.1

theorem h_pos (hp : p ∈ u.region) (hd : 0 < depth p) : 0 < u.h p :=
  u.plan.hist_pos hp hd

theorem r_pos (hp : p ∈ u.region) (hd : 0 < depth p) : 0 < u.r p :=
  u.plan.level_pos hp hd

theorem small_Y (hp : p ∈ u.region) (hd : 0 < depth p) :
    u.Y p ≤ 4 * u.h p := u.plan.small_hist hp hd

theorem weights (hp : p ∈ u.region) (hd : 0 < depth p) :
    Weights u.g p u.W (frozen u.g u.σ u.j (p 0)) (u.Z p) :=
  u.plan.weights u.geom hp hd

theorem paid (hp : p ∈ u.region) (hd : 0 < depth p) :
    density u.g p * (u.W p * (remainder u.g (u.Z p) p + u.S p^3)) ≤ u.E p :=
  u.plan.pay u.geom u.bounds u.cap hp hd

end Trial

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
