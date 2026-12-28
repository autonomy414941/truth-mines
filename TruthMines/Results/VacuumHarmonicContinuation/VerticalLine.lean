module

public import TruthMines.Results.VacuumHarmonicContinuation.PairSpeed
public import TruthMines.Results.VacuumHarmonicContinuation.PastKinetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Continuous scalar data on the time lines of the larger cone -/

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

abbrev ball (t : ℝ) := Metric.closedBall (0 : Vec3) (2*(-t))

def line (x : Vec3) (f : V → ℝ) (t : ℝ) := f (point t x)

def samples (g : Sym2Field4) (Λ : ℝ) (x : Vec3) (w : V → ℝ) : Past.Arc :=
  ⟨line x (mag g 2),line x (normalMag g),line x (normalTrace g),
    line x (testPair g Λ),line x (access g),line x (sourceJ g),line x w⟩

theorem ball_iff {x : Vec3} {t : ℝ} : x ∈ ball t ↔ ‖x‖ ≤ 2*(-t) := by
  simp [ball,Metric.mem_closedBall]

theorem point_space (t : ℝ) (x : Vec3) : space (point t x) = x := by ext i; rfl

theorem point_self (p : V) : point (p 0) (space p) = p := by
  ext i
  cases i using Fin.cases <;> rfl

theorem back_line {R t s : ℝ} {x : Vec3} (ht : t ∈ times R) (hx : x ∈ ball t)
    (hs : s ∈ Icc (-R) t) : point s x ∈ outer R := by
  refine ⟨hs.1,hs.2.trans_lt ht.2,?_⟩
  rw [point_space]
  change ‖x‖ ≤ 2*(-s)
  linarith only [ball_iff.mp hx,hs.2]

theorem point_outer {R t : ℝ} {x : Vec3} (ht : t ∈ times R) (hx : x ∈ ball t) :
    point t x ∈ outer R := back_line ht hx (right_mem_Icc.mpr ht.1)

theorem line_cont {R t : ℝ} {x : Vec3} {f : V → ℝ}
    (hu : outer R ⊆ U) (hf : ContinuousOn f U)
    (ht : t ∈ times R) (hx : x ∈ ball t) : ContinuousOn (line x f) (Icc (-R) t) :=
  hf.comp (f := fun s => point s x)
    (point_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
    fun _ hs => hu (back_line ht hx hs)

theorem size_cont {A : Field r} (he : ∀ I, ContinuousOn (fun q => A q I) U) :
    ContinuousOn (fun q => size (A q)) U :=
  (continuousOn_finsetSum _ fun I _ => (he I).pow 2).sqrt

theorem mag_cont (h : Region g U) (r : ℕ) : ContinuousOn (mag g r) U :=
  size_cont fun I => (smooth_T h r I).continuousOn

theorem side_cont (h : Region g U) (r : ℕ) :
    ContinuousOn (fun q => side (T g (r+1) q)) U := by
  unfold side
  refine ContinuousOn.sqrt (continuousOn_finsetSum _ fun i _ => ?_)
  exact (size_cont (A := fun q => row (T g (r+1) q) i.succ) fun I =>
    (smooth_T h _ _).continuousOn).pow _

theorem access_cont (h : Region g U) : ContinuousOn (access g) U :=
  (side_cont h 2).add ((mag_cont h 2).pow 2)

theorem sourceJ_cont (h : Region g U) : ContinuousOn (sourceJ g) U :=
  (mag_cont h 4).add ((mag_cont h 2).mul (mag_cont h 3))

theorem normal_cont (h : Region g U) : ContinuousOn (normalMag g) U :=
  size_cont (A := fun q => row (T g 3 q) 0) fun _ => (smooth_T h _ _).continuousOn

theorem trace_cont (h : Region g U) : ContinuousOn (normalTrace g) U :=
  (smooth_T h 2 ![0,0]).continuousOn.neg

theorem pair_cont (h : Region g U) (Λ : ℝ) : ContinuousOn (testPair g Λ) U :=
  fun _ hp => (pair_rate h hp Λ 0).diff.continuousAt.continuousWithinAt

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
