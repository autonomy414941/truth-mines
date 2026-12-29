module

public import TruthMines.Results.VacuumHarmonicContinuation.SliceInequalities
public import TruthMines.Results.VacuumCumulativeContinuation.Radial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Outgoing flux on the larger cone for every weighted wave current -/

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

variable {g : Sym2Field4} {U : Set V} {p : V} {t R Λ : ℝ}
  {F : Current} {f k : V → ℝ}
def sliceDensity (g : Sym2Field4) (p : V) := density g p * (admLapse4 g p)⁻¹

def waveDensity (g : Sym2Field4) (r : ℕ) (w : V → ℝ) (p : V) :=
  sliceDensity g p * (w p * mag g (r+1) p ^ 2)

def waveEnergy (g : Sym2Field4) (r : ℕ) (w : V → ℝ) (t : ℝ) := cut t (waveDensity g r w)

def waveCurrent (g : Sym2Field4) (r : ℕ) (w : V → ℝ) := attach w (waveFlow g r)

theorem weighted_density (g : Sym2Field4) (F : Current) (w : V → ℝ) (i : Idx) (p : V) :
    densitize g (attach w F) i p = density g p * w p * inChart g p (F p) i := by
  simp only [densitize,vector,attach,inChart,Finset.mul_sum,mul_left_comm (adapted g p _ i)
    (w p),mul_assoc]

theorem wave_slice (g : Sym2Field4) (r : ℕ) (w : V → ℝ) :
    densitize g (waveCurrent g r w) 0 = waveDensity g r w := by
  funext p
  rw [waveCurrent,weighted_density,inChart_time,waveFlow,pulse_time,waveDensity,mag,sliceDensity]
  ring

theorem angle_le {v : Direction} (hf : ‖velocity v‖ ≤ v 0) (om : Sphere) :
    |∑ i : J, (om : Vec3) i * v i.succ| ≤ v 0 := by
  have hn : ‖(om : Vec3)‖ = 1 := by simp
  refine le_trans ?_ hf
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => (om : Vec3) i) (fun i => v i.succ)).trans_eq ?_
  rw [vec_sq,hn,one_pow,one_mul,← vec_sq]
  rfl

theorem wave_out (b : Patch g U R Λ) (ht : t ∈ times R)
    (r : ℕ) (hw : ∀ om, 0 ≤ f (rim t om)) :
    0 ≤ boundary (densitize g (waveCurrent g r f)) t := by
  apply mul_nonneg (by positivity)
  apply integral_nonneg
  intro om
  let p := rim t om
  let v := inChart g p (waveFlow g r p)
  have hp := rim_mem ht om
  have hc : causal (g p) v := pulse_causal b.geo (b.mem hp) (b.lapse_pos hp) _
  have he := abs_le.mp (angle_le (b.margin.fast _ hp _ hc) om)
  change 0 ≤ rimTerm _ _ _
  simp only [rimTerm,waveCurrent,weighted_density]
  have hs : 0 ≤ v 0 + 1/2*(∑ i : J, (om : Vec3) i * v i.succ) := by
    linarith only [hc.1,he.1]
  refine (mul_nonneg (mul_nonneg (density_nn g p) (hw om)) hs).trans_eq ?_
  rw [mul_add]
  refine congrArg (density g p * f p * v 0 + ·) ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by unfold v p; ring

theorem onCut.wave (b : Patch g U R Λ) (ht : t ∈ times R) (r : ℕ)
    (h : ∀ x ∈ ball t, ContDiffAt ℝ 1 f (point t x)) : onCut t (waveCurrent g r f) :=
  fun x hx => (SmoothAt.from_step (pulse_step b.geo (b.mem (point_outer ht hx)) r 0)).attach (h x hx)

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
