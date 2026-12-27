module

public import TruthMines.Results.VacuumHarmonicContinuation.WaveEstimates
public import TruthMines.Results.VacuumCumulativeContinuation.BackwardSegments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A harmonic region and causal coordinate velocities -/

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

structure Patch (g : Sym2Field4) (U : Set V) (R Λ : ℝ) : Prop where
  geo : Region g U
  wave : waveTime g U
  positive : 0 < R
  big : 2 ≤ Λ
  inside : outer R ⊆ U
  margin : Margin g R Λ

def slope (v : Direction) (f : V → ℝ) (p : V) :=
  ∑ i, v i * pderivE4 i f p

def frameVec (g : Sym2Field4) (p : V) (v : Direction) : Direction :=
  fun i => coeff g p i v

theorem rebuild (h : Region g U) (hp : p ∈ U) (v : Direction) :
    inChart g p (frameVec g p v) = v := by
  funext i
  unfold inChart frameVec
  simp_rw [mul_comm (adapted g p _ i)]
  exact (h.recover hp v i).symm

theorem slope_chart (g : Sym2Field4) (p : V) (v : Direction) (f : V → ℝ) :
    slope (inChart g p v) f p = ∑ i, v i * derivAlong g p i f := by
  unfold slope inChart derivAlong
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem slope_frame (h : Region g U) (hp : p ∈ U) (v : Direction) (f : V → ℝ) :
    slope v f p = ∑ i, frameVec g p v i * derivAlong g p i f := by
  rw [← slope_chart,rebuild h hp v]

variable {R Λ : ℝ} {v : Direction}

namespace Patch

variable (b : Patch g U R Λ) (hp : p ∈ outer R)
include b

theorem pos : 0 < Λ := by linarith only [b.big]

include hp

theorem mem : p ∈ U := b.inside hp

theorem lower : Λ⁻¹ ≤ admLapse4 g p := (b.margin.clock p hp).1

theorem lapse_pos : 0 < admLapse4 g p := (inv_pos.mpr b.pos).trans_le (b.lower hp)

theorem upper : admLapse4 g p ≤ Λ := (b.margin.clock p hp).2

theorem primary (hv : v 0 = 1) : frameVec g p v 0 = admLapse4 g p := by
  have he := inChart_time g p (frameVec g p v)
  rw [rebuild b.geo (b.mem hp),hv] at he
  exact ((inv_mul_eq_one₀ (b.lapse_pos hp).ne').mp he.symm).symm

theorem speeds (hv : v 0 = 1) (hc : causal (g p) v) (i : Idx) :
    |frameVec g p v i| ≤ Λ := by
  have hn := b.lapse_pos hp
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [b.primary hp hv,abs_of_pos hn]
    exact b.upper hp
  have he := b.geo.inChart_norm (b.mem hp) (frameVec g p v)
  rw [rebuild b.geo (b.mem hp),b.primary hp hv] at he
  refine le_trans ?_ (b.upper hp)
  apply (sq_le_sq₀ (abs_nonneg _) hn.le).mp
  rw [sq_abs]
  exact (Finset.single_le_sum (f := fun j : J => frameVec g p v j.succ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (by linarith only [he,hc.2])

theorem transfer (hv : v 0 = 1) (hc : causal (g p) v) {f : V → ℝ} {x : ℝ}
    (hd : ∀ d, |derivAlong g p d f| ≤ x) : |slope v f p| ≤ 4 * (Λ*x) := by
  rw [slope_frame b.geo (b.mem hp)]
  exact sum_abs4 fun i => bound_mul (b.speeds hp hv hc i) (hd i)

theorem vertical : causal (g p) (unitCoord 0) := by
  apply b.margin.slow p hp _ (by simp [unitCoord])
  have he : velocity (unitCoord 0) = 0 := by ext i; simp [velocity,unitCoord]
  rw [he,norm_zero]
  simpa [unitCoord] using (inv_pos.mpr b.pos).le

end Patch

theorem along_vertical {t : ℝ} {x : Vec3} {f : V → ℝ}
    (hf : DifferentiableAt ℝ f (point t x)) :
    HasDerivAt (fun s => f (point s x)) (slope (unitCoord 0) f (point t x)) t := by
  have he : HasDerivAt (fun s => point s x) (basisE4 0) t := by
    simp_rw [point,mkSpacetimePt4_eq_basis_sum]
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (basisE4 0)).add_const
      (∑ i : J, x i • basisE4 i.succ)
  simpa only [slope,unitCoord,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,pderivE4] using!
    hf.hasFDerivAt.comp_hasDerivAt (f := fun s => point s x) t he

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
