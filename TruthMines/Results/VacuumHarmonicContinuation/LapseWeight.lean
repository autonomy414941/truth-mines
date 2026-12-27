module

public import TruthMines.Results.VacuumHarmonicContinuation.EnergyRate
public import TruthMines.Results.VacuumHarmonicContinuation.Primitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrating the loss along the time coordinate -/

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
  {f : ℝ → ℝ} {a : ℝ}
def offset (g : Sym2Field4) (R : ℝ) (f : ℝ → ℝ) (p : V) :=
  logN g p + Past.primitive (-R) f (p 0)

def tilt (g : Sym2Field4) (R : ℝ) (f : ℝ → ℝ) (a : ℝ) (p : V) :=
  Real.exp (-a * offset g R f p)

theorem tilt_pos (g : Sym2Field4) (R : ℝ) (f : ℝ → ℝ) (a : ℝ) (p : V) :
    0 < tilt g R f a p := Real.exp_pos _

theorem time_rate (g : Sym2Field4) (hf : ContinuousOn f (times R))
    (hp : p 0 ∈ times R) (d : Idx) :
    Rate g p d (fun q => Past.primitive (-R) f (q 0))
      (adapted g p d 0 * f (p 0)) := by
  have ha := hp.1.trans_lt hp.2
  have hh := (Past.primitive_smooth ha hf).contDiffAt (Iio_mem_nhds hp.2)
  have he := (Past.primitive_at hf hp).comp_hasFDerivAt p (coordCLM4 0).hasFDerivAt
  refine ⟨hh.comp p (coordCLM4 0).contDiff.contDiffAt,?_⟩
  change derivAlong g p d (Past.primitive (-R) f ∘ coordCLM4 0) = _
  simp only [derivAlong,pderivE4,he.fderiv,smul_apply,smul_eq_mul]
  simp [coordCLM4,basisE4,EuclideanSpace.single]

namespace Patch

variable (b : Patch g U R Λ) (hp : p ∈ outer R) (hf : ContinuousOn f (times R))
include b hp hf

theorem tilt_rate (a : ℝ) (d : Idx) :
    Rate g p d (tilt g R f a)
      (tilt g R f a p * (-a * (derivAlong g p d (logN g) + adapted g p d 0 * f (p 0)))) := by
  have hd := along_lapse b.geo (b.mem hp) (b.lapse_pos hp) d
  rw [hd.rate]
  exact along_exp ((hd.add (time_rate g hf ⟨hp.1,hp.2.1⟩ d)).scale (-a))

theorem tilt_slope (a : ℝ) (v : Direction) :
    slope v (tilt g R f a) p = tilt g R f a p *
      (-a * (slope v (logN g) p + v 0 * f (p 0))) := by
  rw [slope_frame b.geo (b.mem hp),slope_frame b.geo (b.mem hp)]
  have he : v 0 * f (p 0) = ∑ i, frameVec g p v i * (adapted g p i 0 * f (p 0)) := by
    rw [b.geo.recover (b.mem hp) v 0,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [he,← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(b.tilt_rate hp hf a i).rate]
  ring

theorem tilt_cont (a : ℝ) :
    ContDiffAt ℝ 1 (tilt g R f a) p := (b.tilt_rate hp hf a 0).regular

end Patch

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
