module
public import TruthMines.Results.MyersPerryRigidity.FlowAction
public import TruthMines.Core.Analysis.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A smooth affine evolution along a complete flow, with an exact composition law. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
namespace Discount

open MeasureTheory
open TruthMines.Core.Analysis

variable {U : Set Vec5} {X : VecField5} {Φ : ℝ → VecField5} {a b : Scalar}

def primitive (f : ℝ → Scalar) (s : ℝ) (x : Vec5) : ℝ :=
  ∫ t in (0:ℝ)..s, f t x

def exponent (Φ : ℝ → VecField5) (a : Scalar) :=
  primitive (fun t x => a (Φ t x))

def offset (Φ : ℝ → VecField5) (a b : Scalar) :=
  primitive (fun t x => Real.exp (exponent Φ a t x) * b (Φ t x))

def step (Φ : ℝ → VecField5) (a b : Scalar) (s : ℝ) (f : Scalar) (x : Vec5) :=
  offset Φ a b s x + Real.exp (exponent Φ a s x) * f (Φ s x)

theorem primitive_rate {f : ℝ → Scalar} {x : Vec5} (hf : Continuous fun t => f t x) (s : ℝ) :
    HasDerivAt (fun t => primitive f t x) (f s x) s :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem primitive_smooth (ho : IsOpen U) {f : ℝ → Scalar}
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × Vec5 => f z.1 z.2) (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Vec5 => primitive f z.1 z.2) (univ ×ˢ U) := by
  let G := fun z : (ℝ × Vec5) × ℝ => f (z.1.1 * z.2) z.1.2
  have hg : ContDiffOn ℝ ∞ G ((univ ×ˢ U) ×ˢ Ioo ((0:ℝ)-1) (1+1)) :=
    hf.comp ((contDiffOn_fst.fst.mul contDiffOn_snd).prodMk contDiffOn_fst.snd)
      (fun _ hz => ⟨mem_univ _,hz.1.2⟩)
  have hh := contDiffOn_intervalIntegral_finiteDim (isOpen_univ.prod ho) zero_le_one one_pos hg
  refine (contDiffOn_fst.smul hh).congr fun z _ => ?_
  have he := intervalIntegral.smul_integral_comp_mul_left (fun t => f t z.2)
    (a := 0) (b := 1) z.1
  change (∫ t in (0:ℝ)..z.1, f t z.2) = z.1 • (∫ t in (0:ℝ)..1, f (z.1*t) z.2)
  simpa only [mul_zero,mul_one] using he.symm

theorem exponent_smooth (d : Flow.Solves X U Φ) (ha : ContDiffOn ℝ ∞ a U) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Vec5 => exponent Φ a z.1 z.2) (univ ×ˢ U) :=
  primitive_smooth d.openSet (ha.comp d.joint (fun _ hz => d.maps _ hz.2))

theorem offset_smooth (d : Flow.Solves X U Φ) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Vec5 => offset Φ a b z.1 z.2) (univ ×ˢ U) :=
  primitive_smooth d.openSet ((exponent_smooth d ha).exp.mul
    (hb.comp d.joint (fun _ hz => d.maps _ hz.2)))

variable {x : Vec5}
theorem path_cont (d : Flow.Solves X U Φ) (ha : ContDiffOn ℝ ∞ a U) (hx : x ∈ U) :
    Continuous (fun s => a (Φ s x)) :=
  ha.continuousOn.comp_continuous
    (continuous_iff_continuousAt.mpr fun s => (d.ode x hx s).continuousAt) (fun s => d.maps s hx)

theorem exponent_rate (d : Flow.Solves X U Φ) (ha : ContDiffOn ℝ ∞ a U)
    (hx : x ∈ U) (s : ℝ) :
    HasDerivAt (fun t => exponent Φ a t x) (a (Φ s x)) s :=
  primitive_rate (path_cont d ha hx) s

theorem within_cont (d : Flow.Solves X U Φ) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hx : x ∈ U) :
    Continuous (fun t => Real.exp (exponent Φ a t x) * b (Φ t x)) :=
  (continuous_iff_continuousAt.mpr fun s => (exponent_rate d ha hx s).continuousAt).rexp.mul
    (path_cont d hb hx)

theorem offset_rate (d : Flow.Solves X U Φ) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hx : x ∈ U) (s : ℝ) :
    HasDerivAt (fun t => offset Φ a b t x) (Real.exp (exponent Φ a s x) * b (Φ s x)) s :=
  primitive_rate (within_cont d ha hb hx) s

end Discount

end TruthMines.Results.MyersPerryRigidity
