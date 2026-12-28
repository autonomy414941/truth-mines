module

public import TruthMines.Results.VacuumHarmonicContinuation.VolumeBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform size of the logarithmic multiplier -/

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

variable {g : Sym2Field4} {U : Set V} {p : V} {t R Λ : ℝ} {f : ℝ → ℝ}
  (b : Data g U R Λ f)
variable {B : ℝ}

namespace Patch

theorem log_bound (a : Patch g U R Λ) (hp : p ∈ outer R) :
    -Λ ≤ logN g p ∧ logN g p ≤ Λ := by
  have hl := a.pos
  have hu := Real.log_le_sub_one_of_pos hl
  have hn := a.lapse_pos hp
  have hi := Real.log_le_log (inv_pos.mpr hl) (a.lower hp)
  rw [Real.log_inv] at hi
  have hd := Real.log_le_log hn (a.upper hp)
  unfold logN
  constructor <;> linarith only [hi,hu,hd]

theorem exp_upper (a : Patch g U R Λ) (hp : p ∈ outer R)
    {q : ℝ → ℝ} (hn : ∀ s ∈ times R, 0 ≤ q s) {c : ℝ} (hc : 0 ≤ c) :
    tilt g R q c p ≤ Real.exp (c*Λ) := by
  apply Real.exp_le_exp.mpr
  have he := Past.primitive_nonneg (show p 0 ∈ times R from ⟨hp.1,hp.2.1⟩) hn
  have hu := (a.log_bound hp).1
  have hf : -offset g R q p ≤ Λ := by unfold offset; linarith only [hu,he]
  rw [neg_mul,← mul_neg]
  exact mul_le_mul_of_nonneg_left hf hc

theorem mass_cont (a : Patch g U R Λ) :
    ContinuousOn (sliceDensity g) (outer R) := by
  have hc : ContinuousOn (fun q => (admLapse4 g q)⁻¹) (outer R) := by
    have he := ((smooth_T a.geo 1 ![0]).continuousOn).mono a.inside
    simpa only [first_T,ite_true] using he
  exact ((density_smooth a.geo).continuousOn.mono a.inside).mul hc

end Patch

def boundedOffset (g : Sym2Field4) (R : ℝ) (f : ℝ → ℝ) (B : ℝ) :=
  ∀ p ∈ outer R, |offset g R f p| ≤ B

namespace Data

include b

theorem offset_bound : ∃ B : ℝ, 1 ≤ B ∧ boundedOffset g R f B := by
  obtain ⟨M,hm⟩ := b.loss.cost
  refine ⟨Λ+|M|,by linarith only [b.big,abs_nonneg M],?_⟩
  intro q hq
  have ht : q 0 ∈ times R := ⟨hq.1,hq.2.1⟩
  have he := Past.primitive_nonneg ht b.loss.nn
  have hv := hm _ ht
  rw [← Past.primitive_eq ht.1] at hv
  have hh := abs_le.mpr (b.log_bound hq)
  exact bound_add hh (by rw [abs_of_nonneg he]; exact hv.trans (le_abs_self _))

theorem slice_weight (h : boundedOffset g R f B) (hp : p ∈ outer R) :
    (Λ^2)⁻¹ * Real.exp (-(lowExponent Λ)*B) ≤ sliceDensity g p * lowWeight g R Λ f p := by
  have hl := b.pos
  refine mul_le_mul (b.space_vol hp).1 (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    (le_trans (by positivity) (b.space_vol hp).1)
  exact mul_le_mul_of_nonpos_left ((le_abs_self _).trans (h _ hp)) (neg_nonpos.mpr b.low_pos.le)

end Data

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
