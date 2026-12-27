module

public import TruthMines.Results.VacuumCurvatureContinuation.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The remaining displacement of the central line -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
namespace Radial

variable {g : Tensor} {E : Tetrad} {R Λ M t b : ℝ}

theorem remaining_norm (c : Control g E R Λ M) (ht : -R ≤ t) (htb : t ≤ b) (hb : b ≤ 0) :
    ‖remaining g E b t‖ ≤ 2*M*(b-t) := by
  rw [← abs_of_nonneg (sub_nonneg.mpr htb)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro s hs
  rw [Set.uIoc_of_le htb] at hs
  exact tangent_bound c ⟨ht.trans hs.1.le,hs.2.trans hb⟩

theorem remaining_time (c : Control g E R Λ M) (h : Facing g E R Λ)
    (ht : -R ≤ t) (htb : t ≤ b) (hb : b ≤ 0) :
    Λ⁻¹ * (b-t) ≤ remaining g E b t 0 := by
  let L : V →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hi := tangent_int c ht htb hb
  have he : IntervalIntegrable (fun s => L (tangent g E s)) volume t b :=
    ⟨L.integrable_comp hi.1,L.integrable_comp hi.2⟩
  have hs := intervalIntegral.integral_mono_on htb (intervalIntegrable_const (c := Λ⁻¹)) he
    (fun s hs => tangent_min c.data h ⟨ht.trans hs.1,hs.2.trans hb⟩)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm,L.intervalIntegral_comp_comm hi] at hs
  exact hs

theorem remaining_pos (c : Control g E R Λ M) (h : Facing g E R Λ)
    (ht : t ∈ Time.span R) : 0 < remaining g E 0 t 0 :=
  lt_of_lt_of_le (mul_pos (inv_pos.mpr c.data.positive) (sub_pos.mpr ht.2))
    (remaining_time c h ht.1 ht.2.le le_rfl)

theorem tangent_regular (h : Data g E R Λ) :
    ContDiffOn ℝ ∞ (tangent g E) (Ioo (-R) 0) :=
  fun _ ht => (tangent_smooth h ⟨ht.1.le,ht.2⟩).contDiffWithinAt

theorem remaining_rate (c : Control g E R Λ M) (ht : t ∈ Ioo (-R) 0)
    (htb : t ≤ b) (hb : b ≤ 0) :
    HasDerivAt (remaining g E b) (-tangent g E t) t :=
  intervalIntegral.integral_hasDerivAt_left (tangent_int c ht.1.le htb hb)
    ((tangent_regular c.data).continuousOn.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (tangent_smooth c.data ⟨ht.1.le,ht.2⟩).continuousAt

theorem remaining_smooth (c : Control g E R Λ M) :
    ContDiffOn ℝ ∞ (remaining g E 0) (Ioo (-R) 0) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun _ h => (remaining_rate c h h.2.le le_rfl).differentiableAt.differentiableWithinAt,
    (tangent_regular c.data).neg.congr fun _ h =>
      (remaining_rate c h h.2.le le_rfl).deriv⟩

theorem remaining_split (c : Control g E R Λ M) (ht : -R ≤ t) (htb : t ≤ b) (hb : b ≤ 0) :
    remaining g E b t + remaining g E 0 b = remaining g E 0 t :=
  intervalIntegral.integral_add_adjacent_intervals
    (tangent_int c ht htb hb) (tangent_int c (ht.trans htb) hb le_rfl)

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
