module

public import TruthMines.Results.SphericalCoupling.Weights

/-!
# Testing a slice by a line function with decay
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalCoupling

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

open TruthMines.SphericalSlicing

namespace Decay

variable {H : ℝ → ℝ} {A : ℝ} (h : Decay H A)

include h

lemma lift_bound (x : ℂ) : |liftLine H x| ≤ A := by
  rw [liftLine]
  split
  · exact h.bound _
  · rw [abs_zero]
    exact h.nn

private lemma between {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hr : 0 < x.re) (hs : 0 < y.re) :
    |liftLine H x - liftLine H y| ≤ 8*A*‖x-y‖ := by
  rw [liftLine, liftLine, ite_eq_left hr, ite_eq_left hs]
  let t := x.im/x.re
  let u := y.im/y.re
  have he : |t-u| * (x.re*y.re) = |x.im*y.re - y.im*x.re| := by
    rw [← abs_of_pos (mul_pos hr hs), ← abs_mul]
    congr 1
    unfold t u
    field_simp
  calc
    _ ≤ |H t - H u| * ((spanWeight t * x.re) * (spanWeight u * y.re)) :=
      le_mul_of_one_le_right (abs_nonneg _)
        (one_le_mul_of_one_le_of_one_le (reach hx hr) (reach hy hs))
    _ = |H t - H u| * (spanWeight t * spanWeight u) * (x.re*y.re) := by ring
    _ ≤ 4*A*|t-u| * (x.re*y.re) :=
      mul_le_mul_of_nonneg_right (h.difference ..) (mul_pos hr hs).le
    _ ≤ _ := by
      rw [mul_assoc (4*A),he]
      linarith [mul_le_mul_of_nonneg_left (chord_bound (y := y) hx) h.nn]

private lemma cross {x y : ℂ} (hx : ‖x‖ = 1) (hr : 0 < x.re) (hs : ¬ 0 < y.re) :
    |liftLine H x - liftLine H y| ≤ 8*A*‖x-y‖ := by
  rw [liftLine,liftLine,ite_eq_left hr,ite_eq_right hs,sub_zero]
  have he := Complex.abs_re_le_norm (x-y)
  rw [Complex.sub_re] at he
  have hd : x.re ≤ ‖x-y‖ := by linarith [le_abs_self (x.re-y.re)]
  refine (le_mul_of_one_le_right (abs_nonneg _) (reach hx hr)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul (h.edge _) hd hr.le h.nn).trans ?_
  linarith [mul_nonneg h.nn (norm_nonneg (x-y))]

lemma lift_lip (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |liftLine H x - liftLine H y| ≤ 8*A*‖x-y‖ := by
  by_cases hr : 0 < x.re
  · by_cases hs : 0 < y.re
    · exact h.between hx hy hr hs
    · exact h.cross hx hr hs
  by_cases hs : 0 < y.re
  · rw [abs_sub_comm,norm_sub_rev]
    exact h.cross hy hs hr
  rw [liftLine,liftLine,ite_eq_right hr,ite_eq_right hs,sub_zero,abs_zero]
  have := h.nn
  positivity

end Decay

lemma lift_normalize (H : ℝ → ℝ) (x : ℂ) :
    extendUnit (liftLine H) (NormedSpace.normalize x) = liftLine H x := by
  by_cases hx : x = 0
  · simp [hx,liftLine]
  have hp := inv_pos.mpr (norm_pos_iff.mpr hx)
  rw [extend_unit _ (NormedSpace.norm_normalize hx)]
  simp only [liftLine,NormedSpace.normalize,Complex.smul_re,Complex.smul_im,smul_eq_mul,
    mul_pos_iff_of_pos_left hp,mul_div_mul_left _ _ hp.ne']

open TruthMines.PhaseOverlap.Frame
open scoped TruthMines.PhaseOverlap.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

local notation "S" => sphere (0 : E) 1
local notation "O" => E ≃ₗᵢ[ℝ] E

namespace Chart

variable (J : Chart E d)

open TruthMines.SphericalSlicing

variable (e : Space d)

def probe (H : ℝ → ℝ) (k : Orth d) (x : S) :=
  if 0 < height J x then H (scalar e k (ratio J x)) else 0

lemma probe_eq (H : ℝ → ℝ) (k : Orth d) (x : S) :
    probe J e H k x = extendUnit (liftLine H) (slice (frame J e k) x) := by
  rw [slice,lift_normalize,liftLine,ratio_identity,real_part]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (μ ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma probe_bound {H : ℝ → ℝ} {A : ℝ} (ha : 0 < A) (h : Decay H A) (k : Orth d) :
    |gap μ ν (probe J e H k)| ≤ 17*A*sliceDist μ ν (frame J e k) := by
  rw [funext (probe_eq J e H k)]
  apply gap_le_transport μ ν (slice_bound _) (by positivity) (extend_zero _)
  intro x y
  simpa only [show A + 2 * (8*A) = 17*A by ring] using
    extend_lip (by positivity : 0 ≤ 8*A) (fun z _ => h.lift_bound z) h.lift_lip x y

end Chart

end TruthMines.SphericalCoupling
