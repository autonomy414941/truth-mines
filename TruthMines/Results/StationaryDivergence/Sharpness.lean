module

public import TruthMines.Results.StationaryDivergence.Propagation
public import TruthMines.Results.StationaryDivergence.TestFields
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Propagation of the two sharp block conditions from transverse and longitudinal sign tests. -/
@[expose] public noncomputable section
open Set
namespace TruthMines.Results.StationaryDivergence

namespace Plane

namespace Fields

variable {f : Fields} {a b z : Pt} {C : ℝ}

private def errS (f : Fields) (b : Pt) (C : ℝ) (z : Pt) : ℝ :=
  C * f.cost b z - (div (f.xx b) (f.yx b) z + f.P z * div (f.xy b) (f.yy b) z)

private def errW (f : Fields) (b : Pt) (C : ℝ) (z : Pt) : ℝ :=
  C * f.cost b z - div (f.xy b) (f.yy b) z

private theorem div_expand (h : f.Tests a b C) (hz : z ∈ Icc a b) :
    div (f.F b) (f.G b) z =
    (f.xx b z * (grad f.S z).x + f.xy b z * (grad f.D z).x +
      f.yx b z * (grad f.S z).y + f.yy b z * (grad f.D z).y) +
    div (f.xx b) (f.yx b) z * f.S z + div (f.xy b) (f.yy b) z * f.D z := by
  obtain ⟨hxx, hyx, hxy, hyy, _⟩ := h.regular hz
  have s := ((h.rS z hz).differentiableAt one_ne_zero).hasFDerivAt
  have d := ((h.rD z hz).differentiableAt one_ne_zero).hasFDerivAt
  have xx' := ((hxx.differentiableAt one_ne_zero).hasFDerivAt).mul s
  have yx' := ((hyx.differentiableAt one_ne_zero).hasFDerivAt).mul s
  have xy' := ((hxy.differentiableAt one_ne_zero).hasFDerivAt).mul d
  have yy' := ((hyy.differentiableAt one_ne_zero).hasFDerivAt).mul d
  unfold div F G
  rw [(xx'.add xy').fderiv, (yx'.add yy').fderiv]
  simp [grad]
  ring

private theorem pointwise (h : f.Tests a b C) (hz : z ∈ Icc a b) :
    0 ≤ div (f.F b) (f.G b) z + f.errS b C z * f.S z + f.errW b C z * f.W z := by
  have hsum := (f.sample b z).combine (grad f.A z) (grad f.S z) (grad f.D z)
    (C * f.H z) (h.transverse z hz) (h.longitudinal z hz)
  rw [div_expand h hz]
  unfold errS errW
  change 0 ≤ (f.xx b z * _ + f.xy b z * _ + f.yx b z * _ + f.yy b z * _) +
    C * f.H z * f.cost b z at hsum
  simp only [H, W, Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at hsum ⊢
  linarith only [hsum]

theorem Tests.div_lower (h : f.Tests a b C) :
    ∃ K, ∀ z ∈ Icc a b, 0 ≤ div (f.F b) (f.G b) z + K * f.H z := by
  have ha : Regular a b (f.xx b) := fun _ hz => (h.regular hz).1
  have hb : Regular a b (f.yx b) := fun _ hz => (h.regular hz).2.1
  have hc : Regular a b (f.xy b) := fun _ hz => (h.regular hz).2.2.1
  have hd : Regular a b (f.yy b) := fun _ hz => (h.regular hz).2.2.2.1
  have he : Regular a b (f.cost b) := fun _ hz => (h.regular hz).2.2.2.2
  have hs : ContinuousOn (f.errS b C) (Icc a b) :=
    (continuousOn_const.mul he.continuousOn).sub ((ha.div_continuousOn hb).add
      (h.rP.continuousOn.mul (hc.div_continuousOn hd)))
  have hw : ContinuousOn (f.errW b C) (Icc a b) :=
    (continuousOn_const.mul he.continuousOn).sub (hc.div_continuousOn hd)
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hs
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  refine ⟨max A B, fun w hw' => ?_⟩
  have sm : f.errS b C w ≤ max A B := by
    have h' := hA w hw'
    rw [Real.norm_eq_abs] at h'
    exact (le_abs_self _).trans (h'.trans (le_max_left _ _))
  have wm : f.errW b C w ≤ max A B := by
    have h' := hB w hw'
    rw [Real.norm_eq_abs] at h'
    exact (le_abs_self _).trans (h'.trans (le_max_right _ _))
  change 0 ≤ _ + _ * (f.S w + f.W w)
  linarith only [pointwise h hw', mul_le_mul_of_nonneg_right sm (h.s0 w hw'),
    mul_le_mul_of_nonneg_right wm (h.w0 w hw')]

/-- The two directional signs and saturation on two adjacent edges force both
block coefficients to vanish throughout the rectangle. -/
theorem Tests.rigid (h : f.Tests a b C)
    (hl : ∀ y ∈ Icc a.2 b.2, f.S (a.1, y) = 0 ∧ f.D (a.1, y) = 0)
    (hd : ∀ x ∈ Icc a.1 b.1, f.S (x, a.2) = 0 ∧ f.D (x, a.2) = 0)
    (hz : z ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2) : f.S z = 0 ∧ f.D z = 0 := by
  have hab := (inBox hz).1.trans (inBox hz).2
  obtain ⟨_, he⟩ := h.div_lower
  have hs : f.H z = 0 := propagate hab h.smooth_flux.1 h.smooth_flux.2
    (fun w hw => add_nonneg (h.s0 w hw) (h.w0 w hw)) he
    (fun w hw => (f.sample b w).normal (h.diff w hw) _ _)
    (fun y hy => by simp [F, (hl y hy).1, (hl y hy).2])
    (fun x hx => by simp [G, (hd x hx).1, (hd x hx).2]) hz
  change f.S z + f.W z = 0 at hs
  have hs' : f.S z = 0 := by linarith only [hs, h.s0 z (inBox hz), h.w0 z (inBox hz)]
  exact ⟨hs', by simpa [W, hs'] using hs⟩

end Fields

end Plane

end TruthMines.Results.StationaryDivergence
