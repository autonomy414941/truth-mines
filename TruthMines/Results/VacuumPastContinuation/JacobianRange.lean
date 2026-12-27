module

public import TruthMines.Results.VacuumPastContinuation.ScaleEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform upper and inverse bounds for the spatial Jacobian -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Travel

variable {O : Optics} {S : Stage O} {G : Guard S} {x y v : Space} {s t r u : ℝ}

open Real

variable {p : ℝ × Space}

namespace Margin
variable (W : Margin G)

def project (p : ℝ × Space) := W.scale p • p.2

def diff (p q : ℝ × Space) :=
  W.scale p • q.2 + (fderiv ℝ W.scale p q) • p.2

theorem project_norm (ht : 0 < p.1) (hx : ‖p.2‖ < S.span) :
    ‖W.project p‖ = W.scale p * ‖p.2‖ := by
  rw [project,norm_smul,Real.norm_of_nonneg (W.scale_pos ht hx).le]

theorem project_diff (ht : 0 < p.1) (hx : ‖p.2‖ < S.span) (q : ℝ × Space) :
    fderiv ℝ W.project p q = W.diff p q := by
  have hd := ((W.scale_smooth ht hx).differentiableAt (by simp)).hasFDerivAt
  exact congrArg (fun L : (ℝ × Space) →L[ℝ] Space => L q) (hd.smul hasFDerivAt_snd).fderiv

def upper (C : SwitchCost) (S : Stage O) := S.amplitude + slopeCost C S

def inverse (C : SwitchCost) (S : Stage O) := (1 + slopeCost C S / S.base) / S.base

theorem upper_pos (C : SwitchCost) (S : Stage O) : 0 < upper C S :=
  add_pos S.amp_pos (slopeCost_pos C S)

theorem inverse_pos (C : SwitchCost) (S : Stage O) : 0 < inverse C S :=
  div_pos (add_pos zero_lt_one (div_pos (slopeCost_pos C S) S.base_pos)) S.base_pos

theorem diff_bound (C : SwitchCost) (ht : 0 < p.1) (hx : ‖p.2‖ < S.span) (q : ℝ × Space) :
    ‖W.diff p q‖ ≤ upper C S * (‖q.2‖ + |q.1|) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (W.scale_pos ht hx).le,
    Real.norm_eq_abs,upper,add_mul]
  exact add_le_add (mul_le_mul (W.scale_range ht hx).2 (le_add_of_nonneg_right (abs_nonneg _))
    (norm_nonneg _) S.amp_pos.le) (W.control C ht hx q)

theorem correction (C : SwitchCost) (ht : 0 < p.1) (hx : ‖p.2‖ < S.span) (v : Space) :
    |fderiv ℝ W.scale p (0,v)| * ‖p.2‖ ≤ slopeCost C S / S.base * ‖W.diff p (0,v)‖ := by
  let L := fderiv ℝ W.scale p
  have h := W.control C ht hx (0,W.diff p (0,v))
  have he : L (0,W.diff p (0,v)) =
      (W.scale p + L (0,p.2)) * L (0,v) := by
    have heq : ((0:ℝ),W.diff p (0,v)) = W.scale p • ((0:ℝ),v) + L (0,v) • ((0:ℝ),p.2) :=
      Prod.ext (by simp) rfl
    rw [heq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  change |L (0,W.diff p (0,v))| * ‖p.2‖ ≤ _ at h
  rw [he,abs_mul,abs_of_pos (S.base_pos.trans_le (W.radial ht hx)),mul_assoc] at h
  simp only [abs_zero,add_zero] at h
  rw [div_mul_eq_mul_div, le_div_iff₀' S.base_pos]
  exact (mul_le_mul_of_nonneg_right (W.radial ht hx)
    (mul_nonneg (abs_nonneg _) (norm_nonneg _))).trans h

theorem inverse_bound (C : SwitchCost) (ht : 0 < p.1) (hx : ‖p.2‖ < S.span) (v : Space) :
    ‖v‖ ≤ inverse C S * ‖W.diff p (0,v)‖ := by
  have h : ‖W.scale p • v‖ ≤ ‖W.diff p (0,v)‖ +
      ‖fderiv ℝ W.scale p (0,v) • p.2‖ := by
    refine le_trans ?_ (norm_sub_le _ _)
    simp [diff]
  rw [norm_smul,Real.norm_of_nonneg (W.scale_pos ht hx).le,norm_smul,Real.norm_eq_abs] at h
  rw [inverse,div_mul_eq_mul_div,le_div_iff₀' S.base_pos,add_mul,one_mul]
  exact (mul_le_mul_of_nonneg_right (W.scale_range ht hx).1 (norm_nonneg _)).trans
    (h.trans (add_le_add le_rfl (W.correction C ht hx v)))

end Margin

end Travel

end TruthMines.Results.VacuumPastContinuation
