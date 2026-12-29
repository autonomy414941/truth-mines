module

public import TruthMines.Results.WeylBlackLens.Rotating
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differentiating the angular matrix polynomials
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

set_option backward.isDefEq.respectTransparency false

namespace ExtremeMP

/-- Matrix-valued companion to Diff. -/
def MDiff (f : Plane → Mat) (p : Plane) (a b : Mat) := HasFDerivAt f (jet a b) p

namespace MDiff

variable {p : Plane} {f g : Plane → Mat} {u : Plane → ℝ} {a b c d : Mat} {y x : ℝ}

theorem add (hf : MDiff f p a b) (hg : MDiff g p c d) :
    MDiff (fun q => f q + g q) p (a+c) (b+d) := by
  unfold MDiff at *
  convert hf.add hg using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  simp only [_root_.add_apply,jet_apply]
  module

theorem sub (hf : MDiff f p a b) (hg : MDiff g p c d) :
    MDiff (fun q => f q - g q) p (a-c) (b-d) := by
  unfold MDiff at *
  convert hf.sub hg using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  simp only [_root_.sub_apply,jet_apply]
  module

theorem const (M : Mat) (p : Plane) : MDiff (fun _ => M) p 0 0 := by
  simpa [MDiff,jet] using hasFDerivAt_const (𝕜 := ℝ) M p

theorem smul (hu : Diff u p y x) (hf : MDiff f p a b) :
    MDiff (fun q => u q • f q) p (y • f p + u p • a) (x • f p + u p • b) := by
  unfold MDiff Diff at *
  convert hu.smul hf using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  simp only [_root_.add_apply,ContinuousLinearMap.smulRight_apply,jet_apply,partials_apply,
    _root_.smul_apply]
  module

theorem mul_const (hu : Diff u p y x) (M : Mat) :
    MDiff (fun q => u q • M) p (y • M) (x • M) := by
  simpa only [smul_zero,add_zero] using! smul hu (const M p)

theorem adjust (hf : MDiff f p a b) (ha : a = c) (hb : b = d) : MDiff f p c d :=
  ha ▸ hb ▸ hf

theorem deriv (hf : MDiff f p a b) :
    fderiv ℝ f p (dir 0) = a ∧ fderiv ℝ f p (dir 1) = b := by
  rw [HasFDerivAt.fderiv hf]
  simp [dir,jet_apply]

end MDiff

variable {p : Plane} {f : Plane → ℝ} {a b : ℝ}

theorem Angular.diff (A : Angular) (hf : Diff f p a b) :
    MDiff (fun q => A.val (f q)) p (a • A.slope (f p)) (b • A.slope (f p)) := by
  apply (((MDiff.const A.c₀ p).add (MDiff.mul_const hf A.c₁)).add
    (MDiff.mul_const hf.square A.c₂)).adjust <;> unfold Angular.slope <;> module

theorem Angular.slope_diff (A : Angular) (hf : Diff f p a b) :
    MDiff (fun q => A.slope (f q)) p ((2*a) • A.c₂) ((2*b) • A.c₂) := by
  have h : Diff (fun q => 2*f q) p (2*a) (2*b) := by
    simpa only [two_mul] using hf.add hf
  simpa only [zero_add] using! (MDiff.const A.c₁ p).add (MDiff.mul_const h A.c₂)

theorem diff_H (hf : Diff f p a b) (h : 0 < f p) :
    Diff (fun q => H (f q)) p (-(H (f p)^2)*a) (-(H (f p)^2)*b) := by
  have hc : Diff (fun _ => 1) p 0 0 := by
    simpa [Diff,partials] using hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) p
  have hg : Diff (fun q => f q + 2) p a b := HasFDerivAt.add_const _ hf
  unfold H
  convert hc.div hg (by positivity) using 1 <;> field_simp <;> ring

end ExtremeMP

/-! ## The metric and current differentials at every interior point -/

namespace ExtremeMP

variable {p : Plane} {a b c d : ℝ} {r t : Plane → ℝ}

theorem spin_diff (hr : Diff r p a b) (ht : Diff t p c d) (h : 0 < r p) :
    MDiff (fun q => G (r q) (t q)) p
      (a • Gr (r p) (t p) + c • Gt (r p) (t p))
      (b • Gr (r p) (t p) + d • Gt (r p) (t p)) := by
  have h₂ : Diff (fun q => r q + 2) p a b := HasFDerivAt.add_const _ hr
  apply ((MDiff.const clock p |>.add (MDiff.smul h₂.half
    ((MDiff.const D p).add (MDiff.mul_const ht E)))).add
      (MDiff.smul (diff_H hr h) (spin.diff ht))).adjust <;> unfold Gr Gt <;> module

theorem radial_diff (hr : Diff r p a b) (ht : Diff t p c d) (h : 0 < r p) :
    MDiff (fun q => P (r q) (t q)) p
      (a • Pr (r p) (t p) + c • Pt (r p) (t p))
      (b • Pr (r p) (t p) + d • Pt (r p) (t p)) := by
  have h₂ : Diff (fun q => r q - 2) p a b := HasFDerivAt.sub_const _ hr
  apply (((MDiff.mul_const h₂ D).add (column.diff ht)).add
    (MDiff.smul (diff_H hr h) (drag.slope_diff ht))).adjust <;> unfold Pr Pt <;> module

/-- The angular derivative is the negative of Pr. -/
theorem angular_diff (hr : Diff r p a b) (ht : Diff t p c d) (h : 0 < r p) :
    MDiff (fun q => Q (r q) (t q)) p
      (a • Qr (r p) (t p) - c • Pr (r p) (t p))
      (b • Qr (r p) (t p) - d • Pr (r p) (t p)) := by
  apply (((MDiff.const E p).sub (MDiff.mul_const ht D)).add
    (MDiff.smul (diff_H hr h).square (drag.diff ht))).adjust <;> unfold Qr Pr <;> module

theorem spherical (h : rad 0 p ≠ 0) :
    Diff (cs 0) p (-(sn 0 p * cs 0 p) / rad 0 p) (sn 0 p ^ 2 / rad 0 p) ∧
    Diff (sn 0) p (cs 0 p ^ 2 / rad 0 p) (-(sn 0 p * cs 0 p) / rad 0 p) := by
  constructor
  · convert cs_diff h using 1 <;> simp only [sn,cs] <;> field_simp
  · convert sn_diff h using 1 <;> simp only [sn,cs] <;> field_simp

theorem gram_jet (hp : 0 < p.1) : HasFDerivAt field.g
    (jet (p.1⁻¹ • (field.U p * field.g p)) (p.1⁻¹ • (field.V p * field.g p))) p := by
  have hr := rad_open 0 hp
  have he : 1 - cs 0 p ^ 2 = sn 0 p ^ 2 := by linarith [trig hr.ne']
  refine (spin_diff (rad_diff hr.ne') (spherical hr.ne').1 hr).adjust ?_ ?_ <;>
    simp only [field,gram,radial,axial,U,V,sub_mul,add_mul,smul_mul_assoc,polar_radial hr,
      polar_angle hr,he] <;> unfold sn <;> match_scalars <;> field_simp

end ExtremeMP

end

end TruthMines.Results.WeylBlackLens
