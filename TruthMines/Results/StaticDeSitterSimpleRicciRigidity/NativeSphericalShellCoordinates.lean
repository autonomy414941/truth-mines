/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.Statement
public import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Literal spherical shell coordinates

The radial coordinate is proper distance in the reference shell, regardless of the
warping function. The maps below are the actual inverse parametrizations, including
the two boundary spheres.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

open Set Metric
open scoped RealInnerProductSpace ContDiff

/-- The standard closed cylinder in proper radial distance. -/
abbrev ClosedCylinder3 (L : ℝ) : Type :=
  Icc (0 : ℝ) L × sphere (0 : Euc3) 1

lemma sphere_norm_one (direction : sphere (0 : Euc3) 1) : ‖(direction : Euc3)‖ = 1 := by
  simp

lemma shell_norm_pos {L : ℝ} (x : ShellSet3 L) : 0 < ‖(x : Euc3)‖ :=
  lt_of_lt_of_le zero_lt_one x.property.1

/-- Parametrize the spherical shell by proper distance and a unit direction. -/
def cylinderToShell {L : ℝ} (z : ClosedCylinder3 L) : ShellSet3 L :=
  ⟨(1 + (z.1 : ℝ)) • (z.2 : Euc3), by
    have hpos : 0 ≤ 1 + (z.1 : ℝ) := by linarith [z.1.property.1]
    change 1 ≤ ‖(1 + (z.1 : ℝ)) • (z.2 : Euc3)‖ ∧
      ‖(1 + (z.1 : ℝ)) • (z.2 : Euc3)‖ ≤ 1 + L
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos, sphere_norm_one, mul_one]
    exact ⟨by linarith [z.1.property.1], by linarith [z.1.property.2]⟩⟩

/-- Inverse coordinates: subtract one from the Euclidean radius and normalize
the direction. The shell is bounded away from the singularity at zero. -/
def shellToCylinder {L : ℝ} (x : ShellSet3 L) : ClosedCylinder3 L :=
  (⟨‖(x : Euc3)‖ - 1, by
      exact ⟨by linarith [x.property.1], by linarith [x.property.2]⟩⟩,
    ⟨‖(x : Euc3)‖⁻¹ • (x : Euc3), by
      change dist (‖(x : Euc3)‖⁻¹ • (x : Euc3)) 0 = 1
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (le_of_lt (shell_norm_pos x))),
        inv_mul_cancel₀ (ne_of_gt (shell_norm_pos x))]⟩)

@[simp] lemma cylinderToShell_val {L : ℝ} (z : ClosedCylinder3 L) :
    (cylinderToShell z : Euc3) = (1 + (z.1 : ℝ)) • (z.2 : Euc3) := rfl

@[simp] lemma cylinderToShell_norm {L : ℝ} (z : ClosedCylinder3 L) :
    ‖(cylinderToShell z : Euc3)‖ = 1 + (z.1 : ℝ) := by
  rw [cylinderToShell_val, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [z.1.property.1]), sphere_norm_one, mul_one]

@[simp] lemma shellToCylinder_fst {L : ℝ} (x : ShellSet3 L) :
    ((shellToCylinder x).1 : ℝ) = ‖(x : Euc3)‖ - 1 := rfl

@[simp] lemma shellToCylinder_snd {L : ℝ} (x : ShellSet3 L) :
    ((shellToCylinder x).2 : Euc3) = ‖(x : Euc3)‖⁻¹ • (x : Euc3) := rfl

@[simp] theorem shellToCylinder_cylinderToShell {L : ℝ} (z : ClosedCylinder3 L) :
    shellToCylinder (cylinderToShell z) = z := by
  apply Prod.ext
  · apply Subtype.ext
    rw [shellToCylinder_fst, cylinderToShell_norm]
    ring
  · apply Subtype.ext
    rw [shellToCylinder_snd, cylinderToShell_norm, cylinderToShell_val, smul_smul,
      inv_mul_cancel₀ (by linarith [z.1.property.1]), one_smul]

@[simp] theorem cylinderToShell_shellToCylinder {L : ℝ} (x : ShellSet3 L) :
    cylinderToShell (shellToCylinder x) = x := by
  apply Subtype.ext
  rw [cylinderToShell_val, shellToCylinder_fst, shellToCylinder_snd]
  have h : 1 + (‖(x : Euc3)‖ - 1) = ‖(x : Euc3)‖ := by ring
  rw [h, smul_smul, mul_inv_cancel₀ (ne_of_gt (shell_norm_pos x)), one_smul]

/-- The explicit homeomorphism is valid up to both boundary components. -/
def closedCylinderShellHomeomorph (L : ℝ) : ClosedCylinder3 L ≃ₜ ShellSet3 L where
  toFun := cylinderToShell
  invFun := shellToCylinder
  left_inv := shellToCylinder_cylinderToShell
  right_inv := cylinderToShell_shellToCylinder
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun z : ClosedCylinder3 L =>
      (1 + (z.1 : ℝ)) • (z.2 : Euc3))
    fun_prop
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      fun_prop
    · apply Continuous.subtype_mk
      exact (continuous_subtype_val.norm.inv₀ (fun x => ne_of_gt (shell_norm_pos x))).smul
        continuous_subtype_val

@[simp] theorem closedCylinderShellHomeomorph_inner {L : ℝ} (z : ClosedCylinder3 L) :
    ‖(closedCylinderShellHomeomorph L z : Euc3)‖ = 1 ↔ (z.1 : ℝ) = 0 := by
  change ‖(cylinderToShell z : Euc3)‖ = 1 ↔ _
  rw [cylinderToShell_norm]
  constructor <;> intro h <;> linarith

@[simp] theorem closedCylinderShellHomeomorph_outer {L : ℝ} (z : ClosedCylinder3 L) :
    ‖(closedCylinderShellHomeomorph L z : Euc3)‖ = 1 + L ↔ (z.1 : ℝ) = L := by
  change ‖(cylinderToShell z : Euc3)‖ = 1 + L ↔ _
  rw [cylinderToShell_norm]
  constructor <;> intro h <;> linarith

/-- The differential of the ambient radial parametrization applied to a
radial component and an angular tangent vector. -/
def shellTangent (s a : ℝ) (direction u : Euc3) : Euc3 :=
  a • direction + (1 + s) • u

/-- The actual Euclidean derivative of the radial parametrization. -/
theorem fderiv_shellParam (z w : ℝ × Euc3) :
    fderiv ℝ (fun p : ℝ × Euc3 => (1 + p.1) • p.2) z w =
      shellTangent z.1 w.1 z.2 w.2 := by
  have h₁ : HasFDerivAt (fun p : ℝ × Euc3 => 1 + p.1)
      (ContinuousLinearMap.fst ℝ ℝ Euc3) z :=
    hasFDerivAt_fst.const_add 1
  have h₂ : HasFDerivAt (fun p : ℝ × Euc3 => p.2)
      (ContinuousLinearMap.snd ℝ ℝ Euc3) z := hasFDerivAt_snd
  change fderiv ℝ ((fun p : ℝ × Euc3 => 1 + p.1) • (fun p : ℝ × Euc3 => p.2)) z w = _
  rw [(h₁.smul h₂).fderiv]
  simp [shellTangent, add_comm]

theorem contDiff_shellParam :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Euc3 => (1 + p.1) • p.2) := by
  fun_prop

/-- The two coordinates of the inverse radial parametrization are smooth on
the punctured ambient space. -/
theorem contDiffAt_shellInverse {x : Euc3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun v : Euc3 => (‖v‖ - 1, ‖v‖⁻¹ • v)) x := by
  have hn := contDiffAt_norm ℝ hx (n := (⊤ : ℕ∞))
  exact (hn.sub contDiffAt_const).prodMk ((hn.inv (norm_ne_zero_iff.mpr hx)).smul
    contDiffAt_id)

/-- Exact metric pullback, without making polar coordinates singular at either
end of the proper-distance interval. -/
theorem warpedShellAmbientForm_shellTangent (radSq : ℝ → ℝ)
    {s a b : ℝ} (hs : 0 ≤ s) {direction u v : Euc3}
    (hdirection : ‖direction‖ = 1) (hu : inner ℝ direction u = 0) (hv : inner ℝ direction v = 0) :
    warpedShellAmbientForm radSq ((1 + s) • direction)
      (shellTangent s a direction u) (shellTangent s b direction v) =
      a * b + radSq s * inner ℝ u v := by
  have hr : 0 < 1 + s := by linarith
  have hnorm : ‖(1 + s) • direction‖ = 1 + s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hdirection, mul_one]
  have hself : inner ℝ direction direction = 1 := by
    rw [real_inner_self_eq_norm_sq, hdirection]
    norm_num
  have hu' : inner ℝ u direction = 0 := by rw [real_inner_comm, hu]
  have hsub : 1 + s - 1 = s := by ring
  simp only [warpedShellAmbientForm, shellTangent, hnorm, hsub,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hself, hu, hv, hu', mul_zero, add_zero, zero_add, mul_one]
  field_simp [ne_of_gt hr]
  ring

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
