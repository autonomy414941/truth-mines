import TruthMines.BoussinesqPlaneBlowup.OrbitInverse
import TruthMines.BoussinesqPlaneBlowup.GreenOperator
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Banach spaces with translations, and their smooth vectors

The translations are indexed by `Shifts = ℝ × ℝ × ℝ`: two label variables and one fast phase. An
element `x` is smooth if its orbit `v ↦ shift v x` is smooth. The analytic norm of `x` is the
analytic norm of its orbit.
-/

set_option autoImplicit false

open Finset
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

/-- Translations in two label variables and one phase. -/
abbrev Shifts := ℝ × ℝ × ℝ

/-- A normed space with an isometric linear action of the translations. -/
class Shift (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] where
  /-- Translation by a vector. -/
  shift : Shifts → B →ₗᵢ[ℝ] B
  shift_zero : ∀ x, shift 0 x = x
  shift_add : ∀ v w x, shift (v + w) x = shift v (shift w x)

export Shift (shift shift_zero shift_add)

variable {B B₁ B₂ B₃ : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Shift B₁]
  [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [Shift B₂]
  [NormedAddCommGroup B₃] [NormedSpace ℝ B₃] [Shift B₃]

/-- The orbit of a vector. -/
def orb (x : B) (v : Shifts) : B := shift v x

/-- Vectors with a smooth orbit. -/
def IsSmooth (x : B) : Prop := ContDiff ℝ ∞ (orb x)

/-- The analytic norm of a vector. -/
noncomputable def anorm (ρ : ℝ≥0) (x : B) : ℝ≥0∞ := orbitNorm ρ (orb x)

/-- The derivative of the orbit in a direction. -/
noncomputable def dir (e : Shifts) (x : B) : B := fderiv ℝ (orb x) 0 e

theorem orb_zero (x : B) : orb x 0 = x := shift_zero x

theorem orb_add (x : B) (v w : Shifts) : orb x (v + w) = shift v (orb x w) := shift_add v w x

theorem norm_orb (x : B) (v : Shifts) : ‖orb x v‖ = ‖x‖ := (shift v).norm_map x

theorem orb_map (L : B₁ →L[ℝ] B₂) (hL : ∀ v x, L (shift v x) = shift v (L x)) (x : B₁) :
    orb (L x) = fun v => L (orb x v) := funext fun v => (hL v x).symm

theorem orb_map₂ (L : B₁ →L[ℝ] B₂ →L[ℝ] B₃)
    (hL : ∀ v x y, L (shift v x) (shift v y) = shift v (L x y)) (x : B₁) (y : B₂) :
    orb (L x y) = fun v => L (orb x v) (orb y v) := funext fun v => (hL v x y).symm

theorem orb_add_vec (x y : B) : orb (x + y) = fun v => orb x v + orb y v :=
  funext fun v => map_add (shift v) x y

theorem orb_sub_vec (x y : B) : orb (x - y) = fun v => orb x v - orb y v :=
  funext fun v => map_sub (shift v) x y

theorem orb_neg_vec (x : B) : orb (-x) = fun v => -orb x v := funext fun v => map_neg (shift v) x

theorem orb_smul_vec (c : ℝ) (x : B) : orb (c • x) = fun v => c • orb x v :=
  funext fun v => map_smul (shift v) c x

theorem isSmooth_zero : IsSmooth (0 : B) := by
  have h : orb (0 : B) = fun _ => 0 := funext fun v => map_zero (shift v)
  rw [IsSmooth, h]; exact contDiff_const

namespace IsSmooth

theorem add {x y : B} (hx : IsSmooth x) (hy : IsSmooth y) : IsSmooth (x + y) := by
  rw [IsSmooth, orb_add_vec]; exact ContDiff.add hx hy

theorem sub {x y : B} (hx : IsSmooth x) (hy : IsSmooth y) : IsSmooth (x - y) := by
  rw [IsSmooth, orb_sub_vec]; exact ContDiff.sub hx hy

theorem neg {x : B} (hx : IsSmooth x) : IsSmooth (-x) := by
  rw [IsSmooth, orb_neg_vec]; exact ContDiff.neg hx

theorem smul (c : ℝ) {x : B} (hx : IsSmooth x) : IsSmooth (c • x) := by
  rw [IsSmooth, orb_smul_vec]; exact contDiff_const.smul hx

theorem map (L : B₁ →L[ℝ] B₂) (hL : ∀ v x, L (shift v x) = shift v (L x)) {x : B₁}
    (hx : IsSmooth x) : IsSmooth (L x) := by
  rw [IsSmooth, orb_map L hL]; exact L.contDiff.comp hx

theorem map₂ (L : B₁ →L[ℝ] B₂ →L[ℝ] B₃)
    (hL : ∀ v x y, L (shift v x) (shift v y) = shift v (L x y)) {x : B₁} {y : B₂}
    (hx : IsSmooth x) (hy : IsSmooth y) : IsSmooth (L x y) := by
  rw [IsSmooth, orb_map₂ L hL]; exact (L.contDiff.comp hx).clm_apply hy

theorem hasFDerivAt {x : B} (hx : IsSmooth x) (v : Shifts) :
    HasFDerivAt (orb x) (fderiv ℝ (orb x) v) v :=
  (ContDiff.differentiable hx (by simp)).differentiableAt.hasFDerivAt

/-- The derivative at any point is a translate of the derivative at zero. -/
theorem orb_dir {x : B} (hx : IsSmooth x) (e : Shifts) :
    orb (dir e x) = fun v => fderiv ℝ (orb x) v e := by
  funext v
  have h1 : HasFDerivAt (fun w => orb x (v + w)) (fderiv ℝ (orb x) v) 0 := by
    have h2 := (hx.hasFDerivAt (v + 0)).comp (0 : Shifts) ((hasFDerivAt_id (0 : Shifts)).const_add v)
    rw [add_zero] at h2
    exact h2
  have h3 : HasFDerivAt (fun w => orb x (v + w))
      ((shift v).toContinuousLinearMap.comp (fderiv ℝ (orb x) 0)) 0 := by
    have h4 : (fun w => orb x (v + w)) = fun w => (shift v).toContinuousLinearMap (orb x w) :=
      funext fun w => orb_add x v w
    rw [h4]
    exact (shift v).toContinuousLinearMap.hasFDerivAt.comp (0 : Shifts) (hx.hasFDerivAt 0)
  rw [h1.unique h3]
  rfl

theorem dir {x : B} (hx : IsSmooth x) (e : Shifts) : IsSmooth (dir e x) := by
  rw [IsSmooth, hx.orb_dir]
  exact (ContDiff.fderiv_right hx (by simp)).clm_apply contDiff_const

end IsSmooth

theorem dir_eq {x : B} {L : Shifts →L[ℝ] B} (h : HasFDerivAt (orb x) L 0) (e : Shifts) :
    dir e x = L e := by rw [dir, h.fderiv]

theorem dir_add {x y : B} (hx : IsSmooth x) (hy : IsSmooth y) (e : Shifts) :
    dir e (x + y) = dir e x + dir e y :=
  dir_eq (L := fderiv ℝ (orb x) 0 + fderiv ℝ (orb y) 0)
    (by rw [orb_add_vec]; exact (hx.hasFDerivAt 0).add (hy.hasFDerivAt 0)) e

theorem dir_sub {x y : B} (hx : IsSmooth x) (hy : IsSmooth y) (e : Shifts) :
    dir e (x - y) = dir e x - dir e y :=
  dir_eq (L := fderiv ℝ (orb x) 0 - fderiv ℝ (orb y) 0)
    (by rw [orb_sub_vec]; exact (hx.hasFDerivAt 0).sub (hy.hasFDerivAt 0)) e

theorem dir_neg {x : B} (hx : IsSmooth x) (e : Shifts) : dir e (-x) = -dir e x :=
  dir_eq (L := -fderiv ℝ (orb x) 0) (by rw [orb_neg_vec]; exact (hx.hasFDerivAt 0).neg) e

theorem dir_smul (c : ℝ) {x : B} (hx : IsSmooth x) (e : Shifts) : dir e (c • x) = c • dir e x :=
  dir_eq (L := c • fderiv ℝ (orb x) 0)
    (by rw [orb_smul_vec]; exact (hx.hasFDerivAt 0).const_smul c) e

theorem dir_zero (e : Shifts) : dir e (0 : B) = 0 := by
  have h : orb (0 : B) = fun _ => 0 := funext fun v => map_zero (shift v)
  exact dir_eq (L := 0) (by rw [h]; exact hasFDerivAt_const (0 : B) (0 : Shifts)) e

theorem dir_map (L : B₁ →L[ℝ] B₂) (hL : ∀ v x, L (shift v x) = shift v (L x)) {x : B₁}
    (hx : IsSmooth x) (e : Shifts) : dir e (L x) = L (dir e x) :=
  dir_eq (L := L.comp (fderiv ℝ (orb x) 0))
    (by rw [orb_map L hL]; exact L.hasFDerivAt.comp (0 : Shifts) (hx.hasFDerivAt 0)) e

/-- The product rule. -/
theorem dir_map₂ (L : B₁ →L[ℝ] B₂ →L[ℝ] B₃)
    (hL : ∀ v x y, L (shift v x) (shift v y) = shift v (L x y)) {x : B₁} {y : B₂}
    (hx : IsSmooth x) (hy : IsSmooth y) (e : Shifts) :
    dir e (L x y) = L (dir e x) y + L x (dir e y) := by
  have h := (L.hasFDerivAt.comp (0 : Shifts) (hx.hasFDerivAt 0)).clm_apply (hy.hasFDerivAt 0)
  have h' := (dir_eq (x := L x y) (by rw [orb_map₂ L hL]; exact h) e)
  rw [h']
  simp only [orb_zero, Function.comp_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, dir]
  exact add_comm _ _

/-- Derivatives commute. -/
theorem dir_comm {x : B} (hx : IsSmooth x) (e e' : Shifts) :
    dir e (dir e' x) = dir e' (dir e x) := by
  have h1 : ∀ a b : Shifts, dir a (dir b x) = fderiv ℝ (fderiv ℝ (orb x)) 0 a b := by
    intro a b
    have h2 : DifferentiableAt ℝ (fderiv ℝ (orb x)) 0 :=
      (ContDiff.fderiv_right (m := ∞) hx (by simp)).differentiable (by simp) 0
    change fderiv ℝ (orb (dir b x)) 0 a = _
    rw [hx.orb_dir, fderiv_clm_apply h2 (differentiableAt_const b)]
    simp
  rw [h1, h1]
  exact (ContDiffAt.isSymmSndFDerivAt (ContDiff.contDiffAt hx) (by simp)) e e'

theorem dir_add_left (e e' : Shifts) (x : B) : dir (e + e') x = dir e x + dir e' x :=
  map_add (fderiv ℝ (orb x) 0) e e'

theorem dir_smul_left (c : ℝ) (e : Shifts) (x : B) : dir (c • e) x = c • dir e x :=
  map_smul (fderiv ℝ (orb x) 0) c e

section Norm

theorem anorm_mono {ρ' ρ : ℝ≥0} (h : ρ' ≤ ρ) (x : B) : anorm ρ' x ≤ anorm ρ x :=
  orbitNorm_mono h _

theorem enorm_le_anorm (ρ : ℝ≥0) (x : B) : ‖x‖ₑ ≤ anorm ρ x := by
  have h := enorm_le_orbitNorm ρ (orb x)
  rwa [orb_zero] at h

theorem anorm_add_le (ρ : ℝ≥0) {x y : B} (hx : IsSmooth x) (hy : IsSmooth y) :
    anorm ρ (x + y) ≤ anorm ρ x + anorm ρ y := by
  rw [anorm, orb_add_vec]; exact orbitNorm_add_le ρ hx hy

theorem anorm_sub_le (ρ : ℝ≥0) {x y : B} (hx : IsSmooth x) (hy : IsSmooth y) :
    anorm ρ (x - y) ≤ anorm ρ x + anorm ρ y := by
  rw [anorm, orb_sub_vec]; exact orbitNorm_sub_le ρ hx hy

theorem anorm_neg (ρ : ℝ≥0) (x : B) : anorm ρ (-x) = anorm ρ x := by
  rw [anorm, orb_neg_vec]; exact orbitNorm_neg ρ _

theorem anorm_map_le (ρ : ℝ≥0) (L : B₁ →L[ℝ] B₂) (hL : ∀ v x, L (shift v x) = shift v (L x))
    {x : B₁} (hx : IsSmooth x) : anorm ρ (L x) ≤ ‖L‖ₑ * anorm ρ x := by
  rw [anorm, orb_map L hL]; exact orbitNorm_clm_comp_le ρ L hx

theorem anorm_map₂_le (ρ : ℝ≥0) (L : B₁ →L[ℝ] B₂ →L[ℝ] B₃)
    (hL : ∀ v x y, L (shift v x) (shift v y) = shift v (L x y)) {x : B₁} {y : B₂}
    (hx : IsSmooth x) (hy : IsSmooth y) : anorm ρ (L x y) ≤ ‖L‖ₑ * anorm ρ x * anorm ρ y := by
  rw [anorm, orb_map₂ L hL]; exact orbitNorm_bilin_le ρ L hx hy

theorem anorm_dir_le {ρ' σ ρ : ℝ≥0} (hσ : 0 < σ) (hρ : ρ' + σ ≤ ρ) {x : B} (hx : IsSmooth x)
    (e : Shifts) : anorm ρ' (dir e x) ≤ (‖e‖₊ / σ : ℝ≥0) * anorm ρ x := by
  rw [anorm, hx.orb_dir]; exact orbitNorm_fderiv_le hσ hρ _ hx e

theorem anorm_smul_le (ρ : ℝ≥0) (c : ℝ) {x : B} (hx : IsSmooth x) :
    anorm ρ (c • x) ≤ ‖c‖ₑ * anorm ρ x := by
  have h := orbitNorm_clm_comp_le ρ (c • ContinuousLinearMap.id ℝ B) hx
  rw [anorm, orb_smul_vec]
  refine h.trans ?_
  change _ ≤ ‖c‖ₑ * orbitNorm ρ (orb x)
  gcongr
  calc ‖c • ContinuousLinearMap.id ℝ B‖ₑ ≤ ‖c‖ₑ * ‖ContinuousLinearMap.id ℝ B‖ₑ := by
        rw [enorm_smul]
    _ ≤ ‖c‖ₑ * 1 := by gcongr; exact enorm_clm_id_le
    _ = _ := mul_one _

end Norm

end TruthMines.BoussinesqPlaneBlowup
