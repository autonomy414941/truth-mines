module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Time–space coordinates in the four-dimensional Euclidean chart model

The elementary coordinate operations shared by the continuous Lorentzian
extension charts. The continuous linear equivalence uses Mathlib's
canonical finite-sum/product Euclidean equivalence and its unique-index
equivalence. Its explicit application and inverse functions keep the
coordinate evaluation behavior used by the existing chart arguments.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped ContDiff

namespace TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4

local notation "Vec4" => EuclideanSpace ℝ (Fin 4)
local notation "Vec3" => EuclideanSpace ℝ (Fin 3)

/-- Spatial projection onto the last three coordinates. -/
abbrev spatialProj4 (y : Vec4) : Vec3 := WithLp.toLp 2 (fun i : Fin 3 => y i.succ)

/-- Insert the time coordinate before the three spatial coordinates. -/
abbrev joinTimeSpatial4 (t : ℝ) (x : Vec3) : Vec4 :=
  WithLp.toLp 2 (Fin.cases t (fun i : Fin 3 => x i))

@[simp] lemma spatialProj4_apply (y : Vec4) (i : Fin 3) :
    spatialProj4 y i = y i.succ := rfl

@[simp] lemma joinTimeSpatial4_zero (t : ℝ) (x : Vec3) :
    joinTimeSpatial4 t x 0 = t := rfl

@[simp] lemma joinTimeSpatial4_succ (t : ℝ) (x : Vec3) (i : Fin 3) :
    joinTimeSpatial4 t x i.succ = x i := rfl

@[simp] lemma spatialProj4_joinTimeSpatial4 (t : ℝ) (x : Vec3) :
    spatialProj4 (joinTimeSpatial4 t x) = x := by ext i; rfl

@[simp] lemma joinTimeSpatial4_spatialProj4 (y : Vec4) :
    joinTimeSpatial4 (y 0) (spatialProj4 y) = y := by
  ext i; fin_cases i <;> rfl

@[simp] lemma spatialProj4_zero : spatialProj4 (0 : Vec4) = 0 := by ext i; rfl

@[simp] lemma joinTimeSpatial4_zero_zero : joinTimeSpatial4 0 (0 : Vec3) = 0 := by
  ext i; fin_cases i <;> rfl

private def nativeSplit : Vec4 ≃L[ℝ] (ℝ × Vec3) :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := 3)).trans
    ((PiLp.equivOfUnique (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 => ℝ)).prodCongr
      (ContinuousLinearEquiv.refl ℝ Vec3))

private lemma nativeSplit_apply (y : Vec4) :
    nativeSplit y = (y 0, spatialProj4 y) := by
  apply Prod.ext
  · rfl
  · ext i; fin_cases i <;> rfl

private lemma nativeSplit_symm_apply (p : ℝ × Vec3) :
    nativeSplit.symm p = joinTimeSpatial4 p.1 p.2 := by
  ext i; fin_cases i <;> rfl

/-- Mathlib's canonical splitting, with the explicit old chart coordinate functions. -/
def joinTimeSpatialCLE4 : (ℝ × Vec3) ≃L[ℝ] Vec4 where
  toFun p := joinTimeSpatial4 p.1 p.2
  invFun y := (y 0, spatialProj4 y)
  map_add' p q := by simp only [← nativeSplit_symm_apply, map_add]
  map_smul' c p := by simp only [← nativeSplit_symm_apply, map_smul, RingHom.id_apply]
  left_inv p := by
    change ((joinTimeSpatial4 p.1 p.2) 0, spatialProj4 (joinTimeSpatial4 p.1 p.2)) = p
    rw [← nativeSplit_apply, ← nativeSplit_symm_apply p, nativeSplit.apply_symm_apply]
  right_inv y := by
    change joinTimeSpatial4 (y 0) (spatialProj4 y) = y
    exact joinTimeSpatial4_spatialProj4 y
  continuous_toFun := by
    convert nativeSplit.symm.continuous using 1
    funext p; exact (nativeSplit_symm_apply p).symm
  continuous_invFun := by
    convert nativeSplit.continuous using 1
    funext y; exact (nativeSplit_apply y).symm

lemma continuous_joinTimeSpatial4 :
    Continuous (fun p : ℝ × Vec3 => joinTimeSpatial4 p.1 p.2) :=
  joinTimeSpatialCLE4.continuous

lemma continuous_spatialProj4 : Continuous spatialProj4 :=
  joinTimeSpatialCLE4.symm.continuous.snd

lemma contDiff_joinTimeSpatial4 :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => joinTimeSpatial4 p.1 p.2) :=
  joinTimeSpatialCLE4.contDiff

lemma contDiff_spatialProj4 : ContDiff ℝ (⊤ : ℕ∞) spatialProj4 :=
  (contDiff_snd : ContDiff ℝ (⊤ : ℕ∞) (Prod.snd : ℝ × Vec3 → Vec3)).comp
    joinTimeSpatialCLE4.symm.contDiff

@[simp] lemma spatialProj4_add (u v : Vec4) :
    spatialProj4 (u + v) = spatialProj4 u + spatialProj4 v := rfl

@[simp] lemma spatialProj4_smul (a : ℝ) (v : Vec4) :
    spatialProj4 (a • v) = a • spatialProj4 v := rfl

lemma spatialProj4_linear (a b : ℝ) (u v : Vec4) :
    spatialProj4 (a • u + b • v) = a • spatialProj4 u + b • spatialProj4 v := by
  rw [spatialProj4_add, spatialProj4_smul, spatialProj4_smul]

lemma norm_sq_vec4_split (y : Vec4) :
    ‖y‖ ^ 2 = (y 0) ^ 2 + ‖spatialProj4 y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [Real.norm_eq_abs, sq_abs]

lemma norm_spatialProj4_le (y : Vec4) : ‖spatialProj4 y‖ ≤ ‖y‖ := by
  rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_sq (norm_nonneg (spatialProj4 y))]
  apply Real.sqrt_le_sqrt
  rw [norm_sq_vec4_split]
  nlinarith [sq_nonneg (y 0)]

lemma norm_joinTimeSpatial4_le (y₀ : ℝ) (y' : Vec3) :
    ‖joinTimeSpatial4 y₀ y'‖ ≤ |y₀| + ‖y'‖ := by
  have hnn : 0 ≤ |y₀| + ‖y'‖ := add_nonneg (abs_nonneg y₀) (norm_nonneg y')
  rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq (norm_nonneg (joinTimeSpatial4 y₀ y'))]
  apply Real.sqrt_le_sqrt
  rw [norm_sq_vec4_split, joinTimeSpatial4_zero, spatialProj4_joinTimeSpatial4]
  have hprod : 0 ≤ |y₀| * ‖y'‖ := mul_nonneg (abs_nonneg y₀) (norm_nonneg y')
  nlinarith [sq_abs y₀]

end TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4
