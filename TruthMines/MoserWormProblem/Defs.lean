import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Moser's Worm Problem: Core Definitions

Defines unit-length curves (`Worms`), direct rigid-motion covers (`DirectCovers`, i.e. `SE(2)`),
full isometry covers (`CongruentCovers`, i.e. `E(2)`), and the corresponding infimal area
constants, together with half-plane convex polygons and the mirror-symmetry transfer lemma.
-/

noncomputable section

open MeasureTheory

namespace MoserWormProblem

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Construct a point in `Plane` from Cartesian coordinates. -/
def pt (x y : ℝ) : Plane := !₂[x, y]

@[simp] theorem pt_apply_zero (x y : ℝ) : pt x y 0 = x := by simp [pt]
@[simp] theorem pt_apply_one (x y : ℝ) : pt x y 1 = y := by simp [pt]

/-- Unit curves of length at most 1, formalized as ranges of 1-Lipschitz maps `[0, 1] → ℝ²`. -/
def Worms : Set (Set Plane) :=
  {s | ∃ f : Set.Icc (0 : ℝ) 1 → Plane, LipschitzWith 1 f ∧ Set.range f = s}

/-- Sets covering every unit curve under direct rigid motions `SE(2)` (`det = 1`, no reflections). -/
def DirectCovers : Set (Set Plane) :=
  {X | MeasurableSet X ∧ ∀ w ∈ Worms, ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane),
    e.toLinearEquiv.det = 1 ∧ w ⊆ (fun x => e x + v) '' X}

/-- Sets covering every unit curve under general isometries `E(2)` (rotations, translations, reflections). -/
def CongruentCovers : Set (Set Plane) :=
  {X | MeasurableSet X ∧ ∀ w ∈ Worms, ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane),
    w ⊆ (fun x => e x + v) '' X}

/-- Infimal area of a convex direct rigid-motion (`SE(2)`) universal worm cover (Tao's constant `C13a`). -/
noncomputable def convexDirectCoverConstant : ENNReal :=
  sInf {v | ∃ X ∈ DirectCovers, Convex ℝ X ∧ volume X = v}

/-- Infimal area of a (not necessarily convex) direct rigid-motion (`SE(2)`) universal worm cover. -/
noncomputable def directCoverConstant : ENNReal :=
  sInf {v | ∃ X ∈ DirectCovers, volume X = v}

/-- Infimal area of a convex full-isometry (`E(2)`) universal worm cover. -/
noncomputable def convexCongruentCoverConstant : ENNReal :=
  sInf {v | ∃ X ∈ CongruentCovers, Convex ℝ X ∧ volume X = v}

theorem directCovers_subset_congruentCovers : DirectCovers ⊆ CongruentCovers := by
  rintro X ⟨hX, hcov⟩
  refine ⟨hX, fun w hw => ?_⟩
  obtain ⟨e, v, _, hsub⟩ := hcov w hw
  exact ⟨e, v, hsub⟩

/-- Convex polygon defined as a finite intersection of closed half-planes `{x | ⟪n_i, x⟫ ≤ h_i}`. -/
def halfplanePolygon {k : ℕ} (normals : Fin k → Plane) (offsets : Fin k → ℝ) : Set Plane :=
  {x | ∀ i : Fin k, inner ℝ (normals i) x ≤ offsets i}

theorem halfplanePolygon_convex {k : ℕ} (normals : Fin k → Plane) (offsets : Fin k → ℝ) :
    Convex ℝ (halfplanePolygon normals offsets) := by
  intro x hx y hy a b ha hb hab i
  change inner ℝ (normals i) (a • x + b • y) ≤ offsets i
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1 : a * inner ℝ (normals i) x ≤ a * offsets i := mul_le_mul_of_nonneg_left (hx i) ha
  have h2 : b * inner ℝ (normals i) y ≤ b * offsets i := mul_le_mul_of_nonneg_left (hy i) hb
  have h3 : a * offsets i + b * offsets i = offsets i := by
    calc a * offsets i + b * offsets i = (a + b) * offsets i := by ring
    _ = 1 * offsets i := by rw [hab]
    _ = offsets i := one_mul _
  linarith

theorem halfplanePolygon_measurable {k : ℕ} (normals : Fin k → Plane) (offsets : Fin k → ℝ) :
    MeasurableSet (halfplanePolygon normals offsets) := by
  have h : halfplanePolygon normals offsets =
      ⋂ i : Fin k, {x : Plane | inner ℝ (normals i) x ≤ offsets i} := by
    ext x; simp [halfplanePolygon]
  rw [h]
  refine MeasurableSet.iInter fun i => ?_
  exact measurableSet_le (continuous_const.inner continuous_id).measurable measurable_const

/-- Reflection across the x-axis: `(x, y) ↦ (x, -y)`. -/
def reflectX : Plane ≃ₗᵢ[ℝ] Plane :=
  { toLinearEquiv :=
      { toFun := fun p => pt (p 0) (-p 1)
        invFun := fun p => pt (p 0) (-p 1)
        left_inv := fun p => by ext i; fin_cases i <;> simp [pt]
        right_inv := fun p => by ext i; fin_cases i <;> simp [pt]
        map_add' := fun p q => by ext i; fin_cases i <;> simp [pt]; ring
        map_smul' := fun c p => by ext i; fin_cases i <;> simp [pt, mul_neg] }
    norm_map' := fun p => by
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, pt] }

@[simp] theorem reflectX_apply_zero (p : Plane) : reflectX p 0 = p 0 := rfl
@[simp] theorem reflectX_apply_one (p : Plane) : reflectX p 1 = -p 1 := rfl
@[simp] theorem reflectX_reflectX (p : Plane) : reflectX (reflectX p) = p := by
  ext i; fin_cases i <;> simp

theorem reflectX_det : reflectX.toLinearEquiv.det = -1 := by
  rw [Units.ext_iff, LinearEquiv.coe_det, Units.val_neg, Units.val_one]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  have hM : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (reflectX.toLinearEquiv : Plane →ₗ[ℝ] Plane) =
      !![1, 0; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, reflectX, pt]
  rw [hM, Matrix.det_fin_two]
  norm_num

/-- Every linear isometry of `Plane` has determinant `1` or `-1`. -/
theorem linearIsometryEquiv_det_sq (e : Plane ≃ₗᵢ[ℝ] Plane) :
    e.toLinearEquiv.det = 1 ∨ e.toLinearEquiv.det = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let M : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix b b (e.toLinearEquiv : Plane →ₗ[ℝ] Plane)
  have hM : M.transpose * M = 1 := by
    ext i j
    have hij := e.inner_map_map (b i) (b j)
    rw [PiLp.inner_apply, PiLp.inner_apply] at hij
    fin_cases i <;> fin_cases j
    · simpa [M, b, Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply,
        EuclideanSpace.basisFun_repr, Fin.sum_univ_two, mul_comm, sq] using hij
    · simpa [M, b, Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply,
        EuclideanSpace.basisFun_repr, Fin.sum_univ_two, mul_comm] using hij
    · simpa [M, b, Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply,
        EuclideanSpace.basisFun_repr, Fin.sum_univ_two, mul_comm] using hij
    · simpa [M, b, Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply,
        EuclideanSpace.basisFun_repr, Fin.sum_univ_two, mul_comm, sq] using hij
  have hdet : (e.toLinearEquiv.det : ℝ) * (e.toLinearEquiv.det : ℝ) = 1 := by
    rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix b]
    have hd := congrArg Matrix.det hM
    simpa [M, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using hd
  rcases mul_self_eq_one_iff.mp hdet with h | h
  · left; exact Units.ext h
  · right; exact Units.ext h

/-- If `X` is invariant under `reflectX`, then `E(2)` coverage implies `SE(2)` coverage. -/
theorem mirrorSymmetric_directCovers_of_congruentCovers {X : Set Plane}
    (hsym : ∀ x ∈ X, reflectX x ∈ X) (hcov : X ∈ CongruentCovers) : X ∈ DirectCovers := by
  refine ⟨hcov.1, fun w hw => ?_⟩
  obtain ⟨e, v, hsub⟩ := hcov.2 w hw
  rcases linearIsometryEquiv_det_sq e with hdet | hdet
  · exact ⟨e, v, hdet, hsub⟩
  · refine ⟨reflectX.trans e, v, ?_, ?_⟩
    · change (reflectX.toLinearEquiv.trans e.toLinearEquiv).det = 1
      rw [LinearEquiv.det_trans, hdet, reflectX_det]
      norm_num
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hsub hy
      refine ⟨reflectX x, hsym x hx, ?_⟩
      simp [LinearIsometryEquiv.trans_apply]

end MoserWormProblem
