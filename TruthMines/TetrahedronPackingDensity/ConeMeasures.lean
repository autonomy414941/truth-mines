import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TruthMines.TetrahedronPackingDensity.Defs
import TruthMines.TetrahedronPackingDensity.TrigAndNumericBounds

/-!
# Orthonormal Frames, Radial Cones, Caps, Central Wedges, and Vertex Solid Angles

This module constructs explicit orthonormal coordinate equivalences `E3 ≃ᵐ ℝ × (ℝ × ℝ)` via the 3D
cross product, defines normalized 3D ball volume `ballFraction` and spherical solid-angle fraction
`coneFraction` (via radial cones in `B₁`, avoiding manifold Hausdorff measure), and proves exact
formulas for:

* open half-space caps (`ballFraction = capVolumeLower r`, `coneFraction = capSurfaceLower r`),
* centered tetrahedral wedges (`ballFraction = coneFraction = dihedralAlpha`), and
* regular-tetrahedron vertex cones (`ballFraction = coneFraction = vertexSolidFraction`) via
  Householder reflection symmetry and 16-cell sign-partition inclusion-exclusion.
-/

set_option autoImplicit false

namespace TruthMines.TetrahedronPackingDensity

open MeasureTheory Measure Set Real intervalIntegral

/-! ## Explicit 3D Cross Product and Orthonormal Linear Isometry Equivalence -/

/-- Explicit 3D cross product on `E3`. -/
def crossVec3 (u v : E3) : E3 :=
  vec3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

lemma inner_crossVec3_left (u v : E3) : @inner ℝ E3 _ (crossVec3 u v) u = 0 := by
  rw [inner_eq]; simp [crossVec3]; ring

lemma inner_crossVec3_right (u v : E3) : @inner ℝ E3 _ (crossVec3 u v) v = 0 := by
  rw [inner_eq]; simp [crossVec3]; ring

lemma norm_sq_crossVec3 (u v : E3) :
    ‖crossVec3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (@inner ℝ E3 _ u v) ^ 2 := by
  rw [norm_sq_eq, norm_sq_eq, norm_sq_eq, inner_eq]
  simp [crossVec3]
  ring

lemma norm_crossVec3_of_orthonormal {u v : E3}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : @inner ℝ E3 _ u v = 0) :
    ‖crossVec3 u v‖ = 1 := by
  have hsq : ‖crossVec3 u v‖ ^ 2 = 1 := by
    rw [norm_sq_crossVec3, hu, hv, huv]; norm_num
  nlinarith [norm_nonneg (crossVec3 u v)]

lemma crossVec3_crossVec3_of_orthonormal {u v : E3}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : @inner ℝ E3 _ u v = 0) :
    crossVec3 v (crossVec3 u v) = u := by
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by rw [← norm_sq_eq, hu, one_pow]
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by rw [← norm_sq_eq, hv, one_pow]
  have huv0 : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by rw [← inner_eq, huv]
  ext i
  fin_cases i
  · dsimp [crossVec3, vec3]; linear_combination u 0 * hv_sq - v 0 * huv0
  · dsimp [crossVec3, vec3]; linear_combination u 1 * hv_sq - v 1 * huv0
  · dsimp [crossVec3, vec3]; linear_combination u 2 * hv_sq - v 2 * huv0

/-- Linear isometry equivalence `E3 ≃ₗᵢ[ℝ] E3` mapping `x` to
`vec3 ⟪u, x⟫ ⟪v, x⟫ ⟪crossVec3 u v, x⟫` for any orthonormal pair `(u, v)`. -/
noncomputable def orthoFrameLIE (u v : E3)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : @inner ℝ E3 _ u v = 0) :
    E3 ≃ₗᵢ[ℝ] E3 := by
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1 = 0 := by
    have := norm_sq_eq u; rw [hu, one_pow] at this; linarith
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - 1 = 0 := by
    have := norm_sq_eq v; rw [hv, one_pow] at this; linarith
  have huv0 : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by rw [← inner_eq, huv]
  let w := crossVec3 u v
  have hw : ‖w‖ = 1 := norm_crossVec3_of_orthonormal hu hv huv
  refine
    { toFun := fun x => vec3 (@inner ℝ E3 _ u x) (@inner ℝ E3 _ v x) (@inner ℝ E3 _ w x)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [vec3, inner_add_right]
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [vec3, inner_smul_right]
      invFun := fun y => y 0 • u + y 1 • v + y 2 • w
      left_inv := fun x => by
        have hd0 : u 0 ^ 2 + v 0 ^ 2 + w 0 ^ 2 - 1 = 0 := by
          dsimp [w, crossVec3, vec3]
          linear_combination (v 1 ^ 2 + v 2 ^ 2) * hu_sq + (1 - u 0 ^ 2) * hv_sq +
            (u 0 * v 0 - u 1 * v 1 - u 2 * v 2) * huv0
        have hd1 : u 1 ^ 2 + v 1 ^ 2 + w 1 ^ 2 - 1 = 0 := by
          dsimp [w, crossVec3, vec3]
          linear_combination (v 2 ^ 2 + v 0 ^ 2) * hu_sq + (1 - u 1 ^ 2) * hv_sq +
            (u 1 * v 1 - u 2 * v 2 - u 0 * v 0) * huv0
        have hd2 : u 2 ^ 2 + v 2 ^ 2 + w 2 ^ 2 - 1 = 0 := by
          dsimp [w, crossVec3, vec3]
          linear_combination (v 0 ^ 2 + v 1 ^ 2) * hu_sq + (1 - u 2 ^ 2) * hv_sq +
            (u 2 * v 2 - u 0 * v 0 - u 1 * v 1) * huv0
        have ho01 : u 0 * u 1 + v 0 * v 1 + w 0 * w 1 = 0 := by
          dsimp [w, crossVec3, vec3]
          linear_combination (-v 0 * v 1) * hu_sq + (-u 0 * u 1) * hv_sq +
            (u 0 * v 1 + u 1 * v 0) * huv0
        have ho12 : u 1 * u 2 + v 1 * v 2 + w 1 * w 2 = 0 := by
          dsimp [w, crossVec3, vec3]
          linear_combination (-v 1 * v 2) * hu_sq + (-u 1 * u 2) * hv_sq +
            (u 1 * v 2 + u 2 * v 1) * huv0
        have ho20 : u 2 * u 0 + v 2 * v 0 + w 2 * w 0 = 0 := by
          dsimp [w, crossVec3, vec3]
          linear_combination (-v 2 * v 0) * hu_sq + (-u 2 * u 0) * hv_sq +
            (u 2 * v 0 + u 0 * v 2) * huv0
        ext i
        fin_cases i
        · change (vec3 (@inner ℝ E3 _ u x) (@inner ℝ E3 _ v x) (@inner ℝ E3 _ w x) 0 • u +
            vec3 (@inner ℝ E3 _ u x) (@inner ℝ E3 _ v x) (@inner ℝ E3 _ w x) 1 • v +
            vec3 (@inner ℝ E3 _ u x) (@inner ℝ E3 _ v x) (@inner ℝ E3 _ w x) 2 • w) 0 = x 0
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3_apply_zero,
            vec3_apply_one, vec3_apply_two, inner_eq]
          linear_combination x 0 * hd0 + x 1 * ho01 + x 2 * ho20
        · change (vec3 (@inner ℝ E3 _ u x) (@inner ℝ E3 _ v x) (@inner ℝ E3 _ w x) 0 • u +
            vec3 (@inner ℝ E3 _ u x) (@inner ℝ E3 _ v x) (@inner ℝ E3 _ w x) 1 • v +
            vec3 (@inner ℝ E3 _ u x) (@inner ℝ E3 _ v x) (@inner ℝ E3 _ w x) 2 • w) 1 = x 1
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3_apply_zero,
            vec3_apply_one, vec3_apply_two, inner_eq]
          linear_combination x 0 * ho01 + x 1 * hd1 + x 2 * ho12
        · change (vec3 (@inner ℝ E3 _ u x) (@inner ℝ E3 _ v x) (@inner ℝ E3 _ w x) 0 • u +
            vec3 (@inner ℝ E3 _ u x) (@inner ℝ E3 _ v x) (@inner ℝ E3 _ w x) 1 • v +
            vec3 (@inner ℝ E3 _ u x) (@inner ℝ E3 _ v x) (@inner ℝ E3 _ w x) 2 • w) 2 = x 2
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3_apply_zero,
            vec3_apply_one, vec3_apply_two, inner_eq]
          linear_combination x 0 * ho20 + x 1 * ho12 + x 2 * hd2
      right_inv := fun y => by
        have hwu : @inner ℝ E3 _ w u = 0 := inner_crossVec3_left u v
        have hwv : @inner ℝ E3 _ w v = 0 := inner_crossVec3_right u v
        have huw : @inner ℝ E3 _ u w = 0 := by rw [real_inner_comm]; exact hwu
        have hvw : @inner ℝ E3 _ v w = 0 := by rw [real_inner_comm]; exact hwv
        have hvu : @inner ℝ E3 _ v u = 0 := by rw [real_inner_comm]; exact huv
        ext i
        fin_cases i <;>
          simp [vec3, inner_add_right, inner_smul_right, hu, hv, hw, huv, hvu, huw, hvw, hwu, hwv]
      norm_map' := fun x => by
        change ‖vec3 (@inner ℝ E3 _ u x) (@inner ℝ E3 _ v x) (@inner ℝ E3 _ w x)‖ = ‖x‖
        have hd0 : u 0 ^ 2 + v 0 ^ 2 + w 0 ^ 2 - 1 = 0 := by
          dsimp [w, crossVec3, vec3]
          linear_combination (v 1 ^ 2 + v 2 ^ 2) * hu_sq + (1 - u 0 ^ 2) * hv_sq +
            (u 0 * v 0 - u 1 * v 1 - u 2 * v 2) * huv0
        have hd1 : u 1 ^ 2 + v 1 ^ 2 + w 1 ^ 2 - 1 = 0 := by
          dsimp [w, crossVec3, vec3]
          linear_combination (v 2 ^ 2 + v 0 ^ 2) * hu_sq + (1 - u 1 ^ 2) * hv_sq +
            (u 1 * v 1 - u 2 * v 2 - u 0 * v 0) * huv0
        have hd2 : u 2 ^ 2 + v 2 ^ 2 + w 2 ^ 2 - 1 = 0 := by
          dsimp [w, crossVec3, vec3]
          linear_combination (v 0 ^ 2 + v 1 ^ 2) * hu_sq + (1 - u 2 ^ 2) * hv_sq +
            (u 2 * v 2 - u 0 * v 0 - u 1 * v 1) * huv0
        have ho01 : u 0 * u 1 + v 0 * v 1 + w 0 * w 1 = 0 := by
          dsimp [w, crossVec3, vec3]
          linear_combination (-v 0 * v 1) * hu_sq + (-u 0 * u 1) * hv_sq +
            (u 0 * v 1 + u 1 * v 0) * huv0
        have ho12 : u 1 * u 2 + v 1 * v 2 + w 1 * w 2 = 0 := by
          dsimp [w, crossVec3, vec3]
          linear_combination (-v 1 * v 2) * hu_sq + (-u 1 * u 2) * hv_sq +
            (u 1 * v 2 + u 2 * v 1) * huv0
        have ho20 : u 2 * u 0 + v 2 * v 0 + w 2 * w 0 = 0 := by
          dsimp [w, crossVec3, vec3]
          linear_combination (-v 2 * v 0) * hu_sq + (-u 2 * u 0) * hv_sq +
            (u 2 * v 0 + u 0 * v 2) * huv0
        have hsq : ‖vec3 (@inner ℝ E3 _ u x) (@inner ℝ E3 _ v x) (@inner ℝ E3 _ w x)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [norm_sq_eq, norm_sq_eq]
          simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two, inner_eq]
          linear_combination x 0 ^ 2 * hd0 + x 1 ^ 2 * hd1 + x 2 ^ 2 * hd2 +
            2 * x 0 * x 1 * ho01 + 2 * x 1 * x 2 * ho12 + 2 * x 2 * x 0 * ho20
        nlinarith [norm_nonneg (vec3 (@inner ℝ E3 _ u x) (@inner ℝ E3 _ v x) (@inner ℝ E3 _ w x)),
          norm_nonneg x] }

lemma orthoFrameLIE_apply (u v : E3) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : @inner ℝ E3 _ u v = 0) (x : E3) :
    orthoFrameLIE u v hu hv huv x =
      vec3 (@inner ℝ E3 _ u x) (@inner ℝ E3 _ v x) (@inner ℝ E3 _ (crossVec3 u v) x) := rfl

/-- For any unit vector `n ∈ E3`, there exists a unit vector `v ∈ E3` orthogonal to `n`. -/
lemma exists_unit_orthog (n : E3) (_hn : ‖n‖ = 1) :
    ∃ v : E3, ‖v‖ = 1 ∧ @inner ℝ E3 _ n v = 0 := by
  by_cases h01 : n 0 ^ 2 + n 1 ^ 2 = 0
  · have hn0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    have hn1 : n 1 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    refine ⟨vec3 1 0 0, ?_, ?_⟩
    · have hsq : ‖vec3 1 0 0‖ ^ 2 = 1 := by rw [norm_sq_eq]; simp
      nlinarith [norm_nonneg (vec3 1 0 0)]
    · rw [inner_eq, hn0, hn1]; simp
  · have hpos : 0 < n 0 ^ 2 + n 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h01)
    let r := √(n 0 ^ 2 + n 1 ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    refine ⟨vec3 (-n 1 / r) (n 0 / r) 0, ?_, ?_⟩
    · have hsq : ‖vec3 (-n 1 / r) (n 0 / r) 0‖ ^ 2 = 1 := by
        rw [norm_sq_eq]; simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
        have hrsq : r ^ 2 = n 0 ^ 2 + n 1 ^ 2 := Real.sq_sqrt hpos.le
        field_simp [hr.ne']; linarith
      nlinarith [norm_nonneg (vec3 (-n 1 / r) (n 0 / r) 0)]
    · rw [inner_eq]; simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]; ring

/-- For any unit vector `n ∈ E3`, there exists an orthonormal pair `(u, v)` with
`crossVec3 u v = n`. -/
lemma exists_orthoPair_cross_eq (n : E3) (hn : ‖n‖ = 1) :
    ∃ u v : E3, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ @inner ℝ E3 _ u v = 0 ∧ crossVec3 u v = n := by
  obtain ⟨u, hu1, hnu⟩ := exists_unit_orthog n hn
  let v := crossVec3 n u
  have hv1 : ‖v‖ = 1 := norm_crossVec3_of_orthonormal hn hu1 hnu
  have huv : @inner ℝ E3 _ u v = 0 := by
    rw [real_inner_comm]; exact inner_crossVec3_right n u
  refine ⟨u, v, hu1, hv1, huv, ?_⟩
  exact crossVec3_crossVec3_of_orthonormal hn hu1 hnu

/-! ## Measure-Preserving Coordinate Equivalence `E3 ≃ᵐ ℝ × (ℝ × ℝ)` -/

/-- Measurable equivalence `(Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ)` sending `f ↦ (f 2, (f 0, f 1))`. -/
def finThreeSplitEquiv : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (@MeasurableEquiv.finTwoArrow ℝ _))

lemma measurePreserving_finThreeSplitEquiv :
    MeasurePreserving finThreeSplitEquiv volume volume := by
  unfold finThreeSplitEquiv
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans ?_
  exact MeasurePreserving.prod (MeasurePreserving.id volume) (volume_preserving_finTwoArrow ℝ)

/-- Measure-preserving coordinate equivalence `E3 ≃ᵐ ℝ × (ℝ × ℝ)` sending `x` to
`(⟪crossVec3 u v, x⟫, (⟪u, x⟫, ⟪v, x⟫))`. -/
noncomputable def orthoCoordEquiv (u v : E3)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : @inner ℝ E3 _ u v = 0) :
    E3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (orthoFrameLIE u v hu hv huv).toHomeomorph.toMeasurableEquiv.trans <|
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans finThreeSplitEquiv

lemma measurePreserving_orthoCoordEquiv (u v : E3)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : @inner ℝ E3 _ u v = 0) :
    MeasurePreserving (orthoCoordEquiv u v hu hv huv) volume volume := by
  unfold orthoCoordEquiv
  refine ((orthoFrameLIE u v hu hv huv).measurePreserving).trans ?_
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    measurePreserving_finThreeSplitEquiv

lemma orthoCoordEquiv_apply (u v : E3)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : @inner ℝ E3 _ u v = 0) (x : E3) :
    orthoCoordEquiv u v hu hv huv x =
      (@inner ℝ E3 _ (crossVec3 u v) x, (@inner ℝ E3 _ u x, @inner ℝ E3 _ v x)) := by
  unfold orthoCoordEquiv finThreeSplitEquiv
  ext <;> rfl

lemma orthoCoordEquiv_symm_apply (u v : E3)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : @inner ℝ E3 _ u v = 0) (q : ℝ × (ℝ × ℝ)) :
    (orthoCoordEquiv u v hu hv huv).symm q =
      q.2.1 • u + q.2.2 • v + q.1 • crossVec3 u v := by
  apply (orthoCoordEquiv u v hu hv huv).injective
  rw [MeasurableEquiv.apply_symm_apply, orthoCoordEquiv_apply]
  have hw : ‖crossVec3 u v‖ = 1 := norm_crossVec3_of_orthonormal hu hv huv
  have hwu : @inner ℝ E3 _ (crossVec3 u v) u = 0 := inner_crossVec3_left u v
  have hwv : @inner ℝ E3 _ (crossVec3 u v) v = 0 := inner_crossVec3_right u v
  have huw : @inner ℝ E3 _ u (crossVec3 u v) = 0 := by rw [real_inner_comm]; exact hwu
  have hvw : @inner ℝ E3 _ v (crossVec3 u v) = 0 := by rw [real_inner_comm]; exact hwv
  have hvu : @inner ℝ E3 _ v u = 0 := by rw [real_inner_comm]; exact huv
  ext <;> simp [inner_add_right, inner_smul_right, hu, hv, hw, huv, hvu, huw, hvw, hwu, hwv]

lemma norm_sq_eq_orthoCoordEquiv (u v : E3)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : @inner ℝ E3 _ u v = 0) (x : E3) :
    ‖x‖ ^ 2 =
      (orthoCoordEquiv u v hu hv huv x).1 ^ 2 +
      (orthoCoordEquiv u v hu hv huv x).2.1 ^ 2 +
      (orthoCoordEquiv u v hu hv huv x).2.2 ^ 2 := by
  have hnorm : ‖orthoFrameLIE u v hu hv huv x‖ = ‖x‖ :=
    (orthoFrameLIE u v hu hv huv).norm_map x
  rw [← hnorm, orthoFrameLIE_apply, norm_sq_eq, orthoCoordEquiv_apply]
  simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  ring

/-- Any affine hyperplane `{x : E3 | ⟪x, n⟫ = c}` with `‖n‖ = 1` has 3D Lebesgue measure zero. -/
lemma volume_hyperplane_eq_zero (n : E3) (hn : ‖n‖ = 1) (c : ℝ) :
    volume {x : E3 | @inner ℝ E3 _ x n = c} = 0 := by
  obtain ⟨u, v, hu, hv, huv, hcross⟩ := exists_orthoPair_cross_eq n hn
  let e := orthoCoordEquiv u v hu hv huv
  have hmp := measurePreserving_orthoCoordEquiv u v hu hv huv
  have hsub : {x : E3 | @inner ℝ E3 _ x n = c} ⊆ e ⁻¹' ({c} ×ˢ (univ : Set (ℝ × ℝ))) := by
    intro x hx
    change (e x).1 ∈ ({c} : Set ℝ) ∧ (e x).2 ∈ (univ : Set (ℝ × ℝ))
    rw [orthoCoordEquiv_apply, hcross, real_inner_comm]
    exact ⟨hx, trivial⟩
  refine measure_mono_null hsub ?_
  rw [hmp.measure_preimage (MeasurableSet.singleton c |>.prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-! ## 3D Ball Volumes, `ballFraction`, and `coneFraction` -/

lemma volume_ball_three (c : E3) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball c r) = ENNReal.ofReal (4 * Real.pi / 3 * r ^ 3) := by
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (pow_nonneg hr 3)]
  congr 1
  ring

lemma volume_closedBall_three (c : E3) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall c r) = ENNReal.ofReal (4 * Real.pi / 3 * r ^ 3) := by
  rw [EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (pow_nonneg hr 3)]
  congr 1
  ring

lemma volume_unitBall :
    volume (Metric.ball (0 : E3) 1) = ENNReal.ofReal (4 * Real.pi / 3) := by
  rw [volume_ball_three 0 (by norm_num)]
  ring_nf

lemma volume_unitBall_toReal :
    (volume (Metric.ball (0 : E3) 1)).toReal = 4 * Real.pi / 3 := by
  rw [volume_unitBall, ENNReal.toReal_ofReal (by positivity)]

/-- Normalized volume fraction of `U ∩ B₁` in the open unit ball `B₁ ⊂ ℝ³`. -/
noncomputable def ballFraction (U : Set E3) : ℝ :=
  (volume (U ∩ Metric.ball (0 : E3) 1)).toReal / (4 * Real.pi / 3)

/-- Radial cone inside `B₁ \ {0}` generated by the unit-sphere trace of `U`. -/
def radialCone (U : Set E3) : Set E3 :=
  {x ∈ Metric.ball (0 : E3) 1 | x ≠ 0 ∧ (‖x‖⁻¹ • x) ∈ U}

/-- Normalized spherical / radial-cone fraction of `U` in `B₁`. -/
noncomputable def coneFraction (U : Set E3) : ℝ :=
  (volume (radialCone U)).toReal / (4 * Real.pi / 3)

lemma ballFraction_nonneg (U : Set E3) : 0 ≤ ballFraction U := by
  unfold ballFraction; positivity

lemma coneFraction_nonneg (U : Set E3) : 0 ≤ coneFraction U := by
  unfold coneFraction; positivity

lemma ballFraction_mono {U V : Set E3} (hUV : U ⊆ V) :
    ballFraction U ≤ ballFraction V := by
  unfold ballFraction
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hfin : volume (V ∩ Metric.ball (0 : E3) 1) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  exact ENNReal.toReal_mono hfin (measure_mono (inter_subset_inter_left _ hUV))

lemma coneFraction_mono {U V : Set E3} (hUV : U ⊆ V) :
    coneFraction U ≤ coneFraction V := by
  unfold coneFraction
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsub : radialCone U ⊆ radialCone V := fun _ hx => ⟨hx.1, hx.2.1, hUV hx.2.2⟩
  have hfin : volume (radialCone V) ≠ ⊤ :=
    (((measure_mono fun _ hx => hx.1) : volume (radialCone V) ≤ volume (Metric.ball (0 : E3) 1)).trans_lt
      measure_ball_lt_top).ne
  exact ENNReal.toReal_mono hfin (measure_mono hsub)

lemma isOpen_radialCone {U : Set E3} (hU : IsOpen U) :
    IsOpen (radialCone U) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hxb, hne, hu⟩
  have h1 : Metric.ball (0 : E3) 1 ∈ nhds x := Metric.isOpen_ball.mem_nhds hxb
  have h2 : {(0 : E3)}ᶜ ∈ nhds x := isOpen_compl_singleton.mem_nhds hne
  have hcat : ContinuousAt (fun y : E3 => ‖y‖⁻¹ • y) x :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul continuousAt_id
  have h3 : (fun y : E3 => ‖y‖⁻¹ • y) ⁻¹' U ∈ nhds x := hcat.preimage_mem_nhds (hU.mem_nhds hu)
  exact Filter.mem_of_superset (Filter.inter_mem h1 (Filter.inter_mem h2 h3))
    fun y ⟨hy1, hy2, hy3⟩ => ⟨hy1, hy2, hy3⟩

lemma radialCone_eq_inter_ball_of_cone {U : Set E3}
    (h0 : (0 : E3) ∉ U) (hcone : ∀ x ∈ U, ∀ t : ℝ, 0 < t → t • x ∈ U) :
    radialCone U = U ∩ Metric.ball (0 : E3) 1 := by
  ext x
  constructor
  · rintro ⟨hb, hne, hu⟩
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hne
    have hx : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    refine ⟨?_, hb⟩
    rw [hx]
    exact hcone _ hu ‖x‖ hpos
  · rintro ⟨hxU, hb⟩
    have hne : x ≠ 0 := by rintro rfl; exact h0 hxU
    exact ⟨hb, hne, hcone x hxU ‖x‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hne))⟩

lemma coneFraction_eq_ballFraction_of_cone {U : Set E3}
    (h0 : (0 : E3) ∉ U) (hcone : ∀ x ∈ U, ∀ t : ℝ, 0 < t → t • x ∈ U) :
    coneFraction U = ballFraction U := by
  unfold coneFraction ballFraction
  rw [radialCone_eq_inter_ball_of_cone h0 hcone]

lemma disjoint_radialCone_of_disjoint_ball {U V : Set E3}
    (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint (U ∩ Metric.ball (0 : E3) 1) (V ∩ Metric.ball (0 : E3) 1)) :
    Disjoint (radialCone U) (radialCone V) := by
  rw [Set.disjoint_left]
  intro x hxU hxV
  let u : E3 := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxU.2.1)
  have hu_mem : u ∈ U ∩ V := ⟨hxU.2.2, hxV.2.2⟩
  obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp (hU.inter hV) u hu_mem
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (by norm_num)
  let t : ℝ := 1 - δ
  have ht_pos : 0 < t := by
    have : δ ≤ 1 / 2 := min_le_right _ _
    dsimp [t]; linarith
  have ht_lt1 : t < 1 := by dsimp [t]; linarith
  have htu_dist : dist (t • u) u < ε := by
    have hdiff : t • u - u = (-δ) • u := by
      calc t • u - u = t • u - (1 : ℝ) • u := by rw [one_smul]
        _ = (t - 1) • u := (sub_smul t 1 u).symm
        _ = (-δ) • u := by congr 1; dsimp [t]; ring
    rw [dist_eq_norm, hdiff, norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
      abs_neg, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
  have htu_UV : t • u ∈ U ∩ V := hball_sub (Metric.mem_ball.mpr htu_dist)
  have htu_B : t • u ∈ Metric.ball (0 : E3) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, hu_norm, mul_one,
      Real.norm_of_nonneg ht_pos.le]
    exact ht_lt1
  exact Set.disjoint_left.mp hdisj ⟨htu_UV.1, htu_B⟩ ⟨htu_UV.2, htu_B⟩

lemma sum_coneFraction_le_one {ι : Type*} (s : Finset ι) (U : ι → Set E3)
    (hopen : ∀ i ∈ s, IsOpen (U i))
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i => U i ∩ Metric.ball (0 : E3) 1)) :
    (∑ i ∈ s, coneFraction (U i)) ≤ 1 := by
  have hcd : (s : Set ι).PairwiseDisjoint (fun i => radialCone (U i)) :=
    fun i hi j hj hij =>
      disjoint_radialCone_of_disjoint_ball (hopen i hi) (hopen j hj) (hdisj hi hj hij)
  have hm : ∀ i ∈ s, MeasurableSet (radialCone (U i)) :=
    fun i hi => (isOpen_radialCone (hopen i hi)).measurableSet
  have hsub : (⋃ i ∈ s, radialCone (U i)) ⊆ Metric.ball (0 : E3) 1 := by
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨i, _, hxi⟩
    exact hxi.1
  have hvol_le : (∑ i ∈ s, volume (radialCone (U i))) ≤ volume (Metric.ball (0 : E3) 1) := by
    rw [← measure_biUnion_finset hcd hm]
    exact measure_mono hsub
  have hfin : ∀ i ∈ s, volume (radialCone (U i)) ≠ ⊤ := fun _ _ =>
    (((measure_mono fun _ hx => hx.1) : volume (radialCone _) ≤ volume (Metric.ball (0 : E3) 1)).trans_lt
      measure_ball_lt_top).ne
  unfold coneFraction
  rw [← Finset.sum_div, div_le_one (by positivity), ← volume_unitBall_toReal,
    ← ENNReal.toReal_sum hfin]
  exact ENNReal.toReal_mono measure_ball_lt_top.ne hvol_le

lemma sum_ballFraction_le_one {ι : Type*} (s : Finset ι) (U : ι → Set E3)
    (hm : ∀ i ∈ s, MeasurableSet (U i ∩ Metric.ball (0 : E3) 1))
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i => U i ∩ Metric.ball (0 : E3) 1)) :
    (∑ i ∈ s, ballFraction (U i)) ≤ 1 := by
  have hsub : (⋃ i ∈ s, U i ∩ Metric.ball (0 : E3) 1) ⊆ Metric.ball (0 : E3) 1 :=
    iUnion₂_subset fun _ _ => inter_subset_right
  have hvol_le :
      (∑ i ∈ s, volume (U i ∩ Metric.ball (0 : E3) 1)) ≤ volume (Metric.ball (0 : E3) 1) := by
    rw [← measure_biUnion_finset hdisj hm]
    exact measure_mono hsub
  have hfin : ∀ i ∈ s, volume (U i ∩ Metric.ball (0 : E3) 1) ≠ ⊤ := fun _ _ =>
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  unfold ballFraction
  rw [← Finset.sum_div, div_le_one (by positivity), ← volume_unitBall_toReal,
    ← ENNReal.toReal_sum hfin]
  exact ENNReal.toReal_mono measure_ball_lt_top.ne hvol_le

/-- Affine rescaling `(x ↦ c + s • x) ⁻¹' U` relating 3D volume in `Metric.ball c s` (`s > 0`) to
`ballFraction` in `Metric.ball 0 1`. -/
lemma volume_inter_ball_eq_ballFraction (U : Set E3) (c : E3) {s : ℝ} (hs : 0 < s) :
    (volume (U ∩ Metric.ball c s)).toReal =
      (4 * Real.pi / 3 * s ^ 3) * ballFraction ((fun x => c + s • x) ⁻¹' U) := by
  let S : Set E3 := (fun x => c + s • x) ⁻¹' U ∩ Metric.ball (0 : E3) 1
  have hpre : (fun z : E3 => -c + z) ⁻¹' ((fun x : E3 => s • x) '' S) = U ∩ Metric.ball c s := by
    ext y
    simp only [S, mem_preimage, mem_image, mem_inter_iff, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨x, ⟨hxU, hx1⟩, hxy⟩
      have hy : y = c + s • x := by
        calc y = c + (-c + y) := by abel
          _ = c + s • x := by rw [← hxy]
      rw [hy]
      refine ⟨hxU, ?_⟩
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
      nlinarith
    · rintro ⟨hyU, hys⟩
      refine ⟨s⁻¹ • (-c + y), ⟨?_, ?_⟩, ?_⟩
      · have h1 : c + s • (s⁻¹ • (-c + y)) = y := by
          rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]; abel
        rw [h1]; exact hyU
      · rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs).le]
        have h2 : -c + y = y - c := by abel
        rw [h2, ← dist_eq_norm]
        exact (inv_mul_lt_iff₀ hs).mpr (by linarith)
      · rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hvol : volume (U ∩ Metric.ball c s) = ENNReal.ofReal (s ^ 3) * volume S := by
    rw [← hpre, measure_preimage_add volume (-c), Set.image_smul, Measure.addHaar_smul volume s]
    simp [finrank_euclideanSpace, abs_of_pos hs, pow_three,
      ENNReal.ofReal_mul (by positivity)]
  rw [hvol]
  have hS_fin : volume S ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  unfold ballFraction
  dsimp only [S]
  field_simp [Real.pi_pos.ne']

/-! ## 1D `lintegral` Bridge and 2D Polar Sector Area in `ℝ × ℝ` -/

/-- Convert a Lebesgue `lintegral` of `ENNReal.ofReal (f x)` over `Ioo a b` (`a ≤ b`) for a
nonnegative continuous function `f` into an elementary 1D `intervalIntegral`. -/
lemma lintegral_Ioo_ofReal_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hnn : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    (∫⁻ x in Ioo a b, ENNReal.ofReal (f x)) = ENNReal.ofReal (∫ x in a..b, f x) := by
  have hint_Icc : IntegrableOn f (Icc a b) volume :=
    hcont.integrableOn_compact isCompact_Icc
  have hint_Ioo : Integrable f (volume.restrict (Ioo a b)) :=
    hint_Icc.mono_set Ioo_subset_Icc_self
  have hae_nn : 0 ≤ᵐ[volume.restrict (Ioo a b)] f :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hnn)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioo hae_nn,
    intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-- The 2D Lebesgue volume of a centered polar sector `S ⊆ ℝ × ℝ` with radial bound `0 ≤ R` and
angular interval `(φ₁, φ₂) ⊆ (-π, π)` equals `(φ₂ - φ₁) / 2 * R ^ 2`. -/
lemma volume_polarSector_eq {R φ₁ φ₂ : ℝ} (hR : 0 ≤ R)
    (hφ1 : -Real.pi ≤ φ₁) (_hφ12 : φ₁ ≤ φ₂) (hφ2 : φ₂ ≤ Real.pi)
    (S : Set (ℝ × ℝ)) (hSm : MeasurableSet S)
    (hS_polar : ∀ r φ : ℝ, 0 < r → -Real.pi < φ → φ < Real.pi →
      ((r * Real.cos φ, r * Real.sin φ) ∈ S ↔ r < R ∧ φ₁ < φ ∧ φ < φ₂)) :
    volume S = ENNReal.ofReal ((φ₂ - φ₁) / 2 * R ^ 2) := by
  let f : ℝ × ℝ → ENNReal := S.indicator 1
  have hvol : volume S = ∫⁻ p : ℝ × ℝ, f p := (lintegral_indicator_one hSm).symm
  rw [hvol, ← lintegral_comp_polarCoord_symm f]
  let T : Set (ℝ × ℝ) := Ioo 0 R ×ˢ Ioo φ₁ φ₂
  have hsub : T ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact prod_mono Ioo_subset_Ioi_self (Ioo_subset_Ioo hφ1 hφ2)
  have hind : polarCoord.target.indicator
      (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • f (polarCoord.symm p)) =
      T.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) := by
    ext ⟨r, φ⟩
    by_cases hp : (r, φ) ∈ polarCoord.target
    · have hp' := hp
      rw [polarCoord_target, mem_prod, mem_Ioi, mem_Ioo] at hp'
      rw [indicator_of_mem hp]
      dsimp only [f]
      rw [polarCoord_symm_apply]
      by_cases hT : (r, φ) ∈ T
      · have hT' : r < R ∧ φ₁ < φ ∧ φ < φ₂ := by
          simpa [T, mem_prod, mem_Ioo, hp'.1] using hT
        have hmemS : (r * Real.cos φ, r * Real.sin φ) ∈ S :=
          (hS_polar r φ hp'.1 hp'.2.1 hp'.2.2).mpr hT'
        rw [indicator_of_mem hT, indicator_of_mem hmemS, Pi.one_apply, smul_eq_mul, mul_one]
      · have hnmemS : (r * Real.cos φ, r * Real.sin φ) ∉ S := by
          intro hm
          have hT' := (hS_polar r φ hp'.1 hp'.2.1 hp'.2.2).mp hm
          exact hT ⟨⟨hp'.1, hT'.1⟩, ⟨hT'.2.1, hT'.2.2⟩⟩
        rw [indicator_of_notMem hT, indicator_of_notMem hnmemS, smul_zero]
    · have hnT : (r, φ) ∉ T := fun hT => hp (hsub hT)
      rw [indicator_of_notMem hp, indicator_of_notMem hnT]
  rw [← lintegral_indicator polarCoord.open_target.measurableSet, hind]
  have hprod_ind : T.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) =
      fun p : ℝ × ℝ => (Ioo 0 R).indicator ENNReal.ofReal p.1 * (Ioo φ₁ φ₂).indicator 1 p.2 := by
    ext ⟨r, φ⟩
    by_cases hr : r ∈ Ioo 0 R <;> by_cases hφ : φ ∈ Ioo φ₁ φ₂
    · have hT : (r, φ) ∈ T := ⟨hr, hφ⟩
      simp [indicator_of_mem hr, indicator_of_mem hφ, indicator_of_mem hT]
    · have hT : (r, φ) ∉ T := fun h => hφ h.2
      simp [indicator_of_notMem hφ, indicator_of_notMem hT]
    · have hT : (r, φ) ∉ T := fun h => hr h.1
      simp [indicator_of_notMem hr, indicator_of_notMem hT]
    · have hT : (r, φ) ∉ T := fun h => hr h.1
      simp [indicator_of_notMem hr, indicator_of_notMem hT]
  have hrad_int : (∫⁻ r in Ioo 0 R, ENNReal.ofReal r) = ENNReal.ofReal (R ^ 2 / 2) := by
    rw [lintegral_Ioo_ofReal_eq_intervalIntegral (f := fun r => r) hR continuousOn_id
      (fun _ hx => hx.1.le), integral_id]
    ring_nf
  rw [hprod_ind, Measure.volume_eq_prod,
    lintegral_prod_mul (ENNReal.measurable_ofReal.indicator measurableSet_Ioo).aemeasurable
      (measurable_one.indicator measurableSet_Ioo).aemeasurable,
    lintegral_indicator measurableSet_Ioo, lintegral_indicator_one measurableSet_Ioo,
    Real.volume_Ioo, hrad_int,
    ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg R) (by norm_num))]
  congr 1
  ring

/-- 2D Lebesgue area of the open disk `{p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2}` (`0 ≤ R`). -/
lemma volume_disk2D_eq {R : ℝ} (hR : 0 ≤ R) :
    volume {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2} = ENNReal.ofReal (Real.pi * R ^ 2) := by
  have hcont : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2} :=
    (isOpen_lt hcont continuous_const).measurableSet
  rw [volume_polarSector_eq hR (le_refl (-Real.pi)) (by linarith [Real.pi_pos]) (le_refl Real.pi)
    _ hm]
  · congr 1; ring
  · intro r φ hr hφ1 hφ2
    have htrig : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
      calc (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
          = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    change (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 < R ^ 2 ↔ _
    rw [htrig]
    exact ⟨fun hsq => ⟨by nlinarith, hφ1, hφ2⟩, fun ⟨hlt, _, _⟩ => by nlinarith⟩

/-! ## Open Half-Spaces (Caps) and Exact Volume / Radial-Cone Formulas -/

/-- Open half-space `{x ∈ ℝ³ | ⟪x, n⟫ < a}`. -/
def openHalfSpace (n : E3) (a : ℝ) : Set E3 :=
  {x : E3 | @inner ℝ E3 _ x n < a}

lemma isOpen_openHalfSpace (n : E3) (a : ℝ) : IsOpen (openHalfSpace n a) :=
  isOpen_lt (Continuous.inner continuous_id continuous_const) continuous_const

/-- For `‖n‖ = 1` and `r ≥ 0`, `openHalfSpace n (-r)` has `ballFraction = capVolumeLower r`. -/
theorem ballFraction_openHalfSpace_neg (n : E3) (hn : ‖n‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    ballFraction (openHalfSpace n (-r)) = capVolumeLower r := by
  by_cases hr1 : 1 ≤ r
  · have hemp : openHalfSpace n (-r) ∩ Metric.ball (0 : E3) 1 = ∅ := by
      ext x
      simp only [openHalfSpace, mem_inter_iff, Metric.mem_ball, dist_zero_right,
        mem_empty_iff_false, iff_false, not_and]
      intro hxn hx1
      change @inner ℝ E3 _ x n < -r at hxn
      have hcs : @inner ℝ E3 _ x (-n) ≤ ‖x‖ * ‖-n‖ := real_inner_le_norm x (-n)
      rw [inner_neg_right, norm_neg, hn, mul_one] at hcs
      linarith
    unfold ballFraction capVolumeLower
    simp [hr1, hemp]
  · have hr_lt1 : r < 1 := lt_of_not_ge hr1
    have hmn : ‖-n‖ = 1 := by rw [norm_neg, hn]
    obtain ⟨u, v, hu, hv, huv, hcross⟩ := exists_orthoPair_cross_eq (-n) hmn
    let e := orthoCoordEquiv u v hu hv huv
    have hmp := measurePreserving_orthoCoordEquiv u v hu hv huv
    let Q : Set (ℝ × (ℝ × ℝ)) :=
      {q | q.1 ∈ Ioo r 1 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 < 1 - q.1 ^ 2}
    have hQm : MeasurableSet Q := by
      have h1 : MeasurableSet {q : ℝ × (ℝ × ℝ) | r < q.1 ∧ q.1 < 1} :=
        ((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const)).measurableSet
      have h2 : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.2.1 ^ 2 + q.2.2 ^ 2 < 1 - q.1 ^ 2} :=
        (isOpen_lt (((continuous_fst.comp continuous_snd).pow 2).add
          ((continuous_snd.comp continuous_snd).pow 2))
          (continuous_const.sub (continuous_fst.pow 2))).measurableSet
      exact h1.inter h2
    have hpre : openHalfSpace n (-r) ∩ Metric.ball (0 : E3) 1 = e ⁻¹' Q := by
      ext x
      have hnorm := norm_sq_eq_orthoCoordEquiv u v hu hv huv x
      have hz : (e x).1 = -@inner ℝ E3 _ x n := by
        dsimp [e]; rw [orthoCoordEquiv_apply, hcross, inner_neg_left, real_inner_comm]
      change (@inner ℝ E3 _ x n < -r ∧ dist x 0 < 1) ↔
        ((r < (e x).1 ∧ (e x).1 < 1) ∧ (e x).2.1 ^ 2 + (e x).2.2 ^ 2 < 1 - (e x).1 ^ 2)
      rw [dist_zero_right]
      constructor
      · rintro ⟨hxn, hx1⟩
        have hsq1 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
        rw [hnorm] at hsq1
        refine ⟨⟨by linarith, ?_⟩, by linarith⟩
        nlinarith [sq_nonneg (e x).2.1, sq_nonneg (e x).2.2]
      · rintro ⟨⟨hzr, _⟩, hp⟩
        have hsq1 : ‖x‖ ^ 2 < 1 := by rw [hnorm]; linarith
        exact ⟨by linarith, by nlinarith [norm_nonneg x]⟩
    have hvolQ : volume Q =
        ENNReal.ofReal ((4 * Real.pi / 3) * ((1 - r) ^ 2 * (2 + r) / 4)) := by
      rw [Measure.volume_eq_prod, Measure.prod_apply hQm]
      have hfib : (fun z : ℝ => volume (Prod.mk z ⁻¹' Q)) =
          (Ioo r 1).indicator (fun z => ENNReal.ofReal (Real.pi * (1 - z ^ 2))) := by
        ext z
        by_cases hz : z ∈ Ioo r 1
        · rw [indicator_of_mem hz]
          have h1z : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
          have hset : Prod.mk z ⁻¹' Q = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < √(1 - z ^ 2) ^ 2} := by
            ext p
            change (z ∈ Ioo r 1 ∧ p.1 ^ 2 + p.2 ^ 2 < 1 - z ^ 2) ↔
              p.1 ^ 2 + p.2 ^ 2 < √(1 - z ^ 2) ^ 2
            rw [Real.sq_sqrt h1z]
            exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
          rw [hset, volume_disk2D_eq (Real.sqrt_nonneg _), Real.sq_sqrt h1z]
        · rw [indicator_of_notMem hz]
          have hset : Prod.mk z ⁻¹' Q = ∅ := by
            ext p; exact ⟨fun h => (hz h.1).elim, False.elim⟩
          rw [hset, measure_empty]
      have hcont_f : ContinuousOn (fun z : ℝ => Real.pi * (1 - z ^ 2)) (Icc r 1) :=
        (continuous_const.mul (continuous_const.sub (continuous_pow 2))).continuousOn
      rw [hfib, lintegral_indicator measurableSet_Ioo,
        lintegral_Ioo_ofReal_eq_intervalIntegral (f := fun z => Real.pi * (1 - z ^ 2))
          hr_lt1.le hcont_f (fun z hz => mul_nonneg Real.pi_pos.le (by nlinarith [hz.1, hz.2]))]
      congr 1
      rw [intervalIntegral.integral_const_mul,
        integral_sub intervalIntegrable_const (intervalIntegrable_pow 2),
        intervalIntegral.integral_const, smul_eq_mul, mul_one, integral_pow]
      ring
    unfold ballFraction capVolumeLower
    simp only [hr1, ↓reduceIte]
    rw [hpre, hmp.measure_preimage hQm.nullMeasurableSet, hvolQ,
      ENNReal.toReal_ofReal (by positivity)]
    field_simp [Real.pi_pos.ne']

lemma ballFraction_openHalfSpace_zero (n : E3) (hn : ‖n‖ = 1) :
    ballFraction (openHalfSpace n 0) = 1 / 2 := by
  have h := ballFraction_openHalfSpace_neg n hn (le_refl (0 : ℝ))
  rw [neg_zero] at h
  rw [h]; unfold capVolumeLower; norm_num

/-- For `‖n‖ = 1` and `r ≥ 0`, `openHalfSpace n (-r)` has `coneFraction = capSurfaceLower r`. -/
theorem coneFraction_openHalfSpace_neg (n : E3) (hn : ‖n‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    coneFraction (openHalfSpace n (-r)) = capSurfaceLower r := by
  by_cases hr1 : 1 ≤ r
  · have hemp : radialCone (openHalfSpace n (-r)) = ∅ := by
      ext x
      simp only [radialCone, openHalfSpace, mem_empty_iff_false, iff_false]
      rintro ⟨_, hne, hu⟩
      change @inner ℝ E3 _ (‖x‖⁻¹ • x) n < -r at hu
      have hu_norm : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
      have hcs : @inner ℝ E3 _ (‖x‖⁻¹ • x) (-n) ≤ ‖‖x‖⁻¹ • x‖ * ‖-n‖ :=
        real_inner_le_norm _ (-n)
      rw [inner_neg_right, hu_norm, norm_neg, hn, mul_one] at hcs
      linarith
    unfold coneFraction capSurfaceLower
    simp [hr1, hemp]
  · have hr_lt1 : r < 1 := lt_of_not_ge hr1
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [neg_zero, coneFraction_eq_ballFraction_of_cone, ballFraction_openHalfSpace_zero n hn]
      · unfold capSurfaceLower; norm_num
      · simp [openHalfSpace]
      · intro x hx t ht
        change @inner ℝ E3 _ x n < 0 at hx
        change @inner ℝ E3 _ (t • x) n < 0
        rw [inner_smul_left, conj_trivial]
        exact mul_neg_of_pos_of_neg ht hx
    · have hmn : ‖-n‖ = 1 := by rw [norm_neg, hn]
      obtain ⟨u, v, hu, hv, huv, hcross⟩ := exists_orthoPair_cross_eq (-n) hmn
      let e := orthoCoordEquiv u v hu hv huv
      have hmp := measurePreserving_orthoCoordEquiv u v hu hv huv
      let Rslice : ℝ → ℝ := fun z => min (√(1 - r ^ 2) / r * z) √(1 - z ^ 2)
      let Q : Set (ℝ × (ℝ × ℝ)) :=
        {q | q.1 ∈ Ioo 0 1 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 < Rslice q.1 ^ 2}
      have hR_cont : Continuous Rslice :=
        (continuous_const.mul continuous_id).min
          (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
      have hQm : MeasurableSet Q := by
        have h1 : MeasurableSet {q : ℝ × (ℝ × ℝ) | 0 < q.1 ∧ q.1 < 1} :=
          ((isOpen_lt continuous_const continuous_fst).inter
            (isOpen_lt continuous_fst continuous_const)).measurableSet
        have h2 : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.2.1 ^ 2 + q.2.2 ^ 2 < Rslice q.1 ^ 2} :=
          (isOpen_lt (((continuous_fst.comp continuous_snd).pow 2).add
            ((continuous_snd.comp continuous_snd).pow 2))
            ((hR_cont.comp continuous_fst).pow 2)).measurableSet
        exact h1.inter h2
      have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
      have hpre : radialCone (openHalfSpace n (-r)) = e ⁻¹' Q := by
        ext x
        have hnorm := norm_sq_eq_orthoCoordEquiv u v hu hv huv x
        have hz : (e x).1 = -@inner ℝ E3 _ x n := by
          dsimp [e]; rw [orthoCoordEquiv_apply, hcross, inner_neg_left, real_inner_comm]
        change (dist x 0 < 1 ∧ x ≠ 0 ∧ @inner ℝ E3 _ (‖x‖⁻¹ • x) n < -r) ↔
          ((0 < (e x).1 ∧ (e x).1 < 1) ∧ (e x).2.1 ^ 2 + (e x).2.2 ^ 2 < Rslice (e x).1 ^ 2)
        rw [dist_zero_right]
        constructor
        · rintro ⟨hx1, hne, hcone⟩
          have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hne
          rw [inner_smul_left, conj_trivial] at hcone
          have hzr : r * ‖x‖ < (e x).1 := by
            have hm := mul_lt_mul_of_pos_left hcone hnx_pos
            rw [← mul_assoc, mul_inv_cancel₀ hnx_pos.ne', one_mul] at hm
            linarith
          have hz_pos : 0 < (e x).1 := lt_trans (mul_pos hr_pos hnx_pos) hzr
          have hsq1 : ‖x‖ ^ 2 < 1 := by nlinarith
          rw [hnorm] at hsq1
          have hz_lt1 : (e x).1 < 1 := by
            nlinarith [sq_nonneg (e x).2.1, sq_nonneg (e x).2.2]
          have hzr_sq : r ^ 2 * ‖x‖ ^ 2 < (e x).1 ^ 2 := by
            nlinarith [mul_pos hr_pos hnx_pos]
          rw [hnorm] at hzr_sq
          have hp_cone : (e x).2.1 ^ 2 + (e x).2.2 ^ 2 < (√(1 - r ^ 2) / r * (e x).1) ^ 2 := by
            rw [mul_pow, div_pow, Real.sq_sqrt h1mr2.le, div_mul_eq_mul_div, lt_div_iff₀ hr2_pos]
            nlinarith
          have hp_ball : (e x).2.1 ^ 2 + (e x).2.2 ^ 2 < √(1 - (e x).1 ^ 2) ^ 2 := by
            rw [Real.sq_sqrt (by nlinarith)]; linarith
          refine ⟨⟨hz_pos, hz_lt1⟩, ?_⟩
          dsimp only [Rslice]
          rcases min_cases (√(1 - r ^ 2) / r * (e x).1) √(1 - (e x).1 ^ 2) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
            rw [hm]
          · exact hp_cone
          · exact hp_ball
        · rintro ⟨⟨hz_pos, hz_lt1⟩, hp⟩
          have hR_nn : 0 ≤ Rslice (e x).1 :=
            le_min (by positivity) (Real.sqrt_nonneg _)
          have hR_le1 : Rslice (e x).1 ≤ √(1 - r ^ 2) / r * (e x).1 := min_le_left _ _
          have hR_le2 : Rslice (e x).1 ≤ √(1 - (e x).1 ^ 2) := min_le_right _ _
          have hp_cone : (e x).2.1 ^ 2 + (e x).2.2 ^ 2 < (√(1 - r ^ 2) / r * (e x).1) ^ 2 :=
            lt_of_lt_of_le hp (pow_le_pow_left₀ hR_nn hR_le1 2)
          have hp_ball : (e x).2.1 ^ 2 + (e x).2.2 ^ 2 < 1 - (e x).1 ^ 2 := by
            have := lt_of_lt_of_le hp (pow_le_pow_left₀ hR_nn hR_le2 2)
            rwa [Real.sq_sqrt (by nlinarith)] at this
          have hsq1 : ‖x‖ ^ 2 < 1 := by rw [hnorm]; linarith
          have hx1 : ‖x‖ < 1 := by nlinarith [norm_nonneg x]
          have hnx_pos : 0 < ‖x‖ := by
            have : 0 < ‖x‖ ^ 2 := by
              rw [hnorm]; nlinarith [sq_nonneg (e x).2.1, sq_nonneg (e x).2.2]
            nlinarith [norm_nonneg x]
          have hne : x ≠ 0 := norm_ne_zero_iff.mp hnx_pos.ne'
          refine ⟨hx1, hne, ?_⟩
          rw [mul_pow, div_pow, Real.sq_sqrt h1mr2.le, div_mul_eq_mul_div,
            lt_div_iff₀ hr2_pos] at hp_cone
          have hzr_sq : r ^ 2 * ‖x‖ ^ 2 < (e x).1 ^ 2 := by rw [hnorm]; linarith
          have hzr : r * ‖x‖ < (e x).1 := by nlinarith [mul_pos hr_pos hnx_pos]
          rw [inner_smul_left, conj_trivial]
          exact (inv_mul_lt_iff₀ hnx_pos).mpr (show @inner ℝ E3 _ x n < ‖x‖ * (-r) by linarith)
      have hvolQ : volume Q = ENNReal.ofReal ((4 * Real.pi / 3) * ((1 - r) / 2)) := by
        rw [Measure.volume_eq_prod, Measure.prod_apply hQm]
        have hfib : (fun z : ℝ => volume (Prod.mk z ⁻¹' Q)) =
            (Ioo 0 1).indicator (fun z => ENNReal.ofReal (Real.pi * Rslice z ^ 2)) := by
          ext z
          by_cases hz : z ∈ Ioo 0 1
          · rw [indicator_of_mem hz]
            have hset : Prod.mk z ⁻¹' Q = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < Rslice z ^ 2} := by
              ext p; exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
            have hR_nn : 0 ≤ Rslice z :=
              le_min (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hr_pos.le) hz.1.le)
                (Real.sqrt_nonneg _)
            rw [hset, volume_disk2D_eq hR_nn]
          · rw [indicator_of_notMem hz]
            have hset : Prod.mk z ⁻¹' Q = ∅ := by
              ext p; exact ⟨fun h => (hz h.1).elim, False.elim⟩
            rw [hset, measure_empty]
        rw [hfib, lintegral_indicator measurableSet_Ioo,
          lintegral_Ioo_ofReal_eq_intervalIntegral (f := fun z => Real.pi * Rslice z ^ 2)
            (by norm_num) (continuous_const.mul (hR_cont.pow 2)).continuousOn
            (fun _ _ => mul_nonneg Real.pi_pos.le (sq_nonneg _))]
        congr 1
        have hint : ∀ a b : ℝ, IntervalIntegrable (fun z => Real.pi * Rslice z ^ 2) volume a b :=
          fun a b => (continuous_const.mul (hR_cont.pow 2)).intervalIntegrable a b
        rw [← integral_add_adjacent_intervals (hint 0 r) (hint r 1)]
        have hleft : (∫ z in (0 : ℝ)..r, Real.pi * Rslice z ^ 2) =
            ∫ z in (0 : ℝ)..r, Real.pi * ((1 - r ^ 2) / r ^ 2) * z ^ 2 := by
          refine integral_congr fun z hz => ?_
          rw [uIcc_of_le hr_pos.le] at hz
          have hz_nn : 0 ≤ z := hz.1
          have hzr : z ≤ r := hz.2
          have hcmp : √(1 - r ^ 2) / r * z ≤ √(1 - z ^ 2) := by
            rw [← Real.sqrt_sq (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hr_pos.le) hz_nn)]
            refine Real.sqrt_le_sqrt ?_
            rw [mul_pow, div_pow, Real.sq_sqrt h1mr2.le, div_mul_eq_mul_div,
              div_le_iff₀ hr2_pos]
            have hz2 : z ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hz_nn hzr 2
            nlinarith
          dsimp only [Rslice]
          rw [min_eq_left hcmp, mul_pow, div_pow, Real.sq_sqrt h1mr2.le]
          ring
        have hright : (∫ z in r..1, Real.pi * Rslice z ^ 2) =
            ∫ z in r..1, Real.pi * (1 - z ^ 2) := by
          refine integral_congr fun z hz => ?_
          rw [uIcc_of_le hr_lt1.le] at hz
          have hrz : r ≤ z := hz.1
          have hz1 : z ≤ 1 := hz.2
          have hcmp : √(1 - z ^ 2) ≤ √(1 - r ^ 2) / r * z := by
            rw [← Real.sqrt_sq (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hr_pos.le)
              (hr_pos.le.trans hrz))]
            refine Real.sqrt_le_sqrt ?_
            rw [mul_pow, div_pow, Real.sq_sqrt h1mr2.le, div_mul_eq_mul_div,
              le_div_iff₀ hr2_pos]
            have hz2 : r ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hr_pos.le hrz 2
            nlinarith
          dsimp only [Rslice]
          rw [min_eq_right hcmp, Real.sq_sqrt (by nlinarith)]
        rw [hleft, hright, intervalIntegral.integral_const_mul, integral_pow,
          intervalIntegral.integral_const_mul,
          integral_sub intervalIntegrable_const (intervalIntegrable_pow 2),
          intervalIntegral.integral_const, smul_eq_mul, mul_one, integral_pow]
        have hr_ne : r ≠ 0 := hr_pos.ne'
        field_simp [hr_ne]
        ring
      unfold coneFraction capSurfaceLower
      simp only [hr1, ↓reduceIte]
      rw [hpre, hmp.measure_preimage hQm.nullMeasurableSet, hvolQ,
        ENNReal.toReal_ofReal (by positivity)]
      field_simp [Real.pi_pos.ne']

lemma coneFraction_openHalfSpace_zero (n : E3) (hn : ‖n‖ = 1) :
    coneFraction (openHalfSpace n 0) = 1 / 2 := by
  have h := coneFraction_openHalfSpace_neg n hn (le_refl (0 : ℝ))
  rw [neg_zero] at h
  rw [h]; unfold capSurfaceLower; norm_num

/-! ## Tetrahedral Wedges, Bisector Orthonormal Frame, and Central Wedge Measure -/

/-- Pair of outward unit face normals `(n₁, n₂)` at a regular-tetrahedron edge (`n₁ · n₂ = -1/3`). -/
def IsTetrahedralPair (n₁ n₂ : E3) : Prop :=
  ‖n₁‖ = 1 ∧ ‖n₂‖ = 1 ∧ @inner ℝ E3 _ n₁ n₂ = -1 / 3

/-- Open tetrahedral wedge `{x ∈ ℝ³ | ⟪x, n₁⟫ < a₁ ∧ ⟪x, n₂⟫ < a₂}`. -/
def openWedge (n₁ n₂ : E3) (a₁ a₂ : ℝ) : Set E3 :=
  {x : E3 | @inner ℝ E3 _ x n₁ < a₁ ∧ @inner ℝ E3 _ x n₂ < a₂}

lemma isOpen_openWedge (n₁ n₂ : E3) (a₁ a₂ : ℝ) : IsOpen (openWedge n₁ n₂ a₁ a₂) :=
  (isOpen_openHalfSpace n₁ a₁).inter (isOpen_openHalfSpace n₂ a₂)

/-- First bisector unit vector `u₀ = -(√3 / 2) • (n₁ + n₂)` pointing into the central wedge. -/
noncomputable def wedgeBisectorU0 (n₁ n₂ : E3) : E3 :=
  -((√3 / 2 : ℝ) • (n₁ + n₂))

/-- Second bisector unit vector `u₁ = √(3 / 8) • (n₂ - n₁)` orthogonal to `u₀` in `span{n₁, n₂}`. -/
noncomputable def wedgeBisectorU1 (n₁ n₂ : E3) : E3 :=
  (√(3 / 8) : ℝ) • (n₂ - n₁)

/-- Unit edge direction `u₂ = u₀ × u₁` orthogonal to both `n₁` and `n₂`. -/
noncomputable def wedgeEdgeDir (n₁ n₂ : E3) : E3 :=
  crossVec3 (wedgeBisectorU0 n₁ n₂) (wedgeBisectorU1 n₁ n₂)

lemma norm_wedgeBisectorU0 {n₁ n₂ : E3} (h : IsTetrahedralPair n₁ n₂) :
    ‖wedgeBisectorU0 n₁ n₂‖ = 1 := by
  rcases h with ⟨hn1, hn2, h12⟩
  have hsq : ‖wedgeBisectorU0 n₁ n₂‖ ^ 2 = 1 := by
    rw [wedgeBisectorU0, norm_neg, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity),
      div_pow, Real.sq_sqrt (by norm_num), @norm_add_sq_real E3, hn1, hn2, h12]
    norm_num
  nlinarith [norm_nonneg (wedgeBisectorU0 n₁ n₂)]

lemma norm_wedgeBisectorU1 {n₁ n₂ : E3} (h : IsTetrahedralPair n₁ n₂) :
    ‖wedgeBisectorU1 n₁ n₂‖ = 1 := by
  rcases h with ⟨hn1, hn2, h12⟩
  have h21 : @inner ℝ E3 _ n₂ n₁ = -1 / 3 := by rw [real_inner_comm]; exact h12
  have hsq : ‖wedgeBisectorU1 n₁ n₂‖ ^ 2 = 1 := by
    rw [wedgeBisectorU1, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity),
      Real.sq_sqrt (by norm_num), @norm_sub_sq_real E3, hn1, hn2, h21]
    norm_num
  nlinarith [norm_nonneg (wedgeBisectorU1 n₁ n₂)]

lemma inner_wedgeBisector {n₁ n₂ : E3} (h : IsTetrahedralPair n₁ n₂) :
    @inner ℝ E3 _ (wedgeBisectorU0 n₁ n₂) (wedgeBisectorU1 n₁ n₂) = 0 := by
  rcases h with ⟨hn1, hn2, h12⟩
  have h21 : @inner ℝ E3 _ n₂ n₁ = -1 / 3 := by rw [real_inner_comm]; exact h12
  rw [wedgeBisectorU0, wedgeBisectorU1, inner_neg_left, inner_smul_left, inner_smul_right,
    inner_add_left, inner_sub_right, inner_sub_right]
  simp [hn1, hn2, h12, h21]

private lemma sqrt_two_thirds_mul_three_eighths :
    √(2 / 3 : ℝ) * √(3 / 8 : ℝ) = (1 / 2 : ℝ) := by
  rw [← Real.sqrt_mul (by norm_num),
    ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1; norm_num

lemma wedge_n1_decomp (n₁ n₂ : E3) :
    n₁ = -(1 / √3 : ℝ) • wedgeBisectorU0 n₁ n₂ - √(2 / 3) • wedgeBisectorU1 n₁ n₂ := by
  unfold wedgeBisectorU0 wedgeBisectorU1
  have h3 : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hc2 := sqrt_two_thirds_mul_three_eighths
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  have hterm1 : -(1 / √3 : ℝ) * -(√3 / 2 * (n₁ i + n₂ i)) = (1 / 2 : ℝ) * (n₁ i + n₂ i) := by
    field_simp [h3]
  have hterm2 : √(2 / 3 : ℝ) * (√(3 / 8 : ℝ) * (n₂ i - n₁ i)) = (1 / 2 : ℝ) * (n₂ i - n₁ i) := by
    rw [← mul_assoc, hc2]
  rw [hterm1, hterm2]
  ring

lemma wedge_n2_decomp (n₁ n₂ : E3) :
    n₂ = -(1 / √3 : ℝ) • wedgeBisectorU0 n₁ n₂ + √(2 / 3) • wedgeBisectorU1 n₁ n₂ := by
  unfold wedgeBisectorU0 wedgeBisectorU1
  have h3 : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hc2 := sqrt_two_thirds_mul_three_eighths
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  have hterm1 : -(1 / √3 : ℝ) * -(√3 / 2 * (n₁ i + n₂ i)) = (1 / 2 : ℝ) * (n₁ i + n₂ i) := by
    field_simp [h3]
  have hterm2 : √(2 / 3 : ℝ) * (√(3 / 8 : ℝ) * (n₂ i - n₁ i)) = (1 / 2 : ℝ) * (n₂ i - n₁ i) := by
    rw [← mul_assoc, hc2]
  rw [hterm1, hterm2]
  ring

lemma inner_wedge_n1 (n₁ n₂ x : E3) :
    @inner ℝ E3 _ x n₁ =
      -(1 / √3) * @inner ℝ E3 _ (wedgeBisectorU0 n₁ n₂) x -
        √(2 / 3) * @inner ℝ E3 _ (wedgeBisectorU1 n₁ n₂) x := by
  conv_lhs => rw [wedge_n1_decomp n₁ n₂]
  simp [inner_sub_right, inner_smul_right, inner_neg_right, real_inner_comm]

lemma inner_wedge_n2 (n₁ n₂ x : E3) :
    @inner ℝ E3 _ x n₂ =
      -(1 / √3) * @inner ℝ E3 _ (wedgeBisectorU0 n₁ n₂) x +
        √(2 / 3) * @inner ℝ E3 _ (wedgeBisectorU1 n₁ n₂) x := by
  conv_lhs => rw [wedge_n2_decomp n₁ n₂]
  simp [inner_add_right, inner_smul_right, inner_neg_right, real_inner_comm]

/-- Angular characterization of the central tetrahedral wedge in 2D polar coordinates. -/
lemma centralWedge_polar_iff {φ : ℝ} (hφ1 : -Real.pi < φ) (hφ2 : φ < Real.pi) :
    √2 * |Real.sin φ| < Real.cos φ ↔ -dihedralTheta / 2 < φ ∧ φ < dihedralTheta / 2 := by
  have hθ : dihedralTheta / 2 = Real.arctan (1 / √2) := by
    rw [dihedralTheta_eq_two_arctan]; ring
  have hθn : -dihedralTheta / 2 = -Real.arctan (1 / √2) := by linarith
  have hatan_lt : Real.arctan (1 / √2) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hatan_pos : 0 < Real.arctan (1 / √2) := Real.arctan_pos.mpr (by positivity)
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  rw [hθ, hθn]
  constructor
  · intro h
    have hcos_pos : 0 < Real.cos φ := lt_of_le_of_lt (by positivity) h
    have hφ_half : -(Real.pi / 2) < φ ∧ φ < Real.pi / 2 := by
      constructor
      · by_contra hge
        have hle : φ ≤ -(Real.pi / 2) := le_of_not_gt hge
        have hcos_nonpos : Real.cos (-φ) ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
        rw [Real.cos_neg] at hcos_nonpos
        linarith
      · by_contra hle
        have hge : Real.pi / 2 ≤ φ := le_of_not_gt hle
        have hcos_nonpos : Real.cos φ ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
        linarith
    have htan_abs : |Real.tan φ| < 1 / √2 := by
      rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcos_pos, div_lt_iff₀ hcos_pos,
        one_div_mul_eq_div, lt_div_iff₀' hs2]
      exact h
    rw [abs_lt] at htan_abs
    constructor
    · have hm := Real.arctan_strictMono htan_abs.1
      rwa [Real.arctan_neg, Real.arctan_tan hφ_half.1 hφ_half.2] at hm
    · have hm := Real.arctan_strictMono htan_abs.2
      rwa [Real.arctan_tan hφ_half.1 hφ_half.2] at hm
  · rintro ⟨h1, h2⟩
    have hφ_half1 : -(Real.pi / 2) < φ := by linarith
    have hφ_half2 : φ < Real.pi / 2 := by linarith
    have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨hφ_half1, hφ_half2⟩
    have htan1 : -(1 / √2) < Real.tan φ := by
      by_contra hnot
      have hle : Real.tan φ ≤ -(1 / √2) := le_of_not_gt hnot
      have hm : Real.arctan (Real.tan φ) ≤ Real.arctan (-(1 / √2)) :=
        Real.arctan_mono hle
      rw [Real.arctan_tan hφ_half1 hφ_half2, Real.arctan_neg] at hm
      linarith
    have htan2 : Real.tan φ < 1 / √2 := by
      by_contra hnot
      have hge : 1 / √2 ≤ Real.tan φ := le_of_not_gt hnot
      have hm : Real.arctan (1 / √2) ≤ Real.arctan (Real.tan φ) :=
        Real.arctan_mono hge
      rw [Real.arctan_tan hφ_half1 hφ_half2] at hm
      linarith
    have htan_abs : |Real.tan φ| < 1 / √2 := abs_lt.mpr ⟨htan1, htan2⟩
    rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcos_pos, div_lt_iff₀ hcos_pos,
      one_div_mul_eq_div, lt_div_iff₀' hs2] at htan_abs
    exact htan_abs

/-- Every centered tetrahedral wedge `openWedge n₁ n₂ 0 0` (`n₁ · n₂ = -1/3`) has
`ballFraction = dihedralAlpha`. -/
theorem ballFraction_openWedge_zero {n₁ n₂ : E3} (h : IsTetrahedralPair n₁ n₂) :
    ballFraction (openWedge n₁ n₂ 0 0) = dihedralAlpha := by
  let u₀ := wedgeBisectorU0 n₁ n₂
  let u₁ := wedgeBisectorU1 n₁ n₂
  have hu0 := norm_wedgeBisectorU0 h
  have hu1 := norm_wedgeBisectorU1 h
  have h01 := inner_wedgeBisector h
  let e := orthoCoordEquiv u₀ u₁ hu0 hu1 h01
  have hmp := measurePreserving_orthoCoordEquiv u₀ u₁ hu0 hu1 h01
  let Q : Set (ℝ × (ℝ × ℝ)) :=
    {q | q.1 ∈ Ioo (-1 : ℝ) 1 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 < 1 - q.1 ^ 2 ∧ √2 * |q.2.2| < q.2.1}
  have hQm : MeasurableSet Q := by
    have h1 : MeasurableSet {q : ℝ × (ℝ × ℝ) | -1 < q.1 ∧ q.1 < 1} :=
      ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const)).measurableSet
    have h2 : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.2.1 ^ 2 + q.2.2 ^ 2 < 1 - q.1 ^ 2} :=
      (isOpen_lt (((continuous_fst.comp continuous_snd).pow 2).add
        ((continuous_snd.comp continuous_snd).pow 2))
        (continuous_const.sub (continuous_fst.pow 2))).measurableSet
    have h3 : MeasurableSet {q : ℝ × (ℝ × ℝ) | √2 * |q.2.2| < q.2.1} :=
      (isOpen_lt (continuous_const.mul (continuous_abs.comp (continuous_snd.comp continuous_snd)))
        (continuous_fst.comp continuous_snd)).measurableSet
    exact h1.inter (h2.inter h3)
  have hpre : openWedge n₁ n₂ 0 0 ∩ Metric.ball (0 : E3) 1 = e ⁻¹' Q := by
    ext x
    have hnorm := norm_sq_eq_orthoCoordEquiv u₀ u₁ hu0 hu1 h01 x
    have hx0 : (e x).2.1 = @inner ℝ E3 _ u₀ x := by dsimp [e]; rw [orthoCoordEquiv_apply]
    have hx1 : (e x).2.2 = @inner ℝ E3 _ u₁ x := by dsimp [e]; rw [orthoCoordEquiv_apply]
    have hin1 := inner_wedge_n1 n₁ n₂ x
    have hin2 := inner_wedge_n2 n₁ n₂ x
    have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    have h23 : √(2 / 3 : ℝ) = √2 / √3 := Real.sqrt_div (by norm_num) 3
    rw [← hx0, ← hx1, h23] at hin1 hin2
    have hwedge_iff : (@inner ℝ E3 _ x n₁ < 0 ∧ @inner ℝ E3 _ x n₂ < 0) ↔
        √2 * |(e x).2.2| < (e x).2.1 := by
      rw [hin1, hin2]
      have habs : √2 * |(e x).2.2| < (e x).2.1 ↔
          -(e x).2.1 < √2 * (e x).2.2 ∧ √2 * (e x).2.2 < (e x).2.1 := by
        rcases le_or_gt 0 (e x).2.2 with hnn | hneg
        · rw [abs_of_nonneg hnn]
          exact ⟨fun h => ⟨by nlinarith [Real.sqrt_nonneg 2], h⟩, fun h => h.2⟩
        · rw [abs_of_neg hneg]
          exact ⟨fun h => ⟨by linarith, by nlinarith [Real.sqrt_nonneg 2]⟩, fun h => by linarith⟩
      rw [habs]
      constructor
      · rintro ⟨h1, h2⟩
        have hm1 := mul_lt_mul_of_pos_left h1 hs3
        have hm2 := mul_lt_mul_of_pos_left h2 hs3
        have he1 : √3 * (-(1 / √3) * (e x).2.1 - √2 / √3 * (e x).2.2) =
            -(e x).2.1 - √2 * (e x).2.2 := by field_simp [hs3.ne']
        have he2 : √3 * (-(1 / √3) * (e x).2.1 + √2 / √3 * (e x).2.2) =
            -(e x).2.1 + √2 * (e x).2.2 := by field_simp [hs3.ne']
        rw [he1, mul_zero] at hm1
        rw [he2, mul_zero] at hm2
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        constructor
        · have hn : (-(e x).2.1 - √2 * (e x).2.2) / √3 < 0 :=
            div_neg_of_neg_of_pos (by linarith) hs3
          convert hn using 1; field_simp [hs3.ne']
        · have hn : (-(e x).2.1 + √2 * (e x).2.2) / √3 < 0 :=
            div_neg_of_neg_of_pos (by linarith) hs3
          convert hn using 1; field_simp [hs3.ne']
    change ((@inner ℝ E3 _ x n₁ < 0 ∧ @inner ℝ E3 _ x n₂ < 0) ∧ dist x 0 < 1) ↔
      ((-1 < (e x).1 ∧ (e x).1 < 1) ∧ (e x).2.1 ^ 2 + (e x).2.2 ^ 2 < 1 - (e x).1 ^ 2 ∧
        √2 * |(e x).2.2| < (e x).2.1)
    rw [hwedge_iff, dist_zero_right]
    constructor
    · rintro ⟨hw, hb⟩
      have hsq1 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
      rw [hnorm] at hsq1
      refine ⟨⟨?_, ?_⟩, by linarith, hw⟩
      · nlinarith [sq_nonneg (e x).2.1, sq_nonneg (e x).2.2]
      · nlinarith [sq_nonneg (e x).2.1, sq_nonneg (e x).2.2]
    · rintro ⟨_, hp, hw⟩
      have hsq1 : ‖x‖ ^ 2 < 1 := by rw [hnorm]; linarith
      exact ⟨hw, by nlinarith [norm_nonneg x]⟩
  have hθ_pos : 0 < dihedralTheta := by have := dihedralTheta_ge_rat; linarith
  have hθ_lt_pi : dihedralTheta < 2 * Real.pi := by
    have := dihedralTheta_le_rat; have := pi_gt_rat; linarith
  have hvolQ : volume Q = ENNReal.ofReal ((4 * Real.pi / 3) * dihedralAlpha) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hQm]
    have hfib : (fun z : ℝ => volume (Prod.mk z ⁻¹' Q)) =
        (Ioo (-1 : ℝ) 1).indicator (fun z => ENNReal.ofReal (dihedralTheta / 2 * (1 - z ^ 2))) := by
      ext z
      by_cases hz : z ∈ Ioo (-1 : ℝ) 1
      · rw [indicator_of_mem hz]
        have h1z : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
        let S : Set (ℝ × ℝ) :=
          {p | p.1 ^ 2 + p.2 ^ 2 < √(1 - z ^ 2) ^ 2 ∧ √2 * |p.2| < p.1}
        have hSm : MeasurableSet S := by
          have hS1 : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < √(1 - z ^ 2) ^ 2} :=
            (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2))
              continuous_const).measurableSet
          have hS2 : MeasurableSet {p : ℝ × ℝ | √2 * |p.2| < p.1} :=
            (isOpen_lt (continuous_const.mul (continuous_abs.comp continuous_snd))
              continuous_fst).measurableSet
          exact hS1.inter hS2
        have hset : Prod.mk z ⁻¹' Q = S := by
          ext p
          change (z ∈ Ioo (-1 : ℝ) 1 ∧ p.1 ^ 2 + p.2 ^ 2 < 1 - z ^ 2 ∧ √2 * |p.2| < p.1) ↔
            (p.1 ^ 2 + p.2 ^ 2 < √(1 - z ^ 2) ^ 2 ∧ √2 * |p.2| < p.1)
          rw [Real.sq_sqrt h1z]
          exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
        rw [hset, volume_polarSector_eq (R := √(1 - z ^ 2))
          (φ₁ := -dihedralTheta / 2) (φ₂ := dihedralTheta / 2)
          (Real.sqrt_nonneg _) (by linarith) (by linarith) (by linarith) S hSm]
        · rw [Real.sq_sqrt h1z]; congr 1; ring
        · intro r φ hr hφ1 hφ2
          have htrig : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
            calc (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
                = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
              _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          have hrad : r ^ 2 < √(1 - z ^ 2) ^ 2 ↔ r < √(1 - z ^ 2) :=
            ⟨fun h2 => by nlinarith [Real.sqrt_nonneg (1 - z ^ 2)],
             fun h2 => by nlinarith [Real.sqrt_nonneg (1 - z ^ 2)]⟩
          have hang : √2 * |r * Real.sin φ| < r * Real.cos φ ↔
              -dihedralTheta / 2 < φ ∧ φ < dihedralTheta / 2 := by
            rw [abs_mul, abs_of_pos hr, ← centralWedge_polar_iff hφ1 hφ2]
            exact ⟨fun hlt => lt_of_mul_lt_mul_left (by linarith) hr.le,
              fun hlt => by nlinarith⟩
          change ((r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 < √(1 - z ^ 2) ^ 2 ∧
            √2 * |r * Real.sin φ| < r * Real.cos φ) ↔ _
          rw [htrig, hrad, hang]
      · rw [indicator_of_notMem hz]
        have hset : Prod.mk z ⁻¹' Q = ∅ := by
          ext p; exact ⟨fun h => (hz h.1).elim, False.elim⟩
        rw [hset, measure_empty]
    have hcont_f : ContinuousOn (fun z : ℝ => dihedralTheta / 2 * (1 - z ^ 2)) (Icc (-1) 1) :=
      (continuous_const.mul (continuous_const.sub (continuous_pow 2))).continuousOn
    rw [hfib, lintegral_indicator measurableSet_Ioo,
      lintegral_Ioo_ofReal_eq_intervalIntegral
        (f := fun z => dihedralTheta / 2 * (1 - z ^ 2))
        (by norm_num) hcont_f
        (fun z hz => mul_nonneg (by positivity) (by nlinarith [hz.1, hz.2]))]
    congr 1
    rw [intervalIntegral.integral_const_mul,
      integral_sub intervalIntegrable_const (intervalIntegrable_pow 2),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, integral_pow]
    unfold dihedralAlpha
    field_simp [Real.pi_pos.ne']
    ring
  unfold ballFraction
  rw [hpre, hmp.measure_preimage hQm.nullMeasurableSet, hvolQ,
    ENNReal.toReal_ofReal (by unfold dihedralAlpha; positivity)]
  field_simp [Real.pi_pos.ne']

theorem coneFraction_openWedge_zero {n₁ n₂ : E3} (h : IsTetrahedralPair n₁ n₂) :
    coneFraction (openWedge n₁ n₂ 0 0) = dihedralAlpha := by
  rw [coneFraction_eq_ballFraction_of_cone, ballFraction_openWedge_zero h]
  · simp [openWedge]
  · intro x hx t ht
    change @inner ℝ E3 _ x n₁ < 0 ∧ @inner ℝ E3 _ x n₂ < 0 at hx
    change @inner ℝ E3 _ (t • x) n₁ < 0 ∧ @inner ℝ E3 _ (t • x) n₂ < 0
    simp only [inner_smul_left, conj_trivial]
    exact ⟨mul_neg_of_pos_of_neg ht hx.1, mul_neg_of_pos_of_neg ht hx.2⟩

/-! ## Vertex Cones, Householder Reflection Symmetry, and Solid-Angle Formula -/

/-- Triple of outward unit face normals `(n₁, n₂, n₃)` meeting at a regular-tetrahedron vertex. -/
def IsTetrahedralTriple (n₁ n₂ n₃ : E3) : Prop :=
  ‖n₁‖ = 1 ∧ ‖n₂‖ = 1 ∧ ‖n₃‖ = 1 ∧
  @inner ℝ E3 _ n₁ n₂ = -1 / 3 ∧ @inner ℝ E3 _ n₁ n₃ = -1 / 3 ∧ @inner ℝ E3 _ n₂ n₃ = -1 / 3

/-- Open vertex cone `{x ∈ ℝ³ | ⟪x, n₁⟫ < 0 ∧ ⟪x, n₂⟫ < 0 ∧ ⟪x, n₃⟫ < 0}`. -/
def openVertexCone (n₁ n₂ n₃ : E3) : Set E3 :=
  {x : E3 | @inner ℝ E3 _ x n₁ < 0 ∧ @inner ℝ E3 _ x n₂ < 0 ∧ @inner ℝ E3 _ x n₃ < 0}

lemma isOpen_openVertexCone (n₁ n₂ n₃ : E3) : IsOpen (openVertexCone n₁ n₂ n₃) :=
  (isOpen_openHalfSpace n₁ 0).inter ((isOpen_openHalfSpace n₂ 0).inter (isOpen_openHalfSpace n₃ 0))

/-- Involutive Householder reflection `x ↦ x - (2 * ⟪w, x⟫) • w` along a unit vector `w ∈ E3`. -/
noncomputable def householderLIE (w : E3) (hw : ‖w‖ = 1) : E3 ≃ₗᵢ[ℝ] E3 :=
  { toFun := fun x => x - (2 * @inner ℝ E3 _ w x) • w
    map_add' := fun x y => by
      simp only [inner_add_right, mul_add, add_smul]
      abel
    map_smul' := fun c x => by
      simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
      congr 2; ring
    invFun := fun x => x - (2 * @inner ℝ E3 _ w x) • w
    left_inv := fun x => by
      have hww : @inner ℝ E3 _ w w = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
      simp only [inner_sub_right, inner_smul_right, hww, mul_one]
      ext i
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    right_inv := fun x => by
      have hww : @inner ℝ E3 _ w w = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
      simp only [inner_sub_right, inner_smul_right, hww, mul_one]
      ext i
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    norm_map' := fun x => by
      change ‖x - (2 * @inner ℝ E3 _ w x) • w‖ = ‖x‖
      have hsq : ‖x - (2 * @inner ℝ E3 _ w x) • w‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [@norm_sub_sq_real E3, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hw, one_pow,
          mul_one, inner_smul_right, real_inner_comm w x]
        ring
      nlinarith [norm_nonneg (x - (2 * @inner ℝ E3 _ w x) • w), norm_nonneg x] }

/-- Open sign cell in `B₁` determined by strict signs `s : Fin 4 → Bool` against 4 normals `m`. -/
private def signCell (m : Fin 4 → E3) (s : Fin 4 → Bool) : Set E3 :=
  {x ∈ Metric.ball (0 : E3) 1 |
    ∀ k : Fin 4, if s k then @inner ℝ E3 _ x (m k) < 0 else 0 < @inner ℝ E3 _ x (m k)}

private lemma isOpen_signCell (m : Fin 4 → E3) (s : Fin 4 → Bool) :
    IsOpen (signCell m s) := by
  have heq : signCell m s =
      Metric.ball (0 : E3) 1 ∩
        ⋂ k : Fin 4, {x : E3 | if s k then @inner ℝ E3 _ x (m k) < 0 else 0 < @inner ℝ E3 _ x (m k)} := by
    ext x; simp [signCell]
  rw [heq]
  refine Metric.isOpen_ball.inter (isOpen_iInter_of_finite fun k => ?_)
  by_cases hsk : s k = true
  · simp only [hsk, ↓reduceIte]; exact isOpen_openHalfSpace (m k) 0
  · simp only [Bool.not_eq_true] at hsk
    simp only [hsk, Bool.false_eq_true, ↓reduceIte]
    exact isOpen_lt continuous_const (Continuous.inner continuous_id continuous_const)

private lemma disjoint_signCell (m : Fin 4 → E3) {s₁ s₂ : Fin 4 → Bool} (hne : s₁ ≠ s₂) :
    Disjoint (signCell m s₁) (signCell m s₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hex : ∃ k : Fin 4, s₁ k ≠ s₂ k := by
    by_contra hall
    exact hne (funext fun k => not_ne_iff.mp fun hk => hall ⟨k, hk⟩)
  rcases hex with ⟨k, hk⟩
  have h1 := hx1.2 k
  have h2 := hx2.2 k
  cases hs1 : s₁ k <;> cases hs2 : s₂ k
  · exact hk (hs1.trans hs2.symm)
  · simp only [hs1, Bool.false_eq_true, ↓reduceIte] at h1
    simp only [hs2, ↓reduceIte] at h2
    linarith
  · simp only [hs1, ↓reduceIte] at h1
    simp only [hs2, Bool.false_eq_true, ↓reduceIte] at h2
    linarith
  · exact hk (hs1.trans hs2.symm)

private lemma ballFraction_eq_sum_signCell (m : Fin 4 → E3)
    (hm_norm : ∀ k : Fin 4, ‖m k‖ = 1)
    (P : (Fin 4 → Bool) → Prop) [DecidablePred P]
    (U : Set E3)
    (hU_sub : (⋃ s ∈ Finset.univ.filter P, signCell m s) ⊆ U ∩ Metric.ball (0 : E3) 1)
    (hU_cov : U ∩ Metric.ball (0 : E3) 1 ⊆
      (⋃ s ∈ Finset.univ.filter P, signCell m s) ∪
        ⋃ k : Fin 4, {x : E3 | @inner ℝ E3 _ x (m k) = 0}) :
    ballFraction U = ∑ s ∈ Finset.univ.filter P, ballFraction (signCell m s) := by
  let U0 := ⋃ s ∈ Finset.univ.filter P, signCell m s
  let H := ⋃ k : Fin 4, {x : E3 | @inner ℝ E3 _ x (m k) = 0}
  have hH_null : volume H = 0 :=
    measure_iUnion_null fun k => volume_hyperplane_eq_zero (m k) (hm_norm k) 0
  have hvol_le1 : volume U0 ≤ volume (U ∩ Metric.ball (0 : E3) 1) := measure_mono hU_sub
  have hvol_le2 : volume (U ∩ Metric.ball (0 : E3) 1) ≤ volume U0 := by
    calc volume (U ∩ Metric.ball (0 : E3) 1)
        ≤ volume (U0 ∪ H) := measure_mono hU_cov
      _ ≤ volume U0 + volume H := measure_union_le U0 H
      _ = volume U0 := by rw [hH_null, add_zero]
  have hvol_eq : volume (U ∩ Metric.ball (0 : E3) 1) = volume U0 :=
    le_antisymm hvol_le2 hvol_le1
  have hpd : (↑(Finset.univ.filter P) : Set (Fin 4 → Bool)).PairwiseDisjoint (signCell m) :=
    fun _ _ _ _ hne => disjoint_signCell m hne
  have hmeas : ∀ s ∈ Finset.univ.filter P, MeasurableSet (signCell m s) :=
    fun s _ => (isOpen_signCell m s).measurableSet
  have hsum : volume U0 = ∑ s ∈ Finset.univ.filter P, volume (signCell m s) :=
    measure_biUnion_finset hpd hmeas
  have hcell_inter : ∀ s, signCell m s ∩ Metric.ball (0 : E3) 1 = signCell m s := by
    intro s; ext x; exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩
  have hfin : ∀ s ∈ Finset.univ.filter P, volume (signCell m s) ≠ ⊤ := fun s _ =>
    (((measure_mono fun _ hx => hx.1) : volume (signCell m s) ≤ volume (Metric.ball (0 : E3) 1)).trans_lt
      measure_ball_lt_top).ne
  unfold ballFraction
  simp_rw [hcell_inter]
  rw [hvol_eq, hsum, ENNReal.toReal_sum hfin, Finset.sum_div]

/-- Every regular-tetrahedron vertex cone `openVertexCone n₁ n₂ n₃` has
`ballFraction = vertexSolidFraction`. -/
theorem ballFraction_openVertexCone {n₁ n₂ n₃ : E3} (h : IsTetrahedralTriple n₁ n₂ n₃) :
    ballFraction (openVertexCone n₁ n₂ n₃) = vertexSolidFraction := by
  rcases h with ⟨hn1, hn2, hn3, h12, h13, h23⟩
  let n₄ : E3 := -(n₁ + n₂ + n₃)
  have h21 : @inner ℝ E3 _ n₂ n₁ = -1 / 3 := by rw [real_inner_comm]; exact h12
  have h31 : @inner ℝ E3 _ n₃ n₁ = -1 / 3 := by rw [real_inner_comm]; exact h13
  have h32 : @inner ℝ E3 _ n₃ n₂ = -1 / 3 := by rw [real_inner_comm]; exact h23
  have h14 : @inner ℝ E3 _ n₁ n₄ = -1 / 3 := by
    dsimp [n₄]; simp [inner_neg_right, inner_add_right, hn1, h12, h13]; norm_num
  have h24 : @inner ℝ E3 _ n₂ n₄ = -1 / 3 := by
    dsimp [n₄]; simp [inner_neg_right, inner_add_right, h21, hn2, h23]; norm_num
  have h34 : @inner ℝ E3 _ n₃ n₄ = -1 / 3 := by
    dsimp [n₄]; simp [inner_neg_right, inner_add_right, h31, h32, hn3]; norm_num
  have hn4 : ‖n₄‖ = 1 := by
    have h44 : @inner ℝ E3 _ n₄ n₄ = 1 := by
      change @inner ℝ E3 _ (-(n₁ + n₂ + n₃)) n₄ = 1
      rw [inner_neg_left, inner_add_left, inner_add_left, h14, h24, h34]
      norm_num
    rw [real_inner_self_eq_norm_sq] at h44
    nlinarith [norm_nonneg n₄]
  let m : Fin 4 → E3 := ![n₁, n₂, n₃, n₄]
  have hm_norm : ∀ k : Fin 4, ‖m k‖ = 1 := by
    intro k; fin_cases k <;> simp [m, hn1, hn2, hn3, hn4]
  have hm_inner : ∀ i j : Fin 4, i ≠ j → @inner ℝ E3 _ (m i) (m j) = -1 / 3 := by
    intro i j hij
    have h41 : @inner ℝ E3 _ n₄ n₁ = -1 / 3 := by rw [real_inner_comm]; exact h14
    have h42 : @inner ℝ E3 _ n₄ n₂ = -1 / 3 := by rw [real_inner_comm]; exact h24
    have h43 : @inner ℝ E3 _ n₄ n₃ = -1 / 3 := by rw [real_inner_comm]; exact h34
    fin_cases i <;> fin_cases j <;>
      first
      | contradiction
      | simp [m, h12, h13, h23, h21, h31, h32, h14, h24, h34, h41, h42, h43]
  have hm_sum : ∀ x : E3, ∑ k : Fin 4, @inner ℝ E3 _ x (m k) = 0 := by
    intro x
    rw [Fin.sum_univ_four]
    dsimp [m, n₄]
    simp only [inner_neg_right, inner_add_right]
    ring
  have hcell_all_true : ballFraction (signCell m (fun _ => true)) = 0 := by
    have hemp : signCell m (fun _ => true) = ∅ := by
      ext x
      simp only [signCell, ↓reduceIte, mem_empty_iff_false, iff_false]
      rintro ⟨_, hall⟩
      have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
      have hsum := hm_sum x
      rw [Fin.sum_univ_four] at hsum
      linarith
    simp [ballFraction, hemp]
  have hcell_all_false : ballFraction (signCell m (fun _ => false)) = 0 := by
    have hemp : signCell m (fun _ => false) = ∅ := by
      ext x
      simp only [signCell, Bool.false_eq_true, ↓reduceIte, mem_empty_iff_false, iff_false]
      rintro ⟨_, hall⟩
      have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
      have hsum := hm_sum x
      rw [Fin.sum_univ_four] at hsum
      linarith
    simp [ballFraction, hemp]
  let sTriple : Fin 4 → (Fin 4 → Bool) := fun l k => decide (k ≠ l)
  have hcone_eq_s3 : ballFraction (openVertexCone n₁ n₂ n₃) = ballFraction (signCell m (sTriple 3)) := by
    have h1 := ballFraction_eq_sum_signCell m hm_norm (fun s => s 0 = true ∧ s 1 = true ∧ s 2 = true)
      (openVertexCone n₁ n₂ n₃)
      (by
        intro x hx
        rcases mem_iUnion₂.mp hx with ⟨s, hs, hxs⟩
        rw [Finset.mem_filter] at hs
        have h0 := hxs.2 0; have h1' := hxs.2 1; have h2' := hxs.2 2
        simp only [hs.2.1, ↓reduceIte] at h0
        simp only [hs.2.2.1, ↓reduceIte] at h1'
        simp only [hs.2.2.2, ↓reduceIte] at h2'
        exact ⟨⟨h0, h1', h2'⟩, hxs.1⟩)
      (by
        rintro x ⟨⟨hx0, hx1, hx2⟩, hxb⟩
        by_cases hz : ∃ k : Fin 4, @inner ℝ E3 _ x (m k) = 0
        · rcases hz with ⟨k, hk⟩
          exact Or.inr (mem_iUnion.mpr ⟨k, hk⟩)
        · have hnz : ∀ k : Fin 4, @inner ℝ E3 _ x (m k) ≠ 0 := fun k hk => hz ⟨k, hk⟩
          let sx : Fin 4 → Bool := fun k => decide (@inner ℝ E3 _ x (m k) < 0)
          refine Or.inl (mem_iUnion₂.mpr ⟨sx, ?_, ⟨hxb, fun k => ?_⟩⟩)
          · rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, decide_eq_true hx0, decide_eq_true hx1, decide_eq_true hx2⟩
          · by_cases hlt : @inner ℝ E3 _ x (m k) < 0
            · simp [sx, hlt]
            · have hpos : 0 < @inner ℝ E3 _ x (m k) :=
                lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (hnz k))
              simp [sx, hlt, hpos])
    rw [h1]
    have hfilt : Finset.univ.filter (fun s : Fin 4 → Bool => s 0 = true ∧ s 1 = true ∧ s 2 = true) =
        {sTriple 3, fun _ => true} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hs0, hs1, hs2⟩
        cases hs3 : s 3
        · left; ext k; fin_cases k <;> simp [sTriple, hs0, hs1, hs2, hs3]
        · right; ext k; fin_cases k <;> simp [hs0, hs1, hs2, hs3]
      · rintro (rfl | rfl) <;> simp [sTriple]
    have hne_s : sTriple 3 ≠ (fun _ => true) := by
      intro he; have := congr_fun he 3; simp [sTriple] at this
    rw [hfilt, Finset.sum_pair hne_s, hcell_all_true, add_zero]
  have htriple_symm : ∀ l : Fin 4,
      ballFraction (signCell m (sTriple l)) = ballFraction (signCell m (sTriple 3)) := by
    intro l
    by_cases hl : l = 3
    · rw [hl]
    · let w : E3 := √(3 / 8 : ℝ) • (m l - m 3)
      have hw : ‖w‖ = 1 := norm_wedgeBisectorU1 ⟨hm_norm 3, hm_norm l, hm_inner 3 l (Ne.symm hl)⟩
      let R := householderLIE w hw
      have hmpR : MeasurePreserving R volume volume := R.measurePreserving
      have h38_43 : √(3 / 8 : ℝ) * (4 / 3 : ℝ) = √(2 / 3 : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3), ← Real.sqrt_mul (by norm_num)]
        congr 1; norm_num
      have hwm_l : @inner ℝ E3 _ w (m l) = √(2 / 3 : ℝ) := by
        dsimp [w]
        rw [inner_smul_left, conj_trivial, inner_sub_left,
          real_inner_self_eq_norm_sq, hm_norm l, one_pow, hm_inner 3 l (Ne.symm hl)]
        linarith
      have hwm_3 : @inner ℝ E3 _ w (m 3) = -√(2 / 3 : ℝ) := by
        dsimp [w]
        rw [inner_smul_left, conj_trivial, inner_sub_left,
          real_inner_self_eq_norm_sq, hm_norm 3, one_pow, hm_inner l 3 hl]
        linarith
      have hR_m : ∀ k : Fin 4, R (m k) = m (Equiv.swap l 3 k) := by
        intro k
        dsimp [R, householderLIE]
        by_cases hkl : k = l
        · subst hkl
          rw [Equiv.swap_apply_left, hwm_l]
          dsimp [w]
          rw [smul_smul]
          have hc : (2 * √(2 / 3 : ℝ) * √(3 / 8 : ℝ) : ℝ) = 1 := by
            linarith [sqrt_two_thirds_mul_three_eighths]
          rw [hc, one_smul]; abel
        · by_cases hk3 : k = 3
          · subst hk3
            rw [Equiv.swap_apply_right, hwm_3]
            dsimp [w]
            rw [smul_smul]
            have hc : (2 * -√(2 / 3 : ℝ) * √(3 / 8 : ℝ) : ℝ) = -1 := by
              linarith [sqrt_two_thirds_mul_three_eighths]
            rw [hc, neg_one_smul]; abel
          · rw [Equiv.swap_apply_of_ne_of_ne hkl hk3]
            have hwk : @inner ℝ E3 _ w (m k) = 0 := by
              dsimp [w]
              rw [inner_smul_left, conj_trivial, inner_sub_left,
                hm_inner l k (Ne.symm hkl), hm_inner 3 k (Ne.symm hk3)]
              norm_num
            rw [hwk, mul_zero, zero_smul, sub_zero]
      have hswap_s : ∀ k : Fin 4, sTriple 3 (Equiv.swap l 3 k) = sTriple l k := by
        intro k
        dsimp [sTriple]
        by_cases hkl : k = l
        · subst hkl; simp [Equiv.swap_apply_left]
        · by_cases hk3 : k = 3
          · subst hk3; simp [Equiv.swap_apply_right, hl, hkl]
          · simp [Equiv.swap_apply_of_ne_of_ne hkl hk3, hkl, hk3]
      have hpre : R ⁻¹' signCell m (sTriple 3) = signCell m (sTriple l) := by
        ext x
        have hnormR : ‖R x‖ = ‖x‖ := R.norm_map x
        change (dist (R x) 0 < 1 ∧
            ∀ k : Fin 4, if sTriple 3 k then @inner ℝ E3 _ (R x) (m k) < 0 else 0 < @inner ℝ E3 _ (R x) (m k)) ↔
          (dist x 0 < 1 ∧
            ∀ k : Fin 4, if sTriple l k then @inner ℝ E3 _ x (m k) < 0 else 0 < @inner ℝ E3 _ x (m k))
        rw [dist_zero_right, dist_zero_right, hnormR]
        refine and_congr_right fun _ => ?_
        constructor
        · intro hall k
          have h1 := hall (Equiv.swap l 3 k)
          have hin : @inner ℝ E3 _ (R x) (m (Equiv.swap l 3 k)) = @inner ℝ E3 _ x (m k) := by
            rw [← hR_m k, LinearIsometryEquiv.inner_map_map]
          rwa [hin, hswap_s k] at h1
        · intro hall k
          have h1 := hall (Equiv.swap l 3 k)
          have hin : @inner ℝ E3 _ (R x) (m k) = @inner ℝ E3 _ x (m (Equiv.swap l 3 k)) := by
            have hk_eq : m k = R (m (Equiv.swap l 3 k)) := by
              rw [hR_m, Equiv.swap_apply_self]
            conv_lhs => rw [hk_eq]
            exact LinearIsometryEquiv.inner_map_map R x _
          have hs_eq : sTriple 3 k = sTriple l (Equiv.swap l 3 k) := by
            have := hswap_s (Equiv.swap l 3 k)
            rwa [Equiv.swap_apply_self] at this
          rw [hin, hs_eq]
          exact h1
      have hcell_inter : ∀ s, signCell m s ∩ Metric.ball (0 : E3) 1 = signCell m s := by
        intro s; ext x; exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩
      unfold ballFraction
      rw [hcell_inter, hcell_inter, ← hpre,
        hmpR.measure_preimage (isOpen_signCell m (sTriple 3)).measurableSet.nullMeasurableSet]
  have hsum_all : (∑ s : Fin 4 → Bool, ballFraction (signCell m s)) = 1 := by
    have h1 := ballFraction_eq_sum_signCell m hm_norm (fun _ => True) univ
      (by intro x hx; rcases mem_iUnion₂.mp hx with ⟨s, _, hxs⟩; exact ⟨trivial, hxs.1⟩)
      (by
        rintro x ⟨_, hxb⟩
        by_cases hz : ∃ k : Fin 4, @inner ℝ E3 _ x (m k) = 0
        · rcases hz with ⟨k, hk⟩; exact Or.inr (mem_iUnion.mpr ⟨k, hk⟩)
        · have hnz : ∀ k : Fin 4, @inner ℝ E3 _ x (m k) ≠ 0 := fun k hk => hz ⟨k, hk⟩
          let sx : Fin 4 → Bool := fun k => decide (@inner ℝ E3 _ x (m k) < 0)
          refine Or.inl (mem_iUnion₂.mpr ⟨sx, by simp, ⟨hxb, fun k => ?_⟩⟩)
          by_cases hlt : @inner ℝ E3 _ x (m k) < 0
          · simp [sx, hlt]
          · have hpos : 0 < @inner ℝ E3 _ x (m k) :=
              lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (hnz k))
            simp [sx, hlt, hpos])
    have huniv : ballFraction univ = 1 := by
      unfold ballFraction
      rw [univ_inter, volume_unitBall_toReal, div_self (by positivity)]
    rw [huniv] at h1
    simpa using h1.symm
  have hsum_half : ∀ k : Fin 4,
      (∑ s ∈ Finset.univ.filter (fun s : Fin 4 → Bool => s k = true),
        ballFraction (signCell m s)) = 1 / 2 := by
    intro k
    rw [← ballFraction_openHalfSpace_zero (m k) (hm_norm k)]
    refine (ballFraction_eq_sum_signCell m hm_norm (fun s => s k = true)
      (openHalfSpace (m k) 0) ?_ ?_).symm
    · intro x hx
      rcases mem_iUnion₂.mp hx with ⟨s, hs, hxs⟩
      rw [Finset.mem_filter] at hs
      have hk := hxs.2 k; simp only [hs.2, ↓reduceIte] at hk
      exact ⟨hk, hxs.1⟩
    · rintro x ⟨hxk, hxb⟩
      by_cases hz : ∃ j : Fin 4, @inner ℝ E3 _ x (m j) = 0
      · rcases hz with ⟨j, hj⟩; exact Or.inr (mem_iUnion.mpr ⟨j, hj⟩)
      · have hnz : ∀ j : Fin 4, @inner ℝ E3 _ x (m j) ≠ 0 := fun j hj => hz ⟨j, hj⟩
        let sx : Fin 4 → Bool := fun j => decide (@inner ℝ E3 _ x (m j) < 0)
        refine Or.inl (mem_iUnion₂.mpr ⟨sx, ?_, ⟨hxb, fun j => ?_⟩⟩)
        · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, decide_eq_true hxk⟩
        · by_cases hlt : @inner ℝ E3 _ x (m j) < 0
          · simp [sx, hlt]
          · have hpos : 0 < @inner ℝ E3 _ x (m j) :=
              lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (hnz j))
            simp [sx, hlt, hpos]
  have hsum_wedge : ∀ i j : Fin 4, i ≠ j →
      (∑ s ∈ Finset.univ.filter (fun s : Fin 4 → Bool => s i = true ∧ s j = true),
        ballFraction (signCell m s)) = dihedralAlpha := by
    intro i j hij
    rw [← ballFraction_openWedge_zero ⟨hm_norm i, hm_norm j, hm_inner i j hij⟩]
    refine (ballFraction_eq_sum_signCell m hm_norm (fun s => s i = true ∧ s j = true)
      (openWedge (m i) (m j) 0 0) ?_ ?_).symm
    · intro x hx
      rcases mem_iUnion₂.mp hx with ⟨s, hs, hxs⟩
      rw [Finset.mem_filter] at hs
      have hi := hxs.2 i; simp only [hs.2.1, ↓reduceIte] at hi
      have hj := hxs.2 j; simp only [hs.2.2, ↓reduceIte] at hj
      exact ⟨⟨hi, hj⟩, hxs.1⟩
    · rintro x ⟨⟨hxi, hxj⟩, hxb⟩
      by_cases hz : ∃ k : Fin 4, @inner ℝ E3 _ x (m k) = 0
      · rcases hz with ⟨k, hk⟩; exact Or.inr (mem_iUnion.mpr ⟨k, hk⟩)
      · have hnz : ∀ k : Fin 4, @inner ℝ E3 _ x (m k) ≠ 0 := fun k hk => hz ⟨k, hk⟩
        let sx : Fin 4 → Bool := fun k => decide (@inner ℝ E3 _ x (m k) < 0)
        refine Or.inl (mem_iUnion₂.mpr ⟨sx, ?_, ⟨hxb, fun k => ?_⟩⟩)
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, decide_eq_true hxi, decide_eq_true hxj⟩
        · by_cases hlt : @inner ℝ E3 _ x (m k) < 0
          · simp [sx, hlt]
          · have hpos : 0 < @inner ℝ E3 _ x (m k) :=
              lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (hnz k))
            simp [sx, hlt, hpos]
  let c : (Fin 4 → Bool) → ℝ := fun s => ballFraction (signCell m s)
  have hc_true : c (fun _ => true) = 0 := hcell_all_true
  have hc_false : c (fun _ => false) = 0 := hcell_all_false
  have hc_t0 : c (sTriple 0) = c (sTriple 3) := htriple_symm 0
  have hc_t1 : c (sTriple 1) = c (sTriple 3) := htriple_symm 1
  have hc_t2 : c (sTriple 2) = c (sTriple 3) := htriple_symm 2
  let b1 : (Fin 4 → Bool) → ℝ := fun s =>
    ∑ k : Fin 4, if s k = true then 1 else 0
  let b2 : (Fin 4 → Bool) → ℝ := fun s =>
    (∑ i : Fin 4, ∑ j : Fin 4, if i.val < j.val ∧ s i = true ∧ s j = true then 1 else 0)
  have h_b1_sum : (∑ s : Fin 4 → Bool, b1 s * c s) = 2 := by
    dsimp only [b1]
    simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    have hhalf : ∀ k : Fin 4, (∑ s : Fin 4 → Bool, if s k = true then c s else 0) = 1 / 2 := by
      intro k
      rw [← Finset.sum_filter]
      exact hsum_half k
    simp_rw [hhalf, Fin.sum_univ_four]
    norm_num
  have h_b2_sum : (∑ s : Fin 4 → Bool, b2 s * c s) = 6 * dihedralAlpha := by
    dsimp only [b2]
    simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext i; rw [Finset.sum_comm]
    have hpair : ∀ i j : Fin 4,
        (∑ s : Fin 4 → Bool, if i.val < j.val ∧ s i = true ∧ s j = true then c s else 0) =
          if i.val < j.val then dihedralAlpha else 0 := by
      intro i j
      by_cases hij : i.val < j.val
      · simp only [hij, true_and, ↓reduceIte]
        rw [← Finset.sum_filter]
        exact hsum_wedge i j (fun h => by subst h; omega)
      · simp only [hij, false_and, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [hpair]
    rw [Fin.sum_univ_four]
    simp only [Fin.sum_univ_four]
    norm_num
    ring
  have hpointwise : ∀ s : Fin 4 → Bool,
      (1 - b1 s + b2 s) * c s =
        (if s = sTriple 0 then c s else 0) +
        (if s = sTriple 1 then c s else 0) +
        (if s = sTriple 2 then c s else 0) +
        (if s = sTriple 3 then c s else 0) := by
    intro s
    cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;> cases h3 : s 3
    · have hs : s = (fun _ => false) := by ext k; fin_cases k <;> simp [h0, h1, h2, h3]
      subst hs
      have hne0 : (fun _ : Fin 4 => false) ≠ sTriple 0 := by
        intro he; have := congr_fun he 1; simp [sTriple] at this
      have hne1 : (fun _ : Fin 4 => false) ≠ sTriple 1 := by
        intro he; have := congr_fun he 0; simp [sTriple] at this
      have hne2 : (fun _ : Fin 4 => false) ≠ sTriple 2 := by
        intro he; have := congr_fun he 0; simp [sTriple] at this
      have hne3 : (fun _ : Fin 4 => false) ≠ sTriple 3 := by
        intro he; have := congr_fun he 0; simp [sTriple] at this
      simp [hc_false, hne0, hne1, hne2, hne3]
    all_goals
      try
        have hcoeff : 1 - b1 s + b2 s = 0 := by
          dsimp only [b1, b2]
          simp only [Fin.sum_univ_four, h0, h1, h2, h3]
          norm_num
        have hne0 : s ≠ sTriple 0 := by
          intro he
          have e0 := congr_fun he 0; have e1 := congr_fun he 1
          have e2 := congr_fun he 2; have e3 := congr_fun he 3
          rw [h0] at e0; rw [h1] at e1; rw [h2] at e2; rw [h3] at e3
          dsimp [sTriple] at e0 e1 e2 e3
          revert e0 e1 e2 e3; decide
        have hne1 : s ≠ sTriple 1 := by
          intro he
          have e0 := congr_fun he 0; have e1 := congr_fun he 1
          have e2 := congr_fun he 2; have e3 := congr_fun he 3
          rw [h0] at e0; rw [h1] at e1; rw [h2] at e2; rw [h3] at e3
          dsimp [sTriple] at e0 e1 e2 e3
          revert e0 e1 e2 e3; decide
        have hne2 : s ≠ sTriple 2 := by
          intro he
          have e0 := congr_fun he 0; have e1 := congr_fun he 1
          have e2 := congr_fun he 2; have e3 := congr_fun he 3
          rw [h0] at e0; rw [h1] at e1; rw [h2] at e2; rw [h3] at e3
          dsimp [sTriple] at e0 e1 e2 e3
          revert e0 e1 e2 e3; decide
        have hne3 : s ≠ sTriple 3 := by
          intro he
          have e0 := congr_fun he 0; have e1 := congr_fun he 1
          have e2 := congr_fun he 2; have e3 := congr_fun he 3
          rw [h0] at e0; rw [h1] at e1; rw [h2] at e2; rw [h3] at e3
          dsimp [sTriple] at e0 e1 e2 e3
          revert e0 e1 e2 e3; decide
        simp only [hcoeff, zero_mul, hne0, hne1, hne2, hne3, ↓reduceIte]
        norm_num
    · have hs : s = sTriple 0 := by ext k; fin_cases k <;> simp [sTriple, h0, h1, h2, h3]
      subst hs
      have hcoeff : 1 - b1 (sTriple 0) + b2 (sTriple 0) = 1 := by
        dsimp only [b1, b2]; simp only [Fin.sum_univ_four, h0, h1, h2, h3]; norm_num
      have hne1 : sTriple 0 ≠ sTriple 1 := by intro he; have := congr_fun he 0; simp [sTriple] at this
      have hne2 : sTriple 0 ≠ sTriple 2 := by intro he; have := congr_fun he 0; simp [sTriple] at this
      have hne3 : sTriple 0 ≠ sTriple 3 := by intro he; have := congr_fun he 0; simp [sTriple] at this
      simp only [hcoeff, one_mul, hne1, hne2, hne3, ↓reduceIte]; ring
    · have hs : s = sTriple 1 := by ext k; fin_cases k <;> simp [sTriple, h0, h1, h2, h3]
      subst hs
      have hcoeff : 1 - b1 (sTriple 1) + b2 (sTriple 1) = 1 := by
        dsimp only [b1, b2]; simp only [Fin.sum_univ_four, h0, h1, h2, h3]; norm_num
      have hne0 : sTriple 1 ≠ sTriple 0 := by intro he; have := congr_fun he 1; simp [sTriple] at this
      have hne2 : sTriple 1 ≠ sTriple 2 := by intro he; have := congr_fun he 1; simp [sTriple] at this
      have hne3 : sTriple 1 ≠ sTriple 3 := by intro he; have := congr_fun he 1; simp [sTriple] at this
      simp only [hcoeff, one_mul, hne0, hne2, hne3, ↓reduceIte]; ring
    · have hs : s = sTriple 2 := by ext k; fin_cases k <;> simp [sTriple, h0, h1, h2, h3]
      subst hs
      have hcoeff : 1 - b1 (sTriple 2) + b2 (sTriple 2) = 1 := by
        dsimp only [b1, b2]; simp only [Fin.sum_univ_four, h0, h1, h2, h3]; norm_num
      have hne0 : sTriple 2 ≠ sTriple 0 := by intro he; have := congr_fun he 2; simp [sTriple] at this
      have hne1 : sTriple 2 ≠ sTriple 1 := by intro he; have := congr_fun he 2; simp [sTriple] at this
      have hne3 : sTriple 2 ≠ sTriple 3 := by intro he; have := congr_fun he 2; simp [sTriple] at this
      simp only [hcoeff, one_mul, hne0, hne1, hne3, ↓reduceIte]; ring
    · have hs : s = sTriple 3 := by ext k; fin_cases k <;> simp [sTriple, h0, h1, h2, h3]
      subst hs
      have hcoeff : 1 - b1 (sTriple 3) + b2 (sTriple 3) = 1 := by
        dsimp only [b1, b2]; simp only [Fin.sum_univ_four, h0, h1, h2, h3]; norm_num
      have hne0 : sTriple 3 ≠ sTriple 0 := by intro he; have := congr_fun he 3; simp [sTriple] at this
      have hne1 : sTriple 3 ≠ sTriple 1 := by intro he; have := congr_fun he 3; simp [sTriple] at this
      have hne2 : sTriple 3 ≠ sTriple 2 := by intro he; have := congr_fun he 3; simp [sTriple] at this
      simp only [hcoeff, one_mul, hne0, hne1, hne2, ↓reduceIte]; ring
    · have hs : s = (fun _ => true) := by ext k; fin_cases k <;> simp [h0, h1, h2, h3]
      subst hs
      have hne0 : (fun _ : Fin 4 => true) ≠ sTriple 0 := by
        intro he; have := congr_fun he 0; simp [sTriple] at this
      have hne1 : (fun _ : Fin 4 => true) ≠ sTriple 1 := by
        intro he; have := congr_fun he 1; simp [sTriple] at this
      have hne2 : (fun _ : Fin 4 => true) ≠ sTriple 2 := by
        intro he; have := congr_fun he 2; simp [sTriple] at this
      have hne3 : (fun _ : Fin 4 => true) ≠ sTriple 3 := by
        intro he; have := congr_fun he 3; simp [sTriple] at this
      simp [hc_true, hne0, hne1, hne2, hne3]
  have hlin : 1 - 2 + 6 * dihedralAlpha = 4 * c (sTriple 3) := by
    have hsum_pw := Finset.sum_congr rfl (fun s (_ : s ∈ Finset.univ) => hpointwise s)
    have hlhs : (∑ s : Fin 4 → Bool, (1 - b1 s + b2 s) * c s) = 1 - 2 + 6 * dihedralAlpha := by
      have hsplit : ∀ s, (1 - b1 s + b2 s) * c s = c s - b1 s * c s + b2 s * c s := fun _ => by ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hsum_all, h_b1_sum, h_b2_sum]
    have hrhs : (∑ s : Fin 4 → Bool,
        ((if s = sTriple 0 then c s else 0) +
         (if s = sTriple 1 then c s else 0) +
         (if s = sTriple 2 then c s else 0) +
         (if s = sTriple 3 then c s else 0))) = 4 * c (sTriple 3) := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hc_t0, hc_t1, hc_t2]; ring
    linarith
  rw [hcone_eq_s3]
  change c (sTriple 3) = vertexSolidFraction
  have hval : c (sTriple 3) = (6 * dihedralAlpha - 1) / 4 := by linarith
  rw [hval]
  unfold vertexSolidFraction dihedralAlpha
  field_simp [Real.pi_pos.ne']
  ring

theorem coneFraction_openVertexCone {n₁ n₂ n₃ : E3} (h : IsTetrahedralTriple n₁ n₂ n₃) :
    coneFraction (openVertexCone n₁ n₂ n₃) = vertexSolidFraction := by
  rw [coneFraction_eq_ballFraction_of_cone, ballFraction_openVertexCone h]
  · simp [openVertexCone]
  · intro x hx t ht
    change @inner ℝ E3 _ x n₁ < 0 ∧ @inner ℝ E3 _ x n₂ < 0 ∧ @inner ℝ E3 _ x n₃ < 0 at hx
    change @inner ℝ E3 _ (t • x) n₁ < 0 ∧ @inner ℝ E3 _ (t • x) n₂ < 0 ∧
      @inner ℝ E3 _ (t • x) n₃ < 0
    simp only [inner_smul_left, conj_trivial]
    exact ⟨mul_neg_of_pos_of_neg ht hx.1,
      mul_neg_of_pos_of_neg ht hx.2.1,
      mul_neg_of_pos_of_neg ht hx.2.2⟩

end TruthMines.TetrahedronPackingDensity
