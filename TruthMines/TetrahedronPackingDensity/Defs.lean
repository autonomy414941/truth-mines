import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Order.LiminfLimsup

/-!
# Definitions for Regular Tetrahedron Packings and Upper Packing Density in `ℝ³`

This module defines congruent regular tetrahedra of arbitrary edge length `a > 0` in three-dimensional
Euclidean space `E3 := EuclideanSpace ℝ (Fin 3)` (allowing arbitrary three-dimensional rotations,
reflections, and translations), packings with pairwise-disjoint interiors, finite-window packing
densities in closed Euclidean balls and closed axis-aligned cubes, asymptotic upper packing
densities (both fixed-center and translation-uniform), and the geometric constants appearing in the
multi-radius wedge/cap local-to-global density upper bound.
-/

set_option autoImplicit false

namespace TruthMines.TetrahedronPackingDensity

open MeasureTheory Set Filter

/-- Three-dimensional Euclidean space `ℝ³` equipped with the standard `L²` Euclidean metric and
3D Lebesgue measure `volume`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Helper constructor for a point `(x, y, z)` in `E3`. -/
def vec3 (x y z : ℝ) : E3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, z]

@[simp] lemma vec3_apply_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl
@[simp] lemma vec3_apply_one (x y z : ℝ) : vec3 x y z 1 = y := rfl
@[simp] lemma vec3_apply_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

lemma norm_sq_eq (p : E3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

lemma dist_sq_eq (p q : E3) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  rfl

lemma inner_eq (p q : E3) :
    @inner ℝ E3 _ p q = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

/-! ## Regular Tetrahedra and Packings in `ℝ³` -/

/-- A subset `T ⊆ ℝ³` is a regular tetrahedron of edge length `a` if `a > 0` and `T` is the convex
hull of four vertices at mutual Euclidean distance `a`. This intrinsic Euclidean definition includes
all rotated, reflected, and translated congruent regular tetrahedra of edge length `a`. -/
def IsRegularTetrahedron (a : ℝ) (T : Set E3) : Prop :=
  0 < a ∧ ∃ v : Fin 4 → E3,
    (∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = a) ∧
    T = convexHull ℝ (Set.range v)

/-- Vertices of a standard reference regular tetrahedron of edge length `a`, inscribed in the
cube `[-a / (2√2), a / (2√2)]³`. -/
noncomputable def stdTetrahedronVertices (a : ℝ) : Fin 4 → E3
  | 0 => vec3 (a / (2 * √2)) (a / (2 * √2)) (a / (2 * √2))
  | 1 => vec3 (a / (2 * √2)) (-(a / (2 * √2))) (-(a / (2 * √2)))
  | 2 => vec3 (-(a / (2 * √2))) (a / (2 * √2)) (-(a / (2 * √2)))
  | 3 => vec3 (-(a / (2 * √2))) (-(a / (2 * √2))) (a / (2 * √2))

/-- Standard reference regular tetrahedron of edge length `a` centered at the origin. -/
noncomputable def stdRegularTetrahedron (a : ℝ) : Set E3 :=
  convexHull ℝ (Set.range (stdTetrahedronVertices a))

lemma dist_stdTetrahedronVertices {a : ℝ} (ha : 0 ≤ a) {i j : Fin 4} (hij : i ≠ j) :
    dist (stdTetrahedronVertices a i) (stdTetrahedronVertices a j) = a := by
  have hsq : dist (stdTetrahedronVertices a i) (stdTetrahedronVertices a j) ^ 2 = a ^ 2 := by
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    fin_cases i <;> fin_cases j <;>
      first
      | contradiction
      | (rw [dist_sq_eq];
         simp only [stdTetrahedronVertices, vec3_apply_zero, vec3_apply_one, vec3_apply_two];
         field_simp [hne]; rw [h2]; ring)
  nlinarith [dist_nonneg (x := stdTetrahedronVertices a i) (y := stdTetrahedronVertices a j)]

/-- The standard reference regular tetrahedron of edge length `a > 0` satisfies
`IsRegularTetrahedron a`. -/
theorem isRegularTetrahedron_std {a : ℝ} (ha : 0 < a) :
    IsRegularTetrahedron a (stdRegularTetrahedron a) :=
  ⟨ha, stdTetrahedronVertices a, fun _ _ hij => dist_stdTetrahedronVertices ha.le hij, rfl⟩

/-- Any isometric image (under arbitrary 3D rotation, reflection, and translation) of a regular
tetrahedron of edge length `a` is a regular tetrahedron of edge length `a`. -/
theorem IsRegularTetrahedron.image_isometry {a : ℝ} {T : Set E3}
    (hT : IsRegularTetrahedron a T) {f : E3 → E3} (hf : Isometry f)
    (haff : ∀ s : Set E3, f '' convexHull ℝ s = convexHull ℝ (f '' s)) :
    IsRegularTetrahedron a (f '' T) := by
  rcases hT with ⟨ha, v, hdist, rfl⟩
  refine ⟨ha, f ∘ v, ?_, ?_⟩
  · intro i j hij
    rw [Function.comp_apply, Function.comp_apply, hf.dist_eq]
    exact hdist i j hij
  · rw [haff, ← Set.range_comp]

/-- Any affine isometry equivalence (rigid motion or reflection in `E(3)`) preserves
`IsRegularTetrahedron a`. -/
theorem IsRegularTetrahedron.image_affineIsometryEquiv {a : ℝ} {T : Set E3}
    (hT : IsRegularTetrahedron a T) (f : E3 ≃ᵃⁱ[ℝ] E3) :
    IsRegularTetrahedron a (f '' T) := by
  refine hT.image_isometry f.isometry ?_
  intro s
  simpa using f.toAffineMap.image_convexHull s

/-- Scaling a regular tetrahedron of edge length `a > 0` by `c > 0` produces a regular tetrahedron
of edge length `c * a`. -/
theorem IsRegularTetrahedron.smul {a c : ℝ} {T : Set E3}
    (hT : IsRegularTetrahedron a T) (hc : 0 < c) :
    IsRegularTetrahedron (c * a) ((fun x => c • x) '' T) := by
  rcases hT with ⟨ha, v, hdist, rfl⟩
  refine ⟨mul_pos hc ha, fun i => c • v i, ?_, ?_⟩
  · intro i j hij
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, ← dist_eq_norm,
      hdist i j hij]
  · let L : E3 →ₗ[ℝ] E3 := LinearMap.lsmul ℝ E3 c
    have hL : (fun x : E3 => c • x) = L := rfl
    rw [hL, L.image_convexHull, ← Set.range_comp]
    rfl

/-- A packing of congruent regular tetrahedra of edge length `a` in `ℝ³` is an indexed family of
regular tetrahedra of edge length `a` with pairwise disjoint interiors. Touching along faces,
edges, or vertices is permitted. -/
def IsTetrahedronPacking {ι : Type*} (a : ℝ) (T : ι → Set E3) : Prop :=
  (∀ i : ι, IsRegularTetrahedron a (T i)) ∧
  Pairwise (fun i j => Disjoint (interior (T i)) (interior (T j)))

/-- Any pairwise disjoint family of regular tetrahedra of edge length `a` is a packing. -/
theorem isTetrahedronPacking_of_pairwise_disjoint {ι : Type*} {a : ℝ} {T : ι → Set E3}
    (hreg : ∀ i : ι, IsRegularTetrahedron a (T i))
    (hdisj : Pairwise (fun i j => Disjoint (T i) (T j))) :
    IsTetrahedronPacking a T :=
  ⟨hreg, fun _ _ hij => (hdisj hij).mono interior_subset interior_subset⟩

/-! ## Packing Union and Upper Packing Density -/

/-- Union of all tetrahedra in an indexed family `T`. -/
def packingUnion {ι : Type*} (T : ι → Set E3) : Set E3 :=
  ⋃ i : ι, T i

/-- Closed axis-aligned cube of side length `L` centered at `c ∈ ℝ³`. -/
def closedCube (c : E3) (L : ℝ) : Set E3 :=
  {x : E3 | ∀ k : Fin 3, |x k - c k| ≤ L / 2}

/-- Volume fraction of the closed Euclidean ball `B̄(c, R)` covered by `packingUnion T`. -/
noncomputable def ballPackingDensity {ι : Type*} (T : ι → Set E3) (c : E3) (R : ℝ) : ℝ :=
  (volume (packingUnion T ∩ Metric.closedBall c R)).toReal /
    (volume (Metric.closedBall c R)).toReal

/-- Volume fraction of the closed cube `closedCube c L` covered by `packingUnion T`. -/
noncomputable def cubePackingDensity {ι : Type*} (T : ι → Set E3) (c : E3) (L : ℝ) : ℝ :=
  (volume (packingUnion T ∩ closedCube c L)).toReal /
    (volume (closedCube c L)).toReal

/-- Asymptotic upper packing density in Euclidean balls centered at `c` as `R → +∞`. -/
noncomputable def upperBallPackingDensity {ι : Type*} (T : ι → Set E3) (c : E3) : ℝ :=
  Filter.limsup (ballPackingDensity T c) Filter.atTop

/-- Translation-uniform upper packing density in Euclidean balls:
`limsup_{R → +∞} sup_{c ∈ ℝ³} ballPackingDensity T c R`. -/
noncomputable def uniformUpperBallPackingDensity {ι : Type*} (T : ι → Set E3) : ℝ :=
  Filter.limsup (fun R => ⨆ c : E3, ballPackingDensity T c R) Filter.atTop

/-- Asymptotic upper packing density in axis-aligned cubes centered at `c` as `L → +∞`. -/
noncomputable def upperCubePackingDensity {ι : Type*} (T : ι → Set E3) (c : E3) : ℝ :=
  Filter.limsup (cubePackingDensity T c) Filter.atTop

/-- Translation-uniform upper packing density in axis-aligned cubes:
`limsup_{L → +∞} sup_{c ∈ ℝ³} cubePackingDensity T c L`. -/
noncomputable def uniformUpperCubePackingDensity {ι : Type*} (T : ι → Set E3) : ℝ :=
  Filter.limsup (fun L => ⨆ c : E3, cubePackingDensity T c L) Filter.atTop

/-! ## Dihedral, Surface, and Density Constants -/

/-- Cosine of the regular-tetrahedron dihedral angle (`1 / 3`). -/
noncomputable def dihedralKappa : ℝ := 1 / 3

/-- Sine of the regular-tetrahedron dihedral angle (`√8 / 3`). -/
noncomputable def dihedralSigma : ℝ := √8 / 3

/-- Regular-tetrahedron dihedral angle `θ = arccos (1 / 3)`. -/
noncomputable def dihedralTheta : ℝ := Real.arccos (1 / 3)

/-- Fraction `α = θ / (2π)` of a ball or sphere occupied by a centered tetrahedral wedge. -/
noncomputable def dihedralAlpha : ℝ := dihedralTheta / (2 * Real.pi)

/-- Solid-angle fraction `Ω = (3θ - π) / (4π)` of a regular-tetrahedron vertex cone. -/
noncomputable def vertexSolidFraction : ℝ := (3 * dihedralTheta - Real.pi) / (4 * Real.pi)

/-- Maximum combined volume fraction `F = 1 - α - σ / (2π)` of disjoint caps in the presence of a
centered tetrahedral wedge. -/
noncomputable def capVolumeLimit : ℝ := 1 - dihedralAlpha - dihedralSigma / (2 * Real.pi)

/-- Universal lower bound `A(r)` on the spherical/radial-cone fraction in `B₁` of any tetrahedral
wedge or cap meeting the open ball `B_r` (`0 ≤ r < 1`). -/
noncomputable def wedgeSurfaceLower (r : ℝ) : ℝ :=
  if r ≤ 0 then dihedralAlpha
  else if 1 ≤ r then 0
  else (Real.arctan √((1 - r ^ 2) / 2) -
        r / √3 * Real.arccos (√2 * r / √(3 - r ^ 2))) / Real.pi

/-- Certified universal lower bound `T_* = 51 / 20_000_000_000 = 2.55 × 10⁻⁹` on the uncovered
volume fraction in `B₁` of any finite family of disjoint wedges containing a centered wedge. -/
noncomputable def localVoidFraction : ℝ := 51 / 20000000000

/-- Certified upper bound `1 - 3 × 10⁻¹²` on the upper packing density of congruent regular
tetrahedra in `ℝ³` (3× stronger void gap than `1 - 10⁻¹²`). -/
noncomputable def packingDensityUpperBound : ℝ := 1 - 3 / 1000000000000

end TruthMines.TetrahedronPackingDensity
