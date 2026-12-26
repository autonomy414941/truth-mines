module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TruthMines.Results.RadoDiskCovering.Defs
public import TruthMines.Results.RadoDiskCovering.VoronoiShell
public import TruthMines.Results.RadoDiskCovering.LatticeCounting

/-!
# Rotated Hexagonal Lattice, Collision Geometry, and Discrete-Angle Shell Bounds

This module specializes the general-dimension Voronoi and Blichfeldt machinery to `ℝ²` with a
rotated shrunken hexagonal lattice `Λ(ℓ, θ)` of shortest vector length `ℓ > 0` (with `16 < 3 ℓ²`
used for shortest-step separation):

1. `hexEquiv ℓ hℓ θ`: the explicit continuous linear equivalence mapping `ℤ²` onto `Λ(ℓ, θ)`
   with determinant `(√3 / 2) ℓ²`, shortest nonzero vector length `ℓ` (`hex_dist_ge_of_ne`), and
   shortest-step classification of close pairs (`hex_close_pair_is_posStep`: whenever `16 < 3 ℓ²`,
   distinct lattice points at distance `≤ 4` differ by one of the six shortest steps `±posStep k`).
2. `collisionSet c w`: the Borel set of points `p ∈ U₁` whose translated partner `p + w ∈ U₁`
   has a colliding Voronoi center (`dist (c(p)) (c(p + w)) ≤ 2`), together with its exact
   translation symmetry `volume (collisionSet c w) = volume (collisionSet c (-w))`.
3. `card_cos_ge_cos_le`: elementary integer-interval bound showing that at most
   `6 K α / π + 1` of the `6 K` equally spaced directions `φ_j = j π / (3 K)` satisfy
   `cos (φ_j - φ₀) ≥ cos α`.
4. `cos_alpha_le` and `sum_sqrt_le`: elementary Taylor/telescoping bounds replacing `arccos`
   and radial integration with a closed-form finite `M`-shell upper bound.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.RadoDiskCovering

open MeasureTheory Set Finset Function

/-! ## Planar unit vectors and the rotated hexagonal lattice -/

/-- Unit vector `(cos φ, sin φ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitVec (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos φ, Real.sin φ]

@[simp]
theorem unitVec_zero (φ : ℝ) : unitVec φ 0 = Real.cos φ := rfl

@[simp]
theorem unitVec_one (φ : ℝ) : unitVec φ 1 = Real.sin φ := rfl

theorem norm_sq_two (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

theorem inner_two (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

theorem norm_unitVec (φ : ℝ) : ‖unitVec φ‖ = 1 := by
  have hsq : ‖unitVec φ‖ ^ 2 = 1 := by
    rw [norm_sq_two, unitVec_zero, unitVec_one, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (unitVec φ)]

theorem inner_unitVec (φ₁ φ₂ : ℝ) :
    inner ℝ (unitVec φ₁) (unitVec φ₂) = Real.cos (φ₁ - φ₂) := by
  rw [inner_two, unitVec_zero, unitVec_one, unitVec_zero, unitVec_one, Real.cos_sub]

theorem unitVec_add_pi (φ : ℝ) : unitVec (φ + Real.pi) = -unitVec φ := by
  ext k
  fin_cases k
  · simp [Real.cos_add_pi]
  · simp [Real.sin_add_pi]

theorem unitVec_add_pi_div_three_sub (θ : ℝ) :
    unitVec (θ + Real.pi / 3) - unitVec θ = unitVec (θ + 2 * Real.pi / 3) := by
  have hcos2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hsin2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  ext k
  match k with
  | 0 =>
    simp only [PiLp.sub_apply, unitVec_zero, Real.cos_add, Real.cos_pi_div_three,
      Real.sin_pi_div_three, hcos2, hsin2]
    ring
  | 1 =>
    simp only [PiLp.sub_apply, unitVec_one, Real.sin_add, Real.cos_pi_div_three,
      Real.sin_pi_div_three, hcos2, hsin2]
    ring

/-- Any unit vector `e ∈ ℝ²` equals `unitVec φ₀` for some angle `φ₀ ∈ ℝ`. -/
theorem exists_unitVec_eq {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) :
    ∃ φ₀ : ℝ, unitVec φ₀ = e := by
  have hsq : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by
    rw [← norm_sq_two, he, one_pow]
  have h0_le : -1 ≤ e 0 := by nlinarith [sq_nonneg (e 1)]
  have h0_ge : e 0 ≤ 1 := by nlinarith [sq_nonneg (e 1)]
  by_cases h1 : 0 ≤ e 1
  · refine ⟨Real.arccos (e 0), ?_⟩
    ext k
    match k with
    | 0 => simp [Real.cos_arccos h0_le h0_ge]
    | 1 =>
      simp only [unitVec_one, Real.sin_arccos]
      have hsub : 1 - (e 0) ^ 2 = (e 1) ^ 2 := by linarith
      rw [hsub, Real.sqrt_sq h1]
  · push Not at h1
    refine ⟨-Real.arccos (e 0), ?_⟩
    ext k
    match k with
    | 0 => simp [Real.cos_neg, Real.cos_arccos h0_le h0_ge]
    | 1 =>
      simp only [unitVec_one, Real.sin_neg, Real.sin_arccos]
      have hsub : 1 - (e 0) ^ 2 = (e 1) ^ 2 := by linarith
      rw [hsub, Real.sqrt_sq_eq_abs, abs_of_neg h1, neg_neg]

/-- The linear map sending the standard basis of `ℝ²` to the rotated hexagonal lattice basis
`ℓ • unitVec θ`, `ℓ • unitVec (θ + π / 3)`. -/
noncomputable def hexLinearMap (ℓ θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := x 0 • (ℓ • unitVec θ) + x 1 • (ℓ • unitVec (θ + Real.pi / 3))
  map_add' x y := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' a x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]

/-- Explicit inverse of `hexLinearMap ℓ θ` for `ℓ > 0`. -/
noncomputable def hexInvLinearMap (ℓ θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun y :=
    let s := 2 / (Real.sqrt 3 * ℓ)
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      ![s * (Real.sin (θ + Real.pi / 3) * y 0 - Real.cos (θ + Real.pi / 3) * y 1),
        s * (-Real.sin θ * y 0 + Real.cos θ * y 1)]
  map_add' y₁ y₂ := by
    ext k
    match k with
    | 0 =>
      change (2 / (Real.sqrt 3 * ℓ)) *
          (Real.sin (θ + Real.pi / 3) * (y₁ 0 + y₂ 0) - Real.cos (θ + Real.pi / 3) * (y₁ 1 + y₂ 1)) =
        (2 / (Real.sqrt 3 * ℓ)) * (Real.sin (θ + Real.pi / 3) * y₁ 0 - Real.cos (θ + Real.pi / 3) * y₁ 1) +
        (2 / (Real.sqrt 3 * ℓ)) * (Real.sin (θ + Real.pi / 3) * y₂ 0 - Real.cos (θ + Real.pi / 3) * y₂ 1)
      ring
    | 1 =>
      change (2 / (Real.sqrt 3 * ℓ)) * (-Real.sin θ * (y₁ 0 + y₂ 0) + Real.cos θ * (y₁ 1 + y₂ 1)) =
        (2 / (Real.sqrt 3 * ℓ)) * (-Real.sin θ * y₁ 0 + Real.cos θ * y₁ 1) +
        (2 / (Real.sqrt 3 * ℓ)) * (-Real.sin θ * y₂ 0 + Real.cos θ * y₂ 1)
      ring
  map_smul' a y := by
    ext k
    match k with
    | 0 =>
      change (2 / (Real.sqrt 3 * ℓ)) *
          (Real.sin (θ + Real.pi / 3) * (a * y 0) - Real.cos (θ + Real.pi / 3) * (a * y 1)) =
        a * ((2 / (Real.sqrt 3 * ℓ)) * (Real.sin (θ + Real.pi / 3) * y 0 - Real.cos (θ + Real.pi / 3) * y 1))
      ring
    | 1 =>
      change (2 / (Real.sqrt 3 * ℓ)) * (-Real.sin θ * (a * y 0) + Real.cos θ * (a * y 1)) =
        a * ((2 / (Real.sqrt 3 * ℓ)) * (-Real.sin θ * y 0 + Real.cos θ * y 1))
      ring

private theorem hex_sin_det (θ : ℝ) :
    Real.cos θ * Real.sin (θ + Real.pi / 3) - Real.cos (θ + Real.pi / 3) * Real.sin θ =
      Real.sqrt 3 / 2 := by
  have h := Real.sin_sub (θ + Real.pi / 3) θ
  have hsub : θ + Real.pi / 3 - θ = Real.pi / 3 := by ring
  rw [hsub, Real.sin_pi_div_three] at h
  linarith

/-- Continuous linear equivalence for the rotated hexagonal lattice `Λ(ℓ, θ)`. -/
noncomputable def hexEquiv (ℓ : ℝ) (hℓ : 0 < ℓ) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := hexLinearMap ℓ θ
      invFun := hexInvLinearMap ℓ θ
      left_inv := fun x => by
        have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hdet := hex_sin_det θ
        ext k
        match k with
        | 0 =>
          change (2 / (Real.sqrt 3 * ℓ)) *
            (Real.sin (θ + Real.pi / 3) * (x 0 * (ℓ * Real.cos θ) + x 1 * (ℓ * Real.cos (θ + Real.pi / 3))) -
             Real.cos (θ + Real.pi / 3) * (x 0 * (ℓ * Real.sin θ) + x 1 * (ℓ * Real.sin (θ + Real.pi / 3)))) = x 0
          have hfac :
            Real.sin (θ + Real.pi / 3) * (x 0 * (ℓ * Real.cos θ) + x 1 * (ℓ * Real.cos (θ + Real.pi / 3))) -
            Real.cos (θ + Real.pi / 3) * (x 0 * (ℓ * Real.sin θ) + x 1 * (ℓ * Real.sin (θ + Real.pi / 3))) =
            x 0 * ℓ * (Real.cos θ * Real.sin (θ + Real.pi / 3) - Real.cos (θ + Real.pi / 3) * Real.sin θ) := by ring
          rw [hfac, hdet]
          field_simp [hsqrt3, hℓ.ne']
        | 1 =>
          change (2 / (Real.sqrt 3 * ℓ)) *
            (-Real.sin θ * (x 0 * (ℓ * Real.cos θ) + x 1 * (ℓ * Real.cos (θ + Real.pi / 3))) +
              Real.cos θ * (x 0 * (ℓ * Real.sin θ) + x 1 * (ℓ * Real.sin (θ + Real.pi / 3)))) = x 1
          have hfac :
            -Real.sin θ * (x 0 * (ℓ * Real.cos θ) + x 1 * (ℓ * Real.cos (θ + Real.pi / 3))) +
             Real.cos θ * (x 0 * (ℓ * Real.sin θ) + x 1 * (ℓ * Real.sin (θ + Real.pi / 3))) =
            x 1 * ℓ * (Real.cos θ * Real.sin (θ + Real.pi / 3) - Real.cos (θ + Real.pi / 3) * Real.sin θ) := by ring
          rw [hfac, hdet]
          field_simp [hsqrt3, hℓ.ne']
      right_inv := fun y => by
        have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hdet := hex_sin_det θ
        ext k
        match k with
        | 0 =>
          change (2 / (Real.sqrt 3 * ℓ)) * (Real.sin (θ + Real.pi / 3) * y 0 - Real.cos (θ + Real.pi / 3) * y 1) *
              (ℓ * Real.cos θ) +
            (2 / (Real.sqrt 3 * ℓ)) * (-Real.sin θ * y 0 + Real.cos θ * y 1) *
              (ℓ * Real.cos (θ + Real.pi / 3)) = y 0
          have hfac :
            (Real.sin (θ + Real.pi / 3) * y 0 - Real.cos (θ + Real.pi / 3) * y 1) * (ℓ * Real.cos θ) +
            (-Real.sin θ * y 0 + Real.cos θ * y 1) * (ℓ * Real.cos (θ + Real.pi / 3)) =
            y 0 * ℓ * (Real.cos θ * Real.sin (θ + Real.pi / 3) - Real.cos (θ + Real.pi / 3) * Real.sin θ) := by ring
          have hmul :
            (2 / (Real.sqrt 3 * ℓ)) * (Real.sin (θ + Real.pi / 3) * y 0 - Real.cos (θ + Real.pi / 3) * y 1) *
              (ℓ * Real.cos θ) +
            (2 / (Real.sqrt 3 * ℓ)) * (-Real.sin θ * y 0 + Real.cos θ * y 1) *
              (ℓ * Real.cos (θ + Real.pi / 3)) =
            (2 / (Real.sqrt 3 * ℓ)) *
              ((Real.sin (θ + Real.pi / 3) * y 0 - Real.cos (θ + Real.pi / 3) * y 1) * (ℓ * Real.cos θ) +
               (-Real.sin θ * y 0 + Real.cos θ * y 1) * (ℓ * Real.cos (θ + Real.pi / 3))) := by ring
          rw [hmul, hfac, hdet]
          field_simp [hsqrt3, hℓ.ne']
        | 1 =>
          change (2 / (Real.sqrt 3 * ℓ)) * (Real.sin (θ + Real.pi / 3) * y 0 - Real.cos (θ + Real.pi / 3) * y 1) *
              (ℓ * Real.sin θ) +
            (2 / (Real.sqrt 3 * ℓ)) * (-Real.sin θ * y 0 + Real.cos θ * y 1) *
              (ℓ * Real.sin (θ + Real.pi / 3)) = y 1
          have hfac :
            (Real.sin (θ + Real.pi / 3) * y 0 - Real.cos (θ + Real.pi / 3) * y 1) * (ℓ * Real.sin θ) +
            (-Real.sin θ * y 0 + Real.cos θ * y 1) * (ℓ * Real.sin (θ + Real.pi / 3)) =
            y 1 * ℓ * (Real.cos θ * Real.sin (θ + Real.pi / 3) - Real.cos (θ + Real.pi / 3) * Real.sin θ) := by ring
          have hmul :
            (2 / (Real.sqrt 3 * ℓ)) * (Real.sin (θ + Real.pi / 3) * y 0 - Real.cos (θ + Real.pi / 3) * y 1) *
              (ℓ * Real.sin θ) +
            (2 / (Real.sqrt 3 * ℓ)) * (-Real.sin θ * y 0 + Real.cos θ * y 1) *
              (ℓ * Real.sin (θ + Real.pi / 3)) =
            (2 / (Real.sqrt 3 * ℓ)) *
              ((Real.sin (θ + Real.pi / 3) * y 0 - Real.cos (θ + Real.pi / 3) * y 1) * (ℓ * Real.sin θ) +
               (-Real.sin θ * y 0 + Real.cos θ * y 1) * (ℓ * Real.sin (θ + Real.pi / 3))) := by ring
          rw [hmul, hfac, hdet]
          field_simp [hsqrt3, hℓ.ne'] }

theorem hexEquiv_apply (ℓ : ℝ) (hℓ : 0 < ℓ) (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hexEquiv ℓ hℓ θ x = x 0 • (ℓ • unitVec θ) + x 1 • (ℓ • unitVec (θ + Real.pi / 3)) := rfl

theorem det_hexEquiv (ℓ : ℝ) (hℓ : 0 < ℓ) (θ : ℝ) :
    LinearMap.det (hexEquiv ℓ hℓ θ).toLinearMap = Real.sqrt 3 / 2 * ℓ ^ 2 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hm : ∀ i j : Fin 2, LinearMap.toMatrix b b (hexEquiv ℓ hℓ θ).toLinearMap i j =
      (hexEquiv ℓ hℓ θ (b j)) i := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    simp [b, EuclideanSpace.basisFun_repr]
  simp only [hm, hexEquiv_apply, b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have hb00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by
    simp
  have hb01 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
    simp
  have hb10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by
    simp
  have hb11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 1 := by
    simp
  simp only [hb00, hb01, hb10, hb11, one_smul, zero_smul, add_zero, zero_add,
    PiLp.smul_apply, smul_eq_mul, unitVec_zero, unitVec_one]
  have hdet := hex_sin_det θ
  nlinarith

theorem volume_fundCell_hex_le (ℓ : ℝ) (hℓ : 0 < ℓ) (θ : ℝ) :
    volume (fundCell (hexEquiv ℓ hℓ θ)) ≤ ENNReal.ofReal (Real.sqrt 3 / 2 * ℓ ^ 2) := by
  have hpos : 0 ≤ Real.sqrt 3 / 2 * ℓ ^ 2 := by positivity
  simpa [det_hexEquiv, abs_of_nonneg hpos] using volume_fundCell_le (hexEquiv ℓ hℓ θ)

/-- Exact squared Euclidean norm of a hexagonal lattice vector `hexEquiv ℓ hℓ θ (intVec z)`. -/
theorem norm_sq_hexEquiv_intVec (ℓ : ℝ) (hℓ : 0 < ℓ) (θ : ℝ) (z : Fin 2 → ℤ) :
    ‖hexEquiv ℓ hℓ θ (intVec z)‖ ^ 2 =
      ℓ ^ 2 * ((z 0 : ℝ) ^ 2 + (z 0 : ℝ) * (z 1 : ℝ) + (z 1 : ℝ) ^ 2) := by
  rw [hexEquiv_apply, norm_sq_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply, unitVec_zero, unitVec_one]
  have hcs1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hcs2 : Real.cos (θ + Real.pi / 3) ^ 2 + Real.sin (θ + Real.pi / 3) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (θ + Real.pi / 3)
  have hdot : Real.cos θ * Real.cos (θ + Real.pi / 3) +
      Real.sin θ * Real.sin (θ + Real.pi / 3) = 1 / 2 := by
    have h := Real.cos_sub (θ + Real.pi / 3) θ
    have hsub : θ + Real.pi / 3 - θ = Real.pi / 3 := by ring
    rw [hsub, Real.cos_pi_div_three] at h
    linarith
  linear_combination
    ℓ ^ 2 * (z 0 : ℝ) ^ 2 * hcs1 +
    ℓ ^ 2 * (z 1 : ℝ) ^ 2 * hcs2 +
    2 * ℓ ^ 2 * (z 0 : ℝ) * (z 1 : ℝ) * hdot

/-- The integer hexagonal quadratic form `a² + a b + b²` takes no value in `{2}`:
every nonzero pair other than the six shortest steps `±(1, 0), ±(0, 1), ±(-1, 1)` satisfies
`a² + a b + b² ≥ 3`. -/
theorem hex_quad_ge_three (a b : ℤ)
    (h0 : ¬ (a = 0 ∧ b = 0))
    (h1 : ¬ (a = 1 ∧ b = 0)) (h2 : ¬ (a = -1 ∧ b = 0))
    (h3 : ¬ (a = 0 ∧ b = 1)) (h4 : ¬ (a = 0 ∧ b = -1))
    (h5 : ¬ (a = -1 ∧ b = 1)) (h6 : ¬ (a = 1 ∧ b = -1)) :
    3 ≤ a ^ 2 + a * b + b ^ 2 := by
  by_contra hlt
  push Not at hlt
  have h8 : (2 * a + b) ^ 2 + 3 * b ^ 2 ≤ 8 := by nlinarith
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith
  have ha : -2 ≤ 2 * a + b ∧ 2 * a + b ≤ 2 := by constructor <;> nlinarith
  omega

/-- Every nonzero integer pair has `a² + a b + b² ≥ 1`. -/
theorem hex_quad_ge_one (a b : ℤ) (h0 : ¬ (a = 0 ∧ b = 0)) :
    1 ≤ a ^ 2 + a * b + b ^ 2 := by
  by_contra hlt
  push Not at hlt
  have h0' : (2 * a + b) ^ 2 + 3 * b ^ 2 ≤ 0 := by nlinarith
  have hb : b = 0 := by nlinarith
  have ha : a = 0 := by nlinarith
  exact h0 ⟨ha, hb⟩

/-- The three positive shortest-vector steps in `ℤ²` for the hexagonal lattice. -/
def posStep : Fin 3 → (Fin 2 → ℤ)
  | ⟨0, _⟩ => ![1, 0]
  | ⟨1, _⟩ => ![0, 1]
  | ⟨2, _⟩ => ![-1, 1]

/-- The image of `posStep k` under `hexEquiv ℓ hℓ θ` is `ℓ • unitVec (θ + k π / 3)`. -/
theorem hexEquiv_posStep (ℓ : ℝ) (hℓ : 0 < ℓ) (θ : ℝ) (k : Fin 3) :
    hexEquiv ℓ hℓ θ (intVec (posStep k)) =
      ℓ • unitVec (θ + (k : ℝ) * (Real.pi / 3)) := by
  fin_cases k
  · simp [posStep, hexEquiv_apply]
  · simp [posStep, hexEquiv_apply]
  · simp only [posStep, hexEquiv_apply, intVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_neg, Int.cast_one, neg_smul, one_smul, Nat.cast_ofNat]
    have hsub : -(ℓ • unitVec θ) + ℓ • unitVec (θ + Real.pi / 3) =
        ℓ • (unitVec (θ + Real.pi / 3) - unitVec θ) := by module
    rw [hsub, unitVec_add_pi_div_three_sub]
    congr 2
    ring

/-- If `16 < 3 ℓ²` and `‖hexEquiv ℓ hℓ θ (intVec (z₂ - z₁))‖ ≤ 4` for `z₁ ≠ z₂`, then either
`z₂ = z₁ + posStep k` or `z₁ = z₂ + posStep k` for some `k : Fin 3`. -/
theorem hex_close_pair_is_posStep {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓsq : 16 < 3 * ℓ ^ 2) (θ : ℝ)
    {z₁ z₂ : Fin 2 → ℤ} (hne : z₁ ≠ z₂)
    (hdist : ‖hexEquiv ℓ hℓ θ (intVec (z₂ - z₁))‖ ≤ 4) :
    ∃ k : Fin 3, z₂ = z₁ + posStep k ∨ z₁ = z₂ + posStep k := by
  set a : ℤ := z₂ 0 - z₁ 0
  set b : ℤ := z₂ 1 - z₁ 1
  have hab_ne : ¬ (a = 0 ∧ b = 0) := by
    rintro ⟨ha, hb⟩
    apply hne
    funext i
    match i with
    | 0 => omega
    | 1 => omega
  have hq_le : (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 < 3 := by
    have hnsq := norm_sq_hexEquiv_intVec ℓ hℓ θ (z₂ - z₁)
    have h4 : ‖hexEquiv ℓ hℓ θ (intVec (z₂ - z₁))‖ ^ 2 ≤ 16 := by
      nlinarith [norm_nonneg (hexEquiv ℓ hℓ θ (intVec (z₂ - z₁)))]
    have hdz0 : (z₂ - z₁) 0 = a := rfl
    have hdz1 : (z₂ - z₁) 1 = b := rfl
    rw [hdz0, hdz1] at hnsq
    nlinarith
  have hq_int : a ^ 2 + a * b + b ^ 2 < 3 := by exact_mod_cast hq_le
  by_cases h1 : a = 1 ∧ b = 0
  · refine ⟨⟨0, by omega⟩, Or.inl ?_⟩
    funext i; match i with | 0 => simp [posStep]; omega | 1 => simp [posStep]; omega
  by_cases h2 : a = -1 ∧ b = 0
  · refine ⟨⟨0, by omega⟩, Or.inr ?_⟩
    funext i; match i with | 0 => simp [posStep]; omega | 1 => simp [posStep]; omega
  by_cases h3 : a = 0 ∧ b = 1
  · refine ⟨⟨1, by omega⟩, Or.inl ?_⟩
    funext i; match i with | 0 => simp [posStep]; omega | 1 => simp [posStep]; omega
  by_cases h4 : a = 0 ∧ b = -1
  · refine ⟨⟨1, by omega⟩, Or.inr ?_⟩
    funext i; match i with | 0 => simp [posStep]; omega | 1 => simp [posStep]; omega
  by_cases h5 : a = -1 ∧ b = 1
  · refine ⟨⟨2, by omega⟩, Or.inl ?_⟩
    funext i; match i with | 0 => simp [posStep]; omega | 1 => simp [posStep]; omega
  by_cases h6 : a = 1 ∧ b = -1
  · refine ⟨⟨2, by omega⟩, Or.inr ?_⟩
    funext i; match i with | 0 => simp [posStep]; omega | 1 => simp [posStep]; omega
  have hge3 := hex_quad_ge_three a b hab_ne h1 h2 h3 h4 h5 h6
  omega

/-- Distinct lattice points are at distance at least `ℓ`. -/
theorem hex_dist_ge_of_ne {ℓ : ℝ} (hℓ : 0 < ℓ) (θ : ℝ) {z₁ z₂ : Fin 2 → ℤ} (hne : z₁ ≠ z₂) :
    ℓ ≤ ‖hexEquiv ℓ hℓ θ (intVec (z₂ - z₁))‖ := by
  have hab_ne : ¬ ((z₂ - z₁) 0 = 0 ∧ (z₂ - z₁) 1 = 0) := by
    rintro ⟨h0, h1⟩
    apply hne
    funext i
    match i with
    | 0 => change z₂ 0 - z₁ 0 = 0 at h0; omega
    | 1 => change z₂ 1 - z₁ 1 = 0 at h1; omega
  have hq : (1 : ℝ) ≤ ((z₂ - z₁) 0 : ℝ) ^ 2 + ((z₂ - z₁) 0 : ℝ) * ((z₂ - z₁) 1 : ℝ) +
      ((z₂ - z₁) 1 : ℝ) ^ 2 := by
    exact_mod_cast hex_quad_ge_one ((z₂ - z₁) 0) ((z₂ - z₁) 1) hab_ne
  have hnsq := norm_sq_hexEquiv_intVec ℓ hℓ θ (z₂ - z₁)
  nlinarith [norm_nonneg (hexEquiv ℓ hℓ θ (intVec (z₂ - z₁)))]

/-! ## Collision set and translation symmetry -/

/-- The Borel set of points `p ∈ U₁` whose shifted partner `p + w ∈ U₁` belongs to a Voronoi
cell whose center is at distance `≤ 2` from the Voronoi center of `p`. -/
def collisionSet {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : dist (c i) (c j) ≤ 2),
    voronoiCell c i ∩ ((fun p => p + w) ⁻¹' voronoiCell c j)

theorem mem_collisionSet_iff {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (w p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ collisionSet c w ↔
      ∃ i j : Fin n, dist (c i) (c j) ≤ 2 ∧ p ∈ voronoiCell c i ∧ p + w ∈ voronoiCell c j := by
  simp only [collisionSet, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, exists_prop]

theorem measurableSet_collisionSet {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet (collisionSet c w) := by
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => ?_
  exact (measurableSet_voronoiCell c i).inter
    ((measurableSet_voronoiCell c j).preimage (measurable_id.add measurable_const))

/-- Translation `p ↦ p + w` maps `collisionSet c w` bijectively onto `collisionSet c (-w)`,
preserving planar Lebesgue measure. -/
theorem volume_collisionSet_neg {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin 2)) :
    volume (collisionSet c w) = volume (collisionSet c (-w)) := by
  have himg : (fun p => p + w) '' collisionSet c w = collisionSet c (-w) := by
    ext q
    simp only [Set.mem_image, mem_collisionSet_iff]
    constructor
    · rintro ⟨p, ⟨i, j, hij, hpi, hpj⟩, rfl⟩
      refine ⟨j, i, by rwa [dist_comm], hpj, ?_⟩
      simpa using hpi
    · rintro ⟨j, i, hji, hqj, hqi⟩
      refine ⟨q + -w, ⟨i, j, by rwa [dist_comm], hqi, ?_⟩, ?_⟩
      · simpa using hqj
      · abel
  rw [← himg, volume_image_add_right]

/-! ## Elementary angle-counting, cosine, and telescoping shell bounds -/

/-- Among the `6 K` equally spaced angles `φ_j = j π / (3 K)` (`j ∈ Fin (6 K)`), at most
`6 K α / π + 1` satisfy `cos (φ_j - φ₀) ≥ cos α` for any `α ∈ [0, π / 2]` and `φ₀ ∈ ℝ`. -/
theorem card_cos_ge_cos_le (K : ℕ) (hK : 1 ≤ K) {α : ℝ} (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi / 2)
    (φ₀ : ℝ) :
    ((Finset.univ.filter fun j : Fin (6 * K) =>
        Real.cos α ≤ Real.cos (Real.pi * (j : ℝ) / (3 * (K : ℝ)) - φ₀)).card : ℝ) ≤
      6 * (K : ℝ) * α / Real.pi + 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have h6Kpos : 0 < 6 * K := by omega
  let a : ℝ := (3 * (K : ℝ) / Real.pi) * (φ₀ - α)
  let b : ℝ := (3 * (K : ℝ) / Real.pi) * (φ₀ + α)
  let S : Finset (Fin (6 * K)) :=
    Finset.univ.filter fun j : Fin (6 * K) =>
      Real.cos α ≤ Real.cos (Real.pi * (j : ℝ) / (3 * (K : ℝ)) - φ₀)
  let I : Finset ℤ := Finset.Icc ⌈a⌉ ⌊b⌋
  let f : ℤ → Fin (6 * K) := fun n =>
    ⟨(n % (6 * K : ℤ)).toNat, by
      have hmod_nonneg : 0 ≤ n % (6 * K : ℤ) := Int.emod_nonneg n (by positivity)
      have hmod_lt : n % (6 * K : ℤ) < (6 * K : ℤ) := Int.emod_lt_of_pos n (by positivity)
      omega⟩
  have hsub : S ⊆ I.image f := by
    intro j hj
    have hcos : Real.cos α ≤ Real.cos (Real.pi * (j : ℝ) / (3 * (K : ℝ)) - φ₀) :=
      (Finset.mem_filter.mp hj).2
    let x : ℝ := Real.pi * (j : ℝ) / (3 * (K : ℝ)) - φ₀
    let k : ℤ := ⌊(x + Real.pi) / (2 * Real.pi)⌋
    let y : ℝ := x - (k : ℝ) * (2 * Real.pi)
    have hk_le : (k : ℝ) ≤ (x + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have hk_lt : (x + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hy_lo : -Real.pi ≤ y := by
      have : (k : ℝ) * (2 * Real.pi) ≤ x + Real.pi := (le_div_iff₀ (by positivity)).mp hk_le
      linarith
    have hy_hi : y < Real.pi := by
      have : x + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ (by positivity)).mp hk_lt
      linarith
    have hcos_y : Real.cos α ≤ Real.cos |y| := by
      rw [Real.cos_abs]
      have hper : Real.cos y = Real.cos x := by
        have hyx : x = y + (k : ℝ) * (2 * Real.pi) := by ring
        rw [hyx, Real.cos_add_int_mul_two_pi]
      rw [hper]
      exact hcos
    have hy_abs_le : |y| ≤ α := by
      by_contra hgt
      push Not at hgt
      have hy_pi : |y| ≤ Real.pi := abs_le.mpr ⟨hy_lo, hy_hi.le⟩
      have hα_mem : α ∈ Set.Icc 0 Real.pi := ⟨hα0, hαpi.trans (by linarith)⟩
      have hy_mem : |y| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg y, hy_pi⟩
      have hstrict := Real.strictAntiOn_cos hα_mem hy_mem hgt
      linarith
    have hy_bounds := abs_le.mp hy_abs_le
    let n : ℤ := (j : ℤ) - 6 * (K : ℤ) * k
    have hn_real : (n : ℝ) * (Real.pi / (3 * (K : ℝ))) = φ₀ + y := by
      simp only [n, y, x, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      field_simp [hKpos.ne']
      ring
    have hn_lo : a ≤ (n : ℝ) := by
      have h1 : φ₀ - α ≤ (n : ℝ) * (Real.pi / (3 * (K : ℝ))) := by linarith [hy_bounds.1]
      have hpos : 0 < 3 * (K : ℝ) / Real.pi := by positivity
      have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
      have hcancel : (3 * (K : ℝ) / Real.pi) * ((n : ℝ) * (Real.pi / (3 * (K : ℝ)))) = (n : ℝ) := by
        field_simp [hpi.ne', hKpos.ne']
      simpa [a, hcancel] using hmul
    have hn_hi : (n : ℝ) ≤ b := by
      have h1 : (n : ℝ) * (Real.pi / (3 * (K : ℝ))) ≤ φ₀ + α := by linarith [hy_bounds.2]
      have hpos : 0 < 3 * (K : ℝ) / Real.pi := by positivity
      have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
      have hcancel : (3 * (K : ℝ) / Real.pi) * ((n : ℝ) * (Real.pi / (3 * (K : ℝ)))) = (n : ℝ) := by
        field_simp [hpi.ne', hKpos.ne']
      simpa [b, hcancel] using hmul
    have hnI : n ∈ I := Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hn_lo, Int.le_floor.mpr hn_hi⟩
    have hfj : f n = j := by
      apply Fin.ext
      change (n % (6 * K : ℤ)).toNat = (j : ℕ)
      have hmod : n % (6 * K : ℤ) = (j : ℤ) := by
        have hsub_eq : n = (j : ℤ) + (6 * K : ℤ) * (-k) := by
          simp only [n]
          ring
        rw [hsub_eq, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast j.2)
      rw [hmod]
      exact Int.toNat_natCast _
    exact Finset.mem_image.mpr ⟨n, hnI, hfj⟩
  have hcard_le : S.card ≤ I.card := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hI_card : (I.card : ℝ) ≤ 6 * (K : ℝ) * α / Real.pi + 1 := by
    by_cases hle : ⌈a⌉ ≤ ⌊b⌋
    · have hcardI : I.card = (⌊b⌋ + 1 - ⌈a⌉).toNat := Int.card_Icc ⌈a⌉ ⌊b⌋
      have hnonneg : 0 ≤ ⌊b⌋ + 1 - ⌈a⌉ := by omega
      have hcast : (I.card : ℝ) = (⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ) := by
        rw [hcardI]
        have h1 : ((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) = ⌊b⌋ + 1 - ⌈a⌉ := Int.toNat_of_nonneg hnonneg
        have h2 : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
          exact_mod_cast h1
        rw [h2]
        push_cast
        ring
      have hba : b - a = 6 * (K : ℝ) * α / Real.pi := by
        simp only [a, b]
        ring
      have hfl : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
      have hce : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
      linarith
    · have hIempty : I = ∅ := Finset.Icc_eq_empty hle
      rw [hIempty]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  exact (by exact_mod_cast hcard_le : (S.card : ℝ) ≤ (I.card : ℝ)).trans hI_card

/-- Elementary Taylor-based cosine bound: with `c₀ = 1004 / 1000`, for every `0 ≤ t ≤ 31 / 1000`,
`α = c₀ * √(2 t)` satisfies `0 ≤ α ≤ π / 2` and `cos α ≤ 1 - t`. -/
theorem cos_alpha_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 31 / 1000) :
    let α := (1004 / 1000 : ℝ) * Real.sqrt (2 * t)
    0 ≤ α ∧ α ≤ Real.pi / 2 ∧ Real.cos α ≤ 1 - t := by
  intro α
  have hα0 : 0 ≤ α := by positivity
  have hα_sq : α ^ 2 = (1004 / 1000 : ℝ) ^ 2 * (2 * t) := by
    simp only [α, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * t)]
  have hα_le_one : α ≤ 1 := by
    have hsq1 : α ^ 2 ≤ 1 := by
      rw [hα_sq]
      nlinarith
    nlinarith
  have hα_le_pi2 : α ≤ Real.pi / 2 := by
    have hpi := Real.pi_gt_d4
    linarith
  have hcos : Real.cos α ≤ 1 - t := by
    have hcb := Real.cos_bound (x := α) (by rw [abs_of_nonneg hα0]; exact hα_le_one)
    rw [abs_of_nonneg hα0, abs_le] at hcb
    have hupper : Real.cos α ≤ 1 - α ^ 2 / 2 + α ^ 4 * (5 / 96) := by linarith [hcb.2]
    have hα4 : α ^ 4 = (α ^ 2) ^ 2 := by ring
    rw [hα4, hα_sq] at hupper
    nlinarith
  exact ⟨hα0, hα_le_pi2, hcos⟩

/-- Elementary telescoping upper bound: `∑ j ∈ Icc 1 M, √j ≤ (2 / 3) (M + 1) √(M + 1)`. -/
theorem sum_sqrt_le (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, Real.sqrt (j : ℝ) ≤
      (2 / 3 : ℝ) * ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) + 1) := by
  induction M with
  | zero =>
    simp
    positivity
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hstep : Real.sqrt ((m : ℝ) + 1) ≤
        (2 / 3 : ℝ) * (((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 2) -
          ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1)) := by
      have hm1 : 0 ≤ (m : ℝ) + 1 := by positivity
      have hm2 : 0 ≤ (m : ℝ) + 2 := by positivity
      have hsq1 : (Real.sqrt ((m : ℝ) + 1)) ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt hm1
      have hsq2 : (Real.sqrt ((m : ℝ) + 2)) ^ 2 = (m : ℝ) + 2 := Real.sq_sqrt hm2
      have hgoal : (2 * ((m : ℝ) + 1) + 3) * Real.sqrt ((m : ℝ) + 1) ≤
          2 * ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 2) := by
        have hsq_le : ((2 * ((m : ℝ) + 1) + 3) * Real.sqrt ((m : ℝ) + 1)) ^ 2 ≤
            (2 * ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 2)) ^ 2 := by
          rw [mul_pow, mul_pow, hsq1, hsq2]
          nlinarith
        have hp1 : 0 ≤ (2 * ((m : ℝ) + 1) + 3) * Real.sqrt ((m : ℝ) + 1) := by positivity
        have hp2 : 0 ≤ 2 * ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 2) := by positivity
        nlinarith
      linarith
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hcast2 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
    rw [hcast, hcast2]
    linarith

/-- Summation by parts for telescoping radial shells `r 0 ≤ r 1 ≤ ⋯ ≤ r M = 1` with `a 0 = 0`. -/
theorem sum_by_parts_shells (M : ℕ) (a r : ℕ → ℝ) (ha0 : a 0 = 0) (hrM : r M = 1) :
    ∑ j ∈ Finset.range M, (a (j + 1) - a j) * (1 - (r j) ^ 2) =
      ∑ j ∈ Finset.range M, a (j + 1) * ((r (j + 1)) ^ 2 - (r j) ^ 2) := by
  have hdiff : ∑ j ∈ Finset.range M,
      ((a (j + 1) - a j) * (1 - (r j) ^ 2) - a (j + 1) * ((r (j + 1)) ^ 2 - (r j) ^ 2)) = 0 := by
    have hterm : ∀ j : ℕ,
        (a (j + 1) - a j) * (1 - (r j) ^ 2) - a (j + 1) * ((r (j + 1)) ^ 2 - (r j) ^ 2) =
          a (j + 1) * (1 - (r (j + 1)) ^ 2) - a j * (1 - (r j) ^ 2) := fun j => by ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun j => a j * (1 - (r j) ^ 2)) M]
    simp [ha0, hrM]
  rw [Finset.sum_sub_distrib] at hdiff
  linarith

end TruthMines.Results.RadoDiskCovering
