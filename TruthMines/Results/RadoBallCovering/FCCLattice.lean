module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TruthMines.Core.Geometry.RadoBallCovering
public import TruthMines.Results.RadoBallCovering.Defs
public import TruthMines.Results.RadoBallCovering.QuaternionRotation

/-!
# Shrunken FCC Lattice `D₃(s)` and Exact 1D Voronoi-Shell Integral

This module defines the face-centered cubic (FCC / `D₃`) lattice scaled to minimal nonzero vector
length `s > 0`:
- `fccEquiv s hs : ℝ³ ≃L[ℝ] ℝ³`, with covolume `|det (fccEquiv s hs)| = s³ / √2`.
- Exact quadratic form identity `‖fccEquiv s hs (intVec z)‖² = s² * fccQuadForm z`, where
  `fccQuadForm z = z₀² + z₁² + z₂² + z₀ z₁ + z₀ z₂ + z₁ z₂ ∈ ℤ≥0`.
- Explicit 12-element kissing set `fccKissing12 : Finset (Fin 3 → ℤ)` (`fccKissing12.card = 12`),
  proving that whenever `8 < s²`, every nonzero integer step `z` with `‖fccEquiv s hs (intVec z)‖ ≤ 4`
  lies in `fccKissing12` and has exact norm `s`.
- Exact 1D Tonelli + FTC Voronoi-shell bound `sum_lintegral_voronoi_capPenalty_le`, bounding the
  integrated spherical-cap penalty over all tie-broken Voronoi cells by an exact rational function
  `shellPenaltyIntegral s` times `volume (unionClosedBalls X 1)` with zero shell-discretization
  error.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.RadoBallCovering

open MeasureTheory Set Finset
open TruthMines.Core.Geometry.RadoCovering
  (unionClosedBalls unionOpenBalls voronoiCell mem_voronoiCell_iff dist_le_of_mem_voronoiCell
    measurableSet_voronoiCell pairwise_disjoint_voronoiCell iUnion_voronoiCell_eq
    volume_outerShell_le intVec intVec_apply)

/-! ## Shrunken FCC lattice `D₃(s)` -/

/-- Forward map of the FCC lattice scaled to minimal vector length `s`:
`(v₀, v₁, v₂) ↦ (s / √2) * (v₀ + v₁, v₀ + v₂, v₁ + v₂)`. -/
noncomputable def fccLinearMap (s : ℝ) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := mk3 ((s / √2) * (v 0 + v 1)) ((s / √2) * (v 0 + v 2)) ((s / √2) * (v 1 + v 2))
  map_add' x y := by
    refine eq_of_coords3 ?_ ?_ ?_ <;>
      simp only [mk3_0, mk3_1, mk3_2, PiLp.add_apply] <;> ring
  map_smul' c x := by
    refine eq_of_coords3 ?_ ?_ ?_ <;>
      simp only [mk3_0, mk3_1, mk3_2, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

/-- Inverse map of `fccLinearMap s` for `s > 0`. -/
noncomputable def fccInvLinearMap (s : ℝ) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun w :=
    mk3
      ((√2 / (2 * s)) * (w 0 + w 1 - w 2))
      ((√2 / (2 * s)) * (w 0 - w 1 + w 2))
      ((√2 / (2 * s)) * (-w 0 + w 1 + w 2))
  map_add' x y := by
    refine eq_of_coords3 ?_ ?_ ?_ <;>
      simp only [mk3_0, mk3_1, mk3_2, PiLp.add_apply] <;> ring
  map_smul' c x := by
    refine eq_of_coords3 ?_ ?_ ?_ <;>
      simp only [mk3_0, mk3_1, mk3_2, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

/-- Linear equivalence of the shrunken FCC lattice `D₃(s)` for `s > 0`. -/
noncomputable def fccLinearEquiv (s : ℝ) (hs : 0 < s) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.ofLinearMap (fccLinearMap s) (fccInvLinearMap s)
    (by
      have h2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      ext w k
      have heq : fccLinearMap s (fccInvLinearMap s w) = w := by
        refine eq_of_coords3 ?_ ?_ ?_ <;>
          · simp only [fccLinearMap, fccInvLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
              mk3_0, mk3_1, mk3_2]
            field_simp [hs.ne', h2]
            ring
      exact congr_fun (congr_arg WithLp.ofLp heq) k)
    (by
      have h2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      ext v k
      have heq : fccInvLinearMap s (fccLinearMap s v) = v := by
        refine eq_of_coords3 ?_ ?_ ?_ <;>
          · simp only [fccLinearMap, fccInvLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
              mk3_0, mk3_1, mk3_2]
            field_simp [hs.ne', h2]
            ring
      exact congr_fun (congr_arg WithLp.ofLp heq) k)

/-- Continuous linear equivalence of the shrunken FCC lattice `D₃(s)` for `s > 0`. -/
noncomputable def fccEquiv (s : ℝ) (hs : 0 < s) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (fccLinearEquiv s hs).toContinuousLinearEquiv

@[simp]
theorem fccEquiv_apply (s : ℝ) (hs : 0 < s) (v : EuclideanSpace ℝ (Fin 3)) :
    fccEquiv s hs v =
      mk3 ((s / √2) * (v 0 + v 1)) ((s / √2) * (v 0 + v 2)) ((s / √2) * (v 1 + v 2)) := rfl

/-- Covolume of `fccEquiv s hs`: `|det (fccEquiv s hs)| = s³ / √2`. -/
theorem abs_det_fccEquiv (s : ℝ) (hs : 0 < s) :
    |LinearMap.det (fccEquiv s hs).toLinearMap| = s ^ 3 / √2 := by
  let ob := EuclideanSpace.basisFun (Fin 3) ℝ
  let b := ob.toBasis
  have hdet_eq : LinearMap.det (fccEquiv s hs).toLinearMap =
      (LinearMap.toMatrix b b (fccEquiv s hs).toLinearMap).det :=
    (LinearMap.det_toMatrix b (fccEquiv s hs).toLinearMap).symm
  rw [hdet_eq, Matrix.det_fin_three]
  have hentry : ∀ i j : Fin 3,
      LinearMap.toMatrix b b (fccEquiv s hs).toLinearMap i j =
        (fccEquiv s hs (ob j)) i := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    simp [b, ob, EuclideanSpace.basisFun_repr]
  simp only [hentry]
  have hb0 : ob 0 = mk3 1 0 0 := by
    refine eq_of_coords3 ?_ ?_ ?_ <;> simp [ob, EuclideanSpace.basisFun_apply]
  have hb1 : ob 1 = mk3 0 1 0 := by
    refine eq_of_coords3 ?_ ?_ ?_ <;> simp [ob, EuclideanSpace.basisFun_apply]
  have hb2 : ob 2 = mk3 0 0 1 := by
    refine eq_of_coords3 ?_ ?_ ?_ <;> simp [ob, EuclideanSpace.basisFun_apply]
  simp only [hb0, hb1, hb2, fccEquiv_apply, mk3_0, mk3_1, mk3_2]
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hval :
      (s / √2 * (1 + 0) * (s / √2 * (0 + 0)) * (s / √2 * (0 + 1)) -
        s / √2 * (1 + 0) * (s / √2 * (0 + 1)) * (s / √2 * (1 + 0)) -
        s / √2 * (0 + 1) * (s / √2 * (1 + 0)) * (s / √2 * (0 + 1)) +
        s / √2 * (0 + 1) * (s / √2 * (0 + 1)) * (s / √2 * (0 + 0)) +
        s / √2 * (0 + 0) * (s / √2 * (1 + 0)) * (s / √2 * (1 + 0)) -
        s / √2 * (0 + 0) * (s / √2 * (0 + 0)) * (s / √2 * (0 + 0))) = -(s ^ 3 / √2) := by
    field_simp [h2ne]
    nlinarith [hsq2]
  rw [hval, abs_neg, abs_of_pos (div_pos (pow_pos hs 3) (Real.sqrt_pos.mpr (by norm_num)))]

/-- Integer quadratic form of the FCC lattice: `Q(z) = z₀² + z₁² + z₂² + z₀ z₁ + z₀ z₂ + z₁ z₂`. -/
def fccQuadForm (z : Fin 3 → ℤ) : ℤ :=
  z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 0 * z 1 + z 0 * z 2 + z 1 * z 2

/-- Exact norm-squared formula on integer FCC lattice vectors:
`‖fccEquiv s hs (intVec z)‖² = s² * fccQuadForm z`. -/
theorem norm_sq_fccEquiv_intVec (s : ℝ) (hs : 0 < s) (z : Fin 3 → ℤ) :
    ‖fccEquiv s hs (intVec z)‖ ^ 2 = s ^ 2 * (fccQuadForm z : ℝ) := by
  rw [norm_sq_eq_three]
  simp only [fccEquiv_apply, mk3_0, mk3_1, mk3_2, intVec_apply, fccQuadForm]
  push_cast
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h2ne]
  rw [hsq2]
  ring

theorem fccQuadForm_nonneg (z : Fin 3 → ℤ) : 0 ≤ fccQuadForm z := by
  have h2 : 2 * fccQuadForm z = (z 0 + z 1) ^ 2 + (z 0 + z 2) ^ 2 + (z 1 + z 2) ^ 2 := by
    simp only [fccQuadForm]; ring
  nlinarith [sq_nonneg (z 0 + z 1), sq_nonneg (z 0 + z 2), sq_nonneg (z 1 + z 2)]

theorem fccQuadForm_eq_zero_iff (z : Fin 3 → ℤ) : fccQuadForm z = 0 ↔ z = 0 := by
  constructor
  · intro h0
    have h2 : (z 0 + z 1) ^ 2 + (z 0 + z 2) ^ 2 + (z 1 + z 2) ^ 2 = 0 := by
      have : 2 * fccQuadForm z = (z 0 + z 1) ^ 2 + (z 0 + z 2) ^ 2 + (z 1 + z 2) ^ 2 := by
        simp only [fccQuadForm]; ring
      linarith
    have ha : z 0 + z 1 = 0 := by nlinarith [sq_nonneg (z 0 + z 2), sq_nonneg (z 1 + z 2)]
    have hb : z 0 + z 2 = 0 := by nlinarith [sq_nonneg (z 0 + z 1), sq_nonneg (z 1 + z 2)]
    have hc : z 1 + z 2 = 0 := by nlinarith [sq_nonneg (z 0 + z 1), sq_nonneg (z 0 + z 2)]
    funext k
    fin_cases k <;> simp <;> omega
  · rintro rfl
    simp [fccQuadForm]

/-- Helper constructing an integer triple `Fin 3 → ℤ`. -/
def z3 (a b c : ℤ) : Fin 3 → ℤ := ![a, b, c]

/-- The 12 nearest-neighbor integer steps (kissing vectors) of the FCC lattice. -/
def fccKissing12 : Finset (Fin 3 → ℤ) :=
  {z3 1 0 0, z3 (-1) 0 0, z3 0 1 0, z3 0 (-1) 0, z3 0 0 1, z3 0 0 (-1),
   z3 1 (-1) 0, z3 (-1) 1 0, z3 1 0 (-1), z3 (-1) 0 1, z3 0 1 (-1), z3 0 (-1) 1}

theorem card_fccKissing12 : fccKissing12.card = 12 := by decide

theorem fccQuadForm_eq_one_of_mem_kissing12 {z : Fin 3 → ℤ} (hz : z ∈ fccKissing12) :
    fccQuadForm z = 1 := by
  revert z hz
  decide

theorem norm_fccEquiv_kissing12 (s : ℝ) (hs : 0 < s) {z : Fin 3 → ℤ} (hz : z ∈ fccKissing12) :
    ‖fccEquiv s hs (intVec z)‖ = s := by
  have hsq : ‖fccEquiv s hs (intVec z)‖ ^ 2 = s ^ 2 := by
    rw [norm_sq_fccEquiv_intVec, fccQuadForm_eq_one_of_mem_kissing12 hz]
    norm_num
  nlinarith [norm_nonneg (fccEquiv s hs (intVec z))]

theorem mem_kissing12_of_fccQuadForm_eq_one {z : Fin 3 → ℤ} (h1 : fccQuadForm z = 1) :
    z ∈ fccKissing12 := by
  have h2 : (z 0 + z 1) ^ 2 + (z 0 + z 2) ^ 2 + (z 1 + z 2) ^ 2 = 2 := by
    have : 2 * fccQuadForm z = (z 0 + z 1) ^ 2 + (z 0 + z 2) ^ 2 + (z 1 + z 2) ^ 2 := by
      simp only [fccQuadForm]; ring
    linarith
  have ha : -1 ≤ z 0 + z 1 ∧ z 0 + z 1 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (z 0 + z 2), sq_nonneg (z 1 + z 2)]
  have hb : -1 ≤ z 0 + z 2 ∧ z 0 + z 2 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (z 0 + z 1), sq_nonneg (z 1 + z 2)]
  have hc : -1 ≤ z 1 + z 2 ∧ z 1 + z 2 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (z 0 + z 1), sq_nonneg (z 0 + z 2)]
  have hz0 : z 0 = -1 ∨ z 0 = 0 ∨ z 0 = 1 := by omega
  have hz1 : z 1 = -1 ∨ z 1 = 0 ∨ z 1 = 1 := by omega
  have hz2 : z 2 = -1 ∨ z 2 = 0 ∨ z 2 = 1 := by omega
  have hzeq : z = z3 (z 0) (z 1) (z 2) := by
    funext k; fin_cases k <;> rfl
  have h1' : fccQuadForm (z3 (z 0) (z 1) (z 2)) = 1 := by rwa [← hzeq]
  rw [hzeq]
  rcases hz0 with h0 | h0 | h0 <;> rcases hz1 with h1a | h1a | h1a <;>
    rcases hz2 with h2a | h2a | h2a <;>
    rw [h0, h1a, h2a] at h1' ⊢
  all_goals
    first
    | (decide)
    | (exfalso; revert h1'; decide)

/-- For `8 < s²` (so the second FCC shell `s √2` exceeds `4`), every nonzero integer step `z` with
`‖fccEquiv s hs (intVec z)‖ ≤ 4` belongs to `fccKissing12` (and hence has norm `s`). -/
theorem fcc_close_step_mem_kissing12 {s : ℝ} (hs : 0 < s) (hs8 : 8 < s ^ 2)
    {z : Fin 3 → ℤ} (hz0 : z ≠ 0) (hle : ‖fccEquiv s hs (intVec z)‖ ≤ 4) :
    z ∈ fccKissing12 := by
  have hq_nn : 0 ≤ fccQuadForm z := fccQuadForm_nonneg z
  have hq_ne : fccQuadForm z ≠ 0 := mt (fccQuadForm_eq_zero_iff z).mp hz0
  have hq_ge1 : 1 ≤ fccQuadForm z := by omega
  have hq_lt2 : fccQuadForm z < 2 := by
    by_contra hge2
    push Not at hge2
    have hge2r : (2 : ℝ) ≤ (fccQuadForm z : ℝ) := by exact_mod_cast hge2
    have hsq := norm_sq_fccEquiv_intVec s hs z
    have h16 : ‖fccEquiv s hs (intVec z)‖ ^ 2 ≤ 16 := by
      nlinarith [norm_nonneg (fccEquiv s hs (intVec z))]
    nlinarith
  exact mem_kissing12_of_fccQuadForm_eq_one (by omega)

/-- Negation closes `fccKissing12`. -/
theorem neg_mem_kissing12 {z : Fin 3 → ℤ} (hz : z ∈ fccKissing12) :
    (-z) ∈ fccKissing12 := by
  have h1 : fccQuadForm (-z) = fccQuadForm z := by
    simp only [fccQuadForm, Pi.neg_apply]; ring
  exact mem_kissing12_of_fccQuadForm_eq_one (h1.trans (fccQuadForm_eq_one_of_mem_kissing12 hz))

/-! ## Exact 1D spherical-cap penalty and Voronoi-shell integral -/

/-- The 3D spherical-cap collision penalty at distance `r` from the nearest center for lattice
spacing `s`: `0` when `r ≤ s - 3`, and `(9 - (s - r)²) / (4 s r)` when `s - 3 < r`. -/
noncomputable def capPenalty (s r : ℝ) : ℝ :=
  if r ≤ s - 3 then 0 else (9 - (s - r) ^ 2) / (4 * s * r)

/-- Derivative of `r ↦ (9 - (s - r)²) / (4 s r)`: `((s² - 9) / r² - 1) / (4 s)`. -/
noncomputable def capPenaltyDeriv (s r : ℝ) : ℝ :=
  ((s ^ 2 - 9) / r ^ 2 - 1) / (4 * s)

/-- Closed-form exact integral `∫_{s-3}^{1} capPenaltyDeriv s r * (1 - r³) dr`. -/
noncomputable def shellPenaltyIntegral (s : ℝ) : ℝ :=
  ((-(s ^ 2 - 9) - (s ^ 2 - 9) / 2 - 1 + 1 / 4) -
    (-(s + 3) - (s ^ 2 - 9) / 2 * (s - 3) ^ 2 - (s - 3) + (s - 3) ^ 4 / 4)) / (4 * s)

theorem capPenalty_nonneg {s r : ℝ} (hs3 : 3 < s) (hs4 : s < 4) (hr1 : r ≤ 1) :
    0 ≤ capPenalty s r := by
  unfold capPenalty
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have hr_pos : 0 < r := by linarith
    have hs_pos : 0 < s := by linarith
    have hnum : 0 ≤ 9 - (s - r) ^ 2 := by nlinarith
    exact div_nonneg hnum (by positivity)

theorem capPenaltyDeriv_nonneg {s r : ℝ} (hs10 : 10 < s ^ 2) (hs_pos : 0 < s)
    (hr_pos : 0 < r) (hr1 : r ≤ 1) :
    0 ≤ capPenaltyDeriv s r := by
  unfold capPenaltyDeriv
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  have hr2_le1 : r ^ 2 ≤ 1 := by nlinarith
  have h1 : 1 ≤ (s ^ 2 - 9) / r ^ 2 := by
    rw [le_div_iff₀ hr2_pos]
    nlinarith
  exact div_nonneg (by linarith) (by positivity)

/-- Fundamental theorem of calculus representation of `capPenalty s d` on `d ∈ [0, 1]` as a
1D Lebesgue integral against the indicator `r < d`. -/
theorem capPenalty_eq_lintegral_indicator {s d : ℝ} (hs3 : 3 < s) (hs4 : s < 4)
    (hs10 : 10 < s ^ 2) (hd1 : d ≤ 1) :
    ENNReal.ofReal (capPenalty s d) =
      ∫⁻ r in Set.Ioc (s - 3) 1,
        ENNReal.ofReal (capPenaltyDeriv s r) * (if r < d then (1 : ENNReal) else 0) := by
  have hs_pos : 0 < s := by linarith
  by_cases hd_le : d ≤ s - 3
  · have hzero : ∀ r ∈ Set.Ioc (s - 3) 1,
        ENNReal.ofReal (capPenaltyDeriv s r) * (if r < d then (1 : ENNReal) else 0) = 0 := by
      intro r hr
      have hnot : ¬ r < d := not_lt.mpr (le_trans hd_le hr.1.le)
      simp [hnot]
    rw [setLIntegral_congr_fun measurableSet_Ioc hzero, lintegral_zero]
    simp [capPenalty, hd_le]
  · push Not at hd_le
    have hsplit : Set.Ioc (s - 3) 1 = Set.Ioc (s - 3) d ∪ Set.Ioc d 1 :=
      (Set.Ioc_union_Ioc_eq_Ioc hd_le.le hd1).symm
    have hdisj : Disjoint (Set.Ioc (s - 3) d) (Set.Ioc d 1) :=
      Set.disjoint_left.mpr (fun _ hx1 hx2 => not_lt.mpr hx1.2 hx2.1)
    rw [hsplit, lintegral_union measurableSet_Ioc hdisj]
    have hright : ∫⁻ r in Set.Ioc d 1,
        ENNReal.ofReal (capPenaltyDeriv s r) * (if r < d then (1 : ENNReal) else 0) = 0 := by
      have h0 : ∀ r ∈ Set.Ioc d 1,
          ENNReal.ofReal (capPenaltyDeriv s r) * (if r < d then (1 : ENNReal) else 0) = 0 := by
        intro r hr
        simp [not_lt.mpr hr.1.le]
      rw [setLIntegral_congr_fun measurableSet_Ioc h0, lintegral_zero]
    rw [hright, add_zero]
    have hleft : ∫⁻ r in Set.Ioc (s - 3) d,
        ENNReal.ofReal (capPenaltyDeriv s r) * (if r < d then (1 : ENNReal) else 0) =
        ∫⁻ r in Set.Ioc (s - 3) d, ENNReal.ofReal (capPenaltyDeriv s r) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      simp [hr.2]
    rw [hleft]
    -- Apply FTC on `[s - 3, d]`.
    let F : ℝ → ℝ := fun r => ((9 - s ^ 2) * r⁻¹ + 2 * s - r) / (4 * s)
    have hcont_deriv : ContinuousOn (capPenaltyDeriv s) (Set.Icc (s - 3) d) := by
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le (by linarith) hr.1
      unfold capPenaltyDeriv
      have h1 : ContinuousAt (fun x : ℝ => ((s ^ 2 - 9) / x ^ 2 - 1) / (4 * s)) r := by
        fun_prop (disch := positivity)
      exact h1.continuousWithinAt
    have hint : IntegrableOn (capPenaltyDeriv s) (Set.Ioc (s - 3) d) volume :=
      (hcont_deriv.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hnn : ∀ r ∈ Set.Ioc (s - 3) d, 0 ≤ capPenaltyDeriv s r := fun r hr =>
      capPenaltyDeriv_nonneg hs10 hs_pos (lt_trans (by linarith) hr.1) (hr.2.trans hd1)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hnn))]
    rw [← intervalIntegral.integral_of_le hd_le.le]
    have hderiv : ∀ r ∈ Set.uIcc (s - 3) d, HasDerivAt F (capPenaltyDeriv s r) r := by
      intro r hr
      rw [Set.uIcc_of_le hd_le.le] at hr
      have hr_pos : 0 < r := lt_of_lt_of_le (by linarith) hr.1
      have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr_pos.ne'
      have h1 : HasDerivAt (fun x : ℝ => (9 - s ^ 2) * x⁻¹ + 2 * s - x)
          ((9 - s ^ 2) * (-(r ^ 2)⁻¹) - 1) r :=
        ((hinv.const_mul (9 - s ^ 2)).add_const (2 * s)).sub (hasDerivAt_id r)
      have h2 := h1.div_const (4 * s)
      have hval : ((9 - s ^ 2) * (-(r ^ 2)⁻¹) - 1) / (4 * s) = capPenaltyDeriv s r := by
        unfold capPenaltyDeriv
        field_simp [hs_pos.ne', hr_pos.ne']
        ring
      rwa [hval] at h2
    have hint_int : IntervalIntegrable (capPenaltyDeriv s) volume (s - 3) d := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd_le.le]
      exact hint
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_int]
    have hFa : F (s - 3) = 0 := by
      dsimp only [F]
      have ha_ne : s - 3 ≠ 0 := by linarith
      field_simp [hs_pos.ne', ha_ne]
      ring
    have hFd : F d = (9 - (s - d) ^ 2) / (4 * s * d) := by
      dsimp only [F]
      have hd_pos : 0 < d := by linarith
      field_simp [hs_pos.ne', hd_pos.ne']
      ring
    rw [hFa, sub_zero, hFd]
    simp [capPenalty, not_le.mpr hd_le]

/-- Exact evaluation of the 1D weighted shell integral `∫_{s-3}^{1} capPenaltyDeriv s r * (1 - r³) dr`. -/
theorem lintegral_capPenaltyDeriv_mul_shell {s : ℝ} (hs3 : 3 < s) (hs4 : s < 4)
    (hs10 : 10 < s ^ 2) :
    ∫⁻ r in Set.Ioc (s - 3) 1,
      ENNReal.ofReal (capPenaltyDeriv s r) * ENNReal.ofReal (1 - r ^ 3) =
    ENNReal.ofReal (shellPenaltyIntegral s) := by
  have hs_pos : 0 < s := by linarith
  have ha_lt1 : s - 3 < 1 := by linarith
  let h : ℝ → ℝ := fun r => capPenaltyDeriv s r * (1 - r ^ 3)
  have hcongr : ∀ r ∈ Set.Ioc (s - 3) 1,
      ENNReal.ofReal (capPenaltyDeriv s r) * ENNReal.ofReal (1 - r ^ 3) =
        ENNReal.ofReal (h r) := by
    intro r hr
    have hr_pos : 0 < r := lt_trans (by linarith) hr.1
    rw [← ENNReal.ofReal_mul (capPenaltyDeriv_nonneg hs10 hs_pos hr_pos hr.2)]
  rw [setLIntegral_congr_fun measurableSet_Ioc hcongr]
  have hcont : ContinuousOn h (Set.Icc (s - 3) 1) := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le (by linarith) hr.1
    have h1 : ContinuousAt (fun x : ℝ => (((s ^ 2 - 9) / x ^ 2 - 1) / (4 * s)) * (1 - x ^ 3)) r := by
      fun_prop (disch := positivity)
    exact h1.continuousWithinAt
  have hint : IntegrableOn h (Set.Ioc (s - 3) 1) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hnn : ∀ r ∈ Set.Ioc (s - 3) 1, 0 ≤ h r := fun r hr => by
    have hr_pos : 0 < r := lt_trans (by linarith) hr.1
    have h1r3 : 0 ≤ 1 - r ^ 3 := by
      have : r ^ 3 ≤ 1 := pow_le_one₀ hr_pos.le hr.2
      linarith
    exact mul_nonneg (capPenaltyDeriv_nonneg hs10 hs_pos hr_pos hr.2) h1r3
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hnn))]
  rw [← intervalIntegral.integral_of_le ha_lt1.le]
  let H : ℝ → ℝ := fun r =>
    (-(s ^ 2 - 9) * r⁻¹ - (s ^ 2 - 9) / 2 * r ^ 2 - r + r ^ 4 / 4) / (4 * s)
  have hderiv : ∀ r ∈ Set.uIcc (s - 3) 1, HasDerivAt H (h r) r := by
    intro r hr
    rw [Set.uIcc_of_le ha_lt1.le] at hr
    have hr_pos : 0 < r := lt_of_lt_of_le (by linarith) hr.1
    have h1 : HasDerivAt (fun x : ℝ => -(s ^ 2 - 9) * x⁻¹) (-(s ^ 2 - 9) * (-(r ^ 2)⁻¹)) r :=
      (hasDerivAt_inv hr_pos.ne').const_mul (-(s ^ 2 - 9))
    have h2 : HasDerivAt (fun x : ℝ => (s ^ 2 - 9) / 2 * x ^ 2)
        ((s ^ 2 - 9) / 2 * (2 * r ^ (2 - 1))) r :=
      (hasDerivAt_pow 2 r).const_mul ((s ^ 2 - 9) / 2)
    have h3 : HasDerivAt (fun x : ℝ => x ^ 4 / 4) ((4 * r ^ (4 - 1)) / 4) r :=
      (hasDerivAt_pow 4 r).div_const 4
    have htot := (((h1.sub h2).sub (hasDerivAt_id r)).add h3).div_const (4 * s)
    have hval : (-(s ^ 2 - 9) * -(r ^ 2)⁻¹ - (s ^ 2 - 9) / 2 * (2 * r ^ (2 - 1)) - 1 +
        4 * r ^ (4 - 1) / 4) / (4 * s) = h r := by
      dsimp only [h, capPenaltyDeriv]
      field_simp [hs_pos.ne', hr_pos.ne']
      ring
    rwa [hval] at htot
  have hint_int : IntervalIntegrable h volume (s - 3) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha_lt1.le]
    exact hint
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_int]
  congr 1
  dsimp only [H, shellPenaltyIntegral]
  have ha_ne : s - 3 ≠ 0 := by linarith
  field_simp [hs_pos.ne', ha_ne]
  ring

/-- **Exact 3D Voronoi-Shell Cap-Penalty Bound**: summing the integrated spherical-cap penalty
`capPenalty s (dist p (c i))` over all tie-broken Voronoi cells `voronoiCell c i` is bounded by
`shellPenaltyIntegral s * volume (unionClosedBalls X 1)` with zero discretization error. -/
theorem sum_lintegral_voronoi_capPenalty_le {n : ℕ} {s : ℝ} (hs3 : 3 < s) (hs4 : s < 4)
    (hs10 : 10 < s ^ 2) (c : Fin n → EuclideanSpace ℝ (Fin 3))
    (X : Finset (EuclideanSpace ℝ (Fin 3))) (hX : X = Finset.univ.image c) :
    (∑ i : Fin n, ∫⁻ p in voronoiCell c i,
        ENNReal.ofReal (capPenalty s (dist p (c i)))) ≤
      ENNReal.ofReal (shellPenaltyIntegral s) * volume (unionClosedBalls X 1) := by
  have hU_eq : unionClosedBalls X 1 = ⋃ i : Fin n, Metric.closedBall (c i) 1 := by
    ext p
    simp only [unionClosedBalls, hX, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hp⟩; exact ⟨i, hp⟩
    · rintro ⟨i, hp⟩; exact ⟨c i, ⟨i, rfl⟩, hp⟩
  have hopen_eq : ∀ r : ℝ, unionOpenBalls X r = ⋃ i : Fin n, Metric.ball (c i) r := by
    intro r
    ext p
    simp only [unionOpenBalls, hX, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hp⟩; exact ⟨i, hp⟩
    · rintro ⟨i, hp⟩; exact ⟨c i, ⟨i, rfl⟩, hp⟩
  -- Rewrite each Voronoi-cell lintegral using `capPenalty_eq_lintegral_indicator` and Tonelli.
  have hterm : ∀ i : Fin n,
      (∫⁻ p in voronoiCell c i, ENNReal.ofReal (capPenalty s (dist p (c i)))) =
        ∫⁻ r in Set.Ioc (s - 3) 1,
          ENNReal.ofReal (capPenaltyDeriv s r) *
            volume {p ∈ voronoiCell c i | r < dist p (c i)} := by
    intro i
    have hcongr : ∀ p ∈ voronoiCell c i,
        ENNReal.ofReal (capPenalty s (dist p (c i))) =
          ∫⁻ r in Set.Ioc (s - 3) 1,
            ENNReal.ofReal (capPenaltyDeriv s r) * (if r < dist p (c i) then 1 else 0) := by
      intro p hp
      exact capPenalty_eq_lintegral_indicator hs3 hs4 hs10 ((mem_voronoiCell_iff c i p).mp hp).1
    rw [setLIntegral_congr_fun (measurableSet_voronoiCell c i) hcongr]
    let μp : Measure (EuclideanSpace ℝ (Fin 3)) := volume.restrict (voronoiCell c i)
    let μr : Measure ℝ := volume.restrict (Set.Ioc (s - 3) 1)
    let f : EuclideanSpace ℝ (Fin 3) → ℝ → ENNReal := fun p r =>
      ENNReal.ofReal (capPenaltyDeriv s r) * (if r < dist p (c i) then 1 else 0)
    have hf_meas : Measurable (Function.uncurry f) := by
      have h1 : Measurable (fun pr : EuclideanSpace ℝ (Fin 3) × ℝ =>
          ENNReal.ofReal (capPenaltyDeriv s pr.2)) := by
        unfold capPenaltyDeriv
        have : Measurable (fun pr : EuclideanSpace ℝ (Fin 3) × ℝ =>
            ((s ^ 2 - 9) / pr.2 ^ 2 - 1) / (4 * s)) := by fun_prop
        exact ENNReal.measurable_ofReal.comp this
      have hopen : IsOpen {pr : EuclideanSpace ℝ (Fin 3) × ℝ | pr.2 < dist pr.1 (c i)} :=
        isOpen_lt continuous_snd ((continuous_id.dist continuous_const).comp continuous_fst)
      have h2 : Measurable (fun pr : EuclideanSpace ℝ (Fin 3) × ℝ =>
          if pr.2 < dist pr.1 (c i) then (1 : ENNReal) else 0) :=
        Measurable.ite hopen.measurableSet measurable_const measurable_const
      exact h1.mul h2
    change ∫⁻ p, ∫⁻ r, f p r ∂μr ∂μp = _
    rw [lintegral_lintegral_swap hf_meas.aemeasurable]
    refine lintegral_congr fun r => ?_
    dsimp only [f, μp]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hind : (fun p : EuclideanSpace ℝ (Fin 3) => if r < dist p (c i) then (1 : ENNReal) else 0) =
        Set.indicator {p | r < dist p (c i)} 1 := by
      funext p; by_cases h : r < dist p (c i) <;> simp [h]
    have hopen_r : MeasurableSet {p : EuclideanSpace ℝ (Fin 3) | r < dist p (c i)} :=
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
    rw [hind, lintegral_indicator hopen_r, Measure.restrict_restrict hopen_r]
    simp only [Pi.one_apply, lintegral_const, one_mul, Measure.restrict_apply_univ]
    congr 1
    ext p
    simp [Set.mem_inter_iff, and_comm]
  simp_rw [hterm]
  have hmeas_term : ∀ i : Fin n, Measurable (fun r : ℝ =>
      ENNReal.ofReal (capPenaltyDeriv s r) * volume {p ∈ voronoiCell c i | r < dist p (c i)}) := by
    intro i
    have h1 : Measurable (fun r : ℝ => ENNReal.ofReal (capPenaltyDeriv s r)) := by
      unfold capPenaltyDeriv
      exact ENNReal.measurable_ofReal.comp (by fun_prop)
    have hanti : Antitone (fun r : ℝ => volume {p ∈ voronoiCell c i | r < dist p (c i)}) := by
      intro r₁ r₂ hr
      exact measure_mono (fun p hp => ⟨hp.1, lt_of_le_of_lt hr hp.2⟩)
    exact h1.mul hanti.measurable
  rw [← lintegral_finsetSum Finset.univ (fun i _ => hmeas_term i)]
  -- For each r ∈ (s - 3, 1], sum the shell pieces and apply `volume_outerShell_le`.
  have hpoint : ∀ r ∈ Set.Ioc (s - 3) 1,
      (∑ i : Fin n, ENNReal.ofReal (capPenaltyDeriv s r) *
          volume {p ∈ voronoiCell c i | r < dist p (c i)}) ≤
        (ENNReal.ofReal (capPenaltyDeriv s r) * ENNReal.ofReal (1 - r ^ 3)) *
          volume (unionClosedBalls X 1) := by
    intro r hr
    rw [← Finset.mul_sum, mul_assoc]
    gcongr
    have hpiece_meas : ∀ i : Fin n, MeasurableSet {p ∈ voronoiCell c i | r < dist p (c i)} := fun i =>
      (measurableSet_voronoiCell c i).inter
        (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
    have hpiece_disj : Pairwise (Function.onFun Disjoint
        (fun i : Fin n => {p ∈ voronoiCell c i | r < dist p (c i)})) := by
      intro i j hij
      exact (pairwise_disjoint_voronoiCell c hij).mono (fun _ hp => hp.1) (fun _ hp => hp.1)
    have hsub : (⋃ i : Fin n, {p ∈ voronoiCell c i | r < dist p (c i)}) ⊆
        unionClosedBalls X 1 \ unionOpenBalls X r := by
      intro p hp
      rcases Set.mem_iUnion.mp hp with ⟨i, hpv, hgt⟩
      rw [Set.mem_sdiff, hU_eq, hopen_eq]
      refine ⟨Set.mem_iUnion.mpr ⟨i, ((mem_voronoiCell_iff c i p).mp hpv).1⟩, ?_⟩
      intro hopen
      rcases Set.mem_iUnion.mp hopen with ⟨j, hj⟩
      have hle : dist p (c i) ≤ dist p (c j) := dist_le_of_mem_voronoiCell hpv j
      have hlt : dist p (c j) < r := Metric.mem_ball.mp hj
      linarith
    calc
      ∑ i : Fin n, volume {p ∈ voronoiCell c i | r < dist p (c i)}
          = ∑' i : Fin n, volume {p ∈ voronoiCell c i | r < dist p (c i)} :=
            (tsum_fintype _).symm
      _ = volume (⋃ i : Fin n, {p ∈ voronoiCell c i | r < dist p (c i)}) :=
            (measure_iUnion hpiece_disj hpiece_meas).symm
      _ ≤ volume (unionClosedBalls X 1 \ unionOpenBalls X r) := measure_mono hsub
      _ ≤ ENNReal.ofReal (1 - r ^ 3) * volume (unionClosedBalls X 1) :=
            volume_outerShell_le X (lt_trans (by linarith) hr.1).le hr.2
  calc
    ∫⁻ r in Set.Ioc (s - 3) 1,
        ∑ i : Fin n, ENNReal.ofReal (capPenaltyDeriv s r) *
          volume {p ∈ voronoiCell c i | r < dist p (c i)}
        ≤ ∫⁻ r in Set.Ioc (s - 3) 1,
            (ENNReal.ofReal (capPenaltyDeriv s r) * ENNReal.ofReal (1 - r ^ 3)) *
              volume (unionClosedBalls X 1) :=
          setLIntegral_mono_ae' measurableSet_Ioc (Filter.Eventually.of_forall hpoint)
    _ = (∫⁻ r in Set.Ioc (s - 3) 1,
          ENNReal.ofReal (capPenaltyDeriv s r) * ENNReal.ofReal (1 - r ^ 3)) *
          volume (unionClosedBalls X 1) := by
          rw [lintegral_mul_const']
          exact (TruthMines.Core.Geometry.RadoCovering.volume_unionClosedBalls_lt_top X 1).ne
    _ = ENNReal.ofReal (shellPenaltyIntegral s) * volume (unionClosedBalls X 1) := by
          rw [lintegral_capPenaltyDeriv_mul_shell hs3 hs4 hs10]

end TruthMines.Results.RadoBallCovering
