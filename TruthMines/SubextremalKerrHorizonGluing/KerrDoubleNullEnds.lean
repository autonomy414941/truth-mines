module

public import TruthMines.SubextremalKerrHorizonGluing.KerrPolarVacuum
public import TruthMines.SubextremalKerrHorizonGluing.DoubleNullVacuumSolve
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Double-Null Collar Diffeomorphisms at Subextremal Kerr Horizons and Boyer–Lindquist Spheres

Constructs the orientation-preserving two-chart `C^k` local double-null collar diffeomorphisms
`Φ₃ : Bool → Vec4 → Vec4` around the subextremal Kerr event-horizon target sphere
`S₃ = {v_K = v₃, r = r_+(M_f, a_f)}` (`0 < M_f`, `|a_f| < M_f`, including Schwarzschild `a_f = 0`)
and `Φ₁ : Bool → Vec4 → Vec4` around any exterior Kerr, Schwarzschild, or flat Minkowski
Boyer–Lindquist sphere `S₁ = {v_K = vK₁, r = r₁}` (`0 ≤ M₁`, `|a₁| ≤ M₁`,
`r₁ > r_+(M₁, a₁)`, explicitly including flat 4D Minkowski `M₁ = a₁ = 0`):

1. **1D `u³`-Hadamard Division & Cubic Collar Two-Jet Matching**
   (`hadamard_coord0_cube_on_slab`, `twoJet_collar_match_of_vacuum_doubleNull_cubic`):
   Reduces full `j ≤ 2` spacetime `iteratedFDeriv` collar matching against any `C^6` 4D vacuum
   target metric `h_target` (`ricci4 h_target = 0`) to `O(u³)` osculation of a `u`-independent
   `DoubleNullJetData4` `J_end` together with vanishing of the single third-order longitudinal
   defect `∂_u³ (h_target · 1 1 - jetDoubleNullMetric4 J_end · 1 1)|_{u = 0} = 0`.
2. **Unified Cubic-in-`u` Double-Null Collar Builder (`doubleNullCubicCollar4`)**:
   Given any `C^{r+6}` outgoing null hypersurface map `Φ₀` (`h_{11}(0) = h_{12}(0) = h_{13}(0) = 0`,
   `∇_{V₁} V₁ = κ V₁`, `g_K(e_r, V₁) > 0`), constructs `Φ = Φ₀ + u Φ₁ + (1/2) u² Φ₂ + (1/6) u³ Φ₃`
   and `J_end` matching arbitrary prescribed `C^{r+6}` gauge initial data `(w1_init, w2_init)` at
   `v = v₀`, with exact `halfTurnPolar4` (`R_π`) and `stereoTransition4` naturality.
3. **Closed-Form Subextremal Kerr Event-Horizon End `Φ₃` (`v = v₃`)** and
   **Parametric `C^∞` Geodesic-Flow Boyer–Lindquist Initial End `Φ₁` (`v = v₁`)**.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 1. 1D `u³`-Hadamard Division on Convex Slabs and Cubic Collar Two-Jet Matching -/

/-- Continuous linear projection `z ↦ mkVec4 (z 0) 0 0 0`. -/
def projCoord0CLM4 : Vec4 →L[ℝ] Vec4 :=
  (coordCLM4 0).smulRight (basisVec4 0)

/-- Open convex `u`-slab `slabCylH4 ε v_lo v_hi = {w ∈ cylH4 v_lo v_hi | |w 0| < ε}` around
`{u = 0} ∩ cylH4 v_lo v_hi`. -/
def slabCylH4 (ε v_lo v_hi : ℝ) : Set Vec4 :=
  {w ∈ cylH4 v_lo v_hi | w 0 ∈ Ioo (-ε) ε}

lemma isOpen_slabCylH4 (ε v_lo v_hi : ℝ) : IsOpen (slabCylH4 ε v_lo v_hi) :=
  (isOpen_cylH4 v_lo v_hi).inter
    ((isOpen_Ioo (a := -ε) (b := ε)).preimage (coordCLM4 0).continuous)

lemma mem_slabCylH4_of_zero {ε v_lo v_hi : ℝ} (hε : 0 < ε)
    {w : Vec4} (hw : w ∈ cylH4 v_lo v_hi) (hw0 : w 0 = 0) :
    w ∈ slabCylH4 ε v_lo v_hi :=
  ⟨hw, by rw [hw0]; exact ⟨by linarith, hε⟩⟩

lemma projH4_mem_slabCylH4 {ε v_lo v_hi : ℝ} (hε : 0 < ε)
    {w : Vec4} (hw : w ∈ slabCylH4 ε v_lo v_hi) :
    projH4 w ∈ slabCylH4 ε v_lo v_hi :=
  mem_slabCylH4_of_zero hε (projH4_mem_cylH4.mpr hw.1) (projH4_zero w)

/-- Linear `u`-ray interpolation `uRayToZ4 t w = (t * w 0, w 1, w 2, w 3)`
from `projH4 w` (`t = 0`) to `w` (`t = 1`). -/
def uRayToZ4 (t : ℝ) (w : Vec4) : Vec4 :=
  projH4CLM w + t • projCoord0CLM4 w

lemma uRayToZ4_eq_mkVec4 (t : ℝ) (w : Vec4) :
    uRayToZ4 t w = mkVec4 (t * w 0) (w 1) (w 2) (w 3) := by
  ext i
  fin_cases i <;>
    simp [uRayToZ4, projH4CLM, projCoord0CLM4, coordCLM4_apply, mkVec4, basisVec4_apply]

lemma uRayToZ4_mem_slabCylH4 {ε v_lo v_hi : ℝ} (_hε : 0 < ε)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {w : Vec4} (hw : w ∈ slabCylH4 ε v_lo v_hi) :
    uRayToZ4 t w ∈ slabCylH4 ε v_lo v_hi := by
  rw [uRayToZ4_eq_mkVec4]
  refine ⟨⟨by simpa using hw.1.1, by simpa using hw.1.2⟩, ?_⟩
  simp only [mkVec4_zero, Set.mem_Ioo]
  rcases hw.2 with ⟨hlo, hhi⟩
  rcases ht with ⟨ht0, ht1⟩
  constructor <;> nlinarith

lemma norm_uRayToZ4_diff_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (w₁ w₂ : Vec4) :
    ‖uRayToZ4 t w₁ - uRayToZ4 t w₂‖ ≤ ‖w₁ - w₂‖ := by
  have hsq : ‖uRayToZ4 t w₁ - uRayToZ4 t w₂‖ ^ 2 ≤ ‖w₁ - w₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_four, uRayToZ4_eq_mkVec4, PiLp.sub_apply,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, Real.norm_eq_abs, sq_abs]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have h0 : (t * w₁ 0 - t * w₂ 0) ^ 2 ≤ (w₁ 0 - w₂ 0) ^ 2 := by
      calc (t * w₁ 0 - t * w₂ 0) ^ 2 = t ^ 2 * (w₁ 0 - w₂ 0) ^ 2 := by ring
        _ ≤ 1 * (w₁ 0 - w₂ 0) ^ 2 :=
          mul_le_mul_of_nonneg_right ht2 (sq_nonneg _)
        _ = (w₁ 0 - w₂ 0) ^ 2 := one_mul _
    linarith
  nlinarith [norm_nonneg (uRayToZ4 t w₁ - uRayToZ4 t w₂), norm_nonneg (w₁ - w₂)]

/-- Convexity of `slabCylH4 ε v_lo v_hi`. -/
lemma convex_slabCylH4 (ε v_lo v_hi : ℝ) : Convex ℝ (slabCylH4 ε v_lo v_hi) := by
  intro x hx y hy a b ha hb hab
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact convex_Ioo v_lo v_hi hx.1.1 hy.1.1 ha hb hab
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hcs : (a * x 2 + b * y 2) ^ 2 + (a * x 3 + b * y 3) ^ 2 ≤
        (a + b) * (a * ((x 2) ^ 2 + (x 3) ^ 2) + b * ((y 2) ^ 2 + (y 3) ^ 2)) := by
      have hdiff : (a + b) * (a * ((x 2) ^ 2 + (x 3) ^ 2) + b * ((y 2) ^ 2 + (y 3) ^ 2)) -
          ((a * x 2 + b * y 2) ^ 2 + (a * x 3 + b * y 3) ^ 2) =
          a * b * ((x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2) := by ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]
    rw [hab, one_mul] at hcs
    have hlt : a * ((x 2) ^ 2 + (x 3) ^ 2) + b * ((y 2) ^ 2 + (y 3) ^ 2) <
        a * 4 + b * 4 := by
      by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1; simp [hy.1.2]
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [hx.1.2, hy.1.2]
    linarith
  · exact convex_Ioo (-ε) ε hx.2 hy.2 ha hb hab

/-- Compact convex capsule inside `slabCylH4 ε_u v_lo v_hi` containing `uRayToZ4 t z` for all
`z ∈ closedBall z₀ η` and `t ∈ [0, 1]`. -/
private lemma exists_compact_convex_uRay_box {ε_u v_lo v_hi : ℝ}
    (hε_u : 0 < ε_u) {z₀ : Vec4} (hz₀ : z₀ ∈ slabCylH4 ε_u v_lo v_hi) :
    ∃ (η : ℝ) (K : Set Vec4),
      0 < η ∧
      Metric.closedBall z₀ η ⊆ slabCylH4 ε_u v_lo v_hi ∧
      IsCompact K ∧ Convex ℝ K ∧ K ⊆ slabCylH4 ε_u v_lo v_hi ∧
      ∀ z ∈ Metric.closedBall z₀ η, ∀ t ∈ Icc (0 : ℝ) 1, uRayToZ4 t z ∈ K := by
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ :=
    Metric.isOpen_iff.mp (isOpen_slabCylH4 ε_u v_lo v_hi) z₀ hz₀
  let u_lo := min 0 (z₀ 0)
  let u_hi := max 0 (z₀ 0)
  have hu_gt : -ε_u < u_lo := lt_min (by linarith) hz₀.2.1
  have hu_lt : u_hi < ε_u := max_lt hε_u hz₀.2.2
  let r₂₃ := Real.sqrt ((z₀ 2) ^ 2 + (z₀ 3) ^ 2)
  have hr₂₃_lt : r₂₃ < 2 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]; exact Real.sqrt_lt_sqrt (by positivity) hz₀.1.2
  let η := min (δ₁ / 2)
    (min ((u_lo - (-ε_u)) / 2)
      (min ((ε_u - u_hi) / 2)
        (min ((z₀ 1 - v_lo) / 2) (min ((v_hi - z₀ 1) / 2) ((2 - r₂₃) / 4)))))
  have hη_pos : 0 < η := by
    refine lt_min (half_pos hδ₁_pos) (lt_min ?_ (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_)))) <;>
      linarith [hz₀.1.1.1, hz₀.1.1.2]
  have hcb_sub : Metric.closedBall z₀ η ⊆ slabCylH4 ε_u v_lo v_hi := fun z hz =>
    hball₁ (lt_of_le_of_lt hz (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos)))
  let R_rad := r₂₃ + 2 * η
  have hR_pos : 0 < R_rad := by
    have hr0 : 0 ≤ r₂₃ := Real.sqrt_nonneg _
    linarith
  have hR_lt2 : R_rad < 2 := by
    have h1 : η ≤ (2 - r₂₃) / 4 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _))))
    dsimp [R_rad]; linarith
  let K : Set Vec4 :=
    {w : Vec4 | w 0 ∈ Icc (u_lo - η) (u_hi + η) ∧
      w 1 ∈ Icc (z₀ 1 - η) (z₀ 1 + η) ∧
      (w 2) ^ 2 + (w 3) ^ 2 ≤ R_rad ^ 2}
  have hK_sub : K ⊆ slabCylH4 ε_u v_lo v_hi := by
    intro w hw
    have hu1 : η ≤ (u_lo - (-ε_u)) / 2 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hu2 : η ≤ (ε_u - u_hi) / 2 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hv1 : η ≤ (z₀ 1 - v_lo) / 2 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hv2 : η ≤ (v_hi - z₀ 1) / 2 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    refine ⟨⟨⟨by linarith [hw.2.1.1, hv1, hz₀.1.1.1],
              by linarith [hw.2.1.2, hv2, hz₀.1.1.2]⟩, ?_⟩,
            ⟨by linarith [hw.1.1, hu1, hu_gt],
             by linarith [hw.1.2, hu2, hu_lt]⟩⟩
    have hR2 : R_rad ^ 2 < 4 := by nlinarith [hR_pos, hR_lt2]
    linarith [hw.2.2, hR2]
  have hK_bdd : Bornology.IsBounded K := by
    refine Metric.isBounded_iff_subset_closedBall (0 : Vec4) |>.mpr
      ⟨max |u_lo - η| |u_hi + η| + max |z₀ 1 - η| |z₀ 1 + η| + 2, fun w hw => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    let M₀ := max |u_lo - η| |u_hi + η|
    let M₁ := max |z₀ 1 - η| |z₀ 1 + η|
    have hM0_nn : 0 ≤ M₀ := le_trans (abs_nonneg _) (le_max_left _ _)
    have hM1_nn : 0 ≤ M₁ := le_trans (abs_nonneg _) (le_max_left _ _)
    have hw0_abs : |w 0| ≤ M₀ := by
      rw [abs_le]
      exact ⟨by linarith [hw.1.1, neg_abs_le (u_lo - η), le_max_left |u_lo - η| |u_hi + η|],
             by linarith [hw.1.2, le_abs_self (u_hi + η), le_max_right |u_lo - η| |u_hi + η|]⟩
    have hw1_abs : |w 1| ≤ M₁ := by
      rw [abs_le]
      exact ⟨by linarith [hw.2.1.1, neg_abs_le (z₀ 1 - η), le_max_left |z₀ 1 - η| |z₀ 1 + η|],
             by linarith [hw.2.1.2, le_abs_self (z₀ 1 + η), le_max_right |z₀ 1 - η| |z₀ 1 + η|]⟩
    have hw0 : (w 0) ^ 2 ≤ M₀ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM0_nn])
    have hw1 : (w 1) ^ 2 ≤ M₁ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM1_nn])
    have hw23 : (w 2) ^ 2 + (w 3) ^ 2 ≤ 4 := le_trans hw.2.2 (by nlinarith [hR_pos, hR_lt2])
    rw [← Real.sqrt_sq (by linarith : 0 ≤ M₀ + M₁ + 2)]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hK_closed : IsClosed K := by
    have h0 : IsClosed {w : Vec4 | w 0 ∈ Icc (u_lo - η) (u_hi + η)} :=
      isClosed_Icc.preimage (coordCLM4 0).continuous
    have h1 : IsClosed {w : Vec4 | w 1 ∈ Icc (z₀ 1 - η) (z₀ 1 + η)} :=
      isClosed_Icc.preimage (coordCLM4 1).continuous
    have h2 : IsClosed {w : Vec4 | (w 2) ^ 2 + (w 3) ^ 2 ≤ R_rad ^ 2} :=
      isClosed_le (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2))
        continuous_const
    exact h0.inter (h1.inter h2)
  have hK_conv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    refine ⟨(convex_Icc (u_lo - η) (u_hi + η)) hx.1 hy.1 ha hb hab,
            (convex_Icc (z₀ 1 - η) (z₀ 1 + η)) hx.2.1 hy.2.1 ha hb hab, ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hdiff : (a * x 2 + b * y 2) ^ 2 + (a * x 3 + b * y 3) ^ 2 =
        (a + b) * (a * ((x 2) ^ 2 + (x 3) ^ 2) + b * ((y 2) ^ 2 + (y 3) ^ 2)) -
        a * b * ((x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2) := by ring
    rw [hdiff, hab, one_mul]
    have hnn : 0 ≤ a * b * ((x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2) :=
      mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    calc a * ((x 2) ^ 2 + (x 3) ^ 2) + b * ((y 2) ^ 2 + (y 3) ^ 2) -
          a * b * ((x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2)
        ≤ a * R_rad ^ 2 + b * R_rad ^ 2 - 0 :=
          sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha)
            (mul_le_mul_of_nonneg_left hy.2.2 hb)) hnn
      _ = R_rad ^ 2 := by linear_combination R_rad ^ 2 * hab
  refine ⟨η, K, hη_pos, hcb_sub, Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd,
    hK_conv, hK_sub, fun z hz t ht => ?_⟩
  have hz_coord : ∀ j : Fin 4, |z j - z₀ j| ≤ η := fun j => by
    have h2 : ‖z - z₀‖ ≤ η := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hj : |(z - z₀) j| ≤ ‖z - z₀‖ := by
      rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      have hsum := Finset.single_le_sum (f := fun m : Fin 4 => ((z - z₀) m) ^ 2)
        (fun m _ => sq_nonneg ((z - z₀) m)) (Finset.mem_univ j)
      simpa [Real.norm_eq_abs, sq_abs] using hsum
    simpa using le_trans hj h2
  rw [uRayToZ4_eq_mkVec4]
  refine ⟨?_, ?_, ?_⟩
  · simp only [mkVec4_zero, Set.mem_Icc]
    have h0 := abs_le.mp (hz_coord 0)
    have hz0_ge : u_lo - η ≤ z 0 := by
      have hm : u_lo ≤ z₀ 0 := min_le_right 0 (z₀ 0)
      linarith
    have hz0_le : z 0 ≤ u_hi + η := by
      have hm : z₀ 0 ≤ u_hi := le_max_right 0 (z₀ 0)
      linarith
    have h0_ge : u_lo - η ≤ 0 := by
      have hm : u_lo ≤ 0 := min_le_left 0 (z₀ 0)
      linarith
    have h0_le : 0 ≤ u_hi + η := by
      have hm : 0 ≤ u_hi := le_max_left 0 (z₀ 0)
      linarith
    constructor <;> nlinarith [ht.1, ht.2, hz0_ge, hz0_le, h0_ge, h0_le]
  · simp only [mkVec4_one, Set.mem_Icc]
    have h1 := abs_le.mp (hz_coord 1)
    exact ⟨by linarith, by linarith⟩
  · simp only [mkVec4_two, mkVec4_three]
    have h2 : |z 2 - z₀ 2| ≤ η := hz_coord 2
    have h3 : |z 3 - z₀ 3| ≤ η := hz_coord 3
    have hr2 : r₂₃ ^ 2 = (z₀ 2) ^ 2 + (z₀ 3) ^ 2 := Real.sq_sqrt (by positivity)
    set dx := z 2 - z₀ 2
    set dy := z 3 - z₀ 3
    have hz2 : z 2 = z₀ 2 + dx := by ring
    have hz3 : z 3 = z₀ 3 + dy := by ring
    rw [hz2, hz3]
    have hcs : z₀ 2 * dx + z₀ 3 * dy ≤ r₂₃ * (2 * η) := by
      have h1 : z₀ 2 * dx + z₀ 3 * dy ≤ |z₀ 2| * |dx| + |z₀ 3| * |dy| := by
        linarith [le_abs_self (z₀ 2 * dx), le_abs_self (z₀ 3 * dy),
          abs_mul (z₀ 2) dx, abs_mul (z₀ 3) dy]
      have h2a : |z₀ 2| ≤ r₂₃ := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by dsimp [r₂₃]; linarith [sq_nonneg (z₀ 3)])
      have h3a : |z₀ 3| ≤ r₂₃ := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by dsimp [r₂₃]; linarith [sq_nonneg (z₀ 2)])
      nlinarith [Real.sqrt_nonneg ((z₀ 2) ^ 2 + (z₀ 3) ^ 2), abs_nonneg dx, abs_nonneg dy,
        h2, h3, h2a, h3a]
    have hdx2 : dx ^ 2 + dy ^ 2 ≤ (2 * η) ^ 2 := by
      have hd1 : dx ^ 2 ≤ η ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hη_pos])
      have hd2 : dy ^ 2 ≤ η ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hη_pos])
      linarith [sq_nonneg η]
    nlinarith [hr2, hcs, hdx2]

/-- Lifts `f : Vec4 → F` continuous on `slabCylH4 ε_u v_lo v_hi` to
`Vec4 → (UnitInterval01 →ᵇ F)` along `t ↦ uRayToZ4 t z`. -/
def uRayMapI01 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ε_u v_lo v_hi : ℝ) (hε_u : 0 < ε_u)
    (f : Vec4 → F) (hf : ContinuousOn f (slabCylH4 ε_u v_lo v_hi)) (z : Vec4) :
    UnitInterval01 →ᵇ F := by
  classical
  exact if hz : z ∈ slabCylH4 ε_u v_lo v_hi then
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t : UnitInterval01 => f (uRayToZ4 (t : ℝ) z),
       hf.comp_continuous
         (continuous_const.add (continuous_subtype_val.smul continuous_const))
         (fun t => uRayToZ4_mem_slabCylH4 hε_u t.2 hz)⟩
  else 0

lemma uRayMapI01_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε_u v_lo v_hi : ℝ} (hε_u : 0 < ε_u)
    {f : Vec4 → F} (hf : ContinuousOn f (slabCylH4 ε_u v_lo v_hi))
    {z : Vec4} (hz : z ∈ slabCylH4 ε_u v_lo v_hi) (t : UnitInterval01) :
    uRayMapI01 ε_u v_lo v_hi hε_u f hf z t = f (uRayToZ4 (t : ℝ) z) := by
  simp only [uRayMapI01, hz, ↓reduceDIte]; rfl

private def uRayDerivInnerI01 (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : UnitInterval01 →ᵇ (Vec4 →L[ℝ] F)) : Vec4 →L[ℝ] (UnitInterval01 →ᵇ F) :=
  LinearMap.mkContinuous
    { toFun := fun dz =>
        BoundedContinuousFunction.mkOfCompact
          ⟨fun t : UnitInterval01 =>
            (t : ℝ) • A t (projCoord0CLM4 dz) + A t (projH4CLM dz),
           (continuous_subtype_val.smul (A.continuous.clm_apply continuous_const)).add
             (A.continuous.clm_apply continuous_const)⟩
      map_add' := fun d₁ d₂ => by
        refine BoundedContinuousFunction.ext fun t => ?_
        change (t : ℝ) • A t (projCoord0CLM4 (d₁ + d₂)) + A t (projH4CLM (d₁ + d₂)) =
          ((t : ℝ) • A t (projCoord0CLM4 d₁) + A t (projH4CLM d₁)) +
          ((t : ℝ) • A t (projCoord0CLM4 d₂) + A t (projH4CLM d₂))
        simp only [map_add, smul_add]; abel
      map_smul' := fun c dz => by
        refine BoundedContinuousFunction.ext fun t => ?_
        change (t : ℝ) • A t (projCoord0CLM4 (c • dz)) + A t (projH4CLM (c • dz)) =
          c • ((t : ℝ) • A t (projCoord0CLM4 dz) + A t (projH4CLM dz))
        simp only [map_smul, smul_add, smul_comm (t : ℝ) c] }
    ((‖projCoord0CLM4‖ + ‖projH4CLM‖) * ‖A‖)
    (fun dz => by
      have hnn : 0 ≤ (‖projCoord0CLM4‖ + ‖projH4CLM‖) * ‖A‖ * ‖dz‖ :=
        mul_nonneg (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg A))
          (norm_nonneg dz)
      refine (BoundedContinuousFunction.norm_le hnn).mpr fun t => ?_
      change ‖(t : ℝ) • A t (projCoord0CLM4 dz) + A t (projH4CLM dz)‖ ≤ _
      have ht1 : |(t : ℝ)| ≤ 1 := by rw [abs_of_nonneg t.2.1]; exact t.2.2
      have h1 : ‖(t : ℝ) • A t (projCoord0CLM4 dz)‖ ≤ ‖A‖ * (‖projCoord0CLM4‖ * ‖dz‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |(t : ℝ)| * ‖A t (projCoord0CLM4 dz)‖
            ≤ 1 * (‖A t‖ * ‖projCoord0CLM4 dz‖) :=
              mul_le_mul ht1 ((A t).le_opNorm _) (norm_nonneg _) zero_le_one
          _ ≤ 1 * (‖A‖ * (‖projCoord0CLM4‖ * ‖dz‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (BoundedContinuousFunction.norm_coe_le_norm A t)
                  (projCoord0CLM4.le_opNorm dz) (norm_nonneg _) (norm_nonneg A)) zero_le_one
          _ = ‖A‖ * (‖projCoord0CLM4‖ * ‖dz‖) := one_mul _
      have h2 : ‖A t (projH4CLM dz)‖ ≤ ‖A‖ * (‖projH4CLM‖ * ‖dz‖) :=
        le_trans ((A t).le_opNorm _)
          (mul_le_mul (BoundedContinuousFunction.norm_coe_le_norm A t)
            (projH4CLM.le_opNorm dz) (norm_nonneg _) (norm_nonneg A))
      calc ‖(t : ℝ) • A t (projCoord0CLM4 dz) + A t (projH4CLM dz)‖
          ≤ ‖(t : ℝ) • A t (projCoord0CLM4 dz)‖ + ‖A t (projH4CLM dz)‖ := norm_add_le _ _
        _ ≤ ‖A‖ * (‖projCoord0CLM4‖ * ‖dz‖) + ‖A‖ * (‖projH4CLM‖ * ‖dz‖) := add_le_add h1 h2
        _ = (‖projCoord0CLM4‖ + ‖projH4CLM‖) * ‖A‖ * ‖dz‖ := by ring)

private def uRayDerivAssembleI01 (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (UnitInterval01 →ᵇ (Vec4 →L[ℝ] F)) →L[ℝ] (Vec4 →L[ℝ] (UnitInterval01 →ᵇ F)) :=
  LinearMap.mkContinuous
    { toFun := uRayDerivInnerI01 F
      map_add' := fun A₁ A₂ => by
        ext dz : 1
        refine BoundedContinuousFunction.ext fun t => ?_
        change (t : ℝ) • (A₁ + A₂) t (projCoord0CLM4 dz) + (A₁ + A₂) t (projH4CLM dz) =
          ((t : ℝ) • A₁ t (projCoord0CLM4 dz) + A₁ t (projH4CLM dz)) +
          ((t : ℝ) • A₂ t (projCoord0CLM4 dz) + A₂ t (projH4CLM dz))
        simp only [BoundedContinuousFunction.add_apply, _root_.add_apply, smul_add]
        abel
      map_smul' := fun c A => by
        ext dz : 1
        refine BoundedContinuousFunction.ext fun t => ?_
        change (t : ℝ) • (c • A) t (projCoord0CLM4 dz) + (c • A) t (projH4CLM dz) =
          c • ((t : ℝ) • A t (projCoord0CLM4 dz) + A t (projH4CLM dz))
        simp only [BoundedContinuousFunction.smul_apply, _root_.smul_apply,
          smul_add, smul_comm (t : ℝ) c] }
    (‖projCoord0CLM4‖ + ‖projH4CLM‖)
    (fun A => by
      have hc_nn : 0 ≤ ‖projCoord0CLM4‖ + ‖projH4CLM‖ :=
        add_nonneg (norm_nonneg _) (norm_nonneg _)
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      unfold uRayDerivInnerI01
      exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hc_nn (norm_nonneg A)) _)

private lemma continuousOn_uRayMapI01 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε_u v_lo v_hi : ℝ} (hε_u : 0 < ε_u)
    {f : Vec4 → F} (hf : ContinuousOn f (slabCylH4 ε_u v_lo v_hi)) :
    ContinuousOn (uRayMapI01 ε_u v_lo v_hi hε_u f hf) (slabCylH4 ε_u v_lo v_hi) := by
  intro z₀ hz₀
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro c hc_pos
  obtain ⟨η₀, K, hη₀_pos, hcb_sub, hK_cpt, _, hK_sub, hK_ray⟩ :=
    exists_compact_convex_uRay_box hε_u hz₀
  have huc : UniformContinuousOn f K :=
    hK_cpt.uniformContinuousOn_of_continuous (hf.mono hK_sub)
  obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (c / 2) (half_pos hc_pos)
  refine ⟨min η₀ η, lt_min hη₀_pos hη_pos, fun z hz_dist => ?_⟩
  have hz_cb : z ∈ Metric.closedBall z₀ η₀ :=
    Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hz_dist (min_le_left _ _)))
  have hz_sl : z ∈ slabCylH4 ε_u v_lo v_hi := hcb_sub hz_cb
  have hz₀_cb : z₀ ∈ Metric.closedBall z₀ η₀ := Metric.mem_closedBall_self hη₀_pos.le
  rw [dist_eq_norm]
  refine lt_of_le_of_lt
    ((BoundedContinuousFunction.norm_le (half_pos hc_pos).le).mpr fun t => ?_)
    (half_lt_self hc_pos)
  rw [BoundedContinuousFunction.sub_apply, uRayMapI01_apply hε_u hf hz_sl t,
    uRayMapI01_apply hε_u hf hz₀ t, ← dist_eq_norm]
  apply le_of_lt
  apply hη_uc _ (hK_ray z hz_cb (t : ℝ) t.2) _ (hK_ray z₀ hz₀_cb (t : ℝ) t.2)
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (norm_uRayToZ4_diff_le t.2 z z₀)
    (lt_of_lt_of_le (by rwa [← dist_eq_norm]) (min_le_right _ _))

private lemma hasFDerivAt_uRayMapI01 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε_u v_lo v_hi : ℝ} (hε_u : 0 < ε_u)
    {f : Vec4 → F} (hf : ContDiffOn ℝ 1 f (slabCylH4 ε_u v_lo v_hi))
    {z₀ : Vec4} (hz₀ : z₀ ∈ slabCylH4 ε_u v_lo v_hi) :
    let hdf_cont : ContinuousOn (fderiv ℝ f) (slabCylH4 ε_u v_lo v_hi) :=
      (hf.fderiv_of_isOpen (isOpen_slabCylH4 ε_u v_lo v_hi) (m := 0) (by norm_num)).continuousOn
    HasFDerivAt (uRayMapI01 ε_u v_lo v_hi hε_u f hf.continuousOn)
      (uRayDerivAssembleI01 F (uRayMapI01 ε_u v_lo v_hi hε_u (fderiv ℝ f) hdf_cont z₀)) z₀ := by
  intro hdf_cont
  have hopen := isOpen_slabCylH4 ε_u v_lo v_hi
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc_pos
  obtain ⟨η₀, K, hη₀_pos, hcb_sub, hK_cpt, hK_conv, hK_sub, hK_ray⟩ :=
    exists_compact_convex_uRay_box hε_u hz₀
  have huc : UniformContinuousOn (fderiv ℝ f) K :=
    hK_cpt.uniformContinuousOn_of_continuous (hdf_cont.mono hK_sub)
  obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc c hc_pos
  have hf_diff : ∀ w ∈ K, DifferentiableAt ℝ f w := fun w hw =>
    (hf.contDiffAt (hopen.mem_nhds (hK_sub hw))).differentiableAt one_ne_zero
  filter_upwards [Metric.ball_mem_nhds (0 : Vec4) (lt_min hη₀_pos hη_pos)] with dz hdz
  have hdz_lt : ‖dz‖ < min η₀ η := by simpa using hdz
  have hz_cb : z₀ + dz ∈ Metric.closedBall z₀ η₀ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact le_of_lt (lt_of_lt_of_le hdz_lt (min_le_left _ _))
  have hz_sl : z₀ + dz ∈ slabCylH4 ε_u v_lo v_hi := hcb_sub hz_cb
  have hz₀_cb : z₀ ∈ Metric.closedBall z₀ η₀ := Metric.mem_closedBall_self hη₀_pos.le
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hc_pos.le (norm_nonneg dz))).mpr fun t => ?_
  let x := uRayToZ4 (t : ℝ) z₀
  let y := uRayToZ4 (t : ℝ) (z₀ + dz)
  have hx_K : x ∈ K := hK_ray z₀ hz₀_cb (t : ℝ) t.2
  have hy_K : y ∈ K := hK_ray (z₀ + dz) hz_cb (t : ℝ) t.2
  have hyx_eq : y - x = (t : ℝ) • projCoord0CLM4 dz + projH4CLM dz := by
    dsimp [x, y, uRayToZ4]
    simp only [map_add, smul_add]
    abel
  have hyx_norm : ‖y - x‖ ≤ ‖dz‖ := by simpa [x, y] using norm_uRayToZ4_diff_le t.2 (z₀ + dz) z₀
  let g_lin : Vec4 → F := fun w => f w - fderiv ℝ f x w
  have hg_diff : ∀ w ∈ segment ℝ x y, DifferentiableAt ℝ g_lin w := fun w hw =>
    (hf_diff w (hK_conv.segment_subset hx_K hy_K hw)).sub (fderiv ℝ f x).differentiableAt
  have hg_fd : ∀ w ∈ segment ℝ x y, ‖fderiv ℝ g_lin w‖ ≤ c := by
    intro w hw
    have hw_K : w ∈ K := hK_conv.segment_subset hx_K hy_K hw
    have hfd : fderiv ℝ g_lin w = fderiv ℝ f w - fderiv ℝ f x :=
      ((hf_diff w hw_K).hasFDerivAt.sub (fderiv ℝ f x).hasFDerivAt).fderiv
    rw [hfd, ← dist_eq_norm]
    have hwx_le : ‖w - x‖ ≤ ‖y - x‖ := by
      rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
      have hrw : a • x + b • y - x = b • (y - x) := by
        calc a • x + b • y - x = (a + b - 1) • x + b • (y - x) := by module
          _ = b • (y - x) := by rw [hab, sub_self, zero_smul, zero_add]
      rw [hrw, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    apply le_of_lt
    apply hη_uc w hw_K x hx_K
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (le_trans hwx_le hyx_norm) (lt_of_lt_of_le hdz_lt (min_le_right _ _))
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hg_diff hg_fd
    (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hval : ((uRayMapI01 ε_u v_lo v_hi hε_u f hf.continuousOn (z₀ + dz) -
      uRayMapI01 ε_u v_lo v_hi hε_u f hf.continuousOn z₀ -
      (uRayDerivAssembleI01 F (uRayMapI01 ε_u v_lo v_hi hε_u (fderiv ℝ f) hdf_cont z₀)) dz) t) =
      g_lin y - g_lin x := by
    simp only [BoundedContinuousFunction.sub_apply,
      uRayMapI01_apply hε_u hf.continuousOn hz_sl t,
      uRayMapI01_apply hε_u hf.continuousOn hz₀ t]
    have hass : ((uRayDerivAssembleI01 F
        (uRayMapI01 ε_u v_lo v_hi hε_u (fderiv ℝ f) hdf_cont z₀)) dz) t =
        (t : ℝ) • (fderiv ℝ f x) (projCoord0CLM4 dz) + (fderiv ℝ f x) (projH4CLM dz) := by
      change (t : ℝ) • (uRayMapI01 ε_u v_lo v_hi hε_u (fderiv ℝ f) hdf_cont z₀ t)
            (projCoord0CLM4 dz) +
          (uRayMapI01 ε_u v_lo v_hi hε_u (fderiv ℝ f) hdf_cont z₀ t) (projH4CLM dz) = _
      rw [uRayMapI01_apply hε_u hdf_cont hz₀ t]
    rw [hass]
    dsimp [g_lin, x, y]
    have hlin : fderiv ℝ f x (y - x) =
        (t : ℝ) • (fderiv ℝ f x) (projCoord0CLM4 dz) + (fderiv ℝ f x) (projH4CLM dz) := by
      rw [hyx_eq, map_add, map_smul]
    calc f y - f x -
          ((t : ℝ) • (fderiv ℝ f x) (projCoord0CLM4 dz) + (fderiv ℝ f x) (projH4CLM dz))
        = f y - f x - fderiv ℝ f x (y - x) := by rw [hlin]
      _ = (f y - fderiv ℝ f x y) - (f x - fderiv ℝ f x x) := by rw [map_sub]; abel
  rw [hval]
  calc ‖g_lin y - g_lin x‖
      ≤ c * ‖y - x‖ := hmvt
    _ ≤ c * ‖dz‖ := mul_le_mul_of_nonneg_left hyx_norm hc_pos.le

/-- Zero-loss `C^r` smoothness of `uRayMapI01` on `slabCylH4 ε_u v_lo v_hi`. -/
theorem contDiffOn_uRayMapI01 (r : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {ε_u v_lo v_hi : ℝ} (hε_u : 0 < ε_u)
      {f : Vec4 → F} (hf : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) f (slabCylH4 ε_u v_lo v_hi)),
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
        (uRayMapI01 ε_u v_lo v_hi hε_u f hf.continuousOn) (slabCylH4 ε_u v_lo v_hi) := by
  induction r with
  | zero =>
      intro F _ _ ε_u v_lo v_hi hε_u f hf
      simpa using continuousOn_uRayMapI01 hε_u hf.continuousOn
  | succ m ih =>
      intro F _ _ ε_u v_lo v_hi hε_u f hf
      have hopen := isOpen_slabCylH4 ε_u v_lo v_hi
      have hf1 : ContDiffOn ℝ 1 f (slabCylH4 ε_u v_lo v_hi) :=
        hf.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.succ_pos m)))
      have hdf_cd : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (fderiv ℝ f)
          (slabCylH4 ε_u v_lo v_hi) :=
        hf.fderiv_of_isOpen hopen (by norm_cast)
      have hcast : (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((m : ℕ∞) : WithTop ℕ∞) + 1 := by
        norm_cast
      let hf_cont : ContinuousOn f (slabCylH4 ε_u v_lo v_hi) := hf1.continuousOn
      change ContDiffOn ℝ (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞)
        (uRayMapI01 ε_u v_lo v_hi hε_u f hf_cont) (slabCylH4 ε_u v_lo v_hi)
      rw [hcast, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
      refine ⟨fun z hz => (hasFDerivAt_uRayMapI01 hε_u hf1 hz).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      have hcd_comp : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
          ((uRayDerivAssembleI01 F) ∘
            uRayMapI01 ε_u v_lo v_hi hε_u (fderiv ℝ f) hdf_cd.continuousOn)
          (slabCylH4 ε_u v_lo v_hi) :=
        (uRayDerivAssembleI01 F).contDiff.comp_contDiffOn (ih hε_u hdf_cd)
      exact hcd_comp.congr fun z hz => (hasFDerivAt_uRayMapI01 hε_u hf1 hz).fderiv

/-- Single-step 1D `u`-Hadamard division on `slabCylH4 ε_u v_lo v_hi`:
if `G` is `C^{s + 1}` on `slabCylH4 ε_u v_lo v_hi` and vanishes on `{w 0 = 0}`, then
`G w = (w 0) * Q w` for a `C^s` quotient `Q` satisfying `Q w = pderiv4 0 G w` on `{w 0 = 0}`. -/
lemma hadamard_coord0_step_on_slab {s : ℕ} {ε_u v_lo v_hi : ℝ} (hε_u : 0 < ε_u)
    {G : Vec4 → ℝ}
    (hG : ContDiffOn ℝ (((s + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) G (slabCylH4 ε_u v_lo v_hi))
    (hG0 : ∀ w ∈ slabCylH4 ε_u v_lo v_hi, w 0 = 0 → G w = 0) :
    ∃ Q : Vec4 → ℝ,
      ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) Q (slabCylH4 ε_u v_lo v_hi) ∧
      (∀ w ∈ slabCylH4 ε_u v_lo v_hi, G w = (w 0) * Q w) ∧
      (∀ w ∈ slabCylH4 ε_u v_lo v_hi, w 0 = 0 → Q w = pderiv4 0 G w) := by
  let Ω := slabCylH4 ε_u v_lo v_hi
  have hopen : IsOpen Ω := isOpen_slabCylH4 ε_u v_lo v_hi
  have hpG : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (pderiv4 0 G) Ω :=
    contDiffOn_pderiv4_of_open s 0 hopen hG
  let int01 : (UnitInterval01 →ᵇ ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun u => ∫ t in (0 : ℝ)..1, u (projIcc (0 : ℝ) 1 zero_le_one t)
        map_add' := fun u₁ u₂ => by
          have hc₁ : Continuous (fun t : ℝ => u₁ (projIcc (0 : ℝ) 1 zero_le_one t)) :=
            u₁.continuous.comp continuous_projIcc
          have hc₂ : Continuous (fun t : ℝ => u₂ (projIcc (0 : ℝ) 1 zero_le_one t)) :=
            u₂.continuous.comp continuous_projIcc
          exact intervalIntegral.integral_add (hc₁.intervalIntegrable 0 1)
            (hc₂.intervalIntegrable 0 1)
        map_smul' := fun c u => by simp [intervalIntegral.integral_smul] }
      1
      (fun u => by
        rw [one_mul]
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := ‖u‖) (f := fun t => u (projIcc (0 : ℝ) 1 zero_le_one t))
          (fun t _ => BoundedContinuousFunction.norm_coe_le_norm u _)
        simpa using h)
  let Q : Vec4 → ℝ := fun w => int01 (uRayMapI01 ε_u v_lo v_hi hε_u (pderiv4 0 G) hpG.continuousOn w)
  have hQ_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) Q Ω :=
    int01.contDiff.comp_contDiffOn (contDiffOn_uRayMapI01 s hε_u hpG)
  refine ⟨Q, hQ_cd, fun w hw => ?_, fun w hw hw0 => ?_⟩
  · have hQ_val : Q w = ∫ t in (0 : ℝ)..1, pderiv4 0 G (uRayToZ4 t w) := by
      change (∫ t in (0 : ℝ)..1,
          uRayMapI01 ε_u v_lo v_hi hε_u (pderiv4 0 G) hpG.continuousOn w
            (projIcc (0 : ℝ) 1 zero_le_one t)) = _
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [uRayMapI01_apply hε_u hpG.continuousOn hw,
        congr_arg Subtype.val (projIcc_of_mem zero_le_one ht)]
    rw [hQ_val]
    let γ : ℝ → ℝ := fun t => G (uRayToZ4 t w)
    have h1_le : (1 : WithTop ℕ∞) ≤ (((s + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
      norm_cast; omega
    have hG1 : ContDiffOn ℝ 1 G Ω := hG.of_le h1_le
    have hγ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt γ ((w 0) * pderiv4 0 G (uRayToZ4 t w)) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hrt : uRayToZ4 t w ∈ Ω := uRayToZ4_mem_slabCylH4 hε_u ht hw
      have hdG : DifferentiableAt ℝ G (uRayToZ4 t w) :=
        (hG1.contDiffAt (hopen.mem_nhds hrt)).differentiableAt one_ne_zero
      have hline : HasDerivAt (fun τ : ℝ => uRayToZ4 τ w) ((w 0) • basisVec4 0) t := by
        have hfn : (fun τ : ℝ => uRayToZ4 τ w) =
            fun τ : ℝ => projH4 w + (τ * w 0) • basisVec4 0 := by
          ext τ i; fin_cases i <;> simp [uRayToZ4_eq_mkVec4, projH4_eq_mkVec4, basisVec4_apply]
        rw [hfn]
        simpa using ((hasDerivAt_id t).mul_const (w 0)).smul_const (basisVec4 0) |>.const_add
          (projH4 w)
      have hcomp : HasDerivAt γ ((fderiv ℝ G (uRayToZ4 t w)) ((w 0) • basisVec4 0)) t :=
        hdG.hasFDerivAt.comp_hasDerivAt t hline
      exact hcomp.congr_deriv (by simp [pderiv4, map_smul, smul_eq_mul])
    have hcont_ig : ContinuousOn (fun t : ℝ => (w 0) * pderiv4 0 G (uRayToZ4 t w))
        (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      refine continuousOn_const.mul (hpG.continuousOn.comp ?_ fun t ht =>
        uRayToZ4_mem_slabCylH4 hε_u ht hw)
      exact continuous_const.add (continuous_id.smul continuous_const) |>.continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv
      hcont_ig.intervalIntegrable
    have hγ1 : γ 1 = G w := by
      dsimp [γ]; congr 1; ext i; fin_cases i <;> simp [uRayToZ4_eq_mkVec4]
    have hγ0 : γ 0 = 0 := by
      dsimp [γ]
      have h0eq : uRayToZ4 0 w = projH4 w := by
        ext i; fin_cases i <;> simp [uRayToZ4_eq_mkVec4, projH4_eq_mkVec4]
      rw [h0eq]
      exact hG0 (projH4 w) (projH4_mem_slabCylH4 hε_u hw) (projH4_zero w)
    rw [hγ1, hγ0, sub_zero, intervalIntegral.integral_const_mul] at hftc
    exact hftc.symm
  · change (∫ t in (0 : ℝ)..1,
        uRayMapI01 ε_u v_lo v_hi hε_u (pderiv4 0 G) hpG.continuousOn w
          (projIcc (0 : ℝ) 1 zero_le_one t)) = pderiv4 0 G w
    have hcongr : (∫ t in (0 : ℝ)..1,
          uRayMapI01 ε_u v_lo v_hi hε_u (pderiv4 0 G) hpG.continuousOn w
            (projIcc (0 : ℝ) 1 zero_le_one t)) =
        ∫ _ in (0 : ℝ)..1, pderiv4 0 G w := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [uRayMapI01_apply hε_u hpG.continuousOn hw]
      have hrt : uRayToZ4 (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) w = w := by
        ext i; fin_cases i <;> simp [uRayToZ4_eq_mkVec4, hw0]
      rw [hrt]
    rw [hcongr, intervalIntegral.integral_const]
    simp

private lemma pderiv4_coord0_pow_step' (m : ℕ) {Ω : Set Vec4} (hΩ : IsOpen Ω)
    {Rem : Vec4 → ℝ} (hRem : ContDiffOn ℝ (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) Rem Ω)
    {F : Vec4 → ℝ} (hF : ∀ w ∈ Ω, F w = (w 0) ^ (m + 1) * Rem w) (μ : Fin 4) :
    ∃ G : Vec4 → ℝ,
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) G Ω ∧
      (∀ w ∈ Ω, pderiv4 μ F w = (w 0) ^ m * G w) ∧
      (μ = 0 → ∀ w ∈ Ω, w 0 = 0 → G w = (m + 1 : ℝ) * Rem w) := by
  let G : Vec4 → ℝ := fun w =>
    (if μ = 0 then ((m + 1 : ℝ) * Rem w) else 0) + w 0 * pderiv4 μ Rem w
  have hp : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (pderiv4 μ Rem) Ω :=
    contDiffOn_pderiv4_of_open m μ hΩ hRem
  have h1 : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
      (fun w : Vec4 => if μ = 0 then ((m + 1 : ℝ) * Rem w) else 0) Ω := by
    by_cases hμ : μ = 0
    · simp only [hμ, ↓reduceIte]
      exact contDiffOn_const.mul
        (hRem.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.le_succ m))))
    · simp only [hμ, ↓reduceIte]; exact contDiffOn_const
  have hG_cd : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) G Ω :=
    h1.add ((contDiff_coord4 0).contDiffOn.mul hp)
  refine ⟨G, hG_cd, fun w hw => ?_, fun hμ w _ hw0 => by simp [G, hμ, hw0]⟩
  have hev : F =ᶠ[𝓝 w] fun u : Vec4 => (u 0) ^ (m + 1) * Rem u := by
    filter_upwards [hΩ.mem_nhds hw] with u hu using hF u hu
  rw [pderiv4_eq_of_eventuallyEq hev μ]
  have hd_pow : DifferentiableAt ℝ (fun u : Vec4 => (u 0) ^ (m + 1)) w :=
    (differentiableAt_coord4 0 w).pow (m + 1)
  have hd_rem : DifferentiableAt ℝ Rem w :=
    (hRem.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
  have hp0 : pderiv4 μ (fun u : Vec4 => (u 0) ^ (m + 1)) w =
      if μ = 0 then ((m + 1 : ℝ) * (w 0) ^ m) else 0 := by
    refine pderiv4_eq_of_hasDerivAt hd_pow ?_
    have hsh : (fun t : ℝ => ((w + t • basisVec4 μ) 0) ^ (m + 1)) =
        fun t : ℝ => (w 0 + t * (if μ = 0 then 1 else 0)) ^ (m + 1) := by
      ext t; fin_cases μ <;> simp [basisVec4_apply]
    rw [hsh]
    split_ifs with hμ
    · have hlin : HasDerivAt (fun t : ℝ => w 0 + t * 1) 1 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (1 : ℝ)).const_add (w 0)).congr_deriv (by ring)
      exact (hlin.pow (m + 1)).congr_deriv (by push_cast; ring)
    · simp only [mul_zero, add_zero]
      exact hasDerivAt_const (0 : ℝ) ((w 0) ^ (m + 1))
  rw [pderiv4_mul hd_pow hd_rem μ, hp0]
  dsimp only [G]
  split_ifs <;> ring

/-- Three-step 1D `u³`-Hadamard division on `slabCylH4 ε_u v_lo v_hi` (`r ≥ 3`):
if `F` is `C^{r + 3}` on `slabCylH4 ε_u v_lo v_hi` and `F`, `pderiv4 0 F`, `pderiv4 0 (pderiv4 0 F)`
vanish on `{w 0 = 0}`, then `F w = (w 0) ^ 3 * Rem w` for a `C^r` quotient `Rem` satisfying
`6 * Rem w = pderiv4 0 (pderiv4 0 (pderiv4 0 F)) w` on `{w 0 = 0}`. -/
theorem hadamard_coord0_cube_on_slab {r : ℕ} (hr : 3 ≤ r) {ε_u v_lo v_hi : ℝ} (hε_u : 0 < ε_u)
    {F : Vec4 → ℝ}
    (hF : ContDiffOn ℝ (((r + 3 : ℕ) : ℕ∞) : WithTop ℕ∞) F (slabCylH4 ε_u v_lo v_hi))
    (hF0 : ∀ w ∈ slabCylH4 ε_u v_lo v_hi, w 0 = 0 → F w = 0)
    (hF1 : ∀ w ∈ slabCylH4 ε_u v_lo v_hi, w 0 = 0 → pderiv4 0 F w = 0)
    (hF2 : ∀ w ∈ slabCylH4 ε_u v_lo v_hi, w 0 = 0 → pderiv4 0 (pderiv4 0 F) w = 0) :
    ∃ Rem : Vec4 → ℝ,
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) Rem (slabCylH4 ε_u v_lo v_hi) ∧
      (∀ w ∈ slabCylH4 ε_u v_lo v_hi, F w = (w 0) ^ 3 * Rem w) ∧
      (∀ w ∈ slabCylH4 ε_u v_lo v_hi, w 0 = 0 →
        6 * Rem w = pderiv4 0 (pderiv4 0 (pderiv4 0 F)) w) := by
  let Ω := slabCylH4 ε_u v_lo v_hi
  have hopen : IsOpen Ω := isOpen_slabCylH4 ε_u v_lo v_hi
  obtain ⟨Q₁, hQ₁_cd, hQ₁_eq, hQ₁_0⟩ :=
    hadamard_coord0_step_on_slab (s := r + 2) hε_u hF hF0
  have hQ₁_zero : ∀ w ∈ Ω, w 0 = 0 → Q₁ w = 0 := fun w hw hw0 =>
    (hQ₁_0 w hw hw0).trans (hF1 w hw hw0)
  obtain ⟨Q₂, hQ₂_cd, hQ₂_eq, _⟩ :=
    hadamard_coord0_step_on_slab (s := r + 1) hε_u hQ₁_cd hQ₁_zero
  have hF_sq : ∀ w ∈ Ω, F w = (w 0) ^ 2 * Q₂ w := fun w hw => by
    rw [hQ₁_eq w hw, hQ₂_eq w hw]; ring
  have hQ₂_2 : ContDiffOn ℝ (((1 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) Q₂ Ω :=
    hQ₂_cd.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega)))
  have hQ₂_zero : ∀ w ∈ Ω, w 0 = 0 → Q₂ w = 0 := by
    intro w hw hw0
    obtain ⟨G1, hG1_cd, hG1, hG1_0⟩ := pderiv4_coord0_pow_step' 1 hopen hQ₂_2 hF_sq 0
    obtain ⟨G2, _, hG2, hG2_0⟩ := pderiv4_coord0_pow_step' 0 hopen hG1_cd hG1 0
    have hv := hG2 w hw
    rw [pow_zero, one_mul, hG2_0 rfl w hw hw0, hG1_0 rfl w hw hw0, hF2 w hw hw0] at hv
    push_cast at hv
    linarith
  obtain ⟨Rem, hRem_cd, hRem_eq, _⟩ :=
    hadamard_coord0_step_on_slab (s := r) hε_u hQ₂_cd hQ₂_zero
  have hF_cube : ∀ w ∈ Ω, F w = (w 0) ^ 3 * Rem w := fun w hw => by
    rw [hF_sq w hw, hRem_eq w hw]; ring
  refine ⟨Rem, hRem_cd, hF_cube, fun w hw hw0 => ?_⟩
  have hRem_3 : ContDiffOn ℝ (((2 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) Rem Ω :=
    hRem_cd.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hr))
  obtain ⟨G1, hG1_cd, hG1, hG1_0⟩ := pderiv4_coord0_pow_step' 2 hopen hRem_3 hF_cube 0
  obtain ⟨G2, hG2_cd, hG2, hG2_0⟩ := pderiv4_coord0_pow_step' 1 hopen hG1_cd hG1 0
  obtain ⟨G3, _, hG3, hG3_0⟩ := pderiv4_coord0_pow_step' 0 hopen hG2_cd hG2 0
  have hv := hG3 w hw
  rw [pow_zero, one_mul, hG3_0 rfl w hw hw0, hG2_0 rfl w hw hw0, hG1_0 rfl w hw hw0] at hv
  push_cast at hv
  linarith

/-- Pointwise `MetricJet2EqAt4` + third longitudinal `u`-derivative formula when
`h₁ w p q - h₂ w p q = (w 0) ^ 3 * Rem p q w` on an open neighborhood `Ω` of `z` (`z 0 = 0`). -/
lemma metricJet2EqAt4_and_pderiv3_of_sub_coord0_pow3 {h₁ h₂ : Sym2Field4}
    {Rem : Fin 4 → Fin 4 → Vec4 → ℝ} {Ω : Set Vec4}
    (hΩ : IsOpen Ω)
    (hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₁ w p q) Ω)
    (hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₂ w p q) Ω)
    (hRem : ∀ p q : Fin 4, ContDiffOn ℝ 3 (Rem p q) Ω)
    (hsub : ∀ p q : Fin 4, ∀ w ∈ Ω, h₁ w p q - h₂ w p q = (w 0) ^ 3 * Rem p q w) :
    (∀ z ∈ Ω, z 0 = 0 → MetricJet2EqAt4 h₁ h₂ z) ∧
    (∀ z ∈ Ω, z 0 = 0 → ∀ p q : Fin 4,
      pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => h₁ w p q))) z -
        pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => h₂ w p q))) z = 6 * Rem p q z) := by
  have hRem' : ∀ p q : Fin 4, ContDiffOn ℝ (((2 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) (Rem p q) Ω :=
    fun p q => hRem p q
  have hjet2 : ∀ z ∈ Ω, z 0 = 0 → MetricJet2EqAt4 h₁ h₂ z := by
    intro z hz hz0
    refine ⟨?_, ?_, ?_⟩
    · ext p q
      have h := hsub p q z hz; rw [hz0] at h; linarith
    · intro c p q
      obtain ⟨G1, _, hG1, _⟩ := pderiv4_coord0_pow_step' 2 hΩ (hRem' p q) (hsub p q) c
      have hd1 : DifferentiableAt ℝ (fun w => h₁ w p q) z :=
        ((hc₁ p q).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
      have hd2 : DifferentiableAt ℝ (fun w => h₂ w p q) z :=
        ((hc₂ p q).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
      have hv := hG1 z hz
      rw [pderiv4_sub hd1 hd2 c] at hv
      simp [hz0] at hv; linarith
    · intro b c p q
      obtain ⟨G1, hG1_cd, hG1, _⟩ := pderiv4_coord0_pow_step' 2 hΩ (hRem' p q) (hsub p q) c
      obtain ⟨G2, _, hG2, _⟩ := pderiv4_coord0_pow_step' 1 hΩ hG1_cd hG1 b
      have hev : pderiv4 c (fun w => h₁ w p q - h₂ w p q) =ᶠ[𝓝 z]
          fun w => pderiv4 c (fun u => h₁ u p q) w - pderiv4 c (fun u => h₂ u p q) w := by
        filter_upwards [hΩ.mem_nhds hz] with w hw
        exact pderiv4_sub
          (((hc₁ p q).contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by norm_num))
          (((hc₂ p q).contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by norm_num)) c
      have hd1 : DifferentiableAt ℝ (pderiv4 c (fun u => h₁ u p q)) z :=
        (contDiffAt_pderiv4 (n := 1) c ((hc₁ p q).contDiffAt (hΩ.mem_nhds hz))
          (by norm_num)).differentiableAt one_ne_zero
      have hd2 : DifferentiableAt ℝ (pderiv4 c (fun u => h₂ u p q)) z :=
        (contDiffAt_pderiv4 (n := 1) c ((hc₂ p q).contDiffAt (hΩ.mem_nhds hz))
          (by norm_num)).differentiableAt one_ne_zero
      have hv := hG2 z hz
      rw [pderiv4_eq_of_eventuallyEq hev b, pderiv4_sub hd1 hd2 b] at hv
      simp [hz0] at hv; linarith
  refine ⟨hjet2, fun z hz hz0 p q => ?_⟩
  obtain ⟨G1, hG1_cd, hG1, hG1_0⟩ := pderiv4_coord0_pow_step' 2 hΩ (hRem' p q) (hsub p q) 0
  obtain ⟨G2, hG2_cd, hG2, hG2_0⟩ := pderiv4_coord0_pow_step' 1 hΩ hG1_cd hG1 0
  obtain ⟨G3, _, hG3, hG3_0⟩ := pderiv4_coord0_pow_step' 0 hΩ hG2_cd hG2 0
  have hev2 : pderiv4 0 (pderiv4 0 (fun w => h₁ w p q - h₂ w p q)) =ᶠ[𝓝 z]
      fun w => pderiv4 0 (pderiv4 0 (fun u => h₁ u p q)) w -
        pderiv4 0 (pderiv4 0 (fun u => h₂ u p q)) w := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    have hev1 : pderiv4 0 (fun u => h₁ u p q - h₂ u p q) =ᶠ[𝓝 w]
        fun u => pderiv4 0 (fun y => h₁ y p q) u - pderiv4 0 (fun y => h₂ y p q) u := by
      filter_upwards [hΩ.mem_nhds hw] with u hu
      exact pderiv4_sub
        (((hc₁ p q).contDiffAt (hΩ.mem_nhds hu)).differentiableAt (by norm_num))
        (((hc₂ p q).contDiffAt (hΩ.mem_nhds hu)).differentiableAt (by norm_num)) 0
    rw [pderiv4_eq_of_eventuallyEq hev1 0]
    exact pderiv4_sub
      ((contDiffAt_pderiv4 (n := 1) 0 ((hc₁ p q).contDiffAt (hΩ.mem_nhds hw))
        (by norm_num)).differentiableAt one_ne_zero)
      ((contDiffAt_pderiv4 (n := 1) 0 ((hc₂ p q).contDiffAt (hΩ.mem_nhds hw))
        (by norm_num)).differentiableAt one_ne_zero) 0
  have hd1 : DifferentiableAt ℝ (pderiv4 0 (pderiv4 0 (fun u => h₁ u p q))) z :=
    (contDiffAt_pderiv4 (n := 1) 0
      (contDiffAt_pderiv4 (n := 2) 0 ((hc₁ p q).contDiffAt (hΩ.mem_nhds hz)) (by norm_num))
      (by norm_num)).differentiableAt one_ne_zero
  have hd2 : DifferentiableAt ℝ (pderiv4 0 (pderiv4 0 (fun u => h₂ u p q))) z :=
    (contDiffAt_pderiv4 (n := 1) 0
      (contDiffAt_pderiv4 (n := 2) 0 ((hc₂ p q).contDiffAt (hΩ.mem_nhds hz)) (by norm_num))
      (by norm_num)).differentiableAt one_ne_zero
  have hv := hG3 z hz
  rw [pderiv4_eq_of_eventuallyEq hev2 0, pderiv4_sub hd1 hd2 0, pow_zero, one_mul,
    hG3_0 rfl z hz hz0, hG2_0 rfl z hz hz0, hG1_0 rfl z hz hz0] at hv
  push_cast at hv
  linarith

/-- **Cubic Collar Two-Jet Matching Theorem (`O(u³)` + Longitudinal `Rem 1 1|_{u = 0} = 0`)**:
Upgrades `twoJet_collar_match_of_vacuum_doubleNull` so that `h_target` only needs to osculate
`jetDoubleNullMetric4 J_end` to order `O(u³)` (`h_target - jetDoubleNullMetric4 J_end = u³ * Rem`),
together with vanishing of the single third-order longitudinal remainder `Rem 1 1 w = 0` on
`{w 0 = 0}` (ensuring `pderiv4 0 (ricci4 (jetDoubleNullMetric4 J_end) · 0 1) = 0` via
`pderiv4_zero_ricci4_sub_of_jet2_eq_on_H`, while `(2, 2)` and `(2, 3)` depend purely on the 2-jet). -/
theorem twoJet_collar_match_of_vacuum_doubleNull_cubic {v_lo v_hi v₀ δ : ℝ}
    (hδ : 0 < δ) (hlo : v_lo ≤ v₀ - δ) (hhi : v₀ + δ ≤ v_hi)
    {J_bridge J_end : DoubleNullJetData4}
    (hJb_3 : JetDataContDiffOn4 3 v_lo v_hi J_bridge)
    (hJe_3 : JetDataContDiffOn4 3 (v₀ - δ) (v₀ + δ) J_end)
    (hΩb_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J_bridge.Ω₀ w)
    (hg22b_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J_bridge.g22 w)
    (hdetb_pos : ∀ w ∈ cylH4 v_lo v_hi,
      0 < J_bridge.g22 w * J_bridge.g33 w - (J_bridge.g23 w) ^ 2)
    (hproj_b : JetDataProjInvOn4 (cylH4 v_lo v_hi) J_bridge)
    (hproj_e : JetDataProjInvOn4 (cylH4 (v₀ - δ) (v₀ + δ)) J_end)
    (hRic_b : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J_bridge) w μ ν = 0)
    (hdRic_b : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_bridge) u 2 2) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_bridge) u 2 3) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_bridge) u 0 1) w = 0)
    (hstage0 : ∀ w ∈ cylH4 (v₀ - δ) (v₀ + δ),
      J_bridge.Ω₀ w = J_end.Ω₀ w ∧ J_bridge.g22 w = J_end.g22 w ∧
      J_bridge.g23 w = J_end.g23 w ∧ J_bridge.g33 w = J_end.g33 w)
    (hinit : ∀ w ∈ cylH4 (v₀ - δ) (v₀ + δ), w 0 = 0 → w 1 = v₀ →
      J_bridge.b12 w = J_end.b12 w ∧ J_bridge.b13 w = J_end.b13 w ∧
      J_bridge.k22 w = J_end.k22 w ∧ J_bridge.k23 w = J_end.k23 w ∧
      J_bridge.k33 w = J_end.k33 w ∧
      J_bridge.w1 w = J_end.w1 w ∧
      J_bridge.h22 w = J_end.h22 w ∧ J_bridge.h23 w = J_end.h23 w ∧
      J_bridge.w2 w = J_end.w2 w)
    {h_target : Sym2Field4} {Rem : Fin 4 → Fin 4 → Vec4 → ℝ} {Ω : Set Vec4}
    (hΩ_open : IsOpen Ω)
    (hcollar_Ω : ∀ w ∈ cylH4 (v₀ - δ) (v₀ + δ), w 0 = 0 → w ∈ Ω)
    (hht_cd : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h_target w p q) Ω)
    (hht_symm : ∀ w ∈ Ω, (h_target w).IsSymm)
    (hht_det : ∀ w ∈ Ω, (h_target w).det ≠ 0)
    (hht_ric : ∀ w ∈ Ω, ∀ μ ν : Fin 4, ricci4 h_target w μ ν = 0)
    (hRem_cd : ∀ p q : Fin 4, ContDiffOn ℝ 3 (Rem p q) Ω)
    (hoscul : ∀ p q : Fin 4, ∀ w ∈ Ω,
      h_target w p q - jetDoubleNullMetric4 J_end w p q = (w 0) ^ 3 * Rem p q w)
    (hRem11_zero : ∀ w ∈ Ω, w 0 = 0 → Rem 1 1 w = 0) :
    JetDataEqOnStage6_4 (cylH4 (v₀ - δ) (v₀ + δ)) J_bridge J_end ∧
    (∀ z : Vec4, z 0 = 0 → |z 1 - v₀| < δ → (z 2) ^ 2 + (z 3) ^ 2 < 4 →
      ∀ (j : ℕ), j ≤ 2 → ∀ μ ν : Fin 4,
        iteratedFDeriv ℝ j (fun w => jetDoubleNullMetric4 J_bridge w μ ν) z =
          iteratedFDeriv ℝ j (fun w => h_target w μ ν) z) := by
  let W := cylH4 (v₀ - δ) (v₀ + δ)
  have hW_open : IsOpen W := isOpen_cylH4 (v₀ - δ) (v₀ + δ)
  have hW_sub : W ⊆ cylH4 v_lo v_hi := fun w hw =>
    ⟨⟨lt_of_le_of_lt hlo hw.1.1, lt_of_lt_of_le hw.1.2 hhi⟩, hw.2⟩
  have hv₀_W : v₀ ∈ Ioo (v₀ - δ) (v₀ + δ) := ⟨by linarith, by linarith⟩
  have hJb_W3 : JetDataContDiffOn4 3 (v₀ - δ) (v₀ + δ) J_bridge :=
    ⟨hJb_3.hΩ₀.mono hW_sub, hJb_3.hg22.mono hW_sub, hJb_3.hg23.mono hW_sub, hJb_3.hg33.mono hW_sub,
     hJb_3.hb12.mono hW_sub, hJb_3.hb13.mono hW_sub,
     hJb_3.hk22.mono hW_sub, hJb_3.hk23.mono hW_sub, hJb_3.hk33.mono hW_sub,
     hJb_3.hw1.mono hW_sub, hJb_3.hb22.mono hW_sub, hJb_3.hb23.mono hW_sub,
     hJb_3.hh22.mono hW_sub, hJb_3.hh23.mono hW_sub, hJb_3.hh33.mono hW_sub,
     hJb_3.hw2.mono hW_sub, hJb_3.hb32.mono hW_sub, hJb_3.hb33.mono hW_sub,
     hJb_3.htau3.mono hW_sub⟩
  have hΩe_pos : ∀ w ∈ W, 0 < J_end.Ω₀ w := fun w hw =>
    (hstage0 w hw).1 ▸ hΩb_pos w (hW_sub hw)
  have hg22e_pos : ∀ w ∈ W, 0 < J_end.g22 w := fun w hw =>
    (hstage0 w hw).2.1 ▸ hg22b_pos w (hW_sub hw)
  have hdete_pos : ∀ w ∈ W, 0 < J_end.g22 w * J_end.g33 w - (J_end.g23 w) ^ 2 := fun w hw => by
    obtain ⟨_, h2, h3, h4⟩ := hstage0 w hw
    rw [← h2, ← h3, ← h4]
    exact hdetb_pos w (hW_sub hw)
  let U_e := jetDoubleNullDomain4 (v₀ - δ) (v₀ + δ) J_end
  have hUe_open : IsOpen U_e := isOpen_jetDoubleNullDomain4 hJe_3
  let Ω' := Ω ∩ U_e
  have hΩ'_open : IsOpen Ω' := hΩ_open.inter hUe_open
  have hje_cd : ∀ p q : Fin 4,
      ContDiffOn ℝ 3 (fun u => jetDoubleNullMetric4 J_end u p q) U_e :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJe_3 p q).mono fun _ hu => hu.1
  obtain ⟨hjet2_Ω', hp3_Ω'⟩ :=
    metricJet2EqAt4_and_pderiv3_of_sub_coord0_pow3 hΩ'_open
      (fun p q => (hht_cd p q).mono inter_subset_left)
      (fun p q => (hje_cd p q).mono inter_subset_right)
      (fun p q => (hRem_cd p q).mono inter_subset_left)
      (fun p q u hu => hoscul p q u hu.1)
  have hRic_e : ∀ w ∈ W, w 0 = 0 → ∀ μ ν : Fin 4,
      ricci4 (jetDoubleNullMetric4 J_end) w μ ν = 0 := by
    intro w hw hw0 μ ν
    have hw_Ω : w ∈ Ω := hcollar_Ω w hw hw0
    have hw_Ue : w ∈ U_e :=
      mem_jetDoubleNullDomain4_of_zero hw hw0 (hg22e_pos w hw) (hdete_pos w hw)
    have hric_eq := ricci4_eq_of_jet2_eq
      (fun p q => ((hht_cd p q).contDiffAt (hΩ_open.mem_nhds hw_Ω)).of_le (by norm_num))
      (fun p q => ((hje_cd p q).contDiffAt (hUe_open.mem_nhds hw_Ue)).of_le (by norm_num))
      (hht_det w hw_Ω) (hjet2_Ω' w ⟨hw_Ω, hw_Ue⟩ hw0) μ ν
    exact hric_eq.symm.trans (hht_ric w hw_Ω μ ν)
  have hdRic_e : ∀ w ∈ W, w 0 = 0 →
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_end) u 2 2) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_end) u 2 3) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_end) u 0 1) w = 0 := by
    intro w hw hw0
    have hw_Ω : w ∈ Ω := hcollar_Ω w hw hw0
    have hw_Ue : w ∈ U_e :=
      mem_jetDoubleNullDomain4_of_zero hw hw0 (hg22e_pos w hw) (hdete_pos w hw)
    have hw_Ω' : w ∈ Ω' := ⟨hw_Ω, hw_Ue⟩
    have hht_pric0 : ∀ μ ν : Fin 4, pderiv4 0 (fun u => ricci4 h_target u μ ν) w = 0 := by
      intro μ ν
      have hev : (fun u => ricci4 h_target u μ ν) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
        filter_upwards [hΩ_open.mem_nhds hw_Ω] with u hu using hht_ric u hu μ ν
      rw [pderiv4_eq_of_eventuallyEq hev 0, pderiv4_const]
    have htab := fun μ ν => pderiv4_zero_ricci4_sub_of_jet2_eq_on_H hΩ'_open
      (fun p q => (hht_cd p q).mono inter_subset_left)
      (fun p q => (hje_cd p q).mono inter_subset_right)
      (fun u hu => hht_symm u hu.1)
      (fun u hu => (isLorentzian_jetDoubleNullMetric4 hΩe_pos u hu.2).isSymm)
      (fun u hu => hht_det u hu.1)
      (fun u hu => det_jetDoubleNullMetric4_ne_zero hΩe_pos hu.2)
      hjet2_Ω' hw_Ω' hw0
      (ne_of_gt (hΩe_pos w hw)) (ne_of_gt (hdete_pos w hw))
      (jetDoubleNullMetric4_at_zero J_end hw0) μ ν
    have h22 := htab 2 2
    have h23 := htab 2 3
    have h01 := htab 0 1
    dsimp only at h22 h23 h01
    simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, and_self, true_or,
      ↓reduceIte, Matrix.of_apply, hht_pric0 2 2, hht_pric0 2 3, hht_pric0 0 1,
      hp3_Ω' w hw_Ω' hw0 1 1, hRem11_zero w hw_Ω hw0, mul_zero, neg_zero, zero_div] at h22 h23 h01
    exact ⟨by linarith, by linarith, by linarith⟩
  have heq6 : JetDataEqOnStage6_4 W J_bridge J_end :=
    unique_doubleNullJet_toStage6_on_ray_open hW_open Subset.rfl
      (fun _ hu => projH4_mem_cylH4.mpr hu)
      (fun _ hz _ hs => rayToZ4_mem_cylH4 hv₀_W hs hz)
      hJb_W3 hJe_3
      (fun w hw => hΩb_pos w (hW_sub hw))
      (fun w hw => hg22b_pos w (hW_sub hw))
      (fun w hw => hdetb_pos w (hW_sub hw))
      hΩe_pos hg22e_pos hdete_pos
      (fun w hw => hproj_b w (hW_sub hw)) hproj_e
      hstage0 hinit
      (fun w hw hw0 μ ν => hRic_b w (hW_sub hw) hw0 μ ν)
      hRic_e
      (fun w hw hw0 => hdRic_b w (hW_sub hw) hw0)
      hdRic_e
  refine ⟨heq6, fun z hz0 hzv hzρ j hj μ ν => ?_⟩
  have hz_W : z ∈ W := by
    have habs := abs_lt.mp hzv
    exact ⟨⟨by linarith, by linarith⟩, hzρ⟩
  have h1 := iteratedFDeriv_jetDoubleNullMetric4_eq_of_stage6_on_open
    hW_open Subset.rfl (fun _ hu => projH4_mem_cylH4.mpr hu)
    (hJb_W3.of_le (by norm_num)) (hJe_3.of_le (by norm_num)) heq6 hz_W hz0 hj μ ν
  let Ω'' := Ω ∩ W
  have hΩ''_open : IsOpen Ω'' := hΩ_open.inter hW_open
  have hz_Ω'' : z ∈ Ω'' := ⟨hcollar_Ω z hz_W hz0, hz_W⟩
  have h2 := iteratedFDeriv_eq_of_sub_coord0_cube hΩ''_open
    (((hht_cd μ ν).of_le (by norm_num)).mono inter_subset_left)
    ((contDiffOn_jetDoubleNullMetric4 (hJe_3.of_le (by norm_num)) μ ν).mono inter_subset_right)
    (((hRem_cd μ ν).of_le (by norm_num)).mono inter_subset_left)
    (fun w hw => hoscul μ ν w hw.1)
    hz_Ω'' hz0 hj
  exact h1.trans h2.symm

/-! ### 2. Null-Frame Gram Solver and Polynomial Pullback Perturbation Identities -/

/-- Tangent vector fields `V_i(w) = ∂_i Φ₀(projH4 w)` (`i ∈ {1, 2, 3}`) along a `projH4`-invariant
hypersurface map `Φ₀ : Vec4 → Vec4`. -/
def sliceTangentVec4 (Φ₀ : Vec4 → Vec4) (i : Fin 4) (w : Vec4) : Vec4 :=
  WithLp.toLp 2 fun α : Fin 4 => pderiv4 i (fun u => Φ₀ u α) (projH4 w)

lemma sliceTangentVec4_projH4 (Φ₀ : Vec4 → Vec4) (i : Fin 4) (w : Vec4) :
    sliceTangentVec4 Φ₀ i (projH4 w) = sliceTangentVec4 Φ₀ i w := by
  simp [sliceTangentVec4]

lemma contDiffOn_sliceTangentVec4 {r : ℕ} {v_lo v_hi : ℝ} {Φ₀ : Vec4 → Vec4}
    (hΦ₀ : ContDiffOn ℝ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) Φ₀ (cylH4 v_lo v_hi)) (i : Fin 4) :
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (sliceTangentVec4 Φ₀ i) (cylH4 v_lo v_hi) := by
  have hopen := isOpen_cylH4 v_lo v_hi
  have hcomp : ∀ α : Fin 4,
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
        (fun w => pderiv4 i (fun u => Φ₀ u α) (projH4 w)) (cylH4 v_lo v_hi) := fun α => by
    have hα : ContDiffOn ℝ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) (fun u => Φ₀ u α)
        (cylH4 v_lo v_hi) := (coordCLM4 α).contDiff.comp_contDiffOn hΦ₀
    exact cd_projH4 (contDiffOn_pderiv4_of_open r i hopen hα)
  have heq : sliceTangentVec4 Φ₀ i =
      fun w => ∑ α : Fin 4, (pderiv4 i (fun u => Φ₀ u α) (projH4 w)) • basisVec4 α := by
    ext w β
    simp [sliceTangentVec4, Fin.sum_univ_four, basisVec4_apply]
    fin_cases β <;> simp
  rw [heq]
  exact ContDiffOn.sum fun α _ => (hcomp α).smul contDiffOn_const

/-- Induced bilinear pairing `⟨A, B⟩_{g_K(Φ₀(projH4 w))}` along `Φ₀`. -/
def slicePair4 (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (w : Vec4) (A B : Vec4) : ℝ :=
  bilinForm4 (g_K (Φ₀ (projH4 w))) A B

lemma slicePair4_projH4 (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (w : Vec4) (A B : Vec4) :
    slicePair4 g_K Φ₀ (projH4 w) A B = slicePair4 g_K Φ₀ w A B := by
  simp [slicePair4]

lemma slicePair4_symm {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4} {w : Vec4}
    (hsym : (g_K (Φ₀ (projH4 w))).IsSymm) (A B : Vec4) :
    slicePair4 g_K Φ₀ w A B = slicePair4 g_K Φ₀ w B A := by
  unfold slicePair4 bilinForm4
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  have h1 : g_K (Φ₀ (projH4 w)) β α = g_K (Φ₀ (projH4 w)) α β :=
    congr_fun (congr_fun hsym α) β
  rw [h1]; ring

lemma slicePair4_add_left (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (w : Vec4) (A₁ A₂ B : Vec4) :
    slicePair4 g_K Φ₀ w (A₁ + A₂) B = slicePair4 g_K Φ₀ w A₁ B + slicePair4 g_K Φ₀ w A₂ B := by
  unfold slicePair4 bilinForm4
  simp only [PiLp.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => by ring

lemma slicePair4_sub_left (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (w : Vec4) (A₁ A₂ B : Vec4) :
    slicePair4 g_K Φ₀ w (A₁ - A₂) B = slicePair4 g_K Φ₀ w A₁ B - slicePair4 g_K Φ₀ w A₂ B := by
  unfold slicePair4 bilinForm4
  simp only [PiLp.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ => by ring

lemma slicePair4_smul_left (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (w : Vec4) (c : ℝ) (A B : Vec4) :
    slicePair4 g_K Φ₀ w (c • A) B = c * slicePair4 g_K Φ₀ w A B := by
  unfold slicePair4 bilinForm4
  simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

lemma contDiffOn_slicePair4 {r : WithTop ℕ∞} {W : Set Vec4} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4} {A B : Vec4 → Vec4}
    (hgK : ∀ α β : Fin 4, ContDiffOn ℝ r (fun z => g_K z α β) U_K)
    (hΦ₀ : ContDiffOn ℝ r (fun w => Φ₀ (projH4 w)) W)
    (hmaps : MapsTo (fun w => Φ₀ (projH4 w)) W U_K)
    (hA : ContDiffOn ℝ r A W) (hB : ContDiffOn ℝ r B W) :
    ContDiffOn ℝ r (fun w => slicePair4 g_K Φ₀ w (A w) (B w)) W := by
  unfold slicePair4 bilinForm4
  refine ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ?_
  have hgαβ := (hgK α β).comp hΦ₀ hmaps
  have hAα := (coordCLM4 α).contDiff.comp_contDiffOn hA
  have hBβ := (coordCLM4 β).contDiff.comp_contDiffOn hB
  exact (hgαβ.mul hAα).mul hBβ

/-- Unique ingoing null normal `Φ₁(w)` along `Φ₀` built from `e_r = basisVec4 1` and lapse `Ω₀(w)`:
satisfies `⟨Φ₁, Φ₁⟩ = 0`, `⟨Φ₁, V₁⟩ = -2 Ω₀²`, `⟨Φ₁, V₂⟩ = 0`, `⟨Φ₁, V₃⟩ = 0`. -/
def nullSlicePhi1 (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (Ω₀ : Vec4 → ℝ) (w : Vec4) : Vec4 :=
  let p := projH4 w
  let V₁ := sliceTangentVec4 Φ₀ 1 p
  let V₂ := sliceTangentVec4 Φ₀ 2 p
  let V₃ := sliceTangentVec4 Φ₀ 3 p
  let g22 := slicePair4 g_K Φ₀ p V₂ V₂
  let g23 := slicePair4 g_K Φ₀ p V₂ V₃
  let g33 := slicePair4 g_K Φ₀ p V₃ V₃
  let Δ₀ := g22 * g33 - g23 ^ 2
  let er := basisVec4 1
  let er2 := slicePair4 g_K Φ₀ p er V₂
  let er3 := slicePair4 g_K Φ₀ p er V₃
  let c2 := (g33 * er2 - g23 * er3) / Δ₀
  let c3 := (-g23 * er2 + g22 * er3) / Δ₀
  let er_perp := er - c2 • V₂ - c3 • V₃
  let cr := slicePair4 g_K Φ₀ p er V₁
  let E_tilde := (-2 * (Ω₀ p) ^ 2 / cr) • er_perp
  E_tilde + (slicePair4 g_K Φ₀ p E_tilde E_tilde / (4 * (Ω₀ p) ^ 2)) • V₁

lemma nullSlicePhi1_projH4 (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (Ω₀ : Vec4 → ℝ) (w : Vec4) :
    nullSlicePhi1 g_K Φ₀ Ω₀ (projH4 w) = nullSlicePhi1 g_K Φ₀ Ω₀ w := by
  simp [nullSlicePhi1]

lemma nullSlicePhi1_pairings {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4} {Ω₀ : Vec4 → ℝ} {w : Vec4}
    (hsym : (g_K (Φ₀ (projH4 w))).IsSymm)
    (hΩ : Ω₀ (projH4 w) ≠ 0)
    (hV11 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 1 w) = 0)
    (hV12 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 2 w) = 0)
    (hV13 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 3 w) = 0)
    (hdet0 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 2 w) *
        slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 3 w) (sliceTangentVec4 Φ₀ 3 w) -
      (slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 3 w)) ^ 2 ≠ 0)
    (hcr : slicePair4 g_K Φ₀ w (basisVec4 1) (sliceTangentVec4 Φ₀ 1 w) ≠ 0) :
    let Φ₁ := nullSlicePhi1 g_K Φ₀ Ω₀ w
    slicePair4 g_K Φ₀ w Φ₁ Φ₁ = 0 ∧
    slicePair4 g_K Φ₀ w Φ₁ (sliceTangentVec4 Φ₀ 1 w) = -2 * (Ω₀ (projH4 w)) ^ 2 ∧
    slicePair4 g_K Φ₀ w Φ₁ (sliceTangentVec4 Φ₀ 2 w) = 0 ∧
    slicePair4 g_K Φ₀ w Φ₁ (sliceTangentVec4 Φ₀ 3 w) = 0 := by
  intro Φ₁
  have hsp : ∀ A B, slicePair4 g_K Φ₀ (projH4 w) A B = slicePair4 g_K Φ₀ w A B :=
    fun A B => slicePair4_projH4 g_K Φ₀ w A B
  have hVp : ∀ i, sliceTangentVec4 Φ₀ i (projH4 w) = sliceTangentVec4 Φ₀ i w :=
    fun i => sliceTangentVec4_projH4 Φ₀ i w
  let p := projH4 w
  set V₁ := sliceTangentVec4 Φ₀ 1 w
  set V₂ := sliceTangentVec4 Φ₀ 2 w
  set V₃ := sliceTangentVec4 Φ₀ 3 w
  have hV21 : slicePair4 g_K Φ₀ w V₂ V₁ = 0 := (slicePair4_symm hsym V₂ V₁).trans hV12
  have hV31 : slicePair4 g_K Φ₀ w V₃ V₁ = 0 := (slicePair4_symm hsym V₃ V₁).trans hV13
  set g22 := slicePair4 g_K Φ₀ w V₂ V₂
  set g23 := slicePair4 g_K Φ₀ w V₂ V₃
  set g33 := slicePair4 g_K Φ₀ w V₃ V₃
  have hg32 : slicePair4 g_K Φ₀ w V₃ V₂ = g23 := slicePair4_symm hsym V₃ V₂
  set Δ₀ := g22 * g33 - g23 ^ 2
  set er := basisVec4 1
  set er2 := slicePair4 g_K Φ₀ w er V₂
  set er3 := slicePair4 g_K Φ₀ w er V₃
  set c2 := (g33 * er2 - g23 * er3) / Δ₀
  set c3 := (-g23 * er2 + g22 * er3) / Δ₀
  set er_perp := er - c2 • V₂ - c3 • V₃
  set cr := slicePair4 g_K Φ₀ w er V₁
  set E_tilde := (-2 * (Ω₀ p) ^ 2 / cr) • er_perp
  set lam := slicePair4 g_K Φ₀ w E_tilde E_tilde / (4 * (Ω₀ p) ^ 2)
  have hΦ₁_eq : Φ₁ = E_tilde + lam • V₁ := by
    simp only [Φ₁, nullSlicePhi1, hVp, hsp]; rfl
  have her_p1 : slicePair4 g_K Φ₀ w er_perp V₁ = cr := by
    dsimp only [er_perp]
    rw [slicePair4_sub_left, slicePair4_sub_left, slicePair4_smul_left, slicePair4_smul_left,
      hV21, hV31]
    ring
  have her_p2 : slicePair4 g_K Φ₀ w er_perp V₂ = 0 := by
    dsimp only [er_perp, c2, c3]
    rw [slicePair4_sub_left, slicePair4_sub_left, slicePair4_smul_left, slicePair4_smul_left, hg32]
    change er2 - ((g33 * er2 - g23 * er3) / Δ₀) * g22 - ((-g23 * er2 + g22 * er3) / Δ₀) * g23 = 0
    have hΔ : Δ₀ = g22 * g33 - g23 ^ 2 := rfl
    field_simp [hdet0]; rw [hΔ]; ring
  have her_p3 : slicePair4 g_K Φ₀ w er_perp V₃ = 0 := by
    dsimp only [er_perp, c2, c3]
    rw [slicePair4_sub_left, slicePair4_sub_left, slicePair4_smul_left, slicePair4_smul_left]
    change er3 - ((g33 * er2 - g23 * er3) / Δ₀) * g23 - ((-g23 * er2 + g22 * er3) / Δ₀) * g33 = 0
    have hΔ : Δ₀ = g22 * g33 - g23 ^ 2 := rfl
    field_simp [hdet0]; rw [hΔ]; ring
  have hEt_1 : slicePair4 g_K Φ₀ w E_tilde V₁ = -2 * (Ω₀ p) ^ 2 := by
    dsimp only [E_tilde]
    rw [slicePair4_smul_left, her_p1]
    field_simp [hcr]
  have hEt_2 : slicePair4 g_K Φ₀ w E_tilde V₂ = 0 := by
    dsimp only [E_tilde]; rw [slicePair4_smul_left, her_p2, mul_zero]
  have hEt_3 : slicePair4 g_K Φ₀ w E_tilde V₃ = 0 := by
    dsimp only [E_tilde]; rw [slicePair4_smul_left, her_p3, mul_zero]
  have h1 : slicePair4 g_K Φ₀ w Φ₁ V₁ = -2 * (Ω₀ p) ^ 2 := by
    rw [hΦ₁_eq, slicePair4_add_left, hEt_1, slicePair4_smul_left, hV11]; ring
  have h2 : slicePair4 g_K Φ₀ w Φ₁ V₂ = 0 := by
    rw [hΦ₁_eq, slicePair4_add_left, hEt_2, slicePair4_smul_left, hV12]; ring
  have h3 : slicePair4 g_K Φ₀ w Φ₁ V₃ = 0 := by
    rw [hΦ₁_eq, slicePair4_add_left, hEt_3, slicePair4_smul_left, hV13]; ring
  have h0 : slicePair4 g_K Φ₀ w Φ₁ Φ₁ = 0 := by
    have hΩ4 : 4 * (Ω₀ p) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ)
    rw [hΦ₁_eq, slicePair4_add_left,
      slicePair4_symm hsym E_tilde (E_tilde + lam • V₁), slicePair4_add_left,
      slicePair4_smul_left _ _ _ lam V₁,
      slicePair4_smul_left _ _ _ lam V₁,
      slicePair4_symm hsym V₁ (E_tilde + lam • V₁), slicePair4_add_left,
      slicePair4_smul_left _ _ _ lam V₁,
      slicePair4_symm hsym V₁ E_tilde, hEt_1, hV11]
    dsimp only [lam, p] at *
    field_simp [hΩ, hΩ4]; ring
  exact ⟨h0, h1, h2, h3⟩

/-- Explicit `4 × 4` Gram solver reconstructing the unique vector `W` in `span(Φ₁, V₁, V₂, V₃)`
with prescribed pairings `⟨W, Φ₁⟩ = a₀`, `⟨W, V₁⟩ = a₁`, `⟨W, V₂⟩ = a₂`, `⟨W, V₃⟩ = a₃`. -/
def gramSolve4 (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (Ω₀ : Vec4 → ℝ)
    (w : Vec4) (a₀ a₁ a₂ a₃ : ℝ) : Vec4 :=
  let p := projH4 w
  let Φ₁ := nullSlicePhi1 g_K Φ₀ Ω₀ p
  let V₁ := sliceTangentVec4 Φ₀ 1 p
  let V₂ := sliceTangentVec4 Φ₀ 2 p
  let V₃ := sliceTangentVec4 Φ₀ 3 p
  let g22 := slicePair4 g_K Φ₀ p V₂ V₂
  let g23 := slicePair4 g_K Φ₀ p V₂ V₃
  let g33 := slicePair4 g_K Φ₀ p V₃ V₃
  let Δ₀ := g22 * g33 - g23 ^ 2
  (-a₁ / (2 * (Ω₀ p) ^ 2)) • Φ₁ +
    (-a₀ / (2 * (Ω₀ p) ^ 2)) • V₁ +
    ((g33 * a₂ - g23 * a₃) / Δ₀) • V₂ +
    ((-g23 * a₂ + g22 * a₃) / Δ₀) • V₃

lemma gramSolve4_pairings {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4} {Ω₀ : Vec4 → ℝ} {w : Vec4}
    (hsym : (g_K (Φ₀ (projH4 w))).IsSymm)
    (hΩ : Ω₀ (projH4 w) ≠ 0)
    (hV11 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 1 w) = 0)
    (hV12 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 2 w) = 0)
    (hV13 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 3 w) = 0)
    (hdet0 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 2 w) *
        slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 3 w) (sliceTangentVec4 Φ₀ 3 w) -
      (slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 3 w)) ^ 2 ≠ 0)
    (hcr : slicePair4 g_K Φ₀ w (basisVec4 1) (sliceTangentVec4 Φ₀ 1 w) ≠ 0)
    (a₀ a₁ a₂ a₃ : ℝ) :
    let W := gramSolve4 g_K Φ₀ Ω₀ w a₀ a₁ a₂ a₃
    slicePair4 g_K Φ₀ w W (nullSlicePhi1 g_K Φ₀ Ω₀ w) = a₀ ∧
    slicePair4 g_K Φ₀ w W (sliceTangentVec4 Φ₀ 1 w) = a₁ ∧
    slicePair4 g_K Φ₀ w W (sliceTangentVec4 Φ₀ 2 w) = a₂ ∧
    slicePair4 g_K Φ₀ w W (sliceTangentVec4 Φ₀ 3 w) = a₃ := by
  intro W
  obtain ⟨hΦ00, hΦ01, hΦ02, hΦ03⟩ :=
    nullSlicePhi1_pairings hsym hΩ hV11 hV12 hV13 hdet0 hcr
  have hsp : ∀ A B, slicePair4 g_K Φ₀ (projH4 w) A B = slicePair4 g_K Φ₀ w A B :=
    fun A B => slicePair4_projH4 g_K Φ₀ w A B
  have hVp : ∀ i, sliceTangentVec4 Φ₀ i (projH4 w) = sliceTangentVec4 Φ₀ i w :=
    fun i => sliceTangentVec4_projH4 Φ₀ i w
  have hΦp : nullSlicePhi1 g_K Φ₀ Ω₀ (projH4 w) = nullSlicePhi1 g_K Φ₀ Ω₀ w :=
    nullSlicePhi1_projH4 g_K Φ₀ Ω₀ w
  let p := projH4 w
  have h2Ω : 2 * (Ω₀ p) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ)
  set Φ₁ := nullSlicePhi1 g_K Φ₀ Ω₀ w
  set V₁ := sliceTangentVec4 Φ₀ 1 w
  set V₂ := sliceTangentVec4 Φ₀ 2 w
  set V₃ := sliceTangentVec4 Φ₀ 3 w
  have hV10 : slicePair4 g_K Φ₀ w V₁ Φ₁ = -2 * (Ω₀ p) ^ 2 :=
    (slicePair4_symm hsym V₁ Φ₁).trans hΦ01
  have hV20 : slicePair4 g_K Φ₀ w V₂ Φ₁ = 0 := (slicePair4_symm hsym V₂ Φ₁).trans hΦ02
  have hV30 : slicePair4 g_K Φ₀ w V₃ Φ₁ = 0 := (slicePair4_symm hsym V₃ Φ₁).trans hΦ03
  have hV21 : slicePair4 g_K Φ₀ w V₂ V₁ = 0 := (slicePair4_symm hsym V₂ V₁).trans hV12
  have hV31 : slicePair4 g_K Φ₀ w V₃ V₁ = 0 := (slicePair4_symm hsym V₃ V₁).trans hV13
  set g22 := slicePair4 g_K Φ₀ w V₂ V₂
  set g23 := slicePair4 g_K Φ₀ w V₂ V₃
  set g33 := slicePair4 g_K Φ₀ w V₃ V₃
  have hg32 : slicePair4 g_K Φ₀ w V₃ V₂ = g23 := slicePair4_symm hsym V₃ V₂
  set Δ₀ := g22 * g33 - g23 ^ 2
  have hW_eq : W = (-a₁ / (2 * (Ω₀ p) ^ 2)) • Φ₁ + (-a₀ / (2 * (Ω₀ p) ^ 2)) • V₁ +
      ((g33 * a₂ - g23 * a₃) / Δ₀) • V₂ + ((-g23 * a₂ + g22 * a₃) / Δ₀) • V₃ := by
    simp only [W, gramSolve4, hVp, hsp, hΦp]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hW_eq, slicePair4_add_left, slicePair4_add_left, slicePair4_add_left,
      slicePair4_smul_left, slicePair4_smul_left, slicePair4_smul_left, slicePair4_smul_left,
      hΦ00, hV10, hV20, hV30]
    dsimp only [p] at *
    field_simp [hΩ, h2Ω]; ring
  · rw [hW_eq, slicePair4_add_left, slicePair4_add_left, slicePair4_add_left,
      slicePair4_smul_left, slicePair4_smul_left, slicePair4_smul_left, slicePair4_smul_left,
      hΦ01, hV11, hV21, hV31]
    dsimp only [p] at *
    field_simp [hΩ, h2Ω]; ring
  · rw [hW_eq, slicePair4_add_left, slicePair4_add_left, slicePair4_add_left,
      slicePair4_smul_left, slicePair4_smul_left, slicePair4_smul_left, slicePair4_smul_left,
      hΦ02, hV12, hg32]
    change _ + _ + ((g33 * a₂ - g23 * a₃) / Δ₀) * g22 + ((-g23 * a₂ + g22 * a₃) / Δ₀) * g23 = a₂
    have hΔ : Δ₀ = g22 * g33 - g23 ^ 2 := rfl
    field_simp [hdet0]; rw [hΔ]; ring
  · rw [hW_eq, slicePair4_add_left, slicePair4_add_left, slicePair4_add_left,
      slicePair4_smul_left, slicePair4_smul_left, slicePair4_smul_left, slicePair4_smul_left,
      hΦ03, hV13]
    change _ + _ + ((g33 * a₂ - g23 * a₃) / Δ₀) * g23 + ((-g23 * a₂ + g22 * a₃) / Δ₀) * g33 = a₃
    have hΔ : Δ₀ = g22 * g33 - g23 ^ 2 := rfl
    field_simp [hdet0]; rw [hΔ]; ring

/-- Nondegeneracy / uniqueness in `span(Φ₁, V₁, V₂, V₃)`: if `(g_K (Φ₀ (projH4 w))).det ≠ 0` and a
vector `Z : Vec4` pairs to zero with `Φ₁, V₁, V₂, V₃`, then `Z = 0`. -/
lemma eq_zero_of_slicePair4_zero {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4} {Ω₀ : Vec4 → ℝ} {w : Vec4}
    (hsym : (g_K (Φ₀ (projH4 w))).IsSymm)
    (hdet_gK : (g_K (Φ₀ (projH4 w))).det ≠ 0)
    (hΩ : Ω₀ (projH4 w) ≠ 0)
    (hV11 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 1 w) = 0)
    (hV12 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 2 w) = 0)
    (hV13 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 3 w) = 0)
    (hdet0 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 2 w) *
        slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 3 w) (sliceTangentVec4 Φ₀ 3 w) -
      (slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 3 w)) ^ 2 ≠ 0)
    (hcr : slicePair4 g_K Φ₀ w (basisVec4 1) (sliceTangentVec4 Φ₀ 1 w) ≠ 0)
    {Z : Vec4}
    (hZ0 : slicePair4 g_K Φ₀ w Z (nullSlicePhi1 g_K Φ₀ Ω₀ w) = 0)
    (hZ1 : slicePair4 g_K Φ₀ w Z (sliceTangentVec4 Φ₀ 1 w) = 0)
    (hZ2 : slicePair4 g_K Φ₀ w Z (sliceTangentVec4 Φ₀ 2 w) = 0)
    (hZ3 : slicePair4 g_K Φ₀ w Z (sliceTangentVec4 Φ₀ 3 w) = 0) :
    Z = 0 := by
  set G := g_K (Φ₀ (projH4 w))
  let F_vec : Fin 4 → Vec4 :=
    ![nullSlicePhi1 g_K Φ₀ Ω₀ w, sliceTangentVec4 Φ₀ 1 w,
      sliceTangentVec4 Φ₀ 2 w, sliceTangentVec4 Φ₀ 3 w]
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun α j => F_vec j α
  obtain ⟨hΦ00, hΦ01, hΦ02, hΦ03⟩ :=
    nullSlicePhi1_pairings hsym hΩ hV11 hV12 hV13 hdet0 hcr
  let M_gram : Matrix (Fin 4) (Fin 4) ℝ := Bᵀ * G * B
  have hM_eq : M_gram =
      doubleNullMetric4 (fun _ => Ω₀ (projH4 w)) (fun _ => 0) (fun _ => 0)
        (fun _ => slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 2 w))
        (fun _ => slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 3 w))
        (fun _ => slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 3 w) (sliceTangentVec4 Φ₀ 3 w)) w := by
    ext i j
    have hpair : M_gram i j = slicePair4 g_K Φ₀ w (F_vec i) (F_vec j) := by
      simp only [M_gram, B, slicePair4, bilinForm4, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => by ring
    rw [hpair]
    fin_cases i <;> fin_cases j <;>
      dsimp only [F_vec, doubleNullMetric4] <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.of_apply,
        zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, neg_zero]
    · exact hΦ00
    · exact hΦ01
    · exact hΦ02
    · exact hΦ03
    · exact (slicePair4_symm hsym _ _).trans hΦ01
    · exact hV11
    · exact hV12
    · exact hV13
    · exact (slicePair4_symm hsym _ _).trans hΦ02
    · exact (slicePair4_symm hsym _ _).trans hV12
    · rfl
    · rfl
    · exact (slicePair4_symm hsym _ _).trans hΦ03
    · exact (slicePair4_symm hsym _ _).trans hV13
    · exact slicePair4_symm hsym _ _
    · rfl
  have hM_det : M_gram.det ≠ 0 := by
    have hdet_val : M_gram.det =
        -4 * (Ω₀ (projH4 w)) ^ 4 *
          (slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 2 w) *
           slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 3 w) (sliceTangentVec4 Φ₀ 3 w) -
           (slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 3 w)) ^ 2) := by
      rw [hM_eq, Matrix.det_succ_row_zero]
      simp [doubleNullMetric4, Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three]
      ring
    rw [hdet_val]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hΩ)) hdet0
  have hB_det : B.det ≠ 0 := by
    intro hB0
    apply hM_det
    dsimp [M_gram]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hB0, zero_mul, zero_mul]
  let z_vec : Fin 4 → ℝ := fun α => Z α
  have hGB_unit : IsUnit (G * B).det := by
    rw [Matrix.det_mul]
    exact IsUnit.mul (isUnit_iff_ne_zero.mpr hdet_gK) (isUnit_iff_ne_zero.mpr hB_det)
  have hmul0 : z_vec ᵥ* (G * B) = 0 := by
    ext j
    change ∑ α : Fin 4, Z α * (∑ β : Fin 4, G α β * F_vec j β) = 0
    have hrw : (∑ α : Fin 4, Z α * (∑ β : Fin 4, G α β * F_vec j β)) =
        slicePair4 g_K Φ₀ w Z (F_vec j) := by
      unfold slicePair4 bilinForm4
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by dsimp [G]; ring
    rw [hrw]
    fin_cases j
    · exact hZ0
    · exact hZ1
    · exact hZ2
    · exact hZ3
  have hz0 : z_vec = 0 := by
    calc z_vec = z_vec ᵥ* (1 : Matrix (Fin 4) (Fin 4) ℝ) := (Matrix.vecMul_one z_vec).symm
      _ = z_vec ᵥ* ((G * B) * (G * B)⁻¹) := by rw [Matrix.mul_nonsing_inv (G * B) hGB_unit]
      _ = (z_vec ᵥ* (G * B)) ᵥ* (G * B)⁻¹ := (Matrix.vecMul_vecMul z_vec (G * B) (G * B)⁻¹).symm
      _ = 0 ᵥ* (G * B)⁻¹ := by rw [hmul0]
      _ = 0 := Matrix.zero_vecMul _
  ext α
  exact congr_fun hz0 α

/-- Covariant curve acceleration `(∇_{V₁} V₁)^σ = ∂₁ V₁^σ + Γ^σ_{αβ}(g_K, Φ₀(p)) V₁^α V₁^β` along
`v ↦ Φ₀(0, v, X, Y)` (`p = projH4 w`). -/
def covAccel1Vec4 (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (w : Vec4) : Vec4 :=
  let p := projH4 w
  let V₁ := sliceTangentVec4 Φ₀ 1 p
  WithLp.toLp 2 fun σ : Fin 4 =>
    pderiv4 1 (fun u => sliceTangentVec4 Φ₀ 1 u σ) p +
      ∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g_K (Φ₀ p) σ α β * V₁ α * V₁ β

/-- **Universal Covariant-Acceleration Pairing Identity**:
For any `C^1` vector field `W : Vec4 → Vec4` on `cylH4 v_lo v_hi`, if `Φ₀` maps `cylH4 v_lo v_hi`
smoothly into `U_K` (`g_K` symmetric, `C^1`, invertible on `U_K`) and satisfies
`Φ₀ (projH4 u) = Φ₀ u` and `covAccel1Vec4 g_K Φ₀ p = κ • V₁ p`, then at `p = projH4 w`:
`∑_{μ,α,β} ∂_μ(g_K)_{αβ}(Φ₀ p) W^μ(p) V₁^α(p) V₁^β(p) + 2 ∑_{α,β} (g_K(Φ₀ p))_{αβ} ∂₁ W^α(p) V₁^β(p)
  = 2 (∂₁ ⟨W, V₁⟩(p) - κ ⟨W, V₁⟩(p))`. -/
lemma covAccel1_pairing_identity4 {v_lo v_hi κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ W : Vec4 → Vec4}
    (hUK : IsOpen U_K)
    (hgK_cd : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun z => g_K z α β) U_K)
    (hgK_symm : ∀ z ∈ U_K, (g_K z).IsSymm)
    (hgK_det : ∀ z ∈ U_K, (g_K z).det ≠ 0)
    (hΦ₀_proj : ∀ u : Vec4, Φ₀ (projH4 u) = Φ₀ u)
    (hΦ₀_cd : ContDiffOn ℝ 2 Φ₀ (cylH4 v_lo v_hi))
    (hΦ₀_maps : MapsTo Φ₀ (cylH4 v_lo v_hi) U_K)
    (hW_cd : ContDiffOn ℝ 1 W (cylH4 v_lo v_hi))
    {p : Vec4} (hp : p ∈ cylH4 v_lo v_hi) (hp0 : p 0 = 0)
    (hacc : covAccel1Vec4 g_K Φ₀ p = κ • sliceTangentVec4 Φ₀ 1 p) :
    let V₁ := sliceTangentVec4 Φ₀ 1 p
    let f_W : Vec4 → ℝ := fun u => slicePair4 g_K Φ₀ u (W u) (sliceTangentVec4 Φ₀ 1 u)
    (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * W p μ * V₁ α * V₁ β) +
    2 * (∑ α : Fin 4, ∑ β : Fin 4,
      g_K (Φ₀ p) α β * pderiv4 1 (fun u => W u α) p * V₁ β) =
    2 * (pderiv4 1 f_W p - κ * f_W p) := by
  intro V₁ f_W
  have hopen := isOpen_cylH4 v_lo v_hi
  have hpp : projH4 p = p := projH4_eq_self hp0
  have hΦp_mem : Φ₀ p ∈ U_K := hΦ₀_maps hp
  have hd_Φ₀ : DifferentiableAt ℝ Φ₀ p :=
    ((hΦ₀_cd.of_le (by norm_num)).contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero
  have hd_gK : ∀ α β : Fin 4, DifferentiableAt ℝ (fun z => g_K z α β) (Φ₀ p) := fun α β =>
    ((hgK_cd α β).contDiffAt (hUK.mem_nhds hΦp_mem)).differentiableAt one_ne_zero
  have hd_W : ∀ α : Fin 4, DifferentiableAt ℝ (fun u => W u α) p := fun α =>
    ((coordCLM4 α).contDiff.comp_contDiffOn hW_cd |>.contDiffAt
      (hopen.mem_nhds hp)).differentiableAt one_ne_zero
  have hV₁_cd : ContDiffOn ℝ 1 (sliceTangentVec4 Φ₀ 1) (cylH4 v_lo v_hi) :=
    contDiffOn_sliceTangentVec4 (r := 1) hΦ₀_cd 1
  have hd_V₁ : ∀ β : Fin 4, DifferentiableAt ℝ (fun u => sliceTangentVec4 Φ₀ 1 u β) p := fun β =>
    ((coordCLM4 β).contDiff.comp_contDiffOn hV₁_cd |>.contDiffAt
      (hopen.mem_nhds hp)).differentiableAt one_ne_zero
  -- Differentiate `f_W u = ∑ α, ∑ β, g_K (Φ₀ u) α β * W u α * V₁ u β` at `p` wrt coordinate `1`:
  have hfW_eq : f_W = fun u => ∑ α : Fin 4, ∑ β : Fin 4,
      g_K (Φ₀ u) α β * W u α * sliceTangentVec4 Φ₀ 1 u β := by
    ext u; simp [f_W, slicePair4, bilinForm4, hΦ₀_proj]
  have hd_gcomp : ∀ α β : Fin 4, DifferentiableAt ℝ (fun u => g_K (Φ₀ u) α β) p := fun α β =>
    (hd_gK α β).comp p hd_Φ₀
  have hp_gcomp : ∀ α β : Fin 4,
      pderiv4 1 (fun u => g_K (Φ₀ u) α β) p =
        ∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ μ := fun α β => by
    rw [pderiv4_comp_vec4 (hd_gK α β) hd_Φ₀ 1]
    refine Finset.sum_congr rfl fun μ _ => ?_
    dsimp [V₁, sliceTangentVec4, jacobianMat4]; rw [hpp, mul_comm]
  have hpfW : pderiv4 1 f_W p =
      ∑ α : Fin 4, ∑ β : Fin 4,
        ((∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ μ) * W p α * V₁ β +
         g_K (Φ₀ p) α β * pderiv4 1 (fun u => W u α) p * V₁ β +
         g_K (Φ₀ p) α β * W p α * pderiv4 1 (fun u => sliceTangentVec4 Φ₀ 1 u β) p) := by
    rw [hfW_eq, pderiv4_sum Finset.univ
      (f := fun α u => ∑ β : Fin 4, g_K (Φ₀ u) α β * W u α * sliceTangentVec4 Φ₀ 1 u β)
      (fun α _ => DifferentiableAt.fun_sum fun β _ =>
        ((hd_gcomp α β).mul (hd_W α)).mul (hd_V₁ β)) 1]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pderiv4_sum Finset.univ
      (f := fun β u => g_K (Φ₀ u) α β * W u α * sliceTangentVec4 Φ₀ 1 u β)
      (fun β _ => ((hd_gcomp α β).mul (hd_W α)).mul (hd_V₁ β)) 1]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [pderiv4_mul (f₁ := fun u => g_K (Φ₀ u) α β * W u α)
        (f₂ := fun u => sliceTangentVec4 Φ₀ 1 u β)
        ((hd_gcomp α β).mul (hd_W α)) (hd_V₁ β) 1,
      pderiv4_mul (f₁ := fun u => g_K (Φ₀ u) α β) (f₂ := fun u => W u α)
        (hd_gcomp α β) (hd_W α) 1, hp_gcomp α β]
    dsimp [V₁]; ring
  -- Lowered Christoffel contraction `2 * ∑ σ, g_K (Φ₀ p) μ σ * Γ^σ_{αβ} = ∂_α g_{βμ} + ∂_β g_{αμ} - ∂_μ g_{αβ}`:
  have hG_inv : g_K (Φ₀ p) * (g_K (Φ₀ p))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hgK_det _ hΦp_mem))
  have hsym_p : (g_K (Φ₀ p)).IsSymm := hgK_symm _ hΦp_mem
  have hchris_low : ∀ μ : Fin 4,
      2 * (∑ σ : Fin 4, g_K (Φ₀ p) μ σ *
        (∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g_K (Φ₀ p) σ α β * V₁ α * V₁ β)) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        (2 * pderiv4 α (fun z => g_K z μ β) (Φ₀ p) -
          pderiv4 μ (fun z => g_K z α β) (Φ₀ p)) * V₁ α * V₁ β := by
    intro μ
    have h1 : ∀ σ α β : Fin 4,
        2 * (g_K (Φ₀ p) μ σ * (christoffel4 g_K (Φ₀ p) σ α β * V₁ α * V₁ β)) =
        ∑ ρ : Fin 4, (g_K (Φ₀ p) μ σ * (g_K (Φ₀ p))⁻¹ σ ρ) *
          ((pderiv4 α (fun z => g_K z β ρ) (Φ₀ p) +
            pderiv4 β (fun z => g_K z α ρ) (Φ₀ p) -
            pderiv4 ρ (fun z => g_K z α β) (Φ₀ p)) * V₁ α * V₁ β) := by
      intro σ α β
      unfold christoffel4
      have hpull :
          2 * (g_K (Φ₀ p) μ σ * (((1 / 2 : ℝ) * ∑ ρ : Fin 4,
            (g_K (Φ₀ p))⁻¹ σ ρ *
              (pderiv4 α (fun z => g_K z β ρ) (Φ₀ p) +
                pderiv4 β (fun z => g_K z α ρ) (Φ₀ p) -
                pderiv4 ρ (fun z => g_K z α β) (Φ₀ p))) * V₁ α * V₁ β)) =
          g_K (Φ₀ p) μ σ * ((∑ ρ : Fin 4,
            (g_K (Φ₀ p))⁻¹ σ ρ *
              (pderiv4 α (fun z => g_K z β ρ) (Φ₀ p) +
                pderiv4 β (fun z => g_K z α ρ) (Φ₀ p) -
                pderiv4 ρ (fun z => g_K z α β) (Φ₀ p))) * (V₁ α * V₁ β)) := by ring
      rw [hpull, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => by ring
    calc 2 * (∑ σ : Fin 4, g_K (Φ₀ p) μ σ *
            (∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g_K (Φ₀ p) σ α β * V₁ α * V₁ β))
        = ∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4,
            2 * (g_K (Φ₀ p) μ σ * (christoffel4 g_K (Φ₀ p) σ α β * V₁ α * V₁ β)) := by
            rw [Finset.mul_sum]
            trans ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              2 * (g_K (Φ₀ p) μ σ * (christoffel4 g_K (Φ₀ p) σ α β * V₁ α * V₁ β))
            · refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
            (∑ σ : Fin 4, g_K (Φ₀ p) μ σ * (g_K (Φ₀ p))⁻¹ σ ρ) *
              ((pderiv4 α (fun z => g_K z β ρ) (Φ₀ p) +
                pderiv4 β (fun z => g_K z α ρ) (Φ₀ p) -
                pderiv4 ρ (fun z => g_K z α β) (Φ₀ p)) * V₁ α * V₁ β) := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ρ _ => by rw [← Finset.sum_mul]
      _ = ∑ α : Fin 4, ∑ β : Fin 4,
            (pderiv4 α (fun z => g_K z β μ) (Φ₀ p) +
             pderiv4 β (fun z => g_K z α μ) (Φ₀ p) -
             pderiv4 μ (fun z => g_K z α β) (Φ₀ p)) * V₁ α * V₁ β := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            have hkr : ∀ ρ : Fin 4,
                (∑ σ : Fin 4, g_K (Φ₀ p) μ σ * (g_K (Φ₀ p))⁻¹ σ ρ) =
                  if μ = ρ then 1 else 0 := fun ρ => by
              have hm := congr_fun (congr_fun hG_inv μ) ρ
              simpa [Matrix.mul_apply, Matrix.one_apply] using hm
            simp_rw [hkr]
            simp
      _ = ∑ α : Fin 4, ∑ β : Fin 4,
            (2 * pderiv4 α (fun z => g_K z μ β) (Φ₀ p) -
              pderiv4 μ (fun z => g_K z α β) (Φ₀ p)) * V₁ α * V₁ β := by
            have hsym_der : ∀ r a b : Fin 4,
                pderiv4 r (fun z => g_K z b a) (Φ₀ p) =
                  pderiv4 r (fun z => g_K z a b) (Φ₀ p) := fun r a b => by
              refine pderiv4_eq_of_eventuallyEq ?_ r
              filter_upwards [hUK.mem_nhds hΦp_mem] with z hz
              exact (hgK_symm z hz).apply a b
            have hswap : (∑ α : Fin 4, ∑ β : Fin 4,
                  pderiv4 β (fun z => g_K z α μ) (Φ₀ p) * V₁ α * V₁ β) =
                ∑ α : Fin 4, ∑ β : Fin 4,
                  pderiv4 α (fun z => g_K z μ β) (Φ₀ p) * V₁ α * V₁ β := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
              rw [hsym_der α β μ]; ring
            calc ∑ α : Fin 4, ∑ β : Fin 4,
                  (pderiv4 α (fun z => g_K z β μ) (Φ₀ p) +
                   pderiv4 β (fun z => g_K z α μ) (Φ₀ p) -
                   pderiv4 μ (fun z => g_K z α β) (Φ₀ p)) * V₁ α * V₁ β
                = (∑ α : Fin 4, ∑ β : Fin 4,
                    pderiv4 α (fun z => g_K z μ β) (Φ₀ p) * V₁ α * V₁ β) +
                  (∑ α : Fin 4, ∑ β : Fin 4,
                    pderiv4 β (fun z => g_K z α μ) (Φ₀ p) * V₁ α * V₁ β) -
                  (∑ α : Fin 4, ∑ β : Fin 4,
                    pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ α * V₁ β) := by
                    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
                    congr 1; congr 1
                    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
                    rw [hsym_der α β μ]
              _ = ∑ α : Fin 4, ∑ β : Fin 4,
                    (2 * pderiv4 α (fun z => g_K z μ β) (Φ₀ p) -
                      pderiv4 μ (fun z => g_K z α β) (Φ₀ p)) * V₁ α * V₁ β := by
                    rw [hswap]
                    simp only [sub_mul, two_mul, add_mul, Finset.sum_sub_distrib,
                      Finset.sum_add_distrib]
  -- Contract `hacc : covAccel1Vec4 g_K Φ₀ p = κ • V₁` with `2 * ∑ μ, W p μ * g_K (Φ₀ p) μ σ`:
  have hacc_σ : ∀ σ : Fin 4,
      pderiv4 1 (fun u => sliceTangentVec4 Φ₀ 1 u σ) p =
        κ * V₁ σ - ∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g_K (Φ₀ p) σ α β * V₁ α * V₁ β := by
    intro σ
    have hσ := congr_arg (fun v : Vec4 => v σ) hacc
    simp only [covAccel1Vec4, hpp, PiLp.smul_apply, smul_eq_mul] at hσ
    dsimp only [V₁] at hσ ⊢
    linarith
  have hV1_term :
      2 * (∑ α : Fin 4, ∑ β : Fin 4,
        g_K (Φ₀ p) α β * W p α * pderiv4 1 (fun u => sliceTangentVec4 Φ₀ 1 u β) p) =
      2 * κ * f_W p -
        ∑ μ : Fin 4, W p μ *
          (∑ α : Fin 4, ∑ β : Fin 4,
            (2 * pderiv4 α (fun z => g_K z μ β) (Φ₀ p) -
              pderiv4 μ (fun z => g_K z α β) (Φ₀ p)) * V₁ α * V₁ β) := by
    have hsub1 :
        2 * (∑ μ : Fin 4, ∑ σ : Fin 4,
          g_K (Φ₀ p) μ σ * W p μ * pderiv4 1 (fun u => sliceTangentVec4 Φ₀ 1 u σ) p) =
        2 * κ * (∑ μ : Fin 4, ∑ σ : Fin 4, g_K (Φ₀ p) μ σ * W p μ * V₁ σ) -
          ∑ μ : Fin 4, W p μ *
            (2 * (∑ σ : Fin 4, g_K (Φ₀ p) μ σ *
              (∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g_K (Φ₀ p) σ α β * V₁ α * V₁ β))) := by
      simp_rw [hacc_σ]
      rw [Finset.mul_sum, Finset.mul_sum]
      trans (∑ μ : Fin 4, ∑ σ : Fin 4, 2 * κ * (g_K (Φ₀ p) μ σ * W p μ * V₁ σ)) -
        (∑ μ : Fin 4, ∑ σ : Fin 4, W p μ * (2 * (g_K (Φ₀ p) μ σ *
          (∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g_K (Φ₀ p) σ α β * V₁ α * V₁ β))))
      · rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun σ _ => by ring
      · congr 1
        · refine Finset.sum_congr rfl fun μ _ => by rw [Finset.mul_sum]
        · refine Finset.sum_congr rfl fun μ _ => by rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsub1]
    simp_rw [hchris_low]
    have hfW_p : f_W p = ∑ μ : Fin 4, ∑ σ : Fin 4, g_K (Φ₀ p) μ σ * W p μ * V₁ σ := by
      simp [f_W, slicePair4, bilinForm4, hpp, V₁]
    rw [hfW_p]
  rw [hpfW]
  -- Expand `2 * pderiv4 1 f_W p` and substitute `hV1_term`:
  have hexp :
      2 * (∑ α : Fin 4, ∑ β : Fin 4,
        ((∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ μ) * W p α * V₁ β +
         g_K (Φ₀ p) α β * pderiv4 1 (fun u => W u α) p * V₁ β +
         g_K (Φ₀ p) α β * W p α * pderiv4 1 (fun u => sliceTangentVec4 Φ₀ 1 u β) p)) =
      2 * (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4,
        pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ μ * W p α * V₁ β) +
      2 * (∑ α : Fin 4, ∑ β : Fin 4,
        g_K (Φ₀ p) α β * pderiv4 1 (fun u => W u α) p * V₁ β) +
      2 * (∑ α : Fin 4, ∑ β : Fin 4,
        g_K (Φ₀ p) α β * W p α * pderiv4 1 (fun u => sliceTangentVec4 Φ₀ 1 u β) p) := by
    simp only [Finset.sum_add_distrib, Finset.sum_mul]
    ring
  rw [mul_sub, hexp, hV1_term]
  have hreidx1 :
      2 * (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4,
        pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ μ * W p α * V₁ β) =
      ∑ μ : Fin 4, W p μ *
        (∑ α : Fin 4, ∑ β : Fin 4,
          2 * pderiv4 α (fun z => g_K z μ β) (Φ₀ p) * V₁ α * V₁ β) := by
    calc 2 * (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4,
            pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ μ * W p α * V₁ β)
        = ∑ α : Fin 4, ∑ μ : Fin 4, ∑ β : Fin 4,
            2 * (pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ μ * W p α * V₁ β) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun μ _ => Finset.mul_sum _ _ _
      _ = ∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            W p μ * (2 * pderiv4 α (fun z => g_K z μ β) (Φ₀ p) * V₁ α * V₁ β) := by
            refine Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ μ : Fin 4, W p μ *
            (∑ α : Fin 4, ∑ β : Fin 4,
              2 * pderiv4 α (fun z => g_K z μ β) (Φ₀ p) * V₁ α * V₁ β) := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => by rw [Finset.mul_sum]
  have hsplitD :
      (∑ μ : Fin 4, W p μ *
        (∑ α : Fin 4, ∑ β : Fin 4,
          (2 * pderiv4 α (fun z => g_K z μ β) (Φ₀ p) -
            pderiv4 μ (fun z => g_K z α β) (Φ₀ p)) * V₁ α * V₁ β)) =
      (∑ μ : Fin 4, W p μ *
        (∑ α : Fin 4, ∑ β : Fin 4,
          2 * pderiv4 α (fun z => g_K z μ β) (Φ₀ p) * V₁ α * V₁ β)) -
      (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * W p μ * V₁ α * V₁ β) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => by ring
  rw [hreidx1, hsplitD]
  ring

/-! #### 2A.2. Pointwise `u`-Taylor Extraction & Polynomial Pullback Perturbations -/

/-- Order-1 `u`-Taylor extraction: if `f` is `C^1` on open `S` and `f w = (w 0) * Q w` on `S` with
`Q` continuous at `p` (`p ∈ S`, `p 0 = 0`), then `f p = 0` and `pderiv4 0 f p = Q p`. -/
lemma pderiv4_zero_of_eq_coord0_mul {S : Set Vec4} (hS : IsOpen S)
    {f Q : Vec4 → ℝ} (hf : ContDiffOn ℝ 1 f S)
    {p : Vec4} (hp : p ∈ S) (hp0 : p 0 = 0)
    (hQ : ContinuousAt Q p)
    (heq : ∀ w ∈ S, f w = (w 0) * Q w) :
    f p = 0 ∧ pderiv4 0 f p = Q p := by
  have hfp : f p = 0 := by rw [heq p hp, hp0, zero_mul]
  refine ⟨hfp, ?_⟩
  have hdf : DifferentiableAt ℝ f p :=
    (hf.contDiffAt (hS.mem_nhds hp)).differentiableAt one_ne_zero
  refine pderiv4_eq_of_hasDerivAt hdf ?_
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc_pos
  let pt : ℝ → Vec4 := fun t => p + t • basisVec4 0
  have hpt_cont : Continuous pt := continuous_const.add (continuous_id.smul continuous_const)
  have hpt0 : pt 0 = p := by simp [pt]
  have hcont_t : ContinuousAt (Q ∘ pt) 0 :=
    ContinuousAt.comp (by rw [hpt0]; exact hQ) hpt_cont.continuousAt
  have hevS : ∀ᶠ t : ℝ in 𝓝 0, pt t ∈ S :=
    hpt_cont.continuousAt.eventually (by rw [hpt0]; exact hS.mem_nhds hp)
  have hevQ : ∀ᶠ t : ℝ in 𝓝 0, ‖Q (pt t) - Q p‖ < c :=
    (Metric.tendsto_nhds.mp hcont_t.tendsto c hc_pos).mono fun t ht => by
      rw [dist_eq_norm, Function.comp_apply, Function.comp_apply, hpt0] at ht
      exact ht
  filter_upwards [hevS, hevQ] with t htS htQ
  change ‖f (pt (0 + t)) - f (pt 0) - t • Q p‖ ≤ c * ‖t‖
  rw [zero_add, hpt0, hfp, sub_zero, smul_eq_mul]
  have ht0 : (pt t) 0 = t := by simp [pt, hp0, basisVec4_apply]
  rw [heq _ htS, ht0]
  have hsub : t * Q (pt t) - t * Q p = t * (Q (pt t) - Q p) := by ring
  rw [hsub, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt htQ) (norm_nonneg t)

/-- Order-2 `u`-Taylor extraction: if `f` is `C^2` on open `S` and
`f w = (1 / 2) * (w 0)^2 * Q w` on `S` with `Q` continuous at `p` (`p ∈ S`, `p 0 = 0`), then
`f p = 0`, `pderiv4 0 f p = 0`, and `pderiv4 0 (pderiv4 0 f) p = Q p`. -/
lemma pderiv4_zero_two_of_eq_half_sq_mul {S : Set Vec4} (hS : IsOpen S)
    {f Q : Vec4 → ℝ} (hf : ContDiffOn ℝ 2 f S)
    {p : Vec4} (hp : p ∈ S) (hp0 : p 0 = 0)
    (hQ : ContinuousAt Q p)
    (heq : ∀ w ∈ S, f w = (1 / 2 : ℝ) * (w 0) ^ 2 * Q w) :
    f p = 0 ∧ pderiv4 0 f p = 0 ∧ pderiv4 0 (pderiv4 0 f) p = Q p := by
  have hf1 : ContDiffOn ℝ 1 f S := hf.of_le (by norm_num)
  have hQ1_cont : ContinuousAt (fun w : Vec4 => (1 / 2 : ℝ) * (w 0) * Q w) p :=
    ((continuousAt_const.mul (coordCLM4 0).continuous.continuousAt).mul hQ)
  obtain ⟨hfp, hp1⟩ := pderiv4_zero_of_eq_coord0_mul hS hf1 hp hp0 hQ1_cont
    (fun w hw => by rw [heq w hw]; ring)
  simp only [hp0, mul_zero, zero_mul] at hp1
  refine ⟨hfp, hp1, ?_⟩
  have hpf_cd : ContDiffOn ℝ 1 (pderiv4 0 f) S := by
    simpa using contDiffOn_pderiv4_of_open 1 0 hS (by simpa using hf)
  set d₂ := pderiv4 0 (pderiv4 0 f) p
  let pt : ℝ → Vec4 := fun t => p + t • basisVec4 0
  have hpt_cont : Continuous pt := continuous_const.add (continuous_id.smul continuous_const)
  have hpt0 : pt 0 = p := by simp [pt]
  let γ : ℝ → ℝ := f ∘ pt
  let γ₁ : ℝ → ℝ := (pderiv4 0 f) ∘ pt
  have hγ0 : γ 0 = 0 := by simp [γ, hpt0, hfp]
  have hγ₁0 : γ₁ 0 = 0 := by simp [γ₁, hpt0, hp1]
  have hevS : ∀ᶠ t : ℝ in 𝓝 0, pt t ∈ S :=
    hpt_cont.continuousAt.eventually (by rw [hpt0]; exact hS.mem_nhds hp)
  have hd_γ₁ : HasDerivAt γ₁ d₂ 0 := by
    have hd : DifferentiableAt ℝ (pderiv4 0 f) (pt 0) := by
      rw [hpt0]; exact (hpf_cd.contDiffAt (hS.mem_nhds hp)).differentiableAt one_ne_zero
    have hline : HasDerivAt pt (basisVec4 0) 0 := by
      simpa [pt] using (hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0) |>.const_add p
    have hc : HasDerivAt ((pderiv4 0 f) ∘ pt) (fderiv ℝ (pderiv4 0 f) (pt 0) (basisVec4 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 hd.hasFDerivAt hline
    exact hc.congr_deriv (by rw [hpt0]; rfl)
  have hcont_Qt : ContinuousAt (Q ∘ pt) 0 :=
    ContinuousAt.comp (by rw [hpt0]; exact hQ) hpt_cont.continuousAt
  by_contra hne
  have hpos : 0 < |(1 / 2 : ℝ) * (d₂ - Q p)| :=
    abs_pos.mpr (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne))
  set ε := |(1 / 2 : ℝ) * (d₂ - Q p)|
  have hev1 : ∀ᶠ s : ℝ in 𝓝 0, ‖γ₁ s - s * d₂‖ ≤ (ε / 3) * ‖s‖ := by
    have ho := (hasDerivAt_iff_isLittleO_nhds_zero.mp hd_γ₁)
    have h := Asymptotics.isLittleO_iff.mp ho (by positivity : 0 < ε / 3)
    filter_upwards [h] with s hs
    simpa [hγ₁0, smul_eq_mul] using hs
  have hev2 : ∀ᶠ t : ℝ in 𝓝 0, |Q (pt t) - Q p| < 2 * (ε / 3) := by
    filter_upwards [Metric.tendsto_nhds.mp hcont_Qt.tendsto (2 * (ε / 3)) (by positivity)]
      with t ht
    rw [Real.dist_eq, Function.comp_apply, Function.comp_apply, hpt0] at ht
    exact ht
  rcases Metric.eventually_nhds_iff.mp (hevS.and (hev1.and hev2)) with ⟨δ, hδ_pos, hδ⟩
  set t := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have ht_lt : t < δ := half_lt_self hδ_pos
  let g : ℝ → ℝ := fun s => γ s - (1 / 2 : ℝ) * s ^ 2 * d₂
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (γ₁ s - s * d₂) s := by
    intro s hs
    have hs_dist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt hs.2 ht_lt
    have hsS : pt s ∈ S := (hδ hs_dist).1
    have hdf_s : DifferentiableAt ℝ f (pt s) :=
      (hf1.contDiffAt (hS.mem_nhds hsS)).differentiableAt one_ne_zero
    have hline_s : HasDerivAt pt (basisVec4 0) s := by
      simpa [pt] using (hasDerivAt_id s).smul_const (basisVec4 0) |>.const_add p
    have hdγ_s : HasDerivAt γ (γ₁ s) s :=
      HasFDerivAt.comp_hasDerivAt s hdf_s.hasFDerivAt hline_s
    have hpoly_s : HasDerivAt (fun r : ℝ => (1 / 2 : ℝ) * r ^ 2 * d₂) (s * d₂) s := by
      have h1 := ((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).mul_const d₂
      convert h1 using 1; ring
    exact hdγ_s.sub hpoly_s
  have hg_bound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖γ₁ s - s * d₂‖ ≤ (ε / 3) * t := by
    intro s hs
    have hs_dist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt hs.2 ht_lt
    calc ‖γ₁ s - s * d₂‖ ≤ (ε / 3) * ‖s‖ := (hδ hs_dist).2.1
      _ = (ε / 3) * s := by rw [Real.norm_of_nonneg hs.1]
      _ ≤ (ε / 3) * t := mul_le_mul_of_nonneg_left hs.2 (by positivity)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hg_deriv s hs).hasDerivWithinAt) hg_bound
    (convex_Icc 0 t) (Set.left_mem_Icc.mpr ht_pos.le) (Set.right_mem_Icc.mpr ht_pos.le)
  have hg0 : g 0 = 0 := by simp [g, hγ0]
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt
  have htS : pt t ∈ S := (hδ ht_dist).1
  have hpt_t0 : (pt t) 0 = t := by simp [pt, hp0, basisVec4_apply]
  have hgt : g t = (1 / 2 : ℝ) * t ^ 2 * (Q (pt t) - d₂) := by
    dsimp [g, γ]
    rw [heq (pt t) htS, hpt_t0]; ring
  rw [hg0, sub_zero, sub_zero, hgt, Real.norm_of_nonneg ht_pos.le] at hmvt
  have hmvt' : |(1 / 2 : ℝ) * (Q (pt t) - d₂)| * t ^ 2 ≤ (ε / 3) * t ^ 2 := by
    have h1 : ‖(1 / 2 : ℝ) * t ^ 2 * (Q (pt t) - d₂)‖ =
        |(1 / 2 : ℝ) * (Q (pt t) - d₂)| * t ^ 2 := by
      have hr : (1 / 2 : ℝ) * t ^ 2 * (Q (pt t) - d₂) =
          ((1 / 2 : ℝ) * (Q (pt t) - d₂)) * t ^ 2 := by ring
      rw [hr, Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos ht_pos)]
    linarith
  have hle1 : |(1 / 2 : ℝ) * (Q (pt t) - d₂)| ≤ ε / 3 :=
    le_of_mul_le_mul_right hmvt' (sq_pos_of_pos ht_pos)
  have hlt2 : |(1 / 2 : ℝ) * (Q (pt t) - Q p)| < ε / 3 := by
    have h2 := (hδ ht_dist).2.2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have htri : ε ≤ |(1 / 2 : ℝ) * (Q (pt t) - d₂)| + |(1 / 2 : ℝ) * (Q (pt t) - Q p)| := by
    dsimp [ε]
    have hsplit : (1 / 2 : ℝ) * (d₂ - Q p) =
        -((1 / 2 : ℝ) * (Q (pt t) - d₂)) + (1 / 2 : ℝ) * (Q (pt t) - Q p) := by ring
    rw [hsplit]
    simpa [abs_neg] using abs_add_le (-((1 / 2 : ℝ) * (Q (pt t) - d₂)))
      ((1 / 2 : ℝ) * (Q (pt t) - Q p))
  linarith

/-- Order-3 `u`-Taylor extraction: if `f` is `C^3` on open `S` and
`f w = (1 / 6) * (w 0)^3 * Q w` on `S` with `Q` continuous at `p` (`p ∈ S`, `p 0 = 0`), then
`f p = 0`, `pderiv4 0 f p = 0`, `pderiv4 0 (pderiv4 0 f) p = 0`, and
`pderiv4 0 (pderiv4 0 (pderiv4 0 f)) p = Q p`. -/
lemma pderiv4_zero_three_of_eq_sixth_cube_mul {S : Set Vec4} (hS : IsOpen S)
    {f Q : Vec4 → ℝ} (hf : ContDiffOn ℝ 3 f S)
    {p : Vec4} (hp : p ∈ S) (hp0 : p 0 = 0)
    (hQ : ContinuousAt Q p)
    (heq : ∀ w ∈ S, f w = (1 / 6 : ℝ) * (w 0) ^ 3 * Q w) :
    f p = 0 ∧ pderiv4 0 f p = 0 ∧ pderiv4 0 (pderiv4 0 f) p = 0 ∧
    pderiv4 0 (pderiv4 0 (pderiv4 0 f)) p = Q p := by
  have hf2 : ContDiffOn ℝ 2 f S := hf.of_le (by norm_num)
  have hf1 : ContDiffOn ℝ 1 f S := hf.of_le (by norm_num)
  have hQ2_cont : ContinuousAt (fun w : Vec4 => (1 / 3 : ℝ) * (w 0) * Q w) p :=
    ((continuousAt_const.mul (coordCLM4 0).continuous.continuousAt).mul hQ)
  obtain ⟨hfp, hp1, hp2⟩ := pderiv4_zero_two_of_eq_half_sq_mul hS hf2 hp hp0 hQ2_cont
    (fun w hw => by rw [heq w hw]; ring)
  simp only [hp0, mul_zero, zero_mul] at hp2
  refine ⟨hfp, hp1, hp2, ?_⟩
  have hpf2_cd : ContDiffOn ℝ 2 (pderiv4 0 f) S := by
    simpa using contDiffOn_pderiv4_of_open 2 0 hS (by simpa using hf)
  have hpf1_cd : ContDiffOn ℝ 1 (pderiv4 0 f) S := hpf2_cd.of_le (by norm_num)
  have hppf_cd : ContDiffOn ℝ 1 (pderiv4 0 (pderiv4 0 f)) S := by
    simpa using contDiffOn_pderiv4_of_open 1 0 hS (by simpa using hpf2_cd)
  set d₃ := pderiv4 0 (pderiv4 0 (pderiv4 0 f)) p
  let pt : ℝ → Vec4 := fun t => p + t • basisVec4 0
  have hpt_cont : Continuous pt := continuous_const.add (continuous_id.smul continuous_const)
  have hpt0 : pt 0 = p := by simp [pt]
  let γ : ℝ → ℝ := f ∘ pt
  let γ₁ : ℝ → ℝ := (pderiv4 0 f) ∘ pt
  let γ₂ : ℝ → ℝ := (pderiv4 0 (pderiv4 0 f)) ∘ pt
  have hγ0 : γ 0 = 0 := by simp [γ, hpt0, hfp]
  have hγ₁0 : γ₁ 0 = 0 := by simp [γ₁, hpt0, hp1]
  have hγ₂0 : γ₂ 0 = 0 := by simp [γ₂, hpt0, hp2]
  have hevS : ∀ᶠ t : ℝ in 𝓝 0, pt t ∈ S :=
    hpt_cont.continuousAt.eventually (by rw [hpt0]; exact hS.mem_nhds hp)
  have hd_γ₂ : HasDerivAt γ₂ d₃ 0 := by
    have hd : DifferentiableAt ℝ (pderiv4 0 (pderiv4 0 f)) (pt 0) := by
      rw [hpt0]; exact (hppf_cd.contDiffAt (hS.mem_nhds hp)).differentiableAt one_ne_zero
    have hline : HasDerivAt pt (basisVec4 0) 0 := by
      simpa [pt] using (hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0) |>.const_add p
    have hc : HasDerivAt ((pderiv4 0 (pderiv4 0 f)) ∘ pt)
        (fderiv ℝ (pderiv4 0 (pderiv4 0 f)) (pt 0) (basisVec4 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 hd.hasFDerivAt hline
    exact hc.congr_deriv (by rw [hpt0]; rfl)
  have hcont_Qt : ContinuousAt (Q ∘ pt) 0 :=
    ContinuousAt.comp (by rw [hpt0]; exact hQ) hpt_cont.continuousAt
  by_contra hne
  have hpos : 0 < |(1 / 6 : ℝ) * (d₃ - Q p)| :=
    abs_pos.mpr (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne))
  set ε := |(1 / 6 : ℝ) * (d₃ - Q p)|
  have hev1 : ∀ᶠ s : ℝ in 𝓝 0, ‖γ₂ s - s * d₃‖ ≤ (ε / 3) * ‖s‖ := by
    have ho := (hasDerivAt_iff_isLittleO_nhds_zero.mp hd_γ₂)
    have h := Asymptotics.isLittleO_iff.mp ho (by positivity : 0 < ε / 3)
    filter_upwards [h] with s hs
    simpa [hγ₂0, smul_eq_mul] using hs
  have hev2 : ∀ᶠ t : ℝ in 𝓝 0, |Q (pt t) - Q p| < 6 * (ε / 3) := by
    filter_upwards [Metric.tendsto_nhds.mp hcont_Qt.tendsto (6 * (ε / 3)) (by positivity)]
      with t ht
    rw [Real.dist_eq, Function.comp_apply, Function.comp_apply, hpt0] at ht
    exact ht
  rcases Metric.eventually_nhds_iff.mp (hevS.and (hev1.and hev2)) with ⟨δ, hδ_pos, hδ⟩
  set t := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have ht_lt : t < δ := half_lt_self hδ_pos
  let g₁ : ℝ → ℝ := fun r => γ₁ r - (1 / 2 : ℝ) * r ^ 2 * d₃
  let g : ℝ → ℝ := fun s => γ s - (1 / 6 : ℝ) * s ^ 3 * d₃
  have hg₁_deriv : ∀ r ∈ Set.Icc (0 : ℝ) t, HasDerivAt g₁ (γ₂ r - r * d₃) r := by
    intro r hr
    have hr_dist : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; exact lt_of_le_of_lt hr.2 ht_lt
    have hrS : pt r ∈ S := (hδ hr_dist).1
    have hd1_r : DifferentiableAt ℝ (pderiv4 0 f) (pt r) :=
      (hpf1_cd.contDiffAt (hS.mem_nhds hrS)).differentiableAt one_ne_zero
    have hline_r : HasDerivAt pt (basisVec4 0) r := by
      simpa [pt] using (hasDerivAt_id r).smul_const (basisVec4 0) |>.const_add p
    have hdγ₁_r : HasDerivAt γ₁ (γ₂ r) r :=
      HasFDerivAt.comp_hasDerivAt r hd1_r.hasFDerivAt hline_r
    have hpoly_r : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2 * d₃) (r * d₃) r := by
      have h1 := ((hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ)).mul_const d₃
      convert h1 using 1; ring
    exact hdγ₁_r.sub hpoly_r
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (g₁ s) s := by
    intro s hs
    have hs_dist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact lt_of_le_of_lt hs.2 ht_lt
    have hsS : pt s ∈ S := (hδ hs_dist).1
    have hdf_s : DifferentiableAt ℝ f (pt s) :=
      (hf1.contDiffAt (hS.mem_nhds hsS)).differentiableAt one_ne_zero
    have hline_s : HasDerivAt pt (basisVec4 0) s := by
      simpa [pt] using (hasDerivAt_id s).smul_const (basisVec4 0) |>.const_add p
    have hdγ_s : HasDerivAt γ (γ₁ s) s :=
      HasFDerivAt.comp_hasDerivAt s hdf_s.hasFDerivAt hline_s
    have hpoly_s : HasDerivAt (fun x : ℝ => (1 / 6 : ℝ) * x ^ 3 * d₃)
        ((1 / 2 : ℝ) * s ^ 2 * d₃) s := by
      have h1 := ((hasDerivAt_pow 3 s).const_mul (1 / 6 : ℝ)).mul_const d₃
      convert h1 using 1; ring
    exact hdγ_s.sub hpoly_s
  have hg₁_bound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖g₁ s‖ ≤ (ε / 3) * t ^ 2 := by
    intro s hs
    have hsub : Set.Icc (0 : ℝ) s ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc_right hs.2
    have hbd_r : ∀ r ∈ Set.Icc (0 : ℝ) s, ‖γ₂ r - r * d₃‖ ≤ (ε / 3) * t := by
      intro r hr
      have hr_dist : dist r 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
        exact lt_of_le_of_lt (le_trans hr.2 hs.2) ht_lt
      calc ‖γ₂ r - r * d₃‖ ≤ (ε / 3) * ‖r‖ := (hδ hr_dist).2.1
        _ = (ε / 3) * r := by rw [Real.norm_of_nonneg hr.1]
        _ ≤ (ε / 3) * t := mul_le_mul_of_nonneg_left (le_trans hr.2 hs.2)
            (by positivity)
    have hm1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hg₁_deriv r (hsub hr)).hasDerivWithinAt) hbd_r
      (convex_Icc 0 s) (Set.left_mem_Icc.mpr hs.1) (Set.right_mem_Icc.mpr hs.1)
    have hg₁0 : g₁ 0 = 0 := by simp [g₁, hγ₁0]
    rw [hg₁0, sub_zero, sub_zero, Real.norm_of_nonneg hs.1] at hm1
    calc ‖g₁ s‖ ≤ (ε / 3) * t * s := hm1
      _ ≤ (ε / 3) * t * t := mul_le_mul_of_nonneg_left hs.2 (by positivity)
      _ = (ε / 3) * t ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hg_deriv s hs).hasDerivWithinAt) hg₁_bound
    (convex_Icc 0 t) (Set.left_mem_Icc.mpr ht_pos.le) (Set.right_mem_Icc.mpr ht_pos.le)
  have hg0 : g 0 = 0 := by simp [g, hγ0]
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt
  have htS : pt t ∈ S := (hδ ht_dist).1
  have hpt_t0 : (pt t) 0 = t := by simp [pt, hp0, basisVec4_apply]
  have hgt : g t = (1 / 6 : ℝ) * t ^ 3 * (Q (pt t) - d₃) := by
    dsimp [g, γ]
    rw [heq (pt t) htS, hpt_t0]; ring
  rw [hg0, sub_zero, sub_zero, hgt, Real.norm_of_nonneg ht_pos.le] at hmvt
  have ht3_pos : 0 < t ^ 3 := pow_pos ht_pos 3
  have hmvt' : |(1 / 6 : ℝ) * (Q (pt t) - d₃)| * t ^ 3 ≤ (ε / 3) * t ^ 3 := by
    have h1 : ‖(1 / 6 : ℝ) * t ^ 3 * (Q (pt t) - d₃)‖ =
        |(1 / 6 : ℝ) * (Q (pt t) - d₃)| * t ^ 3 := by
      have hr : (1 / 6 : ℝ) * t ^ 3 * (Q (pt t) - d₃) =
          ((1 / 6 : ℝ) * (Q (pt t) - d₃)) * t ^ 3 := by ring
      rw [hr, Real.norm_eq_abs, abs_mul, abs_of_pos ht3_pos]
    linarith
  have hle1 : |(1 / 6 : ℝ) * (Q (pt t) - d₃)| ≤ ε / 3 :=
    le_of_mul_le_mul_right hmvt' ht3_pos
  have hlt2 : |(1 / 6 : ℝ) * (Q (pt t) - Q p)| < ε / 3 := by
    have h2 := (hδ ht_dist).2.2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    linarith
  have htri : ε ≤ |(1 / 6 : ℝ) * (Q (pt t) - d₃)| + |(1 / 6 : ℝ) * (Q (pt t) - Q p)| := by
    dsimp [ε]
    have hsplit : (1 / 6 : ℝ) * (d₃ - Q p) =
        -((1 / 6 : ℝ) * (Q (pt t) - d₃)) + (1 / 6 : ℝ) * (Q (pt t) - Q p) := by ring
    rw [hsplit]
    simpa [abs_neg] using abs_add_le (-((1 / 6 : ℝ) * (Q (pt t) - d₃)))
      ((1 / 6 : ℝ) * (Q (pt t) - Q p))
  linarith

/-- Convex-segment FTC factorization: for `F` `C^1` on convex open `U_K` and
`Ψ₂ w = Ψ₁ w + (a w) • W (projH4 w)` mapping `S` into `U_K` with `a p = 0`,
`F (Ψ₂ w) - F (Ψ₁ w) = (a w) * G_F w` on `S`, where `G_F` is continuous at `p` and
`G_F p = ∑ μ, pderiv4 μ F (Ψ₁ p) * W (projH4 p) μ`. -/
lemma segment_ftc_factor4 {U_K S : Set Vec4} (hUK : IsOpen U_K) (hUK_conv : Convex ℝ U_K)
    {F : Vec4 → ℝ} (hF : ContDiffOn ℝ 1 F U_K)
    {Ψ₁ W : Vec4 → Vec4} {a : Vec4 → ℝ}
    (hmaps₁ : MapsTo Ψ₁ S U_K)
    (hmaps₂ : MapsTo (fun w => Ψ₁ w + (a w) • W (projH4 w)) S U_K)
    {p : Vec4} (hp : p ∈ S) (hap : a p = 0)
    (hΨ₁_cont : ContinuousAt Ψ₁ p)
    (ha_cont : ContinuousAt a p)
    (hW_cont : ContinuousAt (fun w => W (projH4 w)) p) :
    ∃ G_F : Vec4 → ℝ,
      (∀ w ∈ S, F (Ψ₁ w + (a w) • W (projH4 w)) - F (Ψ₁ w) = (a w) * G_F w) ∧
      ContinuousAt G_F p ∧
      G_F p = ∑ μ : Fin 4, pderiv4 μ F (Ψ₁ p) * W (projH4 p) μ := by
  let Ψ₂ : Vec4 → Vec4 := fun w => Ψ₁ w + (a w) • W (projH4 w)
  have hΨ₂_cont : ContinuousAt Ψ₂ p := hΨ₁_cont.add (ha_cont.smul hW_cont)
  have hΨ₂_p : Ψ₂ p = Ψ₁ p := by simp [Ψ₂, hap]
  have hpF_cont : ∀ μ : Fin 4, ContinuousOn (pderiv4 μ F) U_K := fun μ =>
    (contDiffOn_pderiv4_of_open 0 μ hUK (by simpa using hF)).continuousOn
  let I_μ : Fin 4 → Vec4 → ℝ := fun μ w =>
    ∫ t in (0 : ℝ)..1, pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w)
  let G_F : Vec4 → ℝ := fun w => ∑ μ : Fin 4, W (projH4 w) μ * I_μ μ w
  have hseg_mem : ∀ w ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • Ψ₁ w + t • Ψ₂ w ∈ U_K := by
    intro w hw t ht
    exact hUK_conv (hmaps₁ hw) (hmaps₂ hw) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  refine ⟨G_F, fun w hw => ?_, ?_, ?_⟩
  · let γ : ℝ → ℝ := fun t => F ((1 - t) • Ψ₁ w + t • Ψ₂ w)
    have hpt_eq : ∀ t : ℝ, (1 - t) • Ψ₁ w + t • Ψ₂ w = Ψ₁ w + t • ((a w) • W (projH4 w)) := by
      intro t; dsimp [Ψ₂]; module
    have hγ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt γ (∑ μ : Fin 4, pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w) *
          ((a w) * W (projH4 w) μ)) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hmem := hseg_mem w hw t ht
      have hdF : DifferentiableAt ℝ F ((1 - t) • Ψ₁ w + t • Ψ₂ w) :=
        (hF.contDiffAt (hUK.mem_nhds hmem)).differentiableAt one_ne_zero
      have hline : HasDerivAt (fun τ : ℝ => (1 - τ) • Ψ₁ w + τ • Ψ₂ w)
          ((a w) • W (projH4 w)) t := by
        simp_rw [hpt_eq]
        simpa using (hasDerivAt_id t).smul_const ((a w) • W (projH4 w)) |>.const_add (Ψ₁ w)
      have hc := hdF.hasFDerivAt.comp_hasDerivAt t hline
      refine hc.congr_deriv ?_
      have hv_sum : (a w) • W (projH4 w) = ∑ μ : Fin 4, ((a w) * W (projH4 w) μ) • basisVec4 μ := by
        ext ν
        simp [Fin.sum_univ_four, basisVec4_apply]
        fin_cases ν <;> simp
      rw [hv_sum, map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp [pderiv4, map_smul, smul_eq_mul, mul_comm]
    have hcont_ig : ContinuousOn
        (fun t : ℝ => ∑ μ : Fin 4, pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w) *
          ((a w) * W (projH4 w) μ)) (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      refine continuousOn_finsetSum Finset.univ fun μ _ => ?_
      have hc_seg : Continuous (fun t : ℝ => (1 - t) • Ψ₁ w + t • Ψ₂ w) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      exact ((hpF_cont μ).comp hc_seg.continuousOn (hseg_mem w hw)).mul continuousOn_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv
      hcont_ig.intervalIntegrable
    have hγ0 : γ 0 = F (Ψ₁ w) := by simp [γ]
    have hγ1 : γ 1 = F (Ψ₂ w) := by simp [γ]
    rw [hγ1, hγ0] at hftc
    rw [← hftc]
    have hsum_int :
        (∫ t in (0 : ℝ)..1, ∑ μ : Fin 4, pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w) *
          ((a w) * W (projH4 w) μ)) =
        ∑ μ : Fin 4, ((a w) * W (projH4 w) μ) * I_μ μ w := by
      have hint_each : ∀ μ ∈ (Finset.univ : Finset (Fin 4)),
          IntervalIntegrable
            (fun t : ℝ => pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w) * ((a w) * W (projH4 w) μ))
            MeasureTheory.volume (0 : ℝ) 1 := by
        intro μ _
        have hc_seg : Continuous (fun t : ℝ => (1 - t) • Ψ₁ w + t • Ψ₂ w) :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hc : ContinuousOn
            (fun t : ℝ => pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w) * ((a w) * W (projH4 w) μ))
            (Set.uIcc (0 : ℝ) 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          exact ((hpF_cont μ).comp hc_seg.continuousOn (hseg_mem w hw)).mul continuousOn_const
        exact hc.intervalIntegrable
      rw [intervalIntegral.integral_finsetSum hint_each]
      refine Finset.sum_congr rfl fun μ _ => ?_
      dsimp [I_μ]
      have hfn : (fun t : ℝ => pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w) *
            ((a w) * W (projH4 w) μ)) =
          fun t : ℝ => ((a w) * W (projH4 w) μ) *
            pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w) := by
        ext t; ring
      rw [hfn, intervalIntegral.integral_const_mul]
    rw [hsum_int]
    dsimp [G_F]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => by ring
  · refine tendsto_finsetSum Finset.univ fun μ _ => ?_
    have hWμ : ContinuousAt (fun w => W (projH4 w) μ) p :=
      (coordCLM4 μ).continuous.continuousAt.comp hW_cont
    refine ContinuousAt.mul hWμ ?_
    rw [Metric.continuousAt_iff]
    intro ε hε_pos
    set z₀ := Ψ₁ p
    have hz₀_mem : z₀ ∈ U_K := hmaps₁ hp
    have hpF_at : ContinuousAt (pderiv4 μ F) z₀ :=
      (hpF_cont μ).continuousAt (hUK.mem_nhds hz₀_mem)
    rcases Metric.continuousAt_iff.mp hpF_at (ε / 2) (half_pos hε_pos) with ⟨η₁, hη₁_pos, hη₁⟩
    rcases Metric.isOpen_iff.mp hUK z₀ hz₀_mem with ⟨η₂, hη₂_pos, hball_sub⟩
    set η := min η₁ η₂
    have hη_pos : 0 < η := lt_min hη₁_pos hη₂_pos
    rcases Metric.continuousAt_iff.mp hΨ₁_cont η hη_pos with ⟨δ₁, hδ₁_pos, hδ₁⟩
    rcases Metric.continuousAt_iff.mp hΨ₂_cont η hη_pos with ⟨δ₂, hδ₂_pos, hδ₂⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun w hw_dist => ?_⟩
    have hd1 : dist (Ψ₁ w) z₀ < η :=
      hδ₁ (lt_of_lt_of_le hw_dist (min_le_left _ _))
    have hd2 : dist (Ψ₂ w) z₀ < η := by
      have h := hδ₂ (lt_of_lt_of_le hw_dist (min_le_right _ _))
      rwa [hΨ₂_p] at h
    have hseg_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dist ((1 - t) • Ψ₁ w + t • Ψ₂ w) z₀ < η := by
      intro t ht
      rw [dist_eq_norm] at hd1 hd2 ⊢
      have hrw : (1 - t) • Ψ₁ w + t • Ψ₂ w - z₀ =
          (1 - t) • (Ψ₁ w - z₀) + t • (Ψ₂ w - z₀) := by module
      rw [hrw]
      calc ‖(1 - t) • (Ψ₁ w - z₀) + t • (Ψ₂ w - z₀)‖
          ≤ ‖(1 - t) • (Ψ₁ w - z₀)‖ + ‖t • (Ψ₂ w - z₀)‖ := norm_add_le _ _
        _ = (1 - t) * ‖Ψ₁ w - z₀‖ + t * ‖Ψ₂ w - z₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
              Real.norm_of_nonneg ht.1]
        _ < (1 - t) * η + t * η := by
            by_cases ht0 : t = 0
            · subst ht0; simpa [dist_eq_norm] using hd1
            · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
              have h1 : (1 - t) * ‖Ψ₁ w - z₀‖ ≤ (1 - t) * η :=
                mul_le_mul_of_nonneg_left (le_of_lt hd1) (sub_nonneg.mpr ht.2)
              have h2 : t * ‖Ψ₂ w - z₀‖ < t * η :=
                mul_lt_mul_of_pos_left hd2 ht_pos
              linarith
        _ = η := by ring
    have hI_p : I_μ μ p = pderiv4 μ F z₀ := by
      dsimp only [I_μ]
      have hfn_p : (fun t : ℝ => pderiv4 μ F ((1 - t) • Ψ₁ p + t • Ψ₂ p)) =
          fun _ => pderiv4 μ F z₀ := by
        ext t; congr 1
        rw [hΨ₂_p]; change (1 - t) • z₀ + t • z₀ = z₀; module
      rw [hfn_p, intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hI_p, Real.dist_eq]
    have hdiff_int : I_μ μ w - pderiv4 μ F z₀ =
        ∫ t in (0 : ℝ)..1, (pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w) - pderiv4 μ F z₀) := by
      dsimp [I_μ]
      have hc_seg : Continuous (fun t : ℝ => (1 - t) • Ψ₁ w + t • Ψ₂ w) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hc : ContinuousOn (fun t : ℝ => pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w))
          (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact (hpF_cont μ).comp hc_seg.continuousOn fun t ht =>
          hball_sub (lt_of_lt_of_le (hseg_ball t ht) (min_le_right _ _))
      rw [intervalIntegral.integral_sub hc.intervalIntegrable intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hdiff_int]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ε / 2)
      (f := fun t => pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w) - pderiv4 μ F z₀)
      (fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        have hd_lt : dist ((1 - t) • Ψ₁ w + t • Ψ₂ w) z₀ < η₁ :=
          lt_of_lt_of_le (hseg_ball t ⟨le_of_lt ht.1, ht.2⟩) (min_le_left _ _)
        exact le_of_lt (by simpa [Real.dist_eq] using hη₁ hd_lt))
    have hbd' : |∫ t in (0 : ℝ)..1,
        (pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w) - pderiv4 μ F z₀)| ≤ ε / 2 := by
      simpa [Real.norm_eq_abs] using hbd
    linarith
  · dsimp [G_F, I_μ]
    rw [hΨ₂_p]
    have hconst : ∀ t : ℝ, (1 - t) • Ψ₁ p + t • Ψ₁ p = Ψ₁ p := fun t => by module
    simp_rw [hconst]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_mul]
    ring

lemma pullbackSym2_4_apply (Φ : Vec4 → Vec4) (g_K : Sym2Field4) (w : Vec4) (i j : Fin 4) :
    pullbackSym2_4 Φ g_K w i j =
      ∑ α : Fin 4, ∑ β : Fin 4,
        g_K (Φ w) α β * pderiv4 i (fun z => Φ z α) w * pderiv4 j (fun z => Φ z β) w := by
  simp only [pullbackSym2_4, jacobianMat4, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ => by ring

lemma contDiffOn_pullbackSym2_4_nat (r : ℕ) {S U_K : Set Vec4} (hS : IsOpen S)
    {Φ : Vec4 → Vec4} {g_K : Sym2Field4}
    (hΦ : ContDiffOn ℝ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) Φ S)
    (hmaps : MapsTo Φ S U_K)
    (hgK : ∀ α β : Fin 4, ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun z => g_K z α β) U_K)
    (i j : Fin 4) :
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun w => pullbackSym2_4 Φ g_K w i j) S := by
  have hle : ((r : ℕ∞) : WithTop ℕ∞) ≤ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    norm_cast; omega
  have hfn : (fun w => pullbackSym2_4 Φ g_K w i j) =
      fun w => ∑ α : Fin 4, ∑ β : Fin 4,
        g_K (Φ w) α β * pderiv4 i (fun z => Φ z α) w * pderiv4 j (fun z => Φ z β) w := by
    ext w; exact pullbackSym2_4_apply Φ g_K w i j
  rw [hfn]
  refine ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ?_
  have hg := (hgK α β).comp (hΦ.of_le hle) hmaps
  have hpi := contDiffOn_pderiv4_of_open r i hS ((coordCLM4 α).contDiff.comp_contDiffOn hΦ)
  have hpj := contDiffOn_pderiv4_of_open r j hS ((coordCLM4 β).contDiff.comp_contDiffOn hΦ)
  exact (hg.mul hpi).mul hpj

/-- Partial derivatives of `z ↦ (c * (z 0)^m) * W (projH4 z) α` on `cylH4 v_lo v_hi` (`m ≥ 1`). -/
lemma pderiv4_u_pow_mul_projH4 {v_lo v_hi c : ℝ} {m : ℕ} (_hm : 1 ≤ m)
    {W : Vec4 → Vec4} (hW : ContDiffOn ℝ 1 W (cylH4 v_lo v_hi))
    {w : Vec4} (hw : w ∈ cylH4 v_lo v_hi) (α : Fin 4) :
    pderiv4 0 (fun z => (c * (z 0) ^ m) * W (projH4 z) α) w =
      ((m : ℝ) * c * (w 0) ^ (m - 1)) * W (projH4 w) α ∧
    ∀ j : Fin 4, j ≠ 0 →
      pderiv4 j (fun z => (c * (z 0) ^ m) * W (projH4 z) α) w =
        (c * (w 0) ^ m) * pderiv4 j (fun u => W u α) (projH4 w) := by
  have hopen := isOpen_cylH4 v_lo v_hi
  have hd_u : DifferentiableAt ℝ (fun z : Vec4 => c * (z 0) ^ m) w :=
    differentiableAt_const c |>.mul ((differentiableAt_coord4 0 w).pow m)
  have hd_Wα : DifferentiableAt ℝ (fun u => W u α) (projH4 w) :=
    ((coordCLM4 α).contDiff.comp_contDiffOn hW |>.contDiffAt
      (hopen.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt one_ne_zero
  have hd_Wp : DifferentiableAt ℝ (fun z => W (projH4 z) α) w :=
    hd_Wα.comp w projH4CLM.differentiableAt
  refine ⟨?_, fun j hj => ?_⟩
  · rw [pderiv4_mul hd_u hd_Wp 0, pderiv4_comp_projH4_zero (fun u => W u α) w, mul_zero, add_zero]
    have hpu : pderiv4 0 (fun z : Vec4 => c * (z 0) ^ m) w = (m : ℝ) * c * (w 0) ^ (m - 1) := by
      refine pderiv4_eq_of_hasDerivAt hd_u ?_
      have hfn : (fun t : ℝ => c * ((w + t • basisVec4 0) 0) ^ m) =
          fun t : ℝ => c * (w 0 + t) ^ m := by
        ext t; simp [basisVec4_apply]
      rw [hfn]
      have h1 : HasDerivAt (fun t : ℝ => c * (w 0 + id t) ^ m)
          (c * ((m : ℝ) * (w 0 + id (0 : ℝ)) ^ (m - 1) * 1)) 0 :=
        HasDerivAt.const_mul c (HasDerivAt.pow (f := fun t : ℝ => w 0 + id t)
          ((hasDerivAt_id (0 : ℝ)).const_add (w 0)) m)
      exact h1.congr_deriv (by dsimp only [id]; ring)
    rw [hpu]
  · rw [pderiv4_mul hd_u hd_Wp j, pderiv4_comp_projH4_ne_zero hd_Wα hj]
    have hpu_j : pderiv4 j (fun z : Vec4 => c * (z 0) ^ m) w = 0 := by
      refine pderiv4_eq_of_hasDerivAt hd_u ?_
      have hfn : (fun t : ℝ => c * ((w + t • basisVec4 j) 0) ^ m) =
          fun _ : ℝ => c * (w 0) ^ m := by
        ext t
        have hj0 : (basisVec4 j : Vec4) 0 = 0 := by
          fin_cases j <;> (try contradiction) <;> simp [basisVec4_apply]
        simp [hj0]
      rw [hfn]
      exact hasDerivAt_const (0 : ℝ) (c * (w 0) ^ m)
    rw [hpu_j, zero_mul, zero_add]

/-- Degree-1 pullback evaluation and `∂₀ h_{11} = 0` identity along `{u = 0}` for
`Φ_deg1 w = Φ₀ (projH4 w) + (w 0) • nullSlicePhi1 g_K Φ₀ Ω₀ (projH4 w)`. -/
lemma pullback_deg1_on_H {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hUK : IsOpen U_K)
    (hgK_cd : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun z => g_K z α β) U_K)
    (hgK_symm : ∀ z ∈ U_K, (g_K z).IsSymm)
    (hgK_det : ∀ z ∈ U_K, (g_K z).det ≠ 0)
    (hΦ₀_proj : ∀ u : Vec4, Φ₀ (projH4 u) = Φ₀ u)
    (hΦ₀_cd : ContDiffOn ℝ 3 Φ₀ (cylH4 v_lo v_hi))
    (hΦ₀_maps : MapsTo Φ₀ (cylH4 v_lo v_hi) U_K)
    (hV11 : ∀ u ∈ cylH4 v_lo v_hi,
      slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 1 u) (sliceTangentVec4 Φ₀ 1 u) = 0)
    (hV12 : ∀ u ∈ cylH4 v_lo v_hi,
      slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 1 u) (sliceTangentVec4 Φ₀ 2 u) = 0)
    (hV13 : ∀ u ∈ cylH4 v_lo v_hi,
      slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 1 u) (sliceTangentVec4 Φ₀ 3 u) = 0)
    (hdet0 : ∀ u ∈ cylH4 v_lo v_hi,
      slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 2 u) (sliceTangentVec4 Φ₀ 2 u) *
        slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 3 u) (sliceTangentVec4 Φ₀ 3 u) -
      (slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 2 u) (sliceTangentVec4 Φ₀ 3 u)) ^ 2 ≠ 0)
    (hcr : ∀ u ∈ cylH4 v_lo v_hi,
      slicePair4 g_K Φ₀ u (basisVec4 1) (sliceTangentVec4 Φ₀ 1 u) ≠ 0)
    (hacc : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 →
      covAccel1Vec4 g_K Φ₀ p = κ • sliceTangentVec4 Φ₀ 1 p)
    {p : Vec4} (hp : p ∈ cylH4 v_lo v_hi) (hp0 : p 0 = 0) :
    let Ω₀ : Vec4 → ℝ := fun u => Real.exp ((1 / 2 : ℝ) * κ * (u 1 - v₀))
    let Φ₁ : Vec4 → Vec4 := nullSlicePhi1 g_K Φ₀ Ω₀
    let Φ_deg1 : Vec4 → Vec4 := fun w => Φ₀ (projH4 w) + (w 0) • Φ₁ (projH4 w)
    (∀ α : Fin 4, pderiv4 0 (fun w => Φ_deg1 w α) p = Φ₁ p α) ∧
    (∀ (j : Fin 4), j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Φ_deg1 w α) p = sliceTangentVec4 Φ₀ j p α) ∧
    pullbackSym2_4 Φ_deg1 g_K p =
      doubleNullMetric4 Ω₀ (fun _ => 0) (fun _ => 0)
        (fun u => slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 2 u) (sliceTangentVec4 Φ₀ 2 u))
        (fun u => slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 2 u) (sliceTangentVec4 Φ₀ 3 u))
        (fun u => slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 3 u) (sliceTangentVec4 Φ₀ 3 u)) p ∧
    pderiv4 0 (fun w => pullbackSym2_4 Φ_deg1 g_K w 1 1) p = 0 := by
  intro Ω₀ Φ₁ Φ_deg1
  have hopen := isOpen_cylH4 v_lo v_hi
  have hpp : projH4 p = p := projH4_eq_self hp0
  have hΩ_ne : ∀ u : Vec4, Ω₀ u ≠ 0 := fun u => (Real.exp_pos _).ne'
  have hΩ_proj : ∀ u : Vec4, Ω₀ (projH4 u) = Ω₀ u := fun u => by simp [Ω₀]
  have hΩ_cd2 : ContDiffOn ℝ 2 Ω₀ (cylH4 v_lo v_hi) :=
    Real.contDiff_exp.contDiffOn.comp
      ((contDiffOn_const.mul ((contDiffOn_coord4 1 _).sub contDiffOn_const))) (mapsTo_univ _ _)
  -- `Φ₁` is `C^2` on `cylH4 v_lo v_hi`:
  have hcd_p2 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Vec4 → F},
      ContDiffOn ℝ 2 g (cylH4 v_lo v_hi) →
      ContDiffOn ℝ 2 (fun z => g (projH4 z)) (cylH4 v_lo v_hi) := fun hg =>
    hg.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz
  have hcd_p1 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Vec4 → F},
      ContDiffOn ℝ 1 g (cylH4 v_lo v_hi) →
      ContDiffOn ℝ 1 (fun z => g (projH4 z)) (cylH4 v_lo v_hi) := fun hg =>
    hg.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz
  have hV_cd2 : ∀ i : Fin 4, ContDiffOn ℝ 2 (sliceTangentVec4 Φ₀ i) (cylH4 v_lo v_hi) :=
    fun i => contDiffOn_sliceTangentVec4 (r := 2) (by simpa using hΦ₀_cd) i
  have hΦ₀_cd2 : ContDiffOn ℝ 2 Φ₀ (cylH4 v_lo v_hi) := hΦ₀_cd.of_le (by norm_num)
  have hΦ₀p_cd2 : ContDiffOn ℝ 2 (fun w => Φ₀ (projH4 w)) (cylH4 v_lo v_hi) :=
    hcd_p2 hΦ₀_cd2
  have hΦ₀p_maps : MapsTo (fun w => Φ₀ (projH4 w)) (cylH4 v_lo v_hi) U_K := fun w hw => by
    dsimp only; rw [hΦ₀_proj]; exact hΦ₀_maps hw
  have hΦ₁_cd2 : ContDiffOn ℝ 2 Φ₁ (cylH4 v_lo v_hi) := by
    have hsp_cd : ∀ {A B : Vec4 → Vec4},
        ContDiffOn ℝ 2 A (cylH4 v_lo v_hi) → ContDiffOn ℝ 2 B (cylH4 v_lo v_hi) →
        ContDiffOn ℝ 2 (fun w => slicePair4 g_K Φ₀ (projH4 w) (A (projH4 w)) (B (projH4 w)))
          (cylH4 v_lo v_hi) := fun hA hB => by
      have hc := contDiffOn_slicePair4 hgK_cd hΦ₀p_cd2 hΦ₀p_maps (hcd_p2 hA) (hcd_p2 hB)
      exact hc.congr fun w _ => by simp [slicePair4_projH4]
    have hg22_cd := hsp_cd (hV_cd2 2) (hV_cd2 2)
    have hg23_cd := hsp_cd (hV_cd2 2) (hV_cd2 3)
    have hg33_cd := hsp_cd (hV_cd2 3) (hV_cd2 3)
    have hΔ_cd : ContDiffOn ℝ 2
        (fun w => slicePair4 g_K Φ₀ (projH4 w)
            (sliceTangentVec4 Φ₀ 2 (projH4 w)) (sliceTangentVec4 Φ₀ 2 (projH4 w)) *
          slicePair4 g_K Φ₀ (projH4 w)
            (sliceTangentVec4 Φ₀ 3 (projH4 w)) (sliceTangentVec4 Φ₀ 3 (projH4 w)) -
          (slicePair4 g_K Φ₀ (projH4 w)
            (sliceTangentVec4 Φ₀ 2 (projH4 w)) (sliceTangentVec4 Φ₀ 3 (projH4 w))) ^ 2)
        (cylH4 v_lo v_hi) := (hg22_cd.mul hg33_cd).sub (hg23_cd.pow 2)
    have hΔ_ne : ∀ w ∈ cylH4 v_lo v_hi,
        slicePair4 g_K Φ₀ (projH4 w)
            (sliceTangentVec4 Φ₀ 2 (projH4 w)) (sliceTangentVec4 Φ₀ 2 (projH4 w)) *
          slicePair4 g_K Φ₀ (projH4 w)
            (sliceTangentVec4 Φ₀ 3 (projH4 w)) (sliceTangentVec4 Φ₀ 3 (projH4 w)) -
          (slicePair4 g_K Φ₀ (projH4 w)
            (sliceTangentVec4 Φ₀ 2 (projH4 w)) (sliceTangentVec4 Φ₀ 3 (projH4 w))) ^ 2 ≠ 0 :=
      fun w hw => hdet0 (projH4 w) (projH4_mem_cylH4.mpr hw)
    have her2_cd := hsp_cd (contDiffOn_const (c := basisVec4 1)) (hV_cd2 2)
    have her3_cd := hsp_cd (contDiffOn_const (c := basisVec4 1)) (hV_cd2 3)
    have hcr_cd := hsp_cd (contDiffOn_const (c := basisVec4 1)) (hV_cd2 1)
    have hc2_cd := ((hg33_cd.mul her2_cd).sub (hg23_cd.mul her3_cd)).div hΔ_cd hΔ_ne
    have hc3_cd := ((hg23_cd.neg.mul her2_cd).add (hg22_cd.mul her3_cd)).div hΔ_cd hΔ_ne
    have herp_cd := ((contDiffOn_const (c := basisVec4 1)).sub
      (hc2_cd.smul (hcd_p2 (hV_cd2 2)))).sub (hc3_cd.smul (hcd_p2 (hV_cd2 3)))
    have hΩp_cd := hcd_p2 hΩ_cd2
    have hEt_cd := (((contDiffOn_const (c := (-2 : ℝ))).mul (hΩp_cd.pow 2)).div hcr_cd
      (fun w hw => hcr (projH4 w) (projH4_mem_cylH4.mpr hw))).smul herp_cd
    have hEt_pair : ContDiffOn ℝ 2
        (fun w => slicePair4 g_K Φ₀ (projH4 w) (
          (((-2 * (Ω₀ (projH4 w)) ^ 2) /
            slicePair4 g_K Φ₀ (projH4 w) (basisVec4 1) (sliceTangentVec4 Φ₀ 1 (projH4 w))) •
            (basisVec4 1 -
              ((slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 3 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (basisVec4 1) (sliceTangentVec4 Φ₀ 2 (projH4 w)) -
                slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (basisVec4 1) (sliceTangentVec4 Φ₀ 3 (projH4 w))) /
               (slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 2 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 3 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w)) -
                (slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w))) ^ 2)) •
                sliceTangentVec4 Φ₀ 2 (projH4 w) -
              ((-slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (basisVec4 1) (sliceTangentVec4 Φ₀ 2 (projH4 w)) +
                slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 2 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (basisVec4 1) (sliceTangentVec4 Φ₀ 3 (projH4 w))) /
               (slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 2 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 3 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w)) -
                (slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w))) ^ 2)) •
                sliceTangentVec4 Φ₀ 3 (projH4 w))))
          (((-2 * (Ω₀ (projH4 w)) ^ 2) /
            slicePair4 g_K Φ₀ (projH4 w) (basisVec4 1) (sliceTangentVec4 Φ₀ 1 (projH4 w))) •
            (basisVec4 1 -
              ((slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 3 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (basisVec4 1) (sliceTangentVec4 Φ₀ 2 (projH4 w)) -
                slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (basisVec4 1) (sliceTangentVec4 Φ₀ 3 (projH4 w))) /
               (slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 2 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 3 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w)) -
                (slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w))) ^ 2)) •
                sliceTangentVec4 Φ₀ 2 (projH4 w) -
              ((-slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (basisVec4 1) (sliceTangentVec4 Φ₀ 2 (projH4 w)) +
                slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 2 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (basisVec4 1) (sliceTangentVec4 Φ₀ 3 (projH4 w))) /
               (slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 2 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 3 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w)) -
                (slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w))) ^ 2)) •
                sliceTangentVec4 Φ₀ 3 (projH4 w))))
        (cylH4 v_lo v_hi) :=
      (contDiffOn_slicePair4 hgK_cd hΦ₀p_cd2 hΦ₀p_maps hEt_cd hEt_cd).congr
        fun w _ => by simp [slicePair4_projH4]
    exact hEt_cd.add ((hEt_pair.div (contDiffOn_const.mul (hΩp_cd.pow 2))
      (fun w _ => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hΩ_ne _)))).smul (hcd_p2 (hV_cd2 1)))
  have hΦ₁_cd1 : ContDiffOn ℝ 1 Φ₁ (cylH4 v_lo v_hi) := hΦ₁_cd2.of_le (by norm_num)
  have hd_Φ₀_α : ∀ w ∈ cylH4 v_lo v_hi, ∀ α : Fin 4,
      DifferentiableAt ℝ (fun u => Φ₀ u α) (projH4 w) := fun w hw α =>
    ((coordCLM4 α).contDiff.comp_contDiffOn (hΦ₀_cd.of_le (by norm_num)) |>.contDiffAt
      (hopen.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt one_ne_zero
  -- Partial derivatives of `Φ_deg1` at any `w ∈ cylH4`:
  have hp_deg1_0 : ∀ w ∈ cylH4 v_lo v_hi, ∀ α : Fin 4,
      pderiv4 0 (fun z => Φ_deg1 z α) w = Φ₁ (projH4 w) α := by
    intro w hw α
    have hd1 : DifferentiableAt ℝ (fun z => Φ₀ (projH4 z) α) w :=
      (hd_Φ₀_α w hw α).comp w projH4CLM.differentiableAt
    have hd2 : DifferentiableAt ℝ (fun z => (1 * (z 0) ^ 1) * Φ₁ (projH4 z) α) w :=
      (differentiableAt_const (1 : ℝ) |>.mul ((differentiableAt_coord4 0 w).pow 1)).mul
        (((coordCLM4 α).contDiff.comp_contDiffOn hΦ₁_cd1 |>.contDiffAt
          (hopen.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt one_ne_zero |>.comp w
          projH4CLM.differentiableAt)
    have hfn : (fun z => Φ_deg1 z α) =
        fun z => Φ₀ (projH4 z) α + (1 * (z 0) ^ 1) * Φ₁ (projH4 z) α := by
      ext z; simp [Φ_deg1]
    rw [hfn, pderiv4_add hd1 hd2 0, pderiv4_comp_projH4_zero (fun u => Φ₀ u α) w,
      (pderiv4_u_pow_mul_projH4 le_rfl hΦ₁_cd1 hw α).1]
    simp
  have hp_deg1_j : ∀ w ∈ cylH4 v_lo v_hi, ∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun z => Φ_deg1 z α) w =
        sliceTangentVec4 Φ₀ j w α + (w 0) * pderiv4 j (fun u => Φ₁ u α) (projH4 w) := by
    intro w hw j hj α
    have hd1 : DifferentiableAt ℝ (fun z => Φ₀ (projH4 z) α) w :=
      (hd_Φ₀_α w hw α).comp w projH4CLM.differentiableAt
    have hd2 : DifferentiableAt ℝ (fun z => (1 * (z 0) ^ 1) * Φ₁ (projH4 z) α) w :=
      (differentiableAt_const (1 : ℝ) |>.mul ((differentiableAt_coord4 0 w).pow 1)).mul
        (((coordCLM4 α).contDiff.comp_contDiffOn hΦ₁_cd1 |>.contDiffAt
          (hopen.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt one_ne_zero |>.comp w
          projH4CLM.differentiableAt)
    have hfn : (fun z => Φ_deg1 z α) =
        fun z => Φ₀ (projH4 z) α + (1 * (z 0) ^ 1) * Φ₁ (projH4 z) α := by
      ext z; simp [Φ_deg1]
    rw [hfn, pderiv4_add hd1 hd2 j, pderiv4_comp_projH4_ne_zero (hd_Φ₀_α w hw α) hj,
      (pderiv4_u_pow_mul_projH4 le_rfl hΦ₁_cd1 hw α).2 j hj]
    simp [sliceTangentVec4]
  have hp0_at : ∀ α : Fin 4, pderiv4 0 (fun w => Φ_deg1 w α) p = Φ₁ p α := fun α => by
    rw [hp_deg1_0 p hp α, hpp]
  have hpj_at : ∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Φ_deg1 w α) p = sliceTangentVec4 Φ₀ j p α := fun j hj α => by
    rw [hp_deg1_j p hp j hj α, hp0, zero_mul, add_zero]
  have hΦ_deg1_p : Φ_deg1 p = Φ₀ p := by simp [Φ_deg1, hp0, hpp]
  refine ⟨hp0_at, hpj_at, ?_, ?_⟩
  · obtain ⟨h00, h01, h02, h03⟩ := nullSlicePhi1_pairings
      (by rw [hpp]; exact hgK_symm _ (hΦ₀_maps hp)) (hΩ_ne _)
      (hV11 p hp) (hV12 p hp) (hV13 p hp) (hdet0 p hp) (hcr p hp)
    have hsym_p : (g_K (Φ₀ (projH4 p))).IsSymm := by rw [hpp]; exact hgK_symm _ (hΦ₀_maps hp)
    ext i j
    rw [pullbackSym2_4_apply, hΦ_deg1_p]
    have hpair_eq : ∀ (A B : Vec4),
        (∑ α : Fin 4, ∑ β : Fin 4, g_K (Φ₀ p) α β * A α * B β) = slicePair4 g_K Φ₀ p A B := by
      intro A B; simp [slicePair4, bilinForm4, hpp]
    fin_cases i <;> fin_cases j <;>
      dsimp only [doubleNullMetric4] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        hp0_at, hpj_at 1 (by decide), hpj_at 2 (by decide), hpj_at 3 (by decide),
        hpair_eq, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons,
        zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, neg_zero]
    · exact h00
    · simpa [hΩ_proj] using h01
    · exact h02
    · exact h03
    · simpa [hΩ_proj] using (slicePair4_symm hsym_p _ _).trans h01
    · exact hV11 p hp
    · exact hV12 p hp
    · exact hV13 p hp
    · exact (slicePair4_symm hsym_p _ _).trans h02
    · exact (slicePair4_symm hsym_p _ _).trans (hV12 p hp)
    · exact (slicePair4_symm hsym_p _ _).trans h03
    · exact (slicePair4_symm hsym_p _ _).trans (hV13 p hp)
    · exact slicePair4_symm hsym_p _ _
  · -- Compute `pderiv4 0 (fun w => pullbackSym2_4 Φ_deg1 g_K w 1 1) p`:
    have hΦ_deg1_cd1 : ContDiffOn ℝ 1 Φ_deg1 (cylH4 v_lo v_hi) :=
      (hΦ₀p_cd2.of_le (by norm_num)).add ((contDiffOn_coord4 0 _).smul (hcd_p1 hΦ₁_cd1))
    have hd_Φd1 : DifferentiableAt ℝ Φ_deg1 p :=
      (hΦ_deg1_cd1.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero
    have hev11 : (fun w => pullbackSym2_4 Φ_deg1 g_K w 1 1) =ᶠ[𝓝 p]
        fun w => ∑ α : Fin 4, ∑ β : Fin 4,
          g_K (Φ_deg1 w) α β *
            (sliceTangentVec4 Φ₀ 1 (projH4 w) α +
              (w 0) * pderiv4 1 (fun u => Φ₁ u α) (projH4 w)) *
            (sliceTangentVec4 Φ₀ 1 (projH4 w) β +
              (w 0) * pderiv4 1 (fun u => Φ₁ u β) (projH4 w)) := by
      filter_upwards [hopen.mem_nhds hp] with w hw
      rw [pullbackSym2_4_apply]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [hp_deg1_j w hw 1 (by decide) α, hp_deg1_j w hw 1 (by decide) β]
      simp [sliceTangentVec4_projH4]
    rw [pderiv4_eq_of_eventuallyEq hev11 0]
    have hd_g : ∀ α β : Fin 4, DifferentiableAt ℝ (fun w => g_K (Φ_deg1 w) α β) p := fun α β =>
      (((hgK_cd α β).of_le (by norm_num)).contDiffAt
        (hUK.mem_nhds (by rw [hΦ_deg1_p]; exact hΦ₀_maps hp))).differentiableAt one_ne_zero |>.comp
        p hd_Φd1
    have hp_g : ∀ α β : Fin 4,
        pderiv4 0 (fun w => g_K (Φ_deg1 w) α β) p =
          ∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * Φ₁ p μ := fun α β => by
      have hd_gK : DifferentiableAt ℝ (fun z => g_K z α β) (Φ_deg1 p) :=
        (((hgK_cd α β).of_le (by norm_num)).contDiffAt
          (hUK.mem_nhds (by rw [hΦ_deg1_p]; exact hΦ₀_maps hp))).differentiableAt one_ne_zero
      rw [pderiv4_comp_vec4 hd_gK hd_Φd1 0, hΦ_deg1_p]
      refine Finset.sum_congr rfl fun μ _ => by dsimp only [jacobianMat4]; rw [hp0_at μ, mul_comm]
    let B_fn : Fin 4 → Vec4 → ℝ := fun α w =>
      sliceTangentVec4 Φ₀ 1 (projH4 w) α + (w 0) * pderiv4 1 (fun u => Φ₁ u α) (projH4 w)
    have hd_B : ∀ α : Fin 4, DifferentiableAt ℝ (B_fn α) p := fun α => by
      have h1 : DifferentiableAt ℝ (fun w => sliceTangentVec4 Φ₀ 1 (projH4 w) α) p :=
        (((coordCLM4 α).contDiff.comp_contDiffOn ((hV_cd2 1).of_le (by norm_num)) |>.contDiffAt
          (hopen.mem_nhds (by rw [hpp]; exact hp))).differentiableAt one_ne_zero).comp
          p projH4CLM.differentiableAt
      have hΦ₁α_cd2 : ContDiffOn ℝ (((1 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) (fun x => Φ₁ x α)
          (cylH4 v_lo v_hi) :=
        (coordCLM4 α).contDiff.comp_contDiffOn (by simpa using hΦ₁_cd2)
      have hpΦ₁_cd1 : ContDiffOn ℝ 1 (fun u => pderiv4 1 (fun x => Φ₁ x α) u)
          (cylH4 v_lo v_hi) :=
        contDiffOn_pderiv4_of_open 1 1 hopen hΦ₁α_cd2
      have h2 : DifferentiableAt ℝ (fun w => pderiv4 1 (fun u => Φ₁ u α) (projH4 w)) p :=
        ((hpΦ₁_cd1.contDiffAt (hopen.mem_nhds (by rw [hpp]; exact hp))).differentiableAt
          one_ne_zero).comp p projH4CLM.differentiableAt
      exact h1.add ((differentiableAt_coord4 0 p).mul h2)
    have hp_B : ∀ α : Fin 4, pderiv4 0 (B_fn α) p = pderiv4 1 (fun u => Φ₁ u α) p := fun α => by
      dsimp [B_fn]
      have h1 : DifferentiableAt ℝ (fun w => sliceTangentVec4 Φ₀ 1 (projH4 w) α) p :=
        (((coordCLM4 α).contDiff.comp_contDiffOn ((hV_cd2 1).of_le (by norm_num)) |>.contDiffAt
          (hopen.mem_nhds (by rw [hpp]; exact hp))).differentiableAt one_ne_zero).comp
          p projH4CLM.differentiableAt
      have hΦ₁α_cd2 : ContDiffOn ℝ (((1 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) (fun x => Φ₁ x α)
          (cylH4 v_lo v_hi) :=
        (coordCLM4 α).contDiff.comp_contDiffOn (by simpa using hΦ₁_cd2)
      have hpΦ₁_cd1 : ContDiffOn ℝ 1 (fun u => pderiv4 1 (fun x => Φ₁ x α) u)
          (cylH4 v_lo v_hi) :=
        contDiffOn_pderiv4_of_open 1 1 hopen hΦ₁α_cd2
      have h2 : DifferentiableAt ℝ (fun w => pderiv4 1 (fun u => Φ₁ u α) (projH4 w)) p :=
        ((hpΦ₁_cd1.contDiffAt (hopen.mem_nhds (by rw [hpp]; exact hp))).differentiableAt
          one_ne_zero).comp p projH4CLM.differentiableAt
      rw [pderiv4_add (f₁ := fun w => sliceTangentVec4 Φ₀ 1 (projH4 w) α)
          (f₂ := fun w => (w 0) * pderiv4 1 (fun u => Φ₁ u α) (projH4 w))
          h1 ((differentiableAt_coord4 0 p).mul h2) 0,
        pderiv4_comp_projH4_zero (fun u => sliceTangentVec4 Φ₀ 1 u α) p, zero_add,
        pderiv4_mul (f₁ := fun w : Vec4 => w 0)
          (f₂ := fun w => pderiv4 1 (fun u => Φ₁ u α) (projH4 w))
          (differentiableAt_coord4 0 p) h2 0,
        pderiv4_comp_projH4_zero (fun u => pderiv4 1 (fun x => Φ₁ x α) u) p]
      rw [pderiv4_coord 0 0 p]
      simp [hp0, hpp]
    have hB_p : ∀ α : Fin 4, B_fn α p = sliceTangentVec4 Φ₀ 1 p α := fun α => by
      simp [B_fn, hp0, hpp]
    change pderiv4 0 (fun w => ∑ α : Fin 4, ∑ β : Fin 4,
        g_K (Φ_deg1 w) α β * B_fn α w * B_fn β w) p = 0
    rw [pderiv4_sum Finset.univ
      (f := fun α w => ∑ β : Fin 4, g_K (Φ_deg1 w) α β * B_fn α w * B_fn β w)
      (fun α _ => DifferentiableAt.fun_sum fun β _ =>
        ((hd_g α β).mul (hd_B α)).mul (hd_B β)) 0]
    trans (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * Φ₁ p μ *
          sliceTangentVec4 Φ₀ 1 p α * sliceTangentVec4 Φ₀ 1 p β) +
      2 * (∑ α : Fin 4, ∑ β : Fin 4,
        g_K (Φ₀ p) α β * pderiv4 1 (fun u => Φ₁ u α) p * sliceTangentVec4 Φ₀ 1 p β)
    · have hsym_Φp : (g_K (Φ₀ p)).IsSymm := hgK_symm _ (hΦ₀_maps hp)
      have hswap_B : (∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ p) α β * sliceTangentVec4 Φ₀ 1 p α * pderiv4 1 (fun u => Φ₁ u β) p) =
          ∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ p) α β * pderiv4 1 (fun u => Φ₁ u α) p * sliceTangentVec4 Φ₀ 1 p β := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        have hs : g_K (Φ₀ p) β α = g_K (Φ₀ p) α β := hsym_Φp.apply α β
        rw [hs]; ring
      have heach : ∀ α : Fin 4,
          pderiv4 0 (fun w => ∑ β : Fin 4, g_K (Φ_deg1 w) α β * B_fn α w * B_fn β w) p =
          ∑ β : Fin 4,
            ((∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * Φ₁ p μ) *
              sliceTangentVec4 Φ₀ 1 p α * sliceTangentVec4 Φ₀ 1 p β +
             g_K (Φ₀ p) α β * pderiv4 1 (fun u => Φ₁ u α) p * sliceTangentVec4 Φ₀ 1 p β +
             g_K (Φ₀ p) α β * sliceTangentVec4 Φ₀ 1 p α * pderiv4 1 (fun u => Φ₁ u β) p) := by
        intro α
        rw [pderiv4_sum Finset.univ
          (f := fun β w => g_K (Φ_deg1 w) α β * B_fn α w * B_fn β w)
          (fun β _ => ((hd_g α β).mul (hd_B α)).mul (hd_B β)) 0]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [pderiv4_mul (f₁ := fun w => g_K (Φ_deg1 w) α β * B_fn α w) (f₂ := B_fn β)
            ((hd_g α β).mul (hd_B α)) (hd_B β) 0,
          pderiv4_mul (f₁ := fun w => g_K (Φ_deg1 w) α β) (f₂ := B_fn α)
            (hd_g α β) (hd_B α) 0, hp_g α β, hp_B α, hp_B β,
          hB_p α, hB_p β, hΦ_deg1_p]
        ring
      simp_rw [heach]
      simp only [Finset.sum_add_distrib]
      have hre2 : (∑ α : Fin 4, ∑ β : Fin 4,
            (∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * Φ₁ p μ) *
              sliceTangentVec4 Φ₀ 1 p α * sliceTangentVec4 Φ₀ 1 p β) =
          ∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * Φ₁ p μ *
              sliceTangentVec4 Φ₀ 1 p α * sliceTangentVec4 Φ₀ 1 p β := by
        simp only [Finset.sum_mul]
        trans ∑ α : Fin 4, ∑ μ : Fin 4, ∑ β : Fin 4,
          pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * Φ₁ p μ *
            sliceTangentVec4 Φ₀ 1 p α * sliceTangentVec4 Φ₀ 1 p β
        · refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
        · exact Finset.sum_comm
      rw [hre2, hswap_B]; ring
    · rw [covAccel1_pairing_identity4 hUK
        (fun α β => (hgK_cd α β).of_le (by norm_num)) hgK_symm hgK_det hΦ₀_proj
        (hΦ₀_cd.of_le (by norm_num)) hΦ₀_maps hΦ₁_cd1 hp hp0 (hacc p hp hp0)]
      let f_Φ₁ : Vec4 → ℝ := fun u => slicePair4 g_K Φ₀ u (Φ₁ u) (sliceTangentVec4 Φ₀ 1 u)
      have hev_f : f_Φ₁ =ᶠ[𝓝 p] fun u => -2 * Real.exp (κ * (u 1 - v₀)) := by
        filter_upwards [hopen.mem_nhds hp] with u hu
        have h01 := (nullSlicePhi1_pairings
          (hgK_symm _ (hΦ₀_maps (projH4_mem_cylH4.mpr hu))) (hΩ_ne _)
          (hV11 u hu) (hV12 u hu) (hV13 u hu) (hdet0 u hu) (hcr u hu)).2.1
        dsimp [f_Φ₁, Φ₁, Ω₀] at h01 ⊢
        rw [h01, projH4_one, ← Real.exp_nat_mul]
        congr 1; congr 1; push_cast; ring
      have hf_p : f_Φ₁ p = -2 * Real.exp (κ * (p 1 - v₀)) := hev_f.eq_of_nhds
      have hpf : pderiv4 1 f_Φ₁ p = κ * (-2 * Real.exp (κ * (p 1 - v₀))) := by
        rw [pderiv4_eq_of_eventuallyEq hev_f 1]
        have hd : DifferentiableAt ℝ (fun u : Vec4 => -2 * Real.exp (κ * (u 1 - v₀))) p :=
          differentiableAt_const (-2 : ℝ) |>.mul
            (Real.differentiable_exp.differentiableAt.comp p
              (differentiableAt_const κ |>.mul
                ((differentiableAt_coord4 1 p).sub (differentiableAt_const v₀))))
        refine pderiv4_eq_of_hasDerivAt hd ?_
        have hfn : (fun t : ℝ => -2 * Real.exp (κ * ((p + t • basisVec4 1) 1 - v₀))) =
            fun t : ℝ => -2 * Real.exp (κ * (p 1 - v₀ + t)) := by
          ext t; congr 1; congr 1
          have hb1 : (p + t • basisVec4 1) 1 = p 1 + t := by simp [basisVec4_apply]
          rw [hb1]; ring
        rw [hfn]
        have h1 : HasDerivAt (fun t : ℝ => -2 * Real.exp (κ * (p 1 - v₀ + id t)))
            (-2 * (Real.exp (κ * (p 1 - v₀ + id (0 : ℝ))) * (κ * 1))) 0 :=
          HasDerivAt.const_mul (-2 : ℝ)
            (HasDerivAt.exp (((hasDerivAt_id (0 : ℝ)).const_add (p 1 - v₀)).const_mul κ))
        exact h1.congr_deriv (by dsimp only [id]; rw [add_zero]; ring)
      change 2 * (pderiv4 1 f_Φ₁ p - κ * f_Φ₁ p) = 0
      rw [hpf, hf_p]; ring

/-- Unified `u^m` (`m ≥ 2`) cofactor factorization of
`pullbackSym2_4 (Ψ₁ + (c * u^m) • W ∘ projH4) g_K - pullbackSym2_4 Ψ₁ g_K` on any open subset
`S ⊆ cylH4 v_lo v_hi` mapped into convex open `U_K`. -/
lemma pullback_add_u_pow_cofactors {v_lo v_hi c : ℝ} {m : ℕ} (hm : 2 ≤ m)
    {S U_K : Set Vec4} (hS : IsOpen S) (hS_sub : S ⊆ cylH4 v_lo v_hi)
    (hUK : IsOpen U_K) (hUK_conv : Convex ℝ U_K)
    {g_K : Sym2Field4} {Φ₀ Φ₁_vec Ψ₁ W : Vec4 → Vec4}
    (hgK_cd : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun z => g_K z α β) U_K)
    (hgK_symm : ∀ z ∈ U_K, (g_K z).IsSymm)
    (hΨ₁_cd : ContDiffOn ℝ 2 Ψ₁ S)
    (hW_cd : ContDiffOn ℝ 2 W (cylH4 v_lo v_hi))
    (hmaps₁ : MapsTo Ψ₁ S U_K)
    (hmaps₂ : MapsTo (fun w => Ψ₁ w + (c * (w 0) ^ m) • W (projH4 w)) S U_K)
    {p : Vec4} (hp : p ∈ S) (hp0 : p 0 = 0)
    (hΨ₁_p : Ψ₁ p = Φ₀ p)
    (hpΨ₁_0 : ∀ α : Fin 4, pderiv4 0 (fun w => Ψ₁ w α) p = Φ₁_vec p α)
    (hpΨ₁_j : ∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Ψ₁ w α) p = sliceTangentVec4 Φ₀ j p α) :
    let Ψ₂ : Vec4 → Vec4 := fun w => Ψ₁ w + (c * (w 0) ^ m) • W (projH4 w)
    Ψ₂ p = Φ₀ p ∧
    (∀ α : Fin 4, pderiv4 0 (fun w => Ψ₂ w α) p = Φ₁_vec p α) ∧
    (∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Ψ₂ w α) p = sliceTangentVec4 Φ₀ j p α) ∧
    (∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      ∃ Q : Vec4 → ℝ, ContinuousAt Q p ∧
        (∀ w ∈ S,
          pullbackSym2_4 Ψ₂ g_K w i j - pullbackSym2_4 Ψ₁ g_K w i j = (c * (w 0) ^ m) * Q w) ∧
        Q p =
          (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * W p μ *
              sliceTangentVec4 Φ₀ i p α * sliceTangentVec4 Φ₀ j p β) +
          (∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ p) α β *
              (pderiv4 i (fun u => W u α) p * sliceTangentVec4 Φ₀ j p β +
               sliceTangentVec4 Φ₀ i p α * pderiv4 j (fun u => W u β) p))) ∧
    (∀ j : Fin 4, j ≠ 0 →
      ∃ R : Vec4 → ℝ, ContinuousAt R p ∧
        (∀ w ∈ S,
          pullbackSym2_4 Ψ₂ g_K w 0 j - pullbackSym2_4 Ψ₁ g_K w 0 j =
            ((m : ℝ) * c * (w 0) ^ (m - 1)) * R w) ∧
        R p = slicePair4 g_K Φ₀ p (W p) (sliceTangentVec4 Φ₀ j p)) ∧
    (∃ R₀ : Vec4 → ℝ, ContinuousAt R₀ p ∧
      (∀ w ∈ S,
        pullbackSym2_4 Ψ₂ g_K w 0 0 - pullbackSym2_4 Ψ₁ g_K w 0 0 =
          ((m : ℝ) * c * (w 0) ^ (m - 1)) * R₀ w) ∧
      R₀ p = 2 * slicePair4 g_K Φ₀ p (W p) (Φ₁_vec p)) := by
  intro Ψ₂
  have hpp : projH4 p = p := projH4_eq_self hp0
  have hm1 : 1 ≤ m := le_trans (by decide) hm
  have hm_ne : m ≠ 0 := by omega
  have hm1_ne : m - 1 ≠ 0 := by omega
  have hm_real_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
  have hW_cd1 : ContDiffOn ℝ 1 W (cylH4 v_lo v_hi) := hW_cd.of_le (by norm_num)
  have hΨ₁_cd1 : ContDiffOn ℝ 1 Ψ₁ S := hΨ₁_cd.of_le (by norm_num)
  have hp_cyl : p ∈ cylH4 v_lo v_hi := hS_sub hp
  have hΨ₂_p : Ψ₂ p = Φ₀ p := by
    simp [Ψ₂, hp0, zero_pow hm_ne, hΨ₁_p]
  -- Derivatives of `Ψ₂` on `S`:
  have hpΨ₂_0_on : ∀ w ∈ S, ∀ α : Fin 4,
      pderiv4 0 (fun z => Ψ₂ z α) w =
        pderiv4 0 (fun z => Ψ₁ z α) w + ((m : ℝ) * c * (w 0) ^ (m - 1)) * W (projH4 w) α := by
    intro w hw α
    have hd1 : DifferentiableAt ℝ (fun z => Ψ₁ z α) w :=
      ((coordCLM4 α).contDiff.comp_contDiffOn hΨ₁_cd1 |>.contDiffAt
        (hS.mem_nhds hw)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun z => (c * (z 0) ^ m) * W (projH4 z) α) w :=
      (differentiableAt_const c |>.mul ((differentiableAt_coord4 0 w).pow m)).mul
        (((coordCLM4 α).contDiff.comp_contDiffOn hW_cd1 |>.contDiffAt
          ((isOpen_cylH4 v_lo v_hi).mem_nhds
            (projH4_mem_cylH4.mpr (hS_sub hw)))).differentiableAt one_ne_zero |>.comp w
          projH4CLM.differentiableAt)
    have hfn : (fun z => Ψ₂ z α) =
        fun z => Ψ₁ z α + (c * (z 0) ^ m) * W (projH4 z) α := by
      ext z; simp [Ψ₂]
    rw [hfn, pderiv4_add hd1 hd2 0, (pderiv4_u_pow_mul_projH4 hm1 hW_cd1 (hS_sub hw) α).1]
  have hpΨ₂_j_on : ∀ w ∈ S, ∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun z => Ψ₂ z α) w =
        pderiv4 j (fun z => Ψ₁ z α) w + (c * (w 0) ^ m) * pderiv4 j (fun u => W u α) (projH4 w) := by
    intro w hw j hj α
    have hd1 : DifferentiableAt ℝ (fun z => Ψ₁ z α) w :=
      ((coordCLM4 α).contDiff.comp_contDiffOn hΨ₁_cd1 |>.contDiffAt
        (hS.mem_nhds hw)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun z => (c * (z 0) ^ m) * W (projH4 z) α) w :=
      (differentiableAt_const c |>.mul ((differentiableAt_coord4 0 w).pow m)).mul
        (((coordCLM4 α).contDiff.comp_contDiffOn hW_cd1 |>.contDiffAt
          ((isOpen_cylH4 v_lo v_hi).mem_nhds
            (projH4_mem_cylH4.mpr (hS_sub hw)))).differentiableAt one_ne_zero |>.comp w
          projH4CLM.differentiableAt)
    have hfn : (fun z => Ψ₂ z α) =
        fun z => Ψ₁ z α + (c * (z 0) ^ m) * W (projH4 z) α := by
      ext z; simp [Ψ₂]
    rw [hfn, pderiv4_add hd1 hd2 j, (pderiv4_u_pow_mul_projH4 hm1 hW_cd1 (hS_sub hw) α).2 j hj]
  have hpΨ₂_0_p : ∀ α : Fin 4, pderiv4 0 (fun w => Ψ₂ w α) p = Φ₁_vec p α := fun α => by
    rw [hpΨ₂_0_on p hp α, hp0, zero_pow hm1_ne, mul_zero, zero_mul, add_zero, hpΨ₁_0 α]
  have hpΨ₂_j_p : ∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Ψ₂ w α) p = sliceTangentVec4 Φ₀ j p α := fun j hj α => by
    rw [hpΨ₂_j_on p hp j hj α, hp0, zero_pow hm_ne, mul_zero, zero_mul, add_zero, hpΨ₁_j j hj α]
  -- Segment FTC factorization for each `(α, β)` metric entry:
  have hΨ₁_cont : ContinuousAt Ψ₁ p := hΨ₁_cd1.continuousOn.continuousAt (hS.mem_nhds hp)
  have ha_cont : ContinuousAt (fun w : Vec4 => c * (w 0) ^ m) p :=
    continuousAt_const.mul ((coordCLM4 0).continuous.continuousAt.pow m)
  have hW_cont : ContinuousAt (fun w => W (projH4 w)) p :=
    (hW_cd1.continuousOn.continuousAt
      ((isOpen_cylH4 v_lo v_hi).mem_nhds (by rw [hpp]; exact hp_cyl))).comp
      projH4CLM.continuous.continuousAt
  have hap : c * (p 0) ^ m = 0 := by rw [hp0, zero_pow hm_ne, mul_zero]
  have hG_ex : ∀ α β : Fin 4, ∃ G : Vec4 → ℝ,
      (∀ w ∈ S, g_K (Ψ₂ w) α β - g_K (Ψ₁ w) α β = (c * (w 0) ^ m) * G w) ∧
      ContinuousAt G p ∧
      G p = ∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * W p μ := by
    intro α β
    obtain ⟨G, hG_eq, hG_cont, hG_p⟩ := segment_ftc_factor4 hUK hUK_conv (hgK_cd α β)
      hmaps₁ hmaps₂ hp hap hΨ₁_cont ha_cont hW_cont
    refine ⟨G, hG_eq, hG_cont, ?_⟩
    rw [hG_p, hΨ₁_p, hpp]
  choose G_mat hG_eq hG_cont hG_p using hG_ex
  have hA2 : ∀ w ∈ S, ∀ α β : Fin 4,
      g_K (Ψ₂ w) α β = g_K (Ψ₁ w) α β + (c * (w 0) ^ m) * G_mat α β w := fun w hw α β => by
    linarith [hG_eq α β w hw]
  -- Continuity of `g_K (Ψ₁ ·) α β`, `pderiv4 k (Ψ₁ · α)`, and `pderiv4 j (W · α) (projH4 ·)` at `p`:
  have hgΨ₁_cont : ∀ α β : Fin 4, ContinuousAt (fun w => g_K (Ψ₁ w) α β) p := fun α β =>
    ((hgK_cd α β).continuousOn.continuousAt (hUK.mem_nhds (hmaps₁ hp))).comp hΨ₁_cont
  have hpΨ₁_cont : ∀ (k α : Fin 4), ContinuousAt (fun w => pderiv4 k (fun z => Ψ₁ z α) w) p :=
    fun k α => by
      have hcd : ContDiffOn ℝ (((1 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) (fun z => Ψ₁ z α) S :=
        (coordCLM4 α).contDiff.comp_contDiffOn (by simpa using hΨ₁_cd)
      exact (contDiffOn_pderiv4_of_open 1 k hS hcd).continuousOn.continuousAt (hS.mem_nhds hp)
  have hpW_cont : ∀ (j α : Fin 4), ContinuousAt (fun w => pderiv4 j (fun u => W u α) (projH4 w)) p :=
    fun j α => by
      have hcd : ContDiffOn ℝ (((1 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) (fun u => W u α)
          (cylH4 v_lo v_hi) :=
        (coordCLM4 α).contDiff.comp_contDiffOn (by simpa using hW_cd)
      exact ((contDiffOn_pderiv4_of_open 1 j (isOpen_cylH4 v_lo v_hi)
        hcd).continuousOn.continuousAt
        ((isOpen_cylH4 v_lo v_hi).mem_nhds (by rw [hpp]; exact hp_cyl))).comp
        projH4CLM.continuous.continuousAt
  refine ⟨hΨ₂_p, hpΨ₂_0_p, hpΨ₂_j_p, ?_, ?_, ?_⟩
  · intro i j hi hj
    let s_fn : Vec4 → ℝ := fun w => c * (w 0) ^ m
    let Q : Vec4 → ℝ := fun w =>
      ∑ α : Fin 4, ∑ β : Fin 4,
        (G_mat α β w * pderiv4 i (fun z => Ψ₁ z α) w * pderiv4 j (fun z => Ψ₁ z β) w +
         g_K (Ψ₁ w) α β * pderiv4 i (fun u => W u α) (projH4 w) * pderiv4 j (fun z => Ψ₁ z β) w +
         g_K (Ψ₁ w) α β * pderiv4 i (fun z => Ψ₁ z α) w * pderiv4 j (fun u => W u β) (projH4 w) +
         s_fn w *
           (G_mat α β w * pderiv4 i (fun u => W u α) (projH4 w) * pderiv4 j (fun z => Ψ₁ z β) w +
            G_mat α β w * pderiv4 i (fun z => Ψ₁ z α) w * pderiv4 j (fun u => W u β) (projH4 w) +
            g_K (Ψ₁ w) α β * pderiv4 i (fun u => W u α) (projH4 w) *
              pderiv4 j (fun u => W u β) (projH4 w)) +
         (s_fn w) ^ 2 *
           (G_mat α β w * pderiv4 i (fun u => W u α) (projH4 w) *
             pderiv4 j (fun u => W u β) (projH4 w)))
    have hQ_cont : ContinuousAt Q p := by
      refine tendsto_finsetSum Finset.univ fun α _ => tendsto_finsetSum Finset.univ fun β _ => ?_
      have hG := hG_cont α β
      have hA := hgΨ₁_cont α β
      have hBi := hpΨ₁_cont i α
      have hBj := hpΨ₁_cont j β
      have hdBi := hpW_cont i α
      have hdBj := hpW_cont j β
      have hs : ContinuousAt s_fn p := ha_cont
      exact (((((hG.mul hBi).mul hBj).add ((hA.mul hdBi).mul hBj)).add
        ((hA.mul hBi).mul hdBj)).add
        (hs.mul ((((hG.mul hdBi).mul hBj).add ((hG.mul hBi).mul hdBj)).add
          ((hA.mul hdBi).mul hdBj)))).add
        ((hs.pow 2).mul ((hG.mul hdBi).mul hdBj))
    refine ⟨Q, hQ_cont, fun w hw => ?_, ?_⟩
    · rw [pullbackSym2_4_apply, pullbackSym2_4_apply, ← Finset.sum_sub_distrib]
      dsimp only [Q, s_fn]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hA2 w hw α β, hpΨ₂_j_on w hw i hi α, hpΨ₂_j_on w hw j hj β]
      ring
    · dsimp only [Q, s_fn]
      simp only [hap, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero, hΨ₁_p, hpp,
        hpΨ₁_j i hi, hpΨ₁_j j hj, hG_p]
      simp only [Finset.sum_add_distrib]
      rw [add_assoc]
      congr 1
      · simp only [Finset.sum_mul]
        trans ∑ α : Fin 4, ∑ μ : Fin 4, ∑ β : Fin 4,
          pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * W p μ *
            sliceTangentVec4 Φ₀ i p α * sliceTangentVec4 Φ₀ j p β
        · refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
        · exact Finset.sum_comm
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun β _ => by ring
  · intro j hj
    let r_fn : Vec4 → ℝ := fun w => (m : ℝ) * c * (w 0) ^ (m - 1)
    let u_div : Vec4 → ℝ := fun w => (w 0) / (m : ℝ)
    have hs_eq : ∀ w : Vec4, c * (w 0) ^ m = u_div w * r_fn w := fun w => by
      dsimp [u_div, r_fn]
      have hpow : (w 0) ^ m = (w 0) * (w 0) ^ (m - 1) := by
        cases m with
        | zero => omega
        | succ k => simp [pow_succ']
      rw [hpow]
      field_simp [hm_real_ne]
    let R : Vec4 → ℝ := fun w =>
      ∑ α : Fin 4, ∑ β : Fin 4,
        (g_K (Ψ₁ w) α β * W (projH4 w) α * pderiv4 j (fun z => Ψ₁ z β) w +
         u_div w *
           (G_mat α β w * pderiv4 0 (fun z => Ψ₁ z α) w * pderiv4 j (fun z => Ψ₁ z β) w +
            g_K (Ψ₁ w) α β * pderiv4 0 (fun z => Ψ₁ z α) w *
              pderiv4 j (fun u => W u β) (projH4 w) +
            r_fn w * (G_mat α β w * W (projH4 w) α * pderiv4 j (fun z => Ψ₁ z β) w +
              g_K (Ψ₁ w) α β * W (projH4 w) α * pderiv4 j (fun u => W u β) (projH4 w)) +
            u_div w * r_fn w *
              (G_mat α β w * pderiv4 0 (fun z => Ψ₁ z α) w *
                pderiv4 j (fun u => W u β) (projH4 w)) +
            u_div w * (r_fn w) ^ 2 *
              (G_mat α β w * W (projH4 w) α * pderiv4 j (fun u => W u β) (projH4 w))))
    have hu_cont : ContinuousAt u_div p :=
      (coordCLM4 0).continuous.continuousAt.div_const (m : ℝ)
    have hr_cont : ContinuousAt r_fn p :=
      continuousAt_const.mul ((coordCLM4 0).continuous.continuousAt.pow (m - 1))
    have hR_cont : ContinuousAt R p := by
      refine tendsto_finsetSum Finset.univ fun α _ => tendsto_finsetSum Finset.univ fun β _ => ?_
      have hG := hG_cont α β
      have hA := hgΨ₁_cont α β
      have hB0 := hpΨ₁_cont 0 α
      have hBj := hpΨ₁_cont j β
      have hWα : ContinuousAt (fun w => W (projH4 w) α) p :=
        (coordCLM4 α).continuous.continuousAt.comp hW_cont
      have hdBj := hpW_cont j β
      exact ((hA.mul hWα).mul hBj).add
        (hu_cont.mul ((((((hG.mul hB0).mul hBj).add ((hA.mul hB0).mul hdBj)).add
          (hr_cont.mul (((hG.mul hWα).mul hBj).add ((hA.mul hWα).mul hdBj)))).add
          ((hu_cont.mul hr_cont).mul ((hG.mul hB0).mul hdBj))).add
          ((hu_cont.mul (hr_cont.pow 2)).mul ((hG.mul hWα).mul hdBj))))
    refine ⟨R, hR_cont, fun w hw => ?_, ?_⟩
    · rw [pullbackSym2_4_apply, pullbackSym2_4_apply, ← Finset.sum_sub_distrib]
      dsimp only [R]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hA2 w hw α β, hpΨ₂_0_on w hw α, hpΨ₂_j_on w hw j hj β, hs_eq w]
      dsimp only [r_fn]
      ring
    · have hu_p : u_div p = 0 := by simp [u_div, hp0]
      dsimp only [R]
      simp only [hu_p, zero_mul, add_zero, hΨ₁_p, hpp, hpΨ₁_j j hj]
      simp [slicePair4, bilinForm4, hpp]
  · let r_fn : Vec4 → ℝ := fun w => (m : ℝ) * c * (w 0) ^ (m - 1)
    let u_div : Vec4 → ℝ := fun w => (w 0) / (m : ℝ)
    have hs_eq : ∀ w : Vec4, c * (w 0) ^ m = u_div w * r_fn w := fun w => by
      dsimp [u_div, r_fn]
      have hpow : (w 0) ^ m = (w 0) * (w 0) ^ (m - 1) := by
        cases m with
        | zero => omega
        | succ k => simp [pow_succ']
      rw [hpow]
      field_simp [hm_real_ne]
    let R₀ : Vec4 → ℝ := fun w =>
      ∑ α : Fin 4, ∑ β : Fin 4,
        (g_K (Ψ₁ w) α β * W (projH4 w) α * pderiv4 0 (fun z => Ψ₁ z β) w +
         g_K (Ψ₁ w) α β * pderiv4 0 (fun z => Ψ₁ z α) w * W (projH4 w) β +
         r_fn w * (g_K (Ψ₁ w) α β * W (projH4 w) α * W (projH4 w) β) +
         u_div w *
           (G_mat α β w * pderiv4 0 (fun z => Ψ₁ z α) w * pderiv4 0 (fun z => Ψ₁ z β) w +
            r_fn w *
              (G_mat α β w * W (projH4 w) α * pderiv4 0 (fun z => Ψ₁ z β) w +
               G_mat α β w * pderiv4 0 (fun z => Ψ₁ z α) w * W (projH4 w) β) +
            (r_fn w) ^ 2 * (G_mat α β w * W (projH4 w) α * W (projH4 w) β)))
    have hu_cont : ContinuousAt u_div p :=
      (coordCLM4 0).continuous.continuousAt.div_const (m : ℝ)
    have hr_cont : ContinuousAt r_fn p :=
      continuousAt_const.mul ((coordCLM4 0).continuous.continuousAt.pow (m - 1))
    have hR₀_cont : ContinuousAt R₀ p := by
      refine tendsto_finsetSum Finset.univ fun α _ => tendsto_finsetSum Finset.univ fun β _ => ?_
      have hG := hG_cont α β
      have hA := hgΨ₁_cont α β
      have hB0α := hpΨ₁_cont 0 α
      have hB0β := hpΨ₁_cont 0 β
      have hWα : ContinuousAt (fun w => W (projH4 w) α) p :=
        (coordCLM4 α).continuous.continuousAt.comp hW_cont
      have hWβ : ContinuousAt (fun w => W (projH4 w) β) p :=
        (coordCLM4 β).continuous.continuousAt.comp hW_cont
      exact ((((hA.mul hWα).mul hB0β).add ((hA.mul hB0α).mul hWβ)).add
        (hr_cont.mul ((hA.mul hWα).mul hWβ))).add
        (hu_cont.mul ((((hG.mul hB0α).mul hB0β).add
          (hr_cont.mul (((hG.mul hWα).mul hB0β).add ((hG.mul hB0α).mul hWβ)))).add
          ((hr_cont.pow 2).mul ((hG.mul hWα).mul hWβ))))
    refine ⟨R₀, hR₀_cont, fun w hw => ?_, ?_⟩
    · rw [pullbackSym2_4_apply, pullbackSym2_4_apply, ← Finset.sum_sub_distrib]
      dsimp only [R₀]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hA2 w hw α β, hpΨ₂_0_on w hw α, hpΨ₂_0_on w hw β, hs_eq w]
      dsimp only [r_fn]
      ring
    · have hu_p : u_div p = 0 := by simp [u_div, hp0]
      have hr_p : r_fn p = 0 := by simp [r_fn, hp0, zero_pow hm1_ne]
      have hsym_p : (g_K (Φ₀ (projH4 p))).IsSymm := by
        rw [hpp, ← hΨ₁_p]; exact hgK_symm _ (hmaps₁ hp)
      dsimp only [R₀]
      simp only [hu_p, hr_p, zero_mul, add_zero, hΨ₁_p, hpp, hpΨ₁_0]
      simp only [Finset.sum_add_distrib]
      have h1 : (∑ α : Fin 4, ∑ β : Fin 4, g_K (Φ₀ p) α β * W p α * Φ₁_vec p β) =
          slicePair4 g_K Φ₀ p (W p) (Φ₁_vec p) := by
        simp [slicePair4, bilinForm4, hpp]
      have h2 : (∑ α : Fin 4, ∑ β : Fin 4, g_K (Φ₀ p) α β * Φ₁_vec p α * W p β) =
          slicePair4 g_K Φ₀ p (Φ₁_vec p) (W p) := by
        simp [slicePair4, bilinForm4, hpp]
      rw [h1, h2, slicePair4_symm hsym_p (Φ₁_vec p) (W p)]
      ring

/-- Degree-2 (`+ (1/2) u² • W ∘ projH4`) pullback perturbation table at `p` (`p 0 = 0`). -/
lemma pullback_add_half_u_sq {v_lo v_hi : ℝ}
    {S U_K : Set Vec4} (hS : IsOpen S) (hS_sub : S ⊆ cylH4 v_lo v_hi)
    (hUK : IsOpen U_K) (hUK_conv : Convex ℝ U_K)
    {g_K : Sym2Field4} {Φ₀ Φ₁_vec Ψ₁ W : Vec4 → Vec4}
    (hgK_cd : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun z => g_K z α β) U_K)
    (hgK_symm : ∀ z ∈ U_K, (g_K z).IsSymm)
    (hΨ₁_cd : ContDiffOn ℝ 3 Ψ₁ S)
    (hW_cd : ContDiffOn ℝ 3 W (cylH4 v_lo v_hi))
    (hmaps₁ : MapsTo Ψ₁ S U_K)
    (hmaps₂ : MapsTo (fun w => Ψ₁ w + ((1 / 2 : ℝ) * (w 0) ^ 2) • W (projH4 w)) S U_K)
    {p : Vec4} (hp : p ∈ S) (hp0 : p 0 = 0)
    (hΨ₁_p : Ψ₁ p = Φ₀ p)
    (hpΨ₁_0 : ∀ α : Fin 4, pderiv4 0 (fun w => Ψ₁ w α) p = Φ₁_vec p α)
    (hpΨ₁_j : ∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Ψ₁ w α) p = sliceTangentVec4 Φ₀ j p α) :
    let Ψ₂ : Vec4 → Vec4 := fun w => Ψ₁ w + ((1 / 2 : ℝ) * (w 0) ^ 2) • W (projH4 w)
    let h₁ := pullbackSym2_4 Ψ₁ g_K
    let h₂ := pullbackSym2_4 Ψ₂ g_K
    Ψ₂ p = Φ₀ p ∧
    (∀ α : Fin 4, pderiv4 0 (fun w => Ψ₂ w α) p = Φ₁_vec p α) ∧
    (∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Ψ₂ w α) p = sliceTangentVec4 Φ₀ j p α) ∧
    (∀ i j : Fin 4, h₂ p i j = h₁ p i j) ∧
    (∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      pderiv4 0 (fun w => h₂ w i j) p = pderiv4 0 (fun w => h₁ w i j) p) ∧
    pderiv4 0 (fun w => h₂ w 0 0) p =
      pderiv4 0 (fun w => h₁ w 0 0) p + 2 * slicePair4 g_K Φ₀ p (W p) (Φ₁_vec p) ∧
    (∀ j : Fin 4, j ≠ 0 →
      pderiv4 0 (fun w => h₂ w 0 j) p =
        pderiv4 0 (fun w => h₁ w 0 j) p +
          slicePair4 g_K Φ₀ p (W p) (sliceTangentVec4 Φ₀ j p)) ∧
    (∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      pderiv4 0 (pderiv4 0 (fun w => h₂ w i j)) p =
        pderiv4 0 (pderiv4 0 (fun w => h₁ w i j)) p +
          ((∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * W p μ *
              sliceTangentVec4 Φ₀ i p α * sliceTangentVec4 Φ₀ j p β) +
           (∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ p) α β *
              (pderiv4 i (fun u => W u α) p * sliceTangentVec4 Φ₀ j p β +
               sliceTangentVec4 Φ₀ i p α * pderiv4 j (fun u => W u β) p)))) := by
  intro Ψ₂ h₁ h₂
  obtain ⟨hΨ₂_p, hpΨ₂_0, hpΨ₂_j, hQ_ij, hR_0j, ⟨R₀, hR₀_cont, hR₀_eq, hR₀_p⟩⟩ :=
    pullback_add_u_pow_cofactors (c := (1 / 2 : ℝ)) (m := 2) le_rfl hS hS_sub hUK hUK_conv
      (fun α β => (hgK_cd α β).of_le (by norm_num)) hgK_symm
      (hΨ₁_cd.of_le (by norm_num)) (hW_cd.of_le (by norm_num))
      hmaps₁ hmaps₂ hp hp0 hΨ₁_p hpΨ₁_0 hpΨ₁_j
  have hΨ₂_cd : ContDiffOn ℝ 3 Ψ₂ S :=
    hΨ₁_cd.add (((contDiffOn_const.mul ((contDiffOn_coord4 0 S).pow 2))).smul
      (hW_cd.comp contDiff_projH4.contDiffOn fun w hw => projH4_mem_cylH4.mpr (hS_sub hw)))
  have hh₁_cd2 : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w a b) S := by
    intro a b
    exact contDiffOn_pullbackSym2_4_nat 2 hS (by simpa using hΨ₁_cd) hmaps₁
      (fun α β => by simpa using hgK_cd α β) a b
  have hh₂_cd2 : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w a b) S := by
    intro a b
    have hcd3 : ContDiffOn ℝ (((2 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) Ψ₂ S := by
      change ContDiffOn ℝ 3 Ψ₂ S; exact hΨ₂_cd
    exact contDiffOn_pullbackSym2_4_nat 2 hS hcd3 hmaps₂
      (fun α β => by simpa using hgK_cd α β) a b
  have hh₁_diff1 : ∀ a b : Fin 4, DifferentiableAt ℝ (fun w => h₁ w a b) p := fun a b =>
    (((hh₁_cd2 a b).of_le (by norm_num)).contDiffAt (hS.mem_nhds hp)).differentiableAt one_ne_zero
  have hh₂_diff1 : ∀ a b : Fin 4, DifferentiableAt ℝ (fun w => h₂ w a b) p := fun a b =>
    (((hh₂_cd2 a b).of_le (by norm_num)).contDiffAt (hS.mem_nhds hp)).differentiableAt one_ne_zero
  have hph₁_diff1 : ∀ a b : Fin 4, DifferentiableAt ℝ (pderiv4 0 (fun w => h₁ w a b)) p := fun a b =>
    ((contDiffOn_pderiv4_of_open 1 0 hS (by simpa using hh₁_cd2 a b)).contDiffAt
      (hS.mem_nhds hp)).differentiableAt one_ne_zero
  have hph₂_diff1 : ∀ a b : Fin 4, DifferentiableAt ℝ (pderiv4 0 (fun w => h₂ w a b)) p := fun a b =>
    ((contDiffOn_pderiv4_of_open 1 0 hS (by simpa using hh₂_cd2 a b)).contDiffAt
      (hS.mem_nhds hp)).differentiableAt one_ne_zero
  have hp2_sub : ∀ a b : Fin 4,
      pderiv4 0 (pderiv4 0 (fun w => h₂ w a b - h₁ w a b)) p =
        pderiv4 0 (pderiv4 0 (fun w => h₂ w a b)) p -
          pderiv4 0 (pderiv4 0 (fun w => h₁ w a b)) p := fun a b => by
    have hev : pderiv4 0 (fun w => h₂ w a b - h₁ w a b) =ᶠ[𝓝 p]
        fun w => pderiv4 0 (fun z => h₂ z a b) w - pderiv4 0 (fun z => h₁ z a b) w := by
      filter_upwards [hS.mem_nhds hp] with w hw
      have hd2 : DifferentiableAt ℝ (fun z => h₂ z a b) w :=
        (((hh₂_cd2 a b).of_le (by norm_num)).contDiffAt (hS.mem_nhds hw)).differentiableAt one_ne_zero
      have hd1 : DifferentiableAt ℝ (fun z => h₁ z a b) w :=
        (((hh₁_cd2 a b).of_le (by norm_num)).contDiffAt (hS.mem_nhds hw)).differentiableAt one_ne_zero
      exact pderiv4_sub hd2 hd1 0
    rw [pderiv4_eq_of_eventuallyEq hev 0, pderiv4_sub (hph₂_diff1 a b) (hph₁_diff1 a b) 0]
  have h0_all : ∀ i j : Fin 4, h₂ p i j = h₁ p i j := fun i j => by
    change pullbackSym2_4 Ψ₂ g_K p i j = pullbackSym2_4 Ψ₁ g_K p i j
    rw [pullbackSym2_4_apply, pullbackSym2_4_apply]
    have h2p : Ψ₂ p = Φ₀ p := hΨ₂_p
    rw [h2p, hΨ₁_p]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    have hpi : pderiv4 i (fun z => Ψ₂ z α) p = pderiv4 i (fun z => Ψ₁ z α) p := by
      by_cases hi : i = 0
      · subst hi; exact (hpΨ₂_0 α).trans (hpΨ₁_0 α).symm
      · exact (hpΨ₂_j i hi α).trans (hpΨ₁_j i hi α).symm
    have hpj : pderiv4 j (fun z => Ψ₂ z β) p = pderiv4 j (fun z => Ψ₁ z β) p := by
      by_cases hj : j = 0
      · subst hj; exact (hpΨ₂_0 β).trans (hpΨ₁_0 β).symm
      · exact (hpΨ₂_j j hj β).trans (hpΨ₁_j j hj β).symm
    rw [hpi, hpj]
  obtain ⟨_, hp1_00⟩ := pderiv4_zero_of_eq_coord0_mul hS
    (((hh₂_cd2 0 0).sub (hh₁_cd2 0 0)).of_le (by norm_num)) hp hp0 hR₀_cont
    (fun w hw => by
      change pullbackSym2_4 Ψ₂ g_K w 0 0 - pullbackSym2_4 Ψ₁ g_K w 0 0 = (w 0) * R₀ w
      have h : pullbackSym2_4 Ψ₂ g_K w 0 0 - pullbackSym2_4 Ψ₁ g_K w 0 0 =
          ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) * (w 0) ^ (2 - 1) * R₀ w := hR₀_eq w hw
      rw [h]; push_cast; ring)
  rw [pderiv4_sub (hh₂_diff1 0 0) (hh₁_diff1 0 0) 0, hR₀_p] at hp1_00
  refine ⟨hΨ₂_p, hpΨ₂_0, hpΨ₂_j, h0_all, ?_, by linarith, ?_, ?_⟩
  · intro i j hi hj
    obtain ⟨Q, hQ_cont, hQ_eq, _⟩ := hQ_ij i j hi hj
    obtain ⟨_, hp1, _⟩ := pderiv4_zero_two_of_eq_half_sq_mul hS
      ((hh₂_cd2 i j).sub (hh₁_cd2 i j)) hp hp0 hQ_cont
      (fun w hw => hQ_eq w hw)
    rw [pderiv4_sub (hh₂_diff1 i j) (hh₁_diff1 i j) 0] at hp1
    linarith
  · intro j hj
    obtain ⟨R, hR_cont, hR_eq, hR_p⟩ := hR_0j j hj
    obtain ⟨_, hp1_0j⟩ := pderiv4_zero_of_eq_coord0_mul hS
      (((hh₂_cd2 0 j).sub (hh₁_cd2 0 j)).of_le (by norm_num)) hp hp0 hR_cont
      (fun w hw => by
        change pullbackSym2_4 Ψ₂ g_K w 0 j - pullbackSym2_4 Ψ₁ g_K w 0 j = (w 0) * R w
        have h : pullbackSym2_4 Ψ₂ g_K w 0 j - pullbackSym2_4 Ψ₁ g_K w 0 j =
            ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) * (w 0) ^ (2 - 1) * R w := hR_eq w hw
        rw [h]; push_cast; ring)
    rw [pderiv4_sub (hh₂_diff1 0 j) (hh₁_diff1 0 j) 0, hR_p] at hp1_0j
    linarith
  · intro i j hi hj
    obtain ⟨Q, hQ_cont, hQ_eq, hQ_p⟩ := hQ_ij i j hi hj
    obtain ⟨_, _, hp2⟩ := pderiv4_zero_two_of_eq_half_sq_mul hS
      ((hh₂_cd2 i j).sub (hh₁_cd2 i j)) hp hp0 hQ_cont
      (fun w hw => hQ_eq w hw)
    rw [hp2_sub i j, hQ_p] at hp2
    linarith

/-- Degree-3 (`+ (1/6) u³ • W ∘ projH4`) pullback perturbation table at `p` (`p 0 = 0`). -/
lemma pullback_add_sixth_u_cube {v_lo v_hi : ℝ}
    {S U_K : Set Vec4} (hS : IsOpen S) (hS_sub : S ⊆ cylH4 v_lo v_hi)
    (hUK : IsOpen U_K) (hUK_conv : Convex ℝ U_K)
    {g_K : Sym2Field4} {Φ₀ Φ₁_vec Ψ₁ W : Vec4 → Vec4}
    (hgK_cd : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun z => g_K z α β) U_K)
    (hgK_symm : ∀ z ∈ U_K, (g_K z).IsSymm)
    (hΨ₁_cd : ContDiffOn ℝ 4 Ψ₁ S)
    (hW_cd : ContDiffOn ℝ 4 W (cylH4 v_lo v_hi))
    (hmaps₁ : MapsTo Ψ₁ S U_K)
    (hmaps₂ : MapsTo (fun w => Ψ₁ w + ((1 / 6 : ℝ) * (w 0) ^ 3) • W (projH4 w)) S U_K)
    {p : Vec4} (hp : p ∈ S) (hp0 : p 0 = 0)
    (hΨ₁_p : Ψ₁ p = Φ₀ p)
    (hpΨ₁_0 : ∀ α : Fin 4, pderiv4 0 (fun w => Ψ₁ w α) p = Φ₁_vec p α)
    (hpΨ₁_j : ∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Ψ₁ w α) p = sliceTangentVec4 Φ₀ j p α) :
    let Ψ₂ : Vec4 → Vec4 := fun w => Ψ₁ w + ((1 / 6 : ℝ) * (w 0) ^ 3) • W (projH4 w)
    let h₁ := pullbackSym2_4 Ψ₁ g_K
    let h₂ := pullbackSym2_4 Ψ₂ g_K
    Ψ₂ p = Φ₀ p ∧
    (∀ α : Fin 4, pderiv4 0 (fun w => Ψ₂ w α) p = Φ₁_vec p α) ∧
    (∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Ψ₂ w α) p = sliceTangentVec4 Φ₀ j p α) ∧
    (∀ i j : Fin 4, h₂ p i j = h₁ p i j) ∧
    (∀ i j : Fin 4, pderiv4 0 (fun w => h₂ w i j) p = pderiv4 0 (fun w => h₁ w i j) p) ∧
    (∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      pderiv4 0 (pderiv4 0 (fun w => h₂ w i j)) p =
        pderiv4 0 (pderiv4 0 (fun w => h₁ w i j)) p) ∧
    pderiv4 0 (pderiv4 0 (fun w => h₂ w 0 0)) p =
      pderiv4 0 (pderiv4 0 (fun w => h₁ w 0 0)) p + 2 * slicePair4 g_K Φ₀ p (W p) (Φ₁_vec p) ∧
    (∀ j : Fin 4, j ≠ 0 →
      pderiv4 0 (pderiv4 0 (fun w => h₂ w 0 j)) p =
        pderiv4 0 (pderiv4 0 (fun w => h₁ w 0 j)) p +
          slicePair4 g_K Φ₀ p (W p) (sliceTangentVec4 Φ₀ j p)) ∧
    pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => h₂ w 1 1))) p =
      pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => h₁ w 1 1))) p +
        ((∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * W p μ *
            sliceTangentVec4 Φ₀ 1 p α * sliceTangentVec4 Φ₀ 1 p β) +
         2 * (∑ α : Fin 4, ∑ β : Fin 4,
          g_K (Φ₀ p) α β * pderiv4 1 (fun u => W u α) p * sliceTangentVec4 Φ₀ 1 p β)) := by
  intro Ψ₂ h₁ h₂
  obtain ⟨hΨ₂_p, hpΨ₂_0, hpΨ₂_j, hQ_ij, hR_0j, ⟨R₀, hR₀_cont, hR₀_eq, hR₀_p⟩⟩ :=
    pullback_add_u_pow_cofactors (c := (1 / 6 : ℝ)) (m := 3) (by decide) hS hS_sub hUK hUK_conv
      (fun α β => (hgK_cd α β).of_le (by norm_num)) hgK_symm
      (hΨ₁_cd.of_le (by norm_num)) (hW_cd.of_le (by norm_num))
      hmaps₁ hmaps₂ hp hp0 hΨ₁_p hpΨ₁_0 hpΨ₁_j
  have hΨ₂_cd : ContDiffOn ℝ 4 Ψ₂ S :=
    hΨ₁_cd.add (((contDiffOn_const.mul ((contDiffOn_coord4 0 S).pow 3))).smul
      (hW_cd.comp contDiff_projH4.contDiffOn fun w hw => projH4_mem_cylH4.mpr (hS_sub hw)))
  have hh₁_cd3 : ∀ a b : Fin 4, ContDiffOn ℝ 3 (fun w => h₁ w a b) S := by
    intro a b
    exact contDiffOn_pullbackSym2_4_nat 3 hS (by simpa using hΨ₁_cd) hmaps₁
      (fun α β => by simpa using hgK_cd α β) a b
  have hh₂_cd3 : ∀ a b : Fin 4, ContDiffOn ℝ 3 (fun w => h₂ w a b) S := by
    intro a b
    have hcd4 : ContDiffOn ℝ (((3 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) Ψ₂ S := by
      change ContDiffOn ℝ 4 Ψ₂ S; exact hΨ₂_cd
    exact contDiffOn_pullbackSym2_4_nat 3 hS hcd4 hmaps₂
      (fun α β => by simpa using hgK_cd α β) a b
  have hh₁_cd2 : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w a b) S := fun a b =>
    (hh₁_cd3 a b).of_le (by norm_num)
  have hh₂_cd2 : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w a b) S := fun a b =>
    (hh₂_cd3 a b).of_le (by norm_num)
  have hp1_sub_at : ∀ a b : Fin 4, ∀ w ∈ S,
      pderiv4 0 (fun z => h₂ z a b - h₁ z a b) w =
        pderiv4 0 (fun z => h₂ z a b) w - pderiv4 0 (fun z => h₁ z a b) w := fun a b w hw => by
    have hd2 : DifferentiableAt ℝ (fun z => h₂ z a b) w :=
      (((hh₂_cd2 a b).of_le (by norm_num)).contDiffAt (hS.mem_nhds hw)).differentiableAt one_ne_zero
    have hd1 : DifferentiableAt ℝ (fun z => h₁ z a b) w :=
      (((hh₁_cd2 a b).of_le (by norm_num)).contDiffAt (hS.mem_nhds hw)).differentiableAt one_ne_zero
    exact pderiv4_sub hd2 hd1 0
  have hp2_sub_at : ∀ a b : Fin 4, ∀ w ∈ S,
      pderiv4 0 (pderiv4 0 (fun z => h₂ z a b - h₁ z a b)) w =
        pderiv4 0 (pderiv4 0 (fun z => h₂ z a b)) w -
          pderiv4 0 (pderiv4 0 (fun z => h₁ z a b)) w := fun a b w hw => by
    have hev : pderiv4 0 (fun z => h₂ z a b - h₁ z a b) =ᶠ[𝓝 w]
        fun u => pderiv4 0 (fun z => h₂ z a b) u - pderiv4 0 (fun z => h₁ z a b) u := by
      filter_upwards [hS.mem_nhds hw] with u hu using hp1_sub_at a b u hu
    have hph₂_d : DifferentiableAt ℝ (pderiv4 0 (fun z => h₂ z a b)) w :=
      ((contDiffOn_pderiv4_of_open 1 0 hS (by simpa using hh₂_cd2 a b)).contDiffAt
        (hS.mem_nhds hw)).differentiableAt one_ne_zero
    have hph₁_d : DifferentiableAt ℝ (pderiv4 0 (fun z => h₁ z a b)) w :=
      ((contDiffOn_pderiv4_of_open 1 0 hS (by simpa using hh₁_cd2 a b)).contDiffAt
        (hS.mem_nhds hw)).differentiableAt one_ne_zero
    rw [pderiv4_eq_of_eventuallyEq hev 0, pderiv4_sub hph₂_d hph₁_d 0]
  have hp3_sub_p : ∀ a b : Fin 4,
      pderiv4 0 (pderiv4 0 (pderiv4 0 (fun z => h₂ z a b - h₁ z a b))) p =
        pderiv4 0 (pderiv4 0 (pderiv4 0 (fun z => h₂ z a b))) p -
          pderiv4 0 (pderiv4 0 (pderiv4 0 (fun z => h₁ z a b))) p := fun a b => by
    have hev : pderiv4 0 (pderiv4 0 (fun z => h₂ z a b - h₁ z a b)) =ᶠ[𝓝 p]
        fun u => pderiv4 0 (pderiv4 0 (fun z => h₂ z a b)) u -
          pderiv4 0 (pderiv4 0 (fun z => h₁ z a b)) u := by
      filter_upwards [hS.mem_nhds hp] with u hu using hp2_sub_at a b u hu
    have h2_cd : ContDiffOn ℝ 2 (pderiv4 0 (fun z => h₂ z a b)) S := by
      exact contDiffOn_pderiv4_of_open 2 0 hS (by simpa using hh₂_cd3 a b)
    have h1_cd : ContDiffOn ℝ 2 (pderiv4 0 (fun z => h₁ z a b)) S := by
      exact contDiffOn_pderiv4_of_open 2 0 hS (by simpa using hh₁_cd3 a b)
    have hd2 : DifferentiableAt ℝ (pderiv4 0 (pderiv4 0 (fun z => h₂ z a b))) p :=
      ((contDiffOn_pderiv4_of_open 1 0 hS (by simpa using h2_cd)).contDiffAt
        (hS.mem_nhds hp)).differentiableAt one_ne_zero
    have hd1 : DifferentiableAt ℝ (pderiv4 0 (pderiv4 0 (fun z => h₁ z a b))) p :=
      ((contDiffOn_pderiv4_of_open 1 0 hS (by simpa using h1_cd)).contDiffAt
        (hS.mem_nhds hp)).differentiableAt one_ne_zero
    rw [pderiv4_eq_of_eventuallyEq hev 0, pderiv4_sub hd2 hd1 0]
  have h0_all : ∀ i j : Fin 4, h₂ p i j = h₁ p i j := fun i j => by
    change pullbackSym2_4 Ψ₂ g_K p i j = pullbackSym2_4 Ψ₁ g_K p i j
    rw [pullbackSym2_4_apply, pullbackSym2_4_apply]
    have h2p : Ψ₂ p = Φ₀ p := hΨ₂_p
    rw [h2p, hΨ₁_p]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    have hpi : pderiv4 i (fun z => Ψ₂ z α) p = pderiv4 i (fun z => Ψ₁ z α) p := by
      by_cases hi : i = 0
      · subst hi; exact (hpΨ₂_0 α).trans (hpΨ₁_0 α).symm
      · exact (hpΨ₂_j i hi α).trans (hpΨ₁_j i hi α).symm
    have hpj : pderiv4 j (fun z => Ψ₂ z β) p = pderiv4 j (fun z => Ψ₁ z β) p := by
      by_cases hj : j = 0
      · subst hj; exact (hpΨ₂_0 β).trans (hpΨ₁_0 β).symm
      · exact (hpΨ₂_j j hj β).trans (hpΨ₁_j j hj β).symm
    rw [hpi, hpj]
  obtain ⟨_, hp1_00, hp2_00⟩ := pderiv4_zero_two_of_eq_half_sq_mul hS
    ((hh₂_cd2 0 0).sub (hh₁_cd2 0 0)) hp hp0 hR₀_cont
    (fun w hw => by
      change pullbackSym2_4 Ψ₂ g_K w 0 0 - pullbackSym2_4 Ψ₁ g_K w 0 0 =
        (1 / 2 : ℝ) * (w 0) ^ 2 * R₀ w
      have h : pullbackSym2_4 Ψ₂ g_K w 0 0 - pullbackSym2_4 Ψ₁ g_K w 0 0 =
          ((3 : ℕ) : ℝ) * (1 / 6 : ℝ) * (w 0) ^ (3 - 1) * R₀ w := hR₀_eq w hw
      rw [h]; push_cast; ring)
  rw [hp1_sub_at 0 0 p hp] at hp1_00
  rw [hp2_sub_at 0 0 p hp, hR₀_p] at hp2_00
  have hp1_0j : ∀ j : Fin 4, j ≠ 0 →
      pderiv4 0 (fun w => h₂ w 0 j) p = pderiv4 0 (fun w => h₁ w 0 j) p ∧
      pderiv4 0 (pderiv4 0 (fun w => h₂ w 0 j)) p =
        pderiv4 0 (pderiv4 0 (fun w => h₁ w 0 j)) p +
          slicePair4 g_K Φ₀ p (W p) (sliceTangentVec4 Φ₀ j p) := by
    intro j hj
    obtain ⟨R, hR_cont, hR_eq, hR_p⟩ := hR_0j j hj
    obtain ⟨_, h1, h2⟩ := pderiv4_zero_two_of_eq_half_sq_mul hS
      ((hh₂_cd2 0 j).sub (hh₁_cd2 0 j)) hp hp0 hR_cont
      (fun w hw => by
        change pullbackSym2_4 Ψ₂ g_K w 0 j - pullbackSym2_4 Ψ₁ g_K w 0 j =
          (1 / 2 : ℝ) * (w 0) ^ 2 * R w
        have h : pullbackSym2_4 Ψ₂ g_K w 0 j - pullbackSym2_4 Ψ₁ g_K w 0 j =
            ((3 : ℕ) : ℝ) * (1 / 6 : ℝ) * (w 0) ^ (3 - 1) * R w := hR_eq w hw
        rw [h]; push_cast; ring)
    rw [hp1_sub_at 0 j p hp] at h1
    rw [hp2_sub_at 0 j p hp, hR_p] at h2
    exact ⟨by linarith, by linarith⟩
  have hp_ij : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      pderiv4 0 (fun w => h₂ w i j) p = pderiv4 0 (fun w => h₁ w i j) p ∧
      pderiv4 0 (pderiv4 0 (fun w => h₂ w i j)) p =
        pderiv4 0 (pderiv4 0 (fun w => h₁ w i j)) p := by
    intro i j hi hj
    obtain ⟨Q, hQ_cont, hQ_eq, _⟩ := hQ_ij i j hi hj
    obtain ⟨_, h1, h2, _⟩ := pderiv4_zero_three_of_eq_sixth_cube_mul hS
      ((hh₂_cd3 i j).sub (hh₁_cd3 i j)) hp hp0 hQ_cont
      (fun w hw => hQ_eq w hw)
    rw [hp1_sub_at i j p hp] at h1
    rw [hp2_sub_at i j p hp] at h2
    exact ⟨by linarith, by linarith⟩
  have hsym_mat : ∀ z : Vec4, ∀ a b : Fin 4,
      Ψ₁ z ∈ U_K → Ψ₂ z ∈ U_K → h₂ z a b = h₂ z b a ∧ h₁ z a b = h₁ z b a := by
    intro z a b hz1 hz2
    constructor
    · change pullbackSym2_4 Ψ₂ g_K z a b = pullbackSym2_4 Ψ₂ g_K z b a
      rw [pullbackSym2_4_apply, pullbackSym2_4_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [(hgK_symm _ hz2).apply β α]; ring
    · change pullbackSym2_4 Ψ₁ g_K z a b = pullbackSym2_4 Ψ₁ g_K z b a
      rw [pullbackSym2_4_apply, pullbackSym2_4_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [(hgK_symm _ hz1).apply β α]; ring
  have hp1_all : ∀ i j : Fin 4,
      pderiv4 0 (fun w => h₂ w i j) p = pderiv4 0 (fun w => h₁ w i j) p := by
    intro i j
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj; linarith
      · exact (hp1_0j j hj).1
    · by_cases hj : j = 0
      · subst hj
        have hev2 : (fun w => h₂ w i 0) =ᶠ[𝓝 p] fun w => h₂ w 0 i := by
          filter_upwards [hS.mem_nhds hp] with w hw
          exact (hsym_mat w i 0 (hmaps₁ hw) (hmaps₂ hw)).1
        have hev1 : (fun w => h₁ w i 0) =ᶠ[𝓝 p] fun w => h₁ w 0 i := by
          filter_upwards [hS.mem_nhds hp] with w hw
          exact (hsym_mat w i 0 (hmaps₁ hw) (hmaps₂ hw)).2
        rw [pderiv4_eq_of_eventuallyEq hev2 0, pderiv4_eq_of_eventuallyEq hev1 0]
        exact (hp1_0j i hi).1
      · exact (hp_ij i j hi hj).1
  refine ⟨hΨ₂_p, hpΨ₂_0, hpΨ₂_j, h0_all, hp1_all,
    fun i j hi hj => (hp_ij i j hi hj).2, by linarith,
    fun j hj => (hp1_0j j hj).2, ?_⟩
  obtain ⟨Q, hQ_cont, hQ_eq, hQ_p⟩ := hQ_ij 1 1 (by decide) (by decide)
  obtain ⟨_, _, _, h3⟩ := pderiv4_zero_three_of_eq_sixth_cube_mul hS
    ((hh₂_cd3 1 1).sub (hh₁_cd3 1 1)) hp hp0 hQ_cont
    (fun w hw => hQ_eq w hw)
  rw [hp3_sub_p 1 1, hQ_p] at h3
  have hsym_Φp : (g_K (Φ₀ p)).IsSymm := by
    rw [← hΨ₁_p]; exact hgK_symm _ (hmaps₁ hp)
  have hswap11 :
      (∑ α : Fin 4, ∑ β : Fin 4,
        g_K (Φ₀ p) α β *
          (pderiv4 1 (fun u => W u α) p * sliceTangentVec4 Φ₀ 1 p β +
           sliceTangentVec4 Φ₀ 1 p α * pderiv4 1 (fun u => W u β) p)) =
      2 * (∑ α : Fin 4, ∑ β : Fin 4,
        g_K (Φ₀ p) α β * pderiv4 1 (fun u => W u α) p * sliceTangentVec4 Φ₀ 1 p β) := by
    have hsw : (∑ α : Fin 4, ∑ β : Fin 4,
          g_K (Φ₀ p) α β * sliceTangentVec4 Φ₀ 1 p α * pderiv4 1 (fun u => W u β) p) =
        ∑ α : Fin 4, ∑ β : Fin 4,
          g_K (Φ₀ p) α β * pderiv4 1 (fun u => W u α) p * sliceTangentVec4 Φ₀ 1 p β := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [hsym_Φp.apply β α]; ring
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]
    rw [hsw]; ring
  linarith

/-! ### 2B. Unified Cubic Collar Builder (`doubleNullCubicCollar4`) -/

lemma contDiffOn_nullSlicePhi1 (r : ℕ) {v_lo v_hi : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4} {Ω₀ : Vec4 → ℝ}
    (hgK_cd : ∀ α β : Fin 4, ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun z => g_K z α β) U_K)
    (hΦ₀_proj : ∀ u : Vec4, Φ₀ (projH4 u) = Φ₀ u)
    (hΦ₀_cd : ContDiffOn ℝ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) Φ₀ (cylH4 v_lo v_hi))
    (hΦ₀_maps : MapsTo Φ₀ (cylH4 v_lo v_hi) U_K)
    (hΩ₀_cd : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) Ω₀ (cylH4 v_lo v_hi))
    (hΩ₀_ne : ∀ u ∈ cylH4 v_lo v_hi, Ω₀ u ≠ 0)
    (hdet0 : ∀ u ∈ cylH4 v_lo v_hi,
      slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 2 u) (sliceTangentVec4 Φ₀ 2 u) *
        slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 3 u) (sliceTangentVec4 Φ₀ 3 u) -
        (slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 2 u) (sliceTangentVec4 Φ₀ 3 u)) ^ 2 ≠ 0)
    (hcr : ∀ u ∈ cylH4 v_lo v_hi,
      slicePair4 g_K Φ₀ u (basisVec4 1) (sliceTangentVec4 Φ₀ 1 u) ≠ 0) :
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (nullSlicePhi1 g_K Φ₀ Ω₀) (cylH4 v_lo v_hi) := by
  have hcd_p : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Vec4 → F},
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) g (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun z => g (projH4 z)) (cylH4 v_lo v_hi) := fun hg =>
    hg.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz
  have hV_cd : ∀ i : Fin 4,
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (sliceTangentVec4 Φ₀ i) (cylH4 v_lo v_hi) :=
    fun i => contDiffOn_sliceTangentVec4 hΦ₀_cd i
  have hΦ₀_r : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) Φ₀ (cylH4 v_lo v_hi) :=
    hΦ₀_cd.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.le_succ r)))
  have hΦ₀p_cd := hcd_p hΦ₀_r
  have hΦ₀p_maps : MapsTo (fun w => Φ₀ (projH4 w)) (cylH4 v_lo v_hi) U_K := fun w hw => by
    dsimp only; rw [hΦ₀_proj]; exact hΦ₀_maps hw
  have hsp_cd : ∀ {A B : Vec4 → Vec4},
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) A (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) B (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
        (fun w => slicePair4 g_K Φ₀ (projH4 w) (A (projH4 w)) (B (projH4 w)))
        (cylH4 v_lo v_hi) := fun hA hB => by
    have hc := contDiffOn_slicePair4 hgK_cd hΦ₀p_cd hΦ₀p_maps (hcd_p hA) (hcd_p hB)
    exact hc.congr fun w _ => by simp [slicePair4_projH4]
  have hg22_cd := hsp_cd (hV_cd 2) (hV_cd 2)
  have hg23_cd := hsp_cd (hV_cd 2) (hV_cd 3)
  have hg33_cd := hsp_cd (hV_cd 3) (hV_cd 3)
  have hΔ_cd := (hg22_cd.mul hg33_cd).sub (hg23_cd.pow 2)
  have hΔ_ne : ∀ w ∈ cylH4 v_lo v_hi,
      slicePair4 g_K Φ₀ (projH4 w)
          (sliceTangentVec4 Φ₀ 2 (projH4 w)) (sliceTangentVec4 Φ₀ 2 (projH4 w)) *
        slicePair4 g_K Φ₀ (projH4 w)
          (sliceTangentVec4 Φ₀ 3 (projH4 w)) (sliceTangentVec4 Φ₀ 3 (projH4 w)) -
        (slicePair4 g_K Φ₀ (projH4 w)
          (sliceTangentVec4 Φ₀ 2 (projH4 w)) (sliceTangentVec4 Φ₀ 3 (projH4 w))) ^ 2 ≠ 0 :=
    fun w hw => hdet0 (projH4 w) (projH4_mem_cylH4.mpr hw)
  have her2_cd := hsp_cd (contDiffOn_const (c := basisVec4 1)) (hV_cd 2)
  have her3_cd := hsp_cd (contDiffOn_const (c := basisVec4 1)) (hV_cd 3)
  have hcr_cd := hsp_cd (contDiffOn_const (c := basisVec4 1)) (hV_cd 1)
  have hc2_cd := ((hg33_cd.mul her2_cd).sub (hg23_cd.mul her3_cd)).div hΔ_cd hΔ_ne
  have hc3_cd := ((hg23_cd.neg.mul her2_cd).add (hg22_cd.mul her3_cd)).div hΔ_cd hΔ_ne
  have herp_cd := ((contDiffOn_const (c := basisVec4 1)).sub
    (hc2_cd.smul (hcd_p (hV_cd 2)))).sub (hc3_cd.smul (hcd_p (hV_cd 3)))
  have hΩp_cd := hcd_p hΩ₀_cd
  let Et : Vec4 → Vec4 := fun w =>
    let p := projH4 w
    let V₁ := sliceTangentVec4 Φ₀ 1 p
    let V₂ := sliceTangentVec4 Φ₀ 2 p
    let V₃ := sliceTangentVec4 Φ₀ 3 p
    let g22 := slicePair4 g_K Φ₀ p V₂ V₂
    let g23 := slicePair4 g_K Φ₀ p V₂ V₃
    let g33 := slicePair4 g_K Φ₀ p V₃ V₃
    let Δ₀ := g22 * g33 - g23 ^ 2
    let er := basisVec4 1
    let er2 := slicePair4 g_K Φ₀ p er V₂
    let er3 := slicePair4 g_K Φ₀ p er V₃
    let c2 := (g33 * er2 - g23 * er3) / Δ₀
    let c3 := (-g23 * er2 + g22 * er3) / Δ₀
    let er_perp := er - c2 • V₂ - c3 • V₃
    let cr := slicePair4 g_K Φ₀ p er V₁
    (-2 * (Ω₀ p) ^ 2 / cr) • er_perp
  have hEt_cd : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) Et (cylH4 v_lo v_hi) :=
    (((contDiffOn_const (c := (-2 : ℝ))).mul (hΩp_cd.pow 2)).div hcr_cd
      (fun w hw => hcr (projH4 w) (projH4_mem_cylH4.mpr hw))).smul herp_cd
  have hEt_proj : ∀ w : Vec4, Et (projH4 w) = Et w := fun w => by simp [Et]
  have hEt_pair : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (fun w => slicePair4 g_K Φ₀ (projH4 w) (Et w) (Et w)) (cylH4 v_lo v_hi) :=
    (contDiffOn_slicePair4 hgK_cd hΦ₀p_cd hΦ₀p_maps hEt_cd hEt_cd).congr
      fun w _ => by simp [slicePair4_projH4]
  exact hEt_cd.add ((hEt_pair.div (contDiffOn_const.mul (hΩp_cd.pow 2))
    (fun w hw => mul_ne_zero (by norm_num)
      (pow_ne_zero 2 (hΩ₀_ne (projH4 w) (projH4_mem_cylH4.mpr hw))))).smul (hcd_p (hV_cd 1)))

lemma gramSolve4_projH4 (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (Ω₀ : Vec4 → ℝ)
    (w : Vec4) (a₀ a₁ a₂ a₃ : ℝ) :
    gramSolve4 g_K Φ₀ Ω₀ (projH4 w) a₀ a₁ a₂ a₃ = gramSolve4 g_K Φ₀ Ω₀ w a₀ a₁ a₂ a₃ := by
  simp [gramSolve4]

lemma contDiffOn_gramSolve4 (r : ℕ) {v_lo v_hi : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4} {Ω₀ a₀ a₁ a₂ a₃ : Vec4 → ℝ}
    (hgK_cd : ∀ α β : Fin 4, ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun z => g_K z α β) U_K)
    (hΦ₀_proj : ∀ u : Vec4, Φ₀ (projH4 u) = Φ₀ u)
    (hΦ₀_cd : ContDiffOn ℝ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) Φ₀ (cylH4 v_lo v_hi))
    (hΦ₀_maps : MapsTo Φ₀ (cylH4 v_lo v_hi) U_K)
    (hΩ₀_cd : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) Ω₀ (cylH4 v_lo v_hi))
    (hΩ₀_ne : ∀ u ∈ cylH4 v_lo v_hi, Ω₀ u ≠ 0)
    (hdet0 : ∀ u ∈ cylH4 v_lo v_hi,
      slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 2 u) (sliceTangentVec4 Φ₀ 2 u) *
        slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 3 u) (sliceTangentVec4 Φ₀ 3 u) -
        (slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 2 u) (sliceTangentVec4 Φ₀ 3 u)) ^ 2 ≠ 0)
    (hcr : ∀ u ∈ cylH4 v_lo v_hi,
      slicePair4 g_K Φ₀ u (basisVec4 1) (sliceTangentVec4 Φ₀ 1 u) ≠ 0)
    (ha₀ : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) a₀ (cylH4 v_lo v_hi))
    (ha₁ : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) a₁ (cylH4 v_lo v_hi))
    (ha₂ : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) a₂ (cylH4 v_lo v_hi))
    (ha₃ : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) a₃ (cylH4 v_lo v_hi)) :
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (fun w => gramSolve4 g_K Φ₀ Ω₀ w (a₀ w) (a₁ w) (a₂ w) (a₃ w)) (cylH4 v_lo v_hi) := by
  have hcd_p : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Vec4 → F},
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) g (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun z => g (projH4 z)) (cylH4 v_lo v_hi) := fun hg =>
    hg.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz
  have hΦ₁_cd := contDiffOn_nullSlicePhi1 r hgK_cd hΦ₀_proj hΦ₀_cd hΦ₀_maps hΩ₀_cd hΩ₀_ne hdet0 hcr
  have hV_cd : ∀ i : Fin 4,
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (sliceTangentVec4 Φ₀ i) (cylH4 v_lo v_hi) :=
    fun i => contDiffOn_sliceTangentVec4 hΦ₀_cd i
  have hΦ₀_r : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) Φ₀ (cylH4 v_lo v_hi) :=
    hΦ₀_cd.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.le_succ r)))
  have hΦ₀p_cd := hcd_p hΦ₀_r
  have hΦ₀p_maps : MapsTo (fun w => Φ₀ (projH4 w)) (cylH4 v_lo v_hi) U_K := fun w hw => by
    dsimp only; rw [hΦ₀_proj]; exact hΦ₀_maps hw
  have hsp_cd : ∀ {A B : Vec4 → Vec4},
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) A (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) B (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
        (fun w => slicePair4 g_K Φ₀ (projH4 w) (A (projH4 w)) (B (projH4 w)))
        (cylH4 v_lo v_hi) := fun hA hB => by
    have hc := contDiffOn_slicePair4 hgK_cd hΦ₀p_cd hΦ₀p_maps (hcd_p hA) (hcd_p hB)
    exact hc.congr fun w _ => by simp [slicePair4_projH4]
  have hg22_cd := hsp_cd (hV_cd 2) (hV_cd 2)
  have hg23_cd := hsp_cd (hV_cd 2) (hV_cd 3)
  have hg33_cd := hsp_cd (hV_cd 3) (hV_cd 3)
  have hΔ_cd := (hg22_cd.mul hg33_cd).sub (hg23_cd.pow 2)
  have hΔ_ne : ∀ w ∈ cylH4 v_lo v_hi,
      slicePair4 g_K Φ₀ (projH4 w)
          (sliceTangentVec4 Φ₀ 2 (projH4 w)) (sliceTangentVec4 Φ₀ 2 (projH4 w)) *
        slicePair4 g_K Φ₀ (projH4 w)
          (sliceTangentVec4 Φ₀ 3 (projH4 w)) (sliceTangentVec4 Φ₀ 3 (projH4 w)) -
        (slicePair4 g_K Φ₀ (projH4 w)
          (sliceTangentVec4 Φ₀ 2 (projH4 w)) (sliceTangentVec4 Φ₀ 3 (projH4 w))) ^ 2 ≠ 0 :=
    fun w hw => hdet0 (projH4 w) (projH4_mem_cylH4.mpr hw)
  have hΩp_cd := hcd_p hΩ₀_cd
  have h2Ω_cd : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (fun w => 2 * (Ω₀ (projH4 w)) ^ 2) (cylH4 v_lo v_hi) :=
    contDiffOn_const.mul (hΩp_cd.pow 2)
  have h2Ω_ne : ∀ w ∈ cylH4 v_lo v_hi, 2 * (Ω₀ (projH4 w)) ^ 2 ≠ 0 := fun w hw =>
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (hΩ₀_ne (projH4 w) (projH4_mem_cylH4.mpr hw)))
  exact ((((ha₁.neg.div h2Ω_cd h2Ω_ne).smul (hcd_p hΦ₁_cd)).add
    ((ha₀.neg.div h2Ω_cd h2Ω_ne).smul (hcd_p (hV_cd 1)))).add
    ((((hg33_cd.mul ha₂).sub (hg23_cd.mul ha₃)).div hΔ_cd hΔ_ne).smul (hcd_p (hV_cd 2)))).add
    ((((hg23_cd.neg.mul ha₂).add (hg22_cd.mul ha₃)).div hΔ_cd hΔ_ne).smul (hcd_p (hV_cd 3)))

/-- Constant-drift `Fin 1` linear operator `y ↦ κ • y` for `solveConstKappaVODE`. -/
def constKappaFin1ODE_A4 (κ : ℝ) : Vec4 → ((Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) :=
  fun _ => κ • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)

/-- Zero-loss scalar linear `v`-ODE solver on `cylH4 v_lo v_hi` (`v₀ ∈ Ioo v_lo v_hi`):
solves `pderiv4 1 q z = κ * q z + F (projH4 z)` with `q|_{v = v₀} = q0 (projH4 z)`. -/
def solveConstKappaVODE {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi) (κ : ℝ)
    (F : Vec4 → ℝ) (hF : ContinuousOn (fun z => F (projH4 z)) (cylH4 v_lo v_hi))
    (q0 : Vec4 → ℝ) (z : Vec4) : ℝ :=
  have hF_vec : ContinuousOn (fun w (_ : Fin 1) => F (projH4 w)) (cylH4 v_lo v_hi) :=
    continuousOn_pi.mpr fun _ => hF
  solveLinearVODE hv₀ (hA := (continuousOn_const : ContinuousOn (constKappaFin1ODE_A4 κ) _))
    hF_vec (fun w (_ : Fin 1) => q0 (projH4 w)) z 0

lemma solveConstKappaVODE_spec {s : ℕ} {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi) (κ : ℝ)
    {F q0 : Vec4 → ℝ}
    (hF_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) F (cylH4 v_lo v_hi))
    (hq0_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) q0 (cylH4 v_lo v_hi)) :
    let hFp_cont : ContinuousOn (fun z => F (projH4 z)) (cylH4 v_lo v_hi) :=
      (cd_projH4 hF_s).continuousOn
    let q := solveConstKappaVODE hv₀ κ F hFp_cont q0
    ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) q (cylH4 v_lo v_hi) ∧
    (∀ z : Vec4, q (projH4 z) = q z) ∧
    (∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 → z 1 = v₀ → q z = q0 z) ∧
    (1 ≤ s → ∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 → pderiv4 1 q z = κ * q z + F z) := by
  intro hFp_cont q
  have hA_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (constKappaFin1ODE_A4 κ) (cylH4 v_lo v_hi) :=
    contDiffOn_const
  have hF_vec_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞)
      (fun w (_ : Fin 1) => F (projH4 w)) (cylH4 v_lo v_hi) :=
    contDiffOn_vecFinField fun _ => cd_projH4 hF_s
  have hy0_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞)
      (fun w (_ : Fin 1) => q0 (projH4 w)) (cylH4 v_lo v_hi) :=
    contDiffOn_vecFinField fun _ => cd_projH4 hq0_s
  let Q := solveLinearVODE hv₀ hA_s.continuousOn hF_vec_s.continuousOn
    (fun w (_ : Fin 1) => q0 (projH4 w))
  have hQ_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) Q (cylH4 v_lo v_hi) :=
    contDiffOn_solveLinearVODE hv₀ hA_s hF_vec_s hy0_s
  refine ⟨contDiffOn_pi.mp hQ_cd 0, ?_, ?_, ?_⟩
  · intro z
    exact congr_fun (solveLinearVODE_projH4 hv₀ hA_s.continuousOn hF_vec_s.continuousOn
      (fun w (_ : Fin 1) => q0 (projH4 w)) z) 0
  · intro z hz hz0 hz1
    have hmz : mkVec4 0 v₀ (z 2) (z 3) = z := by ext i; fin_cases i <;> simp [hz0, hz1]
    have hQv := solveLinearVODE_at_v0 hv₀ hA_s.continuousOn hF_vec_s.continuousOn
      (fun w (_ : Fin 1) => q0 (projH4 w)) hz hz1
    rw [hmz] at hQv
    change Q z 0 = q0 z
    simpa [projH4_eq_self hz0] using congr_fun hQv 0
  · intro hs1 z hz hz0
    have hpQ := pderiv4_one_solveLinearVODE hs1 hv₀ hA_s hF_vec_s hy0_s hz 0
    have hQq : Q z 0 = q z := rfl
    change pderiv4 1 q z = _ at hpQ
    simp only [constKappaFin1ODE_A4, _root_.smul_apply, ContinuousLinearMap.id_apply,
      Pi.smul_apply, smul_eq_mul, hQq, projH4_eq_self hz0] at hpQ
    exact hpQ

/-- Continuous linear `(X, Y)`-rescaling `(u, v, X, Y) ↦ (u, v, c * X, c * Y)`. -/
def scaleXY4CLM (c : ℝ) : Vec4 →L[ℝ] Vec4 :=
  (coordCLM4 0).smulRight (basisVec4 0) +
    (coordCLM4 1).smulRight (basisVec4 1) +
    (c • coordCLM4 2).smulRight (basisVec4 2) +
    (c • coordCLM4 3).smulRight (basisVec4 3)

@[simp] lemma scaleXY4CLM_apply (c : ℝ) (w : Vec4) :
    scaleXY4CLM c w = mkVec4 (w 0) (w 1) (c * w 2) (c * w 3) := by
  ext i; fin_cases i <;> simp [scaleXY4CLM, coordCLM4_apply, basisVec4_apply]

/-- Scaled `u`-slab `{w : Vec4 | |w 0| < ε_u ∧ w 1 ∈ Ioo v_lo v_hi ∧ (w 2)² + (w 3)² < 4 * c²}`. -/
def scaledSlabCylH4 (c ε_u v_lo v_hi : ℝ) : Set Vec4 :=
  {w : Vec4 | |w 0| < ε_u ∧ w 1 ∈ Ioo v_lo v_hi ∧ (w 2) ^ 2 + (w 3) ^ 2 < 4 * c ^ 2}

lemma isOpen_scaledSlabCylH4 (c ε_u v_lo v_hi : ℝ) :
    IsOpen (scaledSlabCylH4 c ε_u v_lo v_hi) := by
  have h0 : IsOpen {w : Vec4 | |w 0| < ε_u} :=
    isOpen_lt (continuous_abs.comp (coordCLM4 0).continuous) continuous_const
  have h1 : IsOpen {w : Vec4 | w 1 ∈ Ioo v_lo v_hi} :=
    isOpen_Ioo.preimage (coordCLM4 1).continuous
  have h2 : IsOpen {w : Vec4 | (w 2) ^ 2 + (w 3) ^ 2 < 4 * c ^ 2} :=
    isOpen_lt (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2))
      continuous_const
  exact h0.inter (h1.inter h2)

/-- Three-step 1D `u³`-Hadamard division on `scaledSlabCylH4 c ε_u v_lo v_hi` (`0 < c`, `r ≥ 3`). -/
lemma hadamard_coord0_cube_on_scaled_slab {r : ℕ} (hr : 3 ≤ r) {c ε_u v_lo v_hi : ℝ}
    (hc : 0 < c) (hε_u : 0 < ε_u)
    {F : Vec4 → ℝ}
    (hF : ContDiffOn ℝ (((r + 3 : ℕ) : ℕ∞) : WithTop ℕ∞) F (scaledSlabCylH4 c ε_u v_lo v_hi))
    (hF0 : ∀ w ∈ scaledSlabCylH4 c ε_u v_lo v_hi, w 0 = 0 → F w = 0)
    (hF1 : ∀ w ∈ scaledSlabCylH4 c ε_u v_lo v_hi, w 0 = 0 → pderiv4 0 F w = 0)
    (hF2 : ∀ w ∈ scaledSlabCylH4 c ε_u v_lo v_hi, w 0 = 0 → pderiv4 0 (pderiv4 0 F) w = 0) :
    ∃ Rem : Vec4 → ℝ,
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) Rem (scaledSlabCylH4 c ε_u v_lo v_hi) ∧
      (∀ w ∈ scaledSlabCylH4 c ε_u v_lo v_hi, F w = (w 0) ^ 3 * Rem w) ∧
      (∀ w ∈ scaledSlabCylH4 c ε_u v_lo v_hi, w 0 = 0 →
        6 * Rem w = pderiv4 0 (pderiv4 0 (pderiv4 0 F)) w) := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hmaps_to : MapsTo (scaleXY4CLM c) (slabCylH4 ε_u v_lo v_hi)
      (scaledSlabCylH4 c ε_u v_lo v_hi) := by
    intro w ⟨⟨hv, hρ⟩, hu⟩
    refine ⟨abs_lt.mpr (by simpa using hu), by simpa using hv, ?_⟩
    simp only [scaleXY4CLM_apply, mkVec4_two, mkVec4_three]
    nlinarith [sq_pos_of_pos hc]
  have hmaps_inv : MapsTo (scaleXY4CLM c⁻¹) (scaledSlabCylH4 c ε_u v_lo v_hi)
      (slabCylH4 ε_u v_lo v_hi) := by
    intro z ⟨hu, hv, hρ⟩
    refine ⟨⟨by simpa using hv, ?_⟩, by simpa using abs_lt.mp hu⟩
    simp only [scaleXY4CLM_apply, mkVec4_two, mkVec4_three]
    have h1 : (c⁻¹ * z 2) ^ 2 + (c⁻¹ * z 3) ^ 2 = ((z 2) ^ 2 + (z 3) ^ 2) / c ^ 2 := by
      field_simp [hc_ne]
    rw [h1, div_lt_iff₀ (sq_pos_of_pos hc)]
    exact hρ
  have hleft_inv : ∀ z : Vec4, scaleXY4CLM c (scaleXY4CLM c⁻¹ z) = z := fun z => by
    ext i; fin_cases i <;> simp [scaleXY4CLM_apply, mul_inv_cancel_left₀ hc_ne]
  have hp0_scale : ∀ {G : Vec4 → ℝ} {w : Vec4},
      DifferentiableAt ℝ G (scaleXY4CLM c w) →
      pderiv4 0 (fun u => G (scaleXY4CLM c u)) w = pderiv4 0 G (scaleXY4CLM c w) := by
    intro G w hdG
    unfold pderiv4
    change fderiv ℝ (G ∘ ⇑(scaleXY4CLM c)) w (basisVec4 0) = fderiv ℝ G (scaleXY4CLM c w) (basisVec4 0)
    rw [fderiv_comp w hdG (scaleXY4CLM c).differentiableAt, (scaleXY4CLM c).fderiv]
    have hb0 : scaleXY4CLM c (basisVec4 0) = basisVec4 0 := by
      ext i; fin_cases i <;> simp [scaleXY4CLM_apply, basisVec4_apply]
    simp [hb0]
  have hopen_sc := isOpen_scaledSlabCylH4 c ε_u v_lo v_hi
  let Fc : Vec4 → ℝ := fun w => F (scaleXY4CLM c w)
  have hFc_cd : ContDiffOn ℝ (((r + 3 : ℕ) : ℕ∞) : WithTop ℕ∞) Fc (slabCylH4 ε_u v_lo v_hi) :=
    hF.comp (scaleXY4CLM c).contDiff.contDiffOn hmaps_to
  have hdF : ∀ z ∈ scaledSlabCylH4 c ε_u v_lo v_hi, DifferentiableAt ℝ F z := fun z hz =>
    ((hF.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega)))).contDiffAt
      (hopen_sc.mem_nhds hz)).differentiableAt one_ne_zero
  have hpF_cd2 : ContDiffOn ℝ 2 (pderiv4 0 F) (scaledSlabCylH4 c ε_u v_lo v_hi) :=
    contDiffOn_pderiv4_of_open 2 0 hopen_sc
      (hF.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))))
  have hdpF : ∀ z ∈ scaledSlabCylH4 c ε_u v_lo v_hi, DifferentiableAt ℝ (pderiv4 0 F) z :=
    fun z hz => ((hpF_cd2.of_le (by norm_num)).contDiffAt (hopen_sc.mem_nhds hz)).differentiableAt
      one_ne_zero
  have hp2F_cd1 : ContDiffOn ℝ 1 (pderiv4 0 (pderiv4 0 F)) (scaledSlabCylH4 c ε_u v_lo v_hi) :=
    contDiffOn_pderiv4_of_open 1 0 hopen_sc (by simpa using hpF_cd2)
  have hdp2F : ∀ z ∈ scaledSlabCylH4 c ε_u v_lo v_hi,
      DifferentiableAt ℝ (pderiv4 0 (pderiv4 0 F)) z := fun z hz =>
    (hp2F_cd1.contDiffAt (hopen_sc.mem_nhds hz)).differentiableAt one_ne_zero
  have hopen_sl := isOpen_slabCylH4 ε_u v_lo v_hi
  have hp1_Fc : ∀ w ∈ slabCylH4 ε_u v_lo v_hi, pderiv4 0 Fc w = pderiv4 0 F (scaleXY4CLM c w) :=
    fun w hw => hp0_scale (hdF _ (hmaps_to hw))
  have hp2_Fc : ∀ w ∈ slabCylH4 ε_u v_lo v_hi,
      pderiv4 0 (pderiv4 0 Fc) w = pderiv4 0 (pderiv4 0 F) (scaleXY4CLM c w) := by
    intro w hw
    have hev : pderiv4 0 Fc =ᶠ[𝓝 w] fun u => pderiv4 0 F (scaleXY4CLM c u) := by
      filter_upwards [hopen_sl.mem_nhds hw] with u hu using hp1_Fc u hu
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    exact hp0_scale (hdpF _ (hmaps_to hw))
  have hp3_Fc : ∀ w ∈ slabCylH4 ε_u v_lo v_hi,
      pderiv4 0 (pderiv4 0 (pderiv4 0 Fc)) w =
        pderiv4 0 (pderiv4 0 (pderiv4 0 F)) (scaleXY4CLM c w) := by
    intro w hw
    have hev : pderiv4 0 (pderiv4 0 Fc) =ᶠ[𝓝 w]
        fun u => pderiv4 0 (pderiv4 0 F) (scaleXY4CLM c u) := by
      filter_upwards [hopen_sl.mem_nhds hw] with u hu using hp2_Fc u hu
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    exact hp0_scale (hdp2F _ (hmaps_to hw))
  obtain ⟨Rem_c, hRem_c_cd, hRem_c_eq, hRem_c_0⟩ :=
    hadamard_coord0_cube_on_slab hr hε_u hFc_cd
      (fun w hw hw0 => hF0 _ (hmaps_to hw) (by simp [scaleXY4CLM_apply, hw0]))
      (fun w hw hw0 => by
        rw [hp1_Fc w hw]; exact hF1 _ (hmaps_to hw) (by simp [scaleXY4CLM_apply, hw0]))
      (fun w hw hw0 => by
        rw [hp2_Fc w hw]; exact hF2 _ (hmaps_to hw) (by simp [scaleXY4CLM_apply, hw0]))
  refine ⟨fun z => Rem_c (scaleXY4CLM c⁻¹ z),
    hRem_c_cd.comp (scaleXY4CLM c⁻¹).contDiff.contDiffOn hmaps_inv,
    fun z hz => ?_, fun z hz hz0 => ?_⟩
  · have h := hRem_c_eq (scaleXY4CLM c⁻¹ z) (hmaps_inv hz)
    dsimp [Fc] at h
    rw [hleft_inv z] at h
    simpa [scaleXY4CLM_apply] using h
  · have h := hRem_c_0 (scaleXY4CLM c⁻¹ z) (hmaps_inv hz) (by simp [scaleXY4CLM_apply, hz0])
    rw [hp3_Fc (scaleXY4CLM c⁻¹ z) (hmaps_inv hz), hleft_inv z] at h
    exact h

/-- Explicit cofactor formula for the `4 × 4` Jacobian determinant `(jacobianMat4 Ψ p).det` along
`{p 0 = 0}` whenever `∂₀ Ψ(p) = nullSlicePhi1 g_K Φ₀ Ω₀ p` and `∂_j Ψ(p) = sliceTangentVec4 Φ₀ j p`
(`j ∈ {1, 2, 3}`):
`(jacobianMat4 Ψ p).det = (2 * Ω₀(p)² / ⟨e_r, V₁⟩) * det_{(0, 2, 3)} [V₁, V₂, V₃]`. -/
lemma det_jacobian_nullSlice_on_H {g_K : Sym2Field4} {Φ₀ Ψ : Vec4 → Vec4} {Ω₀ : Vec4 → ℝ}
    {p : Vec4} (hp0 : p 0 = 0)
    (hp0_Ψ : ∀ α : Fin 4, pderiv4 0 (fun w => Ψ w α) p = nullSlicePhi1 g_K Φ₀ Ω₀ p α)
    (hpj_Ψ : ∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Ψ w α) p = sliceTangentVec4 Φ₀ j p α) :
    let V₁ := sliceTangentVec4 Φ₀ 1 p
    let V₂ := sliceTangentVec4 Φ₀ 2 p
    let V₃ := sliceTangentVec4 Φ₀ 3 p
    let cr := slicePair4 g_K Φ₀ p (basisVec4 1) V₁
    (jacobianMat4 Ψ p).det =
      (2 * (Ω₀ p) ^ 2 / cr) *
        (V₁ 0 * (V₂ 2 * V₃ 3 - V₂ 3 * V₃ 2) -
         V₂ 0 * (V₁ 2 * V₃ 3 - V₁ 3 * V₃ 2) +
         V₃ 0 * (V₁ 2 * V₂ 3 - V₁ 3 * V₂ 2)) := by
  intro V₁ V₂ V₃ cr
  have hpp : projH4 p = p := projH4_eq_self hp0
  let g22 := slicePair4 g_K Φ₀ p V₂ V₂
  let g23 := slicePair4 g_K Φ₀ p V₂ V₃
  let g33 := slicePair4 g_K Φ₀ p V₃ V₃
  let Δ₀ := g22 * g33 - g23 ^ 2
  let er := basisVec4 1
  let er2 := slicePair4 g_K Φ₀ p er V₂
  let er3 := slicePair4 g_K Φ₀ p er V₃
  let c2 := (g33 * er2 - g23 * er3) / Δ₀
  let c3 := (-g23 * er2 + g22 * er3) / Δ₀
  let er_perp := er - c2 • V₂ - c3 • V₃
  let E_tilde := (-2 * (Ω₀ p) ^ 2 / cr) • er_perp
  let lam := slicePair4 g_K Φ₀ p E_tilde E_tilde / (4 * (Ω₀ p) ^ 2)
  have hΦ₁_eq : nullSlicePhi1 g_K Φ₀ Ω₀ p = E_tilde + lam • V₁ := by
    simp only [nullSlicePhi1, hpp]
    rfl
  have hJ : jacobianMat4 Ψ p =
      Matrix.of (fun α j : Fin 4 =>
        if j = 0 then (E_tilde α + lam * V₁ α)
        else if j = 1 then V₁ α
        else if j = 2 then V₂ α
        else V₃ α) := by
    ext α j
    dsimp only [jacobianMat4, Matrix.of_apply]
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, hp0_Ψ α, hΦ₁_eq, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
    · simp [hpj_Ψ 1 (by decide) α, V₁]
    · simp [hpj_Ψ 2 (by decide) α, V₂]
    · simp [hpj_Ψ 3 (by decide) α, V₃]
  rw [hJ, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.succAbove, Fin.castSucc_zero, Fin.castSucc_one,
    Fin.reduceCastSucc, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc,
    Fin.isValue, Fin.reduceEq, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
    Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply, ↓reduceIte,
    E_tilde, er_perp, er, basisVec4_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  norm_num
  ring

/-- Bundled geometric hypotheses on a `C^∞` outgoing characteristic null slice
`Φ₀ : Vec4 → Vec4` in an open convex Einstein-vacuum domain `(U_K, g_K)` along `cylH4 v_lo v_hi`
(`v₀ ∈ Ioo v_lo v_hi`) with constant generator non-affinity `κ : ℝ`. -/
structure OutgoingNullSliceData4
    (v_lo v_hi v₀ κ : ℝ) (U_K : Set Vec4) (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) : Prop where
  v₀_mem : v₀ ∈ Ioo v_lo v_hi
  isOpen_UK : IsOpen U_K
  convex_UK : Convex ℝ U_K
  gK_cd : ∀ (s : ℕ) (α β : Fin 4),
    ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (fun z => g_K z α β) U_K
  gK_symm : ∀ z ∈ U_K, (g_K z).IsSymm
  gK_det : ∀ z ∈ U_K, (g_K z).det ≠ 0
  gK_ric : ∀ z ∈ U_K, ∀ μ ν : Fin 4, ricci4 g_K z μ ν = 0
  Φ₀_proj : ∀ u : Vec4, Φ₀ (projH4 u) = Φ₀ u
  Φ₀_cd : ∀ s : ℕ, ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) Φ₀ (cylH4 v_lo v_hi)
  Φ₀_maps : MapsTo Φ₀ (cylH4 v_lo v_hi) U_K
  null_11 : ∀ u ∈ cylH4 v_lo v_hi,
    slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 1 u) (sliceTangentVec4 Φ₀ 1 u) = 0
  null_12 : ∀ u ∈ cylH4 v_lo v_hi,
    slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 1 u) (sliceTangentVec4 Φ₀ 2 u) = 0
  null_13 : ∀ u ∈ cylH4 v_lo v_hi,
    slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 1 u) (sliceTangentVec4 Φ₀ 3 u) = 0
  g22_pos : ∀ u ∈ cylH4 v_lo v_hi,
    0 < slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 2 u) (sliceTangentVec4 Φ₀ 2 u)
  det0_pos : ∀ u ∈ cylH4 v_lo v_hi,
    0 < slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 2 u) (sliceTangentVec4 Φ₀ 2 u) *
          slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 3 u) (sliceTangentVec4 Φ₀ 3 u) -
        (slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 2 u) (sliceTangentVec4 Φ₀ 3 u)) ^ 2
  cr_pos : ∀ u ∈ cylH4 v_lo v_hi,
    0 < slicePair4 g_K Φ₀ u (basisVec4 1) (sliceTangentVec4 Φ₀ 1 u)
  orient_pos : ∀ u ∈ cylH4 v_lo v_hi,
    let V₁ := sliceTangentVec4 Φ₀ 1 u
    let V₂ := sliceTangentVec4 Φ₀ 2 u
    let V₃ := sliceTangentVec4 Φ₀ 3 u
    0 < V₁ 0 * (V₂ 2 * V₃ 3 - V₂ 3 * V₃ 2) -
        V₂ 0 * (V₁ 2 * V₃ 3 - V₁ 3 * V₃ 2) +
        V₃ 0 * (V₁ 2 * V₂ 3 - V₁ 3 * V₂ 2)
  covAccel : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 →
    covAccel1Vec4 g_K Φ₀ p = κ • sliceTangentVec4 Φ₀ 1 p

lemma isOpen_inter_preimage_of_continuousOn {S U_K : Set Vec4} {Ψ : Vec4 → Vec4}
    (hS : IsOpen S) (hUK : IsOpen U_K) (hΨ : ContinuousOn Ψ S) :
    IsOpen {w ∈ S | Ψ w ∈ U_K} := by
  rw [isOpen_iff_mem_nhds]
  intro w ⟨hwS, hwU⟩
  exact Filter.inter_mem (hS.mem_nhds hwS)
    ((hΨ.continuousAt (hS.mem_nhds hwS)).preimage_mem_nhds (hUK.mem_nhds hwU))

lemma contDiffOn_pderiv0_pullback_projH4 (m : ℕ) {v_lo v_hi : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ Ψ : Vec4 → Vec4}
    (hUK : IsOpen U_K)
    (hgK_cd : ∀ (s : ℕ) (α β : Fin 4),
      ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (fun z => g_K z α β) U_K)
    (hΦ₀_maps : MapsTo Φ₀ (cylH4 v_lo v_hi) U_K)
    (hΨ_cd : ContDiffOn ℝ (((m + 2 : ℕ) : ℕ∞) : WithTop ℕ∞) Ψ (cylH4 v_lo v_hi))
    (hΨ_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → Ψ p = Φ₀ p) (i j : Fin 4) :
    ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
      (fun u => pderiv4 0 (fun w => pullbackSym2_4 Ψ g_K w i j) (projH4 u))
      (cylH4 v_lo v_hi) := by
  let Ω_Ψ := {w ∈ cylH4 v_lo v_hi | Ψ w ∈ U_K}
  have hΩ_open : IsOpen Ω_Ψ :=
    isOpen_inter_preimage_of_continuousOn (isOpen_cylH4 v_lo v_hi) hUK hΨ_cd.continuousOn
  have hpb_cd : ContDiffOn ℝ (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun w => pullbackSym2_4 Ψ g_K w i j) Ω_Ψ :=
    contDiffOn_pullbackSym2_4_nat (m + 1) hΩ_open
      (hΨ_cd.mono fun _ hw => hw.1) (fun _ hw => hw.2) (fun α β => hgK_cd (m + 1) α β) i j
  have hp1_cd : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
      (pderiv4 0 (fun w => pullbackSym2_4 Ψ g_K w i j)) Ω_Ψ :=
    contDiffOn_pderiv4_of_open m 0 hΩ_open hpb_cd
  refine hp1_cd.comp contDiff_projH4.contDiffOn fun u hu => ?_
  have hp_mem : projH4 u ∈ cylH4 v_lo v_hi := projH4_mem_cylH4.mpr hu
  exact ⟨hp_mem, by rw [hΨ_H (projH4 u) hp_mem (projH4_zero u)]; exact hΦ₀_maps hp_mem⟩

lemma contDiffOn_pderiv0_two_pullback_projH4 (m : ℕ) {v_lo v_hi : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ Ψ : Vec4 → Vec4}
    (hUK : IsOpen U_K)
    (hgK_cd : ∀ (s : ℕ) (α β : Fin 4),
      ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (fun z => g_K z α β) U_K)
    (hΦ₀_maps : MapsTo Φ₀ (cylH4 v_lo v_hi) U_K)
    (hΨ_cd : ContDiffOn ℝ (((m + 3 : ℕ) : ℕ∞) : WithTop ℕ∞) Ψ (cylH4 v_lo v_hi))
    (hΨ_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → Ψ p = Φ₀ p) (i j : Fin 4) :
    ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
      (fun u => pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Ψ g_K w i j)) (projH4 u))
      (cylH4 v_lo v_hi) := by
  let Ω_Ψ := {w ∈ cylH4 v_lo v_hi | Ψ w ∈ U_K}
  have hΩ_open : IsOpen Ω_Ψ :=
    isOpen_inter_preimage_of_continuousOn (isOpen_cylH4 v_lo v_hi) hUK hΨ_cd.continuousOn
  have hpb_cd : ContDiffOn ℝ (((m + 2 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun w => pullbackSym2_4 Ψ g_K w i j) Ω_Ψ :=
    contDiffOn_pullbackSym2_4_nat (m + 2) hΩ_open
      (hΨ_cd.mono fun _ hw => hw.1) (fun _ hw => hw.2) (fun α β => hgK_cd (m + 2) α β) i j
  have hp1_cd : ContDiffOn ℝ (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (pderiv4 0 (fun w => pullbackSym2_4 Ψ g_K w i j)) Ω_Ψ :=
    contDiffOn_pderiv4_of_open (m + 1) 0 hΩ_open hpb_cd
  have hp2_cd : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
      (pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Ψ g_K w i j))) Ω_Ψ :=
    contDiffOn_pderiv4_of_open m 0 hΩ_open hp1_cd
  refine hp2_cd.comp contDiff_projH4.contDiffOn fun u hu => ?_
  have hp_mem : projH4 u ∈ cylH4 v_lo v_hi := projH4_mem_cylH4.mpr hu
  exact ⟨hp_mem, by rw [hΨ_H (projH4 u) hp_mem (projH4_zero u)]; exact hΦ₀_maps hp_mem⟩

lemma contDiffOn_pderiv0_three_pullback_projH4 (m : ℕ) {v_lo v_hi : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ Ψ : Vec4 → Vec4}
    (hUK : IsOpen U_K)
    (hgK_cd : ∀ (s : ℕ) (α β : Fin 4),
      ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (fun z => g_K z α β) U_K)
    (hΦ₀_maps : MapsTo Φ₀ (cylH4 v_lo v_hi) U_K)
    (hΨ_cd : ContDiffOn ℝ (((m + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) Ψ (cylH4 v_lo v_hi))
    (hΨ_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → Ψ p = Φ₀ p) (i j : Fin 4) :
    ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
      (fun u => pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Ψ g_K w i j))) (projH4 u))
      (cylH4 v_lo v_hi) := by
  let Ω_Ψ := {w ∈ cylH4 v_lo v_hi | Ψ w ∈ U_K}
  have hΩ_open : IsOpen Ω_Ψ :=
    isOpen_inter_preimage_of_continuousOn (isOpen_cylH4 v_lo v_hi) hUK hΨ_cd.continuousOn
  have hpb_cd : ContDiffOn ℝ (((m + 3 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun w => pullbackSym2_4 Ψ g_K w i j) Ω_Ψ :=
    contDiffOn_pullbackSym2_4_nat (m + 3) hΩ_open
      (hΨ_cd.mono fun _ hw => hw.1) (fun _ hw => hw.2) (fun α β => hgK_cd (m + 3) α β) i j
  have hp1_cd : ContDiffOn ℝ (((m + 2 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (pderiv4 0 (fun w => pullbackSym2_4 Ψ g_K w i j)) Ω_Ψ :=
    contDiffOn_pderiv4_of_open (m + 2) 0 hΩ_open hpb_cd
  have hp2_cd : ContDiffOn ℝ (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Ψ g_K w i j))) Ω_Ψ :=
    contDiffOn_pderiv4_of_open (m + 1) 0 hΩ_open hp1_cd
  have hp3_cd : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
      (pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Ψ g_K w i j)))) Ω_Ψ :=
    contDiffOn_pderiv4_of_open m 0 hΩ_open hp2_cd
  refine hp3_cd.comp contDiff_projH4.contDiffOn fun u hu => ?_
  have hp_mem : projH4 u ∈ cylH4 v_lo v_hi := projH4_mem_cylH4.mpr hu
  exact ⟨hp_mem, by rw [hΨ_H (projH4 u) hp_mem (projH4_zero u)]; exact hΦ₀_maps hp_mem⟩

/-- Continuous linear map projecting `u : Vec4` to the fixed sphere slice `initSlice4 v₀ u`?
Note `initSlice4 v₀ u = mkVec4 0 v₀ (u 2) (u 3)` is affine (`C^∞`) and maps `cylH4 v_lo v_hi` into
`cylH4 v_lo v_hi` whenever `v₀ ∈ Ioo v_lo v_hi`. -/
def collarInitSlice4 (v₀ : ℝ) (u : Vec4) : Vec4 :=
  mkVec4 0 v₀ (u 2) (u 3)

@[simp] lemma collarInitSlice4_projH4 (v₀ : ℝ) (u : Vec4) :
    collarInitSlice4 v₀ (projH4 u) = collarInitSlice4 v₀ u := by
  ext i; fin_cases i <;> simp [collarInitSlice4]

lemma collarInitSlice4_eq_self {v₀ : ℝ} {p : Vec4} (hp0 : p 0 = 0) (hp1 : p 1 = v₀) :
    collarInitSlice4 v₀ p = p := by
  ext i; fin_cases i <;> simp [collarInitSlice4, hp0, hp1]

lemma contDiff_collarInitSlice4 {s : WithTop ℕ∞} (v₀ : ℝ) :
    ContDiff ℝ s (collarInitSlice4 v₀) := by
  have hfn : collarInitSlice4 v₀ =
      fun u : Vec4 => mkVec4 0 v₀ 0 0 +
        ((coordCLM4 2).smulRight (basisVec4 2) + (coordCLM4 3).smulRight (basisVec4 3)) u := by
    ext u i; fin_cases i <;> simp [collarInitSlice4, coordCLM4_apply, basisVec4_apply]
  rw [hfn]
  exact contDiff_const.add
    (((coordCLM4 2).smulRight (basisVec4 2) + (coordCLM4 3).smulRight (basisVec4 3)).contDiff)

lemma mapsTo_collarInitSlice4 {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi) :
    MapsTo (collarInitSlice4 v₀) (cylH4 v_lo v_hi) (cylH4 v_lo v_hi) := by
  intro u hu
  refine ⟨hv₀, ?_⟩
  simpa [collarInitSlice4] using hu.2

/-- Lapse profile `Ω₀(u) = exp((1/2) κ (u₁ - v₀))` for constant non-affinity `κ`. -/
def collarOmega0 (v₀ κ : ℝ) (u : Vec4) : ℝ :=
  Real.exp ((1 / 2 : ℝ) * κ * (u 1 - v₀))

lemma collarOmega0_pos (v₀ κ : ℝ) (u : Vec4) : 0 < collarOmega0 v₀ κ u :=
  Real.exp_pos _

@[simp] lemma collarOmega0_projH4 (v₀ κ : ℝ) (u : Vec4) :
    collarOmega0 v₀ κ (projH4 u) = collarOmega0 v₀ κ u := by
  simp [collarOmega0]

lemma contDiff_collarOmega0 {s : WithTop ℕ∞} (v₀ κ : ℝ) :
    ContDiff ℝ s (collarOmega0 v₀ κ) :=
  Real.contDiff_exp.comp
    (contDiff_const.mul ((coordCLM4 1).contDiff.sub contDiff_const))

/-- Step-1 linear collar map `Φ_deg1(w) = Φ₀(projH4 w) + u • Φ₁(projH4 w)`. -/
def collarPhiDeg1 (v₀ κ : ℝ) (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (w : Vec4) : Vec4 :=
  Φ₀ (projH4 w) + (w 0) • nullSlicePhi1 g_K Φ₀ (collarOmega0 v₀ κ) (projH4 w)

/-- Stage-0/1/2 geometric quantities extracted from `(g_K, Φ₀, v₀, κ)` (independent of `w1_init, w2_init`). -/
def collarG22 (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (u : Vec4) : ℝ :=
  let p := projH4 u
  slicePair4 g_K Φ₀ p (sliceTangentVec4 Φ₀ 2 p) (sliceTangentVec4 Φ₀ 2 p)

def collarG23 (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (u : Vec4) : ℝ :=
  let p := projH4 u
  slicePair4 g_K Φ₀ p (sliceTangentVec4 Φ₀ 2 p) (sliceTangentVec4 Φ₀ 3 p)

def collarG33 (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (u : Vec4) : ℝ :=
  let p := projH4 u
  slicePair4 g_K Φ₀ p (sliceTangentVec4 Φ₀ 3 p) (sliceTangentVec4 Φ₀ 3 p)

def collarDelta0 (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (u : Vec4) : ℝ :=
  collarG22 g_K Φ₀ u * collarG33 g_K Φ₀ u - (collarG23 g_K Φ₀ u) ^ 2

def collarB12 (v₀ κ : ℝ) (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (u : Vec4) : ℝ :=
  let p := projH4 u
  let h1 := pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K
  let s2 := pderiv4 0 (fun w => h1 w 1 2) p
  let s3 := pderiv4 0 (fun w => h1 w 1 3) p
  (-(collarG33 g_K Φ₀ u * s2 - collarG23 g_K Φ₀ u * s3)) / collarDelta0 g_K Φ₀ u

def collarB13 (v₀ κ : ℝ) (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (u : Vec4) : ℝ :=
  let p := projH4 u
  let h1 := pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K
  let s2 := pderiv4 0 (fun w => h1 w 1 2) p
  let s3 := pderiv4 0 (fun w => h1 w 1 3) p
  (-(-collarG23 g_K Φ₀ u * s2 + collarG22 g_K Φ₀ u * s3)) / collarDelta0 g_K Φ₀ u

def collarK22 (v₀ κ : ℝ) (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (u : Vec4) : ℝ :=
  pderiv4 0 (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w 2 2) (projH4 u)

def collarK23 (v₀ κ : ℝ) (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (u : Vec4) : ℝ :=
  pderiv4 0 (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w 2 3) (projH4 u)

def collarK33 (v₀ κ : ℝ) (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (u : Vec4) : ℝ :=
  pderiv4 0 (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w 3 3) (projH4 u)

/-- Step-2 orthogonal vector `Φ2_orth` killing `∂₀ h_{00}` and `∂₀ h_{0A}` (`A = 2, 3`). -/
def collarPhi2Orth (v₀ κ : ℝ) (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (u : Vec4) : Vec4 :=
  let p := projH4 u
  let h1 := pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K
  gramSolve4 g_K Φ₀ (collarOmega0 v₀ κ) p
    (-(1 / 2 : ℝ) * pderiv4 0 (fun w => h1 w 0 0) p)
    0
    (-pderiv4 0 (fun w => h1 w 0 2) p)
    (-pderiv4 0 (fun w => h1 w 0 3) p)

def collarPhiBase2 (v₀ κ : ℝ) (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (w : Vec4) : Vec4 :=
  collarPhiDeg1 v₀ κ g_K Φ₀ w +
    ((1 / 2 : ℝ) * (w 0) ^ 2) • collarPhi2Orth v₀ κ g_K Φ₀ (projH4 w)

def collarF2 (v₀ κ : ℝ) (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (u : Vec4) : ℝ :=
  let g22 := collarG22 g_K Φ₀ u
  let g23 := collarG23 g_K Φ₀ u
  let g33 := collarG33 g_K Φ₀ u
  let b12 := collarB12 v₀ κ g_K Φ₀ u
  let b13 := collarB13 v₀ κ g_K Φ₀ u
  (g22 * b12 ^ 2 + 2 * g23 * b12 * b13 + g33 * b13 ^ 2) -
    (1 / 2 : ℝ) * pderiv4 0 (pderiv4 0
      (fun w => pullbackSym2_4 (collarPhiBase2 v₀ κ g_K Φ₀) g_K w 1 1)) (projH4 u)

lemma contDiffOn_collarBase2 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀) (s : ℕ) :
    ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (collarPhiDeg1 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (collarPhi2Orth v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (collarPhiBase2 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (collarF2 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) := by
  have hcd_p : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {g : Vec4 → F},
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) g (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (fun z => g (projH4 z)) (cylH4 v_lo v_hi) := fun hg =>
    hg.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz
  have hΦ₁_all : ∀ m : ℕ,
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
        (nullSlicePhi1 g_K Φ₀ (collarOmega0 v₀ κ)) (cylH4 v_lo v_hi) := fun m =>
    contDiffOn_nullSlicePhi1 m (hS.gK_cd m) hS.Φ₀_proj (hS.Φ₀_cd (m + 1)) hS.Φ₀_maps
      (contDiff_collarOmega0 v₀ κ).contDiffOn
      (fun u _ => (collarOmega0_pos v₀ κ u).ne')
      (fun u hu => (hS.det0_pos u hu).ne')
      (fun u hu => (hS.cr_pos u hu).ne')
  have hdeg1_all : ∀ m : ℕ,
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (collarPhiDeg1 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) :=
    fun m => (hcd_p (hS.Φ₀_cd m)).add ((contDiffOn_coord4 0 _).smul (hcd_p (hΦ₁_all m)))
  have hdeg1_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → collarPhiDeg1 v₀ κ g_K Φ₀ p = Φ₀ p :=
    fun p _ hp0 => by simp [collarPhiDeg1, hp0, projH4_eq_self hp0]
  have hp1_deg1 : ∀ (m : ℕ) (i j : Fin 4),
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
        (fun u => pderiv4 0 (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w i j)
          (projH4 u)) (cylH4 v_lo v_hi) := fun m i j =>
    contDiffOn_pderiv0_pullback_projH4 m hS.isOpen_UK hS.gK_cd hS.Φ₀_maps
      (hdeg1_all (m + 2)) hdeg1_H i j
  have h2orth_all : ∀ m : ℕ,
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (collarPhi2Orth v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) :=
    fun m => by
      have hc := contDiffOn_gramSolve4 m (hS.gK_cd m) hS.Φ₀_proj (hS.Φ₀_cd (m + 1)) hS.Φ₀_maps
        (contDiff_collarOmega0 v₀ κ).contDiffOn
        (fun u _ => (collarOmega0_pos v₀ κ u).ne')
        (fun u hu => (hS.det0_pos u hu).ne')
        (fun u hu => (hS.cr_pos u hu).ne')
        ((contDiffOn_const (c := -(1 / 2 : ℝ))).mul (hp1_deg1 m 0 0))
        (contDiffOn_const (c := (0 : ℝ)))
        (hp1_deg1 m 0 2).neg
        (hp1_deg1 m 0 3).neg
      exact hc.congr fun u _ => by simp [collarPhi2Orth, gramSolve4_projH4]
  have hbase2_all : ∀ m : ℕ,
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (collarPhiBase2 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) :=
    fun m => (hdeg1_all m).add
      ((contDiffOn_const.mul ((contDiffOn_coord4 0 _).pow 2)).smul (hcd_p (h2orth_all m)))
  have hbase2_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → collarPhiBase2 v₀ κ g_K Φ₀ p = Φ₀ p :=
    fun p hp hp0 => by simp [collarPhiBase2, hdeg1_H p hp hp0, hp0]
  have hV_cd : ∀ i : Fin 4,
      ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (sliceTangentVec4 Φ₀ i) (cylH4 v_lo v_hi) :=
    fun i => contDiffOn_sliceTangentVec4 (hS.Φ₀_cd (s + 1)) i
  have hΦ₀p_cd := hcd_p (hS.Φ₀_cd s)
  have hΦ₀p_maps : MapsTo (fun w => Φ₀ (projH4 w)) (cylH4 v_lo v_hi) U_K := fun w hw => by
    dsimp only; rw [hS.Φ₀_proj]; exact hS.Φ₀_maps hw
  have hg22_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (collarG22 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (contDiffOn_slicePair4 (hS.gK_cd s) hΦ₀p_cd hΦ₀p_maps (hcd_p (hV_cd 2)) (hcd_p (hV_cd 2))).congr
      fun u _ => by simp [collarG22, slicePair4_projH4]
  have hg23_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (collarG23 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (contDiffOn_slicePair4 (hS.gK_cd s) hΦ₀p_cd hΦ₀p_maps (hcd_p (hV_cd 2)) (hcd_p (hV_cd 3))).congr
      fun u _ => by simp [collarG23, slicePair4_projH4]
  have hg33_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (collarG33 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (contDiffOn_slicePair4 (hS.gK_cd s) hΦ₀p_cd hΦ₀p_maps (hcd_p (hV_cd 3)) (hcd_p (hV_cd 3))).congr
      fun u _ => by simp [collarG33, slicePair4_projH4]
  have hΔ_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (collarDelta0 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (hg22_cd.mul hg33_cd).sub (hg23_cd.pow 2)
  have hΔ_ne : ∀ u ∈ cylH4 v_lo v_hi, collarDelta0 g_K Φ₀ u ≠ 0 :=
    fun u hu => (hS.det0_pos (projH4 u) (projH4_mem_cylH4.mpr hu)).ne'
  have hb12_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞)
      (collarB12 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) :=
    ((hg33_cd.mul (hp1_deg1 s 1 2)).sub (hg23_cd.mul (hp1_deg1 s 1 3))).neg.div hΔ_cd hΔ_ne
  have hb13_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞)
      (collarB13 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) :=
    ((hg23_cd.neg.mul (hp1_deg1 s 1 2)).add (hg22_cd.mul (hp1_deg1 s 1 3))).neg.div hΔ_cd hΔ_ne
  have hp2_base2 := contDiffOn_pderiv0_two_pullback_projH4 s hS.isOpen_UK hS.gK_cd hS.Φ₀_maps
    (hbase2_all (s + 3)) hbase2_H 1 1
  have hF2_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (collarF2 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) :=
    (((hg22_cd.mul (hb12_cd.pow 2)).add
      (((contDiffOn_const (c := (2 : ℝ))).mul hg23_cd).mul hb12_cd |>.mul hb13_cd)).add
      (hg33_cd.mul (hb13_cd.pow 2))).sub
      ((contDiffOn_const (c := (1 / 2 : ℝ))).mul hp2_base2)
  exact ⟨hdeg1_all s, h2orth_all s, hbase2_all s, hF2_cd⟩

/-- `C^∞` base solution `q_{2,zero}` of `∂₁ q = κ q + F₂` with `q(v₀) = -∂₀ (h_deg1)_{01}(v₀)`,
completely independent of `(w1_init, w2_init)`. -/
def collarQ2Zero {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀) : Vec4 → ℝ :=
  have hF2 : ContinuousOn (fun z => collarF2 v₀ κ g_K Φ₀ (projH4 z)) (cylH4 v_lo v_hi) :=
    (cd_projH4 (contDiffOn_collarBase2 hS 0).2.2.2).continuousOn
  solveConstKappaVODE hS.v₀_mem κ (collarF2 v₀ κ g_K Φ₀) hF2
    (fun u => -pderiv4 0
      (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w 0 1) (projH4 u))

/-- `C^∞` base quadratic coefficient `Φ_{2,zero}(u) = Φ2_orth(u) + (-q_{2,zero}(u) / (2 Ω₀(u)²)) • Φ₁(u)`
corresponding to `w1_init = 0`. -/
def collarPhi2Zero {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀) (u : Vec4) : Vec4 :=
  let p := projH4 u
  collarPhi2Orth v₀ κ g_K Φ₀ p +
    (-collarQ2Zero hS p / (2 * (collarOmega0 v₀ κ p) ^ 2)) •
      nullSlicePhi1 g_K Φ₀ (collarOmega0 v₀ κ) p

def collarPhiDeg2Zero {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀) (w : Vec4) : Vec4 :=
  collarPhiDeg1 v₀ κ g_K Φ₀ w +
    ((1 / 2 : ℝ) * (w 0) ^ 2) • collarPhi2Zero hS (projH4 w)

/-- General Step-2 scalar `q₂(u) = q_{2,zero}(u) - 4 Ω₀(u)² w1_init(collarInitSlice4 v₀ u)` and
quadratic vector `Φ₂(u) = Φ_{2,zero}(u) + (2 w1_init(collarInitSlice4 v₀ u)) • Φ₁(u)`. -/
def collarQ2 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (u : Vec4) : ℝ :=
  let p := projH4 u
  collarQ2Zero hS p - 4 * (collarOmega0 v₀ κ p) ^ 2 * w1_init (collarInitSlice4 v₀ p)

def collarPhi2 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (u : Vec4) : Vec4 :=
  let p := projH4 u
  collarPhi2Orth v₀ κ g_K Φ₀ p +
    (-collarQ2 hS w1_init p / (2 * (collarOmega0 v₀ κ p) ^ 2)) •
      nullSlicePhi1 g_K Φ₀ (collarOmega0 v₀ κ) p

def collarPhiDeg2 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (w : Vec4) : Vec4 :=
  collarPhiDeg1 v₀ κ g_K Φ₀ w +
    ((1 / 2 : ℝ) * (w 0) ^ 2) • collarPhi2 hS w1_init (projH4 w)

/-- Stage-3/4/5 fields extracted from `collarPhiDeg2` (independent of `w2_init` and `Φ₃`). -/
def collarW1 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (u : Vec4) : ℝ :=
  let p := projH4 u
  (-(pderiv4 0 (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w 0 1) p +
      collarQ2 hS w1_init p)) / (4 * (collarOmega0 v₀ κ p) ^ 2)

def collarB22 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (u : Vec4) : ℝ :=
  let p := projH4 u
  let h2 := pullbackSym2_4 (collarPhiDeg2 hS w1_init) g_K
  let s2_2 := pderiv4 0 (pderiv4 0 (fun w => h2 w 1 2)) p
  let s2_3 := pderiv4 0 (pderiv4 0 (fun w => h2 w 1 3)) p
  let rhs2 := -s2_2 - 2 * (collarK22 v₀ κ g_K Φ₀ u * collarB12 v₀ κ g_K Φ₀ u +
    collarK23 v₀ κ g_K Φ₀ u * collarB13 v₀ κ g_K Φ₀ u)
  let rhs3 := -s2_3 - 2 * (collarK23 v₀ κ g_K Φ₀ u * collarB12 v₀ κ g_K Φ₀ u +
    collarK33 v₀ κ g_K Φ₀ u * collarB13 v₀ κ g_K Φ₀ u)
  (collarG33 g_K Φ₀ u * rhs2 - collarG23 g_K Φ₀ u * rhs3) / collarDelta0 g_K Φ₀ u

def collarB23 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (u : Vec4) : ℝ :=
  let p := projH4 u
  let h2 := pullbackSym2_4 (collarPhiDeg2 hS w1_init) g_K
  let s2_2 := pderiv4 0 (pderiv4 0 (fun w => h2 w 1 2)) p
  let s2_3 := pderiv4 0 (pderiv4 0 (fun w => h2 w 1 3)) p
  let rhs2 := -s2_2 - 2 * (collarK22 v₀ κ g_K Φ₀ u * collarB12 v₀ κ g_K Φ₀ u +
    collarK23 v₀ κ g_K Φ₀ u * collarB13 v₀ κ g_K Φ₀ u)
  let rhs3 := -s2_3 - 2 * (collarK23 v₀ κ g_K Φ₀ u * collarB12 v₀ κ g_K Φ₀ u +
    collarK33 v₀ κ g_K Φ₀ u * collarB13 v₀ κ g_K Φ₀ u)
  (-collarG23 g_K Φ₀ u * rhs2 + collarG22 g_K Φ₀ u * rhs3) / collarDelta0 g_K Φ₀ u

def collarH22 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (u : Vec4) : ℝ :=
  pderiv4 0 (pderiv4 0
    (fun w => pullbackSym2_4 (collarPhiDeg2 hS w1_init) g_K w 2 2)) (projH4 u)

def collarH23 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (u : Vec4) : ℝ :=
  pderiv4 0 (pderiv4 0
    (fun w => pullbackSym2_4 (collarPhiDeg2 hS w1_init) g_K w 2 3)) (projH4 u)

def collarH33 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (u : Vec4) : ℝ :=
  pderiv4 0 (pderiv4 0
    (fun w => pullbackSym2_4 (collarPhiDeg2 hS w1_init) g_K w 3 3)) (projH4 u)

/-- Step-3 cubic collar vector `Φ₃ = Φ3_orth + (-q₃ / (2 Ω₀²)) • Φ₁` enforcing
`∂₀² h_{00} = ∂₀² h_{0A} = 0`, `∂₀³ h_{11} = ∂₀³ M_{11}`, and `w2(v₀) = w2_init`. -/
def collarPhi3Orth {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (u : Vec4) : Vec4 :=
  let p := projH4 u
  let h2 := pullbackSym2_4 (collarPhiDeg2 hS w1_init) g_K
  gramSolve4 g_K Φ₀ (collarOmega0 v₀ κ) p
    (-(1 / 2 : ℝ) * pderiv4 0 (pderiv4 0 (fun w => h2 w 0 0)) p)
    0
    (-pderiv4 0 (pderiv4 0 (fun w => h2 w 0 2)) p)
    (-pderiv4 0 (pderiv4 0 (fun w => h2 w 0 3)) p)

def collarPhiBase3 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (w : Vec4) : Vec4 :=
  collarPhiDeg2 hS w1_init w +
    ((1 / 6 : ℝ) * (w 0) ^ 3) • collarPhi3Orth hS w1_init (projH4 w)

def collarJet11Deriv3 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (u : Vec4) : ℝ :=
  let g22 := collarG22 g_K Φ₀ u
  let g23 := collarG23 g_K Φ₀ u
  let g33 := collarG33 g_K Φ₀ u
  let k22 := collarK22 v₀ κ g_K Φ₀ u
  let k23 := collarK23 v₀ κ g_K Φ₀ u
  let k33 := collarK33 v₀ κ g_K Φ₀ u
  let b12 := collarB12 v₀ κ g_K Φ₀ u
  let b13 := collarB13 v₀ κ g_K Φ₀ u
  let b22 := collarB22 hS w1_init u
  let b23 := collarB23 hS w1_init u
  6 * ((k22 * b12 ^ 2 + 2 * k23 * b12 * b13 + k33 * b13 ^ 2) +
       (g22 * b12 * b22 + g23 * (b12 * b23 + b13 * b22) + g33 * b13 * b23))

def collarF3 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (u : Vec4) : ℝ :=
  (1 / 2 : ℝ) * (collarJet11Deriv3 hS w1_init u -
    pderiv4 0 (pderiv4 0 (pderiv4 0
      (fun w => pullbackSym2_4 (collarPhiBase3 hS w1_init) g_K w 1 1))) (projH4 u))

def collarQ3Init {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init w2_init : Vec4 → ℝ) (u : Vec4) : ℝ :=
  let p := projH4 u
  (-4 * (collarOmega0 v₀ κ p) ^ 2 *
      (2 * (w1_init (collarInitSlice4 v₀ p)) ^ 2 + w2_init (collarInitSlice4 v₀ p))) -
    pderiv4 0 (pderiv4 0
      (fun w => pullbackSym2_4 (collarPhiDeg2 hS w1_init) g_K w 0 1)) p

lemma contDiffOn_collarStep3 {r : ℕ} {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi)) :
    ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarQ2 hS w1_init) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarPhi2 hS w1_init) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarPhiDeg2 hS w1_init) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarB22 hS w1_init) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarB23 hS w1_init) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarH22 hS w1_init) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarH23 hS w1_init) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarH33 hS w1_init) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarPhi3Orth hS w1_init) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarPhiBase3 hS w1_init) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarF3 hS w1_init) (cylH4 v_lo v_hi) := by
  have hcd_p : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {g : Vec4 → F},
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) g (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (fun z => g (projH4 z)) (cylH4 v_lo v_hi) := fun hg =>
    hg.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz
  obtain ⟨hdeg1_11, h2orth_11, _, hF2_11⟩ := contDiffOn_collarBase2 hS (r + 11)
  have hdeg1_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → collarPhiDeg1 v₀ κ g_K Φ₀ p = Φ₀ p :=
    fun p _ hp0 => by simp [collarPhiDeg1, hp0, projH4_eq_self hp0]
  have hp1_01_11 := contDiffOn_pderiv0_pullback_projH4 (r + 11) hS.isOpen_UK hS.gK_cd hS.Φ₀_maps
    (contDiffOn_collarBase2 hS (r + 13)).1 hdeg1_H 0 1
  have hq2z_11 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarQ2Zero hS) (cylH4 v_lo v_hi) :=
    (solveConstKappaVODE_spec hS.v₀_mem κ hF2_11 hp1_01_11.neg).1
  have hw1_slice : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun u => w1_init (collarInitSlice4 v₀ (projH4 u))) (cylH4 v_lo v_hi) :=
    hcd_p (hw1.comp (contDiff_collarInitSlice4 v₀).contDiffOn (mapsTo_collarInitSlice4 hS.v₀_mem))
  have hΩ_11 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun u => collarOmega0 v₀ κ (projH4 u)) (cylH4 v_lo v_hi) :=
    hcd_p (contDiff_collarOmega0 v₀ κ).contDiffOn
  have hq2_11 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarQ2 hS w1_init) (cylH4 v_lo v_hi) :=
    (hcd_p hq2z_11).sub (((contDiffOn_const (c := (4 : ℝ))).mul (hΩ_11.pow 2)).mul hw1_slice)
  have hΦ₁_11 := contDiffOn_nullSlicePhi1 (r + 11) (hS.gK_cd (r + 11)) hS.Φ₀_proj
    (hS.Φ₀_cd (r + 12)) hS.Φ₀_maps (contDiff_collarOmega0 v₀ κ).contDiffOn
    (fun u _ => (collarOmega0_pos v₀ κ u).ne')
    (fun u hu => (hS.det0_pos u hu).ne')
    (fun u hu => (hS.cr_pos u hu).ne')
  have h2Ω_ne : ∀ u ∈ cylH4 v_lo v_hi, 2 * (collarOmega0 v₀ κ (projH4 u)) ^ 2 ≠ 0 :=
    fun u _ => mul_ne_zero (by norm_num) (pow_ne_zero 2 (collarOmega0_pos v₀ κ _).ne')
  have hΦ2_11 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarPhi2 hS w1_init) (cylH4 v_lo v_hi) :=
    (hcd_p h2orth_11).add
      (((hcd_p hq2_11).neg.div (contDiffOn_const.mul (hΩ_11.pow 2)) h2Ω_ne).smul (hcd_p hΦ₁_11))
  have hdeg2_11 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarPhiDeg2 hS w1_init) (cylH4 v_lo v_hi) :=
    hdeg1_11.add ((contDiffOn_const.mul ((contDiffOn_coord4 0 _).pow 2)).smul (hcd_p hΦ2_11))
  have hdeg2_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → collarPhiDeg2 hS w1_init p = Φ₀ p :=
    fun p hp hp0 => by simp [collarPhiDeg2, hdeg1_H p hp hp0, hp0]
  have hp2_deg2 : ∀ i j : Fin 4,
      ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fun u => pderiv4 0 (pderiv4 0
          (fun w => pullbackSym2_4 (collarPhiDeg2 hS w1_init) g_K w i j)) (projH4 u))
        (cylH4 v_lo v_hi) := fun i j =>
    contDiffOn_pderiv0_two_pullback_projH4 (r + 8) hS.isOpen_UK hS.gK_cd hS.Φ₀_maps
      (hdeg2_11.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega)))) hdeg2_H i j
  have hV_cd : ∀ i : Fin 4,
      ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (sliceTangentVec4 Φ₀ i) (cylH4 v_lo v_hi) :=
    fun i => contDiffOn_sliceTangentVec4 (hS.Φ₀_cd (r + 9)) i
  have hΦ₀p_8 := hcd_p (hS.Φ₀_cd (r + 8))
  have hΦ₀p_maps : MapsTo (fun w => Φ₀ (projH4 w)) (cylH4 v_lo v_hi) U_K := fun w hw => by
    dsimp only; rw [hS.Φ₀_proj]; exact hS.Φ₀_maps hw
  have hg22_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarG22 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (contDiffOn_slicePair4 (hS.gK_cd (r + 8)) hΦ₀p_8 hΦ₀p_maps (hcd_p (hV_cd 2)) (hcd_p (hV_cd 2))).congr
      fun u _ => by simp [collarG22, slicePair4_projH4]
  have hg23_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarG23 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (contDiffOn_slicePair4 (hS.gK_cd (r + 8)) hΦ₀p_8 hΦ₀p_maps (hcd_p (hV_cd 2)) (hcd_p (hV_cd 3))).congr
      fun u _ => by simp [collarG23, slicePair4_projH4]
  have hg33_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarG33 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (contDiffOn_slicePair4 (hS.gK_cd (r + 8)) hΦ₀p_8 hΦ₀p_maps (hcd_p (hV_cd 3)) (hcd_p (hV_cd 3))).congr
      fun u _ => by simp [collarG33, slicePair4_projH4]
  have hΔ_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarDelta0 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (hg22_8.mul hg33_8).sub (hg23_8.pow 2)
  have hΔ_ne : ∀ u ∈ cylH4 v_lo v_hi, collarDelta0 g_K Φ₀ u ≠ 0 :=
    fun u hu => (hS.det0_pos (projH4 u) (projH4_mem_cylH4.mpr hu)).ne'
  have hp1_deg1_8 : ∀ i j : Fin 4,
      ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fun u => pderiv4 0 (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w i j)
          (projH4 u)) (cylH4 v_lo v_hi) := fun i j =>
    contDiffOn_pderiv0_pullback_projH4 (r + 8) hS.isOpen_UK hS.gK_cd hS.Φ₀_maps
      (contDiffOn_collarBase2 hS (r + 10)).1 hdeg1_H i j
  have hb12_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarB12 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) :=
    ((hg33_8.mul (hp1_deg1_8 1 2)).sub (hg23_8.mul (hp1_deg1_8 1 3))).neg.div hΔ_8 hΔ_ne
  have hb13_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarB13 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) :=
    ((hg23_8.neg.mul (hp1_deg1_8 1 2)).add (hg22_8.mul (hp1_deg1_8 1 3))).neg.div hΔ_8 hΔ_ne
  have hk22_8 := hp1_deg1_8 2 2
  have hk23_8 := hp1_deg1_8 2 3
  have hk33_8 := hp1_deg1_8 3 3
  have hrhs2_8 := (hp2_deg2 1 2).neg.sub
    ((contDiffOn_const (c := (2 : ℝ))).mul ((hk22_8.mul hb12_8).add (hk23_8.mul hb13_8)))
  have hrhs3_8 := (hp2_deg2 1 3).neg.sub
    ((contDiffOn_const (c := (2 : ℝ))).mul ((hk23_8.mul hb12_8).add (hk33_8.mul hb13_8)))
  have hb22_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarB22 hS w1_init) (cylH4 v_lo v_hi) :=
    ((hg33_8.mul hrhs2_8).sub (hg23_8.mul hrhs3_8)).div hΔ_8 hΔ_ne
  have hb23_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarB23 hS w1_init) (cylH4 v_lo v_hi) :=
    ((hg23_8.neg.mul hrhs2_8).add (hg22_8.mul hrhs3_8)).div hΔ_8 hΔ_ne
  have h3orth_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarPhi3Orth hS w1_init) (cylH4 v_lo v_hi) := by
    have hc := contDiffOn_gramSolve4 (r + 8) (hS.gK_cd (r + 8)) hS.Φ₀_proj (hS.Φ₀_cd (r + 9))
      hS.Φ₀_maps (contDiff_collarOmega0 v₀ κ).contDiffOn
      (fun u _ => (collarOmega0_pos v₀ κ u).ne')
      (fun u hu => (hS.det0_pos u hu).ne')
      (fun u hu => (hS.cr_pos u hu).ne')
      ((contDiffOn_const (c := -(1 / 2 : ℝ))).mul (hp2_deg2 0 0))
      (contDiffOn_const (c := (0 : ℝ)))
      (hp2_deg2 0 2).neg
      (hp2_deg2 0 3).neg
    exact hc.congr fun u _ => by simp [collarPhi3Orth, gramSolve4_projH4]
  have hdeg2_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarPhiDeg2 hS w1_init) (cylH4 v_lo v_hi) :=
    hdeg2_11.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega)))
  have hbase3_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarPhiBase3 hS w1_init) (cylH4 v_lo v_hi) :=
    hdeg2_8.add ((contDiffOn_const.mul ((contDiffOn_coord4 0 _).pow 3)).smul (hcd_p h3orth_8))
  have hbase3_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → collarPhiBase3 hS w1_init p = Φ₀ p :=
    fun p hp hp0 => by simp [collarPhiBase3, hdeg2_H p hp hp0, hp0]
  have hp3_base3_4 := contDiffOn_pderiv0_three_pullback_projH4 (r + 4) hS.isOpen_UK hS.gK_cd
    hS.Φ₀_maps
    (hbase3_8.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))))
    hbase3_H 1 1
  have hjet11_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarJet11Deriv3 hS w1_init) (cylH4 v_lo v_hi) :=
    (contDiffOn_const (c := (6 : ℝ))).mul
      ((((hk22_8.mul (hb12_8.pow 2)).add
          (((contDiffOn_const (c := (2 : ℝ))).mul hk23_8).mul hb12_8 |>.mul hb13_8)).add
        (hk33_8.mul (hb13_8.pow 2))).add
       (((hg22_8.mul hb12_8 |>.mul hb22_8).add
         (hg23_8.mul ((hb12_8.mul hb23_8).add (hb13_8.mul hb22_8)))).add
        (hg33_8.mul hb13_8 |>.mul hb23_8)))
  have hjet11_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarJet11Deriv3 hS w1_init) (cylH4 v_lo v_hi) :=
    hjet11_8.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega)))
  have hF3_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarF3 hS w1_init) (cylH4 v_lo v_hi) :=
    (contDiffOn_const (c := (1 / 2 : ℝ))).mul (hjet11_4.sub hp3_base3_4)
  exact ⟨hq2_11, hΦ2_11, hdeg2_11, hb22_8, hb23_8,
    hp2_deg2 2 2, hp2_deg2 2 3, hp2_deg2 3 3, h3orth_8, hbase3_8, hF3_4⟩

/-- Step-3 longitudinal scalar `q₃`, cubic coefficient `Φ₃`, complete cubic collar map
`doubleNullCubicCollarPhi4`, and extracted double-null jet `doubleNullCubicCollarJet4`. -/
def collarQ3 {r : ℕ} {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (w2_init : Vec4 → ℝ) : Vec4 → ℝ :=
  have hF3 : ContinuousOn (fun z => collarF3 hS w1_init (projH4 z)) (cylH4 v_lo v_hi) :=
    (cd_projH4 (contDiffOn_collarStep3 hS hw1).2.2.2.2.2.2.2.2.2.2).continuousOn
  solveConstKappaVODE hS.v₀_mem κ (collarF3 hS w1_init) hF3 (collarQ3Init hS w1_init w2_init)

def collarPhi3 {r : ℕ} {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (w2_init : Vec4 → ℝ) (u : Vec4) : Vec4 :=
  let p := projH4 u
  collarPhi3Orth hS w1_init p +
    (-collarQ3 hS hw1 w2_init p / (2 * (collarOmega0 v₀ κ p) ^ 2)) •
      nullSlicePhi1 g_K Φ₀ (collarOmega0 v₀ κ) p

def doubleNullCubicCollarPhi4 {r : ℕ} {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (w2_init : Vec4 → ℝ) (w : Vec4) : Vec4 :=
  collarPhiDeg2 hS w1_init w +
    ((1 / 6 : ℝ) * (w 0) ^ 3) • collarPhi3 hS hw1 w2_init (projH4 w)

def collarW2 {r : ℕ} {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (w2_init : Vec4 → ℝ) (u : Vec4) : ℝ :=
  let p := projH4 u
  ((-(pderiv4 0 (pderiv4 0
      (fun w => pullbackSym2_4 (collarPhiDeg2 hS w1_init) g_K w 0 1)) p +
    collarQ3 hS hw1 w2_init p)) /
    (4 * (collarOmega0 v₀ κ p) ^ 2)) -
    2 * (collarW1 hS w1_init u) ^ 2

/-- Extracted `DoubleNullJetData4` on `cylH4 v_lo v_hi` associated to the cubic collar
`doubleNullCubicCollarPhi4 hS hw1 w2_init`. -/
def doubleNullCubicCollarJet4 {r : ℕ} {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (w2_init : Vec4 → ℝ) : DoubleNullJetData4 where
  Ω₀   := fun u => collarOmega0 v₀ κ (projH4 u)
  g22  := collarG22 g_K Φ₀
  g23  := collarG23 g_K Φ₀
  g33  := collarG33 g_K Φ₀
  b12  := collarB12 v₀ κ g_K Φ₀
  b13  := collarB13 v₀ κ g_K Φ₀
  k22  := collarK22 v₀ κ g_K Φ₀
  k23  := collarK23 v₀ κ g_K Φ₀
  k33  := collarK33 v₀ κ g_K Φ₀
  w1   := collarW1 hS w1_init
  b22  := collarB22 hS w1_init
  b23  := collarB23 hS w1_init
  h22  := collarH22 hS w1_init
  h23  := collarH23 hS w1_init
  h33  := collarH33 hS w1_init
  w2   := collarW2 hS hw1 w2_init
  b32  := fun _ => 0
  b33  := fun _ => 0
  tau3 := fun _ => 0

lemma pderiv4_zero_poly_in_u {v_lo v_hi : ℝ}
    {c₀ c₁ c₂ c₃ F R : Vec4 → ℝ}
    (hF_cd : ContDiffOn ℝ 3 F (cylH4 v_lo v_hi))
    (hc₀_cd : ContDiffOn ℝ 3 c₀ (cylH4 v_lo v_hi))
    (hc₁_cd : ContDiffOn ℝ 3 c₁ (cylH4 v_lo v_hi))
    (hc₂_cd : ContDiffOn ℝ 3 c₂ (cylH4 v_lo v_hi))
    {p : Vec4} (hp : p ∈ cylH4 v_lo v_hi) (hp0 : p 0 = 0)
    (hc₃_cont : ContinuousAt (fun w => c₃ (projH4 w)) p)
    (hR_cont : ContinuousAt R p)
    (hF_eq : ∀ w ∈ cylH4 v_lo v_hi,
      F w = c₀ (projH4 w) + (w 0) * c₁ (projH4 w) +
        (1 / 2 : ℝ) * (w 0) ^ 2 * c₂ (projH4 w) +
        (1 / 6 : ℝ) * (w 0) ^ 3 * c₃ (projH4 w) + (w 0) ^ 4 * R w) :
    F p = c₀ p ∧
    pderiv4 0 F p = c₁ p ∧
    pderiv4 0 (pderiv4 0 F) p = c₂ p ∧
    pderiv4 0 (pderiv4 0 (pderiv4 0 F)) p = c₃ p := by
  have hopen := isOpen_cylH4 v_lo v_hi
  have hpp : projH4 p = p := projH4_eq_self hp0
  have hcd_p : ∀ {g : Vec4 → ℝ}, ContDiffOn ℝ 3 g (cylH4 v_lo v_hi) →
      ContDiffOn ℝ 3 (fun w => g (projH4 w)) (cylH4 v_lo v_hi) := fun hg =>
    hg.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
  let P : Vec4 → ℝ := fun w =>
    c₀ (projH4 w) + (w 0) * c₁ (projH4 w) + (1 / 2 : ℝ) * (w 0) ^ 2 * c₂ (projH4 w)
  have hP_cd : ContDiffOn ℝ 3 P (cylH4 v_lo v_hi) :=
    ((hcd_p hc₀_cd).add ((contDiffOn_coord4 0 _).mul (hcd_p hc₁_cd))).add
      ((contDiffOn_const.mul ((contDiffOn_coord4 0 _).pow 2)).mul (hcd_p hc₂_cd))
  have hp1_P : ∀ w ∈ cylH4 v_lo v_hi,
      pderiv4 0 P w = c₁ (projH4 w) + (w 0) * c₂ (projH4 w) := by
    intro w hw
    have hd0 : DifferentiableAt ℝ (fun z => c₀ (projH4 z)) w :=
      (((hcd_p hc₀_cd).of_le (by norm_num)).contDiffAt (hopen.mem_nhds hw)).differentiableAt
        one_ne_zero
    have hd1 : DifferentiableAt ℝ (fun z => c₁ (projH4 z)) w :=
      (((hcd_p hc₁_cd).of_le (by norm_num)).contDiffAt (hopen.mem_nhds hw)).differentiableAt
        one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun z => c₂ (projH4 z)) w :=
      (((hcd_p hc₂_cd).of_le (by norm_num)).contDiffAt (hopen.mem_nhds hw)).differentiableAt
        one_ne_zero
    have hdu : DifferentiableAt ℝ (fun z : Vec4 => z 0) w := differentiableAt_coord4 0 w
    have hdu2 : DifferentiableAt ℝ (fun z : Vec4 => (1 / 2 : ℝ) * (z 0) ^ 2) w :=
      (differentiableAt_const (1 / 2 : ℝ)).mul (hdu.pow 2)
    have hpu2 : pderiv4 0 (fun z : Vec4 => (1 / 2 : ℝ) * (z 0) ^ 2) w = w 0 := by
      have heq : (fun z : Vec4 => (1 / 2 : ℝ) * (z 0) ^ 2) =
          fun z => (1 / 2 : ℝ) * ((z 0) * (z 0)) := by ext z; ring
      have hd_sq : DifferentiableAt ℝ (fun z : Vec4 => (z 0) * (z 0)) w :=
        DifferentiableAt.mul hdu hdu
      rw [heq, pderiv4_const_mul (f := fun z : Vec4 => (z 0) * (z 0)) hd_sq (1 / 2 : ℝ) 0,
        pderiv4_mul (f₁ := fun z : Vec4 => z 0) (f₂ := fun z : Vec4 => z 0) hdu hdu 0,
        pderiv4_coord 0 0 w]
      simp; ring
    dsimp [P]
    rw [pderiv4_add (f₁ := fun z => c₀ (projH4 z) + (z 0) * c₁ (projH4 z))
        (f₂ := fun z => (1 / 2 : ℝ) * (z 0) ^ 2 * c₂ (projH4 z))
        (hd0.add (hdu.mul hd1)) (hdu2.mul hd2) 0,
      pderiv4_add (f₁ := fun z => c₀ (projH4 z)) (f₂ := fun z => (z 0) * c₁ (projH4 z))
        hd0 (hdu.mul hd1) 0,
      pderiv4_comp_projH4_zero c₀ w, zero_add,
      pderiv4_mul (f₁ := fun z : Vec4 => z 0) (f₂ := fun z => c₁ (projH4 z)) hdu hd1 0,
      pderiv4_comp_projH4_zero c₁ w, pderiv4_coord 0 0 w,
      pderiv4_mul (f₁ := fun z : Vec4 => (1 / 2 : ℝ) * (z 0) ^ 2)
        (f₂ := fun z => c₂ (projH4 z)) hdu2 hd2 0,
      pderiv4_comp_projH4_zero c₂ w, hpu2]
    simp
  have hp2_P : ∀ w ∈ cylH4 v_lo v_hi,
      pderiv4 0 (pderiv4 0 P) w = c₂ (projH4 w) := by
    intro w hw
    have hev : pderiv4 0 P =ᶠ[𝓝 w] fun z => c₁ (projH4 z) + (z 0) * c₂ (projH4 z) := by
      filter_upwards [hopen.mem_nhds hw] with z hz using hp1_P z hz
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    have hd1 : DifferentiableAt ℝ (fun z => c₁ (projH4 z)) w :=
      (((hcd_p hc₁_cd).of_le (by norm_num)).contDiffAt (hopen.mem_nhds hw)).differentiableAt
        one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun z => c₂ (projH4 z)) w :=
      (((hcd_p hc₂_cd).of_le (by norm_num)).contDiffAt (hopen.mem_nhds hw)).differentiableAt
        one_ne_zero
    have hdu : DifferentiableAt ℝ (fun z : Vec4 => z 0) w := differentiableAt_coord4 0 w
    rw [pderiv4_add (f₁ := fun z => c₁ (projH4 z)) (f₂ := fun z => (z 0) * c₂ (projH4 z))
        hd1 (hdu.mul hd2) 0,
      pderiv4_comp_projH4_zero c₁ w, zero_add,
      pderiv4_mul (f₁ := fun z : Vec4 => z 0) (f₂ := fun z => c₂ (projH4 z)) hdu hd2 0,
      pderiv4_comp_projH4_zero c₂ w, pderiv4_coord 0 0 w]
    simp
  have hp3_P : pderiv4 0 (pderiv4 0 (pderiv4 0 P)) p = 0 := by
    have hev : pderiv4 0 (pderiv4 0 P) =ᶠ[𝓝 p] fun z => c₂ (projH4 z) := by
      filter_upwards [hopen.mem_nhds hp] with z hz using hp2_P z hz
    rw [pderiv4_eq_of_eventuallyEq hev 0, pderiv4_comp_projH4_zero c₂ p]
  let Q : Vec4 → ℝ := fun w => c₃ (projH4 w) + 6 * (w 0) * R w
  have hQ_cont : ContinuousAt Q p :=
    hc₃_cont.add (((continuous_const.mul (coordCLM4 0).continuous).continuousAt).mul hR_cont)
  obtain ⟨h0_sub, h1_sub, h2_sub, h3_sub⟩ :=
    pderiv4_zero_three_of_eq_sixth_cube_mul hopen (hF_cd.sub hP_cd) hp hp0 hQ_cont
      (fun w hw => by dsimp [P, Q]; rw [hF_eq w hw]; ring)
  have hd1_sub : ∀ w ∈ cylH4 v_lo v_hi,
      pderiv4 0 (fun z => F z - P z) w = pderiv4 0 F w - pderiv4 0 P w := fun w hw =>
    pderiv4_sub
      (((hF_cd.of_le (by norm_num)).contDiffAt (hopen.mem_nhds hw)).differentiableAt one_ne_zero)
      (((hP_cd.of_le (by norm_num)).contDiffAt (hopen.mem_nhds hw)).differentiableAt one_ne_zero) 0
  have hd2_sub : ∀ w ∈ cylH4 v_lo v_hi,
      pderiv4 0 (pderiv4 0 (fun z => F z - P z)) w =
        pderiv4 0 (pderiv4 0 F) w - pderiv4 0 (pderiv4 0 P) w := by
    intro w hw
    have hev : pderiv4 0 (fun z => F z - P z) =ᶠ[𝓝 w]
        fun z => pderiv4 0 F z - pderiv4 0 P z := by
      filter_upwards [hopen.mem_nhds hw] with z hz using hd1_sub z hz
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    exact pderiv4_sub
      (((contDiffOn_pderiv4_of_open 2 0 hopen (by simpa using hF_cd)).of_le (by norm_num) |>.contDiffAt
        (hopen.mem_nhds hw)).differentiableAt one_ne_zero)
      (((contDiffOn_pderiv4_of_open 2 0 hopen (by simpa using hP_cd)).of_le (by norm_num) |>.contDiffAt
        (hopen.mem_nhds hw)).differentiableAt one_ne_zero) 0
  have hd3_sub :
      pderiv4 0 (pderiv4 0 (pderiv4 0 (fun z => F z - P z))) p =
        pderiv4 0 (pderiv4 0 (pderiv4 0 F)) p - pderiv4 0 (pderiv4 0 (pderiv4 0 P)) p := by
    have hev : pderiv4 0 (pderiv4 0 (fun z => F z - P z)) =ᶠ[𝓝 p]
        fun z => pderiv4 0 (pderiv4 0 F) z - pderiv4 0 (pderiv4 0 P) z := by
      filter_upwards [hopen.mem_nhds hp] with z hz using hd2_sub z hz
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    have h2F := contDiffOn_pderiv4_of_open 2 0 hopen (by simpa using hF_cd)
    have h2P := contDiffOn_pderiv4_of_open 2 0 hopen (by simpa using hP_cd)
    exact pderiv4_sub
      ((contDiffOn_pderiv4_of_open 1 0 hopen (by simpa using h2F) |>.contDiffAt
        (hopen.mem_nhds hp)).differentiableAt one_ne_zero)
      ((contDiffOn_pderiv4_of_open 1 0 hopen (by simpa using h2P) |>.contDiffAt
        (hopen.mem_nhds hp)).differentiableAt one_ne_zero) 0
  have hP_p : P p = c₀ p := by simp [P, hp0, hpp]
  have hp1_Pp : pderiv4 0 P p = c₁ p := by simp [hp1_P p hp, hp0, hpp]
  have hp2_Pp : pderiv4 0 (pderiv4 0 P) p = c₂ p := by simp [hp2_P p hp, hpp]
  have hQ_p : Q p = c₃ p := by simp [Q, hp0, hpp]
  rw [hP_p] at h0_sub
  rw [hd1_sub p hp, hp1_Pp] at h1_sub
  rw [hd2_sub p hp, hp2_Pp] at h2_sub
  rw [hd3_sub, hp3_P, hQ_p] at h3_sub
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Complete transverse `u`-Taylor table (`0, 1, 2` derivatives of all 16 entries + `3`rd
derivative of `(1, 1)`) of `jetDoubleNullMetric4 J` at `p ∈ cylH4 v_lo v_hi` (`p 0 = 0`) when
`J.b32 = J.b33 = J.tau3 = 0`. -/
lemma jetDoubleNullMetric4_u_taylor_at_zero {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 3 v_lo v_hi J)
    (hb32 : ∀ u, J.b32 u = 0) (hb33 : ∀ u, J.b33 u = 0) (htau3 : ∀ u, J.tau3 u = 0)
    {p : Vec4} (hp : p ∈ cylH4 v_lo v_hi) (hp0 : p 0 = 0) :
    let M := jetDoubleNullMetric4 J
    M p = doubleNullMetric4 (fun _ => J.Ω₀ p) (fun _ => 0) (fun _ => 0)
      (fun _ => J.g22 p) (fun _ => J.g23 p) (fun _ => J.g33 p) p ∧
    pderiv4 0 (fun w => M w 0 0) p = 0 ∧
    pderiv4 0 (fun w => M w 0 2) p = 0 ∧
    pderiv4 0 (fun w => M w 0 3) p = 0 ∧
    pderiv4 0 (fun w => M w 2 0) p = 0 ∧
    pderiv4 0 (fun w => M w 3 0) p = 0 ∧
    pderiv4 0 (fun w => M w 0 1) p = -4 * (J.Ω₀ p) ^ 2 * J.w1 p ∧
    pderiv4 0 (fun w => M w 1 0) p = -4 * (J.Ω₀ p) ^ 2 * J.w1 p ∧
    pderiv4 0 (fun w => M w 1 1) p = 0 ∧
    pderiv4 0 (fun w => M w 1 2) p = -(J.g22 p * J.b12 p + J.g23 p * J.b13 p) ∧
    pderiv4 0 (fun w => M w 2 1) p = -(J.g22 p * J.b12 p + J.g23 p * J.b13 p) ∧
    pderiv4 0 (fun w => M w 1 3) p = -(J.g23 p * J.b12 p + J.g33 p * J.b13 p) ∧
    pderiv4 0 (fun w => M w 3 1) p = -(J.g23 p * J.b12 p + J.g33 p * J.b13 p) ∧
    pderiv4 0 (fun w => M w 2 2) p = J.k22 p ∧
    pderiv4 0 (fun w => M w 2 3) p = J.k23 p ∧
    pderiv4 0 (fun w => M w 3 2) p = J.k23 p ∧
    pderiv4 0 (fun w => M w 3 3) p = J.k33 p ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 0 0)) p = 0 ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 0 2)) p = 0 ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 0 3)) p = 0 ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 2 0)) p = 0 ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 3 0)) p = 0 ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 0 1)) p =
      -4 * (J.Ω₀ p) ^ 2 * (2 * (J.w1 p) ^ 2 + J.w2 p) ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 1 0)) p =
      -4 * (J.Ω₀ p) ^ 2 * (2 * (J.w1 p) ^ 2 + J.w2 p) ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 1 1)) p =
      2 * (J.g22 p * (J.b12 p) ^ 2 + 2 * J.g23 p * J.b12 p * J.b13 p +
        J.g33 p * (J.b13 p) ^ 2) ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 1 2)) p =
      -(J.g22 p * J.b22 p + J.g23 p * J.b23 p +
        2 * (J.k22 p * J.b12 p + J.k23 p * J.b13 p)) ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 2 1)) p =
      -(J.g22 p * J.b22 p + J.g23 p * J.b23 p +
        2 * (J.k22 p * J.b12 p + J.k23 p * J.b13 p)) ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 1 3)) p =
      -(J.g23 p * J.b22 p + J.g33 p * J.b23 p +
        2 * (J.k23 p * J.b12 p + J.k33 p * J.b13 p)) ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 3 1)) p =
      -(J.g23 p * J.b22 p + J.g33 p * J.b23 p +
        2 * (J.k23 p * J.b12 p + J.k33 p * J.b13 p)) ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 2 2)) p = J.h22 p ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 2 3)) p = J.h23 p ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 3 2)) p = J.h23 p ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 3 3)) p = J.h33 p ∧
    pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => M w 1 1))) p =
      6 * ((J.k22 p * (J.b12 p) ^ 2 + 2 * J.k23 p * J.b12 p * J.b13 p +
              J.k33 p * (J.b13 p) ^ 2) +
           (J.g22 p * J.b12 p * J.b22 p +
              J.g23 p * (J.b12 p * J.b23 p + J.b13 p * J.b22 p) +
              J.g33 p * J.b13 p * J.b23 p)) := by
  intro M
  have hopen := isOpen_cylH4 v_lo v_hi
  have hpp : projH4 p = p := projH4_eq_self hp0
  have hM_cd : ∀ i j : Fin 4, ContDiffOn ℝ 3 (fun w => M w i j) (cylH4 v_lo v_hi) :=
    fun i j => contDiffOn_jetDoubleNullMetric4 hJ i j
  have hzero_entry : ∀ {i j : Fin 4}, (∀ w, M w i j = 0) →
      pderiv4 0 (fun w => M w i j) p = 0 ∧ pderiv4 0 (pderiv4 0 (fun w => M w i j)) p = 0 := by
    intro i j h0
    have hfn : (fun w => M w i j) = fun _ => (0 : ℝ) := funext h0
    have hp1 : pderiv4 0 (fun _ : Vec4 => (0 : ℝ)) = fun _ => (0 : ℝ) :=
      funext fun u => pderiv4_const 0 0 u
    rw [hfn, hp1, pderiv4_const]
    exact ⟨rfl, rfl⟩
  have h00 := hzero_entry (i := 0) (j := 0) fun _ => rfl
  have h02 := hzero_entry (i := 0) (j := 2) fun _ => rfl
  have h03 := hzero_entry (i := 0) (j := 3) fun _ => rfl
  have h20 := hzero_entry (i := 2) (j := 0) fun _ => rfl
  have h30 := hzero_entry (i := 3) (j := 0) fun _ => rfl
  -- `(0, 1)` and `(1, 0)` exponential entry:
  have hp1_01_all : ∀ w ∈ cylH4 v_lo v_hi,
      pderiv4 0 (fun z => M z 0 1) w =
        -4 * (J.Ω₀ (projH4 w)) ^ 2 *
          (J.w1 (projH4 w) + (w 0) * J.w2 (projH4 w)) *
          Real.exp (2 * (w 0) * J.w1 (projH4 w) + (w 0) ^ 2 * J.w2 (projH4 w)) := by
    intro w hw
    have hdM : DifferentiableAt ℝ (fun z => M z 0 1) w :=
      (((hM_cd 0 1).of_le (by norm_num)).contDiffAt (hopen.mem_nhds hw)).differentiableAt one_ne_zero
    refine pderiv4_eq_of_hasDerivAt hdM ?_
    have hsq_exp : ∀ A : ℝ, (Real.exp A) ^ 2 = Real.exp (2 * A) := fun A => by
      rw [sq, ← Real.exp_add]; ring_nf
    let q := projH4 w
    let u0 := w 0
    have hline : (fun t : ℝ => M (w + t • basisVec4 0) 0 1) =
        fun t : ℝ => -2 * (J.Ω₀ q) ^ 2 *
          Real.exp (2 * (u0 + id t) * J.w1 q + (u0 + id t) ^ 2 * J.w2 q) := by
      ext t
      have hp_sh : projH4 (w + t • basisVec4 0) = q := by
        dsimp only [q]; ext i; fin_cases i <;> simp [projH4_eq_mkVec4, basisVec4_apply]
      have hu_sh : (w + t • basisVec4 0) 0 = u0 + id t := by simp [u0, basisVec4_apply]
      dsimp only [M, jetDoubleNullMetric4, doubleNullMetric4, jetOmega4]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        hp_sh, hu_sh]
      rw [mul_pow, hsq_exp, ← mul_assoc]
      congr 1; congr 1; ring
    rw [hline]
    have hlin : HasDerivAt (fun t : ℝ => u0 + id t) 1 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add u0).congr_deriv (by ring)
    have harg : HasDerivAt
        (fun t : ℝ => 2 * (u0 + id t) * J.w1 q + (u0 + id t) ^ 2 * J.w2 q)
        (2 * J.w1 q + 2 * u0 * J.w2 q) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => 2 * (u0 + id t) * J.w1 q) (2 * 1 * J.w1 q) 0 :=
        (hlin.const_mul 2).mul_const (J.w1 q)
      have h2 : HasDerivAt (fun t : ℝ => (u0 + id t) ^ 2 * J.w2 q)
          ((2 * (u0 + id (0 : ℝ)) ^ 1 * 1) * J.w2 q) 0 :=
        (hlin.pow 2).mul_const (J.w2 q)
      exact (h1.add h2).congr_deriv (by dsimp [id]; ring)
    exact (HasDerivAt.const_mul (-2 * (J.Ω₀ q) ^ 2) harg.exp).congr_deriv
      (by dsimp [q, u0, id]; rw [add_zero]; ring)
  have hp1_01 : pderiv4 0 (fun z => M z 0 1) p = -4 * (J.Ω₀ p) ^ 2 * J.w1 p := by
    rw [hp1_01_all p hp, hp0, hpp]; simp
  have hp2_01 : pderiv4 0 (pderiv4 0 (fun z => M z 0 1)) p =
      -4 * (J.Ω₀ p) ^ 2 * (2 * (J.w1 p) ^ 2 + J.w2 p) := by
    have hev : pderiv4 0 (fun z => M z 0 1) =ᶠ[𝓝 p] fun w =>
        -4 * (J.Ω₀ (projH4 w)) ^ 2 *
          (J.w1 (projH4 w) + (w 0) * J.w2 (projH4 w)) *
          Real.exp (2 * (w 0) * J.w1 (projH4 w) + (w 0) ^ 2 * J.w2 (projH4 w)) := by
      filter_upwards [hopen.mem_nhds hp] with w hw using hp1_01_all w hw
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    let G01 : Vec4 → ℝ := fun w =>
      -4 * (J.Ω₀ (projH4 w)) ^ 2 *
        (J.w1 (projH4 w) + (w 0) * J.w2 (projH4 w)) *
        Real.exp (2 * (w 0) * J.w1 (projH4 w) + (w 0) ^ 2 * J.w2 (projH4 w))
    have hcd_p1 : ∀ {g : Vec4 → ℝ}, ContDiffOn ℝ 3 g (cylH4 v_lo v_hi) →
        ContDiffOn ℝ 1 (fun w => g (projH4 w)) (cylH4 v_lo v_hi) := fun hg =>
      (hg.of_le (by norm_num)).comp contDiff_projH4.contDiffOn fun _ hw =>
        projH4_mem_cylH4.mpr hw
    have hG01_cd : ContDiffOn ℝ 1 G01 (cylH4 v_lo v_hi) :=
      (((contDiffOn_const (c := (-4 : ℝ))).mul ((hcd_p1 hJ.hΩ₀).pow 2)).mul
        ((hcd_p1 hJ.hw1).add ((contDiffOn_coord4 0 _).mul (hcd_p1 hJ.hw2)))).mul
        (Real.contDiff_exp.contDiffOn.comp
          ((((contDiffOn_const (c := (2 : ℝ))).mul (contDiffOn_coord4 0 _)).mul (hcd_p1 hJ.hw1)).add
            (((contDiffOn_coord4 0 _).pow 2).mul (hcd_p1 hJ.hw2)))
          (mapsTo_univ _ _))
    have hdG01 : DifferentiableAt ℝ G01 p :=
      (hG01_cd.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero
    refine pderiv4_eq_of_hasDerivAt hdG01 ?_
    have hline : (fun t : ℝ => G01 (p + t • basisVec4 0)) =
        fun t : ℝ => (-4 * (J.Ω₀ p) ^ 2 * (J.w1 p + id t * J.w2 p)) *
          Real.exp (2 * id t * J.w1 p + (id t) ^ 2 * J.w2 p) := by
      ext t
      have hp_sh : projH4 (p + t • basisVec4 0) = p := by
        calc projH4 (p + t • basisVec4 0) = projH4 p := by
              ext i; fin_cases i <;> simp [projH4_eq_mkVec4, basisVec4_apply]
          _ = p := hpp
      have hu_sh : (p + t • basisVec4 0) 0 = id t := by simp [hp0, basisVec4_apply]
      dsimp only [G01]; rw [hp_sh, hu_sh]
    rw [hline]
    have hf1 : HasDerivAt (fun t : ℝ => -4 * (J.Ω₀ p) ^ 2 * (J.w1 p + id t * J.w2 p))
        (-4 * (J.Ω₀ p) ^ 2 * J.w2 p) 0 := by
      have ha : HasDerivAt (fun t : ℝ => J.w1 p + id t * J.w2 p) (1 * J.w2 p) 0 :=
        ((hasDerivAt_id (0 : ℝ)).mul_const (J.w2 p)).const_add (J.w1 p)
      exact (ha.const_mul (-4 * (J.Ω₀ p) ^ 2)).congr_deriv (by ring)
    have hf2 : HasDerivAt (fun t : ℝ => Real.exp (2 * id t * J.w1 p + (id t) ^ 2 * J.w2 p))
        (2 * J.w1 p) 0 := by
      have hb1 : HasDerivAt (fun t : ℝ => 2 * id t * J.w1 p) (2 * 1 * J.w1 p) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (J.w1 p)
      have hb2 : HasDerivAt (fun t : ℝ => (id t) ^ 2 * J.w2 p)
          ((2 * (id (0 : ℝ)) ^ 1 * 1) * J.w2 p) 0 :=
        ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (J.w2 p)
      exact (hb1.add hb2).exp.congr_deriv (by dsimp [id]; simp)
    exact (hf1.mul hf2).congr_deriv (by dsimp [id]; simp; ring)
  have h10_eq : (fun z => M z 1 0) = fun z => M z 0 1 := funext fun _ => rfl
  -- Polynomial entries via `pderiv4_zero_poly_in_u`:
  have h22 := pderiv4_zero_poly_in_u (c₀ := J.g22) (c₁ := J.k22) (c₂ := J.h22)
    (c₃ := fun _ => 0) (R := fun _ => 0) (hM_cd 2 2) hJ.hg22 hJ.hk22 hJ.hh22 hp hp0
    continuousAt_const continuousAt_const fun w _ => by
      simp [M, jetDoubleNullMetric4, doubleNullMetric4, jetGamma22, htau3]
  have h23 := pderiv4_zero_poly_in_u (c₀ := J.g23) (c₁ := J.k23) (c₂ := J.h23)
    (c₃ := fun _ => 0) (R := fun _ => 0) (hM_cd 2 3) hJ.hg23 hJ.hk23 hJ.hh23 hp hp0
    continuousAt_const continuousAt_const fun w _ => by
      simp [M, jetDoubleNullMetric4, doubleNullMetric4, jetGamma23, htau3]
  have h33 := pderiv4_zero_poly_in_u (c₀ := J.g33) (c₁ := J.k33) (c₂ := J.h33)
    (c₃ := fun _ => 0) (R := fun _ => 0) (hM_cd 3 3) hJ.hg33 hJ.hk33 hJ.hh33 hp hp0
    continuousAt_const continuousAt_const fun w _ => by
      simp [M, jetDoubleNullMetric4, doubleNullMetric4, jetGamma33, htau3]
  have h32_eq : (fun z => M z 3 2) = fun z => M z 2 3 := funext fun _ => rfl
  have hcd_p0 : ∀ {g : Vec4 → ℝ}, ContDiffOn ℝ 3 g (cylH4 v_lo v_hi) →
      ContinuousAt (fun w => g (projH4 w)) p := fun hg =>
    (hg.continuousOn.comp projH4CLM.continuous.continuousOn
      fun _ hw => projH4_mem_cylH4.mpr hw).continuousAt (hopen.mem_nhds hp)
  have h12 := pderiv4_zero_poly_in_u
    (c₀ := fun _ => 0)
    (c₁ := fun u => -(J.g22 u * J.b12 u + J.g23 u * J.b13 u))
    (c₂ := fun u => -(J.g22 u * J.b22 u + J.g23 u * J.b23 u +
      2 * (J.k22 u * J.b12 u + J.k23 u * J.b13 u)))
    (c₃ := fun u => -3 * (J.k22 u * J.b22 u + J.k23 u * J.b23 u +
      J.h22 u * J.b12 u + J.h23 u * J.b13 u))
    (R := fun w => -(1 / 4 : ℝ) *
      (J.h22 (projH4 w) * J.b22 (projH4 w) + J.h23 (projH4 w) * J.b23 (projH4 w)))
    (hM_cd 1 2) contDiffOn_const
    (((hJ.hg22.mul hJ.hb12).add (hJ.hg23.mul hJ.hb13)).neg)
    ((((hJ.hg22.mul hJ.hb22).add (hJ.hg23.mul hJ.hb23)).add
      (contDiffOn_const.mul ((hJ.hk22.mul hJ.hb12).add (hJ.hk23.mul hJ.hb13)))).neg)
    hp hp0
    (continuousAt_const.mul
      (((((hcd_p0 hJ.hk22).mul (hcd_p0 hJ.hb22)).add ((hcd_p0 hJ.hk23).mul (hcd_p0 hJ.hb23))).add
        ((hcd_p0 hJ.hh22).mul (hcd_p0 hJ.hb12))).add ((hcd_p0 hJ.hh23).mul (hcd_p0 hJ.hb13))))
    (continuousAt_const.mul
      (((hcd_p0 hJ.hh22).mul (hcd_p0 hJ.hb22)).add ((hcd_p0 hJ.hh23).mul (hcd_p0 hJ.hb23))))
    (fun w _ => by
      simp [M, jetDoubleNullMetric4, doubleNullMetric4, jetGamma22, jetGamma23,
        jetBeta2, jetBeta3, hb32, hb33, htau3]
      ring)
  have h21_eq : (fun z => M z 2 1) = fun z => M z 1 2 := funext fun _ => rfl
  have h13 := pderiv4_zero_poly_in_u
    (c₀ := fun _ => 0)
    (c₁ := fun u => -(J.g23 u * J.b12 u + J.g33 u * J.b13 u))
    (c₂ := fun u => -(J.g23 u * J.b22 u + J.g33 u * J.b23 u +
      2 * (J.k23 u * J.b12 u + J.k33 u * J.b13 u)))
    (c₃ := fun u => -3 * (J.k23 u * J.b22 u + J.k33 u * J.b23 u +
      J.h23 u * J.b12 u + J.h33 u * J.b13 u))
    (R := fun w => -(1 / 4 : ℝ) *
      (J.h23 (projH4 w) * J.b22 (projH4 w) + J.h33 (projH4 w) * J.b23 (projH4 w)))
    (hM_cd 1 3) contDiffOn_const
    (((hJ.hg23.mul hJ.hb12).add (hJ.hg33.mul hJ.hb13)).neg)
    ((((hJ.hg23.mul hJ.hb22).add (hJ.hg33.mul hJ.hb23)).add
      (contDiffOn_const.mul ((hJ.hk23.mul hJ.hb12).add (hJ.hk33.mul hJ.hb13)))).neg)
    hp hp0
    (continuousAt_const.mul
      (((((hcd_p0 hJ.hk23).mul (hcd_p0 hJ.hb22)).add ((hcd_p0 hJ.hk33).mul (hcd_p0 hJ.hb23))).add
        ((hcd_p0 hJ.hh23).mul (hcd_p0 hJ.hb12))).add ((hcd_p0 hJ.hh33).mul (hcd_p0 hJ.hb13))))
    (continuousAt_const.mul
      (((hcd_p0 hJ.hh23).mul (hcd_p0 hJ.hb22)).add ((hcd_p0 hJ.hh33).mul (hcd_p0 hJ.hb23))))
    (fun w _ => by
      simp [M, jetDoubleNullMetric4, doubleNullMetric4, jetGamma23, jetGamma33,
        jetBeta2, jetBeta3, hb32, hb33, htau3]
      ring)
  have h31_eq : (fun z => M z 3 1) = fun z => M z 1 3 := funext fun _ => rfl
  let R11 : Vec4 → ℝ := fun w =>
    let q := projH4 w
    let u := w 0
    ((1 / 4 : ℝ) * (J.g22 q * (J.b22 q) ^ 2 + 2 * J.g23 q * J.b22 q * J.b23 q +
        J.g33 q * (J.b23 q) ^ 2) +
     (J.k22 q * J.b12 q * J.b22 q +
        J.k23 q * (J.b12 q * J.b23 q + J.b13 q * J.b22 q) +
        J.k33 q * J.b13 q * J.b23 q) +
     (1 / 2 : ℝ) * (J.h22 q * (J.b12 q) ^ 2 + 2 * J.h23 q * J.b12 q * J.b13 q +
        J.h33 q * (J.b13 q) ^ 2)) +
    u * ((1 / 4 : ℝ) * (J.k22 q * (J.b22 q) ^ 2 + 2 * J.k23 q * J.b22 q * J.b23 q +
            J.k33 q * (J.b23 q) ^ 2) +
         (1 / 2 : ℝ) * (J.h22 q * J.b12 q * J.b22 q +
            J.h23 q * (J.b12 q * J.b23 q + J.b13 q * J.b22 q) +
            J.h33 q * J.b13 q * J.b23 q)) +
    u ^ 2 * ((1 / 8 : ℝ) * (J.h22 q * (J.b22 q) ^ 2 + 2 * J.h23 q * J.b22 q * J.b23 q +
        J.h33 q * (J.b23 q) ^ 2))
  have hR11_cd : ContDiffOn ℝ 3 R11 (cylH4 v_lo v_hi) := by
    have hp3 : ∀ {g : Vec4 → ℝ}, ContDiffOn ℝ 3 g (cylH4 v_lo v_hi) →
        ContDiffOn ℝ 3 (fun w => g (projH4 w)) (cylH4 v_lo v_hi) := fun hg =>
      hg.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
    have hu_cd : ContDiffOn ℝ 3 (fun w : Vec4 => w 0) (cylH4 v_lo v_hi) :=
      contDiffOn_coord4 0 (cylH4 v_lo v_hi)
    exact ((((contDiffOn_const.mul
        (((hp3 hJ.hg22).mul ((hp3 hJ.hb22).pow 2)).add
          (((contDiffOn_const.mul (hp3 hJ.hg23)).mul (hp3 hJ.hb22) |>.mul (hp3 hJ.hb23))) |>.add
          ((hp3 hJ.hg33).mul ((hp3 hJ.hb23).pow 2)))).add
      ((((hp3 hJ.hk22).mul (hp3 hJ.hb12) |>.mul (hp3 hJ.hb22)).add
        ((hp3 hJ.hk23).mul (((hp3 hJ.hb12).mul (hp3 hJ.hb23)).add
          ((hp3 hJ.hb13).mul (hp3 hJ.hb22))))).add
        ((hp3 hJ.hk33).mul (hp3 hJ.hb13) |>.mul (hp3 hJ.hb23)))).add
      (contDiffOn_const.mul
        (((hp3 hJ.hh22).mul ((hp3 hJ.hb12).pow 2)).add
          (((contDiffOn_const.mul (hp3 hJ.hh23)).mul (hp3 hJ.hb12) |>.mul (hp3 hJ.hb13))) |>.add
          ((hp3 hJ.hh33).mul ((hp3 hJ.hb13).pow 2))))).add
      (hu_cd.mul
        ((contDiffOn_const.mul
          (((hp3 hJ.hk22).mul ((hp3 hJ.hb22).pow 2)).add
            (((contDiffOn_const.mul (hp3 hJ.hk23)).mul (hp3 hJ.hb22) |>.mul (hp3 hJ.hb23))) |>.add
            ((hp3 hJ.hk33).mul ((hp3 hJ.hb23).pow 2)))).add
         (contDiffOn_const.mul
          ((((hp3 hJ.hh22).mul (hp3 hJ.hb12) |>.mul (hp3 hJ.hb22)).add
            ((hp3 hJ.hh23).mul (((hp3 hJ.hb12).mul (hp3 hJ.hb23)).add
              ((hp3 hJ.hb13).mul (hp3 hJ.hb22))))).add
            ((hp3 hJ.hh33).mul (hp3 hJ.hb13) |>.mul (hp3 hJ.hb23))))))).add
      ((hu_cd.pow 2).mul
        (contDiffOn_const.mul
          (((hp3 hJ.hh22).mul ((hp3 hJ.hb22).pow 2)).add
            (((contDiffOn_const.mul (hp3 hJ.hh23)).mul (hp3 hJ.hb22) |>.mul (hp3 hJ.hb23))) |>.add
            ((hp3 hJ.hh33).mul ((hp3 hJ.hb23).pow 2)))))
  have h11 := pderiv4_zero_poly_in_u
    (c₀ := fun _ => 0) (c₁ := fun _ => 0)
    (c₂ := fun u => 2 * (J.g22 u * (J.b12 u) ^ 2 + 2 * J.g23 u * J.b12 u * J.b13 u +
      J.g33 u * (J.b13 u) ^ 2))
    (c₃ := fun u => 6 * ((J.k22 u * (J.b12 u) ^ 2 + 2 * J.k23 u * J.b12 u * J.b13 u +
            J.k33 u * (J.b13 u) ^ 2) +
         (J.g22 u * J.b12 u * J.b22 u +
            J.g23 u * (J.b12 u * J.b23 u + J.b13 u * J.b22 u) +
            J.g33 u * J.b13 u * J.b23 u)))
    (R := R11)
    (hM_cd 1 1) contDiffOn_const contDiffOn_const
    (contDiffOn_const.mul
      (((hJ.hg22.mul (hJ.hb12.pow 2)).add
        (((contDiffOn_const.mul hJ.hg23).mul hJ.hb12) |>.mul hJ.hb13)).add
        (hJ.hg33.mul (hJ.hb13.pow 2))))
    hp hp0
    (continuousAt_const.mul
      (((((hcd_p0 hJ.hk22).mul ((hcd_p0 hJ.hb12).pow 2)).add
          (((continuousAt_const.mul (hcd_p0 hJ.hk23)).mul (hcd_p0 hJ.hb12)).mul
            (hcd_p0 hJ.hb13))).add
        ((hcd_p0 hJ.hk33).mul ((hcd_p0 hJ.hb13).pow 2))).add
       ((((hcd_p0 hJ.hg22).mul (hcd_p0 hJ.hb12)).mul (hcd_p0 hJ.hb22)).add
        ((hcd_p0 hJ.hg23).mul (((hcd_p0 hJ.hb12).mul (hcd_p0 hJ.hb23)).add
          ((hcd_p0 hJ.hb13).mul (hcd_p0 hJ.hb22)))) |>.add
        (((hcd_p0 hJ.hg33).mul (hcd_p0 hJ.hb13)).mul (hcd_p0 hJ.hb23)))))
    (hR11_cd.continuousOn.continuousAt (hopen.mem_nhds hp))
    (fun w _ => by
      dsimp [R11]
      simp [M, jetDoubleNullMetric4, doubleNullMetric4, jetGamma22, jetGamma23, jetGamma33,
        jetBeta2, jetBeta3, hb32, hb33, htau3]
      ring)
  refine ⟨jetDoubleNullMetric4_at_zero J hp0,
    h00.1, h02.1, h03.1, h20.1, h30.1, hp1_01, by rw [h10_eq, hp1_01],
    h11.2.1, h12.2.1, by rw [h21_eq, h12.2.1], h13.2.1, by rw [h31_eq, h13.2.1],
    h22.2.1, h23.2.1, by rw [h32_eq, h23.2.1], h33.2.1,
    h00.2, h02.2, h03.2, h20.2, h30.2, hp2_01, by rw [h10_eq, hp2_01],
    h11.2.2.1, h12.2.2.1, by rw [h21_eq, h12.2.2.1], h13.2.2.1, by rw [h31_eq, h13.2.2.1],
    h22.2.2.1, h23.2.2.1, by rw [h32_eq, h23.2.2.1], h33.2.2.1,
    h11.2.2.2⟩

/-- Full `C^{r + 4}` smoothness and `projH4`-invariance of `doubleNullCubicCollarPhi4` and
`doubleNullCubicCollarJet4` given `w1_init ∈ C^{r + 11}` and `w2_init ∈ C^{r + 4}`. -/
lemma contDiffOn_doubleNullCubicCollar4 {r : ℕ} {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init w2_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (hw2 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) w2_init (cylH4 v_lo v_hi)) :
    let Φ := doubleNullCubicCollarPhi4 hS hw1 w2_init
    let J := doubleNullCubicCollarJet4 hS hw1 w2_init
    ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) Φ (cylH4 v_lo v_hi) ∧
    JetDataContDiffOn4 (r + 4) v_lo v_hi J ∧
    JetDataProjInvOn4 (cylH4 v_lo v_hi) J := by
  intro Φ J
  have hcd_p : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {g : Vec4 → F},
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) g (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (fun z => g (projH4 z)) (cylH4 v_lo v_hi) := fun hg =>
    hg.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz
  have hle8 : (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  have hle11 : (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  obtain ⟨hq2_11, _, hdeg2_11, hb22_8, hb23_8, hh22_8, hh23_8, hh33_8, h3orth_8, _, hF3_4⟩ :=
    contDiffOn_collarStep3 hS hw1
  have hdeg1_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → collarPhiDeg1 v₀ κ g_K Φ₀ p = Φ₀ p :=
    fun p _ hp0 => by simp [collarPhiDeg1, hp0, projH4_eq_self hp0]
  have hdeg2_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → collarPhiDeg2 hS w1_init p = Φ₀ p :=
    fun p hp hp0 => by simp [collarPhiDeg2, hdeg1_H p hp hp0, hp0]
  have hp2_01_8 := contDiffOn_pderiv0_two_pullback_projH4 (r + 8) hS.isOpen_UK hS.gK_cd
    hS.Φ₀_maps (hdeg2_11.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))))
    hdeg2_H 0 1
  have hw1_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi) :=
    hw1.of_le hle11
  have hw1_sl := hcd_p (hw1_4.comp (contDiff_collarInitSlice4 v₀).contDiffOn
    (mapsTo_collarInitSlice4 hS.v₀_mem))
  have hw2_sl := hcd_p (hw2.comp (contDiff_collarInitSlice4 v₀).contDiffOn
    (mapsTo_collarInitSlice4 hS.v₀_mem))
  have hΩ_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun u => collarOmega0 v₀ κ (projH4 u)) (cylH4 v_lo v_hi) :=
    hcd_p (contDiff_collarOmega0 v₀ κ).contDiffOn
  have hq3_init_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarQ3Init hS w1_init w2_init) (cylH4 v_lo v_hi) :=
    (((contDiffOn_const (c := (-4 : ℝ))).mul (hΩ_4.pow 2)).mul
      (((contDiffOn_const (c := (2 : ℝ))).mul (hw1_sl.pow 2)).add hw2_sl)).sub
      (hp2_01_8.of_le hle8)
  have hq3_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarQ3 hS hw1 w2_init) (cylH4 v_lo v_hi) :=
    (solveConstKappaVODE_spec hS.v₀_mem κ hF3_4 hq3_init_4).1
  have hΦ₁_4 := contDiffOn_nullSlicePhi1 (r + 4) (hS.gK_cd (r + 4)) hS.Φ₀_proj
    (hS.Φ₀_cd (r + 5)) hS.Φ₀_maps (contDiff_collarOmega0 v₀ κ).contDiffOn
    (fun u _ => (collarOmega0_pos v₀ κ u).ne')
    (fun u hu => (hS.det0_pos u hu).ne')
    (fun u hu => (hS.cr_pos u hu).ne')
  have h2Ω_ne : ∀ u ∈ cylH4 v_lo v_hi, 2 * (collarOmega0 v₀ κ (projH4 u)) ^ 2 ≠ 0 :=
    fun u _ => mul_ne_zero (by norm_num) (pow_ne_zero 2 (collarOmega0_pos v₀ κ _).ne')
  have h4Ω_ne : ∀ u ∈ cylH4 v_lo v_hi, 4 * (collarOmega0 v₀ κ (projH4 u)) ^ 2 ≠ 0 :=
    fun u _ => mul_ne_zero (by norm_num) (pow_ne_zero 2 (collarOmega0_pos v₀ κ _).ne')
  have hΦ3_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarPhi3 hS hw1 w2_init) (cylH4 v_lo v_hi) :=
    (hcd_p (h3orth_8.of_le hle8)).add
      (((hcd_p hq3_4).neg.div (contDiffOn_const.mul (hΩ_4.pow 2)) h2Ω_ne).smul (hcd_p hΦ₁_4))
  have hΦ_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) Φ (cylH4 v_lo v_hi) :=
    (hdeg2_11.of_le hle11).add
      ((contDiffOn_const.mul ((contDiffOn_coord4 0 _).pow 3)).smul (hcd_p hΦ3_4))
  have hV_cd : ∀ i : Fin 4,
      ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (sliceTangentVec4 Φ₀ i) (cylH4 v_lo v_hi) :=
    fun i => contDiffOn_sliceTangentVec4 (hS.Φ₀_cd (r + 5)) i
  have hΦ₀p_4 := hcd_p (hS.Φ₀_cd (r + 4))
  have hΦ₀p_maps : MapsTo (fun w => Φ₀ (projH4 w)) (cylH4 v_lo v_hi) U_K := fun w hw => by
    dsimp only; rw [hS.Φ₀_proj]; exact hS.Φ₀_maps hw
  have hg22_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarG22 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (contDiffOn_slicePair4 (hS.gK_cd (r + 4)) hΦ₀p_4 hΦ₀p_maps (hcd_p (hV_cd 2)) (hcd_p (hV_cd 2))).congr
      fun u _ => by simp [collarG22, slicePair4_projH4]
  have hg23_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarG23 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (contDiffOn_slicePair4 (hS.gK_cd (r + 4)) hΦ₀p_4 hΦ₀p_maps (hcd_p (hV_cd 2)) (hcd_p (hV_cd 3))).congr
      fun u _ => by simp [collarG23, slicePair4_projH4]
  have hg33_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarG33 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (contDiffOn_slicePair4 (hS.gK_cd (r + 4)) hΦ₀p_4 hΦ₀p_maps (hcd_p (hV_cd 3)) (hcd_p (hV_cd 3))).congr
      fun u _ => by simp [collarG33, slicePair4_projH4]
  have hΔ_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarDelta0 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (hg22_4.mul hg33_4).sub (hg23_4.pow 2)
  have hΔ_ne : ∀ u ∈ cylH4 v_lo v_hi, collarDelta0 g_K Φ₀ u ≠ 0 :=
    fun u hu => (hS.det0_pos (projH4 u) (projH4_mem_cylH4.mpr hu)).ne'
  have hp1_deg1_4 : ∀ i j : Fin 4,
      ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fun u => pderiv4 0 (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w i j)
          (projH4 u)) (cylH4 v_lo v_hi) := fun i j =>
    contDiffOn_pderiv0_pullback_projH4 (r + 4) hS.isOpen_UK hS.gK_cd hS.Φ₀_maps
      (contDiffOn_collarBase2 hS (r + 6)).1 hdeg1_H i j
  have hb12_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarB12 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) :=
    ((hg33_4.mul (hp1_deg1_4 1 2)).sub (hg23_4.mul (hp1_deg1_4 1 3))).neg.div hΔ_4 hΔ_ne
  have hb13_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarB13 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) :=
    ((hg23_4.neg.mul (hp1_deg1_4 1 2)).add (hg22_4.mul (hp1_deg1_4 1 3))).neg.div hΔ_4 hΔ_ne
  have hW1_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarW1 hS w1_init) (cylH4 v_lo v_hi) :=
    ((hp1_deg1_4 0 1).add (hcd_p (hq2_11.of_le hle11))).neg.div
      (contDiffOn_const.mul (hΩ_4.pow 2)) h4Ω_ne
  have hW2_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarW2 hS hw1 w2_init) (cylH4 v_lo v_hi) :=
    (((hp2_01_8.of_le hle8).add (hcd_p hq3_4)).neg.div
      (contDiffOn_const.mul (hΩ_4.pow 2)) h4Ω_ne).sub
      ((contDiffOn_const (c := (2 : ℝ))).mul (hW1_4.pow 2))
  have hJ_cd : JetDataContDiffOn4 (r + 4) v_lo v_hi J :=
    ⟨hΩ_4, hg22_4, hg23_4, hg33_4, hb12_4, hb13_4,
     hp1_deg1_4 2 2, hp1_deg1_4 2 3, hp1_deg1_4 3 3,
     hW1_4, hb22_8.of_le hle8, hb23_8.of_le hle8,
     hh22_8.of_le hle8, hh23_8.of_le hle8, hh33_8.of_le hle8,
     hW2_4, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩
  have hJ_proj : JetDataProjInvOn4 (cylH4 v_lo v_hi) J := by
    intro u _
    dsimp [J, doubleNullCubicCollarJet4]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · simp
    · simp [collarG22]
    · simp [collarG23]
    · simp [collarG33]
    · simp [collarB12, collarG23, collarG33, collarDelta0, collarG22]
    · simp [collarB13, collarG23, collarG33, collarDelta0, collarG22]
    · simp [collarK22]
    · simp [collarK23]
    · simp [collarK33]
    · simp [collarW1]
    · simp [collarB22, collarK22, collarK23, collarK33, collarB12, collarB13,
        collarG22, collarG23, collarG33, collarDelta0]
    · simp [collarB23, collarK22, collarK23, collarK33, collarB12, collarB13,
        collarG22, collarG23, collarG33, collarDelta0]
    · simp [collarH22]
    · simp [collarH23]
    · simp [collarH33]
    · simp [collarW2, collarW1]
  exact ⟨hΦ_4, hJ_cd, hJ_proj⟩

/-- Exact initial-slice values of `w1`, `w2` at `v = v₀` AND zero-derivative algebraic `w1_init`
decomposition `h_{AB} = h_{AB, zero} + 2 w1_init k_{AB}` along `{u = 0}`! -/
theorem doubleNullCubicCollarJet4_at_v0 {r : ℕ} {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init w2_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (hw2 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) w2_init (cylH4 v_lo v_hi)) :
    let J := doubleNullCubicCollarJet4 hS hw1 w2_init
    let J₀ := doubleNullCubicCollarJet4 (r := r) hS (w1_init := fun _ => 0) contDiffOn_const (fun _ => 0)
    (∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → p 1 = v₀ →
      J.w1 p = w1_init p ∧ J.w2 p = w2_init p) ∧
    (∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 →
      J.h22 p = J₀.h22 p + 2 * w1_init (collarInitSlice4 v₀ p) * J₀.k22 p ∧
      J.h23 p = J₀.h23 p + 2 * w1_init (collarInitSlice4 v₀ p) * J₀.k23 p ∧
      J.h33 p = J₀.h33 p + 2 * w1_init (collarInitSlice4 v₀ p) * J₀.k33 p) := by
  intro J J₀
  have hopen := isOpen_cylH4 v_lo v_hi
  have hdeg1_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → collarPhiDeg1 v₀ κ g_K Φ₀ p = Φ₀ p :=
    fun p _ hp0 => by simp [collarPhiDeg1, hp0, projH4_eq_self hp0]
  constructor
  · intro p hp hp0 hp1
    have hpp : projH4 p = p := projH4_eq_self hp0
    have his : collarInitSlice4 v₀ p = p := collarInitSlice4_eq_self hp0 hp1
    have hΩ_ne : collarOmega0 v₀ κ p ≠ 0 := (collarOmega0_pos v₀ κ p).ne'
    have h4Ω_ne : 4 * (collarOmega0 v₀ κ p) ^ 2 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
    -- `J.w1 p = w1_init p`:
    have hp1_01_cd := contDiffOn_pderiv0_pullback_projH4 1 hS.isOpen_UK hS.gK_cd hS.Φ₀_maps
      (contDiffOn_collarBase2 hS 3).1 hdeg1_H 0 1
    have hq2z_p : collarQ2Zero hS p =
        -pderiv4 0 (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w 0 1) p := by
      have hspec := (solveConstKappaVODE_spec hS.v₀_mem κ
        (contDiffOn_collarBase2 hS 1).2.2.2 hp1_01_cd.neg).2.2.1 p hp hp0 hp1
      simpa [collarQ2Zero, hpp] using hspec
    have hw1_val : J.w1 p = w1_init p := by
      change collarW1 hS w1_init p = w1_init p
      dsimp only [collarW1]
      rw [hpp]
      dsimp only [collarQ2]
      rw [hpp, hq2z_p, his]
      field_simp [h4Ω_ne]; ring
    -- `J.w2 p = w2_init p`:
    obtain ⟨_, _, hdeg2_11, _, _, _, _, _, _, _, hF3_4⟩ := contDiffOn_collarStep3 hS hw1
    have hdeg2_H : ∀ q ∈ cylH4 v_lo v_hi, q 0 = 0 → collarPhiDeg2 hS w1_init q = Φ₀ q :=
      fun q hq hq0 => by simp [collarPhiDeg2, hdeg1_H q hq hq0, hq0]
    have hp2_01_8 := contDiffOn_pderiv0_two_pullback_projH4 (r + 8) hS.isOpen_UK hS.gK_cd
      hS.Φ₀_maps (hdeg2_11.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))))
      hdeg2_H 0 1
    have hcd_p : ∀ {m : ℕ} {g : Vec4 → ℝ},
        ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) g (cylH4 v_lo v_hi) →
        ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (fun z => g (projH4 z)) (cylH4 v_lo v_hi) := fun hg =>
      hg.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz
    have hle8 : (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
    have hle11 : (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
    have hw1_sl := hcd_p ((hw1.of_le hle11).comp (contDiff_collarInitSlice4 v₀).contDiffOn
      (mapsTo_collarInitSlice4 hS.v₀_mem))
    have hw2_sl := hcd_p (hw2.comp (contDiff_collarInitSlice4 v₀).contDiffOn
      (mapsTo_collarInitSlice4 hS.v₀_mem))
    have hΩ_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fun u => collarOmega0 v₀ κ (projH4 u)) (cylH4 v_lo v_hi) :=
      hcd_p (contDiff_collarOmega0 v₀ κ).contDiffOn
    have hq3_init_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
        (collarQ3Init hS w1_init w2_init) (cylH4 v_lo v_hi) :=
      (((contDiffOn_const (c := (-4 : ℝ))).mul (hΩ_4.pow 2)).mul
        (((contDiffOn_const (c := (2 : ℝ))).mul (hw1_sl.pow 2)).add hw2_sl)).sub
        (hp2_01_8.of_le hle8)
    have hq3_p : collarQ3 hS hw1 w2_init p = collarQ3Init hS w1_init w2_init p :=
      (solveConstKappaVODE_spec hS.v₀_mem κ hF3_4 hq3_init_4).2.2.1 p hp hp0 hp1
    have hw2_val : J.w2 p = w2_init p := by
      have hw1_eq' : collarW1 hS w1_init p = w1_init p := hw1_val
      change collarW2 hS hw1 w2_init p = w2_init p
      dsimp only [collarW2]
      rw [hpp, hq3_p, hw1_eq']
      dsimp only [collarQ3Init]
      rw [hpp, his]
      field_simp [h4Ω_ne]; ring
    exact ⟨hw1_val, hw2_val⟩
  · -- Zero-derivative algebraic `w1_init` shift of `(h22, h23, h33)` along `{p 0 = 0}`:
    intro p hp hp0
    have hpp : projH4 p = p := projH4_eq_self hp0
    let Ω₀ := collarOmega0 v₀ κ
    let Φ₁ := nullSlicePhi1 g_K Φ₀ Ω₀
    let f_w1 : Vec4 → ℝ := fun u => 2 * w1_init (collarInitSlice4 v₀ u)
    let W_sh : Vec4 → Vec4 := fun u => (f_w1 u) • Φ₁ u
    let Ψ₁ := collarPhiDeg2 hS (fun _ => 0)
    let Ψ₂ := collarPhiDeg2 hS w1_init
    have hΨ₂_eq : Ψ₂ = fun w => Ψ₁ w + ((1 / 2 : ℝ) * (w 0) ^ 2) • W_sh (projH4 w) := by
      ext w α
      dsimp only [Ψ₂, Ψ₁, collarPhiDeg2, collarPhi2, collarQ2, W_sh, f_w1, Φ₁, Ω₀]
      simp only [projH4_idem, collarInitSlice4_projH4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hΩw : collarOmega0 v₀ κ (projH4 w) ≠ 0 := (collarOmega0_pos v₀ κ _).ne'
      have h2Ω : 2 * (collarOmega0 v₀ κ (projH4 w)) ^ 2 ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩw)
      field_simp [hΩw, h2Ω]; ring
    have h3_le11 : (3 : WithTop ℕ∞) ≤ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
      change (((3 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ _
      exact WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
    have hΨ₁_cd3 : ContDiffOn ℝ 3 Ψ₁ (cylH4 v_lo v_hi) :=
      (contDiffOn_collarStep3 (r := 0) hS contDiffOn_const).2.2.1.of_le (by norm_num)
    have hΨ₂_cd3 : ContDiffOn ℝ 3 Ψ₂ (cylH4 v_lo v_hi) :=
      (contDiffOn_collarStep3 hS hw1).2.2.1.of_le h3_le11
    have hΦ₁_cd3 : ContDiffOn ℝ 3 Φ₁ (cylH4 v_lo v_hi) :=
      contDiffOn_nullSlicePhi1 3 (hS.gK_cd 3) hS.Φ₀_proj (hS.Φ₀_cd 4) hS.Φ₀_maps
        (contDiff_collarOmega0 v₀ κ).contDiffOn
        (fun u _ => (collarOmega0_pos v₀ κ u).ne')
        (fun u hu => (hS.det0_pos u hu).ne')
        (fun u hu => (hS.cr_pos u hu).ne')
    have hf_cd3 : ContDiffOn ℝ 3 f_w1 (cylH4 v_lo v_hi) :=
      contDiffOn_const.mul
        ((hw1.of_le h3_le11).comp
          (contDiff_collarInitSlice4 v₀).contDiffOn (mapsTo_collarInitSlice4 hS.v₀_mem))
    have hW_cd3 : ContDiffOn ℝ 3 W_sh (cylH4 v_lo v_hi) := hf_cd3.smul hΦ₁_cd3
    let S := {w ∈ cylH4 v_lo v_hi | Ψ₁ w ∈ U_K} ∩ {w ∈ cylH4 v_lo v_hi | Ψ₂ w ∈ U_K}
    have hS_open : IsOpen S :=
      (isOpen_inter_preimage_of_continuousOn hopen hS.isOpen_UK hΨ₁_cd3.continuousOn).inter
        (isOpen_inter_preimage_of_continuousOn hopen hS.isOpen_UK hΨ₂_cd3.continuousOn)
    have hΨ₁_p : Ψ₁ p = Φ₀ p := by simp [Ψ₁, collarPhiDeg2, collarPhiDeg1, hp0, hpp]
    have hΨ₂_p : Ψ₂ p = Φ₀ p := by simp [Ψ₂, collarPhiDeg2, collarPhiDeg1, hp0, hpp]
    have hp_S : p ∈ S := ⟨⟨hp, hΨ₁_p ▸ hS.Φ₀_maps hp⟩, ⟨hp, hΨ₂_p ▸ hS.Φ₀_maps hp⟩⟩
    -- First derivatives of `collarPhiDeg1` and `Ψ₁` at `p`:
    obtain ⟨hp_deg1_0, hp_deg1_j, _, _⟩ := pullback_deg1_on_H (v₀ := v₀) (κ := κ)
      hS.isOpen_UK (fun α β => hS.gK_cd 2 α β) hS.gK_symm hS.gK_det hS.Φ₀_proj
      (hS.Φ₀_cd 3) hS.Φ₀_maps hS.null_11 hS.null_12 hS.null_13
      (fun u hu => (hS.det0_pos u hu).ne') (fun u hu => (hS.cr_pos u hu).ne') hS.covAccel hp hp0
    let S₁ := {w ∈ cylH4 v_lo v_hi | collarPhiDeg1 v₀ κ g_K Φ₀ w ∈ U_K} ∩
      {w ∈ cylH4 v_lo v_hi | Ψ₁ w ∈ U_K}
    have hS₁_open : IsOpen S₁ :=
      (isOpen_inter_preimage_of_continuousOn hopen hS.isOpen_UK
        (contDiffOn_collarBase2 hS 1).1.continuousOn).inter
        (isOpen_inter_preimage_of_continuousOn hopen hS.isOpen_UK hΨ₁_cd3.continuousOn)
    have hp_S₁ : p ∈ S₁ :=
      ⟨⟨hp, (hdeg1_H p hp hp0) ▸ hS.Φ₀_maps hp⟩, ⟨hp, hΨ₁_p ▸ hS.Φ₀_maps hp⟩⟩
    obtain ⟨_, hpΨ₁_0, hpΨ₁_j, _, _, _, _, _⟩ :=
      pullback_add_half_u_sq hS₁_open (fun _ hw => hw.1.1) hS.isOpen_UK hS.convex_UK
        (fun α β => hS.gK_cd 2 α β) hS.gK_symm
        ((contDiffOn_collarBase2 hS 3).1.mono fun _ hw => hw.1.1)
        ((contDiffOn_collarStep3 (r := 0) hS contDiffOn_const).2.1.of_le (by norm_num))
        (fun _ hw => hw.1.2) (fun _ hw => hw.2.2) hp_S₁ hp0
        (hdeg1_H p hp hp0) hp_deg1_0 hp_deg1_j
    have htab := pullback_add_half_u_sq hS_open (fun _ hw => hw.1.1) hS.isOpen_UK hS.convex_UK
      (fun α β => hS.gK_cd 2 α β) hS.gK_symm
      (hΨ₁_cd3.mono fun _ hw => hw.1.1) hW_cd3
      (fun _ hw => hw.1.2) (fun w hw => by rw [← hΨ₂_eq]; exact hw.2.2)
      hp_S hp0 hΨ₁_p hpΨ₁_0 hpΨ₁_j
    have hh2_tab := htab.2.2.2.2.2.2.2
    rw [← hΨ₂_eq] at hh2_tab
    -- Prove that for any `i, j ∈ {2, 3}`, the perturbation equals `f_w1 p * collarK_{ij} p`:
    obtain ⟨_, _, hΦ02, hΦ03⟩ := nullSlicePhi1_pairings
      (by rw [hpp]; exact hS.gK_symm _ (hS.Φ₀_maps hp))
      (collarOmega0_pos v₀ κ _).ne'
      (hS.null_11 p hp) (hS.null_12 p hp) (hS.null_13 p hp)
      (hS.det0_pos p hp).ne' (hS.cr_pos p hp).ne'
    have hsym_p : (g_K (Φ₀ (projH4 p))).IsSymm := by
      rw [hpp]; exact hS.gK_symm _ (hS.Φ₀_maps hp)
    have hΦ_orth : ∀ k : Fin 4, (k = 2 ∨ k = 3) →
        slicePair4 g_K Φ₀ p (Φ₁ p) (sliceTangentVec4 Φ₀ k p) = 0 ∧
        slicePair4 g_K Φ₀ p (sliceTangentVec4 Φ₀ k p) (Φ₁ p) = 0 := by
      intro k hk
      rcases hk with rfl | rfl
      · exact ⟨hΦ02, (slicePair4_symm hsym_p _ _).trans hΦ02⟩
      · exact ⟨hΦ03, (slicePair4_symm hsym_p _ _).trans hΦ03⟩
    have hdf_at : DifferentiableAt ℝ f_w1 p :=
      ((hf_cd3.of_le (by norm_num)).contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero
    have hdΦ₁_at : ∀ α : Fin 4, DifferentiableAt ℝ (fun u => Φ₁ u α) p := fun α =>
      (((coordCLM4 α).contDiff.comp_contDiffOn (hΦ₁_cd3.of_le (by norm_num))).contDiffAt
        (hopen.mem_nhds hp)).differentiableAt one_ne_zero
    have hpW : ∀ (k : Fin 4) (α : Fin 4),
        pderiv4 k (fun u => W_sh u α) p =
          pderiv4 k f_w1 p * Φ₁ p α + f_w1 p * pderiv4 k (fun u => Φ₁ u α) p := fun k α =>
      pderiv4_mul (f₁ := f_w1) (f₂ := fun u => Φ₁ u α) hdf_at (hdΦ₁_at α) k
    -- Also evaluate `pderiv4 0 (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w i j) p`:
    have hk_eval : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
        pderiv4 0 (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w i j) p =
          (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * Φ₁ p μ *
              sliceTangentVec4 Φ₀ i p α * sliceTangentVec4 Φ₀ j p β) +
          (∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ p) α β *
              (pderiv4 i (fun u => Φ₁ u α) p * sliceTangentVec4 Φ₀ j p β +
               sliceTangentVec4 Φ₀ i p α * pderiv4 j (fun u => Φ₁ u β) p)) := by
      intro i j hi hj
      let Φ_d1 := collarPhiDeg1 v₀ κ g_K Φ₀
      have hΦd1_p : Φ_d1 p = Φ₀ p := hdeg1_H p hp hp0
      have hΦd1_cd2 : ContDiffOn ℝ 2 Φ_d1 (cylH4 v_lo v_hi) := (contDiffOn_collarBase2 hS 2).1
      have hd_Φd1 : DifferentiableAt ℝ Φ_d1 p :=
        ((hΦd1_cd2.of_le (by norm_num)).contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero
      have hp_d1_k : ∀ w ∈ cylH4 v_lo v_hi, ∀ k : Fin 4, k ≠ 0 → ∀ α : Fin 4,
          pderiv4 k (fun z => Φ_d1 z α) w =
            sliceTangentVec4 Φ₀ k (projH4 w) α +
              (w 0) * pderiv4 k (fun u => Φ₁ u α) (projH4 w) := by
        intro w hw k hk α
        have hd0_α : DifferentiableAt ℝ (fun u => Φ₀ u α) (projH4 w) :=
          (((coordCLM4 α).contDiff.comp_contDiffOn (hS.Φ₀_cd 1)).contDiffAt
            (hopen.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt one_ne_zero
        have hd1_α : DifferentiableAt ℝ (fun u => Φ₁ u α) (projH4 w) :=
          (((coordCLM4 α).contDiff.comp_contDiffOn (hΦ₁_cd3.of_le (by norm_num))).contDiffAt
            (hopen.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt one_ne_zero
        have hterm_u : (fun z : Vec4 => (z 0) * Φ₁ (projH4 z) α) =
            fun z => (1 * (z 0) ^ 1) * Φ₁ (projH4 z) α := by ext z; ring
        change pderiv4 k (fun z => Φ₀ (projH4 z) α + (z 0) * Φ₁ (projH4 z) α) w = _
        rw [pderiv4_add (f₁ := fun z => Φ₀ (projH4 z) α)
            (f₂ := fun z => (z 0) * Φ₁ (projH4 z) α)
            (hd0_α.comp w projH4CLM.differentiableAt)
            ((differentiableAt_coord4 0 w).mul (hd1_α.comp w projH4CLM.differentiableAt)) k,
          pderiv4_comp_projH4_ne_zero hd0_α hk, hterm_u,
          (pderiv4_u_pow_mul_projH4 (c := 1) (m := 1) le_rfl
            (hΦ₁_cd3.of_le (by norm_num)) hw α).2 k hk]
        simp [sliceTangentVec4]
      have hev_ij : (fun w => pullbackSym2_4 Φ_d1 g_K w i j) =ᶠ[𝓝 p]
          fun w => ∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ_d1 w) α β *
              (sliceTangentVec4 Φ₀ i (projH4 w) α +
                (w 0) * pderiv4 i (fun u => Φ₁ u α) (projH4 w)) *
              (sliceTangentVec4 Φ₀ j (projH4 w) β +
                (w 0) * pderiv4 j (fun u => Φ₁ u β) (projH4 w)) := by
        filter_upwards [hopen.mem_nhds hp] with w hw
        rw [pullbackSym2_4_apply]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [hp_d1_k w hw i hi α, hp_d1_k w hw j hj β]
      rw [pderiv4_eq_of_eventuallyEq hev_ij 0]
      have hd_g : ∀ α β : Fin 4, DifferentiableAt ℝ (fun w => g_K (Φ_d1 w) α β) p := fun α β =>
        ((hS.gK_cd 1 α β).contDiffAt
          (hS.isOpen_UK.mem_nhds (by rw [hΦd1_p]; exact hS.Φ₀_maps hp))).differentiableAt
          one_ne_zero |>.comp p hd_Φd1
      have hp_g : ∀ α β : Fin 4,
          pderiv4 0 (fun w => g_K (Φ_d1 w) α β) p =
            ∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * Φ₁ p μ := fun α β => by
        have hd_gK : DifferentiableAt ℝ (fun z => g_K z α β) (Φ_d1 p) :=
          ((hS.gK_cd 1 α β).contDiffAt
            (hS.isOpen_UK.mem_nhds (by rw [hΦd1_p]; exact hS.Φ₀_maps hp))).differentiableAt
            one_ne_zero
        rw [pderiv4_comp_vec4 hd_gK hd_Φd1 0, hΦd1_p]
        refine Finset.sum_congr rfl fun μ _ => by
          dsimp only [jacobianMat4]
          have hμ : pderiv4 0 (fun z => Φ_d1 z μ) p = Φ₁ p μ := hp_deg1_0 μ
          rw [hμ, mul_comm]
      let Bi : Fin 4 → Vec4 → ℝ := fun α w =>
        sliceTangentVec4 Φ₀ i (projH4 w) α + (w 0) * pderiv4 i (fun u => Φ₁ u α) (projH4 w)
      let Bj : Fin 4 → Vec4 → ℝ := fun β w =>
        sliceTangentVec4 Φ₀ j (projH4 w) β + (w 0) * pderiv4 j (fun u => Φ₁ u β) (projH4 w)
      have hd_Bk : ∀ (k : Fin 4) (α : Fin 4),
          DifferentiableAt ℝ
            (fun w => sliceTangentVec4 Φ₀ k (projH4 w) α +
              (w 0) * pderiv4 k (fun u => Φ₁ u α) (projH4 w)) p ∧
          pderiv4 0 (fun w => sliceTangentVec4 Φ₀ k (projH4 w) α +
              (w 0) * pderiv4 k (fun u => Φ₁ u α) (projH4 w)) p =
            pderiv4 k (fun u => Φ₁ u α) p := fun k α => by
        have hV_cd1 := contDiffOn_sliceTangentVec4 (hS.Φ₀_cd 2) k
        have h1 : DifferentiableAt ℝ (fun w => sliceTangentVec4 Φ₀ k (projH4 w) α) p :=
          (((coordCLM4 α).contDiff.comp_contDiffOn hV_cd1).contDiffAt
            (hopen.mem_nhds (by rw [hpp]; exact hp))).differentiableAt one_ne_zero |>.comp
            p projH4CLM.differentiableAt
        have hΦ₁α_cd2 : ContDiffOn ℝ (((1 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) (fun x => Φ₁ x α)
            (cylH4 v_lo v_hi) :=
          (coordCLM4 α).contDiff.comp_contDiffOn (hΦ₁_cd3.of_le (by norm_num))
        have hpΦ₁_cd1 := contDiffOn_pderiv4_of_open 1 k hopen hΦ₁α_cd2
        have h2 : DifferentiableAt ℝ (fun w => pderiv4 k (fun u => Φ₁ u α) (projH4 w)) p :=
          ((hpΦ₁_cd1.contDiffAt (hopen.mem_nhds (by rw [hpp]; exact hp))).differentiableAt
            one_ne_zero).comp p projH4CLM.differentiableAt
        refine ⟨h1.add ((differentiableAt_coord4 0 p).mul h2), ?_⟩
        rw [pderiv4_add (f₁ := fun w => sliceTangentVec4 Φ₀ k (projH4 w) α)
            (f₂ := fun w => (w 0) * pderiv4 k (fun u => Φ₁ u α) (projH4 w))
            h1 ((differentiableAt_coord4 0 p).mul h2) 0,
          pderiv4_comp_projH4_zero (fun u => sliceTangentVec4 Φ₀ k u α) p, zero_add,
          pderiv4_mul (f₁ := fun w : Vec4 => w 0)
            (f₂ := fun w => pderiv4 k (fun u => Φ₁ u α) (projH4 w))
            (differentiableAt_coord4 0 p) h2 0,
          pderiv4_comp_projH4_zero (fun u => pderiv4 k (fun x => Φ₁ x α) u) p,
          pderiv4_coord 0 0 p]
        simp [hp0, hpp]
      change pderiv4 0 (fun w => ∑ α : Fin 4, ∑ β : Fin 4,
          g_K (Φ_d1 w) α β * Bi α w * Bj β w) p = _
      rw [pderiv4_sum Finset.univ
        (f := fun α w => ∑ β : Fin 4, g_K (Φ_d1 w) α β * Bi α w * Bj β w)
        (fun α _ => DifferentiableAt.fun_sum fun β _ =>
          (((hd_g α β).mul (hd_Bk i α).1).mul (hd_Bk j β).1)) 0]
      have heach : ∀ α : Fin 4,
          pderiv4 0 (fun w => ∑ β : Fin 4, g_K (Φ_d1 w) α β * Bi α w * Bj β w) p =
            ∑ β : Fin 4,
              ((∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * Φ₁ p μ) *
                sliceTangentVec4 Φ₀ i p α * sliceTangentVec4 Φ₀ j p β +
               g_K (Φ₀ p) α β *
                (pderiv4 i (fun u => Φ₁ u α) p * sliceTangentVec4 Φ₀ j p β +
                 sliceTangentVec4 Φ₀ i p α * pderiv4 j (fun u => Φ₁ u β) p)) := by
        intro α
        rw [pderiv4_sum Finset.univ
          (f := fun β w => g_K (Φ_d1 w) α β * Bi α w * Bj β w)
          (fun β _ => (((hd_g α β).mul (hd_Bk i α).1).mul (hd_Bk j β).1)) 0]
        refine Finset.sum_congr rfl fun β _ => ?_
        have hBi_p : Bi α p = sliceTangentVec4 Φ₀ i p α := by simp [Bi, hp0, hpp]
        have hBj_p : Bj β p = sliceTangentVec4 Φ₀ j p β := by simp [Bj, hp0, hpp]
        rw [pderiv4_mul (f₁ := fun w => g_K (Φ_d1 w) α β * Bi α w) (f₂ := Bj β)
            ((hd_g α β).mul (hd_Bk i α).1) (hd_Bk j β).1 0,
          pderiv4_mul (f₁ := fun w => g_K (Φ_d1 w) α β) (f₂ := Bi α)
            (hd_g α β) (hd_Bk i α).1 0,
          hp_g α β, (hd_Bk i α).2, (hd_Bk j β).2, hBi_p, hBj_p, hΦd1_p]
        ring
      simp_rw [heach]
      simp only [Finset.sum_add_distrib]
      congr 1
      simp only [Finset.sum_mul]
      trans ∑ α : Fin 4, ∑ μ : Fin 4, ∑ β : Fin 4,
          pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * Φ₁ p μ *
            sliceTangentVec4 Φ₀ i p α * sliceTangentVec4 Φ₀ j p β
      · refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
      · exact Finset.sum_comm
    -- Combine `hh2_tab`, `hpW`, `hΦ_orth`, and `hk_eval` for any `i, j ∈ {2, 3}`:
    have hshift_ij : ∀ i j : Fin 4, (i = 2 ∨ i = 3) → (j = 2 ∨ j = 3) →
        pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Ψ₂ g_K w i j)) p =
          pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Ψ₁ g_K w i j)) p +
            f_w1 p * pderiv4 0
              (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w i j) p := by
      intro i j hi hj
      have hi0 : i ≠ 0 := by rcases hi with rfl | rfl <;> decide
      have hj0 : j ≠ 0 := by rcases hj with rfl | rfl <;> decide
      rw [hh2_tab i j hi0 hj0, hk_eval i j hi0 hj0]
      congr 1
      have hterm1 :
          (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * W_sh p μ *
              sliceTangentVec4 Φ₀ i p α * sliceTangentVec4 Φ₀ j p β) =
          f_w1 p * (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * Φ₁ p μ *
              sliceTangentVec4 Φ₀ i p α * sliceTangentVec4 Φ₀ j p β) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by dsimp [W_sh]; ring
      have hterm2 :
          (∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ p) α β *
              (pderiv4 i (fun u => W_sh u α) p * sliceTangentVec4 Φ₀ j p β +
               sliceTangentVec4 Φ₀ i p α * pderiv4 j (fun u => W_sh u β) p)) =
          pderiv4 i f_w1 p * slicePair4 g_K Φ₀ p (Φ₁ p) (sliceTangentVec4 Φ₀ j p) +
          pderiv4 j f_w1 p * slicePair4 g_K Φ₀ p (sliceTangentVec4 Φ₀ i p) (Φ₁ p) +
          f_w1 p * (∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ p) α β *
              (pderiv4 i (fun u => Φ₁ u α) p * sliceTangentVec4 Φ₀ j p β +
               sliceTangentVec4 Φ₀ i p α * pderiv4 j (fun u => Φ₁ u β) p)) := by
        simp_rw [hpW i, hpW j]
        unfold slicePair4 bilinForm4
        rw [hpp, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        simp only [ ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun β _ => by ring
      rw [hterm1, hterm2, (hΦ_orth j hj).1, (hΦ_orth i hi).2]
      ring
    refine ⟨?_, ?_, ?_⟩
    · simpa [J, J₀, doubleNullCubicCollarJet4, collarH22, collarK22, Ψ₁, Ψ₂, f_w1, hpp] using
        hshift_ij 2 2 (Or.inl rfl) (Or.inl rfl)
    · simpa [J, J₀, doubleNullCubicCollarJet4, collarH23, collarK23, Ψ₁, Ψ₂, f_w1, hpp] using
        hshift_ij 2 3 (Or.inl rfl) (Or.inr rfl)
    · simpa [J, J₀, doubleNullCubicCollarJet4, collarH33, collarK33, Ψ₁, Ψ₂, f_w1, hpp] using
        hshift_ij 3 3 (Or.inr rfl) (Or.inr rfl)

/-- Pointwise cubic osculation theorem along `{p 0 = 0}`:
at every `p ∈ cylH4 v_lo v_hi` with `p 0 = 0`, `Φ = doubleNullCubicCollarPhi4 hS hw1 w2_init`
agrees with `Φ₀` and its null frame `(Φ₁, V₁, V₂, V₃)` to first order, has positive Jacobian
determinant, and `h_target = pullbackSym2_4 Φ g_K` agrees with `M = jetDoubleNullMetric4 J_end`
through `0, 1, 2` transverse `u`-derivatives of all 16 components PLUS the `3`rd `u`-derivative of
component `(1, 1)`. -/
theorem doubleNullCubicCollar_osculation_at {r : ℕ} {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init w2_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (hw2 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) w2_init (cylH4 v_lo v_hi))
    {p : Vec4} (hp : p ∈ cylH4 v_lo v_hi) (hp0 : p 0 = 0) :
    let Φ := doubleNullCubicCollarPhi4 hS hw1 w2_init
    let J := doubleNullCubicCollarJet4 hS hw1 w2_init
    let h_t := pullbackSym2_4 Φ g_K
    let M := jetDoubleNullMetric4 J
    Φ p = Φ₀ p ∧
    (∀ α : Fin 4, pderiv4 0 (fun w => Φ w α) p =
      nullSlicePhi1 g_K Φ₀ (collarOmega0 v₀ κ) p α) ∧
    (∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Φ w α) p = sliceTangentVec4 Φ₀ j p α) ∧
    0 < (jacobianMat4 Φ p).det ∧
    (∀ i j : Fin 4, h_t p i j = M p i j) ∧
    (∀ i j : Fin 4, pderiv4 0 (fun w => h_t w i j) p = pderiv4 0 (fun w => M w i j) p) ∧
    (∀ i j : Fin 4,
      pderiv4 0 (pderiv4 0 (fun w => h_t w i j)) p =
        pderiv4 0 (pderiv4 0 (fun w => M w i j)) p) ∧
    pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => h_t w 1 1))) p =
      pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => M w 1 1))) p := by
  intro Φ J h_t0 M0
  dsimp only [h_t0, M0]
  clear h_t0 M0
  let h_t : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := pullbackSym2_4 Φ g_K
  let M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := jetDoubleNullMetric4 J
  change Φ p = Φ₀ p ∧
    (∀ α : Fin 4, pderiv4 0 (fun w => Φ w α) p =
      nullSlicePhi1 g_K Φ₀ (collarOmega0 v₀ κ) p α) ∧
    (∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Φ w α) p = sliceTangentVec4 Φ₀ j p α) ∧
    0 < (jacobianMat4 Φ p).det ∧
    (∀ i j : Fin 4, h_t p i j = M p i j) ∧
    (∀ i j : Fin 4, pderiv4 0 (fun w => h_t w i j) p = pderiv4 0 (fun w => M w i j) p) ∧
    (∀ i j : Fin 4,
      pderiv4 0 (pderiv4 0 (fun w => h_t w i j)) p =
        pderiv4 0 (pderiv4 0 (fun w => M w i j)) p) ∧
    pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => h_t w 1 1))) p =
      pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => M w 1 1))) p
  have hopen := isOpen_cylH4 v_lo v_hi
  have hpp : projH4 p = p := projH4_eq_self hp0
  let Ω₀ := collarOmega0 v₀ κ
  let Φ₁ := nullSlicePhi1 g_K Φ₀ Ω₀
  let Φ_d1 := collarPhiDeg1 v₀ κ g_K Φ₀
  let Φ_b2 := collarPhiBase2 v₀ κ g_K Φ₀
  let Φ_d2 := collarPhiDeg2 hS w1_init
  let Φ_b3 := collarPhiBase3 hS w1_init
  obtain ⟨hΦ_cd_r4, hJ_cd_r4, _⟩ := contDiffOn_doubleNullCubicCollar4 hS hw1 hw2
  have h4_le_r4 : (4 : WithTop ℕ∞) ≤ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    change (((4 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ _
    exact WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  have h4_le_r8 : (4 : WithTop ℕ∞) ≤ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    change (((4 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ _
    exact WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  have h4_le_r11 : (4 : WithTop ℕ∞) ≤ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    change (((4 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ _
    exact WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  have hΦ_cd4 : ContDiffOn ℝ 4 Φ (cylH4 v_lo v_hi) := hΦ_cd_r4.of_le h4_le_r4
  have hJ_cd3 : JetDataContDiffOn4 3 v_lo v_hi J := hJ_cd_r4.of_le (by omega)
  obtain ⟨hd1_cd4, h2orth_cd4, hb2_cd4, _⟩ := contDiffOn_collarBase2 hS 4
  obtain ⟨hq2_11, hΦ2_11, hd2_11, _, _, _, _, _, h3orth_8, hb3_8, hF3_4⟩ :=
    contDiffOn_collarStep3 hS hw1
  have hd2_cd4 : ContDiffOn ℝ 4 Φ_d2 (cylH4 v_lo v_hi) := hd2_11.of_le h4_le_r11
  have hb3_cd4 : ContDiffOn ℝ 4 Φ_b3 (cylH4 v_lo v_hi) := hb3_8.of_le h4_le_r8
  have h3orth_cd4 : ContDiffOn ℝ 4 (collarPhi3Orth hS w1_init) (cylH4 v_lo v_hi) :=
    h3orth_8.of_le h4_le_r8
  -- Common open neighborhood `S` around `p` where all 5 stage maps land in `U_K`:
  let S := (((({w ∈ cylH4 v_lo v_hi | Φ_d1 w ∈ U_K} ∩
      {w ∈ cylH4 v_lo v_hi | Φ_b2 w ∈ U_K}) ∩
      {w ∈ cylH4 v_lo v_hi | Φ_d2 w ∈ U_K}) ∩
      {w ∈ cylH4 v_lo v_hi | Φ_b3 w ∈ U_K}) ∩
      {w ∈ cylH4 v_lo v_hi | Φ w ∈ U_K})
  have hS_open : IsOpen S :=
    ((((isOpen_inter_preimage_of_continuousOn hopen hS.isOpen_UK hd1_cd4.continuousOn).inter
       (isOpen_inter_preimage_of_continuousOn hopen hS.isOpen_UK hb2_cd4.continuousOn)).inter
       (isOpen_inter_preimage_of_continuousOn hopen hS.isOpen_UK hd2_cd4.continuousOn)).inter
       (isOpen_inter_preimage_of_continuousOn hopen hS.isOpen_UK hb3_cd4.continuousOn)).inter
       (isOpen_inter_preimage_of_continuousOn hopen hS.isOpen_UK hΦ_cd4.continuousOn)
  have hS_sub : S ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1.1.1.1
  have hd1_p : Φ_d1 p = Φ₀ p := by simp [Φ_d1, collarPhiDeg1, hp0, hpp]
  have hb2_p : Φ_b2 p = Φ₀ p := by
    dsimp only [Φ_b2, collarPhiBase2]; change Φ_d1 p + _ = _; simp [hd1_p, hp0]
  have hd2_p : Φ_d2 p = Φ₀ p := by
    dsimp only [Φ_d2, collarPhiDeg2]; change Φ_d1 p + _ = _; simp [hd1_p, hp0]
  have hb3_p : Φ_b3 p = Φ₀ p := by
    dsimp only [Φ_b3, collarPhiBase3]; change Φ_d2 p + _ = _; simp [hd2_p, hp0]
  have hΦ_p_eq : Φ p = Φ₀ p := by
    dsimp only [Φ, doubleNullCubicCollarPhi4]; change Φ_d2 p + _ = _; simp [hd2_p, hp0]
  have hΦ₀_p_mem : Φ₀ p ∈ U_K := hS.Φ₀_maps hp
  have hp_S : p ∈ S :=
    ⟨⟨⟨⟨⟨hp, hd1_p ▸ hΦ₀_p_mem⟩, ⟨hp, hb2_p ▸ hΦ₀_p_mem⟩⟩, ⟨hp, hd2_p ▸ hΦ₀_p_mem⟩⟩,
      ⟨hp, hb3_p ▸ hΦ₀_p_mem⟩⟩, ⟨hp, hΦ_p_eq ▸ hΦ₀_p_mem⟩⟩
  have hsym_p : (g_K (Φ₀ (projH4 p))).IsSymm := by
    rw [hpp]; exact hS.gK_symm _ hΦ₀_p_mem
  have hΩ_ne : ∀ u : Vec4, Ω₀ u ≠ 0 := fun u => (collarOmega0_pos v₀ κ u).ne'
  obtain ⟨hΦ00, hΦ01, hΦ02, hΦ03⟩ := nullSlicePhi1_pairings hsym_p (hΩ_ne _)
    (hS.null_11 p hp) (hS.null_12 p hp) (hS.null_13 p hp)
    (hS.det0_pos p hp).ne' (hS.cr_pos p hp).ne'
  -- Step 0: `Φ_d1` on `H`
  have htab0 :=
    pullback_deg1_on_H (v₀ := v₀) (κ := κ) hS.isOpen_UK (fun α β => hS.gK_cd 2 α β)
      hS.gK_symm hS.gK_det hS.Φ₀_proj (hS.Φ₀_cd 3) hS.Φ₀_maps
      hS.null_11 hS.null_12 hS.null_13
      (fun u hu => (hS.det0_pos u hu).ne') (fun u hu => (hS.cr_pos u hu).ne')
      hS.covAccel hp hp0
  dsimp only at htab0
  have hΦ_d1_def :
      (fun w : Vec4 =>
        Φ₀ (projH4 w) +
          w 0 • nullSlicePhi1 g_K Φ₀ (fun u => Real.exp (1 / 2 * κ * (u 1 - v₀))) (projH4 w)) =
        Φ_d1 := rfl
  rw [hΦ_d1_def] at htab0
  obtain ⟨hp_d1_0, hp_d1_j, hd1_val, hp1_d1_11⟩ := htab0
  -- Step 1: `Φ_d1 → Φ_b2` (`+ (1/2) u² • Φ2_orth ∘ projH4`)
  have htab1 :=
    pullback_add_half_u_sq hS_open hS_sub hS.isOpen_UK hS.convex_UK
      (fun α β => hS.gK_cd 2 α β) hS.gK_symm
      ((hd1_cd4.of_le (by norm_num)).mono hS_sub)
      (h2orth_cd4.of_le (by norm_num))
      (fun _ hw => hw.1.1.1.1.2) (fun _ hw => hw.1.1.1.2.2)
      hp_S hp0 hd1_p hp_d1_0 hp_d1_j
  dsimp only at htab1
  have hΦ_b2_def :
      (fun w => collarPhiDeg1 v₀ κ g_K Φ₀ w +
        ((1 / 2 : ℝ) * (w 0) ^ 2) • collarPhi2Orth v₀ κ g_K Φ₀ (projH4 w)) = Φ_b2 := rfl
  rw [hΦ_b2_def, show collarPhiDeg1 v₀ κ g_K Φ₀ = Φ_d1 from rfl] at htab1
  obtain ⟨_, hp_b2_0, hp_b2_j, hb2_eq_d1, hp1_b2_ij, hp1_b2_00, hp1_b2_0j, _⟩ := htab1
  obtain ⟨h2o_0, h2o_1, h2o_2, h2o_3⟩ :=
    gramSolve4_pairings hsym_p (hΩ_ne _)
      (hS.null_11 p hp) (hS.null_12 p hp) (hS.null_13 p hp)
      (hS.det0_pos p hp).ne' (hS.cr_pos p hp).ne'
      (-(1 / 2 : ℝ) * pderiv4 0 (fun w => pullbackSym2_4 Φ_d1 g_K w 0 0) p)
      0
      (-pderiv4 0 (fun w => pullbackSym2_4 Φ_d1 g_K w 0 2) p)
      (-pderiv4 0 (fun w => pullbackSym2_4 Φ_d1 g_K w 0 3) p)
  have h2orth_def : collarPhi2Orth v₀ κ g_K Φ₀ p =
      gramSolve4 g_K Φ₀ Ω₀ p
        (-(1 / 2 : ℝ) * pderiv4 0 (fun w => pullbackSym2_4 Φ_d1 g_K w 0 0) p)
        0
        (-pderiv4 0 (fun w => pullbackSym2_4 Φ_d1 g_K w 0 2) p)
        (-pderiv4 0 (fun w => pullbackSym2_4 Φ_d1 g_K w 0 3) p) := by
    simp [collarPhi2Orth, hpp, Φ_d1, Ω₀]
  -- Step 2: `Φ_b2 → Φ_d2` (`+ (1/2) u² • W₂ ∘ projH4`, where `W₂ u = (-q₂ u / (2 Ω₀ u²)) • Φ₁ u`)
  let W₂ : Vec4 → Vec4 := fun u =>
    (-collarQ2 hS w1_init u / (2 * (Ω₀ (projH4 u)) ^ 2)) • Φ₁ u
  have hΦ_d2_split : Φ_d2 = fun w => Φ_b2 w + ((1 / 2 : ℝ) * (w 0) ^ 2) • W₂ (projH4 w) := by
    ext w α
    dsimp only [Φ_d2, Φ_b2, collarPhiDeg2, collarPhiBase2, collarPhi2, W₂, Φ₁, Ω₀]
    simp only [projH4_idem, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hΦ₁_cd4 : ContDiffOn ℝ 4 Φ₁ (cylH4 v_lo v_hi) :=
    contDiffOn_nullSlicePhi1 4 (hS.gK_cd 4) hS.Φ₀_proj (hS.Φ₀_cd 5) hS.Φ₀_maps
      (contDiff_collarOmega0 v₀ κ).contDiffOn (fun u _ => hΩ_ne u)
      (fun u hu => (hS.det0_pos u hu).ne') (fun u hu => (hS.cr_pos u hu).ne')
  have hW₂_cd3 : ContDiffOn ℝ 3 W₂ (cylH4 v_lo v_hi) := by
    have hq2_3 : ContDiffOn ℝ 3 (collarQ2 hS w1_init) (cylH4 v_lo v_hi) :=
      hq2_11.of_le ((by norm_num : (3 : WithTop ℕ∞) ≤ 4).trans h4_le_r11)
    have hΩp_3 : ContDiffOn ℝ 3 (fun u => Ω₀ (projH4 u)) (cylH4 v_lo v_hi) :=
      (contDiff_collarOmega0 v₀ κ).contDiffOn.comp contDiff_projH4.contDiffOn
        fun _ hu => projH4_mem_cylH4.mpr hu
    exact (hq2_3.neg.div (contDiffOn_const.mul (hΩp_3.pow 2))
      (fun u _ => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hΩ_ne _)))).smul
      (hΦ₁_cd4.of_le (by norm_num))
  have htab2 := pullback_add_half_u_sq hS_open hS_sub hS.isOpen_UK hS.convex_UK
    (fun α β => hS.gK_cd 2 α β) hS.gK_symm
    ((hb2_cd4.of_le (by norm_num)).mono hS_sub) hW₂_cd3
    (fun _ hw => hw.1.1.1.2.2) (fun w hw => by rw [← hΦ_d2_split]; exact hw.1.1.2.2)
    hp_S hp0 hb2_p hp_b2_0 hp_b2_j
  dsimp only at htab2
  have hΦ_d2_split' :
      (fun w => collarPhiBase2 v₀ κ g_K Φ₀ w + ((1 / 2 : ℝ) * (w 0) ^ 2) • W₂ (projH4 w)) =
        Φ_d2 := hΦ_d2_split.symm
  rw [hΦ_d2_split', show collarPhiBase2 v₀ κ g_K Φ₀ = Φ_b2 from rfl] at htab2
  obtain ⟨_, hp_d2_0, hp_d2_j, hd2_eq_b2, hp1_d2_ij, hp1_d2_00, hp1_d2_0j, hp2_d2_ij⟩ := htab2
  have hΦ_d2_pt : ∀ w, Φ_b2 w + ((1 / 2 : ℝ) * (w 0) ^ 2) • W₂ (projH4 w) = Φ_d2 w :=
    fun w => (congr_fun hΦ_d2_split w).symm
  simp_rw [hΦ_d2_pt] at hp_d2_0 hp_d2_j
  have hW₂_pair :
      slicePair4 g_K Φ₀ p (W₂ p) (Φ₁ p) = 0 ∧
      slicePair4 g_K Φ₀ p (W₂ p) (sliceTangentVec4 Φ₀ 1 p) = collarQ2 hS w1_init p ∧
      slicePair4 g_K Φ₀ p (W₂ p) (sliceTangentVec4 Φ₀ 2 p) = 0 ∧
      slicePair4 g_K Φ₀ p (W₂ p) (sliceTangentVec4 Φ₀ 3 p) = 0 := by
    have hΩp : Ω₀ p ≠ 0 := hΩ_ne p
    have h2Ωp : 2 * (Ω₀ p) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩp)
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [W₂]; rw [slicePair4_smul_left, hΦ00, mul_zero]
    · dsimp [W₂]; rw [slicePair4_smul_left, hΦ01, hpp]; field_simp [hΩp, h2Ωp]
    · dsimp [W₂]; rw [slicePair4_smul_left, hΦ02, mul_zero]
    · dsimp [W₂]; rw [slicePair4_smul_left, hΦ03, mul_zero]
  -- Evaluate `∂₀² (h_d2)_{11}(p)` via `covAccel1_pairing_identity4` + `q₂` ODE:
  have hp2_d2_11 :
      pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w 1 1)) p =
        2 * (J.g22 p * (J.b12 p) ^ 2 + 2 * J.g23 p * J.b12 p * J.b13 p +
          J.g33 p * (J.b13 p) ^ 2) := by
    have h11_step := hp2_d2_ij 1 1 (by decide) (by decide)
    have hsym_Φp : (g_K (Φ₀ p)).IsSymm := hS.gK_symm _ hΦ₀_p_mem
    have hsw :
        (∑ α : Fin 4, ∑ β : Fin 4,
          g_K (Φ₀ p) α β *
            (pderiv4 1 (fun u => W₂ u α) p * sliceTangentVec4 Φ₀ 1 p β +
             sliceTangentVec4 Φ₀ 1 p α * pderiv4 1 (fun u => W₂ u β) p)) =
        2 * (∑ α : Fin 4, ∑ β : Fin 4,
          g_K (Φ₀ p) α β * pderiv4 1 (fun u => W₂ u α) p * sliceTangentVec4 Φ₀ 1 p β) := by
      have h1 : (∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ p) α β * sliceTangentVec4 Φ₀ 1 p α * pderiv4 1 (fun u => W₂ u β) p) =
          ∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ p) α β * pderiv4 1 (fun u => W₂ u α) p * sliceTangentVec4 Φ₀ 1 p β := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [hsym_Φp.apply β α]; ring
      simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]; rw [h1]; ring
    rw [hsw] at h11_step
    have hcov := covAccel1_pairing_identity4 (κ := κ) hS.isOpen_UK
      (fun α β => hS.gK_cd 1 α β) hS.gK_symm hS.gK_det hS.Φ₀_proj (hS.Φ₀_cd 2) hS.Φ₀_maps
      (hW₂_cd3.of_le (by norm_num)) hp hp0 (hS.covAccel p hp hp0)
    dsimp only at hcov
    rw [hcov] at h11_step
    -- On `cylH4 v_lo v_hi`, `⟨W₂ u, V₁ u⟩ = collarQ2 hS w1_init u`:
    have hfW₂_ev : (fun u => slicePair4 g_K Φ₀ u (W₂ u) (sliceTangentVec4 Φ₀ 1 u)) =ᶠ[𝓝 p]
        collarQ2 hS w1_init := by
      filter_upwards [hopen.mem_nhds hp] with u hu
      have h01_u := (nullSlicePhi1_pairings
        (hS.gK_symm _ (hS.Φ₀_maps (projH4_mem_cylH4.mpr hu))) (hΩ_ne _)
        (hS.null_11 u hu) (hS.null_12 u hu) (hS.null_13 u hu)
        (hS.det0_pos u hu).ne' (hS.cr_pos u hu).ne').2.1
      have hΩu : Ω₀ (projH4 u) ≠ 0 := hΩ_ne _
      have h2Ωu : 2 * (Ω₀ (projH4 u)) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩu)
      have hqp : collarQ2 hS w1_init (projH4 u) = collarQ2 hS w1_init u := by
        simp [collarQ2]
      dsimp [W₂]; rw [slicePair4_smul_left, h01_u]
      field_simp [hΩu, h2Ωu]
    have hfW₂_p : slicePair4 g_K Φ₀ p (W₂ p) (sliceTangentVec4 Φ₀ 1 p) =
        collarQ2 hS w1_init p := hW₂_pair.2.1
    rw [pderiv4_eq_of_eventuallyEq hfW₂_ev 1, hfW₂_p] at h11_step
    -- Compute `pderiv4 1 (collarQ2 hS w1_init) p - κ * collarQ2 hS w1_init p = collarF2 p`:
    have hp1_01_cd := contDiffOn_pderiv0_pullback_projH4 2 hS.isOpen_UK hS.gK_cd hS.Φ₀_maps
      hd1_cd4 (fun q _ hq0 => by simp [collarPhiDeg1, hq0, projH4_eq_self hq0]) 0 1
    have hq2z_spec := solveConstKappaVODE_spec (s := 2) hS.v₀_mem κ
      (contDiffOn_collarBase2 hS 2).2.2.2 hp1_01_cd.neg
    have hq2z_cd1 : ContDiffOn ℝ 1 (collarQ2Zero hS) (cylH4 v_lo v_hi) :=
      hq2z_spec.1.of_le (by norm_num)
    have hq2z_proj : ∀ u, collarQ2Zero hS (projH4 u) = collarQ2Zero hS u := hq2z_spec.2.1
    have hq2z_ode : pderiv4 1 (collarQ2Zero hS) p =
        κ * collarQ2Zero hS p + collarF2 v₀ κ g_K Φ₀ p :=
      hq2z_spec.2.2.2 (by omega) p hp hp0
    have hq2_fn : collarQ2 hS w1_init = fun u =>
        collarQ2Zero hS u -
          4 * Real.exp (κ * (u 1 - v₀)) * w1_init (collarInitSlice4 v₀ u) := by
      ext u
      have hsq_e : (collarOmega0 v₀ κ (projH4 u)) ^ 2 = Real.exp (κ * (u 1 - v₀)) := by
        dsimp [collarOmega0]; rw [projH4_one, sq, ← Real.exp_add]; congr 1; ring
      dsimp [collarQ2]
      rw [hq2z_proj u, hsq_e, collarInitSlice4_projH4]
    have hd_q2z : DifferentiableAt ℝ (collarQ2Zero hS) p :=
      (hq2z_cd1.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero
    have hd_exp : DifferentiableAt ℝ (fun u : Vec4 => 4 * Real.exp (κ * (u 1 - v₀))) p :=
      (differentiableAt_const (4 : ℝ)).mul
        (Real.differentiable_exp.differentiableAt.comp p
          ((differentiableAt_const κ).mul
            ((differentiableAt_coord4 1 p).sub (differentiableAt_const v₀))))
    have hp_exp : pderiv4 1 (fun u : Vec4 => 4 * Real.exp (κ * (u 1 - v₀))) p =
        κ * (4 * Real.exp (κ * (p 1 - v₀))) := by
      refine pderiv4_eq_of_hasDerivAt hd_exp ?_
      have hfn : (fun t : ℝ => 4 * Real.exp (κ * ((p + t • basisVec4 1) 1 - v₀))) =
          fun t : ℝ => 4 * Real.exp (κ * (p 1 - v₀ + id t)) := by
        ext t; congr 1; congr 1
        have hb1 : (p + t • basisVec4 1) 1 = p 1 + t := by simp [basisVec4_apply]
        rw [hb1]; dsimp [id]; ring
      rw [hfn]
      exact (HasDerivAt.const_mul (4 : ℝ)
        (HasDerivAt.exp (((hasDerivAt_id (0 : ℝ)).const_add (p 1 - v₀)).const_mul κ))).congr_deriv
        (by dsimp [id]; rw [add_zero]; ring)
    have hw1_cd1 : ContDiffOn ℝ 1 (fun u => w1_init (collarInitSlice4 v₀ u))
        (cylH4 v_lo v_hi) :=
      (hw1.of_le ((by norm_num : (1 : WithTop ℕ∞) ≤ 4).trans h4_le_r11)).comp
        (contDiff_collarInitSlice4 v₀).contDiffOn (mapsTo_collarInitSlice4 hS.v₀_mem)
    have hd_w1s : DifferentiableAt ℝ (fun u => w1_init (collarInitSlice4 v₀ u)) p :=
      (hw1_cd1.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero
    have hp_w1s : pderiv4 1 (fun u => w1_init (collarInitSlice4 v₀ u)) p = 0 := by
      refine pderiv4_eq_of_hasDerivAt hd_w1s ?_
      have hfn : (fun t : ℝ => w1_init (collarInitSlice4 v₀ (p + t • basisVec4 1))) =
          fun _ => w1_init (collarInitSlice4 v₀ p) := by
        ext t; congr 1; ext i; fin_cases i <;> simp [collarInitSlice4, basisVec4_apply]
      rw [hfn]; exact hasDerivAt_const 0 _
    have hp_q2 : pderiv4 1 (collarQ2 hS w1_init) p - κ * collarQ2 hS w1_init p =
        collarF2 v₀ κ g_K Φ₀ p := by
      rw [hq2_fn,
        pderiv4_sub (f₁ := collarQ2Zero hS)
          (f₂ := fun u => 4 * Real.exp (κ * (u 1 - v₀)) * w1_init (collarInitSlice4 v₀ u))
          hd_q2z (hd_exp.mul hd_w1s) 1,
        pderiv4_mul (f₁ := fun u : Vec4 => 4 * Real.exp (κ * (u 1 - v₀)))
          (f₂ := fun u => w1_init (collarInitSlice4 v₀ u)) hd_exp hd_w1s 1,
        hq2z_ode, hp_exp, hp_w1s]
      ring
    rw [hp_q2] at h11_step
    dsimp only [collarF2, J, doubleNullCubicCollarJet4] at h11_step ⊢
    rw [hpp] at h11_step
    linarith
  -- Step 3: `Φ_d2 → Φ_b3` (`+ (1/6) u³ • Φ3_orth ∘ projH4`)
  have htab3 :=
    pullback_add_sixth_u_cube hS_open hS_sub hS.isOpen_UK hS.convex_UK
      (fun α β => hS.gK_cd 3 α β) hS.gK_symm
      (hd2_cd4.mono hS_sub) h3orth_cd4
      (fun _ hw => hw.1.1.2.2) (fun _ hw => hw.1.2.2)
      hp_S hp0 hd2_p hp_d2_0 hp_d2_j
  dsimp only at htab3
  have hΦ_b3_def :
      (fun w => Φ_d2 w + ((1 / 6 : ℝ) * (w 0) ^ 3) • collarPhi3Orth hS w1_init (projH4 w)) =
        Φ_b3 := rfl
  rw [hΦ_b3_def] at htab3
  obtain ⟨_, hp_b3_0, hp_b3_j, hb3_eq_d2, hp1_b3_eq_d2, hp2_b3_ij, hp2_b3_00, hp2_b3_0j, _⟩ :=
    htab3
  obtain ⟨h3o_0, h3o_1, h3o_2, h3o_3⟩ :=
    gramSolve4_pairings hsym_p (hΩ_ne _)
      (hS.null_11 p hp) (hS.null_12 p hp) (hS.null_13 p hp)
      (hS.det0_pos p hp).ne' (hS.cr_pos p hp).ne'
      (-(1 / 2 : ℝ) * pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w 0 0)) p)
      0
      (-pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w 0 2)) p)
      (-pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w 0 3)) p)
  have h3orth_def : collarPhi3Orth hS w1_init p =
      gramSolve4 g_K Φ₀ Ω₀ p
        (-(1 / 2 : ℝ) * pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w 0 0)) p)
        0
        (-pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w 0 2)) p)
        (-pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w 0 3)) p) := by
    simp [collarPhi3Orth, hpp, Φ_d2, Ω₀]
  -- Step 4: `Φ_b3 → Φ` (`+ (1/6) u³ • W₃ ∘ projH4`, where `W₃ u = (-q₃ u / (2 Ω₀ u²)) • Φ₁ u`)
  let W₃ : Vec4 → Vec4 := fun u =>
    (-collarQ3 hS hw1 w2_init u / (2 * (Ω₀ (projH4 u)) ^ 2)) • Φ₁ u
  have hΦ_split : Φ = fun w => Φ_b3 w + ((1 / 6 : ℝ) * (w 0) ^ 3) • W₃ (projH4 w) := by
    ext w α
    dsimp only [Φ, Φ_b3, doubleNullCubicCollarPhi4, collarPhiBase3, collarPhi3, W₃, Φ₁, Ω₀]
    simp only [projH4_idem, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hp2_01_8 := contDiffOn_pderiv0_two_pullback_projH4 (r + 8) hS.isOpen_UK hS.gK_cd
    hS.Φ₀_maps (hd2_11.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))))
    (fun q _ hq0 => by simp [collarPhiDeg2, collarPhiDeg1, hq0, projH4_eq_self hq0]) 0 1
  have hle8 : (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  have hle11 : (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  have hcd_p4 : ∀ {g : Vec4 → ℝ},
      ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) g (cylH4 v_lo v_hi) →
      ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (fun z => g (projH4 z)) (cylH4 v_lo v_hi) :=
    fun hg => hg.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz
  have hq3_init_r4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarQ3Init hS w1_init w2_init) (cylH4 v_lo v_hi) :=
    (((contDiffOn_const (c := (-4 : ℝ))).mul
        ((hcd_p4 (contDiff_collarOmega0 v₀ κ).contDiffOn).pow 2)).mul
      (((contDiffOn_const (c := (2 : ℝ))).mul
          ((hcd_p4 ((hw1.of_le hle11).comp (contDiff_collarInitSlice4 v₀).contDiffOn
            (mapsTo_collarInitSlice4 hS.v₀_mem))).pow 2)).add
        (hcd_p4 (hw2.comp (contDiff_collarInitSlice4 v₀).contDiffOn
          (mapsTo_collarInitSlice4 hS.v₀_mem))))).sub (hp2_01_8.of_le hle8)
  have hq3_spec := solveConstKappaVODE_spec hS.v₀_mem κ hF3_4 hq3_init_r4
  have hW₃_cd4 : ContDiffOn ℝ 4 W₃ (cylH4 v_lo v_hi) := by
    have hq3_4 : ContDiffOn ℝ 4 (collarQ3 hS hw1 w2_init) (cylH4 v_lo v_hi) :=
      hq3_spec.1.of_le h4_le_r4
    have hΩp_4 : ContDiffOn ℝ 4 (fun u => Ω₀ (projH4 u)) (cylH4 v_lo v_hi) :=
      (contDiff_collarOmega0 v₀ κ).contDiffOn.comp contDiff_projH4.contDiffOn
        fun _ hu => projH4_mem_cylH4.mpr hu
    exact (hq3_4.neg.div (contDiffOn_const.mul (hΩp_4.pow 2))
      (fun u _ => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hΩ_ne _)))).smul hΦ₁_cd4
  have htab4 := pullback_add_sixth_u_cube hS_open hS_sub hS.isOpen_UK hS.convex_UK
    (fun α β => hS.gK_cd 3 α β) hS.gK_symm
    (hb3_cd4.mono hS_sub) hW₃_cd4
    (fun _ hw => hw.1.2.2) (fun w hw => by rw [← hΦ_split]; exact hw.2.2)
    hp_S hp0 hb3_p hp_b3_0 hp_b3_j
  dsimp only at htab4
  have hΦ_split' : (fun w => Φ_b3 w + ((1 / 6 : ℝ) * (w 0) ^ 3) • W₃ (projH4 w)) = Φ :=
    hΦ_split.symm
  rw [hΦ_split'] at htab4
  have hh_t_def : (pullbackSym2_4 Φ g_K : Vec4 → Matrix (Fin 4) (Fin 4) ℝ) = h_t := rfl
  rw [hh_t_def] at htab4
  obtain ⟨_, hp_Φ_0, hp_Φ_j, hΦ_eq_b3, hp1_Φ_eq_b3, hp2_Φ_ij, hp2_Φ_00, hp2_Φ_0j, hp3_Φ_11⟩ :=
    htab4
  have hΦ_pt : ∀ w, Φ_b3 w + ((1 / 6 : ℝ) * (w 0) ^ 3) • W₃ (projH4 w) = Φ w :=
    fun w => (congr_fun hΦ_split w).symm
  simp_rw [hΦ_pt] at hp_Φ_0 hp_Φ_j
  have hW₃_pair :
      slicePair4 g_K Φ₀ p (W₃ p) (Φ₁ p) = 0 ∧
      slicePair4 g_K Φ₀ p (W₃ p) (sliceTangentVec4 Φ₀ 1 p) = collarQ3 hS hw1 w2_init p ∧
      slicePair4 g_K Φ₀ p (W₃ p) (sliceTangentVec4 Φ₀ 2 p) = 0 ∧
      slicePair4 g_K Φ₀ p (W₃ p) (sliceTangentVec4 Φ₀ 3 p) = 0 := by
    have hΩp : Ω₀ p ≠ 0 := hΩ_ne p
    have h2Ωp : 2 * (Ω₀ p) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩp)
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [W₃]; rw [slicePair4_smul_left, hΦ00, mul_zero]
    · dsimp [W₃]; rw [slicePair4_smul_left, hΦ01, hpp]; field_simp [hΩp, h2Ωp]
    · dsimp [W₃]; rw [slicePair4_smul_left, hΦ02, mul_zero]
    · dsimp [W₃]; rw [slicePair4_smul_left, hΦ03, mul_zero]
  -- Positive Jacobian determinant at `p`:
  have hdet_pos : 0 < (jacobianMat4 Φ p).det := by
    rw [det_jacobian_nullSlice_on_H hp0 hp_Φ_0 hp_Φ_j]
    exact mul_pos (div_pos (mul_pos (by norm_num) (sq_pos_of_pos (collarOmega0_pos v₀ κ p)))
      (hS.cr_pos p hp)) (hS.orient_pos p hp)
  -- Load the full `u`-Taylor table of `M = jetDoubleNullMetric4 J` at `p`:
  have htabM :=
    jetDoubleNullMetric4_u_taylor_at_zero hJ_cd3 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      hp hp0
  dsimp only at htabM
  have hM_def : (jetDoubleNullMetric4 J : Vec4 → Matrix (Fin 4) (Fin 4) ℝ) = M := rfl
  rw [hM_def] at htabM
  obtain ⟨hM_0,
    hM1_00, hM1_02, hM1_03, hM1_20, hM1_30, hM1_01, hM1_10,
    hM1_11, hM1_12, hM1_21, hM1_13, hM1_31, hM1_22, hM1_23, hM1_32, hM1_33,
    hM2_00, hM2_02, hM2_03, hM2_20, hM2_30, hM2_01, hM2_10,
    hM2_11, hM2_12, hM2_21, hM2_13, hM2_31, hM2_22, hM2_23, hM2_32, hM2_33,
    hM3_11⟩ := htabM
  -- Symmetry of `h_t w` on `S` (gives `(j, i)` derivatives from `(i, j)`):
  have hht_symm : ∀ w ∈ S, ∀ a b : Fin 4, h_t w a b = h_t w b a := by
    intro w hw a b
    dsimp [h_t]
    rw [pullbackSym2_4_apply, pullbackSym2_4_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [(hS.gK_symm _ hw.2.2).apply β α]; ring
  have hht_p1_symm : ∀ a b : Fin 4,
      pderiv4 0 (fun w => h_t w a b) p = pderiv4 0 (fun w => h_t w b a) p := fun a b => by
    refine pderiv4_eq_of_eventuallyEq ?_ 0
    filter_upwards [hS_open.mem_nhds hp_S] with w hw using hht_symm w hw a b
  have hht_p2_symm : ∀ a b : Fin 4,
      pderiv4 0 (pderiv4 0 (fun w => h_t w a b)) p =
        pderiv4 0 (pderiv4 0 (fun w => h_t w b a)) p := fun a b => by
    refine pderiv4_eq_of_eventuallyEq ?_ 0
    filter_upwards [hS_open.mem_nhds hp_S] with w hw
    refine pderiv4_eq_of_eventuallyEq ?_ 0
    filter_upwards [hS_open.mem_nhds hw] with u hu using hht_symm u hu a b
  have hΔ_ne : collarDelta0 g_K Φ₀ p ≠ 0 := by
    dsimp [collarDelta0, collarG22, collarG23, collarG33]
    rw [hpp]
    exact (hS.det0_pos p hp).ne'
  have h4Ω_ne : 4 * (collarOmega0 v₀ κ p) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (hΩ_ne p))
  refine ⟨hΦ_p_eq, hp_Φ_0, hp_Φ_j, hdet_pos, ?_, ?_, ?_, ?_⟩
  · -- `0`-jet equality `h_t p i j = M p i j`:
    intro i j
    rw [hΦ_eq_b3 i j, hb3_eq_d2 i j, hd2_eq_b2 i j, hb2_eq_d1 i j,
      congr_fun (congr_fun hd1_val i) j, congr_fun (congr_fun hM_0 i) j]
    fin_cases i <;> fin_cases j <;>
      simp [doubleNullMetric4, J, doubleNullCubicCollarJet4, collarOmega0,
        collarG22, collarG23, collarG33, hpp]
  · -- `1`st `u`-derivative equality `pderiv4 0 (h_t · i j) p = pderiv4 0 (M · i j) p`:
    have hΩp_ne : collarOmega0 v₀ κ p ≠ 0 := hΩ_ne p
    have ht1_00 : pderiv4 0 (fun w => h_t w 0 0) p = 0 := by
      have hw2_0 : slicePair4 g_K Φ₀ p (W₂ p)
          (nullSlicePhi1 g_K Φ₀ (fun u => Real.exp (1 / 2 * κ * (u 1 - v₀))) p) = 0 :=
        hW₂_pair.1
      have h2o_0' : slicePair4 g_K Φ₀ p
          (gramSolve4 g_K Φ₀ Ω₀ p
            (-(1 / 2 : ℝ) * pderiv4 0 (fun w => pullbackSym2_4 Φ_d1 g_K w 0 0) p) 0
            (-pderiv4 0 (fun w => pullbackSym2_4 Φ_d1 g_K w 0 2) p)
            (-pderiv4 0 (fun w => pullbackSym2_4 Φ_d1 g_K w 0 3) p))
          (nullSlicePhi1 g_K Φ₀ (fun u => Real.exp (1 / 2 * κ * (u 1 - v₀))) p) =
          -(1 / 2 : ℝ) * pderiv4 0 (fun w => pullbackSym2_4 Φ_d1 g_K w 0 0) p := h2o_0
      rw [hp1_Φ_eq_b3 0 0, hp1_b3_eq_d2 0 0, hp1_d2_00, hw2_0, hp1_b2_00,
        h2orth_def, h2o_0']; ring
    have ht1_01 : pderiv4 0 (fun w => h_t w 0 1) p = -4 * (J.Ω₀ p) ^ 2 * J.w1 p := by
      rw [hp1_Φ_eq_b3 0 1, hp1_b3_eq_d2 0 1, hp1_d2_0j 1 (by decide), hW₂_pair.2.1,
        hp1_b2_0j 1 (by decide), h2orth_def, h2o_1, add_zero]
      dsimp only [J, doubleNullCubicCollarJet4, collarW1, Φ_d1]
      rw [hpp]; field_simp [hΩp_ne]
    have ht1_02 : pderiv4 0 (fun w => h_t w 0 2) p = 0 := by
      rw [hp1_Φ_eq_b3 0 2, hp1_b3_eq_d2 0 2, hp1_d2_0j 2 (by decide), hW₂_pair.2.2.1,
        hp1_b2_0j 2 (by decide), h2orth_def, h2o_2]; ring
    have ht1_03 : pderiv4 0 (fun w => h_t w 0 3) p = 0 := by
      rw [hp1_Φ_eq_b3 0 3, hp1_b3_eq_d2 0 3, hp1_d2_0j 3 (by decide), hW₂_pair.2.2.2,
        hp1_b2_0j 3 (by decide), h2orth_def, h2o_3]; ring
    have ht1_ij : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 →
        pderiv4 0 (fun w => h_t w a b) p =
          pderiv4 0 (fun w => pullbackSym2_4 Φ_d1 g_K w a b) p := fun a b ha hb => by
      rw [hp1_Φ_eq_b3 a b, hp1_b3_eq_d2 a b, hp1_d2_ij a b ha hb, hp1_b2_ij a b ha hb]
    have ht1_12 : pderiv4 0 (fun w => h_t w 1 2) p =
        -(J.g22 p * J.b12 p + J.g23 p * J.b13 p) := by
      rw [ht1_ij 1 2 (by decide) (by decide)]
      dsimp only [J, doubleNullCubicCollarJet4, collarB12, collarB13, Φ_d1]
      have hΔ_def : collarDelta0 g_K Φ₀ p =
          collarG22 g_K Φ₀ p * collarG33 g_K Φ₀ p - (collarG23 g_K Φ₀ p) ^ 2 := rfl
      rw [hpp]; field_simp [hΔ_ne]; rw [hΔ_def]; ring
    have ht1_13 : pderiv4 0 (fun w => h_t w 1 3) p =
        -(J.g23 p * J.b12 p + J.g33 p * J.b13 p) := by
      rw [ht1_ij 1 3 (by decide) (by decide)]
      dsimp only [J, doubleNullCubicCollarJet4, collarB12, collarB13, Φ_d1]
      have hΔ_def : collarDelta0 g_K Φ₀ p =
          collarG22 g_K Φ₀ p * collarG33 g_K Φ₀ p - (collarG23 g_K Φ₀ p) ^ 2 := rfl
      rw [hpp]; field_simp [hΔ_ne]; rw [hΔ_def]; ring
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · exact ht1_00.trans hM1_00.symm
    · exact ht1_01.trans hM1_01.symm
    · exact ht1_02.trans hM1_02.symm
    · exact ht1_03.trans hM1_03.symm
    · rw [hht_p1_symm 1 0, ht1_01, hM1_10]
    · rw [ht1_ij 1 1 (by decide) (by decide), hp1_d1_11, hM1_11]
    · exact ht1_12.trans hM1_12.symm
    · exact ht1_13.trans hM1_13.symm
    · rw [hht_p1_symm 2 0, ht1_02, hM1_20]
    · rw [hht_p1_symm 2 1, ht1_12, hM1_21]
    · rw [ht1_ij 2 2 (by decide) (by decide), hM1_22]; simp [J, doubleNullCubicCollarJet4, collarK22, hpp, Φ_d1]
    · rw [ht1_ij 2 3 (by decide) (by decide), hM1_23]; simp [J, doubleNullCubicCollarJet4, collarK23, hpp, Φ_d1]
    · rw [hht_p1_symm 3 0, ht1_03, hM1_30]
    · rw [hht_p1_symm 3 1, ht1_13, hM1_31]
    · rw [hht_p1_symm 3 2, ht1_ij 2 3 (by decide) (by decide), hM1_32]
      simp [J, doubleNullCubicCollarJet4, collarK23, hpp, Φ_d1]
    · rw [ht1_ij 3 3 (by decide) (by decide), hM1_33]; simp [J, doubleNullCubicCollarJet4, collarK33, hpp, Φ_d1]
  · -- `2`nd `u`-derivative equality `pderiv4 0^[2] (h_t · i j) p = pderiv4 0^[2] (M · i j) p`:
    have hΩp_ne : collarOmega0 v₀ κ p ≠ 0 := hΩ_ne p
    have ht2_00 : pderiv4 0 (pderiv4 0 (fun w => h_t w 0 0)) p = 0 := by
      have hw3_0 : slicePair4 g_K Φ₀ p (W₃ p)
          (nullSlicePhi1 g_K Φ₀ (fun u => Real.exp (1 / 2 * κ * (u 1 - v₀))) p) = 0 :=
        hW₃_pair.1
      have h3o_0' : slicePair4 g_K Φ₀ p
          (gramSolve4 g_K Φ₀ Ω₀ p
            (-(1 / 2 : ℝ) * pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w 0 0)) p) 0
            (-pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w 0 2)) p)
            (-pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w 0 3)) p))
          (nullSlicePhi1 g_K Φ₀ (fun u => Real.exp (1 / 2 * κ * (u 1 - v₀))) p) =
          -(1 / 2 : ℝ) * pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w 0 0)) p := h3o_0
      rw [hp2_Φ_00, hw3_0, hp2_b3_00, h3orth_def, h3o_0']; ring
    have ht2_01 : pderiv4 0 (pderiv4 0 (fun w => h_t w 0 1)) p =
        -4 * (J.Ω₀ p) ^ 2 * (2 * (J.w1 p) ^ 2 + J.w2 p) := by
      rw [hp2_Φ_0j 1 (by decide), hW₃_pair.2.1, hp2_b3_0j 1 (by decide), h3orth_def, h3o_1, add_zero]
      dsimp only [J, doubleNullCubicCollarJet4, collarW2, Φ_d2]
      rw [hpp]; field_simp [hΩp_ne]; ring
    have ht2_02 : pderiv4 0 (pderiv4 0 (fun w => h_t w 0 2)) p = 0 := by
      rw [hp2_Φ_0j 2 (by decide), hW₃_pair.2.2.1, hp2_b3_0j 2 (by decide), h3orth_def, h3o_2]; ring
    have ht2_03 : pderiv4 0 (pderiv4 0 (fun w => h_t w 0 3)) p = 0 := by
      rw [hp2_Φ_0j 3 (by decide), hW₃_pair.2.2.2, hp2_b3_0j 3 (by decide), h3orth_def, h3o_3]; ring
    have ht2_ij : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 →
        pderiv4 0 (pderiv4 0 (fun w => h_t w a b)) p =
          pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w a b)) p := fun a b ha hb => by
      rw [hp2_Φ_ij a b ha hb, hp2_b3_ij a b ha hb]
    have ht2_12 : pderiv4 0 (pderiv4 0 (fun w => h_t w 1 2)) p =
        -(J.g22 p * J.b22 p + J.g23 p * J.b23 p +
          2 * (J.k22 p * J.b12 p + J.k23 p * J.b13 p)) := by
      rw [ht2_ij 1 2 (by decide) (by decide)]
      dsimp only [J, doubleNullCubicCollarJet4, collarB22, collarB23, Φ_d2]
      have hΔ_def : collarDelta0 g_K Φ₀ p =
          collarG22 g_K Φ₀ p * collarG33 g_K Φ₀ p - (collarG23 g_K Φ₀ p) ^ 2 := rfl
      rw [hpp]; field_simp [hΔ_ne]; rw [hΔ_def]; ring
    have ht2_13 : pderiv4 0 (pderiv4 0 (fun w => h_t w 1 3)) p =
        -(J.g23 p * J.b22 p + J.g33 p * J.b23 p +
          2 * (J.k23 p * J.b12 p + J.k33 p * J.b13 p)) := by
      rw [ht2_ij 1 3 (by decide) (by decide)]
      dsimp only [J, doubleNullCubicCollarJet4, collarB22, collarB23, Φ_d2]
      have hΔ_def : collarDelta0 g_K Φ₀ p =
          collarG22 g_K Φ₀ p * collarG33 g_K Φ₀ p - (collarG23 g_K Φ₀ p) ^ 2 := rfl
      rw [hpp]; field_simp [hΔ_ne]; rw [hΔ_def]; ring
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · exact ht2_00.trans hM2_00.symm
    · exact ht2_01.trans hM2_01.symm
    · exact ht2_02.trans hM2_02.symm
    · exact ht2_03.trans hM2_03.symm
    · rw [hht_p2_symm 1 0, ht2_01, hM2_10]
    · rw [ht2_ij 1 1 (by decide) (by decide), hp2_d2_11, hM2_11]
    · exact ht2_12.trans hM2_12.symm
    · exact ht2_13.trans hM2_13.symm
    · rw [hht_p2_symm 2 0, ht2_02, hM2_20]
    · rw [hht_p2_symm 2 1, ht2_12, hM2_21]
    · rw [ht2_ij 2 2 (by decide) (by decide), hM2_22]
      simp [J, doubleNullCubicCollarJet4, collarH22, hpp, Φ_d2]
    · rw [ht2_ij 2 3 (by decide) (by decide), hM2_23]
      simp [J, doubleNullCubicCollarJet4, collarH23, hpp, Φ_d2]
    · rw [hht_p2_symm 3 0, ht2_03, hM2_30]
    · rw [hht_p2_symm 3 1, ht2_13, hM2_31]
    · rw [hht_p2_symm 3 2, ht2_ij 2 3 (by decide) (by decide), hM2_32]
      simp [J, doubleNullCubicCollarJet4, collarH23, hpp, Φ_d2]
    · rw [ht2_ij 3 3 (by decide) (by decide), hM2_33]
      simp [J, doubleNullCubicCollarJet4, collarH33, hpp, Φ_d2]
  · -- `3`rd `u`-derivative equality on `(1, 1)`:
    rw [hp3_Φ_11, hM3_11]
    have hcov := covAccel1_pairing_identity4 (κ := κ) hS.isOpen_UK
      (fun α β => hS.gK_cd 1 α β) hS.gK_symm hS.gK_det hS.Φ₀_proj (hS.Φ₀_cd 2) hS.Φ₀_maps
      (hW₃_cd4.of_le (by norm_num)) hp hp0 (hS.covAccel p hp hp0)
    dsimp only at hcov
    rw [hcov]
    have hfW₃_ev : (fun u => slicePair4 g_K Φ₀ u (W₃ u) (sliceTangentVec4 Φ₀ 1 u)) =ᶠ[𝓝 p]
        collarQ3 hS hw1 w2_init := by
      filter_upwards [hopen.mem_nhds hp] with u hu
      have h01_u := (nullSlicePhi1_pairings
        (hS.gK_symm _ (hS.Φ₀_maps (projH4_mem_cylH4.mpr hu))) (hΩ_ne _)
        (hS.null_11 u hu) (hS.null_12 u hu) (hS.null_13 u hu)
        (hS.det0_pos u hu).ne' (hS.cr_pos u hu).ne').2.1
      have hΩu : Ω₀ (projH4 u) ≠ 0 := hΩ_ne _
      have h2Ωu : 2 * (Ω₀ (projH4 u)) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩu)
      have hq3p : collarQ3 hS hw1 w2_init (projH4 u) = collarQ3 hS hw1 w2_init u :=
        hq3_spec.2.1 u
      dsimp [W₃]; rw [slicePair4_smul_left, h01_u, ← hq3p]
      field_simp [hΩu, h2Ωu]
    rw [pderiv4_eq_of_eventuallyEq hfW₃_ev 1, hW₃_pair.2.1]
    have hq3_ode : pderiv4 1 (collarQ3 hS hw1 w2_init) p =
        κ * collarQ3 hS hw1 w2_init p + collarF3 hS w1_init p :=
      hq3_spec.2.2.2 (by omega) p hp hp0
    rw [hq3_ode]
    dsimp only [collarF3, collarJet11Deriv3, J, doubleNullCubicCollarJet4, Φ_b3]
    rw [hpp]; ring

/-- **Master Single-Chart Cubic Collar Two-Jet Matching Theorem**:
Given an `OutgoingNullSliceData4` on `cylH4 v_lo v_hi`, `C^{k + 11}` / `C^{k + 4}` sphere data
`(w1_init, w2_init)` (`k ≥ 3`), and a `C^3` vacuum double-null bridge `J_bridge` on `cylH4 v_lo' v_hi'`
containing `cylH4 (v₀ - δ) (v₀ + δ)` (`0 < δ`, `v_lo ≤ v₀ - δ`, `v₀ + δ ≤ v_hi`) whose Stage-0 data
and initial sphere data at `v = v₀` match `J_end = doubleNullCubicCollarJet4 hS hw1 w2_init`:
1. `Φ = doubleNullCubicCollarPhi4 hS hw1 w2_init` is an orientation-preserving `C^k` map into `U_K`
   on an open neighborhood `W ⊆ jetDoubleNullDomain4 v_lo' v_hi' J_bridge` of
   `{z | z 0 = 0 ∧ |z 1 - v₀| < δ ∧ (z 2)² + (z 3)² < 4}`;
2. `JetDataEqOnStage6_4 (cylH4 (v₀ - δ) (v₀ + δ)) J_bridge J_end` holds;
3. For every `z` with `z 0 = 0`, `|z 1 - v₀| < δ`, `(z 2)² + (z 3)² < 4` and every `j ≤ 2`,
   `iteratedFDeriv ℝ j (jetDoubleNullMetric4 J_bridge · μ ν) z =
    iteratedFDeriv ℝ j (pullbackSym2_4 Φ g_K · μ ν) z`. -/
theorem doubleNullCubicCollar_twoJet_match {k : ℕ} (hk : 3 ≤ k)
    {v_lo v_hi v_lo' v_hi' v₀ δ κ : ℝ}
    (hδ : 0 < δ) (hlo : v_lo ≤ v₀ - δ) (hhi : v₀ + δ ≤ v_hi)
    (hlo' : v_lo' ≤ v₀ - δ) (hhi' : v₀ + δ ≤ v_hi')
    {U_K : Set Vec4} {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init w2_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((k + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (hw2 : ContDiffOn ℝ (((k + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) w2_init (cylH4 v_lo v_hi))
    {J_bridge : DoubleNullJetData4}
    (hJb_3 : JetDataContDiffOn4 3 v_lo' v_hi' J_bridge)
    (hΩb_pos : ∀ w ∈ cylH4 v_lo' v_hi', 0 < J_bridge.Ω₀ w)
    (hg22b_pos : ∀ w ∈ cylH4 v_lo' v_hi', 0 < J_bridge.g22 w)
    (hdetb_pos : ∀ w ∈ cylH4 v_lo' v_hi',
      0 < J_bridge.g22 w * J_bridge.g33 w - (J_bridge.g23 w) ^ 2)
    (hproj_b : JetDataProjInvOn4 (cylH4 v_lo' v_hi') J_bridge)
    (hRic_b : ∀ w ∈ cylH4 v_lo' v_hi', w 0 = 0 →
      ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J_bridge) w μ ν = 0)
    (hdRic_b : ∀ w ∈ cylH4 v_lo' v_hi', w 0 = 0 →
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_bridge) u 2 2) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_bridge) u 2 3) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_bridge) u 0 1) w = 0)
    (hstage0 : ∀ w ∈ cylH4 (v₀ - δ) (v₀ + δ),
      let J_end := doubleNullCubicCollarJet4 hS hw1 w2_init
      J_bridge.Ω₀ w = J_end.Ω₀ w ∧ J_bridge.g22 w = J_end.g22 w ∧
      J_bridge.g23 w = J_end.g23 w ∧ J_bridge.g33 w = J_end.g33 w)
    (hinit : ∀ w ∈ cylH4 (v₀ - δ) (v₀ + δ), w 0 = 0 → w 1 = v₀ →
      let J_end := doubleNullCubicCollarJet4 hS hw1 w2_init
      J_bridge.b12 w = J_end.b12 w ∧ J_bridge.b13 w = J_end.b13 w ∧
      J_bridge.k22 w = J_end.k22 w ∧ J_bridge.k23 w = J_end.k23 w ∧
      J_bridge.k33 w = J_end.k33 w ∧
      J_bridge.w1 w = J_end.w1 w ∧
      J_bridge.h22 w = J_end.h22 w ∧ J_bridge.h23 w = J_end.h23 w ∧
      J_bridge.w2 w = J_end.w2 w) :
    let Φ := doubleNullCubicCollarPhi4 hS hw1 w2_init
    let J_end := doubleNullCubicCollarJet4 hS hw1 w2_init
    (∃ W : Set Vec4,
      IsOpen W ∧
      {z : Vec4 | z 0 = 0 ∧ |z 1 - v₀| < δ ∧ (z 2) ^ 2 + (z 3) ^ 2 < 4} ⊆ W ∧
      W ⊆ jetDoubleNullDomain4 v_lo' v_hi' J_bridge ∧
      ContDiffOn ℝ ((k : ℕ∞) : WithTop ℕ∞) Φ W ∧
      MapsTo Φ W U_K ∧
      (∀ z ∈ W, 0 < (jacobianMat4 Φ z).det)) ∧
    JetDataEqOnStage6_4 (cylH4 (v₀ - δ) (v₀ + δ)) J_bridge J_end ∧
    (∀ z : Vec4, z 0 = 0 → |z 1 - v₀| < δ → (z 2) ^ 2 + (z 3) ^ 2 < 4 →
      ∀ (j : ℕ), j ≤ 2 → ∀ μ ν : Fin 4,
        iteratedFDeriv ℝ j (fun w => jetDoubleNullMetric4 J_bridge w μ ν) z =
          iteratedFDeriv ℝ j (fun w => pullbackSym2_4 Φ g_K w μ ν) z) := by
  intro Φ J_end
  obtain ⟨hΦ_cd_k4, hJe_cd_k4, hJe_proj⟩ := contDiffOn_doubleNullCubicCollar4 hS hw1 hw2
  have hsub_cyl : cylH4 (v₀ - δ) (v₀ + δ) ⊆ cylH4 v_lo v_hi := fun w hw =>
    ⟨⟨lt_of_le_of_lt hlo hw.1.1, lt_of_lt_of_le hw.1.2 hhi⟩, hw.2⟩
  have hsub_cyl' : cylH4 (v₀ - δ) (v₀ + δ) ⊆ cylH4 v_lo' v_hi' := fun w hw =>
    ⟨⟨lt_of_le_of_lt hlo' hw.1.1, lt_of_lt_of_le hw.1.2 hhi'⟩, hw.2⟩
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  -- Open diffeomorphism neighborhood `Ω_Φ ⊆ cylH4 v_lo v_hi`:
  have hdet_cd : ContDiffOn ℝ (((k + 3 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun w => (jacobianMat4 Φ w).det) (cylH4 v_lo v_hi) := by
    have hjac_entry : ∀ α j : Fin 4,
        ContDiffOn ℝ (((k + 3 : ℕ) : ℕ∞) : WithTop ℕ∞)
          (fun w => jacobianMat4 Φ w α j) (cylH4 v_lo v_hi) := fun α j =>
      contDiffOn_pderiv4_of_open (k + 3) j hopen_cyl
        ((coordCLM4 α).contDiff.comp_contDiffOn (by simpa using hΦ_cd_k4))
    have hdet_fn : (fun w => (jacobianMat4 Φ w).det) =
        fun w => ∑ σ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) *
            (((jacobianMat4 Φ w (σ 0) 0 * jacobianMat4 Φ w (σ 1) 1) *
              jacobianMat4 Φ w (σ 2) 2) * jacobianMat4 Φ w (σ 3) 3) := by
      ext w
      simp [Matrix.det_apply', Fin.prod_univ_four, mul_assoc]
    rw [hdet_fn]
    exact ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul
        (((hjac_entry (σ 0) 0).mul (hjac_entry (σ 1) 1) |>.mul (hjac_entry (σ 2) 2)).mul
          (hjac_entry (σ 3) 3))
  let Ω_Φ := {w ∈ cylH4 v_lo v_hi | Φ w ∈ U_K} ∩
    {w ∈ cylH4 v_lo v_hi | 0 < (jacobianMat4 Φ w).det}
  have hΩ_Φ_open : IsOpen Ω_Φ := by
    have h1 := isOpen_inter_preimage_of_continuousOn hopen_cyl hS.isOpen_UK hΦ_cd_k4.continuousOn
    have h2 : IsOpen {w ∈ cylH4 v_lo v_hi | 0 < (jacobianMat4 Φ w).det} := by
      rw [isOpen_iff_mem_nhds]
      intro w ⟨hw, hpos⟩
      exact Filter.inter_mem (hopen_cyl.mem_nhds hw)
        ((hdet_cd.continuousOn.continuousAt (hopen_cyl.mem_nhds hw)).preimage_mem_nhds
          (isOpen_Ioi.mem_nhds hpos))
    exact h1.inter h2
  have hH_in_Ω_Φ : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → p ∈ Ω_Φ := fun p hp hp0 => by
    obtain ⟨hΦp, _, _, hdetp, _, _, _, _⟩ :=
      doubleNullCubicCollar_osculation_at hS hw1 hw2 hp hp0
    have hΦp' : Φ p = Φ₀ p := hΦp
    exact ⟨⟨hp, by rw [hΦp']; exact hS.Φ₀_maps hp⟩, ⟨hp, hdetp⟩⟩
  -- Part 1: Open neighborhood `W := Ω_Φ ∩ jetDoubleNullDomain4 v_lo' v_hi' J_bridge`
  let U_b := jetDoubleNullDomain4 v_lo' v_hi' J_bridge
  have hUb_open : IsOpen U_b := isOpen_jetDoubleNullDomain4 hJb_3
  let W_out := Ω_Φ ∩ U_b
  have hW_part :
      IsOpen W_out ∧
      {z : Vec4 | z 0 = 0 ∧ |z 1 - v₀| < δ ∧ (z 2) ^ 2 + (z 3) ^ 2 < 4} ⊆ W_out ∧
      W_out ⊆ U_b ∧
      ContDiffOn ℝ ((k : ℕ∞) : WithTop ℕ∞) Φ W_out ∧
      MapsTo Φ W_out U_K ∧
      (∀ z ∈ W_out, 0 < (jacobianMat4 Φ z).det) := by
    refine ⟨hΩ_Φ_open.inter hUb_open, ?_, inter_subset_right, ?_,
      fun _ hz => hz.1.1.2, fun _ hz => hz.1.2.2⟩
    · intro z ⟨hz0, hzv, hzρ⟩
      have habs := abs_lt.mp hzv
      have hz_c : z ∈ cylH4 (v₀ - δ) (v₀ + δ) := ⟨⟨by linarith, by linarith⟩, hzρ⟩
      have hz_b := hsub_cyl' hz_c
      exact ⟨hH_in_Ω_Φ z (hsub_cyl hz_c) hz0,
        mem_jetDoubleNullDomain4_of_zero hz_b hz0 (hg22b_pos z hz_b) (hdetb_pos z hz_b)⟩
    · exact (hΦ_cd_k4.of_le
        (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega)))).mono
        fun _ hz => hz.1.1.1
  -- Local Hadamard `u³`-osculation neighborhood around ANY `z₀ ∈ cylH4 (v₀ - δ) (v₀ + δ)` (`z₀ 0 = 0`):
  have h1_le_k3 : (1 : WithTop ℕ∞) ≤ (((k + 3 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    change (((1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ _
    exact WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  have h2_le_k3 : (2 : WithTop ℕ∞) ≤ (((k + 3 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    change (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ _
    exact WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  have h3_le_k3 : (3 : WithTop ℕ∞) ≤ (((k + 3 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    change (((3 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ _
    exact WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  have h3_le_k4 : (3 : WithTop ℕ∞) ≤ (((k + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    change (((3 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ _
    exact WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  let h_target := pullbackSym2_4 Φ g_K
  have hht_cd_Ω : ∀ a b : Fin 4,
      ContDiffOn ℝ (((k + 3 : ℕ) : ℕ∞) : WithTop ℕ∞) (fun w => h_target w a b) Ω_Φ := fun a b => by
    have hΦ_cast : ContDiffOn ℝ (((k + 3 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) Φ (cylH4 v_lo v_hi) :=
      hΦ_cd_k4
    exact contDiffOn_pullbackSym2_4_nat (k + 3) hΩ_Φ_open
      (hΦ_cast.mono fun _ hw => hw.1.1)
      (fun _ hw => hw.1.2)
      (fun α β => hS.gK_cd (k + 3) α β) a b
  have hht_symm_Ω : ∀ w ∈ Ω_Φ, (h_target w).IsSymm := fun w hw => by
    ext a b
    dsimp [h_target]
    rw [pullbackSym2_4_apply, pullbackSym2_4_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [(hS.gK_symm _ hw.1.2).apply β α]; ring
  have hht_det_Ω : ∀ w ∈ Ω_Φ, (h_target w).det ≠ 0 := fun w hw => by
    dsimp [h_target, pullbackSym2_4]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero (ne_of_gt hw.2.2) (hS.gK_det _ hw.1.2)) (ne_of_gt hw.2.2)
  have hht_ric_Ω : ∀ w ∈ Ω_Φ, ∀ μ ν : Fin 4, ricci4 h_target w μ ν = 0 := fun w hw μ ν => by
    have hΦ_3 : ContDiffOn ℝ 3 Φ Ω_Φ := (hΦ_cd_k4.of_le h3_le_k4).mono fun _ hu => hu.1.1
    rw [ricci4_pullback_on hΩ_Φ_open hS.isOpen_UK (fun _ hu => hu.1.2) hΦ_3
      (fun α β => hS.gK_cd 2 α β) hS.gK_symm hw
      (isUnit_iff_ne_zero.mpr (ne_of_gt hw.2.2))
      (isUnit_iff_ne_zero.mpr (hS.gK_det _ hw.1.2)) μ ν]
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
    rw [hS.gK_ric (Φ w) hw.1.2 α β, zero_mul, zero_mul]
  have hlocal_oscul : ∀ z₀ ∈ cylH4 (v₀ - δ) (v₀ + δ), z₀ 0 = 0 →
      ∃ (Ω_loc : Set Vec4) (Rem : Fin 4 → Fin 4 → Vec4 → ℝ),
        IsOpen Ω_loc ∧ z₀ ∈ Ω_loc ∧ Ω_loc ⊆ Ω_Φ ∧ Ω_loc ⊆ cylH4 (v₀ - δ) (v₀ + δ) ∧
        (∀ a b : Fin 4, ContDiffOn ℝ 3 (Rem a b) Ω_loc) ∧
        (∀ a b : Fin 4, ∀ w ∈ Ω_loc,
          h_target w a b - jetDoubleNullMetric4 J_end w a b = (w 0) ^ 3 * Rem a b w) ∧
        (∀ w ∈ Ω_loc, w 0 = 0 → Rem 1 1 w = 0) := by
    intro z₀ hz₀ hz₀0
    have hz₀_abs : |z₀ 1 - v₀| < δ := abs_lt.mpr ⟨by linarith [hz₀.1.1], by linarith [hz₀.1.2]⟩
    let δ' := (|z₀ 1 - v₀| + δ) / 2
    have hδ'_pos : 0 < δ' := by dsimp [δ']; positivity
    have hδ'_lt : δ' < δ := by dsimp [δ']; linarith
    have hz₀_δ' : |z₀ 1 - v₀| < δ' := by dsimp [δ']; linarith
    let ρ' := ((z₀ 2) ^ 2 + (z₀ 3) ^ 2 + 4) / 2
    have hρ'_pos : 0 < ρ' := by dsimp [ρ']; nlinarith [sq_nonneg (z₀ 2), sq_nonneg (z₀ 3)]
    have hρ'_lt4 : ρ' < 4 := by dsimp [ρ']; linarith [hz₀.2]
    have hz₀_ρ' : (z₀ 2) ^ 2 + (z₀ 3) ^ 2 < ρ' := by dsimp [ρ']; linarith [hz₀.2]
    let c := Real.sqrt (ρ' / 4)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have h4c2 : 4 * c ^ 2 = ρ' := by
      dsimp [c]; rw [Real.sq_sqrt (by positivity)]; ring
    -- Compact slice `K := {w | w 0 = 0 ∧ w 1 ∈ Icc (v₀ - δ') (v₀ + δ') ∧ (w 2)² + (w 3)² ≤ 4 * c²}`:
    let K : Set Vec4 :=
      {w : Vec4 | w 0 = 0 ∧ w 1 ∈ Icc (v₀ - δ') (v₀ + δ') ∧ (w 2) ^ 2 + (w 3) ^ 2 ≤ 4 * c ^ 2}
    have hK_closed : IsClosed K := by
      have h0 : IsClosed {w : Vec4 | w 0 = 0} :=
        isClosed_eq (coordCLM4 0).continuous continuous_const
      have h1 : IsClosed {w : Vec4 | w 1 ∈ Icc (v₀ - δ') (v₀ + δ')} :=
        isClosed_Icc.preimage (coordCLM4 1).continuous
      have h2 : IsClosed {w : Vec4 | (w 2) ^ 2 + (w 3) ^ 2 ≤ 4 * c ^ 2} :=
        isClosed_le (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2))
          continuous_const
      exact h0.inter (h1.inter h2)
    have hK_bdd : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : Vec4)]
      refine ⟨|v₀| + δ' + 4, fun w ⟨hw0, hw1, hwρ⟩ => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hv_bd : |w 1| ≤ |v₀| + δ' := by
        have h1 : |w 1 - v₀| ≤ δ' := abs_le.mpr ⟨by linarith [hw1.1], by linarith [hw1.2]⟩
        have h2 := abs_add_le (w 1 - v₀) v₀
        rw [sub_add_cancel] at h2
        linarith
      have hnorm_sq : ‖w‖ ^ 2 ≤ (|v₀| + δ' + 4) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, hw0]
        have hsq1 : (w 1) ^ 2 ≤ (|v₀| + δ') ^ 2 := by
          nlinarith [sq_abs (w 1), abs_nonneg (w 1), hv_bd]
        nlinarith [h4c2, hρ'_lt4, abs_nonneg v₀, hδ'_pos]
      exact (abs_le_of_sq_le_sq' hnorm_sq (by positivity)).2
    have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
    have hK_sub : K ⊆ Ω_Φ := by
      intro w ⟨hw0, hw1, hwρ⟩
      have hw_c : w ∈ cylH4 (v₀ - δ) (v₀ + δ) :=
        ⟨⟨by linarith [hw1.1], by linarith [hw1.2]⟩, by linarith [hwρ, h4c2, hρ'_lt4]⟩
      exact hH_in_Ω_Φ w (hsub_cyl hw_c) hw0
    obtain ⟨ε_u, hε_u, hthick⟩ := hK_compact.exists_thickening_subset_open hΩ_Φ_open hK_sub
    let Ω_loc := scaledSlabCylH4 c ε_u (v₀ - δ') (v₀ + δ')
    have hΩ_loc_open : IsOpen Ω_loc := isOpen_scaledSlabCylH4 c ε_u (v₀ - δ') (v₀ + δ')
    have hz₀_loc : z₀ ∈ Ω_loc := by
      have habs' := abs_lt.mp hz₀_δ'
      exact ⟨by simp [hz₀0, hε_u], ⟨by linarith, by linarith⟩, by rw [h4c2]; exact hz₀_ρ'⟩
    have hΩ_loc_cyl : Ω_loc ⊆ cylH4 (v₀ - δ) (v₀ + δ) := fun w ⟨_, hw1, hwρ⟩ =>
      ⟨⟨by linarith [hw1.1], by linarith [hw1.2]⟩, by linarith [hwρ, h4c2, hρ'_lt4]⟩
    have hΩ_loc_sub : Ω_loc ⊆ Ω_Φ := by
      intro w ⟨hwu, hw1, hwρ⟩
      apply hthick
      rw [Metric.mem_thickening_iff]
      refine ⟨projH4 w,
        ⟨projH4_zero w,
          ⟨by simpa using le_of_lt hw1.1, by simpa using le_of_lt hw1.2⟩,
          by simpa using le_of_lt hwρ⟩, ?_⟩
      rw [dist_eq_norm]
      have hdiff : w - projH4 w = (w 0) • basisVec4 0 := by
        ext i; fin_cases i <;> simp [projH4_eq_mkVec4, basisVec4_apply]
      have hnb0 : ‖basisVec4 0‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_four, basisVec4_apply]
      rw [hdiff, norm_smul, hnb0, mul_one, Real.norm_eq_abs]
      exact hwu
    -- Apply `hadamard_coord0_cube_on_scaled_slab` (`r = k ≥ 3`) to each `(a, b) : Fin 4 × Fin 4`:
    have hJe_k3 : JetDataContDiffOn4 (k + 3) v_lo v_hi J_end := hJe_cd_k4.of_le (by omega)
    have hrem_ab : ∀ a b : Fin 4,
        ∃ R_ab : Vec4 → ℝ,
          ContDiffOn ℝ 3 R_ab Ω_loc ∧
          (∀ w ∈ Ω_loc,
            h_target w a b - jetDoubleNullMetric4 J_end w a b = (w 0) ^ 3 * R_ab w) ∧
          (∀ w ∈ Ω_loc, w 0 = 0 →
            6 * R_ab w = pderiv4 0 (pderiv4 0 (pderiv4 0
              (fun u => h_target u a b - jetDoubleNullMetric4 J_end u a b))) w) := by
      intro a b
      have hF_cd : ContDiffOn ℝ (((k + 3 : ℕ) : ℕ∞) : WithTop ℕ∞)
          (fun w => h_target w a b - jetDoubleNullMetric4 J_end w a b) Ω_loc :=
        ((hht_cd_Ω a b).mono hΩ_loc_sub).sub
          ((contDiffOn_jetDoubleNullMetric4 hJe_k3 a b).mono
            (hΩ_loc_cyl.trans hsub_cyl))
      have hd_ht1 : ∀ w ∈ Ω_loc, DifferentiableAt ℝ (fun u => h_target u a b) w := fun w hw =>
        ((((hht_cd_Ω a b).of_le h1_le_k3).mono
            hΩ_loc_sub).contDiffAt (hΩ_loc_open.mem_nhds hw)).differentiableAt one_ne_zero
      have hd_M1 : ∀ w ∈ Ω_loc, DifferentiableAt ℝ (fun u => jetDoubleNullMetric4 J_end u a b) w :=
        fun w hw =>
          ((((contDiffOn_jetDoubleNullMetric4 hJe_k3 a b).of_le h1_le_k3).mono
              (hΩ_loc_cyl.trans hsub_cyl)).contDiffAt (hΩ_loc_open.mem_nhds hw)).differentiableAt
            one_ne_zero
      have hp1_sub : ∀ w ∈ Ω_loc,
          pderiv4 0 (fun u => h_target u a b - jetDoubleNullMetric4 J_end u a b) w =
            pderiv4 0 (fun u => h_target u a b) w -
              pderiv4 0 (fun u => jetDoubleNullMetric4 J_end u a b) w :=
        fun w hw => pderiv4_sub (hd_ht1 w hw) (hd_M1 w hw) 0
      have hp2_sub : ∀ w ∈ Ω_loc,
          pderiv4 0 (pderiv4 0 (fun u => h_target u a b - jetDoubleNullMetric4 J_end u a b)) w =
            pderiv4 0 (pderiv4 0 (fun u => h_target u a b)) w -
              pderiv4 0 (pderiv4 0 (fun u => jetDoubleNullMetric4 J_end u a b)) w := by
        intro w hw
        have hev : pderiv4 0 (fun u => h_target u a b - jetDoubleNullMetric4 J_end u a b) =ᶠ[𝓝 w]
            fun u => pderiv4 0 (fun z => h_target z a b) u -
              pderiv4 0 (fun z => jetDoubleNullMetric4 J_end z a b) u := by
          filter_upwards [hΩ_loc_open.mem_nhds hw] with u hu using hp1_sub u hu
        have hht_2 : ContDiffOn ℝ (((1 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) (fun z => h_target z a b) Ω_loc :=
          ((hht_cd_Ω a b).of_le h2_le_k3).mono hΩ_loc_sub
        have hM_2 : ContDiffOn ℝ (((1 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞)
            (fun z => jetDoubleNullMetric4 J_end z a b) Ω_loc :=
          ((contDiffOn_jetDoubleNullMetric4 hJe_k3 a b).of_le h2_le_k3).mono
            (hΩ_loc_cyl.trans hsub_cyl)
        rw [pderiv4_eq_of_eventuallyEq hev 0]
        exact pderiv4_sub
          (((contDiffOn_pderiv4_of_open 1 0 hΩ_loc_open hht_2).contDiffAt
            (hΩ_loc_open.mem_nhds hw)).differentiableAt one_ne_zero)
          (((contDiffOn_pderiv4_of_open 1 0 hΩ_loc_open hM_2).contDiffAt
            (hΩ_loc_open.mem_nhds hw)).differentiableAt one_ne_zero) 0
      obtain ⟨R_ab, hR_cd, hR_eq, hR_0⟩ :=
        hadamard_coord0_cube_on_scaled_slab hk hc_pos hε_u hF_cd
          (fun w hw hw0 => by
            have hosc := (doubleNullCubicCollar_osculation_at hS hw1 hw2
              (hsub_cyl (hΩ_loc_cyl hw)) hw0).2.2.2.2.1 a b
            linarith)
          (fun w hw hw0 => by
            have hosc := (doubleNullCubicCollar_osculation_at hS hw1 hw2
              (hsub_cyl (hΩ_loc_cyl hw)) hw0).2.2.2.2.2.1 a b
            rw [hp1_sub w hw]; linarith)
          (fun w hw hw0 => by
            have hosc := (doubleNullCubicCollar_osculation_at hS hw1 hw2
              (hsub_cyl (hΩ_loc_cyl hw)) hw0).2.2.2.2.2.2.1 a b
            rw [hp2_sub w hw]; linarith)
      exact ⟨R_ab,
        hR_cd.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hk)),
        hR_eq, hR_0⟩
    choose Rem hRem_spec using hrem_ab
    refine ⟨Ω_loc, Rem, hΩ_loc_open, hz₀_loc, hΩ_loc_sub, hΩ_loc_cyl,
      fun a b => (hRem_spec a b).1, fun a b => (hRem_spec a b).2.1, fun w hw hw0 => ?_⟩
    have h6 := (hRem_spec 1 1).2.2 w hw hw0
    -- Compute `pderiv4 0^[3] (h_target · 1 1 - M · 1 1) w = 0`:
    obtain ⟨_, hp3_loc⟩ :=
      metricJet2EqAt4_and_pderiv3_of_sub_coord0_pow3 hΩ_loc_open
        (fun a b => ((hht_cd_Ω a b).of_le h3_le_k3).mono hΩ_loc_sub)
        (fun a b => ((contDiffOn_jetDoubleNullMetric4 hJe_k3 a b).of_le h3_le_k3).mono
          (hΩ_loc_cyl.trans hsub_cyl))
        (fun a b => (hRem_spec a b).1)
        (fun a b u hu => (hRem_spec a b).2.1 u hu)
    have h3_diff := hp3_loc w hw hw0 1 1
    have h3_eq := (doubleNullCubicCollar_osculation_at hS hw1 hw2
      (hsub_cyl (hΩ_loc_cyl hw)) hw0).2.2.2.2.2.2.2
    -- Note `6 * Rem 1 1 w = hp3_loc` directly without needing `h6`:
    rw [h3_eq, sub_self] at h3_diff
    linarith
  -- Deduce `Ric(J_end) = 0` and `∂₀ Ric(J_end) = 0` along `{w 0 = 0}` on `cylH4 (v₀ - δ) (v₀ + δ)`:
  let W_col := cylH4 (v₀ - δ) (v₀ + δ)
  have hW_col_open : IsOpen W_col := isOpen_cylH4 (v₀ - δ) (v₀ + δ)
  have hJe_W3 : JetDataContDiffOn4 3 (v₀ - δ) (v₀ + δ) J_end :=
    let h3 := hJe_cd_k4.of_le (by omega)
    ⟨h3.hΩ₀.mono hsub_cyl, h3.hg22.mono hsub_cyl, h3.hg23.mono hsub_cyl, h3.hg33.mono hsub_cyl,
     h3.hb12.mono hsub_cyl, h3.hb13.mono hsub_cyl, h3.hk22.mono hsub_cyl, h3.hk23.mono hsub_cyl,
     h3.hk33.mono hsub_cyl, h3.hw1.mono hsub_cyl, h3.hb22.mono hsub_cyl, h3.hb23.mono hsub_cyl,
     h3.hh22.mono hsub_cyl, h3.hh23.mono hsub_cyl, h3.hh33.mono hsub_cyl, h3.hw2.mono hsub_cyl,
     h3.hb32.mono hsub_cyl, h3.hb33.mono hsub_cyl, h3.htau3.mono hsub_cyl⟩
  have hJb_W3 : JetDataContDiffOn4 3 (v₀ - δ) (v₀ + δ) J_bridge :=
    ⟨hJb_3.hΩ₀.mono hsub_cyl', hJb_3.hg22.mono hsub_cyl', hJb_3.hg23.mono hsub_cyl',
     hJb_3.hg33.mono hsub_cyl', hJb_3.hb12.mono hsub_cyl', hJb_3.hb13.mono hsub_cyl',
     hJb_3.hk22.mono hsub_cyl', hJb_3.hk23.mono hsub_cyl', hJb_3.hk33.mono hsub_cyl',
     hJb_3.hw1.mono hsub_cyl', hJb_3.hb22.mono hsub_cyl', hJb_3.hb23.mono hsub_cyl',
     hJb_3.hh22.mono hsub_cyl', hJb_3.hh23.mono hsub_cyl', hJb_3.hh33.mono hsub_cyl',
     hJb_3.hw2.mono hsub_cyl', hJb_3.hb32.mono hsub_cyl', hJb_3.hb33.mono hsub_cyl',
     hJb_3.htau3.mono hsub_cyl'⟩
  have hΩe_pos : ∀ w ∈ W_col, 0 < J_end.Ω₀ w := fun w hw =>
    (hstage0 w hw).1 ▸ hΩb_pos w (hsub_cyl' hw)
  have hg22e_pos : ∀ w ∈ W_col, 0 < J_end.g22 w := fun w hw =>
    (hstage0 w hw).2.1 ▸ hg22b_pos w (hsub_cyl' hw)
  have hdete_pos : ∀ w ∈ W_col, 0 < J_end.g22 w * J_end.g33 w - (J_end.g23 w) ^ 2 := fun w hw => by
    obtain ⟨_, h2, h3, h4⟩ := hstage0 w hw
    rw [← h2, ← h3, ← h4]; exact hdetb_pos w (hsub_cyl' hw)
  let U_e := jetDoubleNullDomain4 (v₀ - δ) (v₀ + δ) J_end
  have hUe_open : IsOpen U_e := isOpen_jetDoubleNullDomain4 hJe_W3
  have hje_cd : ∀ a b : Fin 4,
      ContDiffOn ℝ 3 (fun u => jetDoubleNullMetric4 J_end u a b) U_e :=
    fun a b => (contDiffOn_jetDoubleNullMetric4 hJe_W3 a b).mono fun _ hu => hu.1
  have hRic_and_dRic_e : ∀ w ∈ W_col, w 0 = 0 →
      (∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J_end) w μ ν = 0) ∧
      (pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_end) u 2 2) w = 0 ∧
       pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_end) u 2 3) w = 0 ∧
       pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_end) u 0 1) w = 0) := by
    intro w hw hw0
    obtain ⟨Ω_loc, Rem, hΩ_loc_open, hw_loc, hΩ_loc_sub, _, hRem_cd, hoscul, hRem11_0⟩ :=
      hlocal_oscul w hw hw0
    have hw_Ue : w ∈ U_e :=
      mem_jetDoubleNullDomain4_of_zero hw hw0 (hg22e_pos w hw) (hdete_pos w hw)
    let Ω' := Ω_loc ∩ U_e
    have hΩ'_open : IsOpen Ω' := hΩ_loc_open.inter hUe_open
    have hw_Ω' : w ∈ Ω' := ⟨hw_loc, hw_Ue⟩
    have hht_cd3 : ∀ a b : Fin 4, ContDiffOn ℝ 3 (fun u => h_target u a b) Ω_loc :=
      fun a b => ((hht_cd_Ω a b).of_le h3_le_k3).mono hΩ_loc_sub
    obtain ⟨hjet2_Ω', hp3_Ω'⟩ :=
      metricJet2EqAt4_and_pderiv3_of_sub_coord0_pow3 hΩ'_open
        (fun a b => (hht_cd3 a b).mono inter_subset_left)
        (fun a b => (hje_cd a b).mono inter_subset_right)
        (fun a b => (hRem_cd a b).mono inter_subset_left)
        (fun a b u hu => hoscul a b u hu.1)
    have hric_w : ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J_end) w μ ν = 0 := fun μ ν => by
      have hric_eq := ricci4_eq_of_jet2_eq
        (fun a b => ((hht_cd3 a b).contDiffAt (hΩ_loc_open.mem_nhds hw_loc)).of_le (by norm_num))
        (fun a b => ((hje_cd a b).contDiffAt (hUe_open.mem_nhds hw_Ue)).of_le (by norm_num))
        (hht_det_Ω w (hΩ_loc_sub hw_loc)) (hjet2_Ω' w hw_Ω' hw0) μ ν
      exact hric_eq.symm.trans (hht_ric_Ω w (hΩ_loc_sub hw_loc) μ ν)
    have hht_pric0 : ∀ μ ν : Fin 4, pderiv4 0 (fun u => ricci4 h_target u μ ν) w = 0 := by
      intro μ ν
      have hev : (fun u => ricci4 h_target u μ ν) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
        filter_upwards [hΩ_loc_open.mem_nhds hw_loc] with u hu using
          hht_ric_Ω u (hΩ_loc_sub hu) μ ν
      rw [pderiv4_eq_of_eventuallyEq hev 0, pderiv4_const]
    have htab := fun μ ν => pderiv4_zero_ricci4_sub_of_jet2_eq_on_H hΩ'_open
      (fun a b => (hht_cd3 a b).mono inter_subset_left)
      (fun a b => (hje_cd a b).mono inter_subset_right)
      (fun u hu => hht_symm_Ω u (hΩ_loc_sub hu.1))
      (fun u hu => (isLorentzian_jetDoubleNullMetric4 hΩe_pos u hu.2).isSymm)
      (fun u hu => hht_det_Ω u (hΩ_loc_sub hu.1))
      (fun u hu => det_jetDoubleNullMetric4_ne_zero hΩe_pos hu.2)
      hjet2_Ω' hw_Ω' hw0
      (ne_of_gt (hΩe_pos w hw)) (ne_of_gt (hdete_pos w hw))
      (jetDoubleNullMetric4_at_zero J_end hw0) μ ν
    have h22 := htab 2 2
    have h23 := htab 2 3
    have h01 := htab 0 1
    dsimp only at h22 h23 h01
    simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, and_self, true_or,
      ↓reduceIte, Matrix.of_apply, hht_pric0 2 2, hht_pric0 2 3, hht_pric0 0 1,
      hp3_Ω' w hw_Ω' hw0 1 1, hRem11_0 w hw_loc hw0, mul_zero, neg_zero, zero_div] at h22 h23 h01
    exact ⟨hric_w, by linarith, by linarith, by linarith⟩
  have hv₀_W : v₀ ∈ Ioo (v₀ - δ) (v₀ + δ) := ⟨by linarith, by linarith⟩
  have heq6 : JetDataEqOnStage6_4 W_col J_bridge J_end :=
    unique_doubleNullJet_toStage6_on_ray_open hW_col_open Subset.rfl
      (fun _ hu => projH4_mem_cylH4.mpr hu)
      (fun _ hz _ hs => rayToZ4_mem_cylH4 hv₀_W hs hz)
      hJb_W3 hJe_W3
      (fun w hw => hΩb_pos w (hsub_cyl' hw))
      (fun w hw => hg22b_pos w (hsub_cyl' hw))
      (fun w hw => hdetb_pos w (hsub_cyl' hw))
      hΩe_pos hg22e_pos hdete_pos
      (fun w hw => hproj_b w (hsub_cyl' hw))
      (fun w hw => hJe_proj w (hsub_cyl hw))
      hstage0 hinit
      (fun w hw hw0 μ ν => hRic_b w (hsub_cyl' hw) hw0 μ ν)
      (fun w hw hw0 => (hRic_and_dRic_e w hw hw0).1)
      (fun w hw hw0 => hdRic_b w (hsub_cyl' hw) hw0)
      (fun w hw hw0 => (hRic_and_dRic_e w hw hw0).2)
  refine ⟨⟨W_out, hW_part⟩, heq6, fun z hz0 hzv hzρ j hj μ ν => ?_⟩
  have habs := abs_lt.mp hzv
  have hz_W : z ∈ W_col := ⟨⟨by linarith, by linarith⟩, hzρ⟩
  have h1 := iteratedFDeriv_jetDoubleNullMetric4_eq_of_stage6_on_open
    hW_col_open Subset.rfl (fun _ hu => projH4_mem_cylH4.mpr hu)
    (hJb_W3.of_le (by norm_num)) (hJe_W3.of_le (by norm_num)) heq6 hz_W hz0 hj μ ν
  obtain ⟨Ω_loc, Rem, hΩ_loc_open, hz_loc, hΩ_loc_sub, hΩ_loc_W, hRem_cd, hoscul, _⟩ :=
    hlocal_oscul z hz_W hz0
  have h2 := iteratedFDeriv_eq_of_sub_coord0_cube hΩ_loc_open
    (((hht_cd_Ω μ ν).of_le h2_le_k3).mono hΩ_loc_sub)
    ((contDiffOn_jetDoubleNullMetric4 (hJe_W3.of_le (by norm_num)) μ ν).mono hΩ_loc_W)
    ((hRem_cd μ ν).of_le (by norm_num))
    (fun w hw => hoscul μ ν w hw)
    hz_loc hz0 hj
  exact h1.trans h2.symm

end TruthMines.SubextremalKerrHorizonGluing
