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

end TruthMines.SubextremalKerrHorizonGluing
