module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrPolarVacuum
public import TruthMines.Results.SubextremalKerrHorizonGluing.DoubleNullVacuumSolve
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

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


/-! ### 2C. Unified Two-Chart (`stereoTransition4`) and `R_π` (`halfTurnPolar4`) Compatibility -/

lemma slicePair4_add_right {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4} {w : Vec4}
    (hsym : (g_K (Φ₀ (projH4 w))).IsSymm) (A B₁ B₂ : Vec4) :
    slicePair4 g_K Φ₀ w A (B₁ + B₂) =
      slicePair4 g_K Φ₀ w A B₁ + slicePair4 g_K Φ₀ w A B₂ := by
  rw [slicePair4_symm hsym, slicePair4_add_left, slicePair4_symm hsym B₁ A,
    slicePair4_symm hsym B₂ A]

lemma slicePair4_sub_right {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4} {w : Vec4}
    (hsym : (g_K (Φ₀ (projH4 w))).IsSymm) (A B₁ B₂ : Vec4) :
    slicePair4 g_K Φ₀ w A (B₁ - B₂) =
      slicePair4 g_K Φ₀ w A B₁ - slicePair4 g_K Φ₀ w A B₂ := by
  rw [slicePair4_symm hsym, slicePair4_sub_left, slicePair4_symm hsym B₁ A,
    slicePair4_symm hsym B₂ A]

lemma slicePair4_smul_right {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4} {w : Vec4}
    (hsym : (g_K (Φ₀ (projH4 w))).IsSymm) (c : ℝ) (A B : Vec4) :
    slicePair4 g_K Φ₀ w A (c • B) = c * slicePair4 g_K Φ₀ w A B := by
  rw [slicePair4_symm hsym, slicePair4_smul_left, slicePair4_symm hsym B A]

private lemma eventually_line_mem_open4 {S : Set Vec4} (hS : IsOpen S) {x : Vec4} (hx : x ∈ S)
    (d : Fin 4) : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • basisVec4 d ∈ S := by
  have hcont : Continuous (fun t : ℝ => x + t • basisVec4 d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hx0 : x + (0 : ℝ) • basisVec4 d ∈ S := by simpa using hx
  exact hcont.continuousAt.preimage_mem_nhds (hS.mem_nhds hx0)

private lemma hasDerivAt_line4 {F : Vec4 → ℝ} {x : Vec4}
    (hF : DifferentiableAt ℝ F x) (d : Fin 4) :
    HasDerivAt (fun t : ℝ => F (x + t • basisVec4 d)) (pderiv4 d F x) 0 := by
  have hx0 : x + (0 : ℝ) • basisVec4 d = x := by simp
  have hF0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • basisVec4 d) := by
    rw [hx0]; exact hF.hasFDerivAt
  have hlin : HasDerivAt (fun t : ℝ => x + t • basisVec4 d) (basisVec4 d) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 d)).const_add x
  exact hF0.comp_hasDerivAt (0 : ℝ) hlin

/-- Intrinsic geometric characterization of `nullSlicePhi1`: any vector `Z ∈ ℝ⁴` that is null,
orthogonal to `V₂` and `V₃`, and satisfies `⟨Z, V₁⟩ = -2 Ω₀²` equals `nullSlicePhi1`. -/
lemma eq_nullSlicePhi1_of_null_and_pairings {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    {Ω₀ : Vec4 → ℝ} {w : Vec4}
    (hsym : (g_K (Φ₀ (projH4 w))).IsSymm)
    (hdet : (g_K (Φ₀ (projH4 w))).det ≠ 0)
    (hΩ : Ω₀ (projH4 w) ≠ 0)
    (h11 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 1 w) = 0)
    (h12 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 2 w) = 0)
    (h13 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 3 w) = 0)
    (hdet0 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 2 w) *
        slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 3 w) (sliceTangentVec4 Φ₀ 3 w) -
      (slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 3 w)) ^ 2 ≠ 0)
    (hcr : slicePair4 g_K Φ₀ w (basisVec4 1) (sliceTangentVec4 Φ₀ 1 w) ≠ 0)
    {Z : Vec4}
    (hZZ : slicePair4 g_K Φ₀ w Z Z = 0)
    (hZ1 : slicePair4 g_K Φ₀ w Z (sliceTangentVec4 Φ₀ 1 w) = -2 * (Ω₀ (projH4 w)) ^ 2)
    (hZ2 : slicePair4 g_K Φ₀ w Z (sliceTangentVec4 Φ₀ 2 w) = 0)
    (hZ3 : slicePair4 g_K Φ₀ w Z (sliceTangentVec4 Φ₀ 3 w) = 0) :
    Z = nullSlicePhi1 g_K Φ₀ Ω₀ w := by
  let Φ₁ := nullSlicePhi1 g_K Φ₀ Ω₀ w
  let V₁ := sliceTangentVec4 Φ₀ 1 w
  obtain ⟨hΦ00, hΦ01, hΦ02, hΦ03⟩ :=
    nullSlicePhi1_pairings hsym hΩ h11 h12 h13 hdet0 hcr
  have h2Ω : 2 * (Ω₀ (projH4 w)) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hΩ)
  let c : ℝ := slicePair4 g_K Φ₀ w Z Φ₁ / (-2 * (Ω₀ (projH4 w)) ^ 2)
  have hc_mul : c * (-2 * (Ω₀ (projH4 w)) ^ 2) = slicePair4 g_K Φ₀ w Z Φ₁ := by
    dsimp [c]; field_simp [h2Ω]
  let D : Vec4 := Z - Φ₁ - c • V₁
  have hD_zero : D = 0 := by
    refine eq_zero_of_slicePair4_zero hsym hdet hΩ h11 h12 h13 hdet0 hcr ?_ ?_ ?_ ?_
    · dsimp [D]
      rw [slicePair4_sub_left, slicePair4_sub_left, slicePair4_smul_left,
        slicePair4_symm hsym V₁ Φ₁]
      change slicePair4 g_K Φ₀ w Z Φ₁ - slicePair4 g_K Φ₀ w Φ₁ Φ₁ -
        c * slicePair4 g_K Φ₀ w Φ₁ V₁ = 0
      rw [hΦ00, hΦ01, hc_mul]; ring
    · dsimp [D]
      rw [slicePair4_sub_left, slicePair4_sub_left, slicePair4_smul_left]
      change slicePair4 g_K Φ₀ w Z V₁ - slicePair4 g_K Φ₀ w Φ₁ V₁ -
        c * slicePair4 g_K Φ₀ w V₁ V₁ = 0
      rw [hZ1, hΦ01, h11]; ring
    · dsimp [D]
      rw [slicePair4_sub_left, slicePair4_sub_left, slicePair4_smul_left, hZ2, hΦ02, h12]; ring
    · dsimp [D]
      rw [slicePair4_sub_left, slicePair4_sub_left, slicePair4_smul_left, hZ3, hΦ03, h13]; ring
  have hZ_eq : Z = Φ₁ + c • V₁ := by
    have h1 : Z - Φ₁ = c • V₁ := sub_eq_zero.mp hD_zero
    calc Z = (Z - Φ₁) + Φ₁ := (sub_add_cancel Z Φ₁).symm
      _ = Φ₁ + c • V₁ := by rw [h1, add_comm]
  have hc_zero : c = 0 := by
    have h0 : slicePair4 g_K Φ₀ w (Φ₁ + c • V₁) (Φ₁ + c • V₁) = 0 := by
      rw [← hZ_eq]; exact hZZ
    rw [slicePair4_add_left, slicePair4_add_right hsym, slicePair4_add_right hsym,
      slicePair4_smul_left, slicePair4_smul_left, slicePair4_smul_right hsym,
      slicePair4_smul_right hsym, slicePair4_symm hsym V₁ Φ₁] at h0
    change slicePair4 g_K Φ₀ w Φ₁ Φ₁ + c * slicePair4 g_K Φ₀ w Φ₁ V₁ +
      (c * slicePair4 g_K Φ₀ w Φ₁ V₁ + c * (c * slicePair4 g_K Φ₀ w V₁ V₁)) = 0 at h0
    rw [hΦ00, hΦ01, h11] at h0
    have h4 : c * (-4 * (Ω₀ (projH4 w)) ^ 2) = 0 := by linarith
    exact (mul_eq_zero.mp h4).resolve_right
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ))
  rw [hZ_eq, hc_zero, zero_smul, add_zero]

/-- Chain rule for `jacobianMat4 (h ∘ f)`. -/
lemma jacobianMat4_comp {f h : Vec4 → Vec4} {x : Vec4}
    (hh : DifferentiableAt ℝ h (f x)) (hf : DifferentiableAt ℝ f x) :
    jacobianMat4 (h ∘ f) x = jacobianMat4 h (f x) * jacobianMat4 f x := by
  ext α j
  have hh_α : DifferentiableAt ℝ (fun y => h y α) (f x) :=
    ((coordCLM4 α).contDiff.differentiable one_ne_zero (h (f x))).comp (f x) hh
  change pderiv4 j (fun z => h (f z) α) x =
    ∑ m : Fin 4, jacobianMat4 h (f x) α m * jacobianMat4 f x m j
  rw [pderiv4_comp_vec4 hh_α hf j]
  rfl

/-- Functoriality `(h ∘ f)^* g = f^* (h^* g)` of `pullbackSym2_4`. -/
lemma pullbackSym2_4_comp {f h : Vec4 → Vec4} (g : Sym2Field4) {x : Vec4}
    (hh : DifferentiableAt ℝ h (f x)) (hf : DifferentiableAt ℝ f x) :
    pullbackSym2_4 (h ∘ f) g x = pullbackSym2_4 f (pullbackSym2_4 h g) x := by
  unfold pullbackSym2_4
  simp only [Function.comp_apply, jacobianMat4_comp hh hf, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Directional derivative along coordinate `d` when `T (z + t • basisVec4 d) = T z + t • basisVec4 d`. -/
lemma pderiv4_comp_shift {F : Vec4 → ℝ} {T : Vec4 → Vec4} {d : Fin 4} {z : Vec4}
    (hT_shift : ∀ t : ℝ, T (z + t • basisVec4 d) = T z + t • basisVec4 d)
    (hF : DifferentiableAt ℝ F (T z)) (hT : DifferentiableAt ℝ T z) :
    pderiv4 d (fun w => F (T w)) z = pderiv4 d F (T z) := by
  have hd_comp : DifferentiableAt ℝ (fun w => F (T w)) z := hF.comp z hT
  have hfn : (fun t : ℝ => F (T (z + t • basisVec4 d))) =
      fun t : ℝ => F (T z + t • basisVec4 d) := funext fun t => congr_arg F (hT_shift t)
  refine pderiv4_eq_of_hasDerivAt hd_comp ?_
  rw [hfn]
  exact hasDerivAt_line4 hF d

/-- If `T` shifts coordinate `0` linearly (`T (w + t • e_0) = T w + t • e_0`) and its Jacobian is
independent of coordinate `0`, then matching `0, 1, 2` `u`-derivatives of `H₁` and `H₂` at `T p`
implies matching `0, 1, 2` `u`-derivatives of `pullbackSym2_4 T H₁` and `pullbackSym2_4 T H₂` at `p`. -/
lemma pderiv4_zero_pullback_indep0 {U_T Ω₂ : Set Vec4}
    (hUT : IsOpen U_T) (hΩ₂ : IsOpen Ω₂)
    {T : Vec4 → Vec4}
    (hT_cd : ContDiffOn ℝ 3 T U_T)
    (hT_shift0 : ∀ z : Vec4, ∀ t : ℝ, T (z + t • basisVec4 0) = T z + t • basisVec4 0)
    (hJT_indep0 : ∀ z ∈ U_T, ∀ t : ℝ, z + t • basisVec4 0 ∈ U_T →
      jacobianMat4 T (z + t • basisVec4 0) = jacobianMat4 T z)
    {H₁ H₂ : Sym2Field4}
    (hH₁_cd : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun y => H₁ y α β) Ω₂)
    (hH₂_cd : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun y => H₂ y α β) Ω₂)
    {p : Vec4} (hp_T : p ∈ U_T) (hTp_Ω : T p ∈ Ω₂)
    (h0 : ∀ α β : Fin 4, H₁ (T p) α β = H₂ (T p) α β)
    (h1 : ∀ α β : Fin 4,
      pderiv4 0 (fun y => H₁ y α β) (T p) = pderiv4 0 (fun y => H₂ y α β) (T p))
    (h2 : ∀ α β : Fin 4,
      pderiv4 0 (pderiv4 0 (fun y => H₁ y α β)) (T p) =
        pderiv4 0 (pderiv4 0 (fun y => H₂ y α β)) (T p)) :
    (∀ i j : Fin 4, pullbackSym2_4 T H₁ p i j = pullbackSym2_4 T H₂ p i j) ∧
    (∀ i j : Fin 4,
      pderiv4 0 (fun w => pullbackSym2_4 T H₁ w i j) p =
        pderiv4 0 (fun w => pullbackSym2_4 T H₂ w i j) p) ∧
    (∀ i j : Fin 4,
      pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 T H₁ w i j)) p =
        pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 T H₂ w i j)) p) := by
  let S := {w ∈ U_T | T w ∈ Ω₂}
  have hS_open : IsOpen S :=
    isOpen_inter_preimage_of_continuousOn hUT hΩ₂ hT_cd.continuousOn
  have hp_S : p ∈ S := ⟨hp_T, hTp_Ω⟩
  have hpb_derivs : ∀ (H : Sym2Field4),
      (∀ α β : Fin 4, ContDiffOn ℝ 2 (fun y => H y α β) Ω₂) →
      ∀ i j : Fin 4,
        pderiv4 0 (fun w => pullbackSym2_4 T H w i j) p =
          (∑ α : Fin 4, ∑ β : Fin 4,
            jacobianMat4 T p α i * pderiv4 0 (fun y => H y α β) (T p) * jacobianMat4 T p β j) ∧
        pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 T H w i j)) p =
          (∑ α : Fin 4, ∑ β : Fin 4,
            jacobianMat4 T p α i *
              pderiv4 0 (pderiv4 0 (fun y => H y α β)) (T p) * jacobianMat4 T p β j) := by
    intro H hH_cd i j
    have hJT_cd2 : ∀ α k : Fin 4, ContDiffOn ℝ 2 (fun w => jacobianMat4 T w α k) U_T :=
      fun α k => contDiffOn_pderiv4_of_open 2 k hUT
        ((coordCLM4 α).contDiff.comp_contDiffOn (by simpa using hT_cd))
    have hpb_cd2 : ContDiffOn ℝ 2 (fun w => pullbackSym2_4 T H w i j) S := by
      have hfn : (fun w => pullbackSym2_4 T H w i j) =
          fun w => ∑ α : Fin 4, ∑ β : Fin 4,
            (jacobianMat4 T w α i * H (T w) α β) * jacobianMat4 T w β j := by
        ext w; simp [pullbackSym2_4_apply, jacobianMat4, mul_comm, mul_assoc]
      rw [hfn]
      exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
        (((hJT_cd2 α i).mono fun _ hw => hw.1).mul
          ((hH_cd α β).comp ((hT_cd.of_le (by norm_num)).mono fun _ hw => hw.1)
            fun _ hw => hw.2)).mul ((hJT_cd2 β j).mono fun _ hw => hw.1)
    have hp1_on_S : ∀ w ∈ S,
        pderiv4 0 (fun u => pullbackSym2_4 T H u i j) w =
          ∑ α : Fin 4, ∑ β : Fin 4,
            jacobianMat4 T w α i * pderiv4 0 (fun y => H y α β) (T w) * jacobianMat4 T w β j := by
      intro w hw
      have hd_pb : DifferentiableAt ℝ (fun u => pullbackSym2_4 T H u i j) w :=
        (hpb_cd2.contDiffAt (hS_open.mem_nhds hw)).differentiableAt (by norm_num)
      have hline_eq : (fun t : ℝ => pullbackSym2_4 T H (w + t • basisVec4 0) i j) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ => ∑ α : Fin 4, ∑ β : Fin 4,
            (jacobianMat4 T w α i * jacobianMat4 T w β j) *
              H (T w + t • basisVec4 0) α β := by
        filter_upwards [eventually_line_mem_open4 hUT hw.1 0] with t ht
        have hJ_t := hJT_indep0 w hw.1 t ht
        have hT_t := hT_shift0 w t
        unfold pullbackSym2_4
        rw [hJ_t, hT_t]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
      have hsum_deriv : HasDerivAt
          (fun t : ℝ => ∑ α : Fin 4, ∑ β : Fin 4,
            (jacobianMat4 T w α i * jacobianMat4 T w β j) * H (T w + t • basisVec4 0) α β)
          (∑ α : Fin 4, ∑ β : Fin 4,
            jacobianMat4 T w α i * pderiv4 0 (fun y => H y α β) (T w) * jacobianMat4 T w β j) 0 :=
        HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => by
          have hd_H : DifferentiableAt ℝ (fun y => H y α β) (T w) :=
            ((hH_cd α β).contDiffAt (hΩ₂.mem_nhds hw.2)).differentiableAt (by norm_num)
          exact ((hasDerivAt_line4 hd_H 0).const_mul
            (jacobianMat4 T w α i * jacobianMat4 T w β j)).congr_deriv (by ring)
      exact pderiv4_eq_of_hasDerivAt hd_pb (hsum_deriv.congr_of_eventuallyEq hline_eq)
    refine ⟨hp1_on_S p hp_S, ?_⟩
    have hd_p1 : DifferentiableAt ℝ (pderiv4 0 (fun u => pullbackSym2_4 T H u i j)) p :=
      ((contDiffOn_pderiv4_of_open 1 0 hS_open hpb_cd2).contDiffAt
        (hS_open.mem_nhds hp_S)).differentiableAt one_ne_zero
    have hline2_eq :
        (fun t : ℝ => pderiv4 0 (fun u => pullbackSym2_4 T H u i j) (p + t • basisVec4 0))
          =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => ∑ α : Fin 4, ∑ β : Fin 4,
          (jacobianMat4 T p α i * jacobianMat4 T p β j) *
            pderiv4 0 (fun y => H y α β) (T p + t • basisVec4 0) := by
      filter_upwards [eventually_line_mem_open4 hS_open hp_S 0] with t ht
      rw [hp1_on_S _ ht, hJT_indep0 p hp_T t ht.1, hT_shift0 p t]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    have hsum2_deriv : HasDerivAt
        (fun t : ℝ => ∑ α : Fin 4, ∑ β : Fin 4,
          (jacobianMat4 T p α i * jacobianMat4 T p β j) *
            pderiv4 0 (fun y => H y α β) (T p + t • basisVec4 0))
        (∑ α : Fin 4, ∑ β : Fin 4,
          jacobianMat4 T p α i *
            pderiv4 0 (pderiv4 0 (fun y => H y α β)) (T p) * jacobianMat4 T p β j) 0 :=
      HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => by
        have hd_pH : DifferentiableAt ℝ (pderiv4 0 (fun y => H y α β)) (T p) :=
          ((contDiffOn_pderiv4_of_open 1 0 hΩ₂ (hH_cd α β)).contDiffAt
            (hΩ₂.mem_nhds hTp_Ω)).differentiableAt one_ne_zero
        exact ((hasDerivAt_line4 hd_pH 0).const_mul
          (jacobianMat4 T p α i * jacobianMat4 T p β j)).congr_deriv (by ring)
    exact pderiv4_eq_of_hasDerivAt hd_p1 (hsum2_deriv.congr_of_eventuallyEq hline2_eq)
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold pullbackSym2_4
    simp only [Matrix.mul_apply, Matrix.transpose_apply, h0]
  · intro i j
    rw [(hpb_derivs H₁ hH₁_cd i j).1, (hpb_derivs H₂ hH₂_cd i j).1]
    simp only [h1]
  · intro i j
    rw [(hpb_derivs H₁ hH₁_cd i j).2, (hpb_derivs H₂ hH₂_cd i j).2]
    simp only [h2]

private lemma pderiv4_two_prod3_diff {S : Set Vec4} (hS : IsOpen S)
    {c₁ a₁ b₁ c₂ a₂ b₂ : Vec4 → ℝ}
    (hc₁ : ContDiffOn ℝ 2 c₁ S) (ha₁ : ContDiffOn ℝ 2 a₁ S) (hb₁ : ContDiffOn ℝ 2 b₁ S)
    (hc₂ : ContDiffOn ℝ 2 c₂ S) (ha₂ : ContDiffOn ℝ 2 a₂ S) (hb₂ : ContDiffOn ℝ 2 b₂ S)
    {p : Vec4} (hp : p ∈ S)
    (hc0 : c₁ p = c₂ p) (ha0 : a₁ p = a₂ p) (hb0 : b₁ p = b₂ p)
    (hc1 : pderiv4 0 c₁ p = pderiv4 0 c₂ p) :
    pderiv4 0 (fun w => c₁ w * a₁ w * b₁ w) p -
        pderiv4 0 (fun w => c₂ w * a₂ w * b₂ w) p =
      c₂ p * ((pderiv4 0 a₁ p - pderiv4 0 a₂ p) * b₂ p +
        a₂ p * (pderiv4 0 b₁ p - pderiv4 0 b₂ p)) ∧
    (pderiv4 0 a₁ p = pderiv4 0 a₂ p → pderiv4 0 b₁ p = pderiv4 0 b₂ p →
      pderiv4 0 (pderiv4 0 (fun w => c₁ w * a₁ w * b₁ w)) p -
          pderiv4 0 (pderiv4 0 (fun w => c₂ w * a₂ w * b₂ w)) p =
        (pderiv4 0 (pderiv4 0 c₁) p - pderiv4 0 (pderiv4 0 c₂) p) * a₂ p * b₂ p +
          c₂ p * ((pderiv4 0 (pderiv4 0 a₁) p - pderiv4 0 (pderiv4 0 a₂) p) * b₂ p +
            a₂ p * (pderiv4 0 (pderiv4 0 b₁) p - pderiv4 0 (pderiv4 0 b₂) p))) := by
  have hexpand : ∀ (c a b : Vec4 → ℝ),
      ContDiffOn ℝ 2 c S → ContDiffOn ℝ 2 a S → ContDiffOn ℝ 2 b S →
      pderiv4 0 (fun w => c w * a w * b w) p =
        pderiv4 0 c p * a p * b p + c p * pderiv4 0 a p * b p + c p * a p * pderiv4 0 b p ∧
      pderiv4 0 (pderiv4 0 (fun w => c w * a w * b w)) p =
        pderiv4 0 (pderiv4 0 c) p * a p * b p +
        c p * pderiv4 0 (pderiv4 0 a) p * b p +
        c p * a p * pderiv4 0 (pderiv4 0 b) p +
        2 * (pderiv4 0 c p * pderiv4 0 a p * b p +
             pderiv4 0 c p * a p * pderiv4 0 b p +
             c p * pderiv4 0 a p * pderiv4 0 b p) := by
    intro c a b hc ha hb
    have hdc : ∀ w ∈ S, DifferentiableAt ℝ c w := fun w hw =>
      (hc.contDiffAt (hS.mem_nhds hw)).differentiableAt (by norm_num)
    have hda : ∀ w ∈ S, DifferentiableAt ℝ a w := fun w hw =>
      (ha.contDiffAt (hS.mem_nhds hw)).differentiableAt (by norm_num)
    have hdb : ∀ w ∈ S, DifferentiableAt ℝ b w := fun w hw =>
      (hb.contDiffAt (hS.mem_nhds hw)).differentiableAt (by norm_num)
    have hp1_on : ∀ w ∈ S,
        pderiv4 0 (fun u => c u * a u * b u) w =
          (pderiv4 0 c w * a w) * b w + (c w * pderiv4 0 a w) * b w +
            (c w * a w) * pderiv4 0 b w := by
      intro w hw
      rw [pderiv4_mul (f₁ := fun u => c u * a u) (f₂ := b)
          ((hdc w hw).mul (hda w hw)) (hdb w hw) 0,
        pderiv4_mul (f₁ := c) (f₂ := a) (hdc w hw) (hda w hw) 0]
      ring
    refine ⟨hp1_on p hp, ?_⟩
    have hev : pderiv4 0 (fun u => c u * a u * b u) =ᶠ[𝓝 p]
        fun w => ((pderiv4 0 c w * a w) * b w + (c w * pderiv4 0 a w) * b w) +
          (c w * a w) * pderiv4 0 b w := by
      filter_upwards [hS.mem_nhds hp] with w hw using hp1_on w hw
    have hd_pc : DifferentiableAt ℝ (pderiv4 0 c) p :=
      ((contDiffOn_pderiv4_of_open 1 0 hS hc).contDiffAt
        (hS.mem_nhds hp)).differentiableAt one_ne_zero
    have hd_pa : DifferentiableAt ℝ (pderiv4 0 a) p :=
      ((contDiffOn_pderiv4_of_open 1 0 hS ha).contDiffAt
        (hS.mem_nhds hp)).differentiableAt one_ne_zero
    have hd_pb : DifferentiableAt ℝ (pderiv4 0 b) p :=
      ((contDiffOn_pderiv4_of_open 1 0 hS hb).contDiffAt
        (hS.mem_nhds hp)).differentiableAt one_ne_zero
    have hcp := hdc p hp
    have hap := hda p hp
    have hbp := hdb p hp
    rw [pderiv4_eq_of_eventuallyEq hev 0,
      pderiv4_add
        (f₁ := fun w => (pderiv4 0 c w * a w) * b w + (c w * pderiv4 0 a w) * b w)
        (f₂ := fun w => (c w * a w) * pderiv4 0 b w)
        (((hd_pc.mul hap).mul hbp).add ((hcp.mul hd_pa).mul hbp))
        ((hcp.mul hap).mul hd_pb) 0,
      pderiv4_add
        (f₁ := fun w => (pderiv4 0 c w * a w) * b w)
        (f₂ := fun w => (c w * pderiv4 0 a w) * b w)
        ((hd_pc.mul hap).mul hbp) ((hcp.mul hd_pa).mul hbp) 0,
      pderiv4_mul (f₁ := fun w => pderiv4 0 c w * a w) (f₂ := b) (hd_pc.mul hap) hbp 0,
      pderiv4_mul (f₁ := pderiv4 0 c) (f₂ := a) hd_pc hap 0,
      pderiv4_mul (f₁ := fun w => c w * pderiv4 0 a w) (f₂ := b) (hcp.mul hd_pa) hbp 0,
      pderiv4_mul (f₁ := c) (f₂ := pderiv4 0 a) hcp hd_pa 0,
      pderiv4_mul (f₁ := fun w => c w * a w) (f₂ := pderiv4 0 b) (hcp.mul hap) hd_pb 0,
      pderiv4_mul (f₁ := c) (f₂ := a) hcp hap 0]
    ring
  obtain ⟨h1_1, h2_1⟩ := hexpand c₁ a₁ b₁ hc₁ ha₁ hb₁
  obtain ⟨h1_2, h2_2⟩ := hexpand c₂ a₂ b₂ hc₂ ha₂ hb₂
  refine ⟨?_, fun ha1 hb1 => ?_⟩
  · rw [h1_1, h1_2, hc0, ha0, hb0, hc1]; ring
  · rw [h2_1, h2_2, hc0, ha0, hb0, hc1, ha1, hb1]; ring

/-- Direct `0, 1, 2` transverse `u`-derivative comparison of `pullbackSym2_4 Ψ_B g₂` and
`pullbackSym2_4 Ψ_A g₂` along `{p 0 = 0}` when `Ψ_B` and `Ψ_A` agree to first order in `u` along
`{q ∈ S | q 0 = 0}`. -/
lemma pullback_jet2_diff_of_jet1_eq_on_H {S U₂ : Set Vec4}
    (hS : IsOpen S) (hU₂ : IsOpen U₂)
    {g₂ : Sym2Field4}
    (hg₂_cd : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun z => g₂ z α β) U₂)
    (hg₂_symm : ∀ z ∈ U₂, (g₂ z).IsSymm)
    {Ψ_B Ψ_A : Vec4 → Vec4}
    (hΨB_cd : ContDiffOn ℝ 3 Ψ_B S) (hΨA_cd : ContDiffOn ℝ 3 Ψ_A S)
    (hΨB_maps : MapsTo Ψ_B S U₂) (hΨA_maps : MapsTo Ψ_A S U₂)
    (h0_on_H : ∀ q ∈ S, q 0 = 0 → Ψ_B q = Ψ_A q)
    (h1_on_H : ∀ q ∈ S, q 0 = 0 → ∀ α : Fin 4,
      pderiv4 0 (fun w => Ψ_B w α) q = pderiv4 0 (fun w => Ψ_A w α) q)
    {p : Vec4} (hp : p ∈ S) (hp0 : p 0 = 0) :
    let h_B := pullbackSym2_4 Ψ_B g₂
    let h_A := pullbackSym2_4 Ψ_A g₂
    let Δ₂ : Vec4 → Vec4 := fun w => WithLp.toLp 2 fun α =>
      pderiv4 0 (pderiv4 0 (fun u => Ψ_B u α)) w -
        pderiv4 0 (pderiv4 0 (fun u => Ψ_A u α)) w
    let V_A : Fin 4 → Vec4 := fun k => WithLp.toLp 2 fun α => pderiv4 k (fun w => Ψ_A w α) p
    (∀ k : Fin 4, ∀ α : Fin 4, pderiv4 k (fun w => Ψ_B w α) p = V_A k α) ∧
    (∀ i j : Fin 4, h_B p i j = h_A p i j) ∧
    (∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      pderiv4 0 (fun w => h_B w i j) p = pderiv4 0 (fun w => h_A w i j) p) ∧
    pderiv4 0 (fun w => h_B w 0 0) p - pderiv4 0 (fun w => h_A w 0 0) p =
      2 * bilinForm4 (g₂ (Ψ_A p)) (Δ₂ p) (V_A 0) ∧
    (∀ j : Fin 4, j ≠ 0 →
      pderiv4 0 (fun w => h_B w 0 j) p - pderiv4 0 (fun w => h_A w 0 j) p =
        bilinForm4 (g₂ (Ψ_A p)) (Δ₂ p) (V_A j)) ∧
    (∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      pderiv4 0 (pderiv4 0 (fun w => h_B w i j)) p -
          pderiv4 0 (pderiv4 0 (fun w => h_A w i j)) p =
        (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 μ (fun z => g₂ z α β) (Ψ_A p) * Δ₂ p μ * V_A i α * V_A j β) +
        (∑ α : Fin 4, ∑ β : Fin 4,
          g₂ (Ψ_A p) α β *
            (pderiv4 i (fun w => Δ₂ w α) p * V_A j β +
             V_A i α * pderiv4 j (fun w => Δ₂ w β) p))) := by
  intro h_B h_A Δ₂ V_A
  have hΨ_p : Ψ_B p = Ψ_A p := h0_on_H p hp hp0
  have hΨA_mem : Ψ_A p ∈ U₂ := hΨA_maps hp
  have hsym_p : (g₂ (Ψ_A p)).IsSymm := hg₂_symm _ hΨA_mem
  have hΨB_c3 : ∀ α : Fin 4, ContDiffOn ℝ 3 (fun w => Ψ_B w α) S :=
    fun α => (coordCLM4 α).contDiff.comp_contDiffOn hΨB_cd
  have hΨA_c3 : ∀ α : Fin 4, ContDiffOn ℝ 3 (fun w => Ψ_A w α) S :=
    fun α => (coordCLM4 α).contDiff.comp_contDiffOn hΨA_cd
  have h1_all_on_H : ∀ q ∈ S, q 0 = 0 → ∀ k : Fin 4, ∀ α : Fin 4,
      pderiv4 k (fun w => Ψ_B w α) q = pderiv4 k (fun w => Ψ_A w α) q := by
    intro q hq hq0 k α
    by_cases hk : k = 0
    · subst hk; exact h1_on_H q hq hq0 α
    · have h0k : (0 : Fin 4) ≠ k := Ne.symm hk
      have hdB : DifferentiableAt ℝ (fun w => Ψ_B w α) q :=
        ((hΨB_c3 α).contDiffAt (hS.mem_nhds hq)).differentiableAt (by norm_num)
      have hdA : DifferentiableAt ℝ (fun w => Ψ_A w α) q :=
        ((hΨA_c3 α).contDiffAt (hS.mem_nhds hq)).differentiableAt (by norm_num)
      have hline_eq : (fun t : ℝ => Ψ_B (q + t • basisVec4 k) α) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ => Ψ_A (q + t • basisVec4 k) α := by
        filter_upwards [eventually_line_mem_open4 hS hq k] with t ht
        have ht0 : (q + t • basisVec4 k) 0 = 0 := by simp [hq0, basisVec4_apply, h0k]
        rw [h0_on_H _ ht ht0]
      exact pderiv4_eq_of_hasDerivAt hdB ((hasDerivAt_line4 hdA k).congr_of_eventuallyEq hline_eq)
  have h0k_p : ∀ k : Fin 4, k ≠ 0 → ∀ α : Fin 4,
      pderiv4 0 (pderiv4 k (fun w => Ψ_B w α)) p =
        pderiv4 0 (pderiv4 k (fun w => Ψ_A w α)) p := by
    intro k hk α
    have h0k : (0 : Fin 4) ≠ k := Ne.symm hk
    rw [pderiv4_comm 0 k (((hΨB_c3 α).contDiffAt (hS.mem_nhds hp)).of_le (by norm_num)),
      pderiv4_comm 0 k (((hΨA_c3 α).contDiffAt (hS.mem_nhds hp)).of_le (by norm_num))]
    have hdB0 : DifferentiableAt ℝ (pderiv4 0 (fun w => Ψ_B w α)) p :=
      ((contDiffOn_pderiv4_of_open 2 0 hS (hΨB_c3 α)).contDiffAt
        (hS.mem_nhds hp)).differentiableAt (by norm_num)
    have hdA0 : DifferentiableAt ℝ (pderiv4 0 (fun w => Ψ_A w α)) p :=
      ((contDiffOn_pderiv4_of_open 2 0 hS (hΨA_c3 α)).contDiffAt
        (hS.mem_nhds hp)).differentiableAt (by norm_num)
    have hline_eq : (fun t : ℝ => pderiv4 0 (fun w => Ψ_B w α) (p + t • basisVec4 k)) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => pderiv4 0 (fun w => Ψ_A w α) (p + t • basisVec4 k) := by
      filter_upwards [eventually_line_mem_open4 hS hp k] with t ht
      have ht0 : (p + t • basisVec4 k) 0 = 0 := by simp [hp0, basisVec4_apply, h0k]
      exact h1_on_H _ ht ht0 α
    exact pderiv4_eq_of_hasDerivAt hdB0 ((hasDerivAt_line4 hdA0 k).congr_of_eventuallyEq hline_eq)
  have h00k_p : ∀ k : Fin 4, k ≠ 0 → ∀ α : Fin 4,
      pderiv4 0 (pderiv4 0 (pderiv4 k (fun w => Ψ_B w α))) p -
        pderiv4 0 (pderiv4 0 (pderiv4 k (fun w => Ψ_A w α))) p =
        pderiv4 k (fun w => Δ₂ w α) p := by
    intro k hk α
    have hcomm3 : ∀ (Ψ : Vec4 → Vec4), ContDiffOn ℝ 3 (fun w => Ψ w α) S →
        pderiv4 0 (pderiv4 0 (pderiv4 k (fun w => Ψ w α))) p =
          pderiv4 k (pderiv4 0 (pderiv4 0 (fun w => Ψ w α))) p := by
      intro Ψ hΨ
      have hev : pderiv4 0 (pderiv4 k (fun w => Ψ w α)) =ᶠ[𝓝 p]
          pderiv4 k (pderiv4 0 (fun w => Ψ w α)) := by
        filter_upwards [hS.mem_nhds hp] with w hw using
          pderiv4_comm 0 k (((hΨ.contDiffAt (hS.mem_nhds hw)).of_le (by norm_num)))
      rw [pderiv4_eq_of_eventuallyEq hev 0,
        pderiv4_comm 0 k ((contDiffOn_pderiv4_of_open 2 0 hS hΨ).contDiffAt (hS.mem_nhds hp))]
    rw [hcomm3 Ψ_B (hΨB_c3 α), hcomm3 Ψ_A (hΨA_c3 α)]
    have hdB2 : DifferentiableAt ℝ (pderiv4 0 (pderiv4 0 (fun w => Ψ_B w α))) p :=
      ((contDiffOn_pderiv4_of_open 1 0 hS
        (contDiffOn_pderiv4_of_open 2 0 hS (hΨB_c3 α))).contDiffAt
        (hS.mem_nhds hp)).differentiableAt one_ne_zero
    have hdA2 : DifferentiableAt ℝ (pderiv4 0 (pderiv4 0 (fun w => Ψ_A w α))) p :=
      ((contDiffOn_pderiv4_of_open 1 0 hS
        (contDiffOn_pderiv4_of_open 2 0 hS (hΨA_c3 α))).contDiffAt
        (hS.mem_nhds hp)).differentiableAt one_ne_zero
    exact (pderiv4_sub hdB2 hdA2 k).symm
  have hg_comp_c2 : ∀ (Ψ : Vec4 → Vec4), ContDiffOn ℝ 3 Ψ S → MapsTo Ψ S U₂ →
      ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun w => g₂ (Ψ w) α β) S :=
    fun _ hΨ hmaps α β => (hg₂_cd α β).comp (hΨ.of_le (by norm_num)) hmaps
  have hg_p1_eq : ∀ α β : Fin 4,
      pderiv4 0 (fun w => g₂ (Ψ_B w) α β) p = pderiv4 0 (fun w => g₂ (Ψ_A w) α β) p := by
    intro α β
    have hd_gB : DifferentiableAt ℝ (fun z => g₂ z α β) (Ψ_B p) :=
      ((hg₂_cd α β).contDiffAt (hU₂.mem_nhds (hΨB_maps hp))).differentiableAt (by norm_num)
    have hd_gA : DifferentiableAt ℝ (fun z => g₂ z α β) (Ψ_A p) :=
      ((hg₂_cd α β).contDiffAt (hU₂.mem_nhds hΨA_mem)).differentiableAt (by norm_num)
    rw [pderiv4_comp_vec4 hd_gB ((hΨB_cd.contDiffAt (hS.mem_nhds hp)).differentiableAt (by norm_num)) 0,
      pderiv4_comp_vec4 hd_gA ((hΨA_cd.contDiffAt (hS.mem_nhds hp)).differentiableAt (by norm_num)) 0,
      hΨ_p]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [jacobianMat4, h1_on_H p hp hp0 μ]
  have hg_p2_diff : ∀ α β : Fin 4,
      pderiv4 0 (pderiv4 0 (fun w => g₂ (Ψ_B w) α β)) p -
        pderiv4 0 (pderiv4 0 (fun w => g₂ (Ψ_A w) α β)) p =
        ∑ μ : Fin 4, pderiv4 μ (fun z => g₂ z α β) (Ψ_A p) * Δ₂ p μ := by
    intro α β
    have hexp_g2 : ∀ (Ψ : Vec4 → Vec4), ContDiffOn ℝ 3 Ψ S → MapsTo Ψ S U₂ →
        pderiv4 0 (pderiv4 0 (fun w => g₂ (Ψ w) α β)) p =
          ∑ μ : Fin 4,
            ((∑ ν : Fin 4, pderiv4 ν (pderiv4 μ (fun z => g₂ z α β)) (Ψ p) *
                pderiv4 0 (fun u => Ψ u ν) p) * pderiv4 0 (fun u => Ψ u μ) p +
              pderiv4 μ (fun z => g₂ z α β) (Ψ p) *
                pderiv4 0 (pderiv4 0 (fun u => Ψ u μ)) p) := by
      intro Ψ hΨ hmaps
      have hev : pderiv4 0 (fun w => g₂ (Ψ w) α β) =ᶠ[𝓝 p]
          fun w => ∑ μ : Fin 4, pderiv4 μ (fun z => g₂ z α β) (Ψ w) *
            pderiv4 0 (fun u => Ψ u μ) w := by
        filter_upwards [hS.mem_nhds hp] with w hw
        have hd_g : DifferentiableAt ℝ (fun z => g₂ z α β) (Ψ w) :=
          ((hg₂_cd α β).contDiffAt (hU₂.mem_nhds (hmaps hw))).differentiableAt (by norm_num)
        have hd_Ψ : DifferentiableAt ℝ Ψ w :=
          (hΨ.contDiffAt (hS.mem_nhds hw)).differentiableAt (by norm_num)
        simpa [jacobianMat4] using pderiv4_comp_vec4 hd_g hd_Ψ 0
      have hd_pg : ∀ μ : Fin 4, DifferentiableAt ℝ (pderiv4 μ (fun z => g₂ z α β)) (Ψ p) :=
        fun μ => ((contDiffOn_pderiv4_of_open 1 μ hU₂ (hg₂_cd α β)).contDiffAt
          (hU₂.mem_nhds (hmaps hp))).differentiableAt one_ne_zero
      have hd_Ψp : DifferentiableAt ℝ Ψ p :=
        (hΨ.contDiffAt (hS.mem_nhds hp)).differentiableAt (by norm_num)
      have hd_pΨ : ∀ μ : Fin 4, DifferentiableAt ℝ (pderiv4 0 (fun u => Ψ u μ)) p := fun μ =>
        ((contDiffOn_pderiv4_of_open 2 0 hS
          ((coordCLM4 μ).contDiff.comp_contDiffOn hΨ)).contDiffAt
          (hS.mem_nhds hp)).differentiableAt (by norm_num)
      rw [pderiv4_eq_of_eventuallyEq hev 0,
        pderiv4_sum Finset.univ
          (f := fun μ w => pderiv4 μ (fun z => g₂ z α β) (Ψ w) * pderiv4 0 (fun u => Ψ u μ) w)
          (fun μ _ => ((hd_pg μ).comp p hd_Ψp).mul (hd_pΨ μ)) 0]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [pderiv4_mul (f₁ := fun w => pderiv4 μ (fun z => g₂ z α β) (Ψ w))
          (f₂ := pderiv4 0 (fun u => Ψ u μ)) ((hd_pg μ).comp p hd_Ψp) (hd_pΨ μ) 0,
        pderiv4_comp_vec4 (hd_pg μ) hd_Ψp 0]
      rfl
    rw [hexp_g2 Ψ_B hΨB_cd hΨB_maps, hexp_g2 Ψ_A hΨA_cd hΨA_maps, hΨ_p, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [h1_on_H p hp hp0, Δ₂]
    ring
  have hpΨ_c2 : ∀ (Ψ : Vec4 → Vec4), (∀ α : Fin 4, ContDiffOn ℝ 3 (fun w => Ψ w α) S) →
      ∀ k α : Fin 4, ContDiffOn ℝ 2 (pderiv4 k (fun w => Ψ w α)) S :=
    fun _ hΨ k α => contDiffOn_pderiv4_of_open 2 k hS (hΨ α)
  have hterm_cd1 : ∀ (Ψ : Vec4 → Vec4), ContDiffOn ℝ 3 Ψ S → MapsTo Ψ S U₂ →
      (∀ α : Fin 4, ContDiffOn ℝ 3 (fun w => Ψ w α) S) →
      ∀ i j α β : Fin 4,
        DifferentiableAt ℝ (fun w =>
          g₂ (Ψ w) α β * pderiv4 i (fun z => Ψ z α) w * pderiv4 j (fun z => Ψ z β) w) p :=
    fun Ψ hΨ hm hΨ3 i j α β =>
      ((((hg_comp_c2 Ψ hΨ hm α β).mul (hpΨ_c2 Ψ hΨ3 i α)).mul (hpΨ_c2 Ψ hΨ3 j β)).contDiffAt
        (hS.mem_nhds hp)).differentiableAt (by norm_num)
  have hp1_sum_diff : ∀ i j : Fin 4,
      pderiv4 0 (fun w => h_B w i j) p - pderiv4 0 (fun w => h_A w i j) p =
        ∑ α : Fin 4, ∑ β : Fin 4,
          g₂ (Ψ_A p) α β *
            ((pderiv4 0 (pderiv4 i (fun z => Ψ_B z α)) p -
                pderiv4 0 (pderiv4 i (fun z => Ψ_A z α)) p) * V_A j β +
              V_A i α *
                (pderiv4 0 (pderiv4 j (fun z => Ψ_B z β)) p -
                  pderiv4 0 (pderiv4 j (fun z => Ψ_A z β)) p)) := by
    intro i j
    have hB_fn : (fun w => h_B w i j) = fun w => ∑ α : Fin 4, ∑ β : Fin 4,
        g₂ (Ψ_B w) α β * pderiv4 i (fun z => Ψ_B z α) w * pderiv4 j (fun z => Ψ_B z β) w := by
      ext w; exact pullbackSym2_4_apply Ψ_B g₂ w i j
    have hA_fn : (fun w => h_A w i j) = fun w => ∑ α : Fin 4, ∑ β : Fin 4,
        g₂ (Ψ_A w) α β * pderiv4 i (fun z => Ψ_A z α) w * pderiv4 j (fun z => Ψ_A z β) w := by
      ext w; exact pullbackSym2_4_apply Ψ_A g₂ w i j
    rw [hB_fn, hA_fn,
      pderiv4_sum Finset.univ (fun α _ => DifferentiableAt.fun_sum fun β _ =>
        hterm_cd1 Ψ_B hΨB_cd hΨB_maps hΨB_c3 i j α β) 0,
      pderiv4_sum Finset.univ (fun α _ => DifferentiableAt.fun_sum fun β _ =>
        hterm_cd1 Ψ_A hΨA_cd hΨA_maps hΨA_c3 i j α β) 0,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pderiv4_sum Finset.univ (fun β _ => hterm_cd1 Ψ_B hΨB_cd hΨB_maps hΨB_c3 i j α β) 0,
      pderiv4_sum Finset.univ (fun β _ => hterm_cd1 Ψ_A hΨA_cd hΨA_maps hΨA_c3 i j α β) 0,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    exact (pderiv4_two_prod3_diff hS
      (hg_comp_c2 Ψ_B hΨB_cd hΨB_maps α β) (hpΨ_c2 Ψ_B hΨB_c3 i α) (hpΨ_c2 Ψ_B hΨB_c3 j β)
      (hg_comp_c2 Ψ_A hΨA_cd hΨA_maps α β) (hpΨ_c2 Ψ_A hΨA_c3 i α) (hpΨ_c2 Ψ_A hΨA_c3 j β)
      hp (by rw [hΨ_p]) (h1_all_on_H p hp hp0 i α) (h1_all_on_H p hp hp0 j β)
      (hg_p1_eq α β)).1
  refine ⟨h1_all_on_H p hp hp0, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    dsimp [h_B, h_A]
    rw [pullbackSym2_4_apply, pullbackSym2_4_apply, hΨ_p]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [h1_all_on_H p hp hp0 i α, h1_all_on_H p hp hp0 j β]
  · intro i j hi hj
    apply sub_eq_zero.mp
    rw [hp1_sum_diff i j]
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
    rw [h0k_p i hi α, h0k_p j hj β]; ring
  · rw [hp1_sum_diff 0 0]
    have hsw : (∑ α : Fin 4, ∑ β : Fin 4, g₂ (Ψ_A p) α β * (V_A 0 α * Δ₂ p β)) =
        ∑ α : Fin 4, ∑ β : Fin 4, g₂ (Ψ_A p) α β * (Δ₂ p α * V_A 0 β) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [hsym_p.apply β α]; ring
    calc (∑ α : Fin 4, ∑ β : Fin 4, g₂ (Ψ_A p) α β *
            ((Δ₂ p α) * V_A 0 β + V_A 0 α * (Δ₂ p β)))
        = (∑ α : Fin 4, ∑ β : Fin 4, g₂ (Ψ_A p) α β * (Δ₂ p α * V_A 0 β)) +
          (∑ α : Fin 4, ∑ β : Fin 4, g₂ (Ψ_A p) α β * (V_A 0 α * Δ₂ p β)) := by
          simp only [mul_add, Finset.sum_add_distrib]
      _ = 2 * bilinForm4 (g₂ (Ψ_A p)) (Δ₂ p) (V_A 0) := by
          rw [hsw]; unfold bilinForm4
          simp only [two_mul, mul_assoc]
  · intro j hj
    rw [hp1_sum_diff 0 j]
    unfold bilinForm4
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [h0k_p j hj β, sub_self, mul_zero, add_zero]
    dsimp [Δ₂]; ring
  · intro i j hi hj
    have hterm_p1_diff : ∀ (Ψ : Vec4 → Vec4), ContDiffOn ℝ 3 Ψ S → MapsTo Ψ S U₂ →
        (∀ α : Fin 4, ContDiffOn ℝ 3 (fun w => Ψ w α) S) →
        ∀ α β : Fin 4,
          DifferentiableAt ℝ (pderiv4 0 (fun w =>
            g₂ (Ψ w) α β * pderiv4 i (fun z => Ψ z α) w * pderiv4 j (fun z => Ψ z β) w)) p :=
      fun Ψ hΨ hm hΨ3 α β =>
        ((contDiffOn_pderiv4_of_open 1 0 hS
          (((hg_comp_c2 Ψ hΨ hm α β).mul (hpΨ_c2 Ψ hΨ3 i α)).mul (hpΨ_c2 Ψ hΨ3 j β))).contDiffAt
          (hS.mem_nhds hp)).differentiableAt one_ne_zero
    have hsum_p2 : ∀ (Ψ : Vec4 → Vec4), ContDiffOn ℝ 3 Ψ S → MapsTo Ψ S U₂ →
        (∀ α : Fin 4, ContDiffOn ℝ 3 (fun w => Ψ w α) S) →
        pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Ψ g₂ w i j)) p =
          ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 0 (pderiv4 0 (fun w =>
              g₂ (Ψ w) α β * pderiv4 i (fun z => Ψ z α) w * pderiv4 j (fun z => Ψ z β) w)) p := by
      intro Ψ hΨ hm hΨ3
      have hev1 : pderiv4 0 (fun w => pullbackSym2_4 Ψ g₂ w i j) =ᶠ[𝓝 p]
          fun u => ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 0 (fun w =>
              g₂ (Ψ w) α β * pderiv4 i (fun z => Ψ z α) w * pderiv4 j (fun z => Ψ z β) w) u := by
        filter_upwards [hS.mem_nhds hp] with u hu
        have hfn : (fun w => pullbackSym2_4 Ψ g₂ w i j) = fun w => ∑ α : Fin 4, ∑ β : Fin 4,
            g₂ (Ψ w) α β * pderiv4 i (fun z => Ψ z α) w * pderiv4 j (fun z => Ψ z β) w := by
          ext w; exact pullbackSym2_4_apply Ψ g₂ w i j
        have ht_u : ∀ α β : Fin 4,
            DifferentiableAt ℝ (fun w =>
              g₂ (Ψ w) α β * pderiv4 i (fun z => Ψ z α) w * pderiv4 j (fun z => Ψ z β) w) u :=
          fun α β =>
            ((((hg_comp_c2 Ψ hΨ hm α β).mul (hpΨ_c2 Ψ hΨ3 i α)).mul (hpΨ_c2 Ψ hΨ3 j β)).contDiffAt
              (hS.mem_nhds hu)).differentiableAt (by norm_num)
        rw [hfn, pderiv4_sum Finset.univ (fun α _ => DifferentiableAt.fun_sum fun β _ => ht_u α β) 0]
        refine Finset.sum_congr rfl fun α _ => ?_
        exact pderiv4_sum Finset.univ (fun β _ => ht_u α β) 0
      rw [pderiv4_eq_of_eventuallyEq hev1 0,
        pderiv4_sum Finset.univ
          (fun α _ => DifferentiableAt.fun_sum fun β _ => hterm_p1_diff Ψ hΨ hm hΨ3 α β) 0]
      refine Finset.sum_congr rfl fun α _ => ?_
      exact pderiv4_sum Finset.univ (fun β _ => hterm_p1_diff Ψ hΨ hm hΨ3 α β) 0
    dsimp only [h_B, h_A]
    rw [hsum_p2 Ψ_B hΨB_cd hΨB_maps hΨB_c3, hsum_p2 Ψ_A hΨA_cd hΨA_maps hΨA_c3,
      ← Finset.sum_sub_distrib]
    trans (∑ α : Fin 4, ∑ β : Fin 4,
        ((∑ μ : Fin 4, pderiv4 μ (fun z => g₂ z α β) (Ψ_A p) * Δ₂ p μ) * V_A i α * V_A j β +
          g₂ (Ψ_A p) α β *
            (pderiv4 i (fun w => Δ₂ w α) p * V_A j β +
             V_A i α * pderiv4 j (fun w => Δ₂ w β) p)))
    · refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      have h2 := (pderiv4_two_prod3_diff hS
        (hg_comp_c2 Ψ_B hΨB_cd hΨB_maps α β) (hpΨ_c2 Ψ_B hΨB_c3 i α) (hpΨ_c2 Ψ_B hΨB_c3 j β)
        (hg_comp_c2 Ψ_A hΨA_cd hΨA_maps α β) (hpΨ_c2 Ψ_A hΨA_c3 i α) (hpΨ_c2 Ψ_A hΨA_c3 j β)
        hp (by rw [hΨ_p]) (h1_all_on_H p hp hp0 i α) (h1_all_on_H p hp hp0 j β)
        (hg_p1_eq α β)).2 (h0k_p i hi α) (h0k_p j hj β)
      rw [h2, hg_p2_diff α β, h00k_p i hi α, h00k_p j hj β]
    · simp only [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      trans (∑ β : Fin 4, ∑ μ : Fin 4, ∑ α : Fin 4,
        pderiv4 μ (fun z => g₂ z α β) (Ψ_A p) * Δ₂ p μ * V_A i α * V_A j β)
      · refine Finset.sum_congr rfl fun β _ => ?_
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_comm]

/-- Smooth `u`-independent cutoff supported in a `projH4`-ball around `q` (`q 0 = 0`). -/
private def projBump4 (q : Vec4) (r : ℝ) (w : Vec4) : ℝ :=
  Real.smoothTransition
    ((2 * r ^ 2 - ((w 1 - q 1) ^ 2 + (w 2 - q 2) ^ 2 + (w 3 - q 3) ^ 2)) / r ^ 2)

private lemma projBump4_extend {m : ℕ∞} {W : Set Vec4}
    (hW_open : IsOpen W) (hW_proj : ∀ w : Vec4, w ∈ W ↔ projH4 w ∈ W)
    {q : Vec4} (hq : q ∈ W) (hq0 : q 0 = 0) :
    ∃ χ : Vec4 → ℝ,
      ContDiff ℝ m χ ∧
      (∀ w : Vec4, χ (projH4 w) = χ w) ∧
      (∃ B : Set Vec4, IsOpen B ∧ q ∈ B ∧ B ⊆ W ∧
        (∀ w : Vec4, w ∈ B ↔ projH4 w ∈ B) ∧ (∀ w ∈ B, χ w = 1)) ∧
      (∀ {f : Vec4 → ℝ}, ContDiffOn ℝ m f W → ContDiff ℝ m (fun w => χ w * f w)) := by
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hW_open q hq
  let r : ℝ := ε / 3
  have hr_pos : 0 < r := by dsimp [r]; positivity
  let χ := projBump4 q r
  have hχ_cd : ContDiff ℝ m χ := by
    refine (Real.smoothTransition.contDiff (n := m)).comp ?_
    have hc1 : ContDiff ℝ m (coordCLM4 1) := (coordCLM4 1).contDiff
    have hc2 : ContDiff ℝ m (coordCLM4 2) := (coordCLM4 2).contDiff
    have hc3 : ContDiff ℝ m (coordCLM4 3) := (coordCLM4 3).contDiff
    exact (((contDiff_const (c := 2 * r ^ 2)).sub
      ((((hc1.sub (contDiff_const (c := q 1))).pow 2).add
        ((hc2.sub (contDiff_const (c := q 2))).pow 2)).add
        ((hc3.sub (contDiff_const (c := q 3))).pow 2))).div_const (r ^ 2))
  have hχ_proj : ∀ w : Vec4, χ (projH4 w) = χ w := fun w => by
    simp [χ, projBump4]
  have hnorm_sq : ∀ w : Vec4,
      ‖projH4 w - q‖ ^ 2 = (w 1 - q 1) ^ 2 + (w 2 - q 2) ^ 2 + (w 3 - q 3) ^ 2 := by
    intro w
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, projH4_zero, hq0, add_assoc]
  let B : Set Vec4 := {w : Vec4 | ‖projH4 w - q‖ < r}
  have hB_open : IsOpen B :=
    isOpen_lt ((projH4CLM.continuous.sub continuous_const).norm) continuous_const
  have hq_B : q ∈ B := by
    show ‖projH4 q - q‖ < r
    rw [projH4_eq_self hq0, sub_self, norm_zero]; exact hr_pos
  have hB_sub : B ⊆ W := by
    intro w hw
    rw [hW_proj]
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hlt : ‖projH4 w - q‖ < r := hw
    dsimp [r] at hlt; linarith
  have hB_proj : ∀ w : Vec4, w ∈ B ↔ projH4 w ∈ B := fun w => by
    simp [B, projH4_idem]
  have hχ_one : ∀ w ∈ B, χ w = 1 := by
    intro w hw
    have hlt : ‖projH4 w - q‖ < r := hw
    have hsq : ‖projH4 w - q‖ ^ 2 < r ^ 2 := by
      nlinarith [norm_nonneg (projH4 w - q), hr_pos]
    dsimp [χ, projBump4]
    rw [← hnorm_sq w]
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (sq_pos_of_pos hr_pos)]
    linarith
  refine ⟨χ, hχ_cd, hχ_proj, ⟨B, hB_open, hq_B, hB_sub, hB_proj, hχ_one⟩, ?_⟩
  intro f hf
  let U_out : Set Vec4 := {w : Vec4 | (2 : ℝ) * r ^ 2 < ‖projH4 w - q‖ ^ 2}
  have hU_out_open : IsOpen U_out :=
    isOpen_lt continuous_const (((projH4CLM.continuous.sub continuous_const).norm).pow 2)
  have hχ_zero_out : ∀ w ∈ U_out, χ w = 0 := by
    intro w hw
    have hgt : (2 : ℝ) * r ^ 2 < ‖projH4 w - q‖ ^ 2 := hw
    dsimp [χ, projBump4]
    rw [← hnorm_sq w]
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg r)
  have hcd_W : ContDiffOn ℝ m (fun w => χ w * f w) W :=
    hχ_cd.contDiffOn.mul hf
  have hcd_out : ContDiffOn ℝ m (fun w => χ w * f w) U_out :=
    (contDiffOn_const (c := (0 : ℝ))).congr fun w hw => by simp [hχ_zero_out w hw]
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ W
  · exact hcd_W.contDiffAt (hW_open.mem_nhds hx)
  · have hx_out : x ∈ U_out := by
      have hnp : projH4 x ∉ W := fun hp => hx ((hW_proj x).mpr hp)
      have hge : ε ≤ ‖projH4 x - q‖ := by
        by_contra hlt
        have hlt' : ‖projH4 x - q‖ < ε := not_le.mp hlt
        exact hnp (hball (by rwa [Metric.mem_ball, dist_eq_norm]))
      show (2 : ℝ) * r ^ 2 < ‖projH4 x - q‖ ^ 2
      have h3r : 3 * r ≤ ‖projH4 x - q‖ := by dsimp [r]; linarith
      nlinarith [hr_pos]
    exact hcd_out.contDiffAt (hU_out_open.mem_nhds hx_out)

private def matApply4 (M : Matrix (Fin 4) (Fin 4) ℝ) (u : Vec4) : Vec4 :=
  WithLp.toLp 2 fun α => ∑ m : Fin 4, M α m * u m

@[simp] private lemma matApply4_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (u : Vec4) (α : Fin 4) :
    matApply4 M u α = ∑ m : Fin 4, M α m * u m := rfl

private lemma matApply4_linear (M : Matrix (Fin 4) (Fin 4) ℝ) (c₁ c₂ : ℝ) (u₁ u₂ : Vec4) :
    matApply4 M (c₁ • u₁ + c₂ • u₂) = c₁ • matApply4 M u₁ + c₂ • matApply4 M u₂ := by
  ext α
  simp only [matApply4_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => by ring

private lemma bilinForm4_pullbackSym2_4 (f : Vec4 → Vec4) (g : Sym2Field4) (y u v : Vec4) :
    bilinForm4 (pullbackSym2_4 f g y) u v =
      bilinForm4 (g (f y)) (matApply4 (jacobianMat4 f y) u) (matApply4 (jacobianMat4 f y) v) := by
  unfold bilinForm4
  simp only [pullbackSym2_4_apply, matApply4_apply]
  change (∑ i : Fin 4, ∑ j : Fin 4,
      (∑ α : Fin 4, ∑ β : Fin 4,
        g (f y) α β * jacobianMat4 f y α i * jacobianMat4 f y β j) * u i * v j) =
    ∑ α : Fin 4, ∑ β : Fin 4,
      g (f y) α β * (∑ i : Fin 4, jacobianMat4 f y α i * u i) *
        (∑ j : Fin 4, jacobianMat4 f y β j * v j)
  trans (∑ i : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ j : Fin 4,
      g (f y) α β * (jacobianMat4 f y α i * u i) * (jacobianMat4 f y β j * v j))
  · refine Finset.sum_congr rfl fun i _ => ?_
    trans (∑ j : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        g (f y) α β * (jacobianMat4 f y α i * u i) * (jacobianMat4 f y β j * v j))
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]

/-- Unified Stage-0/1/2 compatibility theorem for the zero-initial cubic collar jet `J₀` under any
involutive diffeomorphism `(T, T_K)` preserving `u = z 0` and `v = z 1`. -/
private theorem doubleNullCubicCollarJet4_involution_compat
    {v_lo v_hi v₀ κ : ℝ}
    {U₁ U₂ : Set Vec4} {g₁ g₂ : Sym2Field4} {Φ₀₁ Φ₀₂ : Vec4 → Vec4}
    (hS₁ : OutgoingNullSliceData4 v_lo v_hi v₀ κ U₁ g₁ Φ₀₁)
    (hS₂ : OutgoingNullSliceData4 v_lo v_hi v₀ κ U₂ g₂ Φ₀₂)
    {W U_T_src U_T_tgt : Set Vec4} {T T_K : Vec4 → Vec4}
    (hW_open : IsOpen W) (hW_sub : W ⊆ cylH4 v_lo v_hi)
    (hW_proj : ∀ w : Vec4, w ∈ W ↔ projH4 w ∈ W)
    (hW_ray : ∀ z ∈ W, ∀ s ∈ Icc (0 : ℝ) 1, rayToZ4 v₀ s z ∈ W)
    (hT_maps_W : MapsTo T W W) (hT_inv : ∀ w ∈ W, T (T w) = w)
    (hUT_src : IsOpen U_T_src) (hW_UT : W ⊆ U_T_src)
    (hT_src_cd : ContDiffOn ℝ 3 T U_T_src)
    (hT_coord0 : ∀ z : Vec4, (T z) 0 = z 0)
    (hT_coord1 : ∀ z : Vec4, (T z) 1 = z 1)
    (hT_shift0 : ∀ z : Vec4, ∀ t : ℝ, T (z + t • basisVec4 0) = T z + t • basisVec4 0)
    (hT_shift1 : ∀ z : Vec4, ∀ t : ℝ, T (z + t • basisVec4 1) = T z + t • basisVec4 1)
    (hJT_indep0 : ∀ z ∈ U_T_src, ∀ t : ℝ, z + t • basisVec4 0 ∈ U_T_src →
      jacobianMat4 T (z + t • basisVec4 0) = jacobianMat4 T z)
    (hUT_tgt : IsOpen U_T_tgt)
    (hTK_cd : ContDiffOn ℝ 3 T_K U_T_tgt) (hTK_maps : MapsTo T_K U_T_tgt U₂)
    (hΦ₀_UT : MapsTo Φ₀₁ W U_T_tgt)
    (hTK_g : ∀ y ∈ U_T_tgt, pullbackSym2_4 T_K g₂ y = g₁ y)
    (hΦ₀_intertwine : ∀ w ∈ W, T_K (Φ₀₁ w) = Φ₀₂ (T w))
    {J' : DoubleNullJetData4}
    (hJ'_cd3 :
      ContDiffOn ℝ 3 J'.Ω₀ W ∧ ContDiffOn ℝ 3 J'.g22 W ∧
      ContDiffOn ℝ 3 J'.g23 W ∧ ContDiffOn ℝ 3 J'.g33 W ∧
      ContDiffOn ℝ 3 J'.b12 W ∧ ContDiffOn ℝ 3 J'.b13 W ∧
      ContDiffOn ℝ 3 J'.k22 W ∧ ContDiffOn ℝ 3 J'.k23 W ∧ ContDiffOn ℝ 3 J'.k33 W ∧
      ContDiffOn ℝ 3 J'.w1 W ∧ ContDiffOn ℝ 3 J'.b22 W ∧ ContDiffOn ℝ 3 J'.b23 W ∧
      ContDiffOn ℝ 3 J'.h22 W ∧ ContDiffOn ℝ 3 J'.h23 W ∧ ContDiffOn ℝ 3 J'.h33 W ∧
      ContDiffOn ℝ 3 J'.w2 W)
    (hJ'_zero3 : (∀ u, J'.b32 u = 0) ∧ (∀ u, J'.b33 u = 0) ∧ (∀ u, J'.tau3 u = 0))
    (hJ'_proj : JetDataProjInvOn4 W J')
    (hJ'_Ω_pos : ∀ w ∈ W, 0 < J'.Ω₀ w)
    (hJ'_w1 : ∀ w ∈ W, J'.w1 w =
      (doubleNullCubicCollarJet4 (r := 0) hS₂ (w1_init := fun _ => 0)
        contDiffOn_const (fun _ => 0)).w1 (T w))
    (hJ'_pb : ∀ w ∈ W,
      pullbackSym2_4 T
        (jetDoubleNullMetric4
          (doubleNullCubicCollarJet4 (r := 0) hS₂ (w1_init := fun _ => 0)
            contDiffOn_const (fun _ => 0))) w =
        jetDoubleNullMetric4 J' w) :
    let J₁₀ := doubleNullCubicCollarJet4 (r := 0) hS₁ (w1_init := fun _ => 0)
      contDiffOn_const (fun _ => 0)
    ∀ w ∈ W,
      J₁₀.Ω₀ w = J'.Ω₀ w ∧
      J₁₀.g22 w = J'.g22 w ∧ J₁₀.g23 w = J'.g23 w ∧ J₁₀.g33 w = J'.g33 w ∧
      J₁₀.b12 w = J'.b12 w ∧ J₁₀.b13 w = J'.b13 w ∧
      J₁₀.k22 w = J'.k22 w ∧ J₁₀.k23 w = J'.k23 w ∧ J₁₀.k33 w = J'.k33 w ∧
      J₁₀.h22 w = J'.h22 w ∧ J₁₀.h23 w = J'.h23 w ∧ J₁₀.h33 w = J'.h33 w := by
  intro J₁₀
  let hzero_cd11 : ContDiffOn ℝ (((0 + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun _ : Vec4 => (0 : ℝ)) (cylH4 v_lo v_hi) := contDiffOn_const
  let hzero_cd4 : ContDiffOn ℝ (((0 + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun _ : Vec4 => (0 : ℝ)) (cylH4 v_lo v_hi) := contDiffOn_const
  let Φ₁_map := doubleNullCubicCollarPhi4 (r := 0) hS₁ hzero_cd11 (fun _ => 0)
  let Φ₂_map := doubleNullCubicCollarPhi4 (r := 0) hS₂ hzero_cd11 (fun _ => 0)
  let J₂₀ := doubleNullCubicCollarJet4 (r := 0) hS₂ hzero_cd11 (fun _ => 0)
  obtain ⟨hΦ₁_cd4, hJ₁₀_cd4, hJ₁₀_proj⟩ :=
    contDiffOn_doubleNullCubicCollar4 hS₁ hzero_cd11 hzero_cd4
  obtain ⟨hΦ₂_cd4, hJ₂₀_cd4, _⟩ :=
    contDiffOn_doubleNullCubicCollar4 hS₂ hzero_cd11 hzero_cd4
  have hJ₁₀_cd3 : JetDataContDiffOn4 3 v_lo v_hi J₁₀ := hJ₁₀_cd4.of_le (by omega)
  have hJ₂₀_cd3 : JetDataContDiffOn4 3 v_lo v_hi J₂₀ := hJ₂₀_cd4.of_le (by omega)
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  have hΦ₁_on_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → Φ₁_map p = Φ₀₁ p :=
    fun p hp hp0 => (doubleNullCubicCollar_osculation_at hS₁ hzero_cd11 hzero_cd4 hp hp0).1
  have hΦ₂_on_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → Φ₂_map p = Φ₀₂ p :=
    fun p hp hp0 => (doubleNullCubicCollar_osculation_at hS₂ hzero_cd11 hzero_cd4 hp hp0).1
  -- Open neighborhood `S ⊆ W` containing `{p ∈ W | p 0 = 0}` on which `Ψ_B` and `Ψ_A` map into `U₂`:
  let S₁_open := {w ∈ W | Φ₁_map w ∈ U_T_tgt}
  have hS₁_isOpen : IsOpen S₁_open :=
    isOpen_inter_preimage_of_continuousOn hW_open hUT_tgt
      (hΦ₁_cd4.continuousOn.mono hW_sub)
  let S₂_open := {w ∈ W | Φ₂_map (T w) ∈ U₂}
  have hS₂_isOpen : IsOpen S₂_open :=
    isOpen_inter_preimage_of_continuousOn hW_open hS₂.isOpen_UK
      (hΦ₂_cd4.continuousOn.comp (hT_src_cd.continuousOn.mono hW_UT)
        fun _ hw => hW_sub (hT_maps_W hw))
  let S := S₁_open ∩ S₂_open
  have hS_open : IsOpen S := hS₁_isOpen.inter hS₂_isOpen
  have hH_in_S : ∀ p ∈ W, p 0 = 0 → p ∈ S := fun p hp hp0 => by
    have hTp : T p ∈ W := hT_maps_W hp
    have hTp0 : (T p) 0 = 0 := by rw [hT_coord0, hp0]
    exact ⟨⟨hp, by rw [hΦ₁_on_H p (hW_sub hp) hp0]; exact hΦ₀_UT hp⟩,
      ⟨hp, by rw [hΦ₂_on_H (T p) (hW_sub hTp) hTp0]; exact hS₂.Φ₀_maps (hW_sub hTp)⟩⟩
  let Ψ_B : Vec4 → Vec4 := T_K ∘ Φ₁_map
  let Ψ_A : Vec4 → Vec4 := Φ₂_map ∘ T
  have hΨB_cd3 : ContDiffOn ℝ 3 Ψ_B S :=
    hTK_cd.comp ((hΦ₁_cd4.of_le (by norm_num)).mono fun _ hw => hW_sub hw.1.1)
      fun _ hw => hw.1.2
  have hΨA_cd3 : ContDiffOn ℝ 3 Ψ_A S :=
    (hΦ₂_cd4.of_le (by norm_num)).comp (hT_src_cd.mono fun _ hw => hW_UT hw.1.1)
      fun _ hw => hW_sub (hT_maps_W hw.1.1)
  have hΨB_maps : MapsTo Ψ_B S U₂ := fun _ hw => hTK_maps hw.1.2
  have hΨA_maps : MapsTo Ψ_A S U₂ := fun _ hw => hw.2.2
  have hΨ_on_H : ∀ p ∈ S, p 0 = 0 → Ψ_B p = Ψ_A p := fun p hp hp0 => by
    have hTp : T p ∈ W := hT_maps_W hp.1.1
    have hTp0 : (T p) 0 = 0 := by rw [hT_coord0, hp0]
    dsimp [Ψ_B, Ψ_A]
    rw [hΦ₁_on_H p (hW_sub hp.1.1) hp0, hΦ₂_on_H (T p) (hW_sub hTp) hTp0,
      hΦ₀_intertwine p hp.1.1]
  -- Helper: column `k` (`k = 2` or `k = 3`) of `jacobianMat4 T y` vanishes in rows `0` and `1`:
  have hJT_row01 : ∀ y ∈ U_T_src, ∀ k : Fin 4, (k = 2 ∨ k = 3) →
      jacobianMat4 T y 0 k = 0 ∧ jacobianMat4 T y 1 k = 0 := by
    intro y _ k hk
    have h0_fn : (fun z : Vec4 => (T z) 0) = fun z => z 0 := funext hT_coord0
    have h1_fn : (fun z : Vec4 => (T z) 1) = fun z => z 1 := funext hT_coord1
    dsimp [jacobianMat4]
    rw [h0_fn, h1_fn]
    rcases hk with rfl | rfl <;> simp [pderiv4_coord]
  -- Verify `∂₀ Ψ_B = ∂₀ Ψ_A` on `{q ∈ S | q 0 = 0}` via `eq_nullSlicePhi1_of_null_and_pairings`:
  have h1_on_H : ∀ q ∈ S, q 0 = 0 → ∀ α : Fin 4,
      pderiv4 0 (fun w => Ψ_B w α) q = pderiv4 0 (fun w => Ψ_A w α) q := by
    intro q hq hq0
    have hqW : q ∈ W := hq.1.1
    have hq_cyl : q ∈ cylH4 v_lo v_hi := hW_sub hqW
    have hTqW : T q ∈ W := hT_maps_W hqW
    have hTq_cyl : T q ∈ cylH4 v_lo v_hi := hW_sub hTqW
    have hTq0 : (T q) 0 = 0 := by rw [hT_coord0, hq0]
    have hpTq : projH4 (T q) = T q := projH4_eq_self hTq0
    have hpq : projH4 q = q := projH4_eq_self hq0
    have hΦ₁q : Φ₁_map q = Φ₀₁ q := hΦ₁_on_H q hq_cyl hq0
    have hΦ₀₁q_UT : Φ₀₁ q ∈ U_T_tgt := hΦ₀_UT hqW
    -- `∂₀ Ψ_A(q) = nullSlicePhi1 g₂ Φ₀₂ (collarOmega0 v₀ κ) (T q)`:
    have hd_Φ₂_Tq : DifferentiableAt ℝ Φ₂_map (T q) :=
      ((hΦ₂_cd4.of_le (by norm_num)).contDiffAt (hopen_cyl.mem_nhds hTq_cyl)).differentiableAt
        one_ne_zero
    have hd_T_q : DifferentiableAt ℝ T q :=
      ((hT_src_cd.of_le (by norm_num)).contDiffAt (hUT_src.mem_nhds (hW_UT hqW))).differentiableAt
        one_ne_zero
    have hp0_ΨA : ∀ α : Fin 4,
        pderiv4 0 (fun w => Ψ_A w α) q =
          nullSlicePhi1 g₂ Φ₀₂ (collarOmega0 v₀ κ) (T q) α := fun α => by
      have hd_α : DifferentiableAt ℝ (fun y => Φ₂_map y α) (T q) :=
        ((coordCLM4 α).contDiff.differentiable one_ne_zero _).comp (T q) hd_Φ₂_Tq
      dsimp [Ψ_A]
      rw [pderiv4_comp_shift (hT_shift0 q) hd_α hd_T_q]
      exact (doubleNullCubicCollar_osculation_at hS₂ hzero_cd11 hzero_cd4 hTq_cyl hTq0).2.1 α
    -- `∂₀ Ψ_B(q) = matApply4 (jacobianMat4 T_K (Φ₀₁ q)) (nullSlicePhi1 g₁ Φ₀₁ (collarOmega0 v₀ κ) q)`:
    have hd_TK : DifferentiableAt ℝ T_K (Φ₀₁ q) :=
      ((hTK_cd.of_le (by norm_num)).contDiffAt (hUT_tgt.mem_nhds hΦ₀₁q_UT)).differentiableAt
        one_ne_zero
    have hd_Φ₁_q : DifferentiableAt ℝ Φ₁_map q :=
      ((hΦ₁_cd4.of_le (by norm_num)).contDiffAt (hopen_cyl.mem_nhds hq_cyl)).differentiableAt
        one_ne_zero
    let Φ₁₁ := nullSlicePhi1 g₁ Φ₀₁ (collarOmega0 v₀ κ) q
    let Z := matApply4 (jacobianMat4 T_K (Φ₀₁ q)) Φ₁₁
    have hp0_ΨB : ∀ α : Fin 4, pderiv4 0 (fun w => Ψ_B w α) q = Z α := fun α => by
      have hd_TK_α : DifferentiableAt ℝ (fun y => T_K y α) (Φ₁_map q) := by
        rw [hΦ₁q]
        exact ((coordCLM4 α).contDiff.differentiable one_ne_zero _).comp (Φ₀₁ q) hd_TK
      dsimp [Ψ_B, Z, matApply4]
      rw [pderiv4_comp_vec4 hd_TK_α hd_Φ₁_q 0, hΦ₁q]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [jacobianMat4]
      rw [(doubleNullCubicCollar_osculation_at hS₁ hzero_cd11 hzero_cd4 hq_cyl hq0).2.1 m]
    -- Relate `sliceTangentVec4 Φ₀₂ k (T q)` (`k = 1, 2, 3`) to `matApply4 (jacobianMat4 T_K (Φ₀₁ q))`:
    have hev_Φ₀₂ : (fun y => T_K (Φ₀₁ (T y))) =ᶠ[𝓝 (T q)] Φ₀₂ := by
      filter_upwards [hW_open.mem_nhds hTqW] with y hy
      rw [hΦ₀_intertwine (T y) (hT_maps_W hy), hT_inv y hy]
    have hd_T_Tq : DifferentiableAt ℝ T (T q) :=
      ((hT_src_cd.of_le (by norm_num)).contDiffAt
        (hUT_src.mem_nhds (hW_UT hTqW))).differentiableAt one_ne_zero
    have hd_Φ₀₁_q : DifferentiableAt ℝ Φ₀₁ q :=
      ((hS₁.Φ₀_cd 1).contDiffAt (hopen_cyl.mem_nhds hq_cyl)).differentiableAt one_ne_zero
    have hd_Φ₀₂_Tq : DifferentiableAt ℝ Φ₀₂ (T q) :=
      ((hS₂.Φ₀_cd 1).contDiffAt (hopen_cyl.mem_nhds hTq_cyl)).differentiableAt one_ne_zero
    have hV2_1 : sliceTangentVec4 Φ₀₂ 1 (T q) =
        matApply4 (jacobianMat4 T_K (Φ₀₁ q)) (sliceTangentVec4 Φ₀₁ 1 q) := by
      ext α
      have hev_α : (fun y => T_K (Φ₀₁ (T y)) α) =ᶠ[𝓝 (T q)] (fun y => Φ₀₂ y α) :=
        hev_Φ₀₂.mono fun y hy => congr_fun (congr_arg WithLp.ofLp hy) α
      have hd_TK_α : DifferentiableAt ℝ (fun y => T_K y α) (Φ₀₁ (T (T q))) := by
        rw [hT_inv q hqW]
        exact ((coordCLM4 α).contDiff.differentiable one_ne_zero _).comp (Φ₀₁ q) hd_TK
      have hd_comp1 : DifferentiableAt ℝ (fun z => T_K (Φ₀₁ z) α) (T (T q)) := by
        refine hd_TK_α.comp (T (T q)) ?_
        rw [hT_inv q hqW]; exact hd_Φ₀₁_q
      change pderiv4 1 (fun y => Φ₀₂ y α) (projH4 (T q)) = _
      rw [hpTq, ← pderiv4_eq_of_eventuallyEq hev_α 1,
        pderiv4_comp_shift (hT_shift1 (T q)) hd_comp1 hd_T_Tq]
      rw [hT_inv q hqW]
      have hd_TK_α' : DifferentiableAt ℝ (fun y => T_K y α) (Φ₀₁ q) :=
        ((coordCLM4 α).contDiff.differentiable one_ne_zero _).comp (Φ₀₁ q) hd_TK
      rw [pderiv4_comp_vec4 hd_TK_α' hd_Φ₀₁_q 1]
      simp [matApply4, sliceTangentVec4, hpq, jacobianMat4]
    have hV2_k : ∀ k : Fin 4, (k = 2 ∨ k = 3) →
        sliceTangentVec4 Φ₀₂ k (T q) =
          matApply4 (jacobianMat4 T_K (Φ₀₁ q))
            (jacobianMat4 T (T q) 2 k • sliceTangentVec4 Φ₀₁ 2 q +
             jacobianMat4 T (T q) 3 k • sliceTangentVec4 Φ₀₁ 3 q) := by
      intro k hk
      ext α
      have hev_α : (fun y => T_K (Φ₀₁ (T y)) α) =ᶠ[𝓝 (T q)] (fun y => Φ₀₂ y α) :=
        hev_Φ₀₂.mono fun y hy => congr_fun (congr_arg WithLp.ofLp hy) α
      have hd_Φ₀₁T : DifferentiableAt ℝ (Φ₀₁ ∘ T) (T q) := by
        refine DifferentiableAt.comp (T q) ?_ hd_T_Tq
        rw [hT_inv q hqW]; exact hd_Φ₀₁_q
      have hd_TK_α : DifferentiableAt ℝ (fun y => T_K y α) ((Φ₀₁ ∘ T) (T q)) := by
        dsimp only [Function.comp_apply]; rw [hT_inv q hqW]
        exact ((coordCLM4 α).contDiff.differentiable one_ne_zero _).comp (Φ₀₁ q) hd_TK
      change pderiv4 k (fun y => Φ₀₂ y α) (projH4 (T q)) = _
      rw [hpTq, ← pderiv4_eq_of_eventuallyEq hev_α k]
      change pderiv4 k (fun y => T_K ((Φ₀₁ ∘ T) y) α) (T q) = _
      rw [pderiv4_comp_vec4 hd_TK_α hd_Φ₀₁T k]
      dsimp only [Function.comp_apply]; rw [hT_inv q hqW]
      simp only [matApply4_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hd_Φ₀₁_m : DifferentiableAt ℝ (fun z => Φ₀₁ z m) (T (T q)) := by
        rw [hT_inv q hqW]
        exact ((coordCLM4 m).contDiff.differentiable one_ne_zero _).comp q hd_Φ₀₁_q
      change jacobianMat4 T_K (Φ₀₁ q) α m * pderiv4 k (fun y => Φ₀₁ (T y) m) (T q) = _
      rw [pderiv4_comp_vec4 hd_Φ₀₁_m hd_T_Tq k, hT_inv q hqW]
      obtain ⟨hr0, hr1⟩ := hJT_row01 (T q) (hW_UT hTqW) k hk
      rw [Fin.sum_univ_four, hr0, hr1]
      dsimp only [sliceTangentVec4]
      rw [hpq]
      ring
    -- Check the 4 pairings of `Z` in `(g₂, Φ₀₂)` at `T q`:
    have hpair_eq : ∀ u v : Vec4,
        slicePair4 g₂ Φ₀₂ (T q)
          (matApply4 (jacobianMat4 T_K (Φ₀₁ q)) u)
          (matApply4 (jacobianMat4 T_K (Φ₀₁ q)) v) =
        slicePair4 g₁ Φ₀₁ q u v := fun u v => by
      unfold slicePair4
      rw [hpTq, hpq, ← hΦ₀_intertwine q hqW,
        ← bilinForm4_pullbackSym2_4 T_K g₂ (Φ₀₁ q) u v, hTK_g (Φ₀₁ q) hΦ₀₁q_UT]
    have hsym₁ : (g₁ (Φ₀₁ (projH4 q))).IsSymm := by
      rw [hpq]; exact hS₁.gK_symm _ (hS₁.Φ₀_maps hq_cyl)
    have hsym₂ : (g₂ (Φ₀₂ (projH4 (T q)))).IsSymm := by
      rw [hpTq]; exact hS₂.gK_symm _ (hS₂.Φ₀_maps hTq_cyl)
    obtain ⟨hΦ00, hΦ01, hΦ02, hΦ03⟩ :=
      nullSlicePhi1_pairings hsym₁ (collarOmega0_pos v₀ κ _).ne'
        (hS₁.null_11 q hq_cyl) (hS₁.null_12 q hq_cyl) (hS₁.null_13 q hq_cyl)
        (hS₁.det0_pos q hq_cyl).ne' (hS₁.cr_pos q hq_cyl).ne'
    have hZZ : slicePair4 g₂ Φ₀₂ (T q) Z Z = 0 := by
      dsimp [Z]; rw [hpair_eq]; exact hΦ00
    have hZ1 : slicePair4 g₂ Φ₀₂ (T q) Z (sliceTangentVec4 Φ₀₂ 1 (T q)) =
        -2 * (collarOmega0 v₀ κ (projH4 (T q))) ^ 2 := by
      have hΩ_eq : collarOmega0 v₀ κ (projH4 (T q)) = collarOmega0 v₀ κ (projH4 q) := by
        rw [hpTq, hpq]; simp [collarOmega0, hT_coord1]
      rw [hV2_1]; dsimp [Z]; rw [hpair_eq, hΩ_eq]; exact hΦ01
    have hZ2 : slicePair4 g₂ Φ₀₂ (T q) Z (sliceTangentVec4 Φ₀₂ 2 (T q)) = 0 := by
      rw [hV2_k 2 (Or.inl rfl), matApply4_linear, slicePair4_add_right hsym₂,
        slicePair4_smul_right hsym₂, slicePair4_smul_right hsym₂]
      dsimp [Z]; rw [hpair_eq, hpair_eq, hΦ02, hΦ03]; ring
    have hZ3 : slicePair4 g₂ Φ₀₂ (T q) Z (sliceTangentVec4 Φ₀₂ 3 (T q)) = 0 := by
      rw [hV2_k 3 (Or.inr rfl), matApply4_linear, slicePair4_add_right hsym₂,
        slicePair4_smul_right hsym₂, slicePair4_smul_right hsym₂]
      dsimp [Z]; rw [hpair_eq, hpair_eq, hΦ02, hΦ03]; ring
    have hZ_eq := eq_nullSlicePhi1_of_null_and_pairings
      hsym₂
      (by rw [hpTq]; exact hS₂.gK_det _ (hS₂.Φ₀_maps hTq_cyl))
      (collarOmega0_pos v₀ κ _).ne'
      (hS₂.null_11 (T q) hTq_cyl) (hS₂.null_12 (T q) hTq_cyl) (hS₂.null_13 (T q) hTq_cyl)
      (hS₂.det0_pos (T q) hTq_cyl).ne' (hS₂.cr_pos (T q) hTq_cyl).ne'
      hZZ hZ1 hZ2 hZ3
    intro α
    rw [hp0_ΨB α, hp0_ΨA α, hZ_eq]
  -- Relate `0, 1, 2` `u`-derivatives of `h_B := pullbackSym2_4 Ψ_B g₂` to `M₁ := jetDoubleNullMetric4 J₁₀`
  -- and of `h_A := pullbackSym2_4 Ψ_A g₂` to `M' := jetDoubleNullMetric4 J'` at any `p ∈ W` (`p 0 = 0`):
  let h_B : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := pullbackSym2_4 Ψ_B g₂
  let h_A : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := pullbackSym2_4 Ψ_A g₂
  let M₁ : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := jetDoubleNullMetric4 J₁₀
  let M' : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := jetDoubleNullMetric4 J'
  have hB_vs_M₁ : ∀ p ∈ W, p 0 = 0 → ∀ i j : Fin 4,
      h_B p i j = M₁ p i j ∧
      pderiv4 0 (fun w => h_B w i j) p = pderiv4 0 (fun w => M₁ w i j) p ∧
      pderiv4 0 (pderiv4 0 (fun w => h_B w i j)) p =
        pderiv4 0 (pderiv4 0 (fun w => M₁ w i j)) p := by
    intro p hp hp0 i j
    have hp_S : p ∈ S := hH_in_S p hp hp0
    have hev_hB : (fun w => h_B w i j) =ᶠ[𝓝 p] (fun w => pullbackSym2_4 Φ₁_map g₁ w i j) := by
      filter_upwards [hS_open.mem_nhds hp_S] with w hw
      have hd_TK_w : DifferentiableAt ℝ T_K (Φ₁_map w) :=
        ((hTK_cd.of_le (by norm_num)).contDiffAt (hUT_tgt.mem_nhds hw.1.2)).differentiableAt
          one_ne_zero
      have hd_Φ₁_w : DifferentiableAt ℝ Φ₁_map w :=
        ((hΦ₁_cd4.of_le (by norm_num)).contDiffAt
          (hopen_cyl.mem_nhds (hW_sub hw.1.1))).differentiableAt one_ne_zero
      have hcomp := pullbackSym2_4_comp g₂ hd_TK_w hd_Φ₁_w
      have hgk := hTK_g (Φ₁_map w) hw.1.2
      have h1 : pullbackSym2_4 Φ₁_map (pullbackSym2_4 T_K g₂) w = pullbackSym2_4 Φ₁_map g₁ w := by
        unfold pullbackSym2_4 at hgk ⊢
        rw [hgk]
      exact congr_fun (congr_fun (hcomp.trans h1) i) j
    have hev1 : pderiv4 0 (fun w => h_B w i j) =ᶠ[𝓝 p]
        pderiv4 0 (fun w => pullbackSym2_4 Φ₁_map g₁ w i j) := by
      obtain ⟨O, hO_sub, hO_open, hpO⟩ := eventually_nhds_iff.mp hev_hB
      filter_upwards [hO_open.mem_nhds hpO] with u hu
      exact pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hO_open.mem_nhds hu) hO_sub) 0
    have hosc := (doubleNullCubicCollar_osculation_at hS₁ hzero_cd11 hzero_cd4 (hW_sub hp) hp0).2.2.2.2
    exact ⟨(hev_hB.eq_of_nhds).trans (hosc.1 i j),
      (pderiv4_eq_of_eventuallyEq hev_hB 0).trans (hosc.2.1 i j),
      (pderiv4_eq_of_eventuallyEq hev1 0).trans (hosc.2.2.1 i j)⟩
  have hA_vs_M' : ∀ p ∈ W, p 0 = 0 → ∀ i j : Fin 4,
      h_A p i j = M' p i j ∧
      pderiv4 0 (fun w => h_A w i j) p = pderiv4 0 (fun w => M' w i j) p ∧
      pderiv4 0 (pderiv4 0 (fun w => h_A w i j)) p =
        pderiv4 0 (pderiv4 0 (fun w => M' w i j)) p := by
    intro p hp hp0 i j
    have hp_S : p ∈ S := hH_in_S p hp hp0
    have hTp : T p ∈ W := hT_maps_W hp
    have hTp0 : (T p) 0 = 0 := by rw [hT_coord0, hp0]
    let Ω₂ := {y ∈ cylH4 v_lo v_hi | Φ₂_map y ∈ U₂}
    have hΩ₂_open : IsOpen Ω₂ :=
      isOpen_inter_preimage_of_continuousOn hopen_cyl hS₂.isOpen_UK hΦ₂_cd4.continuousOn
    have hTp_Ω₂ : T p ∈ Ω₂ := ⟨hW_sub hTp, hp_S.2.2⟩
    let H₁ := pullbackSym2_4 Φ₂_map g₂
    let H₂ := jetDoubleNullMetric4 J₂₀
    have hH₁_cd2 : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun y => H₁ y α β) Ω₂ := fun α β =>
      contDiffOn_pullbackSym2_4_nat 2 hΩ₂_open
        ((hΦ₂_cd4.of_le (by norm_num)).mono fun _ hy => hy.1)
        (fun _ hy => hy.2) (fun a b => hS₂.gK_cd 2 a b) α β
    have hH₂_cd2 : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun y => H₂ y α β) Ω₂ := fun α β =>
      ((contDiffOn_jetDoubleNullMetric4 hJ₂₀_cd3 α β).of_le (by norm_num)).mono fun _ hy => hy.1
    have hosc₂ := (doubleNullCubicCollar_osculation_at hS₂ hzero_cd11 hzero_cd4
      (hW_sub hTp) hTp0).2.2.2.2
    obtain ⟨hpb0, hpb1, hpb2⟩ := pderiv4_zero_pullback_indep0 hUT_src hΩ₂_open hT_src_cd
      hT_shift0 hJT_indep0 hH₁_cd2 hH₂_cd2 (hW_UT hp) hTp_Ω₂
      hosc₂.1 hosc₂.2.1 hosc₂.2.2.1
    have hev_hA : (fun w => h_A w i j) =ᶠ[𝓝 p] (fun w => pullbackSym2_4 T H₁ w i j) := by
      filter_upwards [hS_open.mem_nhds hp_S] with w hw
      have hd_Φ₂_Tw : DifferentiableAt ℝ Φ₂_map (T w) :=
        ((hΦ₂_cd4.of_le (by norm_num)).contDiffAt
          (hopen_cyl.mem_nhds (hW_sub (hT_maps_W hw.1.1)))).differentiableAt one_ne_zero
      have hd_T_w : DifferentiableAt ℝ T w :=
        ((hT_src_cd.of_le (by norm_num)).contDiffAt
          (hUT_src.mem_nhds (hW_UT hw.1.1))).differentiableAt one_ne_zero
      exact congr_fun (congr_fun (pullbackSym2_4_comp g₂ hd_Φ₂_Tw hd_T_w) i) j
    have hev_M' : (fun w => pullbackSym2_4 T H₂ w i j) =ᶠ[𝓝 p] (fun w => M' w i j) := by
      filter_upwards [hW_open.mem_nhds hp] with w hw
      exact congr_fun (congr_fun (hJ'_pb w hw) i) j
    have hev1_A : pderiv4 0 (fun w => h_A w i j) =ᶠ[𝓝 p]
        pderiv4 0 (fun w => pullbackSym2_4 T H₁ w i j) := by
      obtain ⟨O, hO_sub, hO_open, hpO⟩ := eventually_nhds_iff.mp hev_hA
      filter_upwards [hO_open.mem_nhds hpO] with u hu
      exact pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hO_open.mem_nhds hu) hO_sub) 0
    have hev1_M' : pderiv4 0 (fun w => pullbackSym2_4 T H₂ w i j) =ᶠ[𝓝 p]
        pderiv4 0 (fun w => M' w i j) := by
      obtain ⟨O, hO_sub, hO_open, hpO⟩ := eventually_nhds_iff.mp hev_M'
      filter_upwards [hO_open.mem_nhds hpO] with u hu
      exact pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hO_open.mem_nhds hu) hO_sub) 0
    exact ⟨(hev_hA.eq_of_nhds).trans ((hpb0 i j).trans hev_M'.eq_of_nhds),
      (pderiv4_eq_of_eventuallyEq hev_hA 0).trans
        ((hpb1 i j).trans (pderiv4_eq_of_eventuallyEq hev_M' 0)),
      (pderiv4_eq_of_eventuallyEq hev1_A 0).trans
        ((hpb2 i j).trans (pderiv4_eq_of_eventuallyEq hev1_M' 0))⟩
  -- Taylor table of `M' = jetDoubleNullMetric4 J'` at any `p ∈ W` (`p 0 = 0`) via `projBump4_extend`:
  have hM'_taylor : ∀ p ∈ W, p 0 = 0 →
      M' p = doubleNullMetric4 (fun _ => J'.Ω₀ p) (fun _ => 0) (fun _ => 0)
        (fun _ => J'.g22 p) (fun _ => J'.g23 p) (fun _ => J'.g33 p) p ∧
      pderiv4 0 (fun w => M' w 0 0) p = 0 ∧
      pderiv4 0 (fun w => M' w 0 2) p = 0 ∧
      pderiv4 0 (fun w => M' w 0 3) p = 0 ∧
      pderiv4 0 (fun w => M' w 0 1) p = -4 * (J'.Ω₀ p) ^ 2 * J'.w1 p ∧
      pderiv4 0 (fun w => M' w 1 2) p = -(J'.g22 p * J'.b12 p + J'.g23 p * J'.b13 p) ∧
      pderiv4 0 (fun w => M' w 1 3) p = -(J'.g23 p * J'.b12 p + J'.g33 p * J'.b13 p) ∧
      pderiv4 0 (fun w => M' w 2 2) p = J'.k22 p ∧
      pderiv4 0 (fun w => M' w 2 3) p = J'.k23 p ∧
      pderiv4 0 (fun w => M' w 3 3) p = J'.k33 p ∧
      pderiv4 0 (pderiv4 0 (fun w => M' w 1 1)) p =
        2 * (J'.g22 p * (J'.b12 p) ^ 2 + 2 * J'.g23 p * J'.b12 p * J'.b13 p +
          J'.g33 p * (J'.b13 p) ^ 2) ∧
      pderiv4 0 (pderiv4 0 (fun w => M' w 2 2)) p = J'.h22 p ∧
      pderiv4 0 (pderiv4 0 (fun w => M' w 2 3)) p = J'.h23 p ∧
      pderiv4 0 (pderiv4 0 (fun w => M' w 3 3)) p = J'.h33 p := by
    intro p hp hp0
    obtain ⟨χ, _, hχ_proj, ⟨B, hB_open, hpB, _, hB_proj, hχ_one⟩, hχ_ext⟩ :=
      projBump4_extend (m := (3 : ℕ∞)) hW_open hW_proj hp hp0
    let J'_χ : DoubleNullJetData4 :=
      { Ω₀   := fun w => χ w * J'.Ω₀ w
        g22  := fun w => χ w * J'.g22 w
        g23  := fun w => χ w * J'.g23 w
        g33  := fun w => χ w * J'.g33 w
        b12  := fun w => χ w * J'.b12 w
        b13  := fun w => χ w * J'.b13 w
        k22  := fun w => χ w * J'.k22 w
        k23  := fun w => χ w * J'.k23 w
        k33  := fun w => χ w * J'.k33 w
        w1   := fun w => χ w * J'.w1 w
        b22  := fun w => χ w * J'.b22 w
        b23  := fun w => χ w * J'.b23 w
        h22  := fun w => χ w * J'.h22 w
        h23  := fun w => χ w * J'.h23 w
        h33  := fun w => χ w * J'.h33 w
        w2   := fun w => χ w * J'.w2 w
        b32  := fun _ => 0
        b33  := fun _ => 0
        tau3 := fun _ => 0 }
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩ := hJ'_cd3
    have hJχ_cd3 : JetDataContDiffOn4 3 v_lo v_hi J'_χ :=
      ⟨(hχ_ext c1).contDiffOn, (hχ_ext c2).contDiffOn, (hχ_ext c3).contDiffOn,
       (hχ_ext c4).contDiffOn, (hχ_ext c5).contDiffOn, (hχ_ext c6).contDiffOn,
       (hχ_ext c7).contDiffOn, (hχ_ext c8).contDiffOn, (hχ_ext c9).contDiffOn,
       (hχ_ext c10).contDiffOn, (hχ_ext c11).contDiffOn, (hχ_ext c12).contDiffOn,
       (hχ_ext c13).contDiffOn, (hχ_ext c14).contDiffOn, (hχ_ext c15).contDiffOn,
       (hχ_ext c16).contDiffOn, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩
    have hM'_eq_B : ∀ w ∈ B, M' w = jetDoubleNullMetric4 J'_χ w := by
      intro w hw
      have hpw_B : projH4 w ∈ B := (hB_proj w).mp hw
      have hχ_pw : χ (projH4 w) = 1 := hχ_one (projH4 w) hpw_B
      have h1 : jetOmega4 J'_χ w = jetOmega4 J' w := by simp [J'_χ, jetOmega4, hχ_pw]
      have h2 : jetBeta2 J'_χ w = jetBeta2 J' w := by simp [J'_χ, jetBeta2, hχ_pw, hJ'_zero3.1]
      have h3 : jetBeta3 J'_χ w = jetBeta3 J' w := by simp [J'_χ, jetBeta3, hχ_pw, hJ'_zero3.2.1]
      have h4 : jetGamma22 J'_χ w = jetGamma22 J' w := by
        simp [J'_χ, jetGamma22, hχ_pw, hJ'_zero3.2.2]
      have h5 : jetGamma23 J'_χ w = jetGamma23 J' w := by
        simp [J'_χ, jetGamma23, hχ_pw, hJ'_zero3.2.2]
      have h6 : jetGamma33 J'_χ w = jetGamma33 J' w := by
        simp [J'_χ, jetGamma33, hχ_pw, hJ'_zero3.2.2]
      dsimp only [M', jetDoubleNullMetric4, doubleNullMetric4]
      rw [h1, h2, h3, h4, h5, h6]
    have hχ_p : χ p = 1 := hχ_one p hpB
    have htab := jetDoubleNullMetric4_u_taylor_at_zero hJχ_cd3
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hW_sub hp) hp0
    dsimp only at htab
    have hev_ij : ∀ i j : Fin 4,
        (fun w => M' w i j) =ᶠ[𝓝 p] (fun w => jetDoubleNullMetric4 J'_χ w i j) ∧
        pderiv4 0 (fun w => M' w i j) =ᶠ[𝓝 p]
          pderiv4 0 (fun w => jetDoubleNullMetric4 J'_χ w i j) := fun i j => by
      refine ⟨Filter.eventually_of_mem (hB_open.mem_nhds hpB)
        fun w hw => congr_fun (congr_fun (hM'_eq_B w hw) i) j, ?_⟩
      filter_upwards [hB_open.mem_nhds hpB] with u hu
      exact pderiv4_eq_of_eventuallyEq
        (Filter.eventually_of_mem (hB_open.mem_nhds hu)
          fun w hw => congr_fun (congr_fun (hM'_eq_B w hw) i) j) 0
    simp only [J'_χ, hχ_p, one_mul] at htab
    refine ⟨(hM'_eq_B p hpB).trans htab.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 0 0).1 0).trans htab.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 0 2).1 0).trans htab.2.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 0 3).1 0).trans htab.2.2.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 0 1).1 0).trans htab.2.2.2.2.2.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 1 2).1 0).trans htab.2.2.2.2.2.2.2.2.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 1 3).1 0).trans htab.2.2.2.2.2.2.2.2.2.2.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 2 2).1 0).trans htab.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 2 3).1 0).trans htab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 3 3).1 0).trans htab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 1 1).2 0).trans
        htab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 2 2).2 0).trans
        htab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 2 3).2 0).trans
        htab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (pderiv4_eq_of_eventuallyEq (hev_ij 3 3).2 0).trans
        htab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  -- Step A: Stage-0 and Stage-1 `(Ω₀, g22, g23, g33, b12, b13, k22, k23, k33)` agree at `{p ∈ W | p 0 = 0}`:
  have hstage01_on_H : ∀ p ∈ W, p 0 = 0 →
      J₁₀.Ω₀ p = J'.Ω₀ p ∧
      J₁₀.g22 p = J'.g22 p ∧ J₁₀.g23 p = J'.g23 p ∧ J₁₀.g33 p = J'.g33 p ∧
      J₁₀.b12 p = J'.b12 p ∧ J₁₀.b13 p = J'.b13 p ∧
      J₁₀.k22 p = J'.k22 p ∧ J₁₀.k23 p = J'.k23 p ∧ J₁₀.k33 p = J'.k33 p ∧
      pderiv4 0 (pderiv4 0 (fun w => h_B w 1 1)) p =
        pderiv4 0 (pderiv4 0 (fun w => h_A w 1 1)) p := by
    intro p hp hp0
    have hp_S : p ∈ S := hH_in_S p hp hp0
    have hdiff := pullback_jet2_diff_of_jet1_eq_on_H hS_open hS₂.isOpen_UK
      (fun α β => hS₂.gK_cd 2 α β) hS₂.gK_symm hΨB_cd3 hΨA_cd3 hΨB_maps hΨA_maps
      hΨ_on_H h1_on_H hp_S hp0
    dsimp only at hdiff
    have htab₁ := jetDoubleNullMetric4_u_taylor_at_zero hJ₁₀_cd3
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hW_sub hp) hp0
    dsimp only at htab₁
    have htab' := hM'_taylor p hp hp0
    have hM_eq : ∀ i j : Fin 4, M₁ p i j = M' p i j := fun i j =>
      (hB_vs_M₁ p hp hp0 i j).1.symm.trans ((hdiff.2.1 i j).trans (hA_vs_M' p hp hp0 i j).1)
    have hM1_eq : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
        pderiv4 0 (fun w => M₁ w i j) p = pderiv4 0 (fun w => M' w i j) p := fun i j hi hj =>
      (hB_vs_M₁ p hp hp0 i j).2.1.symm.trans
        ((hdiff.2.2.1 i j hi hj).trans (hA_vs_M' p hp hp0 i j).2.1)
    have h01 : jetDoubleNullMetric4 J₁₀ p 0 1 = M' p 0 1 := hM_eq 0 1
    rw [htab₁.1, htab'.1] at h01
    dsimp only [doubleNullMetric4] at h01
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    have hΩ_pos₁ : 0 < J₁₀.Ω₀ p := by
      change 0 < collarOmega0 v₀ κ (projH4 p); exact collarOmega0_pos v₀ κ _
    have hΩ_pos' : 0 < J'.Ω₀ p := hJ'_Ω_pos p hp
    have hΩ_eq : J₁₀.Ω₀ p = J'.Ω₀ p := by
      have hsq : (J₁₀.Ω₀ p) ^ 2 = (J'.Ω₀ p) ^ 2 := by linear_combination -h01 / 2
      exact (sq_eq_sq₀ hΩ_pos₁.le hΩ_pos'.le).mp hsq
    have hg22_eq : J₁₀.g22 p = J'.g22 p := by
      have h : jetDoubleNullMetric4 J₁₀ p 2 2 = M' p 2 2 := hM_eq 2 2
      rw [htab₁.1, htab'.1] at h
      dsimp only [doubleNullMetric4] at h
      simpa only [Matrix.of_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using h
    have hg23_eq : J₁₀.g23 p = J'.g23 p := by
      have h : jetDoubleNullMetric4 J₁₀ p 2 3 = M' p 2 3 := hM_eq 2 3
      rw [htab₁.1, htab'.1] at h
      dsimp only [doubleNullMetric4] at h
      simpa only [Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons] using h
    have hg33_eq : J₁₀.g33 p = J'.g33 p := by
      have h : jetDoubleNullMetric4 J₁₀ p 3 3 = M' p 3 3 := hM_eq 3 3
      rw [htab₁.1, htab'.1] at h
      dsimp only [doubleNullMetric4] at h
      simpa only [Matrix.of_apply, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] using h
    have hk22_eq : J₁₀.k22 p = J'.k22 p := by
      have h : pderiv4 0 (fun w => jetDoubleNullMetric4 J₁₀ w 2 2) p =
          pderiv4 0 (fun w => M' w 2 2) p := hM1_eq 2 2 (by decide) (by decide)
      rw [htab₁.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htab'.2.2.2.2.2.2.2.1] at h; exact h
    have hk23_eq : J₁₀.k23 p = J'.k23 p := by
      have h : pderiv4 0 (fun w => jetDoubleNullMetric4 J₁₀ w 2 3) p =
          pderiv4 0 (fun w => M' w 2 3) p := hM1_eq 2 3 (by decide) (by decide)
      rw [htab₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htab'.2.2.2.2.2.2.2.2.1] at h; exact h
    have hk33_eq : J₁₀.k33 p = J'.k33 p := by
      have h : pderiv4 0 (fun w => jetDoubleNullMetric4 J₁₀ w 3 3) p =
          pderiv4 0 (fun w => M' w 3 3) p := hM1_eq 3 3 (by decide) (by decide)
      rw [htab₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htab'.2.2.2.2.2.2.2.2.2.1] at h; exact h
    have hs12 : -(J₁₀.g22 p * J₁₀.b12 p + J₁₀.g23 p * J₁₀.b13 p) =
        -(J'.g22 p * J'.b12 p + J'.g23 p * J'.b13 p) := by
      have h : pderiv4 0 (fun w => jetDoubleNullMetric4 J₁₀ w 1 2) p =
          pderiv4 0 (fun w => M' w 1 2) p := hM1_eq 1 2 (by decide) (by decide)
      rw [htab₁.2.2.2.2.2.2.2.2.2.1, htab'.2.2.2.2.2.1] at h; exact h
    have hs13 : -(J₁₀.g23 p * J₁₀.b12 p + J₁₀.g33 p * J₁₀.b13 p) =
        -(J'.g23 p * J'.b12 p + J'.g33 p * J'.b13 p) := by
      have h : pderiv4 0 (fun w => jetDoubleNullMetric4 J₁₀ w 1 3) p =
          pderiv4 0 (fun w => M' w 1 3) p := hM1_eq 1 3 (by decide) (by decide)
      rw [htab₁.2.2.2.2.2.2.2.2.2.2.2.1, htab'.2.2.2.2.2.2.1] at h; exact h
    rw [← hg22_eq, ← hg23_eq] at hs12
    rw [← hg23_eq, ← hg33_eq] at hs13
    have hdet_p : 0 < J₁₀.g22 p * J₁₀.g33 p - (J₁₀.g23 p) ^ 2 := by
      dsimp [J₁₀, doubleNullCubicCollarJet4, collarG22, collarG23, collarG33]
      rw [projH4_eq_self hp0]
      exact hS₁.det0_pos p (hW_sub hp)
    have hb12_eq : J₁₀.b12 p = J'.b12 p := by
      have hc : (J₁₀.g22 p * J₁₀.g33 p - (J₁₀.g23 p) ^ 2) * (J₁₀.b12 p - J'.b12 p) = 0 := by
        linear_combination -(J₁₀.g33 p) * hs12 + (J₁₀.g23 p) * hs13
      exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hdet_p.ne')
    have hb13_eq : J₁₀.b13 p = J'.b13 p := by
      have hc : (J₁₀.g22 p * J₁₀.g33 p - (J₁₀.g23 p) ^ 2) * (J₁₀.b13 p - J'.b13 p) = 0 := by
        linear_combination (J₁₀.g23 p) * hs12 - (J₁₀.g22 p) * hs13
      exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hdet_p.ne')
    have hp2_11 : pderiv4 0 (pderiv4 0 (fun w => h_B w 1 1)) p =
        pderiv4 0 (pderiv4 0 (fun w => h_A w 1 1)) p := by
      rw [(hB_vs_M₁ p hp hp0 1 1).2.2, (hA_vs_M' p hp hp0 1 1).2.2]
      change pderiv4 0 (pderiv4 0 (fun w => jetDoubleNullMetric4 J₁₀ w 1 1)) p =
        pderiv4 0 (pderiv4 0 (fun w => M' w 1 1)) p
      rw [htab₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        htab'.2.2.2.2.2.2.2.2.2.2.1, hg22_eq, hg23_eq, hg33_eq, hb12_eq, hb13_eq]
    exact ⟨hΩ_eq, hg22_eq, hg23_eq, hg33_eq, hb12_eq, hb13_eq, hk22_eq, hk23_eq, hk33_eq, hp2_11⟩
  -- Step B: Prove `Δ₂ p = 0` for all `p ∈ W` with `p 0 = 0` via the ray-transport ODE for `⟨Δ₂(T ·), V_{2,1}⟩`:
  let Δ₂ : Vec4 → Vec4 := fun w =>
    WithLp.toLp 2 fun α =>
      pderiv4 0 (pderiv4 0 (fun u => Ψ_B u α)) w -
        pderiv4 0 (pderiv4 0 (fun u => Ψ_A u α)) w
  have hΔ₂_cd1 : ∀ α : Fin 4, ContDiffOn ℝ 1 (fun w => Δ₂ w α) S := fun α => by
    have hB3 : ContDiffOn ℝ 3 (fun w => Ψ_B w α) S :=
      (coordCLM4 α).contDiff.comp_contDiffOn hΨB_cd3
    have hA3 : ContDiffOn ℝ 3 (fun w => Ψ_A w α) S :=
      (coordCLM4 α).contDiff.comp_contDiffOn hΨA_cd3
    exact (contDiffOn_pderiv4_of_open 1 0 hS_open
      (contDiffOn_pderiv4_of_open 2 0 hS_open hB3)).sub
      (contDiffOn_pderiv4_of_open 1 0 hS_open
        (contDiffOn_pderiv4_of_open 2 0 hS_open hA3))
  let W_vec : Vec4 → Vec4 := fun u => Δ₂ (T (projH4 u))
  have hTp_in_S : ∀ u ∈ W, T (projH4 u) ∈ S := fun u hu =>
    hH_in_S (T (projH4 u)) (hT_maps_W ((hW_proj u).mp hu))
      (by rw [hT_coord0, projH4_zero])
  have hW_vec_cd1 : ContDiffOn ℝ 1 W_vec W := by
    have hfn : W_vec = fun u => ∑ α : Fin 4, (W_vec u α) • basisVec4 α := by
      ext u i; fin_cases i <;> simp [Fin.sum_univ_four, basisVec4_apply]
    rw [hfn]
    exact ContDiffOn.sum fun α _ =>
      ((hΔ₂_cd1 α).comp
        ((hT_src_cd.of_le (by norm_num)).comp contDiff_projH4.contDiffOn
          fun u hu => hW_UT ((hW_proj u).mp hu))
        hTp_in_S).smul contDiffOn_const
  let f_pair : Vec4 → ℝ := fun u =>
    slicePair4 g₂ Φ₀₂ u (W_vec u) (sliceTangentVec4 Φ₀₂ 1 u)
  have hf_cd1 : ContDiffOn ℝ 1 f_pair W := by
    have hV1_cd1 : ContDiffOn ℝ 1 (sliceTangentVec4 Φ₀₂ 1) W :=
      (contDiffOn_sliceTangentVec4 (hS₂.Φ₀_cd 2) 1).mono hW_sub
    have hΦ₀p_cd1 : ContDiffOn ℝ 1 (fun u => Φ₀₂ (projH4 u)) W :=
      ((hS₂.Φ₀_cd 1).comp contDiff_projH4.contDiffOn
        fun _ hu => projH4_mem_cylH4.mpr hu).mono hW_sub
    have hΦ₀p_maps : MapsTo (fun u => Φ₀₂ (projH4 u)) W U₂ := fun u hu => by
      dsimp only; rw [hS₂.Φ₀_proj]; exact hS₂.Φ₀_maps (hW_sub hu)
    exact contDiffOn_slicePair4 (hS₂.gK_cd 1) hΦ₀p_cd1 hΦ₀p_maps hW_vec_cd1 hV1_cd1
  -- Key helper at `q ∈ W, q 0 = 0`: `V_A` of `Ψ_A` at `p = T q`:
  have hVA_at_Tq : ∀ q ∈ W, q 0 = 0 →
      Ψ_A (T q) = Φ₀₂ q ∧
      (∀ α : Fin 4, pderiv4 0 (fun w => Ψ_A w α) (T q) =
        nullSlicePhi1 g₂ Φ₀₂ (collarOmega0 v₀ κ) q α) ∧
      (∀ α : Fin 4, pderiv4 1 (fun w => Ψ_A w α) (T q) =
        sliceTangentVec4 Φ₀₂ 1 q α) := by
    intro q hq hq0
    have hq_cyl : q ∈ cylH4 v_lo v_hi := hW_sub hq
    have hTq : T q ∈ W := hT_maps_W hq
    have hd_Φ₂_q : DifferentiableAt ℝ Φ₂_map q :=
      ((hΦ₂_cd4.of_le (by norm_num)).contDiffAt (hopen_cyl.mem_nhds hq_cyl)).differentiableAt
        one_ne_zero
    have hd_T_Tq : DifferentiableAt ℝ T (T q) :=
      ((hT_src_cd.of_le (by norm_num)).contDiffAt
        (hUT_src.mem_nhds (hW_UT hTq))).differentiableAt one_ne_zero
    refine ⟨?_, fun α => ?_, fun α => ?_⟩
    · dsimp [Ψ_A]; rw [hT_inv q hq, hΦ₂_on_H q hq_cyl hq0]
    · have hd_α : DifferentiableAt ℝ (fun y => Φ₂_map y α) (T (T q)) := by
        rw [hT_inv q hq]
        exact ((coordCLM4 α).contDiff.differentiable one_ne_zero _).comp q hd_Φ₂_q
      dsimp [Ψ_A]
      rw [pderiv4_comp_shift (hT_shift0 (T q)) hd_α hd_T_Tq, hT_inv q hq]
      exact (doubleNullCubicCollar_osculation_at hS₂ hzero_cd11 hzero_cd4 hq_cyl hq0).2.1 α
    · have hd_α : DifferentiableAt ℝ (fun y => Φ₂_map y α) (T (T q)) := by
        rw [hT_inv q hq]
        exact ((coordCLM4 α).contDiff.differentiable one_ne_zero _).comp q hd_Φ₂_q
      dsimp [Ψ_A]
      rw [pderiv4_comp_shift (hT_shift1 (T q)) hd_α hd_T_Tq, hT_inv q hq]
      exact (doubleNullCubicCollar_osculation_at hS₂ hzero_cd11 hzero_cd4 hq_cyl hq0).2.2.1 1
        (by decide) α
  -- Show `pderiv4 1 f_pair q = κ * f_pair q` for every `q ∈ W` with `q 0 = 0`:
  have hf_ode : ∀ q ∈ W, q 0 = 0 → pderiv4 1 f_pair q = κ * f_pair q := by
    intro q hq hq0
    have hq_cyl : q ∈ cylH4 v_lo v_hi := hW_sub hq
    have hp : T q ∈ W := hT_maps_W hq
    have hp0 : (T q) 0 = 0 := by rw [hT_coord0, hq0]
    have hp_S : T q ∈ S := hH_in_S (T q) hp hp0
    have hdiff := pullback_jet2_diff_of_jet1_eq_on_H hS_open hS₂.isOpen_UK
      (fun α β => hS₂.gK_cd 2 α β) hS₂.gK_symm hΨB_cd3 hΨA_cd3 hΨB_maps hΨA_maps
      hΨ_on_H h1_on_H hp_S hp0
    dsimp only at hdiff
    have h11_zero : pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Ψ_B g₂ w 1 1)) (T q) -
        pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Ψ_A g₂ w 1 1)) (T q) = 0 :=
      sub_eq_zero.mpr (hstage01_on_H (T q) hp hp0).2.2.2.2.2.2.2.2.2
    have h11_id := hdiff.2.2.2.2.2 1 1 (by decide) (by decide)
    rw [h11_zero] at h11_id
    obtain ⟨hΨA_Tq, _, hVA1_Tq⟩ := hVA_at_Tq q hq hq0
    -- Cutoff `W_vec` around `q` so `covAccel1_pairing_identity4` applies on `cylH4 v_lo v_hi`:
    obtain ⟨χ, _, _, ⟨B, hB_open, hqB, _, _, hχ_one⟩, hχ_ext⟩ :=
      projBump4_extend (m := (1 : ℕ∞)) hW_open hW_proj hq hq0
    let W_χ : Vec4 → Vec4 := fun u => WithLp.toLp 2 fun α => χ u * W_vec u α
    have hWχ_cd1 : ContDiffOn ℝ 1 W_χ (cylH4 v_lo v_hi) := by
      have hfn : W_χ = fun u => ∑ α : Fin 4, (χ u * W_vec u α) • basisVec4 α := by
        ext u i; fin_cases i <;> simp [W_χ, Fin.sum_univ_four, basisVec4_apply]
      rw [hfn]
      exact ContDiffOn.sum fun α _ =>
        ((hχ_ext ((coordCLM4 α).contDiff.comp_contDiffOn hW_vec_cd1)).contDiffOn).smul
          contDiffOn_const
    have hWχ_eq_B : ∀ u ∈ B, W_χ u = W_vec u := fun u hu => by
      ext α; simp [W_χ, hχ_one u hu]
    have hW_vec_q : W_vec q = Δ₂ (T q) := by simp [W_vec, projH4_eq_self hq0]
    have hWχ_q : W_χ q = Δ₂ (T q) := (hWχ_eq_B q hqB).trans hW_vec_q
    have hp1_Wχ : ∀ α : Fin 4,
        pderiv4 1 (fun u => W_χ u α) q = pderiv4 1 (fun w => Δ₂ w α) (T q) := fun α => by
      have hev : (fun u => W_χ u α) =ᶠ[𝓝 q] (fun u => W_vec u α) :=
        Filter.eventually_of_mem (hB_open.mem_nhds hqB) fun u hu =>
          congr_fun (congr_arg WithLp.ofLp (hWχ_eq_B u hu)) α
      rw [pderiv4_eq_of_eventuallyEq hev 1]
      have hTp_q : T (projH4 q) = T q := by rw [projH4_eq_self hq0]
      have hd_Δ : DifferentiableAt ℝ (fun w => Δ₂ w α) (T (projH4 q)) := by
        rw [hTp_q]
        exact ((hΔ₂_cd1 α).contDiffAt (hS_open.mem_nhds hp_S)).differentiableAt one_ne_zero
      have hshift_Tp : ∀ t : ℝ,
          T (projH4 (q + t • basisVec4 1)) = T (projH4 q) + t • basisVec4 1 := by
        intro t
        have hp_t : projH4 (q + t • basisVec4 1) = q + t • basisVec4 1 := by
          ext i; fin_cases i <;> simp [projH4_eq_mkVec4, hq0, basisVec4_apply]
        rw [hp_t, hTp_q, hT_shift1 q t]
      have hd_Tp : DifferentiableAt ℝ (fun u => T (projH4 u)) q := by
        have hd_Tq : DifferentiableAt ℝ T (projH4 q) := by
          rw [projH4_eq_self hq0]
          exact ((hT_src_cd.of_le (by norm_num)).contDiffAt
            (hUT_src.mem_nhds (hW_UT hq))).differentiableAt one_ne_zero
        exact hd_Tq.comp q projH4CLM.differentiableAt
      have hc := pderiv4_comp_shift (T := fun u => T (projH4 u)) hshift_Tp hd_Δ hd_Tp
      rwa [hTp_q] at hc
    have hcov := covAccel1_pairing_identity4 (κ := κ) hS₂.isOpen_UK
      (fun α β => hS₂.gK_cd 1 α β) hS₂.gK_symm hS₂.gK_det hS₂.Φ₀_proj
      (hS₂.Φ₀_cd 2) hS₂.Φ₀_maps hWχ_cd1 hq_cyl hq0 (hS₂.covAccel q hq_cyl hq0)
    dsimp only at hcov
    have hsum_eq :
        (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 μ (fun z => g₂ z α β) (Φ₀₂ q) * W_χ q μ *
            sliceTangentVec4 Φ₀₂ 1 q α * sliceTangentVec4 Φ₀₂ 1 q β) +
        2 * (∑ α : Fin 4, ∑ β : Fin 4,
          g₂ (Φ₀₂ q) α β * pderiv4 1 (fun u => W_χ u α) q *
            sliceTangentVec4 Φ₀₂ 1 q β) = 0 := by
      have hsym_q : (g₂ (Φ₀₂ q)).IsSymm := hS₂.gK_symm _ (hS₂.Φ₀_maps hq_cyl)
      have hsw : (∑ α : Fin 4, ∑ β : Fin 4,
            g₂ (Φ₀₂ q) α β *
              (pderiv4 1 (fun w => Δ₂ w α) (T q) * sliceTangentVec4 Φ₀₂ 1 q β +
               sliceTangentVec4 Φ₀₂ 1 q α * pderiv4 1 (fun w => Δ₂ w β) (T q))) =
          2 * (∑ α : Fin 4, ∑ β : Fin 4,
            g₂ (Φ₀₂ q) α β * pderiv4 1 (fun w => Δ₂ w α) (T q) *
              sliceTangentVec4 Φ₀₂ 1 q β) := by
        have h2 : (∑ α : Fin 4, ∑ β : Fin 4,
              g₂ (Φ₀₂ q) α β * (sliceTangentVec4 Φ₀₂ 1 q α *
                pderiv4 1 (fun w => Δ₂ w β) (T q))) =
            ∑ α : Fin 4, ∑ β : Fin 4,
              g₂ (Φ₀₂ q) α β * pderiv4 1 (fun w => Δ₂ w α) (T q) *
                sliceTangentVec4 Φ₀₂ 1 q β := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          rw [hsym_q.apply β α]; ring
        calc _ = (∑ α : Fin 4, ∑ β : Fin 4,
              g₂ (Φ₀₂ q) α β * (pderiv4 1 (fun w => Δ₂ w α) (T q) *
                sliceTangentVec4 Φ₀₂ 1 q β)) +
            (∑ α : Fin 4, ∑ β : Fin 4,
              g₂ (Φ₀₂ q) α β * (sliceTangentVec4 Φ₀₂ 1 q α *
                pderiv4 1 (fun w => Δ₂ w β) (T q))) := by
              simp only [mul_add, Finset.sum_add_distrib]
          _ = _ := by
              rw [h2]; simp only [two_mul, mul_assoc]
      simp only [hWχ_q, hp1_Wχ]
      rw [← hsw]
      have h11_id' : 0 =
          (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 μ (fun z => g₂ z α β) (Φ₀₂ q) * Δ₂ (T q) μ *
              sliceTangentVec4 Φ₀₂ 1 q α * sliceTangentVec4 Φ₀₂ 1 q β) +
          (∑ α : Fin 4, ∑ β : Fin 4,
            g₂ (Φ₀₂ q) α β *
              (pderiv4 1 (fun w => Δ₂ w α) (T q) * sliceTangentVec4 Φ₀₂ 1 q β +
               sliceTangentVec4 Φ₀₂ 1 q α * pderiv4 1 (fun w => Δ₂ w β) (T q))) := by
        rw [hΨA_Tq] at h11_id
        convert h11_id using 2
        · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ =>
            Finset.sum_congr rfl fun β _ => ?_
          dsimp only [WithLp.ofLp_toLp]
          rw [hVA1_Tq α, hVA1_Tq β]
        · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          dsimp only [WithLp.ofLp_toLp]
          rw [hVA1_Tq α, hVA1_Tq β]
      exact h11_id'.symm
    rw [hcov] at hsum_eq
    have hev_f : (fun u => slicePair4 g₂ Φ₀₂ u (W_χ u) (sliceTangentVec4 Φ₀₂ 1 u)) =ᶠ[𝓝 q]
        f_pair :=
      Filter.eventually_of_mem (hB_open.mem_nhds hqB) fun u hu => by
        dsimp [f_pair]; rw [hWχ_eq_B u hu]
    rw [pderiv4_eq_of_eventuallyEq hev_f 1, hev_f.eq_of_nhds] at hsum_eq
    linarith
  -- Show `f_pair y = 0` at `y 0 = 0, y 1 = v₀`:
  have hf_at_v0 : ∀ y ∈ W, y 0 = 0 → y 1 = v₀ → f_pair y = 0 := by
    intro y hy hy0 hy1
    have hp : T y ∈ W := hT_maps_W hy
    have hp0 : (T y) 0 = 0 := by rw [hT_coord0, hy0]
    have hp1 : (T y) 1 = v₀ := by rw [hT_coord1, hy1]
    have hp_S : T y ∈ S := hH_in_S (T y) hp hp0
    have hdiff := pullback_jet2_diff_of_jet1_eq_on_H hS_open hS₂.isOpen_UK
      (fun α β => hS₂.gK_cd 2 α β) hS₂.gK_symm hΨB_cd3 hΨA_cd3 hΨB_maps hΨA_maps
      hΨ_on_H h1_on_H hp_S hp0
    dsimp only at hdiff
    have h01_id := hdiff.2.2.2.2.1 1 (by decide)
    have htab₁ := jetDoubleNullMetric4_u_taylor_at_zero hJ₁₀_cd3
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hW_sub hp) hp0
    dsimp only at htab₁
    have htab' := hM'_taylor (T y) hp hp0
    have hw1_1 : J₁₀.w1 (T y) = 0 :=
      (doubleNullCubicCollarJet4_at_v0 hS₁ hzero_cd11 hzero_cd4).1 (T y) (hW_sub hp) hp0 hp1 |>.1
    have hw1_2 : J₂₀.w1 y = 0 :=
      (doubleNullCubicCollarJet4_at_v0 hS₂ hzero_cd11 hzero_cd4).1 y (hW_sub hy) hy0 hy1 |>.1
    have hp1_hB : pderiv4 0 (fun w => pullbackSym2_4 Ψ_B g₂ w 0 1) (T y) = 0 := by
      change pderiv4 0 (fun w => h_B w 0 1) (T y) = 0
      rw [(hB_vs_M₁ (T y) hp hp0 0 1).2.1]
      change pderiv4 0 (fun w => jetDoubleNullMetric4 J₁₀ w 0 1) (T y) = 0
      rw [htab₁.2.2.2.2.2.2.1, hw1_1, mul_zero]
    have hp1_hA : pderiv4 0 (fun w => pullbackSym2_4 Ψ_A g₂ w 0 1) (T y) = 0 := by
      change pderiv4 0 (fun w => h_A w 0 1) (T y) = 0
      rw [(hA_vs_M' (T y) hp hp0 0 1).2.1, htab'.2.2.2.2.1, hJ'_w1 (T y) hp,
        hT_inv y hy, hw1_2, mul_zero]
    rw [hp1_hB, hp1_hA, sub_self] at h01_id
    obtain ⟨hΨA_Ty, _, hVA1_Ty⟩ := hVA_at_Tq y hy hy0
    dsimp [f_pair, slicePair4, W_vec]
    rw [projH4_eq_self hy0]
    have hVA_eq : (WithLp.toLp 2 fun α => pderiv4 1 (fun w => Ψ_A w α) (T y)) =
        sliceTangentVec4 Φ₀₂ 1 y := by ext α; exact hVA1_Ty α
    rw [← hΨA_Ty, ← hVA_eq]
    exact h01_id.symm
  -- Integrate `pderiv4 1 f_pair = κ * f_pair` along `s ∈ [0, 1] ↦ rayToZ4 v₀ s q`:
  have hf_zero : ∀ q ∈ W, q 0 = 0 → f_pair q = 0 := by
    intro q hq hq0
    let Δv := q 1 - v₀
    let y₀ := mkVec4 0 v₀ (q 2) (q 3)
    have hray_line : ∀ s : ℝ, rayToZ4 v₀ s q = y₀ + (s * Δv) • basisVec4 1 := by
      intro s
      ext i; fin_cases i <;> simp [rayToZ4_eq_mkVec4, y₀, Δv, basisVec4_apply]; ring
    let g_ray : ℝ → ℝ := fun s =>
      Real.exp (-κ * (s * Δv)) * f_pair (rayToZ4 v₀ s q)
    have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g_ray 0 s := by
      intro s hs
      let ys := rayToZ4 v₀ s q
      have hys_W : ys ∈ W := hW_ray q hq s hs
      have hys0 : ys 0 = 0 := by simp [ys, rayToZ4_eq_mkVec4]
      have hd_f : DifferentiableAt ℝ f_pair ys :=
        (hf_cd1.contDiffAt (hW_open.mem_nhds hys_W)).differentiableAt one_ne_zero
      have hlin_s : HasDerivAt (fun t : ℝ => rayToZ4 v₀ t q) (Δv • basisVec4 1) s := by
        have hfn : (fun t : ℝ => rayToZ4 v₀ t q) =
            fun t : ℝ => y₀ + (t * Δv) • basisVec4 1 := funext hray_line
        rw [hfn]
        simpa using (((hasDerivAt_id s).mul_const Δv).smul_const (basisVec4 1)).const_add y₀
      have hdf_s : HasDerivAt (fun t : ℝ => f_pair (rayToZ4 v₀ t q))
          (Δv * pderiv4 1 f_pair ys) s := by
        have hc := hd_f.hasFDerivAt.comp_hasDerivAt s hlin_s
        exact hc.congr_deriv (by simp [pderiv4, map_smul, smul_eq_mul])
      have hexp_s : HasDerivAt (fun t : ℝ => Real.exp (-κ * (t * Δv)))
          ((-κ * Δv) * Real.exp (-κ * (s * Δv))) s := by
        have h1 : HasDerivAt (fun t : ℝ => -κ * (t * Δv)) (-κ * (1 * Δv)) s :=
          ((hasDerivAt_id s).mul_const Δv).const_mul (-κ)
        exact h1.exp.congr_deriv (by ring)
      exact (hexp_s.mul hdf_s).congr_deriv (by rw [hf_ode ys hys_W hys0]; ring)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hg_deriv s hs).hasDerivWithinAt)
      (C := 0) (fun _ _ => by simp)
      (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    have hg0 : g_ray 0 = 0 := by
      have hy₀_eq : rayToZ4 v₀ 0 q = y₀ := by simp [hray_line]
      have hy₀_W : y₀ ∈ W := hy₀_eq ▸ hW_ray q hq 0 ⟨le_rfl, zero_le_one⟩
      dsimp [g_ray]
      rw [hy₀_eq, hf_at_v0 y₀ hy₀_W (by simp [y₀]) (by simp [y₀]), mul_zero]
    have hg1_eq : g_ray 1 = 0 := by
      rw [hg0, sub_zero, zero_mul, norm_le_zero_iff] at hmvt
      exact hmvt
    have hray1 : rayToZ4 v₀ 1 q = q := by
      ext i; fin_cases i <;> simp [rayToZ4_eq_mkVec4, hq0]
    dsimp [g_ray] at hg1_eq
    rw [hray1] at hg1_eq
    exact (mul_eq_zero.mp hg1_eq).resolve_left (Real.exp_ne_zero _)
  -- Conclude `Δ₂ p = 0` for all `p ∈ W` with `p 0 = 0`:
  have hΔ₂_zero : ∀ p ∈ W, p 0 = 0 → Δ₂ p = 0 := by
    intro p hp hp0
    let q := T p
    have hq : q ∈ W := hT_maps_W hp
    have hq0 : q 0 = 0 := by rw [hT_coord0, hp0]
    have hq_cyl : q ∈ cylH4 v_lo v_hi := hW_sub hq
    have hpq : projH4 q = q := projH4_eq_self hq0
    have hTp_eq : T q = p := hT_inv p hp
    have hp_S : p ∈ S := hH_in_S p hp hp0
    have hdiff := pullback_jet2_diff_of_jet1_eq_on_H hS_open hS₂.isOpen_UK
      (fun α β => hS₂.gK_cd 2 α β) hS₂.gK_symm hΨB_cd3 hΨA_cd3 hΨB_maps hΨA_maps
      hΨ_on_H h1_on_H hp_S hp0
    dsimp only at hdiff
    have htab₁ := jetDoubleNullMetric4_u_taylor_at_zero hJ₁₀_cd3
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hW_sub hp) hp0
    dsimp only at htab₁
    have htab' := hM'_taylor p hp hp0
    obtain ⟨hΨA_p, hVA0_p, _⟩ := hVA_at_Tq q hq hq0
    rw [hTp_eq] at hΨA_p hVA0_p
    -- Pairing with `Φ₁₂(q)`:
    have hp_Φ₁ : slicePair4 g₂ Φ₀₂ q (Δ₂ p)
        (nullSlicePhi1 g₂ Φ₀₂ (collarOmega0 v₀ κ) q) = 0 := by
      have h00 := hdiff.2.2.2.1
      have hB00 : pderiv4 0 (fun w => pullbackSym2_4 Ψ_B g₂ w 0 0) p = 0 :=
        (hB_vs_M₁ p hp hp0 0 0).2.1.trans htab₁.2.1
      have hA00 : pderiv4 0 (fun w => pullbackSym2_4 Ψ_A g₂ w 0 0) p = 0 :=
        (hA_vs_M' p hp hp0 0 0).2.1.trans htab'.2.1
      rw [hB00, hA00, sub_self, hΨA_p] at h00
      have hVA0_eq : (WithLp.toLp 2 fun α => pderiv4 0 (fun w => Ψ_A w α) p) =
          nullSlicePhi1 g₂ Φ₀₂ (collarOmega0 v₀ κ) q := by ext α; exact hVA0_p α
      rw [hVA0_eq] at h00
      change bilinForm4 (g₂ (Φ₀₂ (projH4 q))) (Δ₂ p)
        (nullSlicePhi1 g₂ Φ₀₂ (collarOmega0 v₀ κ) q) = 0
      rw [hpq]
      have h00' : 0 = 2 * bilinForm4 (g₂ (Φ₀₂ q)) (Δ₂ p)
          (nullSlicePhi1 g₂ Φ₀₂ (collarOmega0 v₀ κ) q) := h00
      linarith
    -- Pairing with `V_{2, 1}(q)`:
    have hp_V1 : slicePair4 g₂ Φ₀₂ q (Δ₂ p) (sliceTangentVec4 Φ₀₂ 1 q) = 0 := by
      have h := hf_zero q hq hq0
      simpa [f_pair, W_vec, hpq, hTp_eq] using h
    -- Pairings with `V_A(2)` and `V_A(3)` at `p`, and linear span of `V_{2, 2}(q), V_{2, 3}(q)`:
    let VA : Fin 4 → Vec4 := fun j => WithLp.toLp 2 fun α => pderiv4 j (fun w => Ψ_A w α) p
    have hp_VA : ∀ j : Fin 4, (j = 2 ∨ j = 3) →
        slicePair4 g₂ Φ₀₂ q (Δ₂ p) (VA j) = 0 := by
      intro j hj
      have hj0 : j ≠ 0 := by rcases hj with rfl | rfl <;> decide
      have h0j := hdiff.2.2.2.2.1 j hj0
      have hB0j : pderiv4 0 (fun w => pullbackSym2_4 Ψ_B g₂ w 0 j) p = 0 := by
        rcases hj with rfl | rfl
        · exact (hB_vs_M₁ p hp hp0 0 2).2.1.trans htab₁.2.2.1
        · exact (hB_vs_M₁ p hp hp0 0 3).2.1.trans htab₁.2.2.2.1
      have hA0j : pderiv4 0 (fun w => pullbackSym2_4 Ψ_A g₂ w 0 j) p = 0 := by
        rcases hj with rfl | rfl
        · exact (hA_vs_M' p hp hp0 0 2).2.1.trans htab'.2.2.1
        · exact (hA_vs_M' p hp hp0 0 3).2.1.trans htab'.2.2.2.1
      rw [hB0j, hA0j, sub_self, hΨA_p] at h0j
      change bilinForm4 (g₂ (Φ₀₂ (projH4 q))) (Δ₂ p) (VA j) = 0
      rw [hpq]; exact h0j.symm
    have hV2_span : ∀ k : Fin 4, (k = 2 ∨ k = 3) →
        sliceTangentVec4 Φ₀₂ k q =
          jacobianMat4 T q 2 k • VA 2 + jacobianMat4 T q 3 k • VA 3 := by
      intro k hk
      ext α
      -- Differentiate along the horizontal line `t ↦ q + t • basisVec4 k` (`(q + t • e_k) 0 = 0`):
      have hd_Φ₀₂_α : DifferentiableAt ℝ (fun y => Φ₀₂ y α) q :=
        (((coordCLM4 α).contDiff.comp_contDiffOn (hS₂.Φ₀_cd 1)).contDiffAt
          (hopen_cyl.mem_nhds hq_cyl)).differentiableAt one_ne_zero
      have hd_T_q : DifferentiableAt ℝ T q :=
        ((hT_src_cd.of_le (by norm_num)).contDiffAt
          (hUT_src.mem_nhds (hW_UT hq))).differentiableAt one_ne_zero
      have hd_ΨA_p : DifferentiableAt ℝ (fun w => Ψ_A w α) (T q) := by
        rw [hTp_eq]
        exact (((coordCLM4 α).contDiff.comp_contDiffOn hΨA_cd3).contDiffAt
          (hS_open.mem_nhds hp_S)).differentiableAt (by norm_num)
      have hk0 : (0 : Fin 4) ≠ k := by rcases hk with rfl | rfl <;> decide
      have hline_eq : (fun t : ℝ => Ψ_A (T (q + t • basisVec4 k)) α) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ => Φ₀₂ (q + t • basisVec4 k) α := by
        filter_upwards [eventually_line_mem_open4 hW_open hq k] with t ht
        have ht0 : (q + t • basisVec4 k) 0 = 0 := by simp [hq0, basisVec4_apply, hk0]
        dsimp [Ψ_A]
        rw [hT_inv _ ht, hΦ₂_on_H _ (hW_sub ht) ht0]
      have hd_eq : pderiv4 k (fun y => Φ₀₂ y α) q =
          pderiv4 k (fun y => Ψ_A (T y) α) q :=
        (pderiv4_eq_of_hasDerivAt (hd_ΨA_p.comp q hd_T_q)
          ((hasDerivAt_line4 hd_Φ₀₂_α k).congr_of_eventuallyEq hline_eq)).symm
      change pderiv4 k (fun y => Φ₀₂ y α) (projH4 q) = _
      rw [hpq, hd_eq, pderiv4_comp_vec4 hd_ΨA_p hd_T_q k, hTp_eq]
      obtain ⟨hr0, hr1⟩ := hJT_row01 q (hW_UT hq) k hk
      rw [Fin.sum_univ_four, hr0, hr1]
      dsimp only [VA, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_toLp]
      simp only [smul_eq_mul]
      ring
    have hsym₂ : (g₂ (Φ₀₂ (projH4 q))).IsSymm := by
      rw [hpq]; exact hS₂.gK_symm _ (hS₂.Φ₀_maps hq_cyl)
    have hp_V2 : slicePair4 g₂ Φ₀₂ q (Δ₂ p) (sliceTangentVec4 Φ₀₂ 2 q) = 0 := by
      rw [hV2_span 2 (Or.inl rfl), slicePair4_add_right hsym₂,
        slicePair4_smul_right hsym₂, slicePair4_smul_right hsym₂,
        hp_VA 2 (Or.inl rfl), hp_VA 3 (Or.inr rfl)]; ring
    have hp_V3 : slicePair4 g₂ Φ₀₂ q (Δ₂ p) (sliceTangentVec4 Φ₀₂ 3 q) = 0 := by
      rw [hV2_span 3 (Or.inr rfl), slicePair4_add_right hsym₂,
        slicePair4_smul_right hsym₂, slicePair4_smul_right hsym₂,
        hp_VA 2 (Or.inl rfl), hp_VA 3 (Or.inr rfl)]; ring
    exact eq_zero_of_slicePair4_zero hsym₂
      (by rw [hpq]; exact hS₂.gK_det _ (hS₂.Φ₀_maps hq_cyl))
      (collarOmega0_pos v₀ κ _).ne'
      (hS₂.null_11 q hq_cyl) (hS₂.null_12 q hq_cyl) (hS₂.null_13 q hq_cyl)
      (hS₂.det0_pos q hq_cyl).ne' (hS₂.cr_pos q hq_cyl).ne'
      hp_Φ₁ hp_V1 hp_V2 hp_V3
  -- Step C: Tangential derivatives of `Δ₂` vanish at `{p ∈ W | p 0 = 0}`, giving `h22, h23, h33` equality:
  have hh_on_H : ∀ p ∈ W, p 0 = 0 →
      J₁₀.h22 p = J'.h22 p ∧ J₁₀.h23 p = J'.h23 p ∧ J₁₀.h33 p = J'.h33 p := by
    intro p hp hp0
    have hp_S : p ∈ S := hH_in_S p hp hp0
    have hdiff := pullback_jet2_diff_of_jet1_eq_on_H hS_open hS₂.isOpen_UK
      (fun α β => hS₂.gK_cd 2 α β) hS₂.gK_symm hΨB_cd3 hΨA_cd3 hΨB_maps hΨA_maps
      hΨ_on_H h1_on_H hp_S hp0
    dsimp only at hdiff
    have htab₁ := jetDoubleNullMetric4_u_taylor_at_zero hJ₁₀_cd3
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hW_sub hp) hp0
    dsimp only at htab₁
    have htab' := hM'_taylor p hp hp0
    have hpΔ_zero : ∀ k : Fin 4, k ≠ 0 → ∀ α : Fin 4,
        pderiv4 k (fun w => Δ₂ w α) p = 0 := by
      intro k hk α
      have h0k : (0 : Fin 4) ≠ k := Ne.symm hk
      have hd_Δ : DifferentiableAt ℝ (fun w => Δ₂ w α) p :=
        ((hΔ₂_cd1 α).contDiffAt (hS_open.mem_nhds hp_S)).differentiableAt one_ne_zero
      have hline : (fun t : ℝ => Δ₂ (p + t • basisVec4 k) α) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
        filter_upwards [eventually_line_mem_open4 hW_open hp k] with t ht
        have ht0 : (p + t • basisVec4 k) 0 = 0 := by simp [hp0, basisVec4_apply, h0k]
        simp [hΔ₂_zero _ ht ht0]
      exact pderiv4_eq_of_hasDerivAt hd_Δ ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hline)
    have hp2_eq : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
        pderiv4 0 (pderiv4 0 (fun w => jetDoubleNullMetric4 J₁₀ w i j)) p =
          pderiv4 0 (pderiv4 0 (fun w => M' w i j)) p := by
      intro i j hi hj
      have h2 := hdiff.2.2.2.2.2 i j hi hj
      have hΔp : ∀ μ : Fin 4,
          pderiv4 0 (pderiv4 0 (fun u => Ψ_B u μ)) p -
            pderiv4 0 (pderiv4 0 (fun u => Ψ_A u μ)) p = 0 := fun μ => by
        change Δ₂ p μ = 0; simp [hΔ₂_zero p hp hp0]
      have hpΔ_i : ∀ α : Fin 4,
          pderiv4 i (fun w => pderiv4 0 (pderiv4 0 (fun u => Ψ_B u α)) w -
            pderiv4 0 (pderiv4 0 (fun u => Ψ_A u α)) w) p = 0 := hpΔ_zero i hi
      have hpΔ_j : ∀ β : Fin 4,
          pderiv4 j (fun w => pderiv4 0 (pderiv4 0 (fun u => Ψ_B u β)) w -
            pderiv4 0 (pderiv4 0 (fun u => Ψ_A u β)) w) p = 0 := hpΔ_zero j hj
      simp only [hΔp, hpΔ_i, hpΔ_j, mul_zero, zero_mul, add_zero, Finset.sum_const_zero] at h2
      have hBA : pderiv4 0 (pderiv4 0 (fun w => h_B w i j)) p =
          pderiv4 0 (pderiv4 0 (fun w => h_A w i j)) p := sub_eq_zero.mp h2
      exact (hB_vs_M₁ p hp hp0 i j).2.2.symm.trans (hBA.trans (hA_vs_M' p hp hp0 i j).2.2)
    have hh22 := hp2_eq 2 2 (by decide) (by decide)
    have hh23 := hp2_eq 2 3 (by decide) (by decide)
    have hh33 := hp2_eq 3 3 (by decide) (by decide)
    rw [htab₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      htab'.2.2.2.2.2.2.2.2.2.2.2.1] at hh22
    rw [htab₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      htab'.2.2.2.2.2.2.2.2.2.2.2.2.1] at hh23
    rw [htab₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      htab'.2.2.2.2.2.2.2.2.2.2.2.2.2] at hh33
    exact ⟨hh22, hh23, hh33⟩
  -- Step D: Lift from `p = projH4 w ∈ W` (`p 0 = 0`) to any `w ∈ W` via `projH4`-invariance of `J₁₀` and `J'`:
  intro w hw
  let p := projH4 w
  have hp_W : p ∈ W := (hW_proj w).mp hw
  have hp0 : p 0 = 0 := projH4_zero w
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, _⟩ := hstage01_on_H p hp_W hp0
  obtain ⟨e10, e11, e12⟩ := hh_on_H p hp_W hp0
  have hp₁ := hJ₁₀_proj w (hW_sub hw)
  have hp' := hJ'_proj w hw
  dsimp [p] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  exact ⟨hp₁.1.symm.trans (e1.trans hp'.1),
    hp₁.2.1.symm.trans (e2.trans hp'.2.1),
    hp₁.2.2.1.symm.trans (e3.trans hp'.2.2.1),
    hp₁.2.2.2.1.symm.trans (e4.trans hp'.2.2.2.1),
    hp₁.2.2.2.2.1.symm.trans (e5.trans hp'.2.2.2.2.1),
    hp₁.2.2.2.2.2.1.symm.trans (e6.trans hp'.2.2.2.2.2.1),
    hp₁.2.2.2.2.2.2.1.symm.trans (e7.trans hp'.2.2.2.2.2.2.1),
    hp₁.2.2.2.2.2.2.2.1.symm.trans (e8.trans hp'.2.2.2.2.2.2.2.1),
    hp₁.2.2.2.2.2.2.2.2.1.symm.trans (e9.trans hp'.2.2.2.2.2.2.2.2.1),
    hp₁.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans (e10.trans hp'.2.2.2.2.2.2.2.2.2.2.2.2.1),
    hp₁.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans (e11.trans hp'.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
    hp₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans (e12.trans hp'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)⟩

/-- **`halfTurnPolar4` (`R_π`) Invariance of `doubleNullCubicCollarJet4`**:
If `(U_K, g_K, Φ₀)` and the initial sphere data `(w1_init, w2_init)` at `v = v₀` are
`halfTurnPolar4`-invariant, then `J = doubleNullCubicCollarJet4 hS hw1 w2_init` has
`halfTurnPolar4`-invariant Stage-0 data on `cylH4 v_lo v_hi` and `halfTurnPolar4`-covariant
9-field initial sphere data at `{u = 0, v = v₀}`. -/
theorem doubleNullCubicCollarJet4_halfTurn_compat {r : ℕ}
    {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4} {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (hU_ht : MapsTo halfTurnPolar4 U_K U_K)
    (hg_ht : ∀ y ∈ U_K, pullbackSym2_4 halfTurnPolar4 g_K y = g_K y)
    (hΦ₀_ht : ∀ w ∈ cylH4 v_lo v_hi, halfTurnPolar4 (Φ₀ w) = Φ₀ (halfTurnPolar4 w))
    {w1_init w2_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (hw2 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) w2_init (cylH4 v_lo v_hi))
    (hw1_ht : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 → w 1 = v₀ →
      w1_init (halfTurnPolar4 w) = w1_init w)
    (hw2_ht : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 → w 1 = v₀ →
      w2_init (halfTurnPolar4 w) = w2_init w) :
    let J := doubleNullCubicCollarJet4 hS hw1 w2_init
    (∀ w ∈ cylH4 v_lo v_hi,
      J.Ω₀ (halfTurnPolar4 w) = J.Ω₀ w ∧ J.g22 (halfTurnPolar4 w) = J.g22 w ∧
      J.g23 (halfTurnPolar4 w) = J.g23 w ∧ J.g33 (halfTurnPolar4 w) = J.g33 w) ∧
    (∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 → w 1 = v₀ →
      -J.b12 (halfTurnPolar4 w) = J.b12 w ∧ -J.b13 (halfTurnPolar4 w) = J.b13 w ∧
      J.k22 (halfTurnPolar4 w) = J.k22 w ∧ J.k23 (halfTurnPolar4 w) = J.k23 w ∧
      J.k33 (halfTurnPolar4 w) = J.k33 w ∧
      J.w1 (halfTurnPolar4 w) = J.w1 w ∧
      J.h22 (halfTurnPolar4 w) = J.h22 w ∧ J.h23 (halfTurnPolar4 w) = J.h23 w ∧
      J.w2 (halfTurnPolar4 w) = J.w2 w) := by
  intro J
  let hzero_cd11 : ContDiffOn ℝ (((0 + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun _ : Vec4 => (0 : ℝ)) (cylH4 v_lo v_hi) := contDiffOn_const
  let hzero_cd4 : ContDiffOn ℝ (((0 + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun _ : Vec4 => (0 : ℝ)) (cylH4 v_lo v_hi) := contDiffOn_const
  let J₀ := doubleNullCubicCollarJet4 (r := 0) hS hzero_cd11 (fun _ => 0)
  obtain ⟨_, hJ₀_cd4, hJ₀_proj⟩ :=
    contDiffOn_doubleNullCubicCollar4 hS hzero_cd11 hzero_cd4
  have hJ₀_cd3 : JetDataContDiffOn4 3 v_lo v_hi J₀ := hJ₀_cd4.of_le (by omega)
  have hJ'_cd3 := halfTurnJetData4_contDiffOn4 hJ₀_cd3
  have hshift1 : ∀ z : Vec4, ∀ t : ℝ,
      halfTurnPolar4 (z + t • basisVec4 1) = halfTurnPolar4 z + t • basisVec4 1 := by
    intro z t; ext i; fin_cases i <;> simp [halfTurnPolar4, basisVec4_apply]
  have hinv := doubleNullCubicCollarJet4_involution_compat
    hS hS (isOpen_cylH4 v_lo v_hi) Subset.rfl
    (fun w => ⟨fun hw => projH4_mem_cylH4.mpr hw, fun hw => projH4_mem_cylH4.mp hw⟩)
    (fun _ hz _ hs => rayToZ4_mem_cylH4 hS.v₀_mem hs hz)
    (fun _ hw => halfTurnPolar4_mem_cylH4.mpr hw)
    (fun w _ => halfTurnPolar4_involutive w)
    isOpen_univ (subset_univ _) contDiff_halfTurnPolar4.contDiffOn
    (fun z => by simp [halfTurnPolar4])
    (fun z => by simp [halfTurnPolar4])
    halfTurnPolar4_shift_basis0 hshift1
    (fun z _ t _ => by simp only [jacobianMat4_halfTurnPolar4])
    hS.isOpen_UK contDiff_halfTurnPolar4.contDiffOn hU_ht hS.Φ₀_maps hg_ht hΦ₀_ht
    ⟨hJ'_cd3.hΩ₀, hJ'_cd3.hg22, hJ'_cd3.hg23, hJ'_cd3.hg33,
     hJ'_cd3.hb12, hJ'_cd3.hb13, hJ'_cd3.hk22, hJ'_cd3.hk23, hJ'_cd3.hk33,
     hJ'_cd3.hw1, hJ'_cd3.hb22, hJ'_cd3.hb23, hJ'_cd3.hh22, hJ'_cd3.hh23, hJ'_cd3.hh33,
     hJ'_cd3.hw2⟩
    ⟨fun _ => by simp [halfTurnJetData4, J₀, doubleNullCubicCollarJet4],
     fun _ => by simp [halfTurnJetData4, J₀, doubleNullCubicCollarJet4],
     fun _ => rfl⟩
    (halfTurnJetData4_projInvOn4 hJ₀_proj)
    (fun _ _ => collarOmega0_pos v₀ κ _)
    (fun _ _ => rfl)
    (fun w _ => pullback_halfTurnPolar4_jetDoubleNullMetric4_eq J₀ w)
  have hv0_spec := doubleNullCubicCollarJet4_at_v0 hS hw1 hw2
  refine ⟨fun w hw => ?_, fun w hw hw0 hw1_v => ?_⟩
  · obtain ⟨e1, e2, e3, e4, _⟩ := hinv w hw
    exact ⟨e1.symm, e2.symm, e3.symm, e4.symm⟩
  · have htw : halfTurnPolar4 w ∈ cylH4 v_lo v_hi := halfTurnPolar4_mem_cylH4.mpr hw
    have htw0 : (halfTurnPolar4 w) 0 = 0 := by simp [halfTurnPolar4, hw0]
    have htw1 : (halfTurnPolar4 w) 1 = v₀ := by simp [halfTurnPolar4, hw1_v]
    obtain ⟨_, _, _, _, eb12, eb13, ek22, ek23, ek33, eh22, eh23, _⟩ := hinv w hw
    obtain ⟨hw_v0, hh_sh⟩ := hv0_spec
    obtain ⟨hw1_w, hw2_w⟩ := hw_v0 w hw hw0 hw1_v
    obtain ⟨hw1_tw, hw2_tw⟩ := hw_v0 (halfTurnPolar4 w) htw htw0 htw1
    obtain ⟨hh22_w, hh23_w, _⟩ := hh_sh w hw hw0
    obtain ⟨hh22_tw, hh23_tw, _⟩ := hh_sh (halfTurnPolar4 w) htw htw0
    have his_w : collarInitSlice4 v₀ w = w := collarInitSlice4_eq_self hw0 hw1_v
    have his_tw : collarInitSlice4 v₀ (halfTurnPolar4 w) = halfTurnPolar4 w :=
      collarInitSlice4_eq_self htw0 htw1
    -- Note `J₀` and `(r := r)` zero-initial jet have definitionally equal `k_{AB}` and `h_{AB}`:
    have hk_def : J₀.k22 = J.k22 ∧ J₀.k23 = J.k23 ∧ J₀.k33 = J.k33 := ⟨rfl, rfl, rfl⟩
    refine ⟨eb12.symm, eb13.symm, ek22.symm, ek23.symm, ek33.symm, ?_, ?_, ?_, ?_⟩
    · rw [hw1_tw, hw1_w, hw1_ht w hw hw0 hw1_v]
    · rw [hh22_tw, hh22_w, his_tw, his_w, hw1_ht w hw hw0 hw1_v]
      change (halfTurnJetData4 J₀).h22 w + 2 * w1_init w * (halfTurnJetData4 J₀).k22 w =
        J₀.h22 w + 2 * w1_init w * J₀.k22 w
      rw [← eh22, ← ek22]
    · rw [hh23_tw, hh23_w, his_tw, his_w, hw1_ht w hw hw0 hw1_v]
      change (halfTurnJetData4 J₀).h23 w + 2 * w1_init w * (halfTurnJetData4 J₀).k23 w =
        J₀.h23 w + 2 * w1_init w * J₀.k23 w
      rw [← eh23, ← ek23]
    · rw [hw2_tw, hw2_w, hw2_ht w hw hw0 hw1_v]

/-- **`stereoTransition4` North-South Compatibility of `doubleNullCubicCollarJet4`**:
If the North/South slice data `(U_K b, g_K b, Φ₀ b)` and initial sphere data `(w1_init b, w2_init b)`
at `v = v₀` are compatible under `stereoTransition4` across `annulusCylH4 v_lo v_hi (1 / 4)`, then
`J b = doubleNullCubicCollarJet4 (hS b) (hw1 b) (w2_init b)` have `stereoTransition4`-compatible
Stage-0 data on `annulusCylH4 v_lo v_hi (1 / 4)` and `stereoTransition4`-compatible 9-field initial
sphere data at `{u = 0, v = v₀}`. -/
theorem doubleNullCubicCollarJet4_stereoTransition_compat {r : ℕ}
    {v_lo v_hi v₀ κ : ℝ}
    {U_K : Bool → Set Vec4} {g_K : Bool → Sym2Field4} {Φ₀ : Bool → Vec4 → Vec4}
    (hS : ∀ b : Bool, OutgoingNullSliceData4 v_lo v_hi v₀ κ (U_K b) (g_K b) (Φ₀ b))
    {U_T_tgt : Set Vec4}
    (hUT_tgt : IsOpen U_T_tgt)
    (hUT_ne : ∀ y ∈ U_T_tgt, (y 2) ^ 2 + (y 3) ^ 2 ≠ 0)
    (hTK_maps : MapsTo stereoTransition4 U_T_tgt (U_K false))
    (hΦ₀_UT : MapsTo (Φ₀ true) (annulusCylH4 v_lo v_hi (1 / 4 : ℝ)) U_T_tgt)
    (hTK_g : ∀ y ∈ U_T_tgt, pullbackSym2_4 stereoTransition4 (g_K false) y = g_K true y)
    (hΦ₀_st : ∀ w ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ),
      stereoTransition4 (Φ₀ true w) = Φ₀ false (stereoTransition4 w))
    {w1_init w2_init : Bool → Vec4 → ℝ}
    (hw1 : ∀ b : Bool,
      ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) (w1_init b) (cylH4 v_lo v_hi))
    (hw2 : ∀ b : Bool,
      ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (w2_init b) (cylH4 v_lo v_hi))
    (hw1_st : ∀ w ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ), w 0 = 0 → w 1 = v₀ →
      w1_init true w = w1_init false (stereoTransition4 w))
    (hw2_st : ∀ w ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ), w 0 = 0 → w 1 = v₀ →
      w2_init true w = w2_init false (stereoTransition4 w)) :
    let J := fun b => doubleNullCubicCollarJet4 (hS b) (hw1 b) (w2_init b)
    let J' := stereoPullbackJetData4 (J false)
    (∀ w ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ),
      (J true).Ω₀ w = J'.Ω₀ w ∧ (J true).g22 w = J'.g22 w ∧
      (J true).g23 w = J'.g23 w ∧ (J true).g33 w = J'.g33 w) ∧
    (∀ w ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ), w 0 = 0 → w 1 = v₀ →
      (J true).b12 w = J'.b12 w ∧ (J true).b13 w = J'.b13 w ∧
      (J true).k22 w = J'.k22 w ∧ (J true).k23 w = J'.k23 w ∧ (J true).k33 w = J'.k33 w ∧
      (J true).w1 w = J'.w1 w ∧
      (J true).h22 w = J'.h22 w ∧ (J true).h23 w = J'.h23 w ∧
      (J true).w2 w = J'.w2 w) := by
  intro J J'
  let Ua := annulusCylH4 v_lo v_hi (1 / 4 : ℝ)
  let hzero_cd11 : ContDiffOn ℝ (((0 + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun _ : Vec4 => (0 : ℝ)) (cylH4 v_lo v_hi) := contDiffOn_const
  let hzero_cd4 : ContDiffOn ℝ (((0 + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun _ : Vec4 => (0 : ℝ)) (cylH4 v_lo v_hi) := contDiffOn_const
  let J₁₀ := doubleNullCubicCollarJet4 (r := 0) (hS true) hzero_cd11 (fun _ => 0)
  let J₂₀ := doubleNullCubicCollarJet4 (r := 0) (hS false) hzero_cd11 (fun _ => 0)
  let J'₀ := stereoPullbackJetData4 J₂₀
  obtain ⟨_, hJ₂₀_cd4, hJ₂₀_proj⟩ :=
    contDiffOn_doubleNullCubicCollar4 (hS false) hzero_cd11 hzero_cd4
  have hJ₂₀_cd3 : JetDataContDiffOn4 3 v_lo v_hi J₂₀ := hJ₂₀_cd4.of_le (by omega)
  have hρ_ne : ∀ z ∈ Ua, (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 :=
    fun z hz => ne_of_gt (by linarith [hz.2])
  have hρ2_ne : ∀ z ∈ Ua, ((z 2) ^ 2 + (z 3) ^ 2) ^ 2 ≠ 0 :=
    fun z hz => pow_ne_zero 2 (hρ_ne z hz)
  have hst_inv : ∀ w ∈ Ua, stereoTransition4 (stereoTransition4 w) = w := by
    intro w hw
    have hne := hρ_ne w hw
    ext i; fin_cases i
    · simp [stereoTransition4]
    · simp [stereoTransition4]
    · dsimp [stereoTransition4]; field_simp [hne]
    · dsimp [stereoTransition4]; field_simp [hne]
  have hshift1 : ∀ z : Vec4, ∀ t : ℝ,
      stereoTransition4 (z + t • basisVec4 1) = stereoTransition4 z + t • basisVec4 1 := by
    intro z t; ext i; fin_cases i <;> simp [stereoTransition4, basisVec4_apply]
  let U_T_src : Set Vec4 := {z : Vec4 | (z 2) ^ 2 + (z 3) ^ 2 ≠ 0}
  have hUT_src_open : IsOpen U_T_src :=
    isOpen_ne_fun (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2))
      continuous_const
  have hJT_indep0 : ∀ z ∈ U_T_src, ∀ t : ℝ, z + t • basisVec4 0 ∈ U_T_src →
      jacobianMat4 stereoTransition4 (z + t • basisVec4 0) =
        jacobianMat4 stereoTransition4 z := by
    intro z hz t hzt
    rw [jacobianMat4_stereoTransition4 hzt, jacobianMat4_stereoTransition4 hz]
    simp [basisVec4_apply]
  -- `C^3` smoothness and `projH4`-invariance of `J'₀ = stereoPullbackJetData4 J₂₀` on `Ua`:
  have hS_cd3 : ContDiffOn ℝ 3 stereoTransition4 Ua :=
    contDiffOn_stereoTransition4.mono hρ_ne
  have hS_maps_cyl : MapsTo stereoTransition4 Ua (cylH4 v_lo v_hi) :=
    fun _ hz => (stereoTransition4_mem_cylH4_of_annulus hz).1
  have hc2 := contDiffOn_coord4 (n := (3 : WithTop ℕ∞)) 2 Ua
  have hc3 := contDiffOn_coord4 (n := (3 : WithTop ℕ∞)) 3 Ua
  have hρ_sq := ((hc2.pow 2).add (hc3.pow 2)).pow 2
  have hm22 : ContDiffOn ℝ 3 stereoJac22 Ua := ((hc3.pow 2).sub (hc2.pow 2)).div hρ_sq hρ2_ne
  have hm23 : ContDiffOn ℝ 3 stereoJac23 Ua :=
    (((contDiffOn_const (c := (-2 : ℝ))).mul hc2).mul hc3).div hρ_sq hρ2_ne
  have hm33 : ContDiffOn ℝ 3 stereoJac33 Ua := ((hc2.pow 2).sub (hc3.pow 2)).div hρ_sq hρ2_ne
  have hn22 : ContDiffOn ℝ 3 stereoInvJac22 Ua := (hc3.pow 2).sub (hc2.pow 2)
  have hn23 : ContDiffOn ℝ 3 stereoInvJac23 Ua :=
    ((contDiffOn_const (c := (-2 : ℝ))).mul hc2).mul hc3
  have hn33 : ContDiffOn ℝ 3 stereoInvJac33 Ua := (hc2.pow 2).sub (hc3.pow 2)
  have hvec_cd : ∀ {v2 v3 : Vec4 → ℝ},
      ContDiffOn ℝ 3 v2 (cylH4 v_lo v_hi) → ContDiffOn ℝ 3 v3 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ 3 (stereoPullVec2 v2 v3) Ua ∧
      ContDiffOn ℝ 3 (stereoPullVec3 v2 v3) Ua := fun hv2 hv3 =>
    ⟨(hn22.mul (hv2.comp hS_cd3 hS_maps_cyl)).add (hn23.mul (hv3.comp hS_cd3 hS_maps_cyl)),
     (hn23.mul (hv2.comp hS_cd3 hS_maps_cyl)).add (hn33.mul (hv3.comp hS_cd3 hS_maps_cyl))⟩
  have hsym_cd : ∀ {t22 t23 t33 : Vec4 → ℝ},
      ContDiffOn ℝ 3 t22 (cylH4 v_lo v_hi) → ContDiffOn ℝ 3 t23 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ 3 t33 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ 3 (stereoPullSym22 t22 t23 t33) Ua ∧
      ContDiffOn ℝ 3 (stereoPullSym23 t22 t23 t33) Ua ∧
      ContDiffOn ℝ 3 (stereoPullSym33 t22 t23 t33) Ua := fun ht22 ht23 ht33 => by
    have c22 := ht22.comp hS_cd3 hS_maps_cyl
    have c23 := ht23.comp hS_cd3 hS_maps_cyl
    have c33 := ht33.comp hS_cd3 hS_maps_cyl
    exact ⟨(((hm22.pow 2).mul c22).add
              ((((contDiffOn_const (c := (2 : ℝ))).mul hm22).mul hm23).mul c23)).add
            ((hm23.pow 2).mul c33),
           (((hm22.mul hm23).mul c22).add
              (((hm22.mul hm33).add (hm23.pow 2)).mul c23)).add
            ((hm23.mul hm33).mul c33),
           (((hm23.pow 2).mul c22).add
              ((((contDiffOn_const (c := (2 : ℝ))).mul hm23).mul hm33).mul c23)).add
            ((hm33.pow 2).mul c33)⟩
  obtain ⟨cg22, cg23, cg33⟩ := hsym_cd hJ₂₀_cd3.hg22 hJ₂₀_cd3.hg23 hJ₂₀_cd3.hg33
  obtain ⟨cb12, cb13⟩ := hvec_cd hJ₂₀_cd3.hb12 hJ₂₀_cd3.hb13
  obtain ⟨ck22, ck23, ck33⟩ := hsym_cd hJ₂₀_cd3.hk22 hJ₂₀_cd3.hk23 hJ₂₀_cd3.hk33
  obtain ⟨cb22, cb23⟩ := hvec_cd hJ₂₀_cd3.hb22 hJ₂₀_cd3.hb23
  obtain ⟨ch22, ch23, ch33⟩ := hsym_cd hJ₂₀_cd3.hh22 hJ₂₀_cd3.hh23 hJ₂₀_cd3.hh33
  have cΩ₀ : ContDiffOn ℝ 3 J'₀.Ω₀ Ua :=
    (hJ₂₀_cd3.hΩ₀ : ContDiffOn ℝ 3 J₂₀.Ω₀ _).comp hS_cd3 hS_maps_cyl
  have cw1 : ContDiffOn ℝ 3 J'₀.w1 Ua :=
    (hJ₂₀_cd3.hw1 : ContDiffOn ℝ 3 J₂₀.w1 _).comp hS_cd3 hS_maps_cyl
  have cw2 : ContDiffOn ℝ 3 J'₀.w2 Ua :=
    (hJ₂₀_cd3.hw2 : ContDiffOn ℝ 3 J₂₀.w2 _).comp hS_cd3 hS_maps_cyl
  have hJ'₀_proj : JetDataProjInvOn4 Ua J'₀ := by
    intro w hw
    have hSw := (stereoTransition4_mem_cylH4_of_annulus hw).1
    have hp2 : JetDataProjInvOn4 (cylH4 v_lo v_hi) J₂₀ := hJ₂₀_proj
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ :=
      hp2 (stereoTransition4 w) hSw
    have hp : stereoTransition4 (projH4 w) = projH4 (stereoTransition4 w) :=
      (projH4_stereoTransition4 w).symm
    have hjac : stereoJac22 (projH4 w) = stereoJac22 w ∧
        stereoJac23 (projH4 w) = stereoJac23 w ∧
        stereoJac33 (projH4 w) = stereoJac33 w ∧
        stereoInvJac22 (projH4 w) = stereoInvJac22 w ∧
        stereoInvJac23 (projH4 w) = stereoInvJac23 w ∧
        stereoInvJac33 (projH4 w) = stereoInvJac33 w := by
      simp [stereoJac22, stereoJac23, stereoJac33, stereoInvJac22, stereoInvJac23, stereoInvJac33]
    obtain ⟨jm22, jm23, jm33, jn22, jn23, jn33⟩ := hjac
    simp only [J'₀, stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33,
      stereoPullVec2, stereoPullVec3, hp, jm22, jm23, jm33, jn22, jn23, jn33,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]
    trivial
  have hinv := doubleNullCubicCollarJet4_involution_compat (J' := J'₀)
    (hS true) (hS false)
    (isOpen_annulusCylH4 v_lo v_hi (1 / 4 : ℝ))
    (fun _ hw => hw.1)
    (fun w => by simp [annulusCylH4, cylH4, projH4_eq_mkVec4])
    (fun z hz s hs => ⟨rayToZ4_mem_cylH4 (hS true).v₀_mem hs hz.1,
      by simpa [rayToZ4_eq_mkVec4] using hz.2⟩)
    (fun _ hw => stereoTransition4_mem_cylH4_of_annulus hw)
    hst_inv
    hUT_src_open hρ_ne contDiffOn_stereoTransition4
    (fun z => by simp [stereoTransition4])
    (fun z => by simp [stereoTransition4])
    stereoTransition4_shift_basis0 hshift1 hJT_indep0
    hUT_tgt (contDiffOn_stereoTransition4.mono hUT_ne) hTK_maps hΦ₀_UT hTK_g hΦ₀_st
    ⟨cΩ₀, cg22, cg23, cg33, cb12, cb13, ck22, ck23, ck33, cw1, cb22, cb23, ch22, ch23, ch33, cw2⟩
    ⟨fun u => by dsimp [J'₀, stereoPullbackJetData4, stereoPullVec2, J₂₀, doubleNullCubicCollarJet4]; ring,
     fun u => by dsimp [J'₀, stereoPullbackJetData4, stereoPullVec3, J₂₀, doubleNullCubicCollarJet4]; ring,
     fun _ => rfl⟩
    hJ'₀_proj
    (fun _ _ => collarOmega0_pos v₀ κ _)
    (fun _ _ => rfl)
    (fun w hw => pullback_stereoTransition4_jetDoubleNullMetric4_eq J₂₀ (hρ_ne w hw))
  have hv0_N := doubleNullCubicCollarJet4_at_v0 (hS true) (hw1 true) (hw2 true)
  have hv0_S := doubleNullCubicCollarJet4_at_v0 (hS false) (hw1 false) (hw2 false)
  refine ⟨fun w hw => ?_, fun w hw hw0 hw1_v => ?_⟩
  · obtain ⟨e1, e2, e3, e4, _⟩ := hinv w hw
    exact ⟨e1, e2, e3, e4⟩
  · have hsw_ann : stereoTransition4 w ∈ Ua := stereoTransition4_mem_cylH4_of_annulus hw
    have hsw_cyl : stereoTransition4 w ∈ cylH4 v_lo v_hi := hsw_ann.1
    have hsw0 : (stereoTransition4 w) 0 = 0 := by simp [stereoTransition4, hw0]
    have hsw1 : (stereoTransition4 w) 1 = v₀ := by simp [stereoTransition4, hw1_v]
    obtain ⟨_, _, _, _, eb12, eb13, ek22, ek23, ek33, eh22, eh23, _⟩ := hinv w hw
    obtain ⟨hw1_N, hw2_N⟩ := hv0_N.1 w hw.1 hw0 hw1_v
    obtain ⟨hw1_S, hw2_S⟩ := hv0_S.1 (stereoTransition4 w) hsw_cyl hsw0 hsw1
    obtain ⟨hh22_N, hh23_N, _⟩ := hv0_N.2 w hw.1 hw0
    obtain ⟨hh22_S, hh23_S, hh33_S⟩ := hv0_S.2 (stereoTransition4 w) hsw_cyl hsw0
    have his_w : collarInitSlice4 v₀ w = w := collarInitSlice4_eq_self hw0 hw1_v
    have his_sw : collarInitSlice4 v₀ (stereoTransition4 w) = stereoTransition4 w :=
      collarInitSlice4_eq_self hsw0 hsw1
    refine ⟨eb12, eb13, ek22, ek23, ek33, ?_, ?_, ?_, ?_⟩
    · change (J true).w1 w = (J false).w1 (stereoTransition4 w)
      rw [hw1_N, hw1_S, hw1_st w hw hw0 hw1_v]
    · rw [hh22_N, his_w, hw1_st w hw hw0 hw1_v]
      change J₁₀.h22 w + 2 * w1_init false (stereoTransition4 w) * J₁₀.k22 w =
        stereoPullSym22 (J false).h22 (J false).h23 (J false).h33 w
      rw [eh22, ek22]
      dsimp only [J'₀, stereoPullbackJetData4, stereoPullSym22]
      rw [hh22_S, hh23_S, hh33_S, his_sw]
      change (stereoJac22 w) ^ 2 * J₂₀.h22 (stereoTransition4 w) +
          2 * stereoJac22 w * stereoJac23 w * J₂₀.h23 (stereoTransition4 w) +
          (stereoJac23 w) ^ 2 * J₂₀.h33 (stereoTransition4 w) +
          2 * w1_init false (stereoTransition4 w) *
            ((stereoJac22 w) ^ 2 * J₂₀.k22 (stereoTransition4 w) +
             2 * stereoJac22 w * stereoJac23 w * J₂₀.k23 (stereoTransition4 w) +
             (stereoJac23 w) ^ 2 * J₂₀.k33 (stereoTransition4 w)) =
        (stereoJac22 w) ^ 2 *
            (J₂₀.h22 (stereoTransition4 w) +
              2 * w1_init false (stereoTransition4 w) * J₂₀.k22 (stereoTransition4 w)) +
          2 * stereoJac22 w * stereoJac23 w *
            (J₂₀.h23 (stereoTransition4 w) +
              2 * w1_init false (stereoTransition4 w) * J₂₀.k23 (stereoTransition4 w)) +
          (stereoJac23 w) ^ 2 *
            (J₂₀.h33 (stereoTransition4 w) +
              2 * w1_init false (stereoTransition4 w) * J₂₀.k33 (stereoTransition4 w))
      ring
    · rw [hh23_N, his_w, hw1_st w hw hw0 hw1_v]
      change J₁₀.h23 w + 2 * w1_init false (stereoTransition4 w) * J₁₀.k23 w =
        stereoPullSym23 (J false).h22 (J false).h23 (J false).h33 w
      rw [eh23, ek23]
      dsimp only [J'₀, stereoPullbackJetData4, stereoPullSym23]
      rw [hh22_S, hh23_S, hh33_S, his_sw]
      change stereoJac22 w * stereoJac23 w * J₂₀.h22 (stereoTransition4 w) +
          (stereoJac22 w * stereoJac33 w + (stereoJac23 w) ^ 2) *
            J₂₀.h23 (stereoTransition4 w) +
          stereoJac23 w * stereoJac33 w * J₂₀.h33 (stereoTransition4 w) +
          2 * w1_init false (stereoTransition4 w) *
            (stereoJac22 w * stereoJac23 w * J₂₀.k22 (stereoTransition4 w) +
             (stereoJac22 w * stereoJac33 w + (stereoJac23 w) ^ 2) *
               J₂₀.k23 (stereoTransition4 w) +
             stereoJac23 w * stereoJac33 w * J₂₀.k33 (stereoTransition4 w)) =
        stereoJac22 w * stereoJac23 w *
            (J₂₀.h22 (stereoTransition4 w) +
              2 * w1_init false (stereoTransition4 w) * J₂₀.k22 (stereoTransition4 w)) +
          (stereoJac22 w * stereoJac33 w + (stereoJac23 w) ^ 2) *
            (J₂₀.h23 (stereoTransition4 w) +
              2 * w1_init false (stereoTransition4 w) * J₂₀.k23 (stereoTransition4 w)) +
          stereoJac23 w * stereoJac33 w *
            (J₂₀.h33 (stereoTransition4 w) +
              2 * w1_init false (stereoTransition4 w) * J₂₀.k33 (stereoTransition4 w))
      ring
    · change (J true).w2 w = (J false).w2 (stereoTransition4 w)
      rw [hw2_N, hw2_S, hw2_st w hw hw0 hw1_v]

/-- **Two-Chart `MatchesMetricTwoJetAlong4` Assembly from `doubleNullCubicCollar_twoJet_match`**:
Combines North and South single-chart cubic collars into a global two-chart `C^k` spacetime metric
two-jet match `MatchesMetricTwoJetAlong4`. -/
theorem matchesMetricTwoJetAlong4_of_doubleNullCubicCollar {k : ℕ} (hk : 3 ≤ k)
    {v_lo v_hi v_lo' v_hi' v₀ δ κ : ℝ}
    (hδ : 0 < δ) (hlo : v_lo ≤ v₀ - δ) (hhi : v₀ + δ ≤ v_hi)
    (hlo' : v_lo' ≤ v₀ - δ) (hhi' : v₀ + δ ≤ v_hi')
    {U_K : Bool → Set Vec4} {g_K : Bool → Sym2Field4} {Φ₀ : Bool → Vec4 → Vec4}
    (hS : ∀ b : Bool, OutgoingNullSliceData4 v_lo v_hi v₀ κ (U_K b) (g_K b) (Φ₀ b))
    (hΦ₀_st : ∀ z : Vec4, z 0 = 0 → |z 1 - v₀| < δ →
      (1 / 4 : ℝ) < (z 2) ^ 2 + (z 3) ^ 2 → (z 2) ^ 2 + (z 3) ^ 2 < 4 →
      Φ₀ false (stereoTransition4 z) = stereoTransition4 (Φ₀ true z))
    {w1_init w2_init : Bool → Vec4 → ℝ}
    (hw1 : ∀ b : Bool,
      ContDiffOn ℝ (((k + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) (w1_init b) (cylH4 v_lo v_hi))
    (hw2 : ∀ b : Bool,
      ContDiffOn ℝ (((k + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (w2_init b) (cylH4 v_lo v_hi))
    {J_bridge : Bool → DoubleNullJetData4}
    (hJb_3 : ∀ b : Bool, JetDataContDiffOn4 3 v_lo' v_hi' (J_bridge b))
    (hΩb_pos : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', 0 < (J_bridge b).Ω₀ w)
    (hg22b_pos : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', 0 < (J_bridge b).g22 w)
    (hdetb_pos : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi',
      0 < (J_bridge b).g22 w * (J_bridge b).g33 w - ((J_bridge b).g23 w) ^ 2)
    (hproj_b : ∀ b : Bool, JetDataProjInvOn4 (cylH4 v_lo' v_hi') (J_bridge b))
    (hRic_b : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', w 0 = 0 →
      ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 (J_bridge b)) w μ ν = 0)
    (hdRic_b : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', w 0 = 0 →
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 (J_bridge b)) u 2 2) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 (J_bridge b)) u 2 3) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 (J_bridge b)) u 0 1) w = 0)
    (hstage0 : ∀ (b : Bool), ∀ w ∈ cylH4 (v₀ - δ) (v₀ + δ),
      let J_end := doubleNullCubicCollarJet4 (hS b) (hw1 b) (w2_init b)
      (J_bridge b).Ω₀ w = J_end.Ω₀ w ∧ (J_bridge b).g22 w = J_end.g22 w ∧
      (J_bridge b).g23 w = J_end.g23 w ∧ (J_bridge b).g33 w = J_end.g33 w)
    (hinit : ∀ (b : Bool), ∀ w ∈ cylH4 (v₀ - δ) (v₀ + δ), w 0 = 0 → w 1 = v₀ →
      let J_end := doubleNullCubicCollarJet4 (hS b) (hw1 b) (w2_init b)
      (J_bridge b).b12 w = J_end.b12 w ∧ (J_bridge b).b13 w = J_end.b13 w ∧
      (J_bridge b).k22 w = J_end.k22 w ∧ (J_bridge b).k23 w = J_end.k23 w ∧
      (J_bridge b).k33 w = J_end.k33 w ∧
      (J_bridge b).w1 w = J_end.w1 w ∧
      (J_bridge b).h22 w = J_end.h22 w ∧ (J_bridge b).h23 w = J_end.h23 w ∧
      (J_bridge b).w2 w = J_end.w2 w) :
    MatchesMetricTwoJetAlong4 k v₀ δ
      (fun b => jetDoubleNullMetric4 (J_bridge b))
      g_K
      (fun b => jetDoubleNullDomain4 v_lo' v_hi' (J_bridge b))
      U_K
      (fun b => doubleNullCubicCollarPhi4 (hS b) (hw1 b) (w2_init b)) := by
  have hmatch : ∀ b : Bool, _ := fun b =>
    doubleNullCubicCollar_twoJet_match hk hδ hlo hhi hlo' hhi' (hS b) (hw1 b) (hw2 b)
      (hJb_3 b) (hΩb_pos b) (hg22b_pos b) (hdetb_pos b) (hproj_b b)
      (hRic_b b) (hdRic_b b) (hstage0 b) (hinit b)
  refine
    { delta_pos := hδ
      collar_subset := fun b => by
        obtain ⟨⟨W, _, hcol_W, hW_U, _, _, _⟩, _, _⟩ := hmatch b
        exact hcol_W.trans hW_U
      open_nbhd_diffeo := fun b => (hmatch b).1
      transition_intertwine := fun z hz0 hzv hz14 hz4 => by
        have habs := abs_lt.mp hzv
        have hz_cyl : z ∈ cylH4 v_lo v_hi :=
          ⟨⟨by linarith, by linarith⟩, hz4⟩
        have hz_ann : z ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ) := ⟨hz_cyl, hz14⟩
        have hsz_cyl : stereoTransition4 z ∈ cylH4 v_lo v_hi :=
          (stereoTransition4_mem_cylH4_of_annulus hz_ann).1
        have hsz0 : (stereoTransition4 z) 0 = 0 := by simp [stereoTransition4, hz0]
        rw [(doubleNullCubicCollar_osculation_at (hS false) (hw1 false) (hw2 false) hsz_cyl hsz0).1,
          (doubleNullCubicCollar_osculation_at (hS true) (hw1 true) (hw2 true) hz_cyl hz0).1]
        exact hΦ₀_st z hz0 hzv hz14 hz4
      twoJet_eq := fun b => (hmatch b).2.2 }

/-! ### 3. Subextremal Kerr Event-Horizon Collar End (`v = v₃`, `0 < M_f`, `|a_f| < M_f`) -/

lemma isOpen_kerrPositiveRadiusDomain4 : IsOpen kerrPositiveRadiusDomain4 :=
  isOpen_lt continuous_const (coordCLM4 1).continuous

lemma convex_kerrPositiveRadiusDomain4 : Convex ℝ kerrPositiveRadiusDomain4 := by
  intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
  change 0 < c₁ * x 1 + c₂ * y 1
  have hx1 : 0 < x 1 := hx
  have hy1 : 0 < y 1 := hy
  rcases eq_or_lt_of_le hc₁ with rfl | hc₁_pos
  · rw [zero_add] at hsum; subst hsum; simp [hy1]
  · exact add_pos_of_pos_of_nonneg (mul_pos hc₁_pos hx1) (mul_nonneg hc₂ hy1.le)

/-- Universal angular positive-definiteness of `kerrIngoingPolarMetric4 isNorth M a z` on `{z 1 > 0}`
for all `M ≥ 0` and all `a ∈ ℝ` (covering flat Minkowski `M = a = 0`, Schwarzschild `a = 0`,
subextremal/extremal event horizons `r = r_+`, and exterior spheres `r > r_+`). -/
lemma kerrIngoingPolarMetric4_angular_pos (isNorth : Bool) {M : ℝ} (hM : 0 ≤ M) (a : ℝ)
    {z : Vec4} (hr : 0 < z 1) {V₂ V₃ : Vec4}
    (hV₂0 : V₂ 0 = 0) (hV₂1 : V₂ 1 = 0) (hV₃0 : V₃ 0 = 0) (hV₃1 : V₃ 1 = 0) :
    ((V₂ 2) ^ 2 + (V₂ 3) ^ 2 ≠ 0 →
      0 < bilinForm4 (kerrIngoingPolarMetric4 isNorth M a z) V₂ V₂) ∧
    (V₂ 2 * V₃ 3 - V₂ 3 * V₃ 2 ≠ 0 →
      0 < bilinForm4 (kerrIngoingPolarMetric4 isNorth M a z) V₂ V₂ *
            bilinForm4 (kerrIngoingPolarMetric4 isNorth M a z) V₃ V₃ -
          (bilinForm4 (kerrIngoingPolarMetric4 isNorth M a z) V₂ V₃) ^ 2) := by
  let r := z 1
  let X := z 2
  let Y := z 3
  let ρ2 := X ^ 2 + Y ^ 2
  let p := 1 + ρ2
  let y := stereoY isNorth X Y
  let D := kerrIngoingPolarData4 M a
  let Q := if isNorth then D.Qpos r y else D.Qneg r y
  have hp_pos : 0 < p := one_add_sq_add_sq_pos X Y
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hSig_pos : 0 < kerrSigma a r y := by
    unfold kerrSigma; nlinarith [sq_pos_of_pos hr, sq_nonneg (a * y)]
  have hy_le : |y| ≤ 1 := abs_stereoY_le_one isNorth X Y
  have h1my2 : 0 ≤ 1 - y ^ 2 := by
    have hsq : y ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by rwa [abs_one])
    linarith
  have hH22_pos : 0 < D.H22 r y := hSig_pos
  have hH33_pos : 0 < D.H33 r y := by
    dsimp [D, kerrIngoingPolarData4]
    have hnum_id : (r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a r * (1 - y ^ 2) =
        (r ^ 2 + a ^ 2) * kerrSigma a r y + 2 * M * r * a ^ 2 * (1 - y ^ 2) := by
      unfold kerrDelta kerrSigma; ring
    rw [hnum_id]
    have hra : 0 < r ^ 2 + a ^ 2 := by nlinarith [sq_pos_of_pos hr, sq_nonneg a]
    have hterm2 : 0 ≤ 2 * M * r * a ^ 2 * (1 - y ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) hr.le) (sq_nonneg a)) h1my2
    exact div_pos (add_pos_of_pos_of_nonneg (mul_pos hra hSig_pos) hterm2) hSig_pos
  have hQ_rel : (2 * ρ2 / p) * Q = D.H22 r y - D.H33 r y := by
    have h1 : 1 - poleSign isNorth * y = 2 * ρ2 / p :=
      one_sub_poleSign_mul_stereoY isNorth X Y
    cases isNorth
    · have hp_s : 1 + y = 2 * ρ2 / p := by simpa [poleSign] using h1
      dsimp [Q]; rw [← hp_s]; exact (D.hQneg r y).symm
    · have hp_n : 1 - y = 2 * ρ2 / p := by simpa [poleSign] using h1
      dsimp [Q]; rw [← hp_n]; exact (D.hQpos r y).symm
  let g_K : Matrix (Fin 4) (Fin 4) ℝ := kerrIngoingPolarMetric4 isNorth M a z
  have hg22 : g_K 2 2 = (4 / p ^ 2) * (D.H33 r y + (2 * X ^ 2 / p) * Q) := by
    simp only [g_K, kerrIngoingPolarMetric4, stereoSym2OfPolarData4, D, r, X, Y, p, ρ2, y, Q,
      Matrix.of_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hF02 : D.F02 r y = 0 := rfl
    have hH23 : D.H23 r y = 0 := rfl
    rw [hH23]; ring
  have hg23 : g_K 2 3 = (4 / p ^ 2) * ((2 * X * Y / p) * Q) := by
    simp only [g_K, kerrIngoingPolarMetric4, stereoSym2OfPolarData4, D, r, X, Y, p, ρ2, y, Q,
      Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    have hH23 : D.H23 r y = 0 := rfl
    rw [hH23]; field_simp [hp_ne]; ring
  have hg33 : g_K 3 3 = (4 / p ^ 2) * (D.H33 r y + (2 * Y ^ 2 / p) * Q) := by
    simp only [g_K, kerrIngoingPolarMetric4, stereoSym2OfPolarData4, D, r, X, Y, p, ρ2, y, Q,
      Matrix.of_apply, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hH23 : D.H23 r y = 0 := rfl
    rw [hH23]; ring
  have hg32 : g_K 3 2 = g_K 2 3 := by
    simp only [g_K, kerrIngoingPolarMetric4, stereoSym2OfPolarData4,
      Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
  have hbilin : ∀ U V : Vec4, U 0 = 0 → U 1 = 0 → V 0 = 0 → V 1 = 0 →
      bilinForm4 g_K U V =
        g_K 2 2 * U 2 * V 2 + g_K 2 3 * (U 2 * V 3 + U 3 * V 2) + g_K 3 3 * U 3 * V 3 := by
    intro U V hU0 hU1 hV0 hV1
    dsimp only [bilinForm4]
    simp only [Fin.sum_univ_four, hU0, hU1, hV0, hV1, hg32]
    ring
  have hdet2 : g_K 2 2 * g_K 3 3 - (g_K 2 3) ^ 2 =
      (16 / p ^ 4) * D.H33 r y * D.H22 r y := by
    rw [hg22, hg23, hg33]
    have hsum_Q : D.H33 r y + (2 * (X ^ 2 + Y ^ 2) / p) * Q = D.H22 r y := by
      dsimp [ρ2] at hQ_rel; linarith
    calc (4 / p ^ 2) * (D.H33 r y + 2 * X ^ 2 / p * Q) *
            ((4 / p ^ 2) * (D.H33 r y + 2 * Y ^ 2 / p * Q)) -
            ((4 / p ^ 2) * (2 * X * Y / p * Q)) ^ 2
        = (16 / p ^ 4) * D.H33 r y * (D.H33 r y + (2 * (X ^ 2 + Y ^ 2) / p) * Q) := by ring
      _ = (16 / p ^ 4) * D.H33 r y * D.H22 r y := by rw [hsum_Q]
  refine ⟨fun hV₂_ne => ?_, fun hdetV_ne => ?_⟩
  · have hV₂_pos : 0 < (V₂ 2) ^ 2 + (V₂ 3) ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hV₂_ne)
    rw [hbilin V₂ V₂ hV₂0 hV₂1 hV₂0 hV₂1, hg22, hg23, hg33]
    have hquad_id :
        (4 / p ^ 2) * (D.H33 r y + 2 * X ^ 2 / p * Q) * V₂ 2 * V₂ 2 +
          (4 / p ^ 2) * (2 * X * Y / p * Q) * (V₂ 2 * V₂ 3 + V₂ 3 * V₂ 2) +
          (4 / p ^ 2) * (D.H33 r y + 2 * Y ^ 2 / p * Q) * V₂ 3 * V₂ 3 =
        (4 / p ^ 2) *
          (D.H33 r y * ((V₂ 2) ^ 2 + (V₂ 3) ^ 2) +
            (2 / p) * Q * (V₂ 2 * X + V₂ 3 * Y) ^ 2) := by ring
    rw [hquad_id]
    refine mul_pos (div_pos (by norm_num) (pow_pos hp_pos 2)) ?_
    by_cases hQ_nonneg : 0 ≤ Q
    · have h1 : 0 ≤ (2 / p) * Q * (V₂ 2 * X + V₂ 3 * Y) ^ 2 :=
        mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hp_pos.le) hQ_nonneg) (sq_nonneg _)
      exact add_pos_of_pos_of_nonneg (mul_pos hH33_pos hV₂_pos) h1
    · have hQ_neg : Q < 0 := not_le.mp hQ_nonneg
      have hlag : (V₂ 2 * X + V₂ 3 * Y) ^ 2 ≤ ((V₂ 2) ^ 2 + (V₂ 3) ^ 2) * ρ2 := by
        have hdiff : ((V₂ 2) ^ 2 + (V₂ 3) ^ 2) * ρ2 - (V₂ 2 * X + V₂ 3 * Y) ^ 2 =
            (V₂ 2 * Y - V₂ 3 * X) ^ 2 := by dsimp [ρ2]; ring
        linarith [sq_nonneg (V₂ 2 * Y - V₂ 3 * X)]
      have h2Q_neg : (2 / p) * Q ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by norm_num) hp_pos.le) hQ_neg.le
      have hmul_le : (2 / p) * Q * (((V₂ 2) ^ 2 + (V₂ 3) ^ 2) * ρ2) ≤
          (2 / p) * Q * (V₂ 2 * X + V₂ 3 * Y) ^ 2 :=
        mul_le_mul_of_nonpos_left hlag h2Q_neg
      have hrew : (2 / p) * Q * (((V₂ 2) ^ 2 + (V₂ 3) ^ 2) * ρ2) =
          (D.H22 r y - D.H33 r y) * ((V₂ 2) ^ 2 + (V₂ 3) ^ 2) := by
        have h1 : (2 / p) * Q * (((V₂ 2) ^ 2 + (V₂ 3) ^ 2) * ρ2) =
            ((2 * ρ2 / p) * Q) * ((V₂ 2) ^ 2 + (V₂ 3) ^ 2) := by
          field_simp [hp_ne]
        rw [h1, hQ_rel]
      rw [hrew] at hmul_le
      linarith [mul_pos hH22_pos hV₂_pos]
  · have hb22 := hbilin V₂ V₂ hV₂0 hV₂1 hV₂0 hV₂1
    have hb33 := hbilin V₃ V₃ hV₃0 hV₃1 hV₃0 hV₃1
    have hb23 := hbilin V₂ V₃ hV₂0 hV₂1 hV₃0 hV₃1
    dsimp only [g_K] at hb22 hb33 hb23 hdet2 ⊢
    rw [hb22, hb33, hb23]
    have hdet_fac :
        (kerrIngoingPolarMetric4 isNorth M a z 2 2 * V₂ 2 * V₂ 2 +
            kerrIngoingPolarMetric4 isNorth M a z 2 3 * (V₂ 2 * V₂ 3 + V₂ 3 * V₂ 2) +
            kerrIngoingPolarMetric4 isNorth M a z 3 3 * V₂ 3 * V₂ 3) *
          (kerrIngoingPolarMetric4 isNorth M a z 2 2 * V₃ 2 * V₃ 2 +
            kerrIngoingPolarMetric4 isNorth M a z 2 3 * (V₃ 2 * V₃ 3 + V₃ 3 * V₃ 2) +
            kerrIngoingPolarMetric4 isNorth M a z 3 3 * V₃ 3 * V₃ 3) -
        (kerrIngoingPolarMetric4 isNorth M a z 2 2 * V₂ 2 * V₃ 2 +
            kerrIngoingPolarMetric4 isNorth M a z 2 3 * (V₂ 2 * V₃ 3 + V₂ 3 * V₃ 2) +
            kerrIngoingPolarMetric4 isNorth M a z 3 3 * V₂ 3 * V₃ 3) ^ 2 =
        (V₂ 2 * V₃ 3 - V₂ 3 * V₃ 2) ^ 2 *
          (kerrIngoingPolarMetric4 isNorth M a z 2 2 * kerrIngoingPolarMetric4 isNorth M a z 3 3 -
            (kerrIngoingPolarMetric4 isNorth M a z 2 3) ^ 2) := by ring
    rw [hdet_fac, hdet2]
    exact mul_pos (sq_pos_of_ne_zero hdetV_ne)
      (mul_pos (mul_pos (div_pos (by norm_num) (pow_pos hp_pos 4)) hH33_pos) hH22_pos)

/-- Co-rotating horizon slice embedding `Φ₀(u, v, X, Y) = (v, r_+(M_f, a_f), X cos θ - Y sin θ, X sin θ + Y cos θ)`
with `θ = Ω_ℋ(M_f, a_f) (v - v₃)` (identical in North and South stereographic charts!). -/
def horizonSlicePhi0 (M_f a_f v₃ : ℝ) (w : Vec4) : Vec4 :=
  let θ := kerrHorizonAngularVelocity M_f a_f * (w 1 - v₃)
  mkVec4 (w 1) (kerrOuterHorizonRadius M_f a_f)
    (w 2 * Real.cos θ - w 3 * Real.sin θ)
    (w 2 * Real.sin θ + w 3 * Real.cos θ)

@[simp] lemma horizonSlicePhi0_projH4 (M_f a_f v₃ : ℝ) (w : Vec4) :
    horizonSlicePhi0 M_f a_f v₃ (projH4 w) = horizonSlicePhi0 M_f a_f v₃ w := by
  ext i; fin_cases i <;> simp [horizonSlicePhi0]

lemma contDiff_horizonSlicePhi0 {n : WithTop ℕ∞} (M_f a_f v₃ : ℝ) :
    ContDiff ℝ n (horizonSlicePhi0 M_f a_f v₃) := by
  let θ : Vec4 → ℝ := fun w => kerrHorizonAngularVelocity M_f a_f * (w 1 - v₃)
  have hθ : ContDiff ℝ n θ :=
    contDiff_const.mul ((coordCLM4 1).contDiff.sub contDiff_const)
  have hc0 : ContDiff ℝ n (fun w : Vec4 => w 1) := (coordCLM4 1).contDiff
  have hc1 : ContDiff ℝ n (fun _ : Vec4 => kerrOuterHorizonRadius M_f a_f) := contDiff_const
  have hc2 : ContDiff ℝ n (fun w : Vec4 => w 2 * Real.cos (θ w) - w 3 * Real.sin (θ w)) :=
    ((coordCLM4 2).contDiff.mul (Real.contDiff_cos.comp hθ)).sub
      ((coordCLM4 3).contDiff.mul (Real.contDiff_sin.comp hθ))
  have hc3 : ContDiff ℝ n (fun w : Vec4 => w 2 * Real.sin (θ w) + w 3 * Real.cos (θ w)) :=
    ((coordCLM4 2).contDiff.mul (Real.contDiff_sin.comp hθ)).add
      ((coordCLM4 3).contDiff.mul (Real.contDiff_cos.comp hθ))
  have hfn : horizonSlicePhi0 M_f a_f v₃ = fun w =>
      (w 1) • basisVec4 0 +
        (kerrOuterHorizonRadius M_f a_f) • basisVec4 1 +
        (w 2 * Real.cos (θ w) - w 3 * Real.sin (θ w)) • basisVec4 2 +
        (w 2 * Real.sin (θ w) + w 3 * Real.cos (θ w)) • basisVec4 3 := by
    ext w i; fin_cases i <;> simp [horizonSlicePhi0, θ, basisVec4_apply]
  rw [hfn]
  exact (((hc0.smul contDiff_const).add (hc1.smul contDiff_const)).add
    (hc2.smul contDiff_const)).add (hc3.smul contDiff_const)

lemma horizonSlicePhi0_sq_sum (M_f a_f v₃ : ℝ) (w : Vec4) :
    (horizonSlicePhi0 M_f a_f v₃ w 2) ^ 2 + (horizonSlicePhi0 M_f a_f v₃ w 3) ^ 2 =
      (w 2) ^ 2 + (w 3) ^ 2 := by
  let θ := kerrHorizonAngularVelocity M_f a_f * (w 1 - v₃)
  dsimp [horizonSlicePhi0]
  linear_combination ((w 2) ^ 2 + (w 3) ^ 2) * Real.cos_sq_add_sin_sq θ

lemma horizonSlicePhi0_halfTurnPolar4 (M_f a_f v₃ : ℝ) (w : Vec4) :
    halfTurnPolar4 (horizonSlicePhi0 M_f a_f v₃ w) =
      horizonSlicePhi0 M_f a_f v₃ (halfTurnPolar4 w) := by
  ext i; fin_cases i <;> simp [horizonSlicePhi0, halfTurnPolar4] <;> ring

lemma horizonSlicePhi0_stereoTransition4 (M_f a_f v₃ : ℝ) {w : Vec4}
    (hw : (w 2) ^ 2 + (w 3) ^ 2 ≠ 0) :
    stereoTransition4 (horizonSlicePhi0 M_f a_f v₃ w) =
      horizonSlicePhi0 M_f a_f v₃ (stereoTransition4 w) := by
  have hΦ_sq : (horizonSlicePhi0 M_f a_f v₃ w 2) ^ 2 +
      (horizonSlicePhi0 M_f a_f v₃ w 3) ^ 2 = (w 2) ^ 2 + (w 3) ^ 2 :=
    horizonSlicePhi0_sq_sum M_f a_f v₃ w
  ext i; fin_cases i
  · simp [stereoTransition4, horizonSlicePhi0]
  · simp [stereoTransition4, horizonSlicePhi0]
  · simp only [stereoTransition4, hΦ_sq]
    dsimp [horizonSlicePhi0]
    field_simp [hw]
  · simp only [stereoTransition4, hΦ_sq]
    dsimp [horizonSlicePhi0]
    field_simp [hw]

lemma sliceTangentVec4_horizonSlicePhi0 (M_f a_f v₃ : ℝ) (w : Vec4) :
    let p := projH4 w
    let θ := kerrHorizonAngularVelocity M_f a_f * (w 1 - v₃)
    sliceTangentVec4 (horizonSlicePhi0 M_f a_f v₃) 1 w =
      horizonKillingPolarVec4 M_f a_f (horizonSlicePhi0 M_f a_f v₃ p) ∧
    sliceTangentVec4 (horizonSlicePhi0 M_f a_f v₃) 2 w =
      mkVec4 0 0 (Real.cos θ) (Real.sin θ) ∧
    sliceTangentVec4 (horizonSlicePhi0 M_f a_f v₃) 3 w =
      mkVec4 0 0 (-Real.sin θ) (Real.cos θ) := by
  intro p θ
  let Ω := kerrHorizonAngularVelocity M_f a_f
  have hp1 : p 1 = w 1 := by simp [p]
  have hd_Φ : ∀ α : Fin 4, DifferentiableAt ℝ (fun u => horizonSlicePhi0 M_f a_f v₃ u α) p :=
    fun α => (((coordCLM4 α).contDiff.comp (contDiff_horizonSlicePhi0 M_f a_f v₃)).differentiable
      one_ne_zero p)
  refine ⟨?_, ?_, ?_⟩
  · ext α; fin_cases α
    · change pderiv4 1 (fun u : Vec4 => u 1) p = 1
      simpa using pderiv4_coord 1 1 p
    · change pderiv4 1 (fun _ : Vec4 => kerrOuterHorizonRadius M_f a_f) p = 0
      exact pderiv4_const 1 _ p
    · change pderiv4 1 (fun u => horizonSlicePhi0 M_f a_f v₃ u 2) p =
        horizonKillingPolarVec4 M_f a_f (horizonSlicePhi0 M_f a_f v₃ p) 2
      refine pderiv4_eq_of_hasDerivAt (hd_Φ 2) ?_
      have hline : (fun t : ℝ => horizonSlicePhi0 M_f a_f v₃ (p + t • basisVec4 1) 2) =
          fun t : ℝ => p 2 * Real.cos (Ω * (p 1 - v₃ + id t)) -
            p 3 * Real.sin (Ω * (p 1 - v₃ + id t)) := by
        ext t; simp [horizonSlicePhi0, Ω, id, basisVec4_apply]; ring_nf
      rw [hline]
      have harg : HasDerivAt (fun t : ℝ => Ω * (p 1 - v₃ + id t)) Ω 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_add (p 1 - v₃)).const_mul Ω).congr_deriv (by ring)
      have hc := ((harg.cos.const_mul (p 2)).sub (harg.sin.const_mul (p 3)))
      exact hc.congr_deriv (by
        dsimp [horizonKillingPolarVec4, horizonSlicePhi0, Ω, id]
        rw [add_zero]; ring)
    · change pderiv4 1 (fun u => horizonSlicePhi0 M_f a_f v₃ u 3) p =
        horizonKillingPolarVec4 M_f a_f (horizonSlicePhi0 M_f a_f v₃ p) 3
      refine pderiv4_eq_of_hasDerivAt (hd_Φ 3) ?_
      have hline : (fun t : ℝ => horizonSlicePhi0 M_f a_f v₃ (p + t • basisVec4 1) 3) =
          fun t : ℝ => p 2 * Real.sin (Ω * (p 1 - v₃ + id t)) +
            p 3 * Real.cos (Ω * (p 1 - v₃ + id t)) := by
        ext t; simp [horizonSlicePhi0, Ω, id, basisVec4_apply]; ring_nf
      rw [hline]
      have harg : HasDerivAt (fun t : ℝ => Ω * (p 1 - v₃ + id t)) Ω 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_add (p 1 - v₃)).const_mul Ω).congr_deriv (by ring)
      have hc := ((harg.sin.const_mul (p 2)).add (harg.cos.const_mul (p 3)))
      exact hc.congr_deriv (by
        dsimp [horizonKillingPolarVec4, horizonSlicePhi0, Ω, id]
        rw [add_zero]; ring)
  · ext α; fin_cases α
    · change pderiv4 2 (fun u : Vec4 => u 1) p = 0
      simpa using pderiv4_coord 2 1 p
    · change pderiv4 2 (fun _ : Vec4 => kerrOuterHorizonRadius M_f a_f) p = 0
      exact pderiv4_const 2 _ p
    · change pderiv4 2 (fun u => horizonSlicePhi0 M_f a_f v₃ u 2) p = Real.cos θ
      refine pderiv4_eq_of_hasDerivAt (hd_Φ 2) ?_
      have hline : (fun t : ℝ => horizonSlicePhi0 M_f a_f v₃ (p + t • basisVec4 2) 2) =
          fun t : ℝ => (p 2 + id t) * Real.cos θ - p 3 * Real.sin θ := by
        ext t; dsimp [horizonSlicePhi0, θ, id]
        simp [basisVec4_apply, hp1]
      rw [hline]
      exact (((((hasDerivAt_id (0 : ℝ)).const_add (p 2)).mul_const (Real.cos θ)).sub_const
        (p 3 * Real.sin θ))).congr_deriv (by simp)
    · change pderiv4 2 (fun u => horizonSlicePhi0 M_f a_f v₃ u 3) p = Real.sin θ
      refine pderiv4_eq_of_hasDerivAt (hd_Φ 3) ?_
      have hline : (fun t : ℝ => horizonSlicePhi0 M_f a_f v₃ (p + t • basisVec4 2) 3) =
          fun t : ℝ => (p 2 + id t) * Real.sin θ + p 3 * Real.cos θ := by
        ext t; dsimp [horizonSlicePhi0, θ, id]
        simp [basisVec4_apply, hp1]
      rw [hline]
      exact (((((hasDerivAt_id (0 : ℝ)).const_add (p 2)).mul_const (Real.sin θ)).add_const
        (p 3 * Real.cos θ))).congr_deriv (by simp)
  · ext α; fin_cases α
    · change pderiv4 3 (fun u : Vec4 => u 1) p = 0
      simpa using pderiv4_coord 3 1 p
    · change pderiv4 3 (fun _ : Vec4 => kerrOuterHorizonRadius M_f a_f) p = 0
      exact pderiv4_const 3 _ p
    · change pderiv4 3 (fun u => horizonSlicePhi0 M_f a_f v₃ u 2) p = -Real.sin θ
      refine pderiv4_eq_of_hasDerivAt (hd_Φ 2) ?_
      have hline : (fun t : ℝ => horizonSlicePhi0 M_f a_f v₃ (p + t • basisVec4 3) 2) =
          fun t : ℝ => p 2 * Real.cos θ - (p 3 + id t) * Real.sin θ := by
        ext t; dsimp [horizonSlicePhi0, θ, id]
        simp [basisVec4_apply, hp1]
      rw [hline]
      exact ((hasDerivAt_const (0 : ℝ) (p 2 * Real.cos θ)).sub
        (((hasDerivAt_id (0 : ℝ)).const_add (p 3)).mul_const (Real.sin θ))).congr_deriv (by simp)
    · change pderiv4 3 (fun u => horizonSlicePhi0 M_f a_f v₃ u 3) p = Real.cos θ
      refine pderiv4_eq_of_hasDerivAt (hd_Φ 3) ?_
      have hline : (fun t : ℝ => horizonSlicePhi0 M_f a_f v₃ (p + t • basisVec4 3) 3) =
          fun t : ℝ => p 2 * Real.sin θ + (p 3 + id t) * Real.cos θ := by
        ext t; dsimp [horizonSlicePhi0, θ, id]
        simp [basisVec4_apply, hp1]
      rw [hline]
      exact ((hasDerivAt_const (0 : ℝ) (p 2 * Real.sin θ)).add
        (((hasDerivAt_id (0 : ℝ)).const_add (p 3)).mul_const (Real.cos θ))).congr_deriv (by simp)

/-- On `{r = r_+(M, a)}` (`0 < M`, `|a| ≤ M`), the lowered horizon Killing covector
`g_K(z) *ᵥ ξ_ℋ(z)` is purely radial: `(0, Σ(a, r_+, y) / (2 M r_+), 0, 0)`. -/
lemma kerrHorizonKilling_covector_on_horizon (isNorth : Bool) {M a : ℝ}
    (hM : 0 < M) (ha : |a| ≤ M) (v X Y : ℝ) (α : Fin 4) :
    let rPlus := kerrOuterHorizonRadius M a
    let z := mkVec4 v rPlus X Y
    let y := stereoY isNorth X Y
    (∑ β : Fin 4,
      kerrIngoingPolarMetric4 isNorth M a z α β * horizonKillingPolarVec4 M a z β) =
      if α = 1 then kerrSigma a rPlus y / (2 * M * rPlus) else 0 := by
  intro rPlus z y
  have hrP_pos : 0 < rPlus := kerrOuterHorizonRadius_pos hM
  have hrP_ne : rPlus ≠ 0 := hrP_pos.ne'
  have hM_ne : M ≠ 0 := hM.ne'
  have hDelta : kerrDelta M a rPlus = 0 := kerrDelta_outerHorizonRadius ha
  have hr2_add_a2 : rPlus ^ 2 + a ^ 2 = 2 * M * rPlus := by
    unfold kerrDelta at hDelta; linarith
  have hSig_pos : 0 < kerrSigma a rPlus y := by
    unfold kerrSigma; nlinarith [sq_pos_of_pos hrP_pos, sq_nonneg (a * y)]
  have hSig_ne : kerrSigma a rPlus y ≠ 0 := hSig_pos.ne'
  have hp_ne : 1 + (X ^ 2 + Y ^ 2) ≠ 0 := one_add_sq_add_sq_ne_zero X Y
  have hs_eq : 1 - y ^ 2 = 4 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 2 :=
    one_sub_stereoY_sq isNorth X Y
  have hy2_eq : y ^ 2 = 1 - 4 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 2 := by
    linarith [hs_eq]
  have hSig_eq : kerrSigma a rPlus y =
      2 * M * rPlus - 4 * a ^ 2 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 2 := by
    unfold kerrSigma; rw [hy2_eq]; linear_combination hr2_add_a2
  fin_cases α
  · -- `α = 0`:
    dsimp [z, y, kerrIngoingPolarMetric4, stereoSym2OfPolarData4, kerrIngoingPolarData4,
      horizonKillingPolarVec4, kerrHorizonAngularVelocity]
    simp only [Fin.sum_univ_four, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      mkVec4_one, mkVec4_two, mkVec4_three]
    change -(1 - 2 * M * rPlus / kerrSigma a rPlus y) * 1 + 1 * 0 +
      (-4 * poleSign isNorth * X * 0 - 4 * Y * (-2 * M * a * rPlus / kerrSigma a rPlus y)) /
        (1 + (X ^ 2 + Y ^ 2)) ^ 2 * (-(a / (2 * M * rPlus)) * Y) +
      (-4 * poleSign isNorth * Y * 0 + 4 * X * (-2 * M * a * rPlus / kerrSigma a rPlus y)) /
        (1 + (X ^ 2 + Y ^ 2)) ^ 2 * (a / (2 * M * rPlus) * X) = 0
    apply sub_eq_zero.mp
    field_simp [hSig_ne, hp_ne, hM_ne, hrP_ne]
    rw [hSig_eq]
    field_simp [hp_ne]; ring
  · -- `α = 1`:
    dsimp [z, y, kerrIngoingPolarMetric4, stereoSym2OfPolarData4, kerrIngoingPolarData4,
      horizonKillingPolarVec4, kerrHorizonAngularVelocity]
    simp only [Fin.sum_univ_four, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      mkVec4_one, mkVec4_two, mkVec4_three]
    change 1 * 1 + 0 * 0 +
      (-4 * Y * (-a) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) * (-(a / (2 * M * rPlus)) * Y) +
      (4 * X * (-a) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) * (a / (2 * M * rPlus) * X) =
      kerrSigma a rPlus y / (2 * M * rPlus)
    rw [hSig_eq]
    field_simp [hp_ne, hM_ne, hrP_ne]; ring
  · -- `α = 2`:
    dsimp [z, y, kerrIngoingPolarMetric4, stereoSym2OfPolarData4, kerrIngoingPolarData4,
      horizonKillingPolarVec4, kerrHorizonAngularVelocity]
    simp only [Fin.sum_univ_four, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      mkVec4_one, mkVec4_two, mkVec4_three]
    set Q := if isNorth = true then
        -((1 + y) * a ^ 2 * (kerrSigma a rPlus y + 2 * M * rPlus)) / kerrSigma a rPlus y
      else
        -((1 - y) * a ^ 2 * (kerrSigma a rPlus y + 2 * M * rPlus)) / kerrSigma a rPlus y
    change (-4 * poleSign isNorth * X * 0 - 4 * Y * (-2 * M * a * rPlus / kerrSigma a rPlus y)) /
        (1 + (X ^ 2 + Y ^ 2)) ^ 2 * 1 +
      (-4 * Y * (-a) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) * 0 +
      (4 / (1 + (X ^ 2 + Y ^ 2)) ^ 2 *
          (((rPlus ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a rPlus * (1 - y ^ 2)) /
              kerrSigma a rPlus y +
            2 * X ^ 2 / (1 + (X ^ 2 + Y ^ 2)) * Q) +
        32 * poleSign isNorth * X * Y / (1 + (X ^ 2 + Y ^ 2)) ^ 4 * 0) *
        (-(a / (2 * M * rPlus)) * Y) +
      (8 * X * Y / (1 + (X ^ 2 + Y ^ 2)) ^ 3 * Q -
        16 * poleSign isNorth * (X ^ 2 - Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 4 * 0) *
        (a / (2 * M * rPlus) * X) = 0
    rw [hDelta, hr2_add_a2]
    field_simp [hSig_ne, hp_ne, hM_ne, hrP_ne]; ring
  · -- `α = 3`:
    dsimp [z, y, kerrIngoingPolarMetric4, stereoSym2OfPolarData4, kerrIngoingPolarData4,
      horizonKillingPolarVec4, kerrHorizonAngularVelocity]
    simp only [Fin.sum_univ_four, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      mkVec4_one, mkVec4_two, mkVec4_three]
    set Q := if isNorth = true then
        -((1 + y) * a ^ 2 * (kerrSigma a rPlus y + 2 * M * rPlus)) / kerrSigma a rPlus y
      else
        -((1 - y) * a ^ 2 * (kerrSigma a rPlus y + 2 * M * rPlus)) / kerrSigma a rPlus y
    change (-4 * poleSign isNorth * Y * 0 + 4 * X * (-2 * M * a * rPlus / kerrSigma a rPlus y)) /
        (1 + (X ^ 2 + Y ^ 2)) ^ 2 * 1 +
      (4 * X * (-a) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) * 0 +
      (8 * X * Y / (1 + (X ^ 2 + Y ^ 2)) ^ 3 * Q -
        16 * poleSign isNorth * (X ^ 2 - Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 4 * 0) *
        (-(a / (2 * M * rPlus)) * Y) +
      (4 / (1 + (X ^ 2 + Y ^ 2)) ^ 2 *
          (((rPlus ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a rPlus * (1 - y ^ 2)) /
              kerrSigma a rPlus y +
            2 * Y ^ 2 / (1 + (X ^ 2 + Y ^ 2)) * Q) -
        32 * poleSign isNorth * X * Y / (1 + (X ^ 2 + Y ^ 2)) ^ 4 * 0) *
        (a / (2 * M * rPlus) * X) = 0
    rw [hDelta, hr2_add_a2]
    field_simp [hSig_ne, hp_ne, hM_ne, hrP_ne]; ring

/-- Finite-time horizon symmetry flow `R_t(v, r, X, Y) = (v + t, r, X cos(Ω t) - Y sin(Ω t), X sin(Ω t) + Y cos(Ω t))`. -/
private def horizonFlow4 (Ω t : ℝ) (z : Vec4) : Vec4 :=
  mkVec4 (z 0 + t) (z 1)
    (z 2 * Real.cos (Ω * t) - z 3 * Real.sin (Ω * t))
    (z 2 * Real.sin (Ω * t) + z 3 * Real.cos (Ω * t))

private lemma pullback_horizonFlow4_kerrIngoingPolarMetric4
    (isNorth : Bool) (M a Ω t : ℝ) (z : Vec4) :
    pullbackSym2_4 (horizonFlow4 Ω t) (kerrIngoingPolarMetric4 isNorth M a) z =
      kerrIngoingPolarMetric4 isNorth M a z := by
  set c := Real.cos (Ω * t) with hc_def
  set s := Real.sin (Ω * t) with hs_def
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (Ω * t)
  have hJ : jacobianMat4 (horizonFlow4 Ω t) z =
      !![1, 0, 0,  0;
         0, 1, 0,  0;
         0, 0, c, -s;
         0, 0, s,  c] := by
    have hlin2 : ∀ d : Fin 4,
        pderiv4 d (fun w : Vec4 => w 2 * c - w 3 * s) z =
          pderiv4 d (fun w => w 2) z * c - pderiv4 d (fun w => w 3) z * s := fun d => by
      rw [pderiv4_sub ((differentiableAt_coord4 2 z).mul_const c)
          ((differentiableAt_coord4 3 z).mul_const s) d,
        pderiv4_mul (differentiableAt_coord4 2 z) (differentiableAt_const c) d,
        pderiv4_mul (differentiableAt_coord4 3 z) (differentiableAt_const s) d,
        pderiv4_const, pderiv4_const]; ring
    have hlin3 : ∀ d : Fin 4,
        pderiv4 d (fun w : Vec4 => w 2 * s + w 3 * c) z =
          pderiv4 d (fun w => w 2) z * s + pderiv4 d (fun w => w 3) z * c := fun d => by
      rw [pderiv4_add ((differentiableAt_coord4 2 z).mul_const s)
          ((differentiableAt_coord4 3 z).mul_const c) d,
        pderiv4_mul (differentiableAt_coord4 2 z) (differentiableAt_const s) d,
        pderiv4_mul (differentiableAt_coord4 3 z) (differentiableAt_const c) d,
        pderiv4_const, pderiv4_const]; ring
    have hlin0 : ∀ d : Fin 4, pderiv4 d (fun w : Vec4 => w 0 + t) z = pderiv4 d (fun w => w 0) z :=
      fun d => by
        rw [pderiv4_add (differentiableAt_coord4 0 z) (differentiableAt_const t) d, pderiv4_const]
        ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [jacobianMat4, horizonFlow4, ← hc_def, ← hs_def, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three] <;>
      (try rw [hlin0]) <;> (try rw [hlin2]) <;> (try rw [hlin3]) <;>
      simp [pderiv4_coord]
  set w := horizonFlow4 Ω t z
  have hw1 : w 1 = z 1 := by simp [w, horizonFlow4]
  have hw2 : w 2 = z 2 * c - z 3 * s := by simp [w, horizonFlow4, ← hc_def, ← hs_def]
  have hw3 : w 3 = z 2 * s + z 3 * c := by simp [w, horizonFlow4, ← hc_def, ← hs_def]
  have hρ_eq : (w 2) ^ 2 + (w 3) ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by
    rw [hw2, hw3]; linear_combination ((z 2) ^ 2 + (z 3) ^ 2) * hcs
  have hy_eq : stereoY isNorth (w 2) (w 3) = stereoY isNorth (z 2) (z 3) := by
    unfold stereoY; rw [hρ_eq]
  set D := kerrIngoingPolarData4 M a with hD_def
  have hF02 : D.F02 (z 1) (stereoY isNorth (z 2) (z 3)) = 0 := rfl
  have hH23 : D.H23 (z 1) (stereoY isNorth (z 2) (z 3)) = 0 := rfl
  have hp_ne : 1 + ((z 2) ^ 2 + (z 3) ^ 2) ≠ 0 := one_add_sq_add_sq_ne_zero (z 2) (z 3)
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith [hcs]
  have hc4 : c ^ 4 = (1 - s ^ 2) ^ 2 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]
  have hgw : kerrIngoingPolarMetric4 isNorth M a w =
      let p := 1 + ((z 2) ^ 2 + (z 3) ^ 2)
      let y := stereoY isNorth (z 2) (z 3)
      let Q := if isNorth then D.Qpos (z 1) y else D.Qneg (z 1) y
      !![D.F00 (z 1) y, D.F01 (z 1) y, (-4 * w 3 * D.H03 (z 1) y) / p ^ 2, (4 * w 2 * D.H03 (z 1) y) / p ^ 2;
         D.F01 (z 1) y, D.F11 (z 1) y, (-4 * w 3 * D.H13 (z 1) y) / p ^ 2, (4 * w 2 * D.H13 (z 1) y) / p ^ 2;
         (-4 * w 3 * D.H03 (z 1) y) / p ^ 2, (-4 * w 3 * D.H13 (z 1) y) / p ^ 2,
           (4 / p ^ 2) * (D.H33 (z 1) y + (2 * (w 2) ^ 2 / p) * Q), (8 * w 2 * w 3 / p ^ 3) * Q;
         (4 * w 2 * D.H03 (z 1) y) / p ^ 2, (4 * w 2 * D.H13 (z 1) y) / p ^ 2,
           (8 * w 2 * w 3 / p ^ 3) * Q, (4 / p ^ 2) * (D.H33 (z 1) y + (2 * (w 3) ^ 2 / p) * Q)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [kerrIngoingPolarMetric4, stereoSym2OfPolarData4] <;>
      simp only [← hD_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;>
      (try rw [hρ_eq]) <;> (try rw [hy_eq]) <;> (try rw [hw1]) <;>
      (try rw [hF02]) <;> (try rw [hH23]) <;> ring
  have hgz : kerrIngoingPolarMetric4 isNorth M a z =
      let p := 1 + ((z 2) ^ 2 + (z 3) ^ 2)
      let y := stereoY isNorth (z 2) (z 3)
      let Q := if isNorth then D.Qpos (z 1) y else D.Qneg (z 1) y
      !![D.F00 (z 1) y, D.F01 (z 1) y, (-4 * z 3 * D.H03 (z 1) y) / p ^ 2, (4 * z 2 * D.H03 (z 1) y) / p ^ 2;
         D.F01 (z 1) y, D.F11 (z 1) y, (-4 * z 3 * D.H13 (z 1) y) / p ^ 2, (4 * z 2 * D.H13 (z 1) y) / p ^ 2;
         (-4 * z 3 * D.H03 (z 1) y) / p ^ 2, (-4 * z 3 * D.H13 (z 1) y) / p ^ 2,
           (4 / p ^ 2) * (D.H33 (z 1) y + (2 * (z 2) ^ 2 / p) * Q), (8 * z 2 * z 3 / p ^ 3) * Q;
         (4 * z 2 * D.H03 (z 1) y) / p ^ 2, (4 * z 2 * D.H13 (z 1) y) / p ^ 2,
           (8 * z 2 * z 3 / p ^ 3) * Q, (4 / p ^ 2) * (D.H33 (z 1) y + (2 * (z 3) ^ 2 / p) * Q)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [kerrIngoingPolarMetric4, stereoSym2OfPolarData4] <;>
      simp only [← hD_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;>
      (try rw [hF02]) <;> (try rw [hH23]) <;> ring
  unfold pullbackSym2_4
  change (jacobianMat4 (horizonFlow4 Ω t) z).transpose * kerrIngoingPolarMetric4 isNorth M a w *
      jacobianMat4 (horizonFlow4 Ω t) z = kerrIngoingPolarMetric4 isNorth M a z
  rw [hJ, hgw, hgz]
  dsimp only
  generalize 1 + ((z 2) ^ 2 + (z 3) ^ 2) = P at hp_ne ⊢
  generalize (if isNorth then D.Qpos (z 1) (stereoY isNorth (z 2) (z 3))
    else D.Qneg (z 1) (stereoY isNorth (z 2) (z 3))) = Q
  generalize stereoY isNorth (z 2) (z 3) = Ys
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      hw2, hw3, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one] <;>
    field_simp [hp_ne] <;>
    ring_nf <;>
    simp only [hc4, hc2] <;>
    ring

/-- **Global Polar Geometric Surface-Gravity Theorem (`∇_{ξ_ℋ} ξ_ℋ = κ_ℋ ξ_ℋ`)**:
Holds across BOTH North and South stereographic charts of `S²`, including at the North and South
poles `(X, Y) = (0, 0)`, for all `0 < M` and `|a| ≤ M`. -/
theorem covDerivVec4_horizonKillingPolarVec4_on_horizon (isNorth : Bool) {M a : ℝ}
    (hM : 0 < M) (ha : |a| ≤ M) (v X Y : ℝ) :
    let rPlus := kerrOuterHorizonRadius M a
    let z := mkVec4 v rPlus X Y
    covDerivVec4 (kerrIngoingPolarMetric4 isNorth M a)
      (horizonKillingPolarVec4 M a) (horizonKillingPolarVec4 M a) z =
      kerrSurfaceGravity M a • horizonKillingPolarVec4 M a z := by
  intro rPlus z
  let g_K : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := kerrIngoingPolarMetric4 isNorth M a
  let ξ := horizonKillingPolarVec4 M a
  let Ω := kerrHorizonAngularVelocity M a
  have hrP_pos : 0 < rPlus := kerrOuterHorizonRadius_pos hM
  have hz_dom : z ∈ kerrPositiveRadiusDomain4 := by show 0 < z 1; simp [z, hrP_pos]
  have hvac := satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 isNorth M a
  have hopen := hvac.isOpen_domain
  have hsym_z : (g_K z).IsSymm := (hvac.lorentzian z hz_dom).isSymm
  have hdet_z : (g_K z).det ≠ 0 :=
    (hvac.lorentzian z hz_dom).det_neg.ne
  have hgK_diff : ∀ α β : Fin 4, ∀ w ∈ kerrPositiveRadiusDomain4,
      DifferentiableAt ℝ (fun u => g_K u α β) w := fun α β w hw =>
    ((hvac.smooth α β).contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp)
  have hξ_cd : ContDiff ℝ (⊤ : ℕ∞) ξ := by
    have hfn : ξ = fun w =>
        (1 : ℝ) • basisVec4 0 + (-Ω * w 3) • basisVec4 2 + (Ω * w 2) • basisVec4 3 := by
      ext w i; fin_cases i <;> simp [ξ, horizonKillingPolarVec4, Ω, basisVec4_apply]
    rw [hfn]
    exact ((contDiff_const.add
      ((contDiff_const.mul (coordCLM4 3).contDiff).smul contDiff_const)).add
      ((contDiff_const.mul (coordCLM4 2).contDiff).smul contDiff_const))
  have hξ_diff : ∀ μ : Fin 4, ∀ w : Vec4, DifferentiableAt ℝ (fun u => ξ u μ) w := fun μ w =>
    (((coordCLM4 μ).contDiff.comp hξ_cd).differentiable (by simp) w)
  -- Step 1: Differentiate `t ↦ pullbackSym2_4 (horizonFlow4 Ω t) g_K z α ρ = g_K z α ρ` at `t = 0`:
  have hkilling : ∀ α ρ : Fin 4,
      (∑ μ : Fin 4, pderiv4 μ (fun u => g_K u α ρ) z * ξ z μ) +
        (∑ μ : Fin 4, g_K z μ ρ * pderiv4 α (fun u => ξ u μ) z) +
        (∑ μ : Fin 4, g_K z α μ * pderiv4 ρ (fun u => ξ u μ) z) = 0 := by
    intro α ρ
    have hp_ξ : ∀ d μ : Fin 4,
        pderiv4 d (fun u => ξ u μ) z =
          if μ = 2 ∧ d = 3 then -Ω else if μ = 3 ∧ d = 2 then Ω else 0 := by
      intro d μ
      fin_cases μ <;> fin_cases d <;>
        dsimp [ξ, horizonKillingPolarVec4, Ω] <;>
        (try exact pderiv4_const _ _ _) <;>
        (rw [pderiv4_mul (differentiableAt_const _) (differentiableAt_coord4 _ z),
          pderiv4_const, pderiv4_coord]; simp)
    have hflow_deriv : HasDerivAt (fun t : ℝ => horizonFlow4 Ω t z) (ξ z) 0 := by
      have hfn : (fun t : ℝ => horizonFlow4 Ω t z) = fun t : ℝ =>
          (z 0 + id t) • basisVec4 0 + (z 1) • basisVec4 1 +
            (z 2 * Real.cos (Ω * id t) - z 3 * Real.sin (Ω * id t)) • basisVec4 2 +
            (z 2 * Real.sin (Ω * id t) + z 3 * Real.cos (Ω * id t)) • basisVec4 3 := by
        ext t i; fin_cases i <;> simp [horizonFlow4, id, basisVec4_apply]
      rw [hfn]
      have harg : HasDerivAt (fun t : ℝ => Ω * id t) Ω 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul Ω).congr_deriv (by ring)
      have h0 := ((hasDerivAt_id (0 : ℝ)).const_add (z 0)).smul_const (basisVec4 0)
      have h1 := hasDerivAt_const (0 : ℝ) ((z 1) • basisVec4 1)
      have h2 := ((harg.cos.const_mul (z 2)).sub (harg.sin.const_mul (z 3))).smul_const (basisVec4 2)
      have h3 := ((harg.sin.const_mul (z 2)).add (harg.cos.const_mul (z 3))).smul_const (basisVec4 3)
      exact (((h0.add h1).add h2).add h3).congr_deriv (by
        ext i; fin_cases i <;> simp [ξ, horizonKillingPolarVec4, Ω, id, basisVec4_apply] <;> ring)
    have hJ_flow : ∀ t : ℝ, jacobianMat4 (horizonFlow4 Ω t) z =
        !![1, 0, 0,                  0;
           0, 1, 0,                  0;
           0, 0, Real.cos (Ω * t), -Real.sin (Ω * t);
           0, 0, Real.sin (Ω * t),  Real.cos (Ω * t)] := by
      intro t
      have hlin2 : ∀ d : Fin 4,
          pderiv4 d (fun w : Vec4 => w 2 * Real.cos (Ω * t) - w 3 * Real.sin (Ω * t)) z =
            pderiv4 d (fun w => w 2) z * Real.cos (Ω * t) -
              pderiv4 d (fun w => w 3) z * Real.sin (Ω * t) := fun d => by
        rw [pderiv4_sub ((differentiableAt_coord4 2 z).mul_const _)
            ((differentiableAt_coord4 3 z).mul_const _) d,
          pderiv4_mul (differentiableAt_coord4 2 z) (differentiableAt_const _) d,
          pderiv4_mul (differentiableAt_coord4 3 z) (differentiableAt_const _) d,
          pderiv4_const, pderiv4_const]; ring
      have hlin3 : ∀ d : Fin 4,
          pderiv4 d (fun w : Vec4 => w 2 * Real.sin (Ω * t) + w 3 * Real.cos (Ω * t)) z =
            pderiv4 d (fun w => w 2) z * Real.sin (Ω * t) +
              pderiv4 d (fun w => w 3) z * Real.cos (Ω * t) := fun d => by
        rw [pderiv4_add ((differentiableAt_coord4 2 z).mul_const _)
            ((differentiableAt_coord4 3 z).mul_const _) d,
          pderiv4_mul (differentiableAt_coord4 2 z) (differentiableAt_const _) d,
          pderiv4_mul (differentiableAt_coord4 3 z) (differentiableAt_const _) d,
          pderiv4_const, pderiv4_const]; ring
      have hlin0 : ∀ d : Fin 4, pderiv4 d (fun w : Vec4 => w 0 + t) z = pderiv4 d (fun w => w 0) z :=
        fun d => by
          rw [pderiv4_add (differentiableAt_coord4 0 z) (differentiableAt_const t) d, pderiv4_const]
          ring
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [jacobianMat4, horizonFlow4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three] <;>
        (try rw [hlin0]) <;> (try rw [hlin2]) <;> (try rw [hlin3]) <;>
        simp [pderiv4_coord]
    have hJ_deriv : ∀ μ d : Fin 4,
        HasDerivAt (fun t : ℝ => jacobianMat4 (horizonFlow4 Ω t) z μ d)
          (pderiv4 d (fun u => ξ u μ) z) 0 := by
      intro μ d
      have harg : HasDerivAt (fun t : ℝ => Ω * id t) Ω 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul Ω).congr_deriv (by ring)
      have hfn : (fun t : ℝ => jacobianMat4 (horizonFlow4 Ω t) z μ d) =
          fun t : ℝ =>
            (!![1, 0, 0,                     0;
                0, 1, 0,                     0;
                0, 0, Real.cos (Ω * id t), -Real.sin (Ω * id t);
                0, 0, Real.sin (Ω * id t),  Real.cos (Ω * id t)] : Matrix (Fin 4) (Fin 4) ℝ) μ d := by
        ext t; rw [hJ_flow t]; rfl
      rw [hfn, hp_ξ d μ]
      fin_cases μ <;> fin_cases d <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, ↓reduceIte,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      all_goals
        first
        | exact hasDerivAt_const 0 _
        | exact harg.cos.congr_deriv (by simp [id])
        | exact harg.sin.neg.congr_deriv (by simp [id])
        | exact harg.sin.congr_deriv (by simp [id])
    have hflow0 : horizonFlow4 Ω 0 z = z := by
      ext i; fin_cases i <;> simp [horizonFlow4]
    have hg_t_deriv : ∀ μ ν : Fin 4,
        HasDerivAt (fun t : ℝ => g_K (horizonFlow4 Ω t z) μ ν)
          (∑ lam : Fin 4, pderiv4 lam (fun u => g_K u μ ν) z * ξ z lam) 0 := by
      intro μ ν
      have hd_z : DifferentiableAt ℝ (fun u => g_K u μ ν) (horizonFlow4 Ω 0 z) := by
        rw [hflow0]; exact hgK_diff μ ν z hz_dom
      have hc := hd_z.hasFDerivAt.comp_hasDerivAt 0 hflow_deriv
      rw [hflow0] at hc
      refine hc.congr_deriv ?_
      have hvec : ξ z = ∑ lam : Fin 4, (ξ z lam) • basisVec4 lam := by
        ext i; fin_cases i <;> simp [Fin.sum_univ_four, basisVec4_apply]
      conv_lhs => rw [hvec, map_sum]
      refine Finset.sum_congr rfl fun lam _ => ?_
      simp [pderiv4, map_smul, smul_eq_mul, mul_comm]
    have hJ0 : ∀ μ d : Fin 4, jacobianMat4 (horizonFlow4 Ω 0) z μ d = if μ = d then 1 else 0 := by
      intro μ d
      rw [hJ_flow 0]
      fin_cases μ <;> fin_cases d <;> simp
    have hpb_fn : (fun t : ℝ => pullbackSym2_4 (horizonFlow4 Ω t) g_K z α ρ) =
        fun t : ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4,
          (g_K (horizonFlow4 Ω t z) μ ν * jacobianMat4 (horizonFlow4 Ω t) z μ α) *
            jacobianMat4 (horizonFlow4 Ω t) z ν ρ := by
      ext t; exact pullbackSym2_4_apply (horizonFlow4 Ω t) g_K z α ρ
    have hpb_const : (fun t : ℝ => pullbackSym2_4 (horizonFlow4 Ω t) g_K z α ρ) =
        fun _ : ℝ => g_K z α ρ :=
      funext fun t => congr_fun (congr_fun (pullback_horizonFlow4_kerrIngoingPolarMetric4
        isNorth M a Ω t z) α) ρ
    have hderiv_sum : HasDerivAt
        (fun t : ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4,
          (g_K (horizonFlow4 Ω t z) μ ν * jacobianMat4 (horizonFlow4 Ω t) z μ α) *
            jacobianMat4 (horizonFlow4 Ω t) z ν ρ)
        ((∑ μ : Fin 4, pderiv4 μ (fun u => g_K u α ρ) z * ξ z μ) +
         (∑ μ : Fin 4, g_K z μ ρ * pderiv4 α (fun u => ξ u μ) z) +
         (∑ μ : Fin 4, g_K z α μ * pderiv4 ρ (fun u => ξ u μ) z)) 0 := by
      have h1 := HasDerivAt.sum fun μ (_ : μ ∈ Finset.univ) =>
        HasDerivAt.sum fun ν (_ : ν ∈ Finset.univ) =>
          ((hg_t_deriv μ ν).fun_mul (hJ_deriv μ α)).fun_mul (hJ_deriv ν ρ)
      refine h1.congr_deriv ?_
      fin_cases α <;> fin_cases ρ <;> simp [Fin.sum_univ_four, hflow0, hJ0] <;> ring
    have hderiv_zero : HasDerivAt (fun _ : ℝ => g_K z α ρ) 0 0 := hasDerivAt_const 0 _
    rw [← hpb_fn, hpb_const] at hderiv_sum
    exact hderiv_sum.unique hderiv_zero
  -- Step 2: 5-line Killing Koszul contraction `2 * ∑ σ, g_{ρσ} (∇_ξ ξ)^σ = - ∂_ρ (g(ξ, ξ))`:
  have hkoszul : ∀ ρ : Fin 4,
      2 * (∑ σ : Fin 4, g_K z ρ σ * covDerivVec4 g_K ξ ξ z σ) =
        -pderiv4 ρ (killingNorm4 ξ g_K) z := by
    intro ρ
    have hG_inv : g_K z * (g_K z)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_z)
    have hchris_low :
        2 * (∑ σ : Fin 4, g_K z ρ σ *
          (∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g_K z σ α β * ξ z α * ξ z β)) =
        ∑ α : Fin 4, ∑ β : Fin 4,
          (pderiv4 α (fun u => g_K u β ρ) z +
            pderiv4 β (fun u => g_K u α ρ) z -
            pderiv4 ρ (fun u => g_K u α β) z) * ξ z α * ξ z β := by
      have hterm : ∀ σ α β : Fin 4,
          2 * (g_K z ρ σ * (christoffel4 g_K z σ α β * ξ z α * ξ z β)) =
            ∑ lam : Fin 4, (g_K z ρ σ * (g_K z)⁻¹ σ lam) *
              ((pderiv4 α (fun u => g_K u β lam) z +
                pderiv4 β (fun u => g_K u α lam) z -
                pderiv4 lam (fun u => g_K u α β) z) * ξ z α * ξ z β) := by
        intro σ α β
        dsimp only [christoffel4]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun lam _ => ?_
        ring
      calc 2 * (∑ σ : Fin 4, g_K z ρ σ *
              (∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g_K z σ α β * ξ z α * ξ z β))
          = ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              2 * (g_K z ρ σ * (christoffel4 g_K z σ α β * ξ z α * ξ z β)) := by
            simp only [Finset.mul_sum]
        _ = ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ lam : Fin 4,
              (g_K z ρ σ * (g_K z)⁻¹ σ lam) *
                ((pderiv4 α (fun u => g_K u β lam) z +
                  pderiv4 β (fun u => g_K u α lam) z -
                  pderiv4 lam (fun u => g_K u α β) z) * ξ z α * ξ z β) := by
            refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ =>
              Finset.sum_congr rfl fun β _ => hterm σ α β
        _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ lam : Fin 4,
              (∑ σ : Fin 4, g_K z ρ σ * (g_K z)⁻¹ σ lam) *
                ((pderiv4 α (fun u => g_K u β lam) z +
                  pderiv4 β (fun u => g_K u α lam) z -
                  pderiv4 lam (fun u => g_K u α β) z) * ξ z α * ξ z β) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun lam _ => (Finset.sum_mul _ _ _).symm
        _ = _ := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            have hmul : ∀ lam : Fin 4,
                (∑ σ : Fin 4, g_K z ρ σ * (g_K z)⁻¹ σ lam) = if ρ = lam then 1 else 0 :=
              fun lam => by
                have h := congr_fun (congr_fun hG_inv ρ) lam
                simpa [Matrix.mul_apply, Matrix.one_apply] using h
            simp [hmul]
    have hcov_exp : 2 * (∑ σ : Fin 4, g_K z ρ σ * covDerivVec4 g_K ξ ξ z σ) =
        2 * (∑ σ : Fin 4, ∑ α : Fin 4, g_K z ρ σ * ξ z α * pderiv4 α (fun u => ξ u σ) z) +
          2 * (∑ σ : Fin 4, g_K z ρ σ *
            (∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g_K z σ α β * ξ z α * ξ z β)) := by
      dsimp [covDerivVec4]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ => by ring
    have hp_norm : pderiv4 ρ (killingNorm4 ξ g_K) z =
        ∑ α : Fin 4, ∑ β : Fin 4,
          (pderiv4 ρ (fun u => g_K u α β) z * ξ z α * ξ z β +
           g_K z α β * pderiv4 ρ (fun u => ξ u α) z * ξ z β +
           g_K z α β * ξ z α * pderiv4 ρ (fun u => ξ u β) z) := by
      have hfn : killingNorm4 ξ g_K = fun u => ∑ α : Fin 4, ∑ β : Fin 4,
          g_K u α β * ξ u α * ξ u β := by ext u; rfl
      rw [hfn, pderiv4_sum Finset.univ
        (f := fun α u => ∑ β : Fin 4, g_K u α β * ξ u α * ξ u β)
        (fun α _ => DifferentiableAt.fun_sum fun β _ =>
          ((hgK_diff α β z hz_dom).mul (hξ_diff α z)).mul (hξ_diff β z)) ρ]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [pderiv4_sum Finset.univ
        (f := fun β u => g_K u α β * ξ u α * ξ u β)
        (fun β _ => ((hgK_diff α β z hz_dom).mul (hξ_diff α z)).mul (hξ_diff β z)) ρ]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [pderiv4_mul (f₁ := fun u => g_K u α β * ξ u α) (f₂ := fun u => ξ u β)
          ((hgK_diff α β z hz_dom).mul (hξ_diff α z)) (hξ_diff β z) ρ,
        pderiv4_mul (f₁ := fun u => g_K u α β) (f₂ := fun u => ξ u α)
          (hgK_diff α β z hz_dom) (hξ_diff α z) ρ]
      ring
    -- Contract `hkilling α ρ` with `2 * ξ z α`:
    have hkill_con :
        2 * (∑ α : Fin 4, ξ z α *
          ((∑ β : Fin 4, pderiv4 β (fun u => g_K u α ρ) z * ξ z β) +
           (∑ σ : Fin 4, g_K z σ ρ * pderiv4 α (fun u => ξ u σ) z) +
           (∑ σ : Fin 4, g_K z α σ * pderiv4 ρ (fun u => ξ u σ) z))) = 0 := by
      simp_rw [hkilling _ ρ, mul_zero, Finset.sum_const_zero, mul_zero]
    -- Symmetrize `∂_β g_{αρ} ξ^α ξ^β` and `g_{σρ} = g_{ρσ}`:
    have hsw1 : (∑ α : Fin 4, ∑ β : Fin 4, pderiv4 β (fun u => g_K u α ρ) z * ξ z α * ξ z β) =
        ∑ α : Fin 4, ∑ β : Fin 4, pderiv4 α (fun u => g_K u β ρ) z * ξ z α * ξ z β := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    have hsw2 : (∑ α : Fin 4, ∑ β : Fin 4, g_K z α β * pderiv4 ρ (fun u => ξ u α) z * ξ z β) =
        ∑ α : Fin 4, ∑ β : Fin 4, g_K z α β * ξ z α * pderiv4 ρ (fun u => ξ u β) z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [hsym_z.apply α β]; ring
    have hsym_ρσ : ∀ σ : Fin 4, g_K z σ ρ = g_K z ρ σ := fun σ => hsym_z.apply ρ σ
    rw [hcov_exp, hchris_low, hp_norm]
    have hkill_exp :
        (∑ α : Fin 4, ∑ β : Fin 4, pderiv4 α (fun u => g_K u β ρ) z * ξ z α * ξ z β) +
        (∑ σ : Fin 4, ∑ α : Fin 4, g_K z ρ σ * ξ z α * pderiv4 α (fun u => ξ u σ) z) +
        (∑ α : Fin 4, ∑ β : Fin 4, g_K z α β * ξ z α * pderiv4 ρ (fun u => ξ u β) z) = 0 := by
      have h0 : (∑ α : Fin 4, ξ z α *
          ((∑ β : Fin 4, pderiv4 β (fun u => g_K u α ρ) z * ξ z β) +
           (∑ σ : Fin 4, g_K z σ ρ * pderiv4 α (fun u => ξ u σ) z) +
           (∑ σ : Fin 4, g_K z α σ * pderiv4 ρ (fun u => ξ u σ) z))) = 0 := by linarith
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, hsym_ρσ] at h0
      have ht1 : (∑ x : Fin 4, ∑ i : Fin 4, ξ z x * (pderiv4 i (fun u => g_K u x ρ) z * ξ z i)) =
          ∑ α : Fin 4, ∑ β : Fin 4, pderiv4 α (fun u => g_K u β ρ) z * ξ z α * ξ z β := by
        rw [← hsw1]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring
      have ht2 : (∑ x : Fin 4, ∑ i : Fin 4, ξ z x * (g_K z ρ i * pderiv4 x (fun u => ξ u i) z)) =
          ∑ σ : Fin 4, ∑ α : Fin 4, g_K z ρ σ * ξ z α * pderiv4 α (fun u => ξ u σ) z := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ => by ring
      have ht3 : (∑ x : Fin 4, ∑ i : Fin 4, ξ z x * (g_K z x i * pderiv4 ρ (fun u => ξ u i) z)) =
          ∑ α : Fin 4, ∑ β : Fin 4, g_K z α β * ξ z α * pderiv4 ρ (fun u => ξ u β) z :=
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
      rw [ht1, ht2, ht3] at h0
      exact h0
    simp only [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsw1, hsw2]
    linarith
  -- Step 3: Evaluate `-pderiv4 ρ (killingNorm4 ξ g_K) z` for `ρ = 0, 1, 2, 3`:
  let y := stereoY isNorth X Y
  have hnorm_diff : DifferentiableAt ℝ (killingNorm4 ξ g_K) z := by
    have hfn : killingNorm4 ξ g_K = fun u => ∑ α : Fin 4, ∑ β : Fin 4,
        g_K u α β * ξ u α * ξ u β := by ext u; rfl
    rw [hfn]
    exact DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
      ((hgK_diff α β z hz_dom).mul (hξ_diff α z)).mul (hξ_diff β z)
  have hp_norm_eval : ∀ ρ : Fin 4,
      -pderiv4 ρ (killingNorm4 ξ g_K) z =
        if ρ = 1 then 2 * kerrSurfaceGravity M a * (kerrSigma a rPlus y / (2 * M * rPlus))
        else 0 := by
    intro ρ
    fin_cases ρ
    · -- `ρ = 0`:
      simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte, neg_eq_zero]
      refine pderiv4_eq_of_hasDerivAt hnorm_diff ?_
      have hline : (fun t : ℝ => killingNorm4 ξ g_K (z + t • basisVec4 0)) = fun _ => 0 := by
        ext t
        have hzt : z + t • basisVec4 0 = mkVec4 (v + t) rPlus X Y := by
          ext i; fin_cases i <;> simp [z, basisVec4_apply]
        rw [hzt]
        exact killingNorm4_horizonKillingPolarVec4_on_horizon isNorth hM ha (v + t) X Y
      rw [hline]; exact hasDerivAt_const 0 0
    · -- `ρ = 1` (`∂_r` at `r = r_+`):
      simp only [Fin.mk_one, Fin.isValue, ↓reduceIte]
      have hM_ne : M ≠ 0 := hM.ne'
      have hrP_ne : rPlus ≠ 0 := hrP_pos.ne'
      have hp_ne : 1 + (X ^ 2 + Y ^ 2) ≠ 0 := one_add_sq_add_sq_ne_zero X Y
      have hDelta : kerrDelta M a rPlus = 0 := kerrDelta_outerHorizonRadius ha
      have hr2_add_a2 : rPlus ^ 2 + a ^ 2 = 2 * M * rPlus := by
        unfold kerrDelta at hDelta; linarith
      have hSigP_pos : 0 < kerrSigma a rPlus y := by
        unfold kerrSigma; nlinarith [sq_pos_of_pos hrP_pos, sq_nonneg (a * y)]
      have hSigP_ne : kerrSigma a rPlus y ≠ 0 := hSigP_pos.ne'
      have hs_eq : 1 - y ^ 2 = 4 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 2 :=
        one_sub_stereoY_sq isNorth X Y
      let P : ℝ → ℝ := fun r =>
        -(kerrSigma a r y - 2 * M * r) - 4 * M * a * r * Ω * (1 - y ^ 2) +
          (1 - y ^ 2) * Ω ^ 2 * ((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a r * (1 - y ^ 2))
      have hnorm_r : ∀ r : ℝ, 0 < r →
          killingNorm4 ξ g_K (mkVec4 v r X Y) = P r / kerrSigma a r y := by
        intro r hr
        have hSig_r : kerrSigma a r y ≠ 0 :=
          ne_of_gt (by unfold kerrSigma; nlinarith [sq_pos_of_pos hr, sq_nonneg (a * y)])
        dsimp [killingNorm4, quadForm4, bilinForm4, g_K, kerrIngoingPolarMetric4,
          stereoSym2OfPolarData4, kerrIngoingPolarData4, ξ, horizonKillingPolarVec4]
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          mkVec4_one, mkVec4_two, mkVec4_three]
        set Q := if isNorth = true then
            -((1 + stereoY isNorth X Y) * a ^ 2 * (kerrSigma a r (stereoY isNorth X Y) + 2 * M * r)) /
              kerrSigma a r (stereoY isNorth X Y)
          else
            -((1 - stereoY isNorth X Y) * a ^ 2 * (kerrSigma a r (stereoY isNorth X Y) + 2 * M * r)) /
              kerrSigma a r (stereoY isNorth X Y)
        change (-(1 - 2 * M * r / kerrSigma a r y) * 1 * 1 + 1 * 1 * 0 +
          (-4 * poleSign isNorth * X * 0 - 4 * Y * (-2 * M * a * r / kerrSigma a r y)) /
            (1 + (X ^ 2 + Y ^ 2)) ^ 2 * 1 * (-Ω * Y) +
          (-4 * poleSign isNorth * Y * 0 + 4 * X * (-2 * M * a * r / kerrSigma a r y)) /
            (1 + (X ^ 2 + Y ^ 2)) ^ 2 * 1 * (Ω * X)) +
          (1 * 0 * 1 + 0 * 0 * 0 + (-4 * Y * (-a) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) * 0 * (-Ω * Y) +
            (4 * X * (-a) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) * 0 * (Ω * X)) +
          ((-4 * poleSign isNorth * X * 0 - 4 * Y * (-2 * M * a * r / kerrSigma a r y)) /
            (1 + (X ^ 2 + Y ^ 2)) ^ 2 * (-Ω * Y) * 1 +
            (-4 * Y * (-a) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) * (-Ω * Y) * 0 +
            (4 / (1 + (X ^ 2 + Y ^ 2)) ^ 2 *
              (((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a r * (1 - y ^ 2)) / kerrSigma a r y +
                2 * X ^ 2 / (1 + (X ^ 2 + Y ^ 2)) * Q) +
              32 * poleSign isNorth * X * Y / (1 + (X ^ 2 + Y ^ 2)) ^ 4 * 0) * (-Ω * Y) * (-Ω * Y) +
            (8 * X * Y / (1 + (X ^ 2 + Y ^ 2)) ^ 3 * Q -
              16 * poleSign isNorth * (X ^ 2 - Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 4 * 0) *
              (-Ω * Y) * (Ω * X)) +
          ((-4 * poleSign isNorth * Y * 0 + 4 * X * (-2 * M * a * r / kerrSigma a r y)) /
            (1 + (X ^ 2 + Y ^ 2)) ^ 2 * (Ω * X) * 1 +
            (4 * X * (-a) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) * (Ω * X) * 0 +
            (8 * X * Y / (1 + (X ^ 2 + Y ^ 2)) ^ 3 * Q -
              16 * poleSign isNorth * (X ^ 2 - Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 4 * 0) *
              (Ω * X) * (-Ω * Y) +
            (4 / (1 + (X ^ 2 + Y ^ 2)) ^ 2 *
              (((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a r * (1 - y ^ 2)) / kerrSigma a r y +
                2 * Y ^ 2 / (1 + (X ^ 2 + Y ^ 2)) * Q) -
              32 * poleSign isNorth * X * Y / (1 + (X ^ 2 + Y ^ 2)) ^ 4 * 0) * (Ω * X) * (Ω * X)) =
          P r / kerrSigma a r y
        dsimp [P]
        rw [hs_eq]
        field_simp [hSig_r, hp_ne]; ring
      have hP_rP : P rPlus = 0 := by
        have h0 := killingNorm4_horizonKillingPolarVec4_on_horizon isNorth hM ha v X Y
        have h1 := hnorm_r rPlus hrP_pos
        dsimp only at h0
        change killingNorm4 ξ g_K (mkVec4 v rPlus X Y) = 0 at h0
        rw [h1, div_eq_zero_iff] at h0
        exact h0.resolve_right hSigP_ne
      have hP_deriv : HasDerivAt P
          (-2 * (rPlus - M) * (kerrSigma a rPlus y / (2 * M * rPlus)) ^ 2) rPlus := by
        have hP_poly : P = fun r =>
            -(r ^ 2 + a ^ 2 * y ^ 2 - 2 * M * id r) - 4 * M * a * id r * (Ω * (1 - y ^ 2)) +
              ((1 - y ^ 2) * Ω ^ 2) *
                ((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * (r ^ 2 - 2 * M * id r + a ^ 2) * (1 - y ^ 2)) := by
          ext r; dsimp [P, kerrSigma, kerrDelta, id]; ring
        rw [hP_poly]
        have hr1 : HasDerivAt (fun r => id r) 1 rPlus := hasDerivAt_id rPlus
        have hr2 : HasDerivAt (fun r => r ^ 2) (2 * rPlus ^ 1) rPlus := hasDerivAt_pow 2 rPlus
        have ht1 : HasDerivAt (fun r => -(r ^ 2 + a ^ 2 * y ^ 2 - 2 * M * id r))
            (-(2 * rPlus ^ 1 - 2 * M * 1)) rPlus :=
          ((hr2.add_const (a ^ 2 * y ^ 2)).sub (hr1.const_mul (2 * M))).neg
        have ht2 : HasDerivAt (fun r => 4 * M * a * id r * (Ω * (1 - y ^ 2)))
            (4 * M * a * 1 * (Ω * (1 - y ^ 2))) rPlus :=
          ((hr1.const_mul (4 * M * a)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun r => by ring)).mul_const (Ω * (1 - y ^ 2))
        have hra2 : HasDerivAt (fun r => r ^ 2 + a ^ 2) (2 * rPlus ^ 1) rPlus :=
          hr2.add_const (a ^ 2)
        have ht3a : HasDerivAt (fun r => (r ^ 2 + a ^ 2) ^ 2)
            (2 * (rPlus ^ 2 + a ^ 2) ^ 1 * (2 * rPlus ^ 1)) rPlus := hra2.pow 2
        have hdel : HasDerivAt (fun r => r ^ 2 - 2 * M * id r + a ^ 2)
            (2 * rPlus ^ 1 - 2 * M * 1) rPlus :=
          (hr2.sub (hr1.const_mul (2 * M))).add_const (a ^ 2)
        have ht3b : HasDerivAt (fun r => a ^ 2 * (r ^ 2 - 2 * M * id r + a ^ 2) * (1 - y ^ 2))
            (a ^ 2 * (2 * rPlus ^ 1 - 2 * M * 1) * (1 - y ^ 2)) rPlus :=
          (hdel.const_mul (a ^ 2)).mul_const (1 - y ^ 2)
        have hd := (ht1.sub ht2).add ((ht3a.sub ht3b).const_mul ((1 - y ^ 2) * Ω ^ 2))
        refine hd.congr_deriv ?_
        have hΩ_eq : Ω = a / (2 * M * rPlus) := rfl
        have ha2 : a ^ 2 = 2 * M * rPlus - rPlus ^ 2 := by linarith [hr2_add_a2]
        have ha4 : a ^ 4 = (2 * M * rPlus - rPlus ^ 2) ^ 2 := by
          rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha2]
        rw [hΩ_eq]
        dsimp [kerrSigma, id]
        field_simp [hM_ne, hrP_ne]
        ring_nf
        simp only [ha4, ha2]
        ring
      have hSig_deriv : HasDerivAt (fun r => kerrSigma a r y) (2 * rPlus) rPlus := by
        unfold kerrSigma
        exact ((hasDerivAt_pow 2 rPlus).add_const (a ^ 2 * y ^ 2)).congr_deriv (by ring)
      have hquot_deriv : HasDerivAt (fun r => P r / kerrSigma a r y)
          (-(2 * kerrSurfaceGravity M a * (kerrSigma a rPlus y / (2 * M * rPlus)))) rPlus := by
        have hkap : kerrSurfaceGravity M a = (rPlus - M) / (2 * M * rPlus) := by
          unfold kerrSurfaceGravity
          have hsq : Real.sqrt (M ^ 2 - a ^ 2) = rPlus - M := by
            dsimp [rPlus]; unfold kerrOuterHorizonRadius; ring
          rw [hsq]
        refine (hP_deriv.div hSig_deriv hSigP_ne).congr_deriv ?_
        rw [hP_rP, hkap]
        field_simp [hSigP_ne, hM_ne, hrP_ne]; ring
      have hev_line : (fun t : ℝ => killingNorm4 ξ g_K (z + t • basisVec4 1)) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ => P (rPlus + id t) / kerrSigma a (rPlus + id t) y := by
        filter_upwards [lt_mem_nhds (neg_lt_zero.mpr hrP_pos)] with t ht
        have hzt : z + t • basisVec4 1 = mkVec4 v (rPlus + id t) X Y := by
          ext i; fin_cases i <;> simp [z, id, basisVec4_apply]
        rw [hzt]
        exact hnorm_r (rPlus + id t) (by dsimp [id]; linarith)
      have hcomp_t : HasDerivAt (fun t : ℝ => P (rPlus + id t) / kerrSigma a (rPlus + id t) y)
          (-(2 * kerrSurfaceGravity M a * (kerrSigma a rPlus y / (2 * M * rPlus)))) 0 := by
        have hsh : HasDerivAt (fun t : ℝ => rPlus + id t) 1 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_add rPlus).congr_deriv (by ring)
        have hq0 : HasDerivAt (fun r => P r / kerrSigma a r y)
            (-(2 * kerrSurfaceGravity M a * (kerrSigma a rPlus y / (2 * M * rPlus))))
            (rPlus + id (0 : ℝ)) := by simpa [id] using hquot_deriv
        exact (hq0.comp 0 hsh).congr_deriv (by ring)
      have hp1 := pderiv4_eq_of_hasDerivAt hnorm_diff (hcomp_t.congr_of_eventuallyEq hev_line)
      rw [hp1, neg_neg]
    · -- `ρ = 2`:
      simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, neg_eq_zero]
      refine pderiv4_eq_of_hasDerivAt hnorm_diff ?_
      have hline : (fun t : ℝ => killingNorm4 ξ g_K (z + t • basisVec4 2)) = fun _ => 0 := by
        ext t
        have hzt : z + t • basisVec4 2 = mkVec4 v rPlus (X + t) Y := by
          ext i; fin_cases i <;> simp [z, basisVec4_apply]
        rw [hzt]
        exact killingNorm4_horizonKillingPolarVec4_on_horizon isNorth hM ha v (X + t) Y
      rw [hline]; exact hasDerivAt_const 0 0
    · -- `ρ = 3`:
      simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, neg_eq_zero]
      refine pderiv4_eq_of_hasDerivAt hnorm_diff ?_
      have hline : (fun t : ℝ => killingNorm4 ξ g_K (z + t • basisVec4 3)) = fun _ => 0 := by
        ext t
        have hzt : z + t • basisVec4 3 = mkVec4 v rPlus X (Y + t) := by
          ext i; fin_cases i <;> simp [z, basisVec4_apply]
        rw [hzt]
        exact killingNorm4_horizonKillingPolarVec4_on_horizon isNorth hM ha v X (Y + t)
      rw [hline]; exact hasDerivAt_const 0 0
  -- Step 4: Invert `g_K z` to conclude `covDerivVec4 g_K ξ ξ z = κ_ℋ • ξ z`:
  have hlow_eq : ∀ ρ : Fin 4,
      ∑ σ : Fin 4, g_K z ρ σ * covDerivVec4 g_K ξ ξ z σ =
        ∑ σ : Fin 4, g_K z ρ σ * (kerrSurfaceGravity M a • ξ z) σ := by
    intro ρ
    have hlhs := hkoszul ρ
    rw [hp_norm_eval ρ] at hlhs
    have hrhs := kerrHorizonKilling_covector_on_horizon isNorth hM ha v X Y ρ
    dsimp only at hrhs
    change ∑ β : Fin 4, g_K z ρ β * ξ z β =
      if ρ = 1 then kerrSigma a rPlus y / (2 * M * rPlus) else 0 at hrhs
    have hmul : ∑ σ : Fin 4, g_K z ρ σ * (kerrSurfaceGravity M a • ξ z) σ =
        kerrSurfaceGravity M a * (∑ σ : Fin 4, g_K z ρ σ * ξ z σ) := by
      simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hmul, hrhs]
    split_ifs at hlhs ⊢ <;> linarith
  have hinv_left : (g_K z)⁻¹ * g_K z = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_z)
  ext τ
  have hτ : ∀ (W : Vec4),
      W τ = ∑ ρ : Fin 4, (g_K z)⁻¹ τ ρ * (∑ σ : Fin 4, g_K z ρ σ * W σ) := fun W => by
    calc W τ = ∑ σ : Fin 4, (if τ = σ then (1 : ℝ) else 0) * W σ := by simp
      _ = ∑ σ : Fin 4, (∑ ρ : Fin 4, (g_K z)⁻¹ τ ρ * g_K z ρ σ) * W σ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          have h : ∑ ρ : Fin 4, (g_K z)⁻¹ τ ρ * g_K z ρ σ = if τ = σ then 1 else 0 := by
            have h0 := congr_fun (congr_fun hinv_left τ) σ
            simpa [Matrix.mul_apply, Matrix.one_apply] using h0
          rw [h]
      _ = ∑ ρ : Fin 4, (g_K z)⁻¹ τ ρ * (∑ σ : Fin 4, g_K z ρ σ * W σ) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  rw [hτ (covDerivVec4 g_K ξ ξ z), hτ (kerrSurfaceGravity M a • ξ z)]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [hlow_eq ρ]

/-- **Subextremal Kerr Event-Horizon `OutgoingNullSliceData4`**:
For any `0 < M_f`, `|a_f| ≤ M_f` (including `a_f = 0`), any `v_lo < v₃ < v_hi`, and either
stereographic chart `isNorth : Bool`, `horizonSlicePhi0 M_f a_f v₃` satisfies
`OutgoingNullSliceData4` with constant generator non-affinity `κ = kerrSurfaceGravity M_f a_f`. -/
theorem horizonOutgoingSliceData4 {v_lo v_hi v₃ M_f a_f : ℝ}
    (hv₃ : v₃ ∈ Ioo v_lo v_hi) (hM : 0 < M_f) (ha : |a_f| ≤ M_f) (isNorth : Bool) :
    OutgoingNullSliceData4 v_lo v_hi v₃ (kerrSurfaceGravity M_f a_f)
      kerrPositiveRadiusDomain4 (kerrIngoingPolarMetric4 isNorth M_f a_f)
      (horizonSlicePhi0 M_f a_f v₃) := by
  let g_K : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := kerrIngoingPolarMetric4 isNorth M_f a_f
  let Φ₀ := horizonSlicePhi0 M_f a_f v₃
  set rPlus := kerrOuterHorizonRadius M_f a_f with hrP_def
  have hrP_pos : 0 < rPlus := kerrOuterHorizonRadius_pos hM
  have hvac := satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 isNorth M_f a_f
  have hΦ₀_pos : ∀ v : Vec4, (Φ₀ v) ∈ kerrPositiveRadiusDomain4 := fun v => by
    show 0 < (Φ₀ v) 1
    simp only [Φ₀, horizonSlicePhi0, mkVec4_one, ← hrP_def]
    exact hrP_pos
  have hmaps : MapsTo Φ₀ (cylH4 v_lo v_hi) kerrPositiveRadiusDomain4 := fun u _ => hΦ₀_pos u
  have hcov_pair : ∀ (u : Vec4) (W : Vec4),
      slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 1 u) W =
        W 1 * (kerrSigma a_f rPlus
          (stereoY isNorth (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3)) / (2 * M_f * rPlus)) := by
    intro u W
    let z := Φ₀ (projH4 u)
    have hz_eq : z = mkVec4 (u 1) rPlus (z 2) (z 3) := by
      ext i; fin_cases i <;> simp [z, Φ₀, horizonSlicePhi0, ← hrP_def]
    obtain ⟨hV1, _, _⟩ := sliceTangentVec4_horizonSlicePhi0 M_f a_f v₃ u
    have hsym : (g_K z).IsSymm := (hvac.lorentzian z (hΦ₀_pos (projH4 u))).isSymm
    dsimp [slicePair4]; rw [hV1]
    dsimp only [bilinForm4]
    trans ∑ α : Fin 4, W α * (∑ β : Fin 4, g_K z α β * horizonKillingPolarVec4 M_f a_f z β)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hs : g_K z β α = g_K z α β := hsym.apply α β
      dsimp [z] at hs ⊢; rw [hs]; ring
    · have hcov : ∀ α : Fin 4,
          (∑ β : Fin 4, g_K z α β * horizonKillingPolarVec4 M_f a_f z β) =
            if α = 1 then kerrSigma a_f rPlus (stereoY isNorth (z 2) (z 3)) / (2 * M_f * rPlus)
            else 0 := fun α => by
        have h := kerrHorizonKilling_covector_on_horizon isNorth hM ha (u 1) (z 2) (z 3) α
        dsimp only [← hrP_def] at h
        rwa [← hz_eq] at h
      simp [hcov, z]
  refine
    { v₀_mem := hv₃
      isOpen_UK := isOpen_kerrPositiveRadiusDomain4
      convex_UK := convex_kerrPositiveRadiusDomain4
      gK_cd := fun s α β => (hvac.smooth α β).of_le
        (WithTop.coe_le_coe.mpr le_top)
      gK_symm := fun z hz => (hvac.lorentzian z hz).isSymm
      gK_det := fun z hz => (hvac.lorentzian z hz).det_neg.ne
      gK_ric := hvac.ricci_zero
      Φ₀_proj := horizonSlicePhi0_projH4 M_f a_f v₃
      Φ₀_cd := fun s => (contDiff_horizonSlicePhi0 M_f a_f v₃).contDiffOn
      Φ₀_maps := hmaps
      null_11 := fun u _ => by
        obtain ⟨hV1, _, _⟩ := sliceTangentVec4_horizonSlicePhi0 M_f a_f v₃ u
        rw [hcov_pair u _, hV1]; simp [horizonKillingPolarVec4]
      null_12 := fun u _ => by
        obtain ⟨_, hV2, _⟩ := sliceTangentVec4_horizonSlicePhi0 M_f a_f v₃ u
        rw [hcov_pair u _, hV2]; simp
      null_13 := fun u _ => by
        obtain ⟨_, _, hV3⟩ := sliceTangentVec4_horizonSlicePhi0 M_f a_f v₃ u
        rw [hcov_pair u _, hV3]; simp
      g22_pos := fun u _ => by
        obtain ⟨_, hV2, hV3⟩ := sliceTangentVec4_horizonSlicePhi0 M_f a_f v₃ u
        let θ := kerrHorizonAngularVelocity M_f a_f * (u 1 - v₃)
        have hcs : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
        have hz1 : 0 < (Φ₀ (projH4 u)) 1 := hΦ₀_pos (projH4 u)
        exact (kerrIngoingPolarMetric4_angular_pos isNorth hM.le a_f hz1
          (V₂ := sliceTangentVec4 Φ₀ 2 u) (V₃ := sliceTangentVec4 Φ₀ 3 u)
          (by rw [hV2]; simp) (by rw [hV2]; simp)
          (by rw [hV3]; simp) (by rw [hV3]; simp)).1
          (by rw [hV2]; dsimp; rw [hcs]; norm_num)
      det0_pos := fun u _ => by
        obtain ⟨_, hV2, hV3⟩ := sliceTangentVec4_horizonSlicePhi0 M_f a_f v₃ u
        let θ := kerrHorizonAngularVelocity M_f a_f * (u 1 - v₃)
        have hcs : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
        have hz1 : 0 < (Φ₀ (projH4 u)) 1 := hΦ₀_pos (projH4 u)
        exact (kerrIngoingPolarMetric4_angular_pos isNorth hM.le a_f hz1
          (V₂ := sliceTangentVec4 Φ₀ 2 u) (V₃ := sliceTangentVec4 Φ₀ 3 u)
          (by rw [hV2]; simp) (by rw [hV2]; simp)
          (by rw [hV3]; simp) (by rw [hV3]; simp)).2
          (by rw [hV2, hV3]; dsimp; nlinarith [hcs])
      cr_pos := fun u _ => by
        have hsym : (g_K (Φ₀ (projH4 u))).IsSymm :=
          (hvac.lorentzian _ (hΦ₀_pos (projH4 u))).isSymm
        rw [slicePair4_symm hsym, hcov_pair u (basisVec4 1)]
        have hb1 : (basisVec4 1 : Vec4) 1 = 1 := by simp [basisVec4_apply]
        rw [hb1, one_mul]
        have hSig : 0 < kerrSigma a_f rPlus
            (stereoY isNorth (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3)) := by
          unfold kerrSigma; nlinarith [sq_pos_of_pos hrP_pos,
            sq_nonneg (a_f * stereoY isNorth (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3))]
        exact div_pos hSig (mul_pos (mul_pos (by norm_num) hM) hrP_pos)
      orient_pos := fun u _ => by
        obtain ⟨hV1, hV2, hV3⟩ := sliceTangentVec4_horizonSlicePhi0 M_f a_f v₃ u
        let θ := kerrHorizonAngularVelocity M_f a_f * (u 1 - v₃)
        dsimp only
        rw [hV1, hV2, hV3]
        simp only [horizonKillingPolarVec4, mkVec4_zero, mkVec4_two, mkVec4_three]
        nlinarith [Real.cos_sq_add_sin_sq θ]
      covAccel := fun p _ hp0 => by
        have hpp : projH4 p = p := projH4_eq_self hp0
        let z := Φ₀ p
        have hz_eq : z = mkVec4 (p 1) rPlus (z 2) (z 3) := by
          ext i; fin_cases i <;> simp [z, Φ₀, horizonSlicePhi0, ← hrP_def]
        let ξ := horizonKillingPolarVec4 M_f a_f
        have hξ_cd : ContDiff ℝ (⊤ : ℕ∞) ξ := by
          let Ω := kerrHorizonAngularVelocity M_f a_f
          have hfn : ξ = fun w =>
              (1 : ℝ) • basisVec4 0 + (-Ω * w 3) • basisVec4 2 + (Ω * w 2) • basisVec4 3 := by
            ext w i; fin_cases i <;> simp [ξ, horizonKillingPolarVec4, Ω, basisVec4_apply]
          rw [hfn]
          exact ((contDiff_const.add
            ((contDiff_const.mul (coordCLM4 3).contDiff).smul contDiff_const)).add
            ((contDiff_const.mul (coordCLM4 2).contDiff).smul contDiff_const))
        have hV1_p : sliceTangentVec4 Φ₀ 1 p = ξ z := by
          have h1 := (sliceTangentVec4_horizonSlicePhi0 M_f a_f v₃ p).1
          rwa [hpp] at h1
        have hacc_eq : covAccel1Vec4 g_K Φ₀ p = covDerivVec4 g_K ξ ξ z := by
          ext σ
          have hV1_all : (fun u => sliceTangentVec4 Φ₀ 1 u σ) =
              fun u => ξ (Φ₀ (projH4 u)) σ := by
            ext u; exact congr_fun (congr_arg WithLp.ofLp
              (sliceTangentVec4_horizonSlicePhi0 M_f a_f v₃ u).1) σ
          have hd_ξσ : DifferentiableAt ℝ (fun w => ξ w σ) (Φ₀ (projH4 p)) :=
            (((coordCLM4 σ).contDiff.comp hξ_cd).differentiable (by simp) _)
          have hd_Φp : DifferentiableAt ℝ (fun u => Φ₀ (projH4 u)) p :=
            (((contDiff_horizonSlicePhi0 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) M_f a_f v₃).differentiable
              (by simp) _).comp p projH4CLM.differentiableAt)
          have hp_V1 : pderiv4 1 (fun u => sliceTangentVec4 Φ₀ 1 u σ) p =
              ∑ μ : Fin 4, ξ z μ * pderiv4 μ (fun w => ξ w σ) z := by
            rw [hV1_all, pderiv4_comp_vec4 (f := fun w => ξ w σ)
              (Φ := fun u => Φ₀ (projH4 u)) hd_ξσ hd_Φp 1]
            simp only [hpp]
            refine Finset.sum_congr rfl fun μ _ => ?_
            have hJ1 : jacobianMat4 (fun u => Φ₀ (projH4 u)) p μ 1 = ξ z μ := by
              have hfn : (fun u => Φ₀ (projH4 u) μ) = fun u => Φ₀ u μ :=
                funext fun u => congr_fun (congr_arg WithLp.ofLp (horizonSlicePhi0_projH4 M_f a_f v₃ u)) μ
              dsimp [jacobianMat4]; rw [hfn]
              conv_lhs => rw [← hpp]
              change sliceTangentVec4 Φ₀ 1 p μ = ξ z μ
              rw [hV1_p]
            rw [hJ1, mul_comm]
          dsimp [covAccel1Vec4, covDerivVec4]
          simp only [hpp, hV1_p, hp_V1]
          dsimp [z]
        rw [hacc_eq, hV1_p, hz_eq]
        exact covDerivVec4_horizonKillingPolarVec4_on_horizon isNorth hM ha (p 1) (z 2) (z 3) }

/-- **Master Subextremal Kerr Event-Horizon Collar End Theorem**:
Bundles `halfTurnPolar4` invariance, `stereoTransition4` North-South compatibility, full two-chart
`C^k` spacetime metric two-jet matching `MatchesMetricTwoJetAlong4`, and
`MapsEndToSubextremalKerrHorizon4` for the subextremal Kerr event-horizon collar end at `v = v₃`. -/
theorem horizonCollarEnd_spec {k : ℕ} (hk : 3 ≤ k)
    {v_lo v_hi v_lo' v_hi' v₃ δ M_f a_f : ℝ}
    (hδ : 0 < δ) (hlo : v_lo ≤ v₃ - δ) (hhi : v₃ + δ ≤ v_hi)
    (hlo' : v_lo' ≤ v₃ - δ) (hhi' : v₃ + δ ≤ v_hi')
    (hM : 0 < M_f) (ha : |a_f| ≤ M_f)
    {w1_init w2_init : Bool → Vec4 → ℝ}
    (hw1 : ∀ b : Bool,
      ContDiffOn ℝ (((k + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) (w1_init b) (cylH4 v_lo v_hi))
    (hw2 : ∀ b : Bool,
      ContDiffOn ℝ (((k + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (w2_init b) (cylH4 v_lo v_hi))
    (hw1_ht : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 → w 1 = v₃ →
      w1_init b (halfTurnPolar4 w) = w1_init b w)
    (hw2_ht : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 → w 1 = v₃ →
      w2_init b (halfTurnPolar4 w) = w2_init b w)
    (hw1_st : ∀ w ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ), w 0 = 0 → w 1 = v₃ →
      w1_init true w = w1_init false (stereoTransition4 w))
    (hw2_st : ∀ w ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ), w 0 = 0 → w 1 = v₃ →
      w2_init true w = w2_init false (stereoTransition4 w)) :
    let hv₃ : v₃ ∈ Ioo v_lo v_hi := ⟨by linarith, by linarith⟩
    let hS := fun b => horizonOutgoingSliceData4 hv₃ hM ha b
    let Φ₃ := fun b => doubleNullCubicCollarPhi4 (hS b) (hw1 b) (w2_init b)
    let J₃ := fun b => doubleNullCubicCollarJet4 (hS b) (hw1 b) (w2_init b)
    (∀ b : Bool,
      ContDiffOn ℝ (((k + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (Φ₃ b) (cylH4 v_lo v_hi) ∧
      JetDataContDiffOn4 (k + 4) v_lo v_hi (J₃ b) ∧
      JetDataProjInvOn4 (cylH4 v_lo v_hi) (J₃ b)) ∧
    (∀ b : Bool,
      (∀ w ∈ cylH4 v_lo v_hi,
        (J₃ b).Ω₀ (halfTurnPolar4 w) = (J₃ b).Ω₀ w ∧
        (J₃ b).g22 (halfTurnPolar4 w) = (J₃ b).g22 w ∧
        (J₃ b).g23 (halfTurnPolar4 w) = (J₃ b).g23 w ∧
        (J₃ b).g33 (halfTurnPolar4 w) = (J₃ b).g33 w) ∧
      (∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 → w 1 = v₃ →
        -(J₃ b).b12 (halfTurnPolar4 w) = (J₃ b).b12 w ∧
        -(J₃ b).b13 (halfTurnPolar4 w) = (J₃ b).b13 w ∧
        (J₃ b).k22 (halfTurnPolar4 w) = (J₃ b).k22 w ∧
        (J₃ b).k23 (halfTurnPolar4 w) = (J₃ b).k23 w ∧
        (J₃ b).k33 (halfTurnPolar4 w) = (J₃ b).k33 w ∧
        (J₃ b).w1 (halfTurnPolar4 w) = (J₃ b).w1 w ∧
        (J₃ b).h22 (halfTurnPolar4 w) = (J₃ b).h22 w ∧
        (J₃ b).h23 (halfTurnPolar4 w) = (J₃ b).h23 w ∧
        (J₃ b).w2 (halfTurnPolar4 w) = (J₃ b).w2 w)) ∧
    (let J' := stereoPullbackJetData4 (J₃ false);
      (∀ w ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ),
        (J₃ true).Ω₀ w = J'.Ω₀ w ∧ (J₃ true).g22 w = J'.g22 w ∧
        (J₃ true).g23 w = J'.g23 w ∧ (J₃ true).g33 w = J'.g33 w) ∧
      (∀ w ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ), w 0 = 0 → w 1 = v₃ →
        (J₃ true).b12 w = J'.b12 w ∧ (J₃ true).b13 w = J'.b13 w ∧
        (J₃ true).k22 w = J'.k22 w ∧ (J₃ true).k23 w = J'.k23 w ∧
        (J₃ true).k33 w = J'.k33 w ∧
        (J₃ true).w1 w = J'.w1 w ∧
        (J₃ true).h22 w = J'.h22 w ∧ (J₃ true).h23 w = J'.h23 w ∧
        (J₃ true).w2 w = J'.w2 w)) ∧
    MapsEndToSubextremalKerrHorizon4 v₃ δ M_f a_f Φ₃ ∧
    (∀ {J_bridge : Bool → DoubleNullJetData4},
      (∀ b : Bool, JetDataContDiffOn4 3 v_lo' v_hi' (J_bridge b)) →
      (∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', 0 < (J_bridge b).Ω₀ w) →
      (∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', 0 < (J_bridge b).g22 w) →
      (∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi',
        0 < (J_bridge b).g22 w * (J_bridge b).g33 w - ((J_bridge b).g23 w) ^ 2) →
      (∀ b : Bool, JetDataProjInvOn4 (cylH4 v_lo' v_hi') (J_bridge b)) →
      (∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', w 0 = 0 →
        ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 (J_bridge b)) w μ ν = 0) →
      (∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', w 0 = 0 →
        pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 (J_bridge b)) u 2 2) w = 0 ∧
        pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 (J_bridge b)) u 2 3) w = 0 ∧
        pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 (J_bridge b)) u 0 1) w = 0) →
      (∀ (b : Bool), ∀ w ∈ cylH4 (v₃ - δ) (v₃ + δ),
        (J_bridge b).Ω₀ w = (J₃ b).Ω₀ w ∧ (J_bridge b).g22 w = (J₃ b).g22 w ∧
        (J_bridge b).g23 w = (J₃ b).g23 w ∧ (J_bridge b).g33 w = (J₃ b).g33 w) →
      (∀ (b : Bool), ∀ w ∈ cylH4 (v₃ - δ) (v₃ + δ), w 0 = 0 → w 1 = v₃ →
        (J_bridge b).b12 w = (J₃ b).b12 w ∧ (J_bridge b).b13 w = (J₃ b).b13 w ∧
        (J_bridge b).k22 w = (J₃ b).k22 w ∧ (J_bridge b).k23 w = (J₃ b).k23 w ∧
        (J_bridge b).k33 w = (J₃ b).k33 w ∧
        (J_bridge b).w1 w = (J₃ b).w1 w ∧
        (J_bridge b).h22 w = (J₃ b).h22 w ∧ (J_bridge b).h23 w = (J₃ b).h23 w ∧
        (J_bridge b).w2 w = (J₃ b).w2 w) →
      MatchesMetricTwoJetAlong4 k v₃ δ
        (fun b => jetDoubleNullMetric4 (J_bridge b))
        (fun b => kerrIngoingPolarMetric4 b M_f a_f)
        (fun b => jetDoubleNullDomain4 v_lo' v_hi' (J_bridge b))
        (fun _ => kerrPositiveRadiusDomain4)
        Φ₃) := by
  intro hv₃ hS Φ₃ J₃
  let U_T_tgt : Set Vec4 := {y ∈ kerrPositiveRadiusDomain4 | (y 2) ^ 2 + (y 3) ^ 2 ≠ 0}
  have hUT_tgt_open : IsOpen U_T_tgt :=
    isOpen_kerrPositiveRadiusDomain4.inter
      (isOpen_ne_fun (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2))
        continuous_const)
  refine ⟨fun b => contDiffOn_doubleNullCubicCollar4 (hS b) (hw1 b) (hw2 b),
    fun b => doubleNullCubicCollarJet4_halfTurn_compat (hS b)
      (fun y hy => by have hy1 : 0 < y 1 := hy; show 0 < (halfTurnPolar4 y) 1; simpa [halfTurnPolar4] using hy1)
      (fun y _ => pullback_halfTurnPolar4_kerrIngoingPolarMetric4 b M_f a_f y)
      (fun w _ => horizonSlicePhi0_halfTurnPolar4 M_f a_f v₃ w)
      (hw1 b) (hw2 b) (hw1_ht b) (hw2_ht b),
    doubleNullCubicCollarJet4_stereoTransition_compat hS
      hUT_tgt_open (fun _ hy => hy.2)
      (fun y hy => by have hy1 : 0 < y 1 := hy.1; show 0 < (stereoTransition4 y) 1; simpa [stereoTransition4] using hy1)
      (fun w hw => ⟨by show 0 < (horizonSlicePhi0 M_f a_f v₃ w) 1
                       simp [horizonSlicePhi0, kerrOuterHorizonRadius_pos hM],
                    by rw [horizonSlicePhi0_sq_sum]; exact ne_of_gt (by linarith [hw.2])⟩)
      (fun y hy => pullback_stereoTransition4_kerrIngoingPolarMetric4 M_f a_f hy.2)
      (fun w hw => horizonSlicePhi0_stereoTransition4 M_f a_f v₃ (ne_of_gt (by linarith [hw.2])))
      hw1 hw2 hw1_st hw2_st,
    ?_,
    fun hJb3 hΩb hg22b hdetb hprojb hRicb hdRicb hst0 hini =>
      matchesMetricTwoJetAlong4_of_doubleNullCubicCollar hk hδ hlo hhi hlo' hhi' hS
        (fun z _ _ hz14 _ => (horizonSlicePhi0_stereoTransition4 M_f a_f v₃
          (ne_of_gt (by linarith))).symm)
        hw1 hw2 hJb3 hΩb hg22b hdetb hprojb hRicb hdRicb hst0 hini⟩
  -- Verify `MapsEndToSubextremalKerrHorizon4 v₃ δ M_f a_f Φ₃`:
  intro b v X Y hv hXY
  let z := mkVec4 0 v X Y
  have habs := abs_lt.mp hv
  have hz_cyl : z ∈ cylH4 v_lo v_hi :=
    ⟨⟨by show v_lo < v; linarith, by show v < v_hi; linarith⟩, by simpa [z] using hXY⟩
  have hz0 : z 0 = 0 := by simp [z]
  have hosc := doubleNullCubicCollar_osculation_at (hS b) (hw1 b) (hw2 b) hz_cyl hz0
  have hΦz : Φ₃ b z = horizonSlicePhi0 M_f a_f v₃ z := hosc.1
  refine ⟨?_, ?_, ?_, fun μ => ?_⟩
  · show (Φ₃ b z) 0 = v; rw [hΦz]; simp [horizonSlicePhi0, z]
  · show (Φ₃ b z) 1 = kerrOuterHorizonRadius M_f a_f; rw [hΦz]; simp [horizonSlicePhi0]
  · intro hv_eq
    show Φ₃ b z = mkVec4 v₃ (kerrOuterHorizonRadius M_f a_f) X Y
    rw [hΦz]; subst hv_eq
    ext i; fin_cases i <;> simp [horizonSlicePhi0, z]
  · show jacobianMat4 (Φ₃ b) z μ 1 = horizonKillingPolarVec4 M_f a_f (Φ₃ b z) μ
    dsimp [jacobianMat4]
    rw [hosc.2.2.1 1 (by decide) μ,
      (sliceTangentVec4_horizonSlicePhi0 M_f a_f v₃ z).1,
      projH4_eq_self hz0, ← hΦz]

/-! ### 4. Parametric `C^∞` Geodesic-Flow Boyer–Lindquist Initial End `Φ₁` (`v = v₁`) -/

/-! #### 4A. Outgoing Null Generator on Any Exterior Boyer–Lindquist Sphere (`0 ≤ M₁`, `|a₁| ≤ M₁`) -/

lemma kerrOuterHorizonRadius_nonneg {M : ℝ} (hM : 0 ≤ M) (a : ℝ) :
    0 ≤ kerrOuterHorizonRadius M a := by
  unfold kerrOuterHorizonRadius
  linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]

lemma pos_of_gt_kerrOuterHorizonRadius {M a r : ℝ} (hM : 0 ≤ M)
    (hr : kerrOuterHorizonRadius M a < r) : 0 < r :=
  lt_of_le_of_lt (kerrOuterHorizonRadius_nonneg hM a) hr

lemma kerrDelta_pos_of_gt_outerHorizonRadius {M a r : ℝ}
    (hM : 0 ≤ M) (ha : |a| ≤ M) (hr : kerrOuterHorizonRadius M a < r) :
    0 < kerrDelta M a r := by
  have hdisc : 0 ≤ M ^ 2 - a ^ 2 := by
    have ha2 : a ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM])
    linarith
  set s := Real.sqrt (M ^ 2 - a ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt hdisc
  have hr_plus : M + s < r := hr
  have hr_minus : M - s < r := by linarith
  have hfac : kerrDelta M a r = (r - (M + s)) * (r - (M - s)) := by
    unfold kerrDelta
    linear_combination hs_sq
  rw [hfac]
  exact mul_pos (by linarith) (by linarith)

/-- Boyer–Lindquist azimuthal metric polynomial `A(M, a, r, y) = (r² + a²)² - a² Δ(M, a, r) (1 - y²)`. -/
def kerrBL_A (M a r y : ℝ) : ℝ :=
  (r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a r * (1 - y ^ 2)

lemma kerrBL_A_eq (M a r y : ℝ) :
    kerrBL_A M a r y =
      (r ^ 2 + a ^ 2) * kerrSigma a r y + 2 * M * r * a ^ 2 * (1 - y ^ 2) := by
  unfold kerrBL_A kerrDelta kerrSigma
  ring

lemma stereoY_sq_le_one (isNorth : Bool) (X Y : ℝ) :
    (stereoY isNorth X Y) ^ 2 ≤ 1 := by
  have h := one_sub_stereoY_sq isNorth X Y
  have hnonneg : 0 ≤ 4 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 2 := by positivity
  linarith

lemma kerrBL_A_ge_pow4 (isNorth : Bool) {M r : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r) (a X Y : ℝ) :
    r ^ 4 ≤ kerrBL_A M a r (stereoY isNorth X Y) := by
  rw [kerrBL_A_eq]
  unfold kerrSigma
  have hy2 : 0 ≤ 1 - (stereoY isNorth X Y) ^ 2 := by linarith [stereoY_sq_le_one isNorth X Y]
  have hterm2 : 0 ≤ 2 * M * r * a ^ 2 * (1 - (stereoY isNorth X Y) ^ 2) := by positivity
  have hterm1 : r ^ 4 ≤ (r ^ 2 + a ^ 2) * (r ^ 2 + a ^ 2 * (stereoY isNorth X Y) ^ 2) := by
    nlinarith [sq_nonneg r, sq_nonneg a, sq_nonneg (a * stereoY isNorth X Y)]
  linarith

lemma kerrBL_A_pos (isNorth : Bool) {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (a X Y : ℝ) :
    0 < kerrBL_A M a r (stereoY isNorth X Y) :=
  lt_of_lt_of_le (pow_pos hr 4) (kerrBL_A_ge_pow4 isNorth hM (le_of_lt hr) a X Y)

/-- Outgoing radial velocity `ṙ = Δ₁ / (r₁² + a₁² + √A₁) > 0` at `{v_K = vK₁, r = r₁}` in ingoing Kerr
coordinates (reduces cleanly to `ṙ = 1 / 2` at flat Minkowski `M₁ = a₁ = 0`). -/
def blOutgoingRdot (isNorth : Bool) (M₁ a₁ r₁ X Y : ℝ) : ℝ :=
  let y := stereoY isNorth X Y
  kerrDelta M₁ a₁ r₁ / (r₁ ^ 2 + a₁ ^ 2 + Real.sqrt (kerrBL_A M₁ a₁ r₁ y))

/-- Outgoing azimuthal velocity `φ̇ = a₁ (2 M₁ r₁ + Σ₁ ṙ) / A₁` ensuring `g_K(L₀, ∂_X) = g_K(L₀, ∂_Y) = 0`. -/
def blOutgoingPhidot (isNorth : Bool) (M₁ a₁ r₁ X Y : ℝ) : ℝ :=
  let y := stereoY isNorth X Y
  (2 * M₁ * a₁ * r₁ + a₁ * kerrSigma a₁ r₁ y * blOutgoingRdot isNorth M₁ a₁ r₁ X Y) /
    kerrBL_A M₁ a₁ r₁ y

/-- Smooth outgoing null generator `L₀ = ∂_v + ṙ ∂_r + φ̇ (-Y ∂_X + X ∂_Y)` orthogonal to the
Boyer–Lindquist coordinate sphere `{v_K = vK₁, r = r₁}` across both stereographic charts. -/
def blOutgoingNullVec4 (isNorth : Bool) (M₁ a₁ r₁ X Y : ℝ) : Vec4 :=
  let rdot := blOutgoingRdot isNorth M₁ a₁ r₁ X Y
  let phidot := blOutgoingPhidot isNorth M₁ a₁ r₁ X Y
  mkVec4 1 rdot (-phidot * Y) (phidot * X)

lemma blOutgoingRdot_pos (isNorth : Bool) {M₁ a₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (ha₁ : |a₁| ≤ M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁ < r₁) (X Y : ℝ) :
    0 < blOutgoingRdot isNorth M₁ a₁ r₁ X Y := by
  unfold blOutgoingRdot
  have hr_pos := pos_of_gt_kerrOuterHorizonRadius hM₁ hr₁
  have hΔ := kerrDelta_pos_of_gt_outerHorizonRadius hM₁ ha₁ hr₁
  have hA := kerrBL_A_pos isNorth hM₁ hr_pos a₁ X Y
  have hden : 0 < r₁ ^ 2 + a₁ ^ 2 + Real.sqrt (kerrBL_A M₁ a₁ r₁ (stereoY isNorth X Y)) := by
    nlinarith [sq_pos_of_pos hr_pos, sq_nonneg a₁, Real.sqrt_pos.mpr hA]
  exact div_pos hΔ hden

lemma contDiff_stereoY_pair {n : WithTop ℕ∞} (isNorth : Bool) :
    ContDiff ℝ n (fun XY : ℝ × ℝ => stereoY isNorth XY.1 XY.2) := by
  unfold stereoY
  refine (contDiff_const.mul (contDiff_const.sub ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))).div
    (contDiff_const.add ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))) ?_
  intro XY
  exact one_add_sq_add_sq_ne_zero XY.1 XY.2

lemma contDiff_blOutgoingNullVec4 {n : WithTop ℕ∞} (isNorth : Bool) {M₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (hr₁ : 0 < r₁) (a₁ : ℝ) :
    ContDiff ℝ n (fun XY : ℝ × ℝ => blOutgoingNullVec4 isNorth M₁ a₁ r₁ XY.1 XY.2) := by
  have hy : ContDiff ℝ n (fun XY : ℝ × ℝ => stereoY isNorth XY.1 XY.2) :=
    contDiff_stereoY_pair isNorth
  have hSig : ContDiff ℝ n (fun XY : ℝ × ℝ => kerrSigma a₁ r₁ (stereoY isNorth XY.1 XY.2)) := by
    unfold kerrSigma
    exact contDiff_const.add (contDiff_const.mul (hy.pow 2))
  have hA : ContDiff ℝ n (fun XY : ℝ × ℝ => kerrBL_A M₁ a₁ r₁ (stereoY isNorth XY.1 XY.2)) := by
    unfold kerrBL_A
    exact contDiff_const.sub (contDiff_const.mul (contDiff_const.sub (hy.pow 2)))
  have hA_ne : ∀ XY : ℝ × ℝ, kerrBL_A M₁ a₁ r₁ (stereoY isNorth XY.1 XY.2) ≠ 0 :=
    fun XY => ne_of_gt (kerrBL_A_pos isNorth hM₁ hr₁ a₁ XY.1 XY.2)
  have hsqA : ContDiff ℝ n
      (fun XY : ℝ × ℝ => Real.sqrt (kerrBL_A M₁ a₁ r₁ (stereoY isNorth XY.1 XY.2))) :=
    hA.sqrt hA_ne
  have hrdot : ContDiff ℝ n (fun XY : ℝ × ℝ => blOutgoingRdot isNorth M₁ a₁ r₁ XY.1 XY.2) := by
    unfold blOutgoingRdot
    refine contDiff_const.div (contDiff_const.add hsqA) fun XY => ne_of_gt ?_
    nlinarith [sq_pos_of_pos hr₁, sq_nonneg a₁,
      Real.sqrt_pos.mpr (kerrBL_A_pos isNorth hM₁ hr₁ a₁ XY.1 XY.2)]
  have hphidot : ContDiff ℝ n (fun XY : ℝ × ℝ => blOutgoingPhidot isNorth M₁ a₁ r₁ XY.1 XY.2) := by
    unfold blOutgoingPhidot
    exact (contDiff_const.add ((contDiff_const.mul hSig).mul hrdot)).div hA hA_ne
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simpa [blOutgoingNullVec4] using (contDiff_const : ContDiff ℝ n fun _ : ℝ × ℝ => (1 : ℝ))
  · simpa [blOutgoingNullVec4] using hrdot
  · simpa [blOutgoingNullVec4] using hphidot.neg.mul contDiff_snd
  · simpa [blOutgoingNullVec4] using hphidot.mul contDiff_fst

/-- Exact covector components `(g_K(z) * L₀)_α` at `z = (vK₁, r₁, X, Y)`:
the angular components `α = 2, 3` vanish identically, `(g_K * L₀)_1 = Σ₁ / √A₁ > 0`, and
`L₀ᵀ g_K L₀ = 0` across both stereographic charts (including the poles and flat Minkowski `M₁ = a₁ = 0`). -/
lemma blOutgoingNull_pairings (isNorth : Bool) {M₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (hr₁ : 0 < r₁) (a₁ vK₁ X Y : ℝ) :
    let z := mkVec4 vK₁ r₁ X Y
    let g := kerrIngoingPolarMetric4 isNorth M₁ a₁ z
    let L₀ := blOutgoingNullVec4 isNorth M₁ a₁ r₁ X Y
    let y := stereoY isNorth X Y
    bilinForm4 g L₀ L₀ = 0 ∧
    bilinForm4 g L₀ (basisVec4 2) = 0 ∧
    bilinForm4 g L₀ (basisVec4 3) = 0 ∧
    bilinForm4 g (basisVec4 1) L₀ = kerrSigma a₁ r₁ y / Real.sqrt (kerrBL_A M₁ a₁ r₁ y) := by
  intro z g L₀ y
  have hA_pos : 0 < kerrBL_A M₁ a₁ r₁ y := kerrBL_A_pos isNorth hM₁ hr₁ a₁ X Y
  have hA_ne : kerrBL_A M₁ a₁ r₁ y ≠ 0 := ne_of_gt hA_pos
  set sqA := Real.sqrt (kerrBL_A M₁ a₁ r₁ y)
  have hsqA_pos : 0 < sqA := Real.sqrt_pos.mpr hA_pos
  have hsqA_ne : sqA ≠ 0 := ne_of_gt hsqA_pos
  have hsqA_sq : sqA ^ 2 = kerrBL_A M₁ a₁ r₁ y := Real.sq_sqrt (le_of_lt hA_pos)
  have hSig_pos : 0 < kerrSigma a₁ r₁ y := by
    unfold kerrSigma; nlinarith [sq_pos_of_pos hr₁, sq_nonneg (a₁ * y)]
  have hSig_ne : kerrSigma a₁ r₁ y ≠ 0 := ne_of_gt hSig_pos
  have hp_ne : 1 + (X ^ 2 + Y ^ 2) ≠ 0 := one_add_sq_add_sq_ne_zero X Y
  have hden_pos : 0 < r₁ ^ 2 + a₁ ^ 2 + sqA := by
    nlinarith [sq_pos_of_pos hr₁, sq_nonneg a₁, hsqA_pos]
  have hden_ne : r₁ ^ 2 + a₁ ^ 2 + sqA ≠ 0 := ne_of_gt hden_pos
  set rdot := blOutgoingRdot isNorth M₁ a₁ r₁ X Y with hrdot_eq
  set phidot := blOutgoingPhidot isNorth M₁ a₁ r₁ X Y with hphidot_eq
  have hrdot_def : rdot = kerrDelta M₁ a₁ r₁ / (r₁ ^ 2 + a₁ ^ 2 + sqA) := rfl
  have hphidot_def : phidot = (2 * M₁ * a₁ * r₁ + a₁ * kerrSigma a₁ r₁ y * rdot) /
      kerrBL_A M₁ a₁ r₁ y := rfl
  -- Key azimuthal orthogonality relation `H03 + rdot * H13 + phidot * H33 = 0`:
  have hazim : (-2 * M₁ * a₁ * r₁ / kerrSigma a₁ r₁ y) + rdot * (-a₁) +
      phidot * (((r₁ ^ 2 + a₁ ^ 2) ^ 2 - a₁ ^ 2 * kerrDelta M₁ a₁ r₁ * (1 - y ^ 2)) /
        kerrSigma a₁ r₁ y) = 0 := by
    have hA_unfold : (r₁ ^ 2 + a₁ ^ 2) ^ 2 - a₁ ^ 2 * kerrDelta M₁ a₁ r₁ * (1 - y ^ 2) =
        kerrBL_A M₁ a₁ r₁ y := rfl
    rw [hA_unfold, hphidot_def]
    field_simp [hSig_ne, hA_ne]
    ring
  have hgz : g =
      let p := 1 + (X ^ 2 + Y ^ 2)
      let D := kerrIngoingPolarData4 M₁ a₁
      let Q := if isNorth then D.Qpos r₁ y else D.Qneg r₁ y
      !![D.F00 r₁ y, 1, (-4 * Y * D.H03 r₁ y) / p ^ 2, (4 * X * D.H03 r₁ y) / p ^ 2;
         1, 0, (-4 * Y * D.H13 r₁ y) / p ^ 2, (4 * X * D.H13 r₁ y) / p ^ 2;
         (-4 * Y * D.H03 r₁ y) / p ^ 2, (-4 * Y * D.H13 r₁ y) / p ^ 2,
           (4 / p ^ 2) * (D.H33 r₁ y + (2 * X ^ 2 / p) * Q), (8 * X * Y / p ^ 3) * Q;
         (4 * X * D.H03 r₁ y) / p ^ 2, (4 * X * D.H13 r₁ y) / p ^ 2,
           (8 * X * Y / p ^ 3) * Q, (4 / p ^ 2) * (D.H33 r₁ y + (2 * Y ^ 2 / p) * Q)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [g, z, y, kerrIngoingPolarMetric4, stereoSym2OfPolarData4] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three] <;>
      simp [kerrIngoingPolarData4]
  have hL2 : bilinForm4 g L₀ (basisVec4 2) = 0 := by
    rw [hgz]
    unfold bilinForm4
    simp only [L₀, blOutgoingNullVec4, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
      basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, ← hrdot_eq, ← hphidot_eq, mul_zero, mul_one, one_mul, zero_mul, add_zero, zero_add]
    dsimp only [kerrIngoingPolarData4]
    set P := 1 + (X ^ 2 + Y ^ 2)
    set Q := if isNorth
      then -((1 + y) * a₁ ^ 2 * (kerrSigma a₁ r₁ y + 2 * M₁ * r₁)) / kerrSigma a₁ r₁ y
      else -((1 - y) * a₁ ^ 2 * (kerrSigma a₁ r₁ y + 2 * M₁ * r₁)) / kerrSigma a₁ r₁ y
    have hlin : (-4 * Y * (-2 * M₁ * a₁ * r₁ / kerrSigma a₁ r₁ y)) / P ^ 2 +
        (-4 * Y * (-a₁)) / P ^ 2 * rdot +
        4 / P ^ 2 * (((r₁ ^ 2 + a₁ ^ 2) ^ 2 - a₁ ^ 2 * kerrDelta M₁ a₁ r₁ * (1 - y ^ 2)) /
          kerrSigma a₁ r₁ y + 2 * X ^ 2 / P * Q) * (-phidot * Y) +
        8 * X * Y / P ^ 3 * Q * (phidot * X) =
        (-4 * Y / P ^ 2) * ((-2 * M₁ * a₁ * r₁ / kerrSigma a₁ r₁ y) + rdot * (-a₁) +
          phidot * (((r₁ ^ 2 + a₁ ^ 2) ^ 2 - a₁ ^ 2 * kerrDelta M₁ a₁ r₁ * (1 - y ^ 2)) /
            kerrSigma a₁ r₁ y)) := by
      field_simp [hp_ne]; ring
    rw [hlin, hazim, mul_zero]
  have hL3 : bilinForm4 g L₀ (basisVec4 3) = 0 := by
    rw [hgz]
    unfold bilinForm4
    simp only [L₀, blOutgoingNullVec4, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
      basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, ← hrdot_eq, ← hphidot_eq, mul_zero, mul_one, one_mul, zero_mul, add_zero, zero_add]
    dsimp only [kerrIngoingPolarData4]
    set P := 1 + (X ^ 2 + Y ^ 2)
    set Q := if isNorth
      then -((1 + y) * a₁ ^ 2 * (kerrSigma a₁ r₁ y + 2 * M₁ * r₁)) / kerrSigma a₁ r₁ y
      else -((1 - y) * a₁ ^ 2 * (kerrSigma a₁ r₁ y + 2 * M₁ * r₁)) / kerrSigma a₁ r₁ y
    have hlin : (4 * X * (-2 * M₁ * a₁ * r₁ / kerrSigma a₁ r₁ y)) / P ^ 2 +
        (4 * X * (-a₁)) / P ^ 2 * rdot +
        8 * X * Y / P ^ 3 * Q * (-phidot * Y) +
        4 / P ^ 2 * (((r₁ ^ 2 + a₁ ^ 2) ^ 2 - a₁ ^ 2 * kerrDelta M₁ a₁ r₁ * (1 - y ^ 2)) /
          kerrSigma a₁ r₁ y + 2 * Y ^ 2 / P * Q) * (phidot * X) =
        (4 * X / P ^ 2) * ((-2 * M₁ * a₁ * r₁ / kerrSigma a₁ r₁ y) + rdot * (-a₁) +
          phidot * (((r₁ ^ 2 + a₁ ^ 2) ^ 2 - a₁ ^ 2 * kerrDelta M₁ a₁ r₁ * (1 - y ^ 2)) /
            kerrSigma a₁ r₁ y)) := by
      field_simp [hp_ne]; ring
    rw [hlin, hazim, mul_zero]
  have hs2 : 4 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 2 = 1 - y ^ 2 :=
    (one_sub_stereoY_sq isNorth X Y).symm
  have hcr : bilinForm4 g (basisVec4 1) L₀ = kerrSigma a₁ r₁ y / sqA := by
    rw [hgz]
    unfold bilinForm4
    simp only [L₀, blOutgoingNullVec4, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
      basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, ← hrdot_eq, ← hphidot_eq, mul_zero, mul_one, one_mul, zero_mul, add_zero, zero_add]
    dsimp only [kerrIngoingPolarData4]
    have h1 : 1 + (-4 * Y * -a₁) / (1 + (X ^ 2 + Y ^ 2)) ^ 2 * (-phidot * Y) +
        4 * X * -a₁ / (1 + (X ^ 2 + Y ^ 2)) ^ 2 * (phidot * X) =
        1 - a₁ * (4 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) * phidot := by
      field_simp [hp_ne]; ring
    rw [h1, hs2, hphidot_def, hrdot_def]
    have hA_rel := kerrBL_A_eq M₁ a₁ r₁ y
    have hA_def : kerrBL_A M₁ a₁ r₁ y =
        (r₁ ^ 2 + a₁ ^ 2) ^ 2 - a₁ ^ 2 * kerrDelta M₁ a₁ r₁ * (1 - y ^ 2) := rfl
    apply sub_eq_zero.mp
    field_simp [hA_ne, hden_ne, hsqA_ne]
    linear_combination
      (kerrSigma a₁ r₁ y * (r₁ ^ 2 + a₁ ^ 2)) * hsqA_sq +
      (sqA * (r₁ ^ 2 + a₁ ^ 2 + sqA)) * hA_rel +
      (-kerrSigma a₁ r₁ y * sqA) * hA_def
  have hsym : g.IsSymm := by
    ext i j; rw [hgz]; fin_cases i <;> fin_cases j <;> rfl
  have hL00 : bilinForm4 g L₀ L₀ = 0 := by
    have hdecomp : L₀ = basisVec4 0 + rdot • basisVec4 1 +
        (-phidot * Y) • basisVec4 2 + (phidot * X) • basisVec4 3 := by
      ext i; fin_cases i <;> simp [L₀, blOutgoingNullVec4, ← hrdot_eq, ← hphidot_eq, basisVec4_apply]
    have hbilin_add_r : ∀ A B C : Vec4, bilinForm4 g A (B + C) = bilinForm4 g A B + bilinForm4 g A C := by
      intro A B C; unfold bilinForm4
      simp only [PiLp.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ => by ring
    have hbilin_smul_r : ∀ A B : Vec4, ∀ c : ℝ, bilinForm4 g A (c • B) = c * bilinForm4 g A B := by
      intro A B c; unfold bilinForm4
      simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    have hL1 : bilinForm4 g L₀ (basisVec4 1) = kerrSigma a₁ r₁ y / sqA := by
      unfold bilinForm4 at hcr ⊢
      calc ∑ i : Fin 4, ∑ j : Fin 4, g i j * L₀ i * basisVec4 1 j
          = ∑ j : Fin 4, ∑ i : Fin 4, g i j * L₀ i * basisVec4 1 j := Finset.sum_comm
        _ = ∑ j : Fin 4, ∑ i : Fin 4, g j i * basisVec4 1 j * L₀ i :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
              rw [hsym.apply j i]; ring
        _ = kerrSigma a₁ r₁ y / sqA := hcr
    have hL0 : bilinForm4 g L₀ (basisVec4 0) =
        -(1 - 2 * M₁ * r₁ / kerrSigma a₁ r₁ y) + rdot +
          (1 - y ^ 2) * (-2 * M₁ * a₁ * r₁ / kerrSigma a₁ r₁ y) * phidot := by
      rw [hgz]
      unfold bilinForm4
      simp only [L₀, blOutgoingNullVec4, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
        basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, ← hrdot_eq, ← hphidot_eq, mul_zero, mul_one, one_mul, zero_mul, add_zero, zero_add]
      dsimp only [kerrIngoingPolarData4]
      have h0 : -(1 - 2 * M₁ * r₁ / kerrSigma a₁ r₁ y) + rdot +
          (-4 * Y * (-2 * M₁ * a₁ * r₁ / kerrSigma a₁ r₁ y)) / (1 + (X ^ 2 + Y ^ 2)) ^ 2 * (-phidot * Y) +
          4 * X * (-2 * M₁ * a₁ * r₁ / kerrSigma a₁ r₁ y) / (1 + (X ^ 2 + Y ^ 2)) ^ 2 * (phidot * X) =
          -(1 - 2 * M₁ * r₁ / kerrSigma a₁ r₁ y) + rdot +
            (4 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) *
              (-2 * M₁ * a₁ * r₁ / kerrSigma a₁ r₁ y) * phidot := by
        field_simp [hp_ne]; ring
      rw [h0, hs2]
    calc bilinForm4 g L₀ L₀
        = bilinForm4 g L₀ (basisVec4 0 + rdot • basisVec4 1 +
            (-phidot * Y) • basisVec4 2 + (phidot * X) • basisVec4 3) := by
          conv_rhs => rw [← hdecomp]
      _ = bilinForm4 g L₀ (basisVec4 0) + rdot * bilinForm4 g L₀ (basisVec4 1) +
            (-phidot * Y) * bilinForm4 g L₀ (basisVec4 2) +
            (phidot * X) * bilinForm4 g L₀ (basisVec4 3) := by
          rw [hbilin_add_r, hbilin_add_r, hbilin_add_r, hbilin_smul_r, hbilin_smul_r, hbilin_smul_r]
      _ = 0 := by
          rw [hL0, hL1, hL2, hL3, mul_zero, mul_zero, add_zero, add_zero, hphidot_def, hrdot_def]
          have hSig_def : kerrSigma a₁ r₁ y = r₁ ^ 2 + a₁ ^ 2 * y ^ 2 := rfl
          have hΔ_def : kerrDelta M₁ a₁ r₁ = r₁ ^ 2 - 2 * M₁ * r₁ + a₁ ^ 2 := rfl
          have hA_def : kerrBL_A M₁ a₁ r₁ y =
              (r₁ ^ 2 + a₁ ^ 2) ^ 2 - a₁ ^ 2 * (r₁ ^ 2 - 2 * M₁ * r₁ + a₁ ^ 2) * (1 - y ^ 2) := rfl
          have hsq2 : sqA ^ 2 =
              (r₁ ^ 2 + a₁ ^ 2) ^ 2 - a₁ ^ 2 * (r₁ ^ 2 - 2 * M₁ * r₁ + a₁ ^ 2) * (1 - y ^ 2) := by
            rw [hsqA_sq, hA_def]
          have hsq3 : sqA ^ 3 = sqA *
              ((r₁ ^ 2 + a₁ ^ 2) ^ 2 - a₁ ^ 2 * (r₁ ^ 2 - 2 * M₁ * r₁ + a₁ ^ 2) * (1 - y ^ 2)) := by
            rw [show sqA ^ 3 = sqA * sqA ^ 2 by ring, hsq2]
          have hsq4 : sqA ^ 4 =
              ((r₁ ^ 2 + a₁ ^ 2) ^ 2 - a₁ ^ 2 * (r₁ ^ 2 - 2 * M₁ * r₁ + a₁ ^ 2) * (1 - y ^ 2)) ^ 2 := by
            rw [show sqA ^ 4 = (sqA ^ 2) ^ 2 by ring, hsq2]
          apply sub_eq_zero.mp
          field_simp [hSig_ne, hA_ne, hden_ne, hsqA_ne]
          rw [hSig_def, hΔ_def, hA_def]
          ring_nf
          simp only [hsq4, hsq3, hsq2]
          ring
  exact ⟨hL00, hL2, hL3, hcr⟩

lemma blOutgoingNull_cr_pos (isNorth : Bool) {M₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (hr₁ : 0 < r₁) (a₁ vK₁ X Y : ℝ) :
    0 < bilinForm4 (kerrIngoingPolarMetric4 isNorth M₁ a₁ (mkVec4 vK₁ r₁ X Y))
          (basisVec4 1) (blOutgoingNullVec4 isNorth M₁ a₁ r₁ X Y) := by
  rw [(blOutgoingNull_pairings isNorth hM₁ hr₁ a₁ vK₁ X Y).2.2.2]
  have hSig : 0 < kerrSigma a₁ r₁ (stereoY isNorth X Y) := by
    unfold kerrSigma; nlinarith [sq_pos_of_pos hr₁, sq_nonneg (a₁ * stereoY isNorth X Y)]
  exact div_pos hSig (Real.sqrt_pos.mpr (kerrBL_A_pos isNorth hM₁ hr₁ a₁ X Y))

lemma blOutgoingNullVec4_halfTurn (isNorth : Bool) (M₁ a₁ r₁ X Y : ℝ) :
    blOutgoingNullVec4 isNorth M₁ a₁ r₁ (-X) (-Y) =
      halfTurnPolar4 (blOutgoingNullVec4 isNorth M₁ a₁ r₁ X Y) := by
  have hy : stereoY isNorth (-X) (-Y) = stereoY isNorth X Y := by
    unfold stereoY; ring
  have hrdot : blOutgoingRdot isNorth M₁ a₁ r₁ (-X) (-Y) =
      blOutgoingRdot isNorth M₁ a₁ r₁ X Y := by
    unfold blOutgoingRdot; simp only [hy]
  have hphidot : blOutgoingPhidot isNorth M₁ a₁ r₁ (-X) (-Y) =
      blOutgoingPhidot isNorth M₁ a₁ r₁ X Y := by
    unfold blOutgoingPhidot; simp only [hy, hrdot]
  ext i
  fin_cases i <;>
    simp [blOutgoingNullVec4, halfTurnPolar4, hrdot, hphidot]

lemma stereoY_stereoTransition_pair {X Y : ℝ} (hXY : X ^ 2 + Y ^ 2 ≠ 0) :
    stereoY false (X / (X ^ 2 + Y ^ 2)) (Y / (X ^ 2 + Y ^ 2)) = stereoY true X Y := by
  unfold stereoY poleSign
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hp : 1 + (X ^ 2 + Y ^ 2) ≠ 0 := one_add_sq_add_sq_ne_zero X Y
  have hpm : 1 + ((X / (X ^ 2 + Y ^ 2)) ^ 2 + (Y / (X ^ 2 + Y ^ 2)) ^ 2) ≠ 0 :=
    one_add_sq_add_sq_ne_zero _ _
  apply sub_eq_zero.mp
  field_simp [hXY, hp, hpm]
  ring

lemma blOutgoingNullVec4_stereoTransition (M₁ a₁ vK₁ r₁ : ℝ) {X Y : ℝ}
    (hXY : X ^ 2 + Y ^ 2 ≠ 0) :
    let z := mkVec4 vK₁ r₁ X Y
    let ρ2 := X ^ 2 + Y ^ 2
    jacobianMat4 stereoTransition4 z *ᵥ blOutgoingNullVec4 true M₁ a₁ r₁ X Y =
      blOutgoingNullVec4 false M₁ a₁ r₁ (X / ρ2) (Y / ρ2) := by
  intro z ρ2
  have hz : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 := by simpa [z] using hXY
  have hy := stereoY_stereoTransition_pair hXY
  have hrdot : blOutgoingRdot false M₁ a₁ r₁ (X / ρ2) (Y / ρ2) =
      blOutgoingRdot true M₁ a₁ r₁ X Y := by
    unfold blOutgoingRdot; simp only [ρ2, hy]
  have hphidot : blOutgoingPhidot false M₁ a₁ r₁ (X / ρ2) (Y / ρ2) =
      blOutgoingPhidot true M₁ a₁ r₁ X Y := by
    unfold blOutgoingPhidot; simp only [ρ2, hy, hrdot]
  rw [jacobianMat4_stereoTransition4 hz]
  ext i
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      blOutgoingNullVec4, z, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, hrdot, hphidot]
  · ring
  · ring
  · dsimp [ρ2]; field_simp [hXY]; ring
  · dsimp [ρ2]; field_simp [hXY]; ring

/-! #### 4B. Real-Analytic Banach-Algebra Lift of Polar Kerr Christoffel Symbols on `C([0, 1])` -/

abbrev BCF01 := UnitInterval01 →ᵇ ℝ

def constBCF01 : ℝ →L[ℝ] BCF01 :=
  LinearMap.mkContinuous
    { toFun := fun c => BoundedContinuousFunction.const UnitInterval01 c
      map_add' := fun a b => by ext s; simp
      map_smul' := fun r a => by ext s; simp }
    1
    (fun c => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg c)).mpr fun s => le_rfl)

@[simp]
lemma constBCF01_apply (c : ℝ) (s : UnitInterval01) : constBCF01 c s = c := rfl

def vecAtBCF01 (γ : Fin 4 → BCF01) (s : UnitInterval01) : Vec4 :=
  WithLp.toLp 2 fun i => γ i s

@[simp]
lemma vecAtBCF01_apply (γ : Fin 4 → BCF01) (s : UnitInterval01) (i : Fin 4) :
    vecAtBCF01 γ s i = γ i s := rfl

/-- A scalar field `f : Vec4 → ℝ` on `U` admits a real-analytic (`ContDiffAt ℝ ω`) superposition
lift `(Fin 4 → BCF01) → BCF01` on `{γ | ∀ s ∈ [0, 1], γ(s) ∈ U}`. -/
def LiftableAnalyticOn (U : Set Vec4) (f : Vec4 → ℝ) : Prop :=
  ∃ F : (Fin 4 → BCF01) → BCF01,
    (∀ γ : Fin 4 → BCF01, (∀ s : UnitInterval01, vecAtBCF01 γ s ∈ U) →
      ContDiffAt ℝ (⊤ : WithTop ℕ∞) F γ) ∧
    (∀ γ : Fin 4 → BCF01, (∀ s : UnitInterval01, vecAtBCF01 γ s ∈ U) →
      ∀ s : UnitInterval01, F γ s = f (vecAtBCF01 γ s))

lemma LiftableAnalyticOn.congr {U : Set Vec4} {f g : Vec4 → ℝ}
    (hf : LiftableAnalyticOn U f) (hfg : ∀ z ∈ U, g z = f z) :
    LiftableAnalyticOn U g := by
  rcases hf with ⟨F, hF_cd, hF_ev⟩
  exact ⟨F, hF_cd, fun γ hγ s => (hF_ev γ hγ s).trans (hfg _ (hγ s)).symm⟩

lemma LiftableAnalyticOn.const (U : Set Vec4) (c : ℝ) :
    LiftableAnalyticOn U (fun _ => c) :=
  ⟨fun _ => constBCF01 c, fun _ _ => contDiffAt_const, fun _ _ _ => rfl⟩

lemma LiftableAnalyticOn.coord (U : Set Vec4) (i : Fin 4) :
    LiftableAnalyticOn U (fun z => z i) :=
  ⟨fun γ => γ i,
   fun _ _ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => BCF01) i).contDiff.contDiffAt,
   fun _ _ _ => rfl⟩

lemma LiftableAnalyticOn.add {U : Set Vec4} {f g : Vec4 → ℝ}
    (hf : LiftableAnalyticOn U f) (hg : LiftableAnalyticOn U g) :
    LiftableAnalyticOn U (fun z => f z + g z) := by
  rcases hf with ⟨F, hF_cd, hF_ev⟩
  rcases hg with ⟨G, hG_cd, hG_ev⟩
  refine ⟨fun γ => F γ + G γ, fun γ hγ => (hF_cd γ hγ).add (hG_cd γ hγ), fun γ hγ s => ?_⟩
  change F γ s + G γ s = f (vecAtBCF01 γ s) + g (vecAtBCF01 γ s)
  rw [hF_ev γ hγ s, hG_ev γ hγ s]

lemma LiftableAnalyticOn.sub {U : Set Vec4} {f g : Vec4 → ℝ}
    (hf : LiftableAnalyticOn U f) (hg : LiftableAnalyticOn U g) :
    LiftableAnalyticOn U (fun z => f z - g z) := by
  rcases hf with ⟨F, hF_cd, hF_ev⟩
  rcases hg with ⟨G, hG_cd, hG_ev⟩
  refine ⟨fun γ => F γ - G γ, fun γ hγ => (hF_cd γ hγ).sub (hG_cd γ hγ), fun γ hγ s => ?_⟩
  change F γ s - G γ s = f (vecAtBCF01 γ s) - g (vecAtBCF01 γ s)
  rw [hF_ev γ hγ s, hG_ev γ hγ s]

lemma LiftableAnalyticOn.neg {U : Set Vec4} {f : Vec4 → ℝ}
    (hf : LiftableAnalyticOn U f) :
    LiftableAnalyticOn U (fun z => -f z) := by
  rcases hf with ⟨F, hF_cd, hF_ev⟩
  refine ⟨fun γ => -F γ, fun γ hγ => (hF_cd γ hγ).neg, fun γ hγ s => ?_⟩
  change -(F γ s) = -f (vecAtBCF01 γ s)
  rw [hF_ev γ hγ s]

lemma LiftableAnalyticOn.mul {U : Set Vec4} {f g : Vec4 → ℝ}
    (hf : LiftableAnalyticOn U f) (hg : LiftableAnalyticOn U g) :
    LiftableAnalyticOn U (fun z => f z * g z) := by
  rcases hf with ⟨F, hF_cd, hF_ev⟩
  rcases hg with ⟨G, hG_cd, hG_ev⟩
  refine ⟨fun γ => F γ * G γ, fun γ hγ => (hF_cd γ hγ).mul (hG_cd γ hγ), fun γ hγ s => ?_⟩
  change F γ s * G γ s = f (vecAtBCF01 γ s) * g (vecAtBCF01 γ s)
  rw [hF_ev γ hγ s, hG_ev γ hγ s]

lemma LiftableAnalyticOn.pow {U : Set Vec4} {f : Vec4 → ℝ}
    (hf : LiftableAnalyticOn U f) (m : ℕ) :
    LiftableAnalyticOn U (fun z => (f z) ^ m) := by
  induction m with
  | zero => simpa using LiftableAnalyticOn.const U 1
  | succ m ih =>
    simpa [pow_succ] using ih.mul hf

lemma LiftableAnalyticOn.sum {ι : Type*} (S : Finset ι) {U : Set Vec4}
    {f : ι → Vec4 → ℝ} (hf : ∀ i ∈ S, LiftableAnalyticOn U (f i)) :
    LiftableAnalyticOn U (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using LiftableAnalyticOn.const U 0
  | @insert a S ha ih =>
    have h1 := hf a (Finset.mem_insert_self a S)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (h1.add h2).congr fun z _ => by simp [Finset.sum_insert ha]

lemma LiftableAnalyticOn.prod {ι : Type*} (S : Finset ι) {U : Set Vec4}
    {f : ι → Vec4 → ℝ} (hf : ∀ i ∈ S, LiftableAnalyticOn U (f i)) :
    LiftableAnalyticOn U (fun z => ∏ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using LiftableAnalyticOn.const U 1
  | @insert a S ha ih =>
    have h1 := hf a (Finset.mem_insert_self a S)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (h1.mul h2).congr fun z _ => by simp [Finset.prod_insert ha]

lemma isUnit_bcf01_of_forall_ne_zero (g : BCF01) (hg : ∀ s : UnitInterval01, g s ≠ 0) :
    ∃ u : BCF01ˣ, ↑u = g ∧ ∀ s : UnitInterval01, (↑u⁻¹ : BCF01) s = (g s)⁻¹ := by
  let g_inv : BCF01 :=
    BoundedContinuousFunction.mkOfCompact ⟨fun s => (g s)⁻¹, g.continuous.inv₀ hg⟩
  have hmul1 : g * g_inv = 1 := by
    ext s; change g s * (g s)⁻¹ = 1; exact mul_inv_cancel₀ (hg s)
  have hmul2 : g_inv * g = 1 := by
    ext s; change (g s)⁻¹ * g s = 1; exact inv_mul_cancel₀ (hg s)
  refine ⟨⟨g, g_inv, hmul1, hmul2⟩, rfl, fun _ => rfl⟩

lemma LiftableAnalyticOn.div {U : Set Vec4} {f g : Vec4 → ℝ}
    (hf : LiftableAnalyticOn U f) (hg : LiftableAnalyticOn U g)
    (hne : ∀ z ∈ U, g z ≠ 0) :
    LiftableAnalyticOn U (fun z => f z / g z) := by
  rcases hf with ⟨F, hF_cd, hF_ev⟩
  rcases hg with ⟨G, hG_cd, hG_ev⟩
  refine ⟨fun γ => F γ * Ring.inverse (G γ), fun γ hγ => ?_, fun γ hγ s => ?_⟩
  · obtain ⟨u, hu_eq, _⟩ := isUnit_bcf01_of_forall_ne_zero (G γ)
      (fun s => by rw [hG_ev γ hγ s]; exact hne _ (hγ s))
    have hinv_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) Ring.inverse (G γ) := by
      rw [← hu_eq]
      exact contDiffAt_ringInverse ℝ (n := (⊤ : WithTop ℕ∞)) u
    exact (hF_cd γ hγ).mul (hinv_cd.comp γ (hG_cd γ hγ))
  · obtain ⟨u, hu_eq, hu_inv⟩ := isUnit_bcf01_of_forall_ne_zero (G γ)
      (fun t => by rw [hG_ev γ hγ t]; exact hne _ (hγ t))
    have hri : Ring.inverse (G γ) = (↑u⁻¹ : BCF01) := by
      rw [← hu_eq, Ring.inverse_unit]
    change F γ s * (Ring.inverse (G γ)) s = f (vecAtBCF01 γ s) / g (vecAtBCF01 γ s)
    rw [hri, hu_inv s, hF_ev γ hγ s, hG_ev γ hγ s, div_eq_mul_inv]

/-- A `C¹` scalar field on open `U` such that both `f` and all four partial derivatives `pderiv4 μ f`
admit real-analytic lifts to `BCF01`. -/
def SmoothRationalAnalyticOn (U : Set Vec4) (f : Vec4 → ℝ) : Prop :=
  ContDiffOn ℝ 1 f U ∧ LiftableAnalyticOn U f ∧ ∀ μ : Fin 4, LiftableAnalyticOn U (pderiv4 μ f)

lemma SmoothRationalAnalyticOn.const {U : Set Vec4} (c : ℝ) :
    SmoothRationalAnalyticOn U (fun _ => c) :=
  ⟨contDiffOn_const, LiftableAnalyticOn.const U c,
   fun μ => (LiftableAnalyticOn.const U 0).congr fun z _ => pderiv4_const μ c z⟩

lemma SmoothRationalAnalyticOn.coord {U : Set Vec4} (i : Fin 4) :
    SmoothRationalAnalyticOn U (fun z => z i) :=
  ⟨contDiffOn_coord4 i U, LiftableAnalyticOn.coord U i,
   fun μ => (LiftableAnalyticOn.const U (if i = μ then 1 else 0)).congr
     fun z _ => pderiv4_coord μ i z⟩

lemma SmoothRationalAnalyticOn.add {U : Set Vec4} (hU : IsOpen U) {f g : Vec4 → ℝ}
    (hf : SmoothRationalAnalyticOn U f) (hg : SmoothRationalAnalyticOn U g) :
    SmoothRationalAnalyticOn U (fun z => f z + g z) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun μ => ((hf.2.2 μ).add (hg.2.2 μ)).congr fun z hz => ?_⟩
  exact pderiv4_add ((hf.1.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
    ((hg.1.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero) μ

lemma SmoothRationalAnalyticOn.sub {U : Set Vec4} (hU : IsOpen U) {f g : Vec4 → ℝ}
    (hf : SmoothRationalAnalyticOn U f) (hg : SmoothRationalAnalyticOn U g) :
    SmoothRationalAnalyticOn U (fun z => f z - g z) := by
  refine ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, fun μ => ((hf.2.2 μ).sub (hg.2.2 μ)).congr fun z hz => ?_⟩
  exact pderiv4_sub ((hf.1.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
    ((hg.1.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero) μ

lemma SmoothRationalAnalyticOn.neg {U : Set Vec4} (hU : IsOpen U) {f : Vec4 → ℝ}
    (hf : SmoothRationalAnalyticOn U f) :
    SmoothRationalAnalyticOn U (fun z => -f z) := by
  simpa [zero_sub] using (SmoothRationalAnalyticOn.const 0).sub hU hf

lemma SmoothRationalAnalyticOn.mul {U : Set Vec4} (hU : IsOpen U) {f g : Vec4 → ℝ}
    (hf : SmoothRationalAnalyticOn U f) (hg : SmoothRationalAnalyticOn U g) :
    SmoothRationalAnalyticOn U (fun z => f z * g z) := by
  refine ⟨hf.1.mul hg.1, hf.2.1.mul hg.2.1, fun μ =>
    (((hf.2.2 μ).mul hg.2.1).add (hf.2.1.mul (hg.2.2 μ))).congr fun z hz => ?_⟩
  exact pderiv4_mul ((hf.1.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
    ((hg.1.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero) μ

lemma SmoothRationalAnalyticOn.pow {U : Set Vec4} (hU : IsOpen U) {f : Vec4 → ℝ}
    (hf : SmoothRationalAnalyticOn U f) (m : ℕ) :
    SmoothRationalAnalyticOn U (fun z => (f z) ^ m) := by
  induction m with
  | zero => simpa using SmoothRationalAnalyticOn.const (U := U) 1
  | succ m ih => simpa [pow_succ] using ih.mul hU hf

lemma SmoothRationalAnalyticOn.div {U : Set Vec4} (hU : IsOpen U) {f g : Vec4 → ℝ}
    (hf : SmoothRationalAnalyticOn U f) (hg : SmoothRationalAnalyticOn U g)
    (hne : ∀ z ∈ U, g z ≠ 0) :
    SmoothRationalAnalyticOn U (fun z => f z / g z) := by
  refine ⟨hf.1.div hg.1 hne, hf.2.1.div hg.2.1 hne, fun μ =>
    ((((hf.2.2 μ).mul hg.2.1).sub (hf.2.1.mul (hg.2.2 μ))).div
      (hg.2.1.pow 2) (fun z hz => pow_ne_zero 2 (hne z hz))).congr fun z hz => ?_⟩
  exact pderiv4_div_of_ne ((hf.1.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
    ((hg.1.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero) (hne z hz) μ

lemma smoothRationalAnalyticOn_kerrIngoingPolarMetric4
    (isNorth : Bool) (M a : ℝ) (α β : Fin 4) :
    SmoothRationalAnalyticOn kerrPositiveRadiusDomain4
      (fun z => kerrIngoingPolarMetric4 isNorth M a z α β) := by
  let U := kerrPositiveRadiusDomain4
  have hU : IsOpen U := isOpen_kerrPositiveRadiusDomain4
  have hc0 := SmoothRationalAnalyticOn.coord (U := U) 0
  have hc1 := SmoothRationalAnalyticOn.coord (U := U) 1
  have hc2 := SmoothRationalAnalyticOn.coord (U := U) 2
  have hc3 := SmoothRationalAnalyticOn.coord (U := U) 3
  have hρ2 : SmoothRationalAnalyticOn U (fun z => (z 2) ^ 2 + (z 3) ^ 2) :=
    (hc2.pow hU 2).add hU (hc3.pow hU 2)
  have hp : SmoothRationalAnalyticOn U (fun z => 1 + ((z 2) ^ 2 + (z 3) ^ 2)) :=
    (SmoothRationalAnalyticOn.const 1).add hU hρ2
  have hp_ne : ∀ z ∈ U, 1 + ((z 2) ^ 2 + (z 3) ^ 2) ≠ 0 :=
    fun z _ => one_add_sq_add_sq_ne_zero (z 2) (z 3)
  have hy : SmoothRationalAnalyticOn U (fun z => stereoY isNorth (z 2) (z 3)) := by
    unfold stereoY
    exact ((SmoothRationalAnalyticOn.const (poleSign isNorth)).mul hU
      ((SmoothRationalAnalyticOn.const 1).sub hU hρ2)).div hU hp hp_ne
  have hSig : SmoothRationalAnalyticOn U
      (fun z => kerrSigma a (z 1) (stereoY isNorth (z 2) (z 3))) := by
    unfold kerrSigma
    exact (hc1.pow hU 2).add hU ((SmoothRationalAnalyticOn.const (a ^ 2)).mul hU (hy.pow hU 2))
  have hSig_ne : ∀ z ∈ U, kerrSigma a (z 1) (stereoY isNorth (z 2) (z 3)) ≠ 0 := by
    intro z hz
    have hr : 0 < z 1 := hz
    unfold kerrSigma
    exact ne_of_gt (by nlinarith [sq_pos_of_pos hr, sq_nonneg (a * stereoY isNorth (z 2) (z 3))])
  have hΔ : SmoothRationalAnalyticOn U (fun z => kerrDelta M a (z 1)) := by
    unfold kerrDelta
    exact ((hc1.pow hU 2).sub hU
      (((SmoothRationalAnalyticOn.const (2 * M)).mul hU hc1))).add hU
      (SmoothRationalAnalyticOn.const (a ^ 2))
  have hF00 : SmoothRationalAnalyticOn U
      (fun z => (kerrIngoingPolarData4 M a).F00 (z 1) (stereoY isNorth (z 2) (z 3))) := by
    dsimp only [kerrIngoingPolarData4]
    exact ((SmoothRationalAnalyticOn.const 1).sub hU
      ((((SmoothRationalAnalyticOn.const (2 * M)).mul hU hc1)).div hU hSig hSig_ne)).neg hU
  have hH03 : SmoothRationalAnalyticOn U
      (fun z => (kerrIngoingPolarData4 M a).H03 (z 1) (stereoY isNorth (z 2) (z 3))) := by
    dsimp only [kerrIngoingPolarData4]
    exact (((SmoothRationalAnalyticOn.const (-2 * M * a)).mul hU hc1)).div hU hSig hSig_ne
  have hH33 : SmoothRationalAnalyticOn U
      (fun z => (kerrIngoingPolarData4 M a).H33 (z 1) (stereoY isNorth (z 2) (z 3))) := by
    dsimp only [kerrIngoingPolarData4]
    exact ((((hc1.pow hU 2).add hU (SmoothRationalAnalyticOn.const (a ^ 2))).pow hU 2).sub hU
      (((SmoothRationalAnalyticOn.const (a ^ 2)).mul hU hΔ).mul hU
        ((SmoothRationalAnalyticOn.const 1).sub hU (hy.pow hU 2)))).div hU hSig hSig_ne
  have hQ : SmoothRationalAnalyticOn U
      (fun z => if isNorth
        then (kerrIngoingPolarData4 M a).Qpos (z 1) (stereoY isNorth (z 2) (z 3))
        else (kerrIngoingPolarData4 M a).Qneg (z 1) (stereoY isNorth (z 2) (z 3))) := by
    cases isNorth <;> dsimp only [ ↓reduceIte, Bool.false_eq_true, kerrIngoingPolarData4]
    · exact (((((SmoothRationalAnalyticOn.const 1).sub hU hy).mul hU
        (SmoothRationalAnalyticOn.const (a ^ 2))).mul hU
        (hSig.add hU ((SmoothRationalAnalyticOn.const (2 * M)).mul hU hc1))).neg hU).div
        hU hSig hSig_ne
    · exact (((((SmoothRationalAnalyticOn.const 1).add hU hy).mul hU
        (SmoothRationalAnalyticOn.const (a ^ 2))).mul hU
        (hSig.add hU ((SmoothRationalAnalyticOn.const (2 * M)).mul hU hc1))).neg hU).div
        hU hSig hSig_ne
  -- Assemble each matrix entry of `stereoSym2OfPolarData4 isNorth (kerrIngoingPolarData4 M a)`:
  fin_cases α <;> fin_cases β <;>
    dsimp only [kerrIngoingPolarMetric4, stereoSym2OfPolarData4] <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  · exact hF00
  · exact SmoothRationalAnalyticOn.const 1
  · exact ((((SmoothRationalAnalyticOn.const (-4 * poleSign isNorth)).mul hU hc2).mul hU
      (SmoothRationalAnalyticOn.const 0)).sub hU
      (((SmoothRationalAnalyticOn.const 4).mul hU hc3).mul hU hH03)).div hU
      (hp.pow hU 2) (fun z hz => pow_ne_zero 2 (hp_ne z hz))
  · exact ((((SmoothRationalAnalyticOn.const (-4 * poleSign isNorth)).mul hU hc3).mul hU
      (SmoothRationalAnalyticOn.const 0)).add hU
      (((SmoothRationalAnalyticOn.const 4).mul hU hc2).mul hU hH03)).div hU
      (hp.pow hU 2) (fun z hz => pow_ne_zero 2 (hp_ne z hz))
  · exact SmoothRationalAnalyticOn.const 1
  · exact SmoothRationalAnalyticOn.const 0
  · exact ((((SmoothRationalAnalyticOn.const (-4)).mul hU hc3).mul hU
      (SmoothRationalAnalyticOn.const (-a)))).div hU
      (hp.pow hU 2) (fun z hz => pow_ne_zero 2 (hp_ne z hz))
  · exact ((((SmoothRationalAnalyticOn.const 4).mul hU hc2).mul hU
      (SmoothRationalAnalyticOn.const (-a)))).div hU
      (hp.pow hU 2) (fun z hz => pow_ne_zero 2 (hp_ne z hz))
  · exact ((((SmoothRationalAnalyticOn.const (-4 * poleSign isNorth)).mul hU hc2).mul hU
      (SmoothRationalAnalyticOn.const 0)).sub hU
      (((SmoothRationalAnalyticOn.const 4).mul hU hc3).mul hU hH03)).div hU
      (hp.pow hU 2) (fun z hz => pow_ne_zero 2 (hp_ne z hz))
  · exact ((((SmoothRationalAnalyticOn.const (-4)).mul hU hc3).mul hU
      (SmoothRationalAnalyticOn.const (-a)))).div hU
      (hp.pow hU 2) (fun z hz => pow_ne_zero 2 (hp_ne z hz))
  · exact (((SmoothRationalAnalyticOn.const 4).div hU (hp.pow hU 2)
      (fun z hz => pow_ne_zero 2 (hp_ne z hz))).mul hU
      (hH33.add hU ((((SmoothRationalAnalyticOn.const 2).mul hU (hc2.pow hU 2)).div hU hp hp_ne).mul
        hU hQ))).add hU
      (((((SmoothRationalAnalyticOn.const (32 * poleSign isNorth)).mul hU hc2).mul hU hc3).div hU
        (hp.pow hU 4) (fun z hz => pow_ne_zero 4 (hp_ne z hz))).mul hU
        (SmoothRationalAnalyticOn.const 0))
  · exact ((((((SmoothRationalAnalyticOn.const 8).mul hU hc2).mul hU hc3).div hU
      (hp.pow hU 3) (fun z hz => pow_ne_zero 3 (hp_ne z hz))).mul hU hQ)).sub hU
      (((((SmoothRationalAnalyticOn.const (16 * poleSign isNorth)).mul hU
        ((hc2.pow hU 2).sub hU (hc3.pow hU 2))).div hU
        (hp.pow hU 4) (fun z hz => pow_ne_zero 4 (hp_ne z hz))).mul hU
        (SmoothRationalAnalyticOn.const 0)))
  · exact ((((SmoothRationalAnalyticOn.const (-4 * poleSign isNorth)).mul hU hc3).mul hU
      (SmoothRationalAnalyticOn.const 0)).add hU
      (((SmoothRationalAnalyticOn.const 4).mul hU hc2).mul hU hH03)).div hU
      (hp.pow hU 2) (fun z hz => pow_ne_zero 2 (hp_ne z hz))
  · exact ((((SmoothRationalAnalyticOn.const 4).mul hU hc2).mul hU
      (SmoothRationalAnalyticOn.const (-a)))).div hU
      (hp.pow hU 2) (fun z hz => pow_ne_zero 2 (hp_ne z hz))
  · exact ((((((SmoothRationalAnalyticOn.const 8).mul hU hc2).mul hU hc3).div hU
      (hp.pow hU 3) (fun z hz => pow_ne_zero 3 (hp_ne z hz))).mul hU hQ)).sub hU
      (((((SmoothRationalAnalyticOn.const (16 * poleSign isNorth)).mul hU
        ((hc2.pow hU 2).sub hU (hc3.pow hU 2))).div hU
        (hp.pow hU 4) (fun z hz => pow_ne_zero 4 (hp_ne z hz))).mul hU
        (SmoothRationalAnalyticOn.const 0)))
  · exact (((SmoothRationalAnalyticOn.const 4).div hU (hp.pow hU 2)
      (fun z hz => pow_ne_zero 2 (hp_ne z hz))).mul hU
      (hH33.add hU ((((SmoothRationalAnalyticOn.const 2).mul hU (hc3.pow hU 2)).div hU hp hp_ne).mul
        hU hQ))).sub hU
      (((((SmoothRationalAnalyticOn.const (32 * poleSign isNorth)).mul hU hc2).mul hU hc3).div hU
        (hp.pow hU 4) (fun z hz => pow_ne_zero 4 (hp_ne z hz))).mul hU
        (SmoothRationalAnalyticOn.const 0))

lemma liftableAnalyticOn_det4 {U : Set Vec4} {A : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ i j : Fin 4, LiftableAnalyticOn U (fun z => A z i j)) :
    LiftableAnalyticOn U (fun z => (A z).det) := by
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      LiftableAnalyticOn U (fun z => (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin 4, A z (σ i) i) :=
    fun σ => (LiftableAnalyticOn.const U (Equiv.Perm.sign σ : ℝ)).mul
      (LiftableAnalyticOn.prod Finset.univ fun i _ => hA (σ i) i)
  refine (LiftableAnalyticOn.sum Finset.univ fun σ _ => hterm σ).congr fun z _ => ?_
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Units.smul_def, zsmul_eq_mul]

lemma liftableAnalyticOn_inv_entry4 {U : Set Vec4} {A : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ i j : Fin 4, LiftableAnalyticOn U (fun z => A z i j))
    (hdet : ∀ z ∈ U, (A z).det ≠ 0) (σ ρ : Fin 4) :
    LiftableAnalyticOn U (fun z => (A z)⁻¹ σ ρ) := by
  have hadj : LiftableAnalyticOn U (fun z => (A z).adjugate σ ρ) := by
    have hupd : ∀ i j : Fin 4,
        LiftableAnalyticOn U (fun z => Matrix.updateRow (A z) ρ (Pi.single σ (1 : ℝ)) i j) := by
      intro i j
      by_cases hi : i = ρ
      · subst hi
        exact (LiftableAnalyticOn.const U ((Pi.single σ (1 : ℝ) : Fin 4 → ℝ) j)).congr
          fun z _ => by simp [Matrix.updateRow_self]
      · exact (hA i j).congr fun z _ => by simp [Matrix.updateRow_ne hi]
    exact (liftableAnalyticOn_det4 hupd).congr fun z _ => Matrix.adjugate_apply (A z) σ ρ
  refine (hadj.div (liftableAnalyticOn_det4 hA) hdet).congr fun z hz => ?_
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', div_eq_inv_mul]

lemma liftableAnalyticOn_christoffel4_kerrIngoingPolarMetric4
    (isNorth : Bool) (M a : ℝ) (σ μ ν : Fin 4) :
    LiftableAnalyticOn kerrPositiveRadiusDomain4
      (fun z => christoffel4 (kerrIngoingPolarMetric4 isNorth M a) z σ μ ν) := by
  let U := kerrPositiveRadiusDomain4
  have hg := smoothRationalAnalyticOn_kerrIngoingPolarMetric4 isNorth M a
  have hdet : ∀ z ∈ U, (kerrIngoingPolarMetric4 isNorth M a z).det ≠ 0 := fun z hz =>
    ne_of_lt ((satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 isNorth M a).lorentzian z hz).det_neg
  unfold christoffel4
  exact (LiftableAnalyticOn.const U (1 / 2 : ℝ)).mul
    (LiftableAnalyticOn.sum Finset.univ fun ρ _ =>
      (liftableAnalyticOn_inv_entry4 (fun i j => (hg i j).2.1) hdet σ ρ).mul
        ((((hg ν ρ).2.2 μ).add ((hg μ ρ).2.2 ν)).sub ((hg μ ν).2.2 ρ)))

/-! #### 4C. Real-Analytic Picard Geodesic Flow and Grönwall Uniqueness -/

def extBCF01 (f : BCF01) (t : ℝ) : ℝ :=
  f (Set.projIcc 0 1 zero_le_one t)

lemma continuous_extBCF01 (f : BCF01) : Continuous (extBCF01 f) :=
  f.continuous.comp continuous_projIcc

lemma extBCF01_of_mem (f : BCF01) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    extBCF01 f t = f ⟨t, ht⟩ := by
  unfold extBCF01
  rw [Set.projIcc_of_mem zero_le_one ht]

def rawIntBCF01 (f : BCF01) (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, extBCF01 f t

lemma hasStrictDerivAt_rawIntBCF01 (f : BCF01) (u : ℝ) :
    HasStrictDerivAt (rawIntBCF01 f) (extBCF01 f u) u :=
  (continuous_extBCF01 f).integral_hasStrictDerivAt 0 u

lemma continuous_rawIntBCF01 (f : BCF01) : Continuous (rawIntBCF01 f) :=
  continuous_iff_continuousAt.mpr fun u => (hasStrictDerivAt_rawIntBCF01 f u).hasDerivAt.continuousAt

@[simp]
lemma rawIntBCF01_zero (f : BCF01) : rawIntBCF01 f 0 = 0 :=
  intervalIntegral.integral_same

def intBCF01 : BCF01 →L[ℝ] BCF01 :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        BoundedContinuousFunction.mkOfCompact
          ⟨fun s : UnitInterval01 => rawIntBCF01 f s.1,
           (continuous_rawIntBCF01 f).comp continuous_subtype_val⟩
      map_add' := fun f g => by
        ext s
        show rawIntBCF01 (f + g) s.1 = rawIntBCF01 f s.1 + rawIntBCF01 g s.1
        unfold rawIntBCF01
        have hcongr : extBCF01 (f + g) = fun t => extBCF01 f t + extBCF01 g t := rfl
        rw [hcongr]
        exact intervalIntegral.integral_add
          ((continuous_extBCF01 f).intervalIntegrable 0 s.1)
          ((continuous_extBCF01 g).intervalIntegrable 0 s.1)
      map_smul' := fun c f => by
        ext s
        show rawIntBCF01 (c • f) s.1 = c * rawIntBCF01 f s.1
        unfold rawIntBCF01
        have hcongr : extBCF01 (c • f) = fun t => c * extBCF01 f t := rfl
        rw [hcongr]
        exact intervalIntegral.integral_const_mul c _ }
    1
    (fun f => by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun s => ?_
      change ‖∫ t in (0 : ℝ)..s.1, extBCF01 f t‖ ≤ ‖f‖
      have h1 : ‖∫ t in (0 : ℝ)..s.1, extBCF01 f t‖ ≤ ‖f‖ * |s.1 - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t _ =>
          BoundedContinuousFunction.norm_coe_le_norm f (Set.projIcc 0 1 zero_le_one t)
      have hs0 : 0 ≤ s.1 := s.2.1
      have hs1 : s.1 ≤ 1 := s.2.2
      rw [sub_zero, abs_of_nonneg hs0] at h1
      nlinarith [norm_nonneg f])

@[simp]
lemma intBCF01_apply (f : BCF01) (s : UnitInterval01) :
    intBCF01 f s = rawIntBCF01 f s.1 := rfl

abbrev GeodStateBCF := (Fin 4 → BCF01) × (Fin 4 → BCF01)

def geodPosDomainBCF : Set GeodStateBCF :=
  {γV | ∀ s : UnitInterval01, 0 < γV.1 1 s}

lemma isOpen_geodPosDomainBCF : IsOpen geodPosDomainBCF := by
  rw [Metric.isOpen_iff]
  intro γV hγV
  have hs0_mem : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : UnitInterval01) ∈ (Set.univ : Set UnitInterval01) :=
    Set.mem_univ _
  obtain ⟨s_min, _, hs_min⟩ :=
    isCompact_univ.exists_isMinOn ⟨_, hs0_mem⟩ (γV.1 1).continuous.continuousOn
  let m := γV.1 1 s_min
  have hm_pos : 0 < m := hγV s_min
  refine ⟨m / 2, half_pos hm_pos, fun γV' hball s => ?_⟩
  have hdist : ‖γV' - γV‖ < m / 2 := by simpa [dist_eq_norm] using hball
  have h1 : ‖γV'.1 - γV.1‖ ≤ ‖γV' - γV‖ := norm_fst_le (γV' - γV)
  have h2 : ‖γV'.1 1 - γV.1 1‖ ≤ ‖γV'.1 - γV.1‖ := norm_le_pi_norm (γV'.1 - γV.1) 1
  have h3 : |γV'.1 1 s - γV.1 1 s| ≤ ‖γV'.1 1 - γV.1 1‖ := by
    simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (γV'.1 1 - γV.1 1) s
  have hge : m ≤ γV.1 1 s := hs_min (Set.mem_univ s)
  have habs : -(m / 2) < γV'.1 1 s - γV.1 1 s := (abs_lt.mp (by linarith)).1
  linarith

def chrisBCF (isNorth : Bool) (M₁ a₁ : ℝ) (σ α β : Fin 4) : (Fin 4 → BCF01) → BCF01 :=
  Classical.choose (liftableAnalyticOn_christoffel4_kerrIngoingPolarMetric4 isNorth M₁ a₁ σ α β)

lemma contDiffAt_chrisBCF (isNorth : Bool) (M₁ a₁ : ℝ) (σ α β : Fin 4)
    {γ : Fin 4 → BCF01} (hγ : ∀ s : UnitInterval01, 0 < γ 1 s) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (chrisBCF isNorth M₁ a₁ σ α β) γ :=
  (Classical.choose_spec
    (liftableAnalyticOn_christoffel4_kerrIngoingPolarMetric4 isNorth M₁ a₁ σ α β)).1 γ hγ

lemma chrisBCF_apply (isNorth : Bool) (M₁ a₁ : ℝ) (σ α β : Fin 4)
    {γ : Fin 4 → BCF01} (hγ : ∀ s : UnitInterval01, 0 < γ 1 s) (s : UnitInterval01) :
    chrisBCF isNorth M₁ a₁ σ α β γ s =
      christoffel4 (kerrIngoingPolarMetric4 isNorth M₁ a₁) (vecAtBCF01 γ s) σ α β :=
  (Classical.choose_spec
    (liftableAnalyticOn_christoffel4_kerrIngoingPolarMetric4 isNorth M₁ a₁ σ α β)).2 γ hγ s

def geodRHS_BCF (isNorth : Bool) (M₁ a₁ : ℝ) (γV : GeodStateBCF) : GeodStateBCF :=
  (γV.2,
   fun σ => - ∑ α : Fin 4, ∑ β : Fin 4,
     chrisBCF isNorth M₁ a₁ σ α β γV.1 * γV.2 α * γV.2 β)

lemma contDiffAt_geodRHS_BCF (isNorth : Bool) (M₁ a₁ : ℝ)
    {γV : GeodStateBCF} (hγV : γV ∈ geodPosDomainBCF) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (geodRHS_BCF isNorth M₁ a₁) γV := by
  unfold geodRHS_BCF
  refine contDiffAt_snd.prodMk (contDiffAt_pi.mpr fun σ => ?_)
  refine ContDiffAt.neg (ContDiffAt.sum fun α _ => ContDiffAt.sum fun β _ => ?_)
  have hΓ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun q : GeodStateBCF => chrisBCF isNorth M₁ a₁ σ α β q.1) γV :=
    (contDiffAt_chrisBCF isNorth M₁ a₁ σ α β hγV).comp γV contDiffAt_fst
  have hVα : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun q : GeodStateBCF => q.2 α) γV :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => BCF01) α).contDiff.contDiffAt).comp
      γV contDiffAt_snd
  have hVβ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun q : GeodStateBCF => q.2 β) γV :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => BCF01) β).contDiff.contDiffAt).comp
      γV contDiffAt_snd
  exact (hΓ.mul hVα).mul hVβ

def intGeodState : GeodStateBCF →L[ℝ] GeodStateBCF :=
  (ContinuousLinearMap.pi fun i => intBCF01.comp (ContinuousLinearMap.proj i)).prodMap
    (ContinuousLinearMap.pi fun i => intBCF01.comp (ContinuousLinearMap.proj i))

@[simp]
lemma intGeodState_fst (γV : GeodStateBCF) (i : Fin 4) :
    (intGeodState γV).1 i = intBCF01 (γV.1 i) := rfl

@[simp]
lemma intGeodState_snd (γV : GeodStateBCF) (i : Fin 4) :
    (intGeodState γV).2 i = intBCF01 (γV.2 i) := rfl

def blInitGeodState (isNorth : Bool) (M₁ a₁ vK₁ r₁ : ℝ) (p : ℝ × ℝ × ℝ) : GeodStateBCF :=
  (fun i => constBCF01 (mkVec4 vK₁ r₁ p.2.1 p.2.2 i),
   fun i => constBCF01 (blOutgoingNullVec4 isNorth M₁ a₁ r₁ p.2.1 p.2.2 i))

lemma contDiff_blInitGeodState (isNorth : Bool) {M₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (hr₁ : 0 < r₁) (a₁ vK₁ : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (blInitGeodState isNorth M₁ a₁ vK₁ r₁) := by
  unfold blInitGeodState
  have hp2 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × ℝ × ℝ => p.2) := contDiff_snd
  refine (contDiff_pi.mpr fun i => ?_).prodMk (contDiff_pi.mpr fun i => ?_)
  · refine constBCF01.contDiff.comp ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_fst.comp hp2
    · exact contDiff_snd.comp hp2
  · have hL := (contDiff_blOutgoingNullVec4 (n := (⊤ : WithTop ℕ∞)) isNorth hM₁ hr₁ a₁).comp hp2
    exact constBCF01.contDiff.comp ((coordCLM4 i).contDiff.comp hL)

def blPicardMap (isNorth : Bool) (M₁ a₁ vK₁ r₁ : ℝ)
    (u : (ℝ × ℝ × ℝ) × GeodStateBCF) : GeodStateBCF :=
  u.2 - blInitGeodState isNorth M₁ a₁ vK₁ r₁ u.1 -
    u.1.1 • intGeodState (geodRHS_BCF isNorth M₁ a₁ u.2)

lemma contDiffAt_blPicardMap (isNorth : Bool) {M₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (hr₁ : 0 < r₁) (a₁ vK₁ : ℝ)
    {u : (ℝ × ℝ × ℝ) × GeodStateBCF} (hu : u.2 ∈ geodPosDomainBCF) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blPicardMap isNorth M₁ a₁ vK₁ r₁) u := by
  unfold blPicardMap
  have h1 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) Prod.snd u := contDiffAt_snd
  have h2 : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun w : (ℝ × ℝ × ℝ) × GeodStateBCF => blInitGeodState isNorth M₁ a₁ vK₁ r₁ w.1) u :=
    (contDiff_blInitGeodState isNorth hM₁ hr₁ a₁ vK₁).contDiffAt.comp u contDiffAt_fst
  have hτ : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun w : (ℝ × ℝ × ℝ) × GeodStateBCF => w.1.1) u :=
    contDiffAt_fst.comp u contDiffAt_fst
  have h3 : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun w : (ℝ × ℝ × ℝ) × GeodStateBCF => intGeodState (geodRHS_BCF isNorth M₁ a₁ w.2)) u :=
    intGeodState.contDiff.contDiffAt.comp u
      ((contDiffAt_geodRHS_BCF isNorth M₁ a₁ hu).comp u contDiffAt_snd)
  exact (h1.sub h2).sub (hτ.smul h3)

/-- Pointwise 1st-order geodesic ODE vector field on `Vec4 × Vec4`. -/
def kerrGeodFieldPt (isNorth : Bool) (M₁ a₁ : ℝ) (q : Vec4 × Vec4) : Vec4 × Vec4 :=
  (q.2,
   WithLp.toLp 2 fun σ => - ∑ α : Fin 4, ∑ β : Fin 4,
     christoffel4 (kerrIngoingPolarMetric4 isNorth M₁ a₁) q.1 σ α β * q.2 α * q.2 β)

lemma contDiffAt_kerrGeodFieldPt (isNorth : Bool) (M₁ a₁ : ℝ)
    {q : Vec4 × Vec4} (hq : 0 < q.1 1) :
    ContDiffAt ℝ 1 (kerrGeodFieldPt isNorth M₁ a₁) q := by
  have hvac := satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 isNorth M₁ a₁
  have hca_g : ∀ c d : Fin 4,
      ContDiffAt ℝ 2 (fun z => kerrIngoingPolarMetric4 isNorth M₁ a₁ z c d) q.1 := fun c d =>
    ((hvac.smooth c d).of_le (by simp)).contDiffAt (isOpen_kerrPositiveRadiusDomain4.mem_nhds hq)
  have hdg : ∀ u c d : Fin 4,
      ContDiffAt ℝ 1 (pderiv4 u (fun z => kerrIngoingPolarMetric4 isNorth M₁ a₁ z c d)) q.1 :=
    fun u c d => contDiffAt_pderiv4 (n := 1) u (hca_g c d) (by norm_num)
  have hdet : (kerrIngoingPolarMetric4 isNorth M₁ a₁ q.1).det ≠ 0 :=
    ne_of_lt (hvac.lorentzian q.1 hq).det_neg
  have hΓ : ∀ σ α β : Fin 4,
      ContDiffAt ℝ 1 (fun z => christoffel4 (kerrIngoingPolarMetric4 isNorth M₁ a₁) z σ α β) q.1 := by
    intro σ α β
    unfold christoffel4
    refine contDiffAt_const.mul (ContDiffAt.sum fun ρ _ => ?_)
    exact (contDiffAt_matrix_inv_entry4 (n := 1)
      (fun c d => (hca_g c d).of_le (by norm_num)) hdet σ ρ).mul
      (((hdg α β ρ).add (hdg β α ρ)).sub (hdg ρ α β))
  unfold kerrGeodFieldPt
  refine contDiffAt_snd.prodMk
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.contDiffAt.comp q
      (contDiffAt_pi.mpr fun σ => ?_))
  refine ContDiffAt.neg (ContDiffAt.sum fun α _ => ContDiffAt.sum fun β _ => ?_)
  exact (((hΓ σ α β).comp q contDiffAt_fst).mul
    ((coordCLM4 α).contDiff.contDiffAt.comp q contDiffAt_snd)).mul
    ((coordCLM4 β).contDiff.contDiffAt.comp q contDiffAt_snd)

/-- Grönwall ODE uniqueness: for any fixed `(Y₀_init : GeodStateBCF)` and `τ : ℝ`, at most one
curve `γV ∈ geodPosDomainBCF` satisfies `γV = Y₀_init + τ • intGeodState (geodRHS_BCF b M₁ a₁ γV)`. -/
lemma geodPicard_unique (isNorth : Bool) (M₁ a₁ τ : ℝ) (Y_init : GeodStateBCF)
    {γV₁ γV₂ : GeodStateBCF}
    (hpos₁ : γV₁ ∈ geodPosDomainBCF) (hpos₂ : γV₂ ∈ geodPosDomainBCF)
    (heq₁ : γV₁ = Y_init + τ • intGeodState (geodRHS_BCF isNorth M₁ a₁ γV₁))
    (heq₂ : γV₂ = Y_init + τ • intGeodState (geodRHS_BCF isNorth M₁ a₁ γV₂)) :
    γV₁ = γV₂ := by
  -- Find positive lower bound `r_min > 0` and norm upper bound `R_max` on `[0, 1]`:
  have hs0_mem : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : UnitInterval01) ∈ (Set.univ : Set UnitInterval01) :=
    Set.mem_univ _
  obtain ⟨s₁, _, hs₁⟩ :=
    isCompact_univ.exists_isMinOn ⟨_, hs0_mem⟩ (γV₁.1 1).continuous.continuousOn
  obtain ⟨s₂, _, hs₂⟩ :=
    isCompact_univ.exists_isMinOn ⟨_, hs0_mem⟩ (γV₂.1 1).continuous.continuousOn
  let r_min := min (γV₁.1 1 s₁) (γV₂.1 1 s₂)
  have hr_min_pos : 0 < r_min := lt_min (hpos₁ s₁) (hpos₂ s₂)
  let R_max := max 1 (max ‖γV₁‖ ‖γV₂‖)
  have hR_pos : 0 < R_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Compact convex phase box inside `{q.1 1 > 0}`:
  let K_box : Set (Vec4 × Vec4) :=
    {q | q.1 1 ∈ Icc (r_min / 2) (2 * R_max) ∧
      (∀ i : Fin 4, q.1 i ∈ Icc (-2 * R_max) (2 * R_max)) ∧
      (∀ i : Fin 4, q.2 i ∈ Icc (-2 * R_max) (2 * R_max))}
  have hK_sub : ∀ q ∈ K_box, 0 < q.1 1 := fun q hq =>
    lt_of_lt_of_le (half_pos hr_min_pos) hq.1.1
  have hK_conv : Convex ℝ K_box := by
    intro x hx y hy a b ha hb hab
    refine ⟨convex_Icc _ _ hx.1 hy.1 ha hb hab,
      fun i => convex_Icc _ _ (hx.2.1 i) (hy.2.1 i) ha hb hab,
      fun i => convex_Icc _ _ (hx.2.2 i) (hy.2.2 i) ha hb hab⟩
  have hK_closed : IsClosed K_box := by
    have h1 : IsClosed {q : Vec4 × Vec4 | q.1 1 ∈ Icc (r_min / 2) (2 * R_max)} :=
      isClosed_Icc.preimage ((coordCLM4 1).continuous.comp continuous_fst)
    have h2 : IsClosed {q : Vec4 × Vec4 | ∀ i : Fin 4, q.1 i ∈ Icc (-2 * R_max) (2 * R_max)} := by
      have hi : IsClosed (⋂ i : Fin 4, {q : Vec4 × Vec4 | q.1 i ∈ Icc (-2 * R_max) (2 * R_max)}) :=
        isClosed_iInter fun i => isClosed_Icc.preimage ((coordCLM4 i).continuous.comp continuous_fst)
      convert hi; ext q; simp
    have h3 : IsClosed {q : Vec4 × Vec4 | ∀ i : Fin 4, q.2 i ∈ Icc (-2 * R_max) (2 * R_max)} := by
      have hi : IsClosed (⋂ i : Fin 4, {q : Vec4 × Vec4 | q.2 i ∈ Icc (-2 * R_max) (2 * R_max)}) :=
        isClosed_iInter fun i => isClosed_Icc.preimage ((coordCLM4 i).continuous.comp continuous_snd)
      convert hi; ext q; simp
    exact h1.inter (h2.inter h3)
  have hK_bdd : Bornology.IsBounded K_box := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Vec4 × Vec4)]
    refine ⟨8 * R_max, fun q hq => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hq1 : ‖q.1‖ ≤ 4 * R_max := by
      have hsq : ‖q.1‖ ^ 2 ≤ (4 * R_max) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hb : ∀ i : Fin 4, ‖q.1 i‖ ^ 2 ≤ (2 * R_max) ^ 2 := fun i => by
          rw [Real.norm_eq_abs, sq_abs]
          nlinarith [(hq.2.1 i).1, (hq.2.1 i).2, hR_pos]
        simp only [Fin.sum_univ_four]
        nlinarith [hb 0, hb 1, hb 2, hb 3]
      nlinarith [norm_nonneg q.1, hR_pos]
    have hq2 : ‖q.2‖ ≤ 4 * R_max := by
      have hsq : ‖q.2‖ ^ 2 ≤ (4 * R_max) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hb : ∀ i : Fin 4, ‖q.2 i‖ ^ 2 ≤ (2 * R_max) ^ 2 := fun i => by
          rw [Real.norm_eq_abs, sq_abs]
          nlinarith [(hq.2.2 i).1, (hq.2.2 i).2, hR_pos]
        simp only [Fin.sum_univ_four]
        nlinarith [hb 0, hb 1, hb 2, hb 3]
      nlinarith [norm_nonneg q.2, hR_pos]
    calc ‖q‖ = max ‖q.1‖ ‖q.2‖ := rfl
      _ ≤ 8 * R_max := max_le (by linarith) (by linarith)
  have hK_comp : IsCompact K_box := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  -- Both curves lie in `K_box` for all `s : UnitInterval01`:
  let ptOf (γV : GeodStateBCF) (s : UnitInterval01) : Vec4 × Vec4 :=
    (vecAtBCF01 γV.1 s, vecAtBCF01 γV.2 s)
  have hmem_K : ∀ s : UnitInterval01, ptOf γV₁ s ∈ K_box ∧ ptOf γV₂ s ∈ K_box := by
    intro s
    have hbd1 : ∀ i : Fin 4, |γV₁.1 i s| ≤ R_max := fun i =>
      le_trans (by simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (γV₁.1 i) s)
        (le_trans (norm_le_pi_norm γV₁.1 i)
          (le_trans (norm_fst_le γV₁) (le_trans (le_max_left _ _) (le_max_right _ _))))
    have hbd1' : ∀ i : Fin 4, |γV₁.2 i s| ≤ R_max := fun i =>
      le_trans (by simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (γV₁.2 i) s)
        (le_trans (norm_le_pi_norm γV₁.2 i)
          (le_trans (norm_snd_le γV₁) (le_trans (le_max_left _ _) (le_max_right _ _))))
    have hbd2 : ∀ i : Fin 4, |γV₂.1 i s| ≤ R_max := fun i =>
      le_trans (by simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (γV₂.1 i) s)
        (le_trans (norm_le_pi_norm γV₂.1 i)
          (le_trans (norm_fst_le γV₂) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hbd2' : ∀ i : Fin 4, |γV₂.2 i s| ≤ R_max := fun i =>
      le_trans (by simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (γV₂.2 i) s)
        (le_trans (norm_le_pi_norm γV₂.2 i)
          (le_trans (norm_snd_le γV₂) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hr1 : r_min ≤ γV₁.1 1 s := le_trans (min_le_left _ _) (hs₁ (Set.mem_univ s))
    have hr2 : r_min ≤ γV₂.1 1 s := le_trans (min_le_right _ _) (hs₂ (Set.mem_univ s))
    constructor
    · refine ⟨⟨by show r_min / 2 ≤ γV₁.1 1 s; linarith,
               by show γV₁.1 1 s ≤ 2 * R_max; linarith [(abs_le.mp (hbd1 1)).2, hR_pos]⟩,
              fun i => ⟨by show -2 * R_max ≤ γV₁.1 i s; linarith [(abs_le.mp (hbd1 i)).1, hR_pos],
                        by show γV₁.1 i s ≤ 2 * R_max; linarith [(abs_le.mp (hbd1 i)).2, hR_pos]⟩,
              fun i => ⟨by show -2 * R_max ≤ γV₁.2 i s; linarith [(abs_le.mp (hbd1' i)).1, hR_pos],
                        by show γV₁.2 i s ≤ 2 * R_max; linarith [(abs_le.mp (hbd1' i)).2, hR_pos]⟩⟩
    · refine ⟨⟨by show r_min / 2 ≤ γV₂.1 1 s; linarith,
               by show γV₂.1 1 s ≤ 2 * R_max; linarith [(abs_le.mp (hbd2 1)).2, hR_pos]⟩,
              fun i => ⟨by show -2 * R_max ≤ γV₂.1 i s; linarith [(abs_le.mp (hbd2 i)).1, hR_pos],
                        by show γV₂.1 i s ≤ 2 * R_max; linarith [(abs_le.mp (hbd2 i)).2, hR_pos]⟩,
              fun i => ⟨by show -2 * R_max ≤ γV₂.2 i s; linarith [(abs_le.mp (hbd2' i)).1, hR_pos],
                        by show γV₂.2 i s ≤ 2 * R_max; linarith [(abs_le.mp (hbd2' i)).2, hR_pos]⟩⟩
  -- Lipschitz bound on `K_box`:
  let U_phase : Set (Vec4 × Vec4) := {q | 0 < q.1 1}
  have hU_open : IsOpen U_phase :=
    isOpen_lt continuous_const ((coordCLM4 1).continuous.comp continuous_fst)
  have hF_cd : ContDiffOn ℝ 1 (kerrGeodFieldPt isNorth M₁ a₁) U_phase := fun q hq =>
    (contDiffAt_kerrGeodFieldPt isNorth M₁ a₁ hq).contDiffWithinAt
  have hdf_cont : ContinuousOn (fun q => ‖fderiv ℝ (kerrGeodFieldPt isNorth M₁ a₁) q‖) K_box :=
    ((hF_cd.continuousOn_fderiv_of_isOpen hU_open le_rfl).norm).mono hK_sub
  have hK_ne : K_box.Nonempty := ⟨ptOf γV₁ ⟨0, left_mem_Icc.mpr zero_le_one⟩, (hmem_K _).1⟩
  obtain ⟨q_max, _, hq_max⟩ := hK_comp.exists_isMaxOn hK_ne hdf_cont
  let L := ‖fderiv ℝ (kerrGeodFieldPt isNorth M₁ a₁) q_max‖
  have hLip : ∀ x ∈ K_box, ∀ y ∈ K_box,
      ‖kerrGeodFieldPt isNorth M₁ a₁ x - kerrGeodFieldPt isNorth M₁ a₁ y‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy
    simpa [norm_sub_rev] using
      Convex.norm_image_sub_le_of_norm_fderiv_le
        (𝕜 := ℝ)
        (fun q hq => (contDiffAt_kerrGeodFieldPt isNorth M₁ a₁ (hK_sub q hq)).differentiableAt one_ne_zero)
        (fun q hq => hq_max hq) hK_conv hy hx
  -- Apply Grönwall to the integral difference curve on `[0, 1]`:
  let ΔR : GeodStateBCF := geodRHS_BCF isNorth M₁ a₁ γV₁ - geodRHS_BCF isNorth M₁ a₁ γV₂
  let D_curve (u : ℝ) : Vec4 × Vec4 :=
    (WithLp.toLp 2 fun i => τ * rawIntBCF01 (ΔR.1 i) u,
     WithLp.toLp 2 fun i => τ * rawIntBCF01 (ΔR.2 i) u)
  let D_deriv (u : ℝ) : Vec4 × Vec4 :=
    (WithLp.toLp 2 fun i => τ * extBCF01 (ΔR.1 i) u,
     WithLp.toLp 2 fun i => τ * extBCF01 (ΔR.2 i) u)
  have hD_hasDeriv : ∀ u : ℝ, HasDerivAt D_curve (D_deriv u) u := by
    intro u
    let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
    refine HasDerivAt.prodMk
      (eLp.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_pi.mpr fun i =>
        ((hasStrictDerivAt_rawIntBCF01 (ΔR.1 i) u).hasDerivAt).const_mul τ))
      (eLp.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_pi.mpr fun i =>
        ((hasStrictDerivAt_rawIntBCF01 (ΔR.2 i) u).hasDerivAt).const_mul τ))
  have hD_cont : ContinuousOn D_curve (Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun u => (hD_hasDeriv u).continuousAt).continuousOn
  have hD_zero : ‖D_curve 0‖ ≤ 0 := by
    have h0 : D_curve 0 = 0 := by
      refine Prod.ext ?_ ?_ <;> (ext i; simp [D_curve])
    simp [h0]
  have hD_val : ∀ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1),
      D_curve t = ptOf γV₁ ⟨t, ht⟩ - ptOf γV₂ ⟨t, ht⟩ := by
    intro t ht
    have hdiff : γV₁ - γV₂ = τ • intGeodState ΔR := by
      dsimp [ΔR]
      rw [map_sub, smul_sub]
      calc γV₁ - γV₂
          = (Y_init + τ • intGeodState (geodRHS_BCF isNorth M₁ a₁ γV₁)) -
              (Y_init + τ • intGeodState (geodRHS_BCF isNorth M₁ a₁ γV₂)) := by
            conv_lhs => rw [heq₁, heq₂]
        _ = τ • intGeodState (geodRHS_BCF isNorth M₁ a₁ γV₁) -
              τ • intGeodState (geodRHS_BCF isNorth M₁ a₁ γV₂) := by abel
    refine Prod.ext ?_ ?_
    · ext i
      have hi := congr_arg (fun q : GeodStateBCF => q.1 i ⟨t, ht⟩) hdiff
      simpa [D_curve, ptOf] using hi.symm
    · ext i
      have hi := congr_arg (fun q : GeodStateBCF => q.2 i ⟨t, ht⟩) hdiff
      simpa [D_curve, ptOf] using hi.symm
  have hD_deriv_val : ∀ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1),
      D_deriv t = τ • (kerrGeodFieldPt isNorth M₁ a₁ (ptOf γV₁ ⟨t, ht⟩) -
                       kerrGeodFieldPt isNorth M₁ a₁ (ptOf γV₂ ⟨t, ht⟩)) := by
    intro t ht
    let s : UnitInterval01 := ⟨t, ht⟩
    refine Prod.ext ?_ ?_
    · ext i
      simp [D_deriv, ΔR, geodRHS_BCF, kerrGeodFieldPt, ptOf, extBCF01_of_mem _ ht]
    · ext σ
      simp only [D_deriv, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        extBCF01_of_mem _ ht, kerrGeodFieldPt]
      change τ * ((geodRHS_BCF isNorth M₁ a₁ γV₁).2 σ s -
                  (geodRHS_BCF isNorth M₁ a₁ γV₂).2 σ s) = _
      simp only [geodRHS_BCF]
      have h1 : (-(∑ α : Fin 4, ∑ β : Fin 4, chrisBCF isNorth M₁ a₁ σ α β γV₁.1 * γV₁.2 α * γV₁.2 β)) s =
          - ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 (kerrIngoingPolarMetric4 isNorth M₁ a₁) (vecAtBCF01 γV₁.1 s) σ α β *
              γV₁.2 α s * γV₁.2 β s := by
        simp [chrisBCF_apply isNorth M₁ a₁ σ _ _ hpos₁ s]
      have h2 : (-(∑ α : Fin 4, ∑ β : Fin 4, chrisBCF isNorth M₁ a₁ σ α β γV₂.1 * γV₂.2 α * γV₂.2 β)) s =
          - ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 (kerrIngoingPolarMetric4 isNorth M₁ a₁) (vecAtBCF01 γV₂.1 s) σ α β *
              γV₂.2 α s * γV₂.2 β s := by
        simp [chrisBCF_apply isNorth M₁ a₁ σ _ _ hpos₂ s]
      rw [h1, h2]
      have hpt1 : (ptOf γV₁ ⟨t, ht⟩).1 = vecAtBCF01 γV₁.1 s := rfl
      have hpt2 : (ptOf γV₂ ⟨t, ht⟩).1 = vecAtBCF01 γV₂.1 s := rfl
      have hpt1v : ∀ a : Fin 4, (ptOf γV₁ ⟨t, ht⟩).2 a = γV₁.2 a s := fun _ => rfl
      have hpt2v : ∀ a : Fin 4, (ptOf γV₂ ⟨t, ht⟩).2 a = γV₂.2 a s := fun _ => rfl
      simp only [Prod.smul_snd, Prod.snd_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        WithLp.ofLp_toLp, hpt1, hpt2, hpt1v, hpt2v]
  have hD_bound : ∀ t ∈ Ico (0 : ℝ) 1, ‖D_deriv t‖ ≤ (|τ| * L) * ‖D_curve t‖ + 0 := by
    intro t ht
    have ht_cc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, le_of_lt ht.2⟩
    rw [hD_deriv_val ht_cc, hD_val ht_cc, add_zero, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hLip _ (hmem_K ⟨t, ht_cc⟩).1 _ (hmem_K ⟨t, ht_cc⟩).2) (abs_nonneg τ)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hD_cont
    (fun t ht => (hD_hasDeriv t).hasDerivWithinAt) hD_zero hD_bound
  have hD_eq_zero : ∀ s : UnitInterval01, ptOf γV₁ s = ptOf γV₂ s := by
    intro s
    have hle := hgron s.1 s.2
    rw [gronwallBound_ε0_δ0] at hle
    have h0 : D_curve s.1 = 0 := norm_le_zero_iff.mp hle
    rw [hD_val s.2] at h0
    exact sub_eq_zero.mp h0
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · ext s; exact congr_arg (fun v : Vec4 => v i) (congr_arg Prod.fst (hD_eq_zero s))
  · ext s; exact congr_arg (fun v : Vec4 => v i) (congr_arg Prod.snd (hD_eq_zero s))

lemma blPicardMap_eq_zero_iff (isNorth : Bool) (M₁ a₁ vK₁ r₁ : ℝ)
    (p : ℝ × ℝ × ℝ) (γV : GeodStateBCF) :
    blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, γV) = 0 ↔
      γV = blInitGeodState isNorth M₁ a₁ vK₁ r₁ p +
        p.1 • intGeodState (geodRHS_BCF isNorth M₁ a₁ γV) := by
  unfold blPicardMap
  rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm]

lemma blPicard_unique (isNorth : Bool) (M₁ a₁ vK₁ r₁ : ℝ) (p : ℝ × ℝ × ℝ)
    {γV₁ γV₂ : GeodStateBCF}
    (hpos₁ : γV₁ ∈ geodPosDomainBCF) (hpos₂ : γV₂ ∈ geodPosDomainBCF)
    (heq₁ : blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, γV₁) = 0)
    (heq₂ : blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, γV₂) = 0) :
    γV₁ = γV₂ :=
  geodPicard_unique isNorth M₁ a₁ p.1 (blInitGeodState isNorth M₁ a₁ vK₁ r₁ p) hpos₁ hpos₂
    ((blPicardMap_eq_zero_iff _ _ _ _ _ p γV₁).mp heq₁)
    ((blPicardMap_eq_zero_iff _ _ _ _ _ p γV₂).mp heq₂)

open Classical in
/-- Unique Picard geodesic curve solution in `geodPosDomainBCF` whenever it exists, defaulting to
`blInitGeodState` outside the existence neighborhood. -/
def blGeodSol (isNorth : Bool) (M₁ a₁ vK₁ r₁ : ℝ) (p : ℝ × ℝ × ℝ) : GeodStateBCF :=
  if h : ∃ γV ∈ geodPosDomainBCF, blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, γV) = 0
  then Classical.choose h
  else blInitGeodState isNorth M₁ a₁ vK₁ r₁ p

lemma blGeodSol_eq_of_sol (isNorth : Bool) (M₁ a₁ vK₁ r₁ : ℝ) (p : ℝ × ℝ × ℝ)
    {γV : GeodStateBCF} (hpos : γV ∈ geodPosDomainBCF)
    (hsol : blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, γV) = 0) :
    blGeodSol isNorth M₁ a₁ vK₁ r₁ p = γV := by
  classical
  have hex : ∃ q ∈ geodPosDomainBCF, blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, q) = 0 :=
    ⟨γV, hpos, hsol⟩
  have hdef : blGeodSol isNorth M₁ a₁ vK₁ r₁ p = Classical.choose hex := by
    unfold blGeodSol; exact dite_eq_left_of_eq_true (eq_true hex)
  rcases Classical.choose_spec hex with ⟨hc_pos, hc_sol⟩
  rw [hdef]
  exact blPicard_unique isNorth M₁ a₁ vK₁ r₁ p hc_pos hpos hc_sol hsol

lemma blGeodSol_zero (isNorth : Bool) {M₁ r₁ : ℝ} (_hM₁ : 0 ≤ M₁) (hr₁ : 0 < r₁)
    (a₁ vK₁ X Y : ℝ) :
    blGeodSol isNorth M₁ a₁ vK₁ r₁ (0, X, Y) =
      blInitGeodState isNorth M₁ a₁ vK₁ r₁ (0, X, Y) := by
  apply blGeodSol_eq_of_sol
  · intro s
    show 0 < (blInitGeodState isNorth M₁ a₁ vK₁ r₁ (0, X, Y)).1 1 s
    simpa [blInitGeodState] using hr₁
  · simp [blPicardMap]

/-- Uniform real-analytic existence radius `δ_ode > 0` across the compact closed disk
`{X² + Y² ≤ 4}` and both stereographic charts `isNorth ∈ {true, false}`. -/
lemma exists_blGeodDelta {M₁ a₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (_ha₁ : |a₁| ≤ M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁ < r₁) (vK₁ : ℝ) :
    ∃ δ_ode : ℝ, 0 < δ_ode ∧
      ∀ (isNorth : Bool) (p : ℝ × ℝ × ℝ),
        |p.1| < δ_ode → p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 →
          ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blGeodSol isNorth M₁ a₁ vK₁ r₁) p ∧
          blGeodSol isNorth M₁ a₁ vK₁ r₁ p ∈ geodPosDomainBCF ∧
          blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, blGeodSol isNorth M₁ a₁ vK₁ r₁ p) = 0 := by
  have hr_pos : 0 < r₁ := pos_of_gt_kerrOuterHorizonRadius hM₁ hr₁
  -- Step 1: Pointwise local IFT neighborhood for a fixed `isNorth` and `XY₀ ∈ ℝ × ℝ`:
  have hloc : ∀ (isNorth : Bool) (XY₀ : ℝ × ℝ),
      ∃ r_pt : ℝ, 0 < r_pt ∧
        ∀ p : ℝ × ℝ × ℝ, |p.1| < r_pt → dist p.2 XY₀ < r_pt →
          ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blGeodSol isNorth M₁ a₁ vK₁ r₁) p ∧
          blGeodSol isNorth M₁ a₁ vK₁ r₁ p ∈ geodPosDomainBCF ∧
          blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, blGeodSol isNorth M₁ a₁ vK₁ r₁ p) = 0 := by
    intro isNorth XY₀
    let p₀ : ℝ × ℝ × ℝ := (0, XY₀)
    let γV₀ : GeodStateBCF := blInitGeodState isNorth M₁ a₁ vK₁ r₁ p₀
    let u₀ : (ℝ × ℝ × ℝ) × GeodStateBCF := (p₀, γV₀)
    have hu₀ : γV₀ ∈ geodPosDomainBCF := fun s => by
      show 0 < γV₀.1 1 s; simpa [γV₀, blInitGeodState] using hr_pos
    have cdf : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blPicardMap isNorth M₁ a₁ vK₁ r₁) u₀ :=
      contDiffAt_blPicardMap isNorth hM₁ hr_pos a₁ vK₁ hu₀
    have hpu₀ : blPicardMap isNorth M₁ a₁ vK₁ r₁ u₀ = 0 := by
      simp [blPicardMap, u₀, p₀, γV₀]
    have hslice_deriv :
        fderiv ℝ (blPicardMap isNorth M₁ a₁ vK₁ r₁) u₀ ∘L
          ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) GeodStateBCF =
        ContinuousLinearMap.id ℝ GeodStateBCF := by
      have hcomp : HasFDerivAt
          ((blPicardMap isNorth M₁ a₁ vK₁ r₁) ∘ (fun q : GeodStateBCF => (p₀, q)))
          (fderiv ℝ (blPicardMap isNorth M₁ a₁ vK₁ r₁) u₀ ∘L
            ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) GeodStateBCF) γV₀ :=
        ((cdf.differentiableAt (by simp)).hasFDerivAt).comp γV₀ (hasFDerivAt_prodMk_right p₀ γV₀)
      have hfn : ((blPicardMap isNorth M₁ a₁ vK₁ r₁) ∘ (fun q : GeodStateBCF => (p₀, q))) =
          fun q : GeodStateBCF => q - γV₀ := by
        ext q : 1
        simp [Function.comp, blPicardMap, p₀, γV₀]
      rw [hfn] at hcomp
      exact hcomp.unique ((hasFDerivAt_id γV₀).sub_const γV₀)
    have if₂ : (fderiv ℝ (blPicardMap isNorth M₁ a₁ vK₁ r₁) u₀ ∘L
        ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) GeodStateBCF).IsInvertible := by
      rw [hslice_deriv]
      exact ⟨ContinuousLinearEquiv.refl ℝ GeodStateBCF, rfl⟩
    let ψ := cdf.implicitFunction (by simp) if₂
    have hψ_cd0 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) ψ p₀ :=
      cdf.contDiffAt_implicitFunction (by simp) if₂
    have hψ_self : ψ p₀ = γV₀ := cdf.implicitFunction_apply_self (by simp) if₂
    have hev_cd : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ (⊤ : WithTop ℕ∞) ψ p :=
      hψ_cd0.eventually (by simp)
    have hev_eq : ∀ᶠ p in 𝓝 p₀, blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, ψ p) = 0 := by
      filter_upwards [cdf.eventually_apply_implicitFunction (by simp) if₂] with p hp
      exact hp.trans hpu₀
    have hev_pos : ∀ᶠ p in 𝓝 p₀, ψ p ∈ geodPosDomainBCF := by
      have hcont : ContinuousAt ψ p₀ := (hψ_cd0.differentiableAt (by simp)).continuousAt
      exact hcont.preimage_mem_nhds (by rw [hψ_self]; exact isOpen_geodPosDomainBCF.mem_nhds hu₀)
    obtain ⟨r_pt, hr_pt_pos, hball⟩ :=
      Metric.eventually_nhds_iff_ball.mp ((hev_cd.and hev_pos).and hev_eq)
    refine ⟨r_pt, hr_pt_pos, fun p hτ hXY => ?_⟩
    have hp_in_ball : ∀ q : ℝ × ℝ × ℝ, |q.1| < r_pt → dist q.2 XY₀ < r_pt →
        q ∈ Metric.ball p₀ r_pt := by
      intro q hq1 hq2
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ hq2
      simpa [p₀, Real.dist_eq] using hq1
    have hOpen_box : IsOpen {q : ℝ × ℝ × ℝ | |q.1| < r_pt ∧ dist q.2 XY₀ < r_pt} :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_snd.dist continuous_const) continuous_const)
    have heq_on_box : ∀ q : ℝ × ℝ × ℝ, |q.1| < r_pt → dist q.2 XY₀ < r_pt →
        blGeodSol isNorth M₁ a₁ vK₁ r₁ q = ψ q := fun q hq1 hq2 => by
      have hq := hball q (hp_in_ball q hq1 hq2)
      exact blGeodSol_eq_of_sol isNorth M₁ a₁ vK₁ r₁ q hq.1.2 hq.2
    have hp_props := hball p (hp_in_ball p hτ hXY)
    have hev_sol : blGeodSol isNorth M₁ a₁ vK₁ r₁ =ᶠ[𝓝 p] ψ :=
      Filter.eventually_of_mem (hOpen_box.mem_nhds ⟨hτ, hXY⟩) fun q hq => heq_on_box q hq.1 hq.2
    have hsol_eq : blGeodSol isNorth M₁ a₁ vK₁ r₁ p = ψ p := heq_on_box p hτ hXY
    exact ⟨hp_props.1.1.congr_of_eventuallyEq hev_sol,
           by rw [hsol_eq]; exact hp_props.1.2,
           by rw [hsol_eq]; exact hp_props.2⟩
  -- Step 2: Uniform radius across compact `closedDisk2 = {XY | XY.1² + XY.2² ≤ 4}` and `Bool`:
  let K_disk : Set (ℝ × ℝ) := {XY | XY.1 ^ 2 + XY.2 ^ 2 ≤ 4}
  have hK_closed : IsClosed K_disk :=
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hK_bdd : Bornology.IsBounded K_disk := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
    refine ⟨3, fun XY hXY => ?_⟩
    rw [Metric.mem_closedBall, Prod.dist_eq]
    have hXY' : XY.1 ^ 2 + XY.2 ^ 2 ≤ 4 := hXY
    have h1 : |XY.1| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg XY.2, hXY'],
      by nlinarith [sq_nonneg XY.2, hXY']⟩
    have h2 : |XY.2| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg XY.1, hXY'],
      by nlinarith [sq_nonneg XY.1, hXY']⟩
    simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
    exact max_le (by linarith) (by linarith)
  have hK_comp : IsCompact K_disk := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  choose r_fun hr_pos_fun hr_spec using fun XY : ℝ × ℝ =>
    show ∃ r_pt : ℝ, 0 < r_pt ∧ ∀ (b : Bool) (p : ℝ × ℝ × ℝ),
        |p.1| < r_pt → dist p.2 XY < r_pt →
          ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blGeodSol b M₁ a₁ vK₁ r₁) p ∧
          blGeodSol b M₁ a₁ vK₁ r₁ p ∈ geodPosDomainBCF ∧
          blPicardMap b M₁ a₁ vK₁ r₁ (p, blGeodSol b M₁ a₁ vK₁ r₁ p) = 0 from by
      obtain ⟨rT, hrT_pos, hT⟩ := hloc true XY
      obtain ⟨rF, hrF_pos, hF⟩ := hloc false XY
      refine ⟨min rT rF, lt_min hrT_pos hrF_pos, fun b p hτ hXY => ?_⟩
      cases b
      · exact hF p (lt_of_lt_of_le hτ (min_le_right _ _)) (lt_of_lt_of_le hXY (min_le_right _ _))
      · exact hT p (lt_of_lt_of_le hτ (min_le_left _ _)) (lt_of_lt_of_le hXY (min_le_left _ _))
  obtain ⟨t_fin, _, hcover⟩ :=
    hK_comp.elim_nhds_subcover (fun XY => Metric.ball XY (r_fun XY))
      (fun XY _ => Metric.ball_mem_nhds XY (hr_pos_fun XY))

  have ht_ne : t_fin.Nonempty := by
    have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ K_disk := by show (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 4; norm_num
    have hu := hcover h0_mem
    rw [Set.mem_iUnion₂] at hu
    rcases hu with ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  refine ⟨t_fin.inf' ht_ne r_fun, (Finset.lt_inf'_iff ht_ne).mpr fun XY _ => hr_pos_fun XY,
    fun b p hτ hXY_disk => ?_⟩
  have hu := hcover hXY_disk
  rw [Set.mem_iUnion₂] at hu
  rcases hu with ⟨XY₀, hXY₀_mem, hdist⟩
  have hle : t_fin.inf' ht_ne r_fun ≤ r_fun XY₀ := Finset.inf'_le r_fun hXY₀_mem
  exact hr_spec XY₀ b p (lt_of_lt_of_le hτ hle) (Metric.mem_ball.mp hdist)

def sOne01 : UnitInterval01 := ⟨1, right_mem_Icc.mpr zero_le_one⟩

def evalBCF01 (s : UnitInterval01) : BCF01 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => f s
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
    1
    (fun f => by rw [one_mul]; exact BoundedContinuousFunction.norm_coe_le_norm f s)

@[simp]
lemma evalBCF01_apply (s : UnitInterval01) (f : BCF01) : evalBCF01 s f = f s := rfl

/-- Outgoing null hypersurface map `Φ₀(b)(u, v, X, Y)` obtained by evaluating the `C^ω` geodesic
flow starting on `{v_K = vK₁, r = r₁}` along `L₀` at affine time `τ = v - v₁`. -/
def blSlicePhi0 (isNorth : Bool) (M₁ a₁ v₁ vK₁ r₁ : ℝ) (w : Vec4) : Vec4 :=
  vecAtBCF01 (blGeodSol isNorth M₁ a₁ vK₁ r₁ (w 1 - v₁, w 2, w 3)).1 sOne01

def blSliceVel (isNorth : Bool) (M₁ a₁ v₁ vK₁ r₁ : ℝ) (w : Vec4) : Vec4 :=
  vecAtBCF01 (blGeodSol isNorth M₁ a₁ vK₁ r₁ (w 1 - v₁, w 2, w 3)).2 sOne01

lemma blSlicePhi0_projH4 (isNorth : Bool) (M₁ a₁ v₁ vK₁ r₁ : ℝ) (w : Vec4) :
    blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁ (projH4 w) =
      blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁ w := by
  have h1 : (projH4 w) 1 = w 1 := by simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
  have h2 : (projH4 w) 2 = w 2 := by simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
  have h3 : (projH4 w) 3 = w 3 := by simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
  simp only [blSlicePhi0, h1, h2, h3]

lemma contDiffAt_blParamMap (v₁ : ℝ) (w : Vec4) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun z : Vec4 => (z 1 - v₁, z 2, z 3)) w :=
  ((coordCLM4 1).contDiff.contDiffAt.sub contDiffAt_const).prodMk
    (((coordCLM4 2).contDiff.contDiffAt).prodMk (coordCLM4 3).contDiff.contDiffAt)

lemma contDiffAt_blSlicePhi0_and_Vel (isNorth : Bool) (M₁ a₁ v₁ vK₁ r₁ : ℝ)
    {w : Vec4}
    (hcd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blGeodSol isNorth M₁ a₁ vK₁ r₁)
      (w 1 - v₁, w 2, w 3)) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁) w ∧
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blSliceVel isNorth M₁ a₁ v₁ vK₁ r₁) w := by
  let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
  have hcomp := hcd.comp w (contDiffAt_blParamMap v₁ w)
  constructor
  · change ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun z : Vec4 => eLp (fun i => evalBCF01 sOne01 ((blGeodSol isNorth M₁ a₁ vK₁ r₁ (z 1 - v₁, z 2, z 3)).1 i))) w
    refine eLp.contDiff.contDiffAt.comp w (contDiffAt_pi.mpr fun i => ?_)
    exact (evalBCF01 sOne01).contDiff.contDiffAt.comp w
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => BCF01) i).contDiff.contDiffAt).comp w
        (contDiffAt_fst.comp w hcomp))
  · change ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun z : Vec4 => eLp (fun i => evalBCF01 sOne01 ((blGeodSol isNorth M₁ a₁ vK₁ r₁ (z 1 - v₁, z 2, z 3)).2 i))) w
    refine eLp.contDiff.contDiffAt.comp w (contDiffAt_pi.mpr fun i => ?_)
    exact (evalBCF01 sOne01).contDiff.contDiffAt.comp w
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => BCF01) i).contDiff.contDiffAt).comp w
        (contDiffAt_snd.comp w hcomp))

/-- Time-rescaling invariance of `BCF01` integration:
`s * ∫_0^u f(s * r) dr = ∫_0^{s * u} f(r) dr` for all `s, u ∈ [0, 1]`. -/
def rescaleBCF01 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (f : BCF01) : BCF01 :=
  have hmem : ∀ t : UnitInterval01, s * t.1 ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg hs.1 t.2.1, by nlinarith [hs.1, hs.2, t.2.1, t.2.2]⟩
  BoundedContinuousFunction.mkOfCompact
    ⟨fun t : UnitInterval01 => f ⟨s * t.1, hmem t⟩,
     f.continuous.comp ((continuous_const.mul continuous_subtype_val).subtype_mk hmem)⟩

@[simp]
lemma rescaleBCF01_apply {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (f : BCF01) (t : UnitInterval01) :
    rescaleBCF01 hs f t =
      f ⟨s * t.1, ⟨mul_nonneg hs.1 t.2.1, by nlinarith [hs.1, hs.2, t.2.1, t.2.2]⟩⟩ := rfl

lemma mul_rawIntBCF01_rescale {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (f : BCF01)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    s * rawIntBCF01 (rescaleBCF01 hs f) u = rawIntBCF01 f (s * u) := by
  let diffFn : ℝ → ℝ := fun r => s * rawIntBCF01 (rescaleBCF01 hs f) r - rawIntBCF01 f (s * r)
  have hderiv : ∀ r : ℝ,
      HasDerivAt diffFn
        (s * extBCF01 (rescaleBCF01 hs f) r - extBCF01 f (s * r) * s) r := fun r => by
    have h1 := ((hasStrictDerivAt_rawIntBCF01 (rescaleBCF01 hs f) r).hasDerivAt).const_mul s
    have h2 := ((hasStrictDerivAt_rawIntBCF01 f (s * r)).hasDerivAt).comp r
      (((hasDerivAt_id r).const_mul s).congr_deriv (by ring))
    exact h1.sub h2
  have hzero_deriv : ∀ r ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt diffFn 0 (Ici r) r := by
    intro r hr
    have hr_cc : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, le_of_lt hr.2⟩
    have hsr_cc : s * r ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 hr_cc.1, by nlinarith [hs.1, hs.2, hr_cc.1, hr_cc.2]⟩
    have hval : s * extBCF01 (rescaleBCF01 hs f) r - extBCF01 f (s * r) * s = 0 := by
      rw [extBCF01_of_mem _ hr_cc, extBCF01_of_mem _ hsr_cc, rescaleBCF01_apply]
      ring
    simpa [hval] using (hderiv r).hasDerivWithinAt
  have hcont : ContinuousOn diffFn (Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun r => (hderiv r).continuousAt).continuousOn
  have h0 : ‖diffFn 0‖ ≤ 0 := by
    have hz : diffFn 0 = 0 := by simp [diffFn]
    simp [hz]
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (K := 0) (ε := 0) hcont hzero_deriv h0
    (fun r _ => by simp) u hu
  rw [gronwallBound_ε0_δ0] at hgron
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgron)

lemma blGeodSol_rescale (isNorth : Bool) (M₁ a₁ vK₁ r₁ : ℝ)
    {p : ℝ × ℝ × ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hpos : blGeodSol isNorth M₁ a₁ vK₁ r₁ p ∈ geodPosDomainBCF)
    (hsol : blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, blGeodSol isNorth M₁ a₁ vK₁ r₁ p) = 0) :
    let γV := blGeodSol isNorth M₁ a₁ vK₁ r₁ p
    blGeodSol isNorth M₁ a₁ vK₁ r₁ (s * p.1, p.2) =
      (fun i => rescaleBCF01 hs (γV.1 i), fun i => rescaleBCF01 hs (γV.2 i)) := by
  intro γV
  let γV_s : GeodStateBCF := (fun i => rescaleBCF01 hs (γV.1 i), fun i => rescaleBCF01 hs (γV.2 i))
  apply blGeodSol_eq_of_sol
  · intro t
    show 0 < γV.1 1 ⟨s * t.1, _⟩
    exact hpos _
  · rw [blPicardMap_eq_zero_iff] at hsol ⊢
    have hRHS : geodRHS_BCF isNorth M₁ a₁ γV_s =
        (fun i => rescaleBCF01 hs ((geodRHS_BCF isNorth M₁ a₁ γV).1 i),
         fun i => rescaleBCF01 hs ((geodRHS_BCF isNorth M₁ a₁ γV).2 i)) := by
      refine Prod.ext (funext fun i => ?_) (funext fun σ => ?_)
      · ext t; rfl
      · ext t
        let st : UnitInterval01 := ⟨s * t.1, ⟨mul_nonneg hs.1 t.2.1, by nlinarith [hs.1, hs.2, t.2.1, t.2.2]⟩⟩
        have hpos_s : γV_s ∈ geodPosDomainBCF := fun r => hpos _
        have hvec : vecAtBCF01 γV_s.1 t = vecAtBCF01 γV.1 st := by
          ext j; rfl
        show (-(∑ α : Fin 4, ∑ β : Fin 4,
            chrisBCF isNorth M₁ a₁ σ α β γV_s.1 * γV_s.2 α * γV_s.2 β)) t =
          (-(∑ α : Fin 4, ∑ β : Fin 4,
            chrisBCF isNorth M₁ a₁ σ α β γV.1 * γV.2 α * γV.2 β)) st
        simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply,
          BoundedContinuousFunction.coe_sum, Finset.sum_apply,
          BoundedContinuousFunction.coe_mul, Pi.mul_apply]
        congr 1
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [chrisBCF_apply isNorth M₁ a₁ σ α β hpos_s t,
          chrisBCF_apply isNorth M₁ a₁ σ α β hpos st, hvec]
        rfl
    rw [hRHS]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · ext t
      let st : UnitInterval01 := ⟨s * t.1, ⟨mul_nonneg hs.1 t.2.1, by nlinarith [hs.1, hs.2, t.2.1, t.2.2]⟩⟩
      have h1 := congr_arg (fun q : GeodStateBCF => q.1 i st) hsol
      change γV.1 i st =
        (blInitGeodState isNorth M₁ a₁ vK₁ r₁ (s * p.1, p.2)).1 i t +
          (s * p.1) * rawIntBCF01 (rescaleBCF01 hs ((geodRHS_BCF isNorth M₁ a₁ γV).1 i)) t.1
      have hinit : (blInitGeodState isNorth M₁ a₁ vK₁ r₁ (s * p.1, p.2)).1 i t =
          (blInitGeodState isNorth M₁ a₁ vK₁ r₁ p).1 i st := rfl
      rw [hinit, mul_comm s p.1, mul_assoc, mul_rawIntBCF01_rescale hs _ t.2]
      exact h1
    · ext t
      let st : UnitInterval01 := ⟨s * t.1, ⟨mul_nonneg hs.1 t.2.1, by nlinarith [hs.1, hs.2, t.2.1, t.2.2]⟩⟩
      have h2 := congr_arg (fun q : GeodStateBCF => q.2 i st) hsol
      change γV.2 i st =
        (blInitGeodState isNorth M₁ a₁ vK₁ r₁ (s * p.1, p.2)).2 i t +
          (s * p.1) * rawIntBCF01 (rescaleBCF01 hs ((geodRHS_BCF isNorth M₁ a₁ γV).2 i)) t.1
      have hinit : (blInitGeodState isNorth M₁ a₁ vK₁ r₁ (s * p.1, p.2)).2 i t =
          (blInitGeodState isNorth M₁ a₁ vK₁ r₁ p).2 i st := rfl
      rw [hinit, mul_comm s p.1, mul_assoc, mul_rawIntBCF01_rescale hs _ t.2]
      exact h2

/-- Along `cylH4 (v₁ - δ) (v₁ + δ)` (`2 * δ ≤ δ_ode`), `v ↦ blSlicePhi0` has exact `v`-tangent
`blSliceVel` and vanishing covariant acceleration `covAccel1Vec4 = 0`. -/
lemma blSlicePhi0_tangent1_and_covAccel (isNorth : Bool) (M₁ a₁ v₁ vK₁ r₁ : ℝ)
    {δ δ_ode : ℝ} (hδ_pos : 0 < δ) (h2δ : 2 * δ ≤ δ_ode)
    (hspec : ∀ p : ℝ × ℝ × ℝ, |p.1| < δ_ode → p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 →
      ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blGeodSol isNorth M₁ a₁ vK₁ r₁) p ∧
      blGeodSol isNorth M₁ a₁ vK₁ r₁ p ∈ geodPosDomainBCF ∧
      blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, blGeodSol isNorth M₁ a₁ vK₁ r₁ p) = 0) :
    let Φ₀ := blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁
    let g_K := kerrIngoingPolarMetric4 isNorth M₁ a₁
    (∀ w ∈ cylH4 (v₁ - δ) (v₁ + δ),
      sliceTangentVec4 Φ₀ 1 w = blSliceVel isNorth M₁ a₁ v₁ vK₁ r₁ (projH4 w)) ∧
    (∀ p ∈ cylH4 (v₁ - δ) (v₁ + δ), p 0 = 0 →
      covAccel1Vec4 g_K Φ₀ p = (0 : ℝ) • sliceTangentVec4 Φ₀ 1 p) := by
  intro Φ₀ g_K
  let Vel := blSliceVel isNorth M₁ a₁ v₁ vK₁ r₁
  have hmem_ode : ∀ z ∈ cylH4 (v₁ - δ) (v₁ + δ),
      |z 1 - v₁| < δ_ode ∧ (z 2) ^ 2 + (z 3) ^ 2 ≤ 4 := fun z hz =>
    ⟨by have h1 := hz.1.1; have h2 := hz.1.2; rw [abs_lt]; constructor <;> linarith,
     le_of_lt hz.2⟩
  have hΦV_cd : ∀ z ∈ cylH4 (v₁ - δ) (v₁ + δ),
      ContDiffAt ℝ (⊤ : WithTop ℕ∞) Φ₀ z ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) Vel z := fun z hz =>
    contDiffAt_blSlicePhi0_and_Vel isNorth M₁ a₁ v₁ vK₁ r₁
      (hspec _ (hmem_ode z hz).1 (hmem_ode z hz).2).1
  -- Interior `s = 1 / 2` derivative calculation for `z` with `z 0 = 0` and `z 1 ≠ v₁`:
  have h_away : ∀ z ∈ cylH4 (v₁ - δ) (v₁ + δ), z 0 = 0 → z 1 ≠ v₁ →
      (∀ i : Fin 4, pderiv4 1 (fun u => Φ₀ u i) z = Vel z i) ∧
      (∀ σ : Fin 4,
        pderiv4 1 (fun u => Vel u σ) z =
          - ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g_K (Φ₀ z) σ α β * Vel z α * Vel z β) := by
    intro z hz hz0 hzne
    let τ₀ : ℝ := 2 * (z 1 - v₁)
    have hτ₀_ne : τ₀ ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hzne)
    have hτ₀_lt : |τ₀| < δ_ode := by
      have habs : |z 1 - v₁| < δ :=
        abs_lt.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
      rw [show |τ₀| = 2 * |z 1 - v₁| by dsimp [τ₀]; rw [abs_mul, abs_of_pos two_pos]]
      linarith
    have hXY : (z 2) ^ 2 + (z 3) ^ 2 ≤ 4 := le_of_lt hz.2
    obtain ⟨_, hpos₀, hsol₀⟩ := hspec (τ₀, z 2, z 3) hτ₀_lt hXY
    let γV₀ := blGeodSol isNorth M₁ a₁ vK₁ r₁ (τ₀, z 2, z 3)
    have hs_half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let sHalf : UnitInterval01 := ⟨1 / 2, hs_half⟩
    -- Curve `c(s) = mkVec4 0 (v₁ + s * τ₀) (z 2) (z 3)` passes through `z` at `s = 1 / 2`:
    let c_line : ℝ → Vec4 := fun s => z + (s - 1 / 2) • (τ₀ • basisVec4 1)
    have hc_at : ∀ s : ℝ, c_line s = mkVec4 0 (v₁ + s * τ₀) (z 2) (z 3) := by
      intro s; ext j; fin_cases j <;> simp [c_line, basisVec4_apply, hz0, τ₀]; ring
    have hc_half : c_line (1 / 2) = z := by simp [c_line]
    have hsol_eq := (blPicardMap_eq_zero_iff isNorth M₁ a₁ vK₁ r₁ (τ₀, z 2, z 3) γV₀).mp hsol₀
    -- Along `s ∈ Ioo 0 1`, `Φ₀ (c_line s)` and `Vel (c_line s)` match the integral representation:
    have hev_Φ : ∀ i : Fin 4,
        (fun s : ℝ => Φ₀ (c_line s) i) =ᶠ[𝓝 (1 / 2 : ℝ)]
        fun s : ℝ => (blInitGeodState isNorth M₁ a₁ vK₁ r₁ (τ₀, z 2, z 3)).1 i sOne01 +
          τ₀ * rawIntBCF01 ((geodRHS_BCF isNorth M₁ a₁ γV₀).1 i) s := by
      intro i
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
        with s hs_oo
      have hs_cc : s ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hs_oo.1, le_of_lt hs_oo.2⟩
      rw [hc_at s]
      show (blGeodSol isNorth M₁ a₁ vK₁ r₁ ((v₁ + s * τ₀) - v₁, z 2, z 3)).1 i sOne01 = _
      rw [show (v₁ + s * τ₀) - v₁ = s * τ₀ by ring,
        blGeodSol_rescale isNorth M₁ a₁ vK₁ r₁ hs_cc hpos₀ hsol₀]
      have h1 := congr_arg (fun q : GeodStateBCF => q.1 i ⟨s, hs_cc⟩) hsol_eq
      simpa [rescaleBCF01, sOne01, blInitGeodState] using h1
    have hev_V : ∀ σ : Fin 4,
        (fun s : ℝ => Vel (c_line s) σ) =ᶠ[𝓝 (1 / 2 : ℝ)]
        fun s : ℝ => (blInitGeodState isNorth M₁ a₁ vK₁ r₁ (τ₀, z 2, z 3)).2 σ sOne01 +
          τ₀ * rawIntBCF01 ((geodRHS_BCF isNorth M₁ a₁ γV₀).2 σ) s := by
      intro σ
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
        with s hs_oo
      have hs_cc : s ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hs_oo.1, le_of_lt hs_oo.2⟩
      rw [hc_at s]
      show (blGeodSol isNorth M₁ a₁ vK₁ r₁ ((v₁ + s * τ₀) - v₁, z 2, z 3)).2 σ sOne01 = _
      rw [show (v₁ + s * τ₀) - v₁ = s * τ₀ by ring,
        blGeodSol_rescale isNorth M₁ a₁ vK₁ r₁ hs_cc hpos₀ hsol₀]
      have h2 := congr_arg (fun q : GeodStateBCF => q.2 σ ⟨s, hs_cc⟩) hsol_eq
      simpa [rescaleBCF01, sOne01, blInitGeodState] using h2
    have hval_half : vecAtBCF01 γV₀.1 sHalf = Φ₀ z ∧ vecAtBCF01 γV₀.2 sHalf = Vel z := by
      have hres := blGeodSol_rescale isNorth M₁ a₁ vK₁ r₁ hs_half hpos₀ hsol₀
      dsimp only at hres
      have harg : ((1 / 2 : ℝ) * τ₀, z 2, z 3) = (z 1 - v₁, z 2, z 3) := by
        refine Prod.ext ?_ rfl; simp [τ₀]
      rw [harg] at hres
      constructor
      · ext i
        show γV₀.1 i sHalf = (blGeodSol isNorth M₁ a₁ vK₁ r₁ (z 1 - v₁, z 2, z 3)).1 i sOne01
        rw [hres]; simp [rescaleBCF01, sOne01, sHalf, γV₀]
      · ext i
        show γV₀.2 i sHalf = (blGeodSol isNorth M₁ a₁ vK₁ r₁ (z 1 - v₁, z 2, z 3)).2 i sOne01
        rw [hres]; simp [rescaleBCF01, sOne01, sHalf, γV₀]
    have hc_deriv : HasDerivAt c_line (τ₀ • basisVec4 1) (1 / 2) := by
      have h1 : HasDerivAt (fun s : ℝ => s - 1 / 2) 1 (1 / 2) :=
        (hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)
      exact ((h1.smul_const (τ₀ • basisVec4 1)).const_add z).congr_deriv (by simp)
    -- Chain rule along `c_line` for any differentiable scalar `F : Vec4 → ℝ` at `z`:
    have hchain_1 : ∀ {F : Vec4 → ℝ}, DifferentiableAt ℝ F z →
        HasDerivAt (fun s : ℝ => F (c_line s)) (τ₀ * pderiv4 1 F z) (1 / 2) := by
      intro F hF
      have hfF : HasFDerivAt F (fderiv ℝ F z) (c_line (1 / 2)) := by
        rw [hc_half]; exact hF.hasFDerivAt
      have hd := hfF.comp_hasDerivAt (1 / 2) hc_deriv
      refine hd.congr_deriv ?_
      rw [map_smul, smul_eq_mul]; rfl
    constructor
    · intro i
      have hdF : DifferentiableAt ℝ (fun u => Φ₀ u i) z :=
        (((coordCLM4 i).contDiff.contDiffAt.comp z (hΦV_cd z hz).1).differentiableAt (by simp))
      have hd1 := hchain_1 hdF
      have hd2 : HasDerivAt (fun s : ℝ => Φ₀ (c_line s) i)
          (τ₀ * extBCF01 ((geodRHS_BCF isNorth M₁ a₁ γV₀).1 i) (1 / 2)) (1 / 2) :=
        (((hasStrictDerivAt_rawIntBCF01 ((geodRHS_BCF isNorth M₁ a₁ γV₀).1 i) (1 / 2)).hasDerivAt.const_mul τ₀).const_add _).congr_of_eventuallyEq (hev_Φ i)
      have heq := hd1.unique hd2
      rw [extBCF01_of_mem _ hs_half] at heq
      have hRHS_i : (geodRHS_BCF isNorth M₁ a₁ γV₀).1 i sHalf = Vel z i := by
        simpa [geodRHS_BCF] using congr_arg (fun v : Vec4 => v i) hval_half.2
      rw [hRHS_i] at heq
      exact mul_left_cancel₀ hτ₀_ne heq
    · intro σ
      have hdF : DifferentiableAt ℝ (fun u => Vel u σ) z :=
        (((coordCLM4 σ).contDiff.contDiffAt.comp z (hΦV_cd z hz).2).differentiableAt (by simp))
      have hd1 := hchain_1 hdF
      have hd2 : HasDerivAt (fun s : ℝ => Vel (c_line s) σ)
          (τ₀ * extBCF01 ((geodRHS_BCF isNorth M₁ a₁ γV₀).2 σ) (1 / 2)) (1 / 2) :=
        (((hasStrictDerivAt_rawIntBCF01 ((geodRHS_BCF isNorth M₁ a₁ γV₀).2 σ) (1 / 2)).hasDerivAt.const_mul τ₀).const_add _).congr_of_eventuallyEq (hev_V σ)
      have heq := hd1.unique hd2
      rw [extBCF01_of_mem _ hs_half] at heq
      have hRHS_σ : (geodRHS_BCF isNorth M₁ a₁ γV₀).2 σ sHalf =
          - ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g_K (Φ₀ z) σ α β * Vel z α * Vel z β := by
        show (-(∑ α : Fin 4, ∑ β : Fin 4, chrisBCF isNorth M₁ a₁ σ α β γV₀.1 * γV₀.2 α * γV₀.2 β)) sHalf = _
        simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply,
          BoundedContinuousFunction.coe_sum, Finset.sum_apply,
          BoundedContinuousFunction.coe_mul, Pi.mul_apply]
        congr 1
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        have hVα : γV₀.2 α sHalf = Vel z α := congr_arg (fun v : Vec4 => v α) hval_half.2
        have hVβ : γV₀.2 β sHalf = Vel z β := congr_arg (fun v : Vec4 => v β) hval_half.2
        rw [chrisBCF_apply isNorth M₁ a₁ σ α β hpos₀ sHalf, hval_half.1, hVα, hVβ]
      rw [hRHS_σ] at heq
      exact mul_left_cancel₀ hτ₀_ne heq
  -- Extend from `z 1 ≠ v₁` to all `p ∈ cylH4 (v₁ - δ) (v₁ + δ)` (`p 0 = 0`) by continuity along `v`:
  have hΦ_cd2 : ContDiffOn ℝ 2 Φ₀ (cylH4 (v₁ - δ) (v₁ + δ)) := fun z hz =>
    ((hΦV_cd z hz).1.of_le (by simp)).contDiffWithinAt
  have hVel_cd2 : ContDiffOn ℝ 2 Vel (cylH4 (v₁ - δ) (v₁ + δ)) := fun z hz =>
    ((hΦV_cd z hz).2.of_le (by simp)).contDiffWithinAt
  have hopen_cyl := isOpen_cylH4 (v₁ - δ) (v₁ + δ)
  have hΦ_maps : MapsTo Φ₀ (cylH4 (v₁ - δ) (v₁ + δ)) kerrPositiveRadiusDomain4 := fun z hz =>
    (hspec _ (hmem_ode z hz).1 (hmem_ode z hz).2).2.1 sOne01
  have h_all : ∀ p ∈ cylH4 (v₁ - δ) (v₁ + δ), p 0 = 0 →
      (∀ i : Fin 4, pderiv4 1 (fun u => Φ₀ u i) p = Vel p i) ∧
      (∀ σ : Fin 4,
        pderiv4 1 (fun u => Vel u σ) p =
          - ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g_K (Φ₀ p) σ α β * Vel p α * Vel p β) := by
    intro p hp hp0
    by_cases hpv : p 1 = v₁
    · -- Approach `p` via `p_n(t) = p + t • basisVec4 1` as `t → 0` (`t ≠ 0`):
      have hline_mem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), p + t • basisVec4 1 ∈ cylH4 (v₁ - δ) (v₁ + δ) := by
        have hcont : Continuous (fun t : ℝ => p + t • basisVec4 1) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hp_zero : p + (0 : ℝ) • basisVec4 1 ∈ cylH4 (v₁ - δ) (v₁ + δ) := by simpa using hp
        exact hcont.continuousAt.preimage_mem_nhds (hopen_cyl.mem_nhds hp_zero)
      have hcont_pΦ : ∀ i : Fin 4, ContinuousAt (pderiv4 1 (fun u => Φ₀ u i)) p := fun i =>
        ((contDiffOn_pderiv4_of_open 1 1 hopen_cyl
          ((coordCLM4 i).contDiff.comp_contDiffOn hΦ_cd2)).contDiffAt
          (hopen_cyl.mem_nhds hp)).continuousAt
      have hcont_Vel : ∀ i : Fin 4, ContinuousAt (fun u => Vel u i) p := fun i =>
        (((coordCLM4 i).contDiff.comp_contDiffOn hVel_cd2).contDiffAt
          (hopen_cyl.mem_nhds hp)).continuousAt
      have hcont_pVel : ∀ σ : Fin 4, ContinuousAt (pderiv4 1 (fun u => Vel u σ)) p := fun σ =>
        ((contDiffOn_pderiv4_of_open 1 1 hopen_cyl
          ((coordCLM4 σ).contDiff.comp_contDiffOn hVel_cd2)).contDiffAt
          (hopen_cyl.mem_nhds hp)).continuousAt
      have hvac := satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 isNorth M₁ a₁
      have hΦp_pos : 0 < (Φ₀ p) 1 := hΦ_maps hp
      have hca_g : ∀ c d : Fin 4, ContDiffAt ℝ 2 (fun z => g_K z c d) (Φ₀ p) := fun c d =>
        ((hvac.smooth c d).of_le (by simp)).contDiffAt
          (isOpen_kerrPositiveRadiusDomain4.mem_nhds hΦp_pos)
      have hdg : ∀ u c d : Fin 4, ContDiffAt ℝ 1 (pderiv4 u (fun z => g_K z c d)) (Φ₀ p) :=
        fun u c d => contDiffAt_pderiv4 (n := 1) u (hca_g c d) (by norm_num)
      have hdet : (g_K (Φ₀ p)).det ≠ 0 := ne_of_lt (hvac.lorentzian (Φ₀ p) hΦp_pos).det_neg
      have hcont_Γ : ∀ σ α β : Fin 4,
          ContinuousAt (fun u => christoffel4 g_K (Φ₀ u) σ α β) p := fun σ α β => by
        have hΓ_at : ContDiffAt ℝ 1 (fun z => christoffel4 g_K z σ α β) (Φ₀ p) := by
          unfold christoffel4
          refine contDiffAt_const.mul (ContDiffAt.sum fun ρ _ => ?_)
          exact (contDiffAt_matrix_inv_entry4 (n := 1)
            (fun c d => (hca_g c d).of_le (by norm_num)) hdet σ ρ).mul
            (((hdg α β ρ).add (hdg β α ρ)).sub (hdg ρ α β))
        exact hΓ_at.continuousAt.comp ((hΦ_cd2.contDiffAt (hopen_cyl.mem_nhds hp)).continuousAt)
      have hcont_rhs : ∀ σ : Fin 4,
          ContinuousAt (fun u => - ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g_K (Φ₀ u) σ α β * Vel u α * Vel u β) p := fun σ => by
        exact (tendsto_finsetSum Finset.univ fun α _ =>
          tendsto_finsetSum Finset.univ fun β _ =>
            (((hcont_Γ σ α β).mul (hcont_Vel α)).mul (hcont_Vel β)).tendsto).neg
      have hline_tendsto : Filter.Tendsto (fun t : ℝ => p + t • basisVec4 1)
          (𝓝[≠] (0 : ℝ)) (𝓝 p) :=
        ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 p
          (by simp)).mono_left nhdsWithin_le_nhds
      have hnt : (𝓝[≠] (0 : ℝ)).NeBot := inferInstance
      constructor
      · intro i
        have hev_eq : (fun t : ℝ => pderiv4 1 (fun u => Φ₀ u i) (p + t • basisVec4 1)) =ᶠ[𝓝[≠] (0 : ℝ)]
            fun t : ℝ => Vel (p + t • basisVec4 1) i := by
          filter_upwards [eventually_nhdsWithin_of_eventually_nhds hline_mem,
            self_mem_nhdsWithin] with t ht hne
          have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp hne
          exact (h_away _ ht (by simp [hp0, basisVec4_apply])
            (by simp [hpv, basisVec4_apply, ht0])).1 i
        exact tendsto_nhds_unique
          (((hcont_pΦ i).tendsto.comp hline_tendsto).congr' hev_eq)
          ((hcont_Vel i).tendsto.comp hline_tendsto)
      · intro σ
        have hev_eq : (fun t : ℝ => pderiv4 1 (fun u => Vel u σ) (p + t • basisVec4 1)) =ᶠ[𝓝[≠] (0 : ℝ)]
            fun t : ℝ => - ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 g_K (Φ₀ (p + t • basisVec4 1)) σ α β *
                Vel (p + t • basisVec4 1) α * Vel (p + t • basisVec4 1) β := by
          filter_upwards [eventually_nhdsWithin_of_eventually_nhds hline_mem,
            self_mem_nhdsWithin] with t ht hne
          have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp hne
          exact (h_away _ ht (by simp [hp0, basisVec4_apply])
            (by simp [hpv, basisVec4_apply, ht0])).2 σ
        exact tendsto_nhds_unique
          (((hcont_pVel σ).tendsto.comp hline_tendsto).congr' hev_eq)
          ((hcont_rhs σ).tendsto.comp hline_tendsto)
    · exact h_away p hp hp0 hpv
  have hV₁_eq : ∀ w ∈ cylH4 (v₁ - δ) (v₁ + δ), sliceTangentVec4 Φ₀ 1 w = Vel (projH4 w) := by
    intro w hw
    have hp := projH4_mem_cylH4.mpr hw
    ext i
    show pderiv4 1 (fun u => Φ₀ u i) (projH4 w) = Vel (projH4 w) i
    exact (h_all (projH4 w) hp (projH4_zero w)).1 i
  refine ⟨hV₁_eq, fun p hp hp0 => ?_⟩
  have hpp : projH4 p = p := projH4_eq_self hp0
  ext σ
  simp only [covAccel1Vec4, hpp, zero_smul, PiLp.zero_apply]
  have hp_V₁ : pderiv4 1 (fun u => sliceTangentVec4 Φ₀ 1 u σ) p =
      pderiv4 1 (fun u => Vel u σ) p := by
    have hev : (fun u => sliceTangentVec4 Φ₀ 1 u σ) =ᶠ[𝓝 p]
        fun u => Vel (projH4 u) σ :=
      Filter.eventually_of_mem (hopen_cyl.mem_nhds hp) fun u hu =>
        congr_arg (fun v : Vec4 => v σ) (hV₁_eq u hu)
    have hd_Vel_p : DifferentiableAt ℝ (fun u => Vel (projH4 u) σ) p :=
      (((coordCLM4 σ).contDiff.comp_contDiffOn
        (hVel_cd2.comp contDiff_projH4.contDiffOn fun _ hu => projH4_mem_cylH4.mpr hu)).contDiffAt
        (hopen_cyl.mem_nhds hp)).differentiableAt (by norm_num)
    have hd_Vel : DifferentiableAt ℝ (fun u => Vel u σ) p :=
      (((coordCLM4 σ).contDiff.comp_contDiffOn hVel_cd2).contDiffAt
        (hopen_cyl.mem_nhds hp)).differentiableAt (by norm_num)
    have hp1 : pderiv4 1 (fun u => sliceTangentVec4 Φ₀ 1 u σ) p =
        pderiv4 1 (fun u => Vel (projH4 u) σ) p := by
      unfold pderiv4; rw [hev.fderiv_eq]
    rw [hp1]
    refine pderiv4_eq_of_hasDerivAt hd_Vel_p ?_
    have hline : (fun t : ℝ => Vel (projH4 (p + t • basisVec4 1)) σ) =
        fun t : ℝ => Vel (p + t • basisVec4 1) σ := by
      ext t
      have hpr : projH4 (p + t • basisVec4 1) = p + t • basisVec4 1 :=
        projH4_eq_self (by simp [hp0, basisVec4_apply])
      rw [hpr]
    rw [hline]
    have hl : HasDerivAt (fun t : ℝ => p + t • basisVec4 1) (basisVec4 1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 1)).const_add p).congr_deriv (by simp)
    have hfV : HasFDerivAt (fun u => Vel u σ) (fderiv ℝ (fun u => Vel u σ) p)
        (p + (0 : ℝ) • basisVec4 1) := by simpa using hd_Vel.hasFDerivAt
    exact hfV.comp_hasDerivAt 0 hl
  rw [hp_V₁, hV₁_eq p hp, hpp, (h_all p hp hp0).2 σ]
  ring

/-- Initial values and frame tangents of `blSlicePhi0` on the Boyer–Lindquist slice `{v = v₁}`. -/
lemma blSlicePhi0_at_v1 (isNorth : Bool) {M₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (hr₁ : 0 < r₁) (a₁ v₁ vK₁ : ℝ) :
    let Φ₀ := blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁
    (∀ w : Vec4, w 1 = v₁ → Φ₀ w = mkVec4 vK₁ r₁ (w 2) (w 3)) ∧
    (∀ {δ δ_ode : ℝ}, 0 < δ → 2 * δ ≤ δ_ode →
      (∀ p : ℝ × ℝ × ℝ, |p.1| < δ_ode → p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 →
        ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blGeodSol isNorth M₁ a₁ vK₁ r₁) p ∧
        blGeodSol isNorth M₁ a₁ vK₁ r₁ p ∈ geodPosDomainBCF ∧
        blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, blGeodSol isNorth M₁ a₁ vK₁ r₁ p) = 0) →
      ∀ w ∈ cylH4 (v₁ - δ) (v₁ + δ), w 1 = v₁ →
        sliceTangentVec4 Φ₀ 1 w = blOutgoingNullVec4 isNorth M₁ a₁ r₁ (w 2) (w 3) ∧
        sliceTangentVec4 Φ₀ 2 w = basisVec4 2 ∧
        sliceTangentVec4 Φ₀ 3 w = basisVec4 3) := by
  intro Φ₀
  have hval : ∀ w : Vec4, w 1 = v₁ → Φ₀ w = mkVec4 vK₁ r₁ (w 2) (w 3) := by
    intro w hw1
    unfold Φ₀ blSlicePhi0
    rw [hw1, sub_self, blGeodSol_zero isNorth hM₁ hr₁ a₁ vK₁ (w 2) (w 3)]
    ext i; fin_cases i <;> rfl
  refine ⟨hval, fun {δ δ_ode} hδ h2δ hspec w hw hw1 => ?_⟩
  obtain ⟨hV₁_eq, _⟩ := blSlicePhi0_tangent1_and_covAccel isNorth M₁ a₁ v₁ vK₁ r₁ hδ h2δ hspec
  have hpw1 : (projH4 w) 1 = v₁ := by
    rw [show (projH4 w) 1 = w 1 by simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply], hw1]
  have hpw2 : (projH4 w) 2 = w 2 := by simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
  have hpw3 : (projH4 w) 3 = w 3 := by simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
  have hp_mem : projH4 w ∈ cylH4 (v₁ - δ) (v₁ + δ) := projH4_mem_cylH4.mpr hw
  have hΦ_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) Φ₀ (projH4 w) :=
    (contDiffAt_blSlicePhi0_and_Vel isNorth M₁ a₁ v₁ vK₁ r₁
      (hspec _ (by rw [hpw1, sub_self, abs_zero]; linarith)
        (by rw [hpw2, hpw3]; exact le_of_lt hw.2)).1).1
  refine ⟨?_, ?_, ?_⟩
  · rw [hV₁_eq w hw]
    unfold blSliceVel
    rw [hpw1, sub_self, hpw2, hpw3, blGeodSol_zero isNorth hM₁ hr₁ a₁ vK₁ (w 2) (w 3)]
    ext i; fin_cases i <;> rfl
  · ext i
    show pderiv4 2 (fun u => Φ₀ u i) (projH4 w) = basisVec4 2 i
    have hd : DifferentiableAt ℝ (fun u => Φ₀ u i) (projH4 w) :=
      (((coordCLM4 i).contDiff.contDiffAt.comp (projH4 w) hΦ_cd).differentiableAt (by simp))
    refine pderiv4_eq_of_hasDerivAt hd ?_
    have hline : (fun t : ℝ => Φ₀ (projH4 w + t • basisVec4 2) i) =
        fun t : ℝ => (mkVec4 vK₁ r₁ ((projH4 w) 2 + t) ((projH4 w) 3)) i := by
      ext t
      rw [hval (projH4 w + t • basisVec4 2) (by simp [hpw1, basisVec4_apply])]
      simp [basisVec4_apply]
    rw [hline]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, basisVec4_apply, Fin.reduceEq, ↓reduceIte]
    · exact hasDerivAt_const 0 vK₁
    · exact hasDerivAt_const 0 r₁
    · exact ((hasDerivAt_id (0 : ℝ)).const_add ((projH4 w) 2)).congr_deriv (by ring)
    · exact hasDerivAt_const 0 ((projH4 w) 3)
  · ext i
    show pderiv4 3 (fun u => Φ₀ u i) (projH4 w) = basisVec4 3 i
    have hd : DifferentiableAt ℝ (fun u => Φ₀ u i) (projH4 w) :=
      (((coordCLM4 i).contDiff.contDiffAt.comp (projH4 w) hΦ_cd).differentiableAt (by simp))
    refine pderiv4_eq_of_hasDerivAt hd ?_
    have hline : (fun t : ℝ => Φ₀ (projH4 w + t • basisVec4 3) i) =
        fun t : ℝ => (mkVec4 vK₁ r₁ ((projH4 w) 2) ((projH4 w) 3 + t)) i := by
      ext t
      rw [hval (projH4 w + t • basisVec4 3) (by simp [hpw1, basisVec4_apply])]
      simp [basisVec4_apply]
    rw [hline]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, basisVec4_apply, Fin.reduceEq, ↓reduceIte]
    · exact hasDerivAt_const 0 vK₁
    · exact hasDerivAt_const 0 r₁
    · exact hasDerivAt_const 0 ((projH4 w) 2)
    · exact ((hasDerivAt_id (0 : ℝ)).const_add ((projH4 w) 3)).congr_deriv (by ring)

/-- Symmetry of partial derivatives `pderiv4 i (pderiv4 j F) x = pderiv4 j (pderiv4 i F) x` for any
`C²` scalar function `F : Vec4 → ℝ` on an open neighborhood of `x`. -/
lemma pderiv4_comm_of_c2 {S : Set Vec4} (hS : IsOpen S) {F : Vec4 → ℝ}
    (hF : ContDiffOn ℝ 2 F S) {x : Vec4} (hx : x ∈ S) (i j : Fin 4) :
    pderiv4 i (pderiv4 j F) x = pderiv4 j (pderiv4 i F) x := by
  have hca : ContDiffAt ℝ 2 F x := hF.contDiffAt (hS.mem_nhds hx)
  have hsym := hca.isSymmSndFDerivAt (by simp)
  have hcalc : ∀ a b : Fin 4,
      pderiv4 a (pderiv4 b F) x = fderiv ℝ (fderiv ℝ F) x (basisVec4 a) (basisVec4 b) := by
    intro a b
    let ev_b : (Vec4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec4 b)
    have hpb : pderiv4 b F = ev_b ∘ fderiv ℝ F := rfl
    rw [hpb]
    unfold pderiv4
    have hdf : DifferentiableAt ℝ (fderiv ℝ F) x :=
      (hca.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [(ev_b.hasFDerivAt.comp x hdf.hasFDerivAt).fderiv]
    rfl
  rw [hcalc i j, hcalc j i]
  exact hsym.eq (basisVec4 i) (basisVec4 j)

/-- **Gauss's Lemma for Outgoing Boyer–Lindquist Null Geodesic Flow**:
Because `v ↦ Φ₀(0, v, X, Y)` satisfies `∇_{V₁} V₁ = 0` (`κ = 0`) and starts at `v = v₁` with
`⟨V₁, V₁⟩ = ⟨V₁, V₂⟩ = ⟨V₁, V₃⟩ = 0`, all three null-hypersurface orthogonality identities
`null_11`, `null_12`, `null_13` hold everywhere on `cylH4 (v₁ - δ) (v₁ + δ)`. -/
lemma blSlicePhi0_gauss_null (isNorth : Bool) {M₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (hr₁ : 0 < r₁) (a₁ v₁ vK₁ : ℝ)
    {δ δ_ode : ℝ} (hδ_pos : 0 < δ) (h2δ : 2 * δ ≤ δ_ode)
    (hspec : ∀ p : ℝ × ℝ × ℝ, |p.1| < δ_ode → p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 →
      ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blGeodSol isNorth M₁ a₁ vK₁ r₁) p ∧
      blGeodSol isNorth M₁ a₁ vK₁ r₁ p ∈ geodPosDomainBCF ∧
      blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, blGeodSol isNorth M₁ a₁ vK₁ r₁ p) = 0) :
    let Φ₀ := blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁
    let g_K := kerrIngoingPolarMetric4 isNorth M₁ a₁
    ∀ u ∈ cylH4 (v₁ - δ) (v₁ + δ),
      slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 1 u) (sliceTangentVec4 Φ₀ 1 u) = 0 ∧
      slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 1 u) (sliceTangentVec4 Φ₀ 2 u) = 0 ∧
      slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 1 u) (sliceTangentVec4 Φ₀ 3 u) = 0 := by
  intro Φ₀ g_K
  let Cyl := cylH4 (v₁ - δ) (v₁ + δ)
  have hCyl_open : IsOpen Cyl := isOpen_cylH4 (v₁ - δ) (v₁ + δ)
  have hmem_ode : ∀ z ∈ Cyl, |z 1 - v₁| < δ_ode ∧ (z 2) ^ 2 + (z 3) ^ 2 ≤ 4 := fun z hz =>
    ⟨by rw [abs_lt]; constructor <;> linarith [hz.1.1, hz.1.2], le_of_lt hz.2⟩
  have hΦ_cd3 : ContDiffOn ℝ 3 Φ₀ Cyl := fun z hz =>
    (((contDiffAt_blSlicePhi0_and_Vel isNorth M₁ a₁ v₁ vK₁ r₁
      (hspec _ (hmem_ode z hz).1 (hmem_ode z hz).2).1).1).of_le (by simp)).contDiffWithinAt
  have hΦ_maps : MapsTo Φ₀ Cyl kerrPositiveRadiusDomain4 := fun z hz =>
    (hspec _ (hmem_ode z hz).1 (hmem_ode z hz).2).2.1 sOne01
  have hΦ_proj : ∀ z : Vec4, Φ₀ (projH4 z) = Φ₀ z := blSlicePhi0_projH4 isNorth M₁ a₁ v₁ vK₁ r₁
  have hvac := satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 isNorth M₁ a₁
  have hgK_cd1 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun z => g_K z α β) kerrPositiveRadiusDomain4 :=
    fun α β => (hvac.smooth α β).of_le (by simp)
  have hgK_symm : ∀ z ∈ kerrPositiveRadiusDomain4, (g_K z).IsSymm :=
    fun z hz => (hvac.lorentzian z hz).isSymm
  have hgK_det : ∀ z ∈ kerrPositiveRadiusDomain4, (g_K z).det ≠ 0 :=
    fun z hz => ne_of_lt (hvac.lorentzian z hz).det_neg
  obtain ⟨_, hacc⟩ := blSlicePhi0_tangent1_and_covAccel isNorth M₁ a₁ v₁ vK₁ r₁ hδ_pos h2δ hspec
  obtain ⟨hΦ_v1, hV_v1⟩ := blSlicePhi0_at_v1 isNorth hM₁ hr₁ a₁ v₁ vK₁
  -- Helper: a `C¹` `u`-independent function on `Cyl` with `pderiv4 1 F p = 0` on `{p 0 = 0}` and
  -- `F = 0` on `{p 0 = 0, p 1 = v₁}` vanishes everywhere on `Cyl`:
  have hconst_zero : ∀ {F : Vec4 → ℝ},
      (∀ z : Vec4, F (projH4 z) = F z) →
      ContDiffOn ℝ 1 F Cyl →
      (∀ p ∈ Cyl, p 0 = 0 → pderiv4 1 F p = 0) →
      (∀ p ∈ Cyl, p 0 = 0 → p 1 = v₁ → F p = 0) →
      ∀ u ∈ Cyl, F u = 0 := by
    intro F hF_proj hF_cd hF_p1 hF_init u hu
    rw [← hF_proj u]
    let γ : ℝ → Vec4 := fun t => mkVec4 0 t (u 2) (u 3)
    have hγ_mem : ∀ t ∈ Ioo (v₁ - δ) (v₁ + δ), γ t ∈ Cyl := fun t ht =>
      ⟨ht, by simpa [γ] using hu.2⟩
    have hγ_deriv : ∀ t ∈ Ioo (v₁ - δ) (v₁ + δ), HasDerivAt (fun s => F (γ s)) 0 t := by
      intro t ht
      have hdF : DifferentiableAt ℝ F (γ t) :=
        (hF_cd.contDiffAt (hCyl_open.mem_nhds (hγ_mem t ht))).differentiableAt one_ne_zero
      have hl : HasDerivAt γ (basisVec4 1) t := by
        have hfn : γ = fun s => mkVec4 0 0 (u 2) (u 3) + s • basisVec4 1 := by
          ext s i; fin_cases i <;> simp [γ, basisVec4_apply]
        rw [hfn]
        exact (((hasDerivAt_id t).smul_const (basisVec4 1)).const_add _).congr_deriv (by simp)
      have hc := hdF.hasFDerivAt.comp_hasDerivAt t hl
      refine hc.congr_deriv ?_
      change pderiv4 1 F (γ t) = 0
      exact hF_p1 (γ t) (hγ_mem t ht) (by simp [γ])
    have hv₁_mem : v₁ ∈ Ioo (v₁ - δ) (v₁ + δ) := ⟨by linarith, by linarith⟩
    have hu1_mem : u 1 ∈ Ioo (v₁ - δ) (v₁ + δ) := hu.1
    have heq : F (γ (u 1)) = F (γ v₁) :=
      (convex_Ioo (v₁ - δ) (v₁ + δ)).is_const_of_fderivWithin_eq_zero
        (fun t ht => (hγ_deriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt ht)
            (hγ_deriv t ht).differentiableAt, (hγ_deriv t ht).hasFDerivAt.fderiv]
          ext
          simp)
        hu1_mem hv₁_mem
    have hproj_eq : projH4 u = γ (u 1) := by
      ext i; fin_cases i <;> simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply, γ]
    rw [hproj_eq, heq]
    exact hF_init (γ v₁) (hγ_mem v₁ hv₁_mem) (by simp [γ]) (by simp [γ])
  -- 1. Prove `null_11`:
  let V₁ := sliceTangentVec4 Φ₀ 1
  let f₁₁ : Vec4 → ℝ := fun u => slicePair4 g_K Φ₀ u (V₁ u) (V₁ u)
  have hV₁_cd2 : ContDiffOn ℝ 2 V₁ Cyl := contDiffOn_sliceTangentVec4 (r := 2) hΦ_cd3 1
  have hf₁₁_cd1 : ContDiffOn ℝ 1 f₁₁ Cyl :=
    contDiffOn_slicePair4 hgK_cd1
      ((hΦ_cd3.of_le (by norm_num)).comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz)
      (fun _ hz => hΦ_maps (projH4_mem_cylH4.mpr hz))
      (hV₁_cd2.of_le (by norm_num)) (hV₁_cd2.of_le (by norm_num))
  have hnull11 : ∀ u ∈ Cyl, f₁₁ u = 0 := by
    refine hconst_zero (fun z => by simp [f₁₁, V₁, slicePair4_projH4, sliceTangentVec4_projH4]) hf₁₁_cd1 (fun p hp hp0 => ?_) (fun p hp _ hp1 => ?_)
    · have hpp : projH4 p = p := projH4_eq_self hp0
      have hid := covAccel1_pairing_identity4 isOpen_kerrPositiveRadiusDomain4 hgK_cd1 hgK_symm hgK_det
        hΦ_proj (hΦ_cd3.of_le (by norm_num)) hΦ_maps (hV₁_cd2.of_le (by norm_num)) hp hp0 (hacc p hp hp0)
      dsimp only at hid
      rw [zero_mul, sub_zero] at hid
      -- Also expand `pderiv4 1 f₁₁ p` directly by product rule:
      have hd_Φ : DifferentiableAt ℝ Φ₀ p :=
        ((hΦ_cd3.of_le (by norm_num)).contDiffAt (hCyl_open.mem_nhds hp)).differentiableAt one_ne_zero
      have hd_g : ∀ α β : Fin 4, DifferentiableAt ℝ (fun z => g_K z α β) (Φ₀ p) := fun α β =>
        ((hgK_cd1 α β).contDiffAt (isOpen_kerrPositiveRadiusDomain4.mem_nhds (hΦ_maps hp))).differentiableAt one_ne_zero
      have hd_gc : ∀ α β : Fin 4, DifferentiableAt ℝ (fun u => g_K (Φ₀ u) α β) p :=
        fun α β => (hd_g α β).comp p hd_Φ
      have hd_V₁ : ∀ α : Fin 4, DifferentiableAt ℝ (fun u => V₁ u α) p := fun α =>
        (((coordCLM4 α).contDiff.comp_contDiffOn (hV₁_cd2.of_le (by norm_num))).contDiffAt
          (hCyl_open.mem_nhds hp)).differentiableAt one_ne_zero
      have hf_eq : f₁₁ = fun u => ∑ α : Fin 4, ∑ β : Fin 4, g_K (Φ₀ u) α β * V₁ u α * V₁ u β := by
        ext u; simp [f₁₁, slicePair4, bilinForm4, hΦ_proj]
      have hp_gc : ∀ α β : Fin 4, pderiv4 1 (fun u => g_K (Φ₀ u) α β) p =
          ∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ p μ := fun α β => by
        rw [pderiv4_comp_vec4 (hd_g α β) hd_Φ 1]
        refine Finset.sum_congr rfl fun μ _ => by
          dsimp [V₁, sliceTangentVec4, jacobianMat4]; rw [hpp, mul_comm]
      have hpf : pderiv4 1 f₁₁ p =
          (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ p μ * V₁ p α * V₁ p β) +
          2 * (∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ p) α β * pderiv4 1 (fun u => V₁ u α) p * V₁ p β) := by
        rw [hf_eq, pderiv4_sum Finset.univ
          (f := fun α u => ∑ β : Fin 4, g_K (Φ₀ u) α β * V₁ u α * V₁ u β)
          (fun α _ => DifferentiableAt.fun_sum fun β _ => ((hd_gc α β).mul (hd_V₁ α)).mul (hd_V₁ β)) 1]
        have hexp : (∑ α : Fin 4, pderiv4 1 (fun u => ∑ β : Fin 4, g_K (Φ₀ u) α β * V₁ u α * V₁ u β) p) =
            ∑ α : Fin 4, ∑ β : Fin 4,
              ((∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ p μ) * V₁ p α * V₁ p β +
               g_K (Φ₀ p) α β * pderiv4 1 (fun u => V₁ u α) p * V₁ p β +
               g_K (Φ₀ p) α β * V₁ p α * pderiv4 1 (fun u => V₁ u β) p) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [pderiv4_sum Finset.univ (f := fun β u => g_K (Φ₀ u) α β * V₁ u α * V₁ u β)
            (fun β _ => ((hd_gc α β).mul (hd_V₁ α)).mul (hd_V₁ β)) 1]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [pderiv4_mul (f₁ := fun u => g_K (Φ₀ u) α β * V₁ u α) (f₂ := fun u => V₁ u β) ((hd_gc α β).mul (hd_V₁ α)) (hd_V₁ β) 1,
            pderiv4_mul (f₁ := fun u => g_K (Φ₀ u) α β) (f₂ := fun u => V₁ u α) (hd_gc α β) (hd_V₁ α) 1, hp_gc α β]
          ring
        rw [hexp]
        simp only [Finset.sum_add_distrib]
        have h1 : (∑ x : Fin 4, ∑ x_1 : Fin 4,
            (∑ μ : Fin 4, pderiv4 μ (fun z => g_K z x x_1) (Φ₀ p) * V₁ p μ) * V₁ p x * V₁ p x_1) =
            ∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ p μ * V₁ p α * V₁ p β := by
          calc _ = ∑ α : Fin 4, ∑ μ : Fin 4, ∑ β : Fin 4,
                pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ p μ * V₁ p α * V₁ p β := by
                refine Finset.sum_congr rfl fun α _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun μ _ => ?_
                simp only [Finset.sum_mul]
            _ = _ := Finset.sum_comm
        have h2 : (∑ α : Fin 4, ∑ β : Fin 4, g_K (Φ₀ p) α β * V₁ p α * pderiv4 1 (fun u => V₁ u β) p) =
            ∑ α : Fin 4, ∑ β : Fin 4, g_K (Φ₀ p) α β * pderiv4 1 (fun u => V₁ u α) p * V₁ p β := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
          rw [(hgK_symm (Φ₀ p) (hΦ_maps hp)).apply α β]; ring
        rw [h1, h2]; ring
      linarith
    · obtain ⟨hV1_p, _, _⟩ := hV_v1 hδ_pos h2δ hspec p hp hp1
      dsimp [f₁₁, V₁, slicePair4]
      rw [hΦ_proj p]; dsimp [Φ₀]; rw [hΦ_v1 p hp1, hV1_p]
      exact (blOutgoingNull_pairings isNorth hM₁ hr₁ a₁ vK₁ (p 2) (p 3)).1
  -- 2. Prove `null_12` and `null_13` uniformly for `A ∈ {2, 3}` (`A ≠ 0`):
  have hnull_1A : ∀ (A : Fin 4), A ≠ 0 →
      (∀ p ∈ Cyl, p 1 = v₁ → sliceTangentVec4 Φ₀ A p = basisVec4 A) →
      (∀ X Y : ℝ, bilinForm4 (g_K (mkVec4 vK₁ r₁ X Y)) (blOutgoingNullVec4 isNorth M₁ a₁ r₁ X Y) (basisVec4 A) = 0) →
      ∀ u ∈ Cyl, slicePair4 g_K Φ₀ u (V₁ u) (sliceTangentVec4 Φ₀ A u) = 0 := by
    intro A hA0 hVA_v1 hL_A
    let V_A := sliceTangentVec4 Φ₀ A
    let f_A : Vec4 → ℝ := fun u => slicePair4 g_K Φ₀ u (V_A u) (V₁ u)
    have hVA_cd2 : ContDiffOn ℝ 2 V_A Cyl := contDiffOn_sliceTangentVec4 (r := 2) hΦ_cd3 A
    have hfA_cd1 : ContDiffOn ℝ 1 f_A Cyl :=
      contDiffOn_slicePair4 hgK_cd1
        ((hΦ_cd3.of_le (by norm_num)).comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz)
        (fun _ hz => hΦ_maps (projH4_mem_cylH4.mpr hz))
        (hVA_cd2.of_le (by norm_num)) (hV₁_cd2.of_le (by norm_num))
    have hfA_zero : ∀ u ∈ Cyl, f_A u = 0 := by
      refine hconst_zero (fun z => by simp [f_A, V_A, V₁, slicePair4_projH4, sliceTangentVec4_projH4]) hfA_cd1 (fun p hp hp0 => ?_) (fun p hp _ hp1 => ?_)
      · have hpp : projH4 p = p := projH4_eq_self hp0
        have hid := covAccel1_pairing_identity4 isOpen_kerrPositiveRadiusDomain4 hgK_cd1 hgK_symm hgK_det
          hΦ_proj (hΦ_cd3.of_le (by norm_num)) hΦ_maps (hVA_cd2.of_le (by norm_num)) hp hp0 (hacc p hp hp0)
        dsimp only at hid
        rw [zero_mul, sub_zero] at hid
        -- Commute `pderiv4 1 (V_A · α) p = pderiv4 A (V₁ · α) p`:
        have hcomm : ∀ α : Fin 4,
            pderiv4 1 (fun u => V_A u α) p = pderiv4 A (fun u => V₁ u α) p := by
          intro α
          have hcomp_d : ∀ (d k : Fin 4), d ≠ 0 →
              pderiv4 d (fun u => sliceTangentVec4 Φ₀ k u α) p =
                pderiv4 d (pderiv4 k (fun z => Φ₀ z α)) p := by
            intro d k hd0
            have hq_cd : ContDiffOn ℝ 1 (pderiv4 k (fun z => Φ₀ z α)) Cyl :=
              contDiffOn_pderiv4_of_open 1 k hCyl_open
                ((coordCLM4 α).contDiff.comp_contDiffOn (hΦ_cd3.of_le (by norm_num)))
            have hd_q : DifferentiableAt ℝ (pderiv4 k (fun z => Φ₀ z α)) p :=
              (hq_cd.contDiffAt (hCyl_open.mem_nhds hp)).differentiableAt one_ne_zero
            have hd_qp : DifferentiableAt ℝ (fun u => sliceTangentVec4 Φ₀ k u α) p :=
              (((coordCLM4 α).contDiff.comp_contDiffOn
                (contDiffOn_sliceTangentVec4 (r := 1) (hΦ_cd3.of_le (by norm_num)) k)).contDiffAt
                (hCyl_open.mem_nhds hp)).differentiableAt one_ne_zero
            refine pderiv4_eq_of_hasDerivAt hd_qp ?_
            have hline : (fun t : ℝ => sliceTangentVec4 Φ₀ k (p + t • basisVec4 d) α) =
                fun t : ℝ => pderiv4 k (fun z => Φ₀ z α) (p + t • basisVec4 d) := by
              ext t
              dsimp [sliceTangentVec4]
              rw [projH4_eq_self (by simp [hp0, basisVec4_apply, Ne.symm hd0])]
            rw [hline]
            have hl : HasDerivAt (fun t : ℝ => p + t • basisVec4 d) (basisVec4 d) 0 :=
              (((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 d)).const_add p).congr_deriv (by simp)
            have hfq : HasFDerivAt (pderiv4 k (fun z => Φ₀ z α))
                (fderiv ℝ (pderiv4 k (fun z => Φ₀ z α)) p) (p + (0 : ℝ) • basisVec4 d) := by
              simpa using hd_q.hasFDerivAt
            exact hfq.comp_hasDerivAt 0 hl
          rw [hcomp_d 1 A (by decide), hcomp_d A 1 hA0]
          exact pderiv4_comm_of_c2 hCyl_open
            ((coordCLM4 α).contDiff.comp_contDiffOn (hΦ_cd3.of_le (by norm_num))) hp 1 A
        -- Recognize LHS of `hid` as `pderiv4 A f₁₁ p = 0`:
        have hd_Φ : DifferentiableAt ℝ Φ₀ p :=
          ((hΦ_cd3.of_le (by norm_num)).contDiffAt (hCyl_open.mem_nhds hp)).differentiableAt one_ne_zero
        have hd_g : ∀ α β : Fin 4, DifferentiableAt ℝ (fun z => g_K z α β) (Φ₀ p) := fun α β =>
          ((hgK_cd1 α β).contDiffAt (isOpen_kerrPositiveRadiusDomain4.mem_nhds (hΦ_maps hp))).differentiableAt one_ne_zero
        have hd_gc : ∀ α β : Fin 4, DifferentiableAt ℝ (fun u => g_K (Φ₀ u) α β) p :=
          fun α β => (hd_g α β).comp p hd_Φ
        have hd_V₁ : ∀ α : Fin 4, DifferentiableAt ℝ (fun u => V₁ u α) p := fun α =>
          (((coordCLM4 α).contDiff.comp_contDiffOn (hV₁_cd2.of_le (by norm_num))).contDiffAt
            (hCyl_open.mem_nhds hp)).differentiableAt one_ne_zero
        have hf_eq : f₁₁ = fun u => ∑ α : Fin 4, ∑ β : Fin 4, g_K (Φ₀ u) α β * V₁ u α * V₁ u β := by
          ext u; simp [f₁₁, slicePair4, bilinForm4, hΦ_proj]
        have hp_gc : ∀ α β : Fin 4, pderiv4 A (fun u => g_K (Φ₀ u) α β) p =
            ∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V_A p μ := fun α β => by
          rw [pderiv4_comp_vec4 (hd_g α β) hd_Φ A]
          refine Finset.sum_congr rfl fun μ _ => by
            dsimp [V_A, sliceTangentVec4, jacobianMat4]; rw [hpp, mul_comm]
        have hpfA_11 : pderiv4 A f₁₁ p =
            (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V_A p μ * V₁ p α * V₁ p β) +
            2 * (∑ α : Fin 4, ∑ β : Fin 4,
              g_K (Φ₀ p) α β * pderiv4 A (fun u => V₁ u α) p * V₁ p β) := by
          rw [hf_eq, pderiv4_sum Finset.univ
            (f := fun α u => ∑ β : Fin 4, g_K (Φ₀ u) α β * V₁ u α * V₁ u β)
            (fun α _ => DifferentiableAt.fun_sum fun β _ => ((hd_gc α β).mul (hd_V₁ α)).mul (hd_V₁ β)) A]
          have hexp : (∑ α : Fin 4, pderiv4 A (fun u => ∑ β : Fin 4, g_K (Φ₀ u) α β * V₁ u α * V₁ u β) p) =
              ∑ α : Fin 4, ∑ β : Fin 4,
                ((∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V_A p μ) * V₁ p α * V₁ p β +
                 g_K (Φ₀ p) α β * pderiv4 A (fun u => V₁ u α) p * V₁ p β +
                 g_K (Φ₀ p) α β * V₁ p α * pderiv4 A (fun u => V₁ u β) p) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [pderiv4_sum Finset.univ (f := fun β u => g_K (Φ₀ u) α β * V₁ u α * V₁ u β)
              (fun β _ => ((hd_gc α β).mul (hd_V₁ α)).mul (hd_V₁ β)) A]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [pderiv4_mul (f₁ := fun u => g_K (Φ₀ u) α β * V₁ u α) (f₂ := fun u => V₁ u β) ((hd_gc α β).mul (hd_V₁ α)) (hd_V₁ β) A,
              pderiv4_mul (f₁ := fun u => g_K (Φ₀ u) α β) (f₂ := fun u => V₁ u α) (hd_gc α β) (hd_V₁ α) A, hp_gc α β]
            ring
          rw [hexp]
          simp only [Finset.sum_add_distrib]
          have h1 : (∑ x : Fin 4, ∑ x_1 : Fin 4,
              (∑ μ : Fin 4, pderiv4 μ (fun z => g_K z x x_1) (Φ₀ p) * V_A p μ) * V₁ p x * V₁ p x_1) =
              ∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
                pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V_A p μ * V₁ p α * V₁ p β := by
            calc _ = ∑ α : Fin 4, ∑ μ : Fin 4, ∑ β : Fin 4,
                  pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V_A p μ * V₁ p α * V₁ p β := by
                  refine Finset.sum_congr rfl fun α _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun μ _ => ?_
                  simp only [Finset.sum_mul]
              _ = _ := Finset.sum_comm
          have h2 : (∑ α : Fin 4, ∑ β : Fin 4, g_K (Φ₀ p) α β * V₁ p α * pderiv4 A (fun u => V₁ u β) p) =
              ∑ α : Fin 4, ∑ β : Fin 4, g_K (Φ₀ p) α β * pderiv4 A (fun u => V₁ u α) p * V₁ p β := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
            rw [(hgK_symm (Φ₀ p) (hΦ_maps hp)).apply α β]; ring
          rw [h1, h2]; ring
        have hpfA_zero : pderiv4 A f₁₁ p = 0 := by
          have hev0 : f₁₁ =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem (hCyl_open.mem_nhds hp) fun u hu => hnull11 u hu
          unfold pderiv4
          rw [hev0.fderiv_eq]; simp
        simp_rw [hcomm] at hid
        linarith
      · obtain ⟨hV1_p, _, _⟩ := hV_v1 hδ_pos h2δ hspec p hp hp1
        have hsym_p := hgK_symm (Φ₀ (projH4 p)) (hΦ_maps (projH4_mem_cylH4.mpr hp))
        change slicePair4 g_K Φ₀ p (V_A p) (V₁ p) = 0
        rw [slicePair4_symm hsym_p]
        have hVA_p := hVA_v1 p hp hp1
        dsimp [V₁, V_A, slicePair4]
        rw [hΦ_proj p, hVA_p]; dsimp [Φ₀]; rw [hΦ_v1 p hp1, hV1_p]
        exact hL_A (p 2) (p 3)
    intro u hu
    rw [slicePair4_symm (hgK_symm _ (hΦ_maps (projH4_mem_cylH4.mpr hu)))]
    exact hfA_zero u hu
  intro u hu
  refine ⟨hnull11 u hu,
    hnull_1A 2 (by decide) (fun p hp hp1 => (hV_v1 hδ_pos h2δ hspec p hp hp1).2.1)
      (fun X Y => (blOutgoingNull_pairings isNorth hM₁ hr₁ a₁ vK₁ X Y).2.1) u hu,
    hnull_1A 3 (by decide) (fun p hp hp1 => (hV_v1 hδ_pos h2δ hspec p hp hp1).2.2)
      (fun X Y => (blOutgoingNull_pairings isNorth hM₁ hr₁ a₁ vK₁ X Y).2.2.1) u hu⟩

/-! #### 4D. Isometry Pushforward of Geodesics and `boyerLindquistCollarEnd_spec` -/

/-- Lowered Christoffel quadratic identity:
`∑_σ h_{ρ σ} Γ^σ_{α κ} V^α V^κ = ∑_{α,κ} ∂_α h_{κ ρ} V^α V^κ - (1/2) ∑_{α,κ} ∂_ρ h_{α κ} V^α V^κ`. -/
lemma sum_metric_mul_christoffel4_quad {h : Sym2Field4} {y : Vec4}
    (hdet : (h y).det ≠ 0) (V : Fin 4 → ℝ) (ρ : Fin 4) :
    (∑ σ : Fin 4, h y ρ σ *
      (∑ α : Fin 4, ∑ κ : Fin 4, christoffel4 h y σ α κ * V α * V κ)) =
    (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (fun z => h z κ ρ) y * V α * V κ) -
    (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 ρ (fun z => h z α κ) y * V α * V κ) := by
  have hunit : IsUnit (h y).det := isUnit_iff_ne_zero.mpr hdet
  have hmul_inv : h y * (h y)⁻¹ = 1 := Matrix.mul_nonsing_inv (h y) hunit
  have hrow : ∀ μ : Fin 4, (∑ σ : Fin 4, h y ρ σ * (h y)⁻¹ σ μ) = if ρ = μ then 1 else 0 := by
    intro μ
    have he := congr_arg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M ρ μ) hmul_inv
    simpa [Matrix.mul_apply, Matrix.one_apply] using he
  have hchrist : ∀ α κ : Fin 4,
      (∑ σ : Fin 4, h y ρ σ * christoffel4 h y σ α κ) =
        (1 / 2 : ℝ) * (pderiv4 α (fun z => h z κ ρ) y +
          pderiv4 κ (fun z => h z α ρ) y - pderiv4 ρ (fun z => h z α κ) y) := by
    intro α κ
    unfold christoffel4
    have hpull : (∑ σ : Fin 4, h y ρ σ *
          ((1 / 2 : ℝ) * ∑ μ : Fin 4, (h y)⁻¹ σ μ *
            (pderiv4 α (fun z => h z κ μ) y + pderiv4 κ (fun z => h z α μ) y -
              pderiv4 μ (fun z => h z α κ) y))) =
        ∑ σ : Fin 4, ∑ μ : Fin 4,
          (1 / 2 : ℝ) * (h y ρ σ * (h y)⁻¹ σ μ) *
            (pderiv4 α (fun z => h z κ μ) y + pderiv4 κ (fun z => h z α μ) y -
              pderiv4 μ (fun z => h z α κ) y) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by ring
    rw [hpull, Finset.sum_comm]
    have hcollapse : (∑ μ : Fin 4, ∑ σ : Fin 4,
          (1 / 2 : ℝ) * (h y ρ σ * (h y)⁻¹ σ μ) *
            (pderiv4 α (fun z => h z κ μ) y + pderiv4 κ (fun z => h z α μ) y -
              pderiv4 μ (fun z => h z α κ) y)) =
        ∑ μ : Fin 4, (1 / 2 : ℝ) * (if ρ = μ then 1 else 0) *
          (pderiv4 α (fun z => h z κ μ) y + pderiv4 κ (fun z => h z α μ) y -
            pderiv4 μ (fun z => h z α κ) y) := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← hrow μ, Finset.mul_sum, Finset.sum_mul]
    rw [hcollapse]
    simp
  have hlhs : (∑ σ : Fin 4, h y ρ σ *
      (∑ α : Fin 4, ∑ κ : Fin 4, christoffel4 h y σ α κ * V α * V κ)) =
      ∑ α : Fin 4, ∑ κ : Fin 4,
        ((∑ σ : Fin 4, h y ρ σ * christoffel4 h y σ α κ) * V α * V κ) := by
    have h1 : (∑ σ : Fin 4, h y ρ σ *
        (∑ α : Fin 4, ∑ κ : Fin 4, christoffel4 h y σ α κ * V α * V κ)) =
        ∑ σ : Fin 4, ∑ α : Fin 4, ∑ κ : Fin 4,
          (h y ρ σ * christoffel4 h y σ α κ) * V α * V κ := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ _ => by ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    simp only [Finset.sum_mul]
  rw [hlhs]
  simp_rw [hchrist]
  have hswap : (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 κ (fun z => h z α ρ) y * V α * V κ) =
      ∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (fun z => h z κ ρ) y * V α * V κ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun κ _ => by ring
  calc (∑ α : Fin 4, ∑ κ : Fin 4,
        (1 / 2 : ℝ) * (pderiv4 α (fun z => h z κ ρ) y + pderiv4 κ (fun z => h z α ρ) y -
          pderiv4 ρ (fun z => h z α κ) y) * V α * V κ)
      = (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (fun z => h z κ ρ) y * V α * V κ) +
        (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 κ (fun z => h z α ρ) y * V α * V κ) -
        (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 ρ (fun z => h z α κ) y * V α * V κ) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun κ _ => by ring
    _ = _ := by rw [hswap]; ring

/-- Pointwise transformation of the quadratic geodesic acceleration term under a `C²` local
isometry `T` (`pullbackSym2_4 T g₂ = g₁` on open `U_src`). -/
lemma christoffel4_pullback_quadratic {U_src U_tgt : Set Vec4}
    (hU_src : IsOpen U_src) (hU_tgt : IsOpen U_tgt)
    {T : Vec4 → Vec4} (hT_cd : ContDiffOn ℝ 2 T U_src) (hT_maps : MapsTo T U_src U_tgt)
    {g₁ g₂ : Sym2Field4}
    (hg₂_cd : ∀ μ σ : Fin 4, ContDiffOn ℝ 1 (fun y => g₂ y μ σ) U_tgt)
    (hg₂_symm : ∀ y ∈ U_tgt, (g₂ y).IsSymm)
    (hg₂_det : ∀ y ∈ U_tgt, (g₂ y).det ≠ 0)
    (hpb : ∀ w ∈ U_src, pullbackSym2_4 T g₂ w = g₁ w)
    {z : Vec4} (hz : z ∈ U_src) (hJT_det : (jacobianMat4 T z).det ≠ 0)
    (V : Fin 4 → ℝ) (ν : Fin 4) :
    let JT := jacobianMat4 T z
    let W := JT *ᵥ V
    (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (pderiv4 κ (fun w => T w ν)) z * V α * V κ) -
      (∑ β : Fin 4, JT ν β *
        (∑ α : Fin 4, ∑ κ : Fin 4, christoffel4 g₁ z β α κ * V α * V κ)) =
    - (∑ μ : Fin 4, ∑ σ : Fin 4, christoffel4 g₂ (T z) ν μ σ * W μ * W σ) := by
  intro JT W
  have hTz : T z ∈ U_tgt := hT_maps hz
  have hsym₂ : (g₂ (T z)).IsSymm := hg₂_symm (T z) hTz
  have hdet₂ : (g₂ (T z)).det ≠ 0 := hg₂_det (T z) hTz
  have hg₁_eq : g₁ z = JTᵀ * g₂ (T z) * JT := (hpb z hz).symm
  have hdet₁ : (g₁ z).det ≠ 0 := by
    rw [hg₁_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hJT_det hdet₂) hJT_det
  let M_mat : Matrix (Fin 4) (Fin 4) ℝ := JTᵀ * g₂ (T z)
  have hM_det : M_mat.det ≠ 0 := by
    dsimp [M_mat]; rw [Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero hJT_det hdet₂
  have hd_T : DifferentiableAt ℝ T z :=
    (hT_cd.contDiffAt (hU_src.mem_nhds hz)).differentiableAt (by norm_num)
  have hd_JT : ∀ μ a : Fin 4, DifferentiableAt ℝ (fun w => jacobianMat4 T w μ a) z := fun μ a =>
    ((contDiffOn_pderiv4_of_open 1 a hU_src
      ((coordCLM4 μ).contDiff.comp_contDiffOn hT_cd)).contDiffAt
      (hU_src.mem_nhds hz)).differentiableAt one_ne_zero
  have hd_g₂ : ∀ μ σ : Fin 4, DifferentiableAt ℝ (fun y => g₂ y μ σ) (T z) := fun μ σ =>
    ((hg₂_cd μ σ).contDiffAt (hU_tgt.mem_nhds hTz)).differentiableAt one_ne_zero
  have hp_g₁ : ∀ d a b : Fin 4,
      pderiv4 d (fun w => g₁ w a b) z =
        ∑ μ : Fin 4, ∑ σ : Fin 4,
          (pderiv4 d (pderiv4 a (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ b +
           JT μ a * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam d) * JT σ b +
           JT μ a * g₂ (T z) μ σ * pderiv4 d (pderiv4 b (fun w => T w σ)) z) := by
    intro d a b
    have hev : (fun w => g₁ w a b) =ᶠ[𝓝 z]
        fun w => ∑ μ : Fin 4, ∑ σ : Fin 4,
          jacobianMat4 T w μ a * g₂ (T w) μ σ * jacobianMat4 T w σ b := by
      filter_upwards [hU_src.mem_nhds hz] with w hw
      rw [← hpb w hw, pullbackSym2_4_apply]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ => by
        dsimp [jacobianMat4]; ring
    have hp_eq : pderiv4 d (fun w => g₁ w a b) z =
        pderiv4 d (fun w => ∑ μ : Fin 4, ∑ σ : Fin 4,
          jacobianMat4 T w μ a * g₂ (T w) μ σ * jacobianMat4 T w σ b) z := by
      unfold pderiv4; rw [hev.fderiv_eq]
    rw [hp_eq, pderiv4_sum Finset.univ
      (f := fun μ w => ∑ σ : Fin 4, jacobianMat4 T w μ a * g₂ (T w) μ σ * jacobianMat4 T w σ b)
      (fun μ _ => DifferentiableAt.fun_sum fun σ _ =>
        ((hd_JT μ a).mul ((hd_g₂ μ σ).comp z hd_T)).mul (hd_JT σ b)) d]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [pderiv4_sum Finset.univ
      (f := fun σ w => jacobianMat4 T w μ a * g₂ (T w) μ σ * jacobianMat4 T w σ b)
      (fun σ _ => ((hd_JT μ a).mul ((hd_g₂ μ σ).comp z hd_T)).mul (hd_JT σ b)) d]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [pderiv4_mul (f₁ := fun w => jacobianMat4 T w μ a * g₂ (T w) μ σ)
        (f₂ := fun w => jacobianMat4 T w σ b)
        ((hd_JT μ a).mul ((hd_g₂ μ σ).comp z hd_T)) (hd_JT σ b) d,
      pderiv4_mul (f₁ := fun w => jacobianMat4 T w μ a)
        (f₂ := fun w => g₂ (T w) μ σ)
        (hd_JT μ a) ((hd_g₂ μ σ).comp z hd_T) d,
      pderiv4_comp_vec4 (hd_g₂ μ σ) hd_T d]
    dsimp [JT, jacobianMat4]; ring
  have hT_comm : ∀ μ d a : Fin 4,
      pderiv4 d (pderiv4 a (fun w => T w μ)) z = pderiv4 a (pderiv4 d (fun w => T w μ)) z :=
    fun μ d a => pderiv4_comm_of_c2 hU_src ((coordCLM4 μ).contDiff.comp_contDiffOn hT_cd) hz d a
  have hW_def : ∀ μ : Fin 4, (∑ a : Fin 4, JT μ a * V a) = W μ := fun μ => rfl
  let lhsVec : Fin 4 → ℝ := fun n =>
    (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (pderiv4 κ (fun w => T w n)) z * V α * V κ) -
      (∑ β : Fin 4, JT n β *
        (∑ α : Fin 4, ∑ κ : Fin 4, christoffel4 g₁ z β α κ * V α * V κ))
  let rhsVec : Fin 4 → ℝ := fun n =>
    - (∑ μ : Fin 4, ∑ σ : Fin 4, christoffel4 g₂ (T z) n μ σ * W μ * W σ)
  have hM_eq : ∀ ρ : Fin 4, (M_mat *ᵥ lhsVec) ρ = (M_mat *ᵥ rhsVec) ρ := by
    intro ρ
    have hrhs_ρ : (M_mat *ᵥ rhsVec) ρ =
        - ∑ lam : Fin 4, JT lam ρ *
            ((∑ μ : Fin 4, ∑ σ : Fin 4, pderiv4 μ (fun y => g₂ y σ lam) (T z) * W μ * W σ) -
             (1 / 2 : ℝ) * (∑ μ : Fin 4, ∑ σ : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * W μ * W σ)) := by
      have h1 : (M_mat *ᵥ rhsVec) ρ =
          - ∑ lam : Fin 4, JT lam ρ *
              (∑ n : Fin 4, g₂ (T z) lam n *
                (∑ μ : Fin 4, ∑ σ : Fin 4, christoffel4 g₂ (T z) n μ σ * W μ * W σ)) := by
        simp only [M_mat, rhsVec, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.transpose_apply, mul_neg, Finset.sum_neg_distrib]
        congr 1
        have hstep : (∑ n : Fin 4, (∑ lam : Fin 4, JT lam ρ * g₂ (T z) lam n) *
            (∑ μ : Fin 4, ∑ σ : Fin 4, christoffel4 g₂ (T z) n μ σ * W μ * W σ)) =
            ∑ n : Fin 4, ∑ lam : Fin 4,
              JT lam ρ * (g₂ (T z) lam n *
                (∑ μ : Fin 4, ∑ σ : Fin 4, christoffel4 g₂ (T z) n μ σ * W μ * W σ)) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun lam _ => by ring
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun lam _ => (Finset.mul_sum _ _ _).symm
      rw [h1]
      refine congr_arg Neg.neg (Finset.sum_congr rfl fun lam _ => ?_)
      rw [sum_metric_mul_christoffel4_quad hdet₂ W lam]
    have hlhs_ρ : (M_mat *ᵥ lhsVec) ρ =
        (∑ n : Fin 4, M_mat ρ n *
          (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (pderiv4 κ (fun w => T w n)) z * V α * V κ)) -
        ((∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (fun w => g₁ w κ ρ) z * V α * V κ) -
         (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 ρ (fun w => g₁ w α κ) z * V α * V κ)) := by
      have h2 : (∑ n : Fin 4, M_mat ρ n *
          (∑ β : Fin 4, JT n β *
            (∑ α : Fin 4, ∑ κ : Fin 4, christoffel4 g₁ z β α κ * V α * V κ))) =
          ∑ β : Fin 4, g₁ z ρ β *
            (∑ α : Fin 4, ∑ κ : Fin 4, christoffel4 g₁ z β α κ * V α * V κ) := by
        have hMJ : M_mat * JT = g₁ z := hg₁_eq.symm
        have hstep : (∑ n : Fin 4, M_mat ρ n *
            (∑ β : Fin 4, JT n β *
              (∑ α : Fin 4, ∑ κ : Fin 4, christoffel4 g₁ z β α κ * V α * V κ))) =
            ∑ n : Fin 4, ∑ β : Fin 4,
              (M_mat ρ n * JT n β) *
                (∑ α : Fin 4, ∑ κ : Fin 4, christoffel4 g₁ z β α κ * V α * V κ) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => by ring
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [← Finset.sum_mul]
        have he := congr_arg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A ρ β) hMJ
        dsimp [Matrix.mul_apply] at he
        rw [he]
      calc (M_mat *ᵥ lhsVec) ρ
          = (∑ n : Fin 4, M_mat ρ n *
              (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (pderiv4 κ (fun w => T w n)) z * V α * V κ)) -
            (∑ n : Fin 4, M_mat ρ n *
              (∑ β : Fin 4, JT n β *
                (∑ α : Fin 4, ∑ κ : Fin 4, christoffel4 g₁ z β α κ * V α * V κ))) := by
              simp only [lhsVec, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
        _ = _ := by
              rw [h2, sum_metric_mul_christoffel4_quad hdet₁ V ρ]
    -- Now decompose the two derivative sums in `hlhs_ρ` using `hp_g₁`:
    let T0 := ∑ n : Fin 4, M_mat ρ n *
      (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (pderiv4 κ (fun w => T w n)) z * V α * V κ)
    let C_hess := ∑ α : Fin 4, ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
      JT μ κ * g₂ (T z) μ σ * pderiv4 α (pderiv4 ρ (fun w => T w σ)) z * V α * V κ
    have hsum_A : (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (fun w => g₁ w κ ρ) z * V α * V κ) =
        T0 +
        (∑ lam : Fin 4, JT lam ρ *
          (∑ μ : Fin 4, ∑ σ : Fin 4, pderiv4 μ (fun y => g₂ y σ lam) (T z) * W μ * W σ)) +
        C_hess := by
      simp_rw [hp_g₁]
      have hsplit : (∑ α : Fin 4, ∑ κ : Fin 4,
          (∑ μ : Fin 4, ∑ σ : Fin 4,
            (pderiv4 α (pderiv4 κ (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ ρ +
             JT μ κ * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam α) * JT σ ρ +
             JT μ κ * g₂ (T z) μ σ * pderiv4 α (pderiv4 ρ (fun w => T w σ)) z)) * V α * V κ) =
          (∑ α : Fin 4, ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
            pderiv4 α (pderiv4 κ (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ ρ * V α * V κ) +
          (∑ α : Fin 4, ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
            JT μ κ * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam α) * JT σ ρ * V α * V κ) +
          C_hess := by
        dsimp only [C_hess]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun κ _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        have hm : (∑ μ : Fin 4, (∑ σ : Fin 4,
            (pderiv4 α (pderiv4 κ (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ ρ +
             JT μ κ * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam α) * JT σ ρ +
             JT μ κ * g₂ (T z) μ σ * pderiv4 α (pderiv4 ρ (fun w => T w σ)) z)) * V α * V κ) =
            ∑ μ : Fin 4, ∑ σ : Fin 4,
              (pderiv4 α (pderiv4 κ (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ ρ * V α * V κ +
               JT μ κ * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam α) * JT σ ρ * V α * V κ +
               JT μ κ * g₂ (T z) μ σ * pderiv4 α (pderiv4 ρ (fun w => T w σ)) z * V α * V κ) := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => by ring
        rw [hm]
      rw [hsplit]
      congr 2
      · -- First subterm = `T0`:
        dsimp only [T0, M_mat]
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        calc (∑ α : Fin 4, ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
              pderiv4 α (pderiv4 κ (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ ρ * V α * V κ)
            = ∑ α : Fin 4, ∑ μ : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
                pderiv4 α (pderiv4 κ (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ ρ * V α * V κ :=
                Finset.sum_congr rfl fun α _ => Finset.sum_comm
          _ = ∑ μ : Fin 4, ∑ α : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
                pderiv4 α (pderiv4 κ (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ ρ * V α * V κ :=
                Finset.sum_comm
          _ = ∑ n : Fin 4, (∑ σ : Fin 4, JT σ ρ * g₂ (T z) σ n) *
                (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (pderiv4 κ (fun w => T w n)) z * V α * V κ) := by
                refine Finset.sum_congr rfl fun n _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun α _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun κ _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun σ _ => by rw [hsym₂.apply n σ]; ring
      · -- Middle subterm = `∑_{lam,μ,σ} JT lam ρ * ∂_μ g₂_{σ lam} * W μ * W σ`:
        -- Factor `(∑_α JT a α * V α) = W a` and `(∑_κ JT b κ * V κ) = W b`:
        calc (∑ α : Fin 4, ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
              JT μ κ * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam α) * JT σ ρ * V α * V κ)
            = ∑ α : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ lam : Fin 4,
                JT σ ρ * pderiv4 lam (fun y => g₂ y μ σ) (T z) * (JT lam α * V α) * (JT μ κ * V κ) := by
              refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun κ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun μ _ => ?_
              simp only [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun lam _ => by ring
          _ = ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ lam : Fin 4,
                JT σ ρ * pderiv4 lam (fun y => g₂ y μ σ) (T z) * W lam * W μ := by
              -- Push `∑ α` and `∑ κ` inside:
              calc _ = ∑ κ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ lam : Fin 4,
                    JT σ ρ * pderiv4 lam (fun y => g₂ y μ σ) (T z) * W lam * (JT μ κ * V κ) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun κ _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun σ _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun μ _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun lam _ => ?_
                    rw [← hW_def lam, Finset.mul_sum, Finset.sum_mul]
                _ = _ := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun σ _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun μ _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun lam _ => ?_
                    rw [← hW_def μ, Finset.mul_sum]
          _ = ∑ lam : Fin 4, JT lam ρ *
                (∑ μ : Fin 4, ∑ σ : Fin 4, pderiv4 μ (fun y => g₂ y σ lam) (T z) * W μ * W σ) := by
              refine Finset.sum_congr rfl fun lam _ => ?_
              rw [Finset.mul_sum, Finset.sum_comm]
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun μ _ => by ring
    have hsum_B : (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 ρ (fun w => g₁ w α κ) z * V α * V κ) =
        2 * C_hess +
        (∑ lam : Fin 4, JT lam ρ *
          (∑ μ : Fin 4, ∑ σ : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * W μ * W σ)) := by
      simp_rw [hp_g₁]
      have hsplit : (∑ α : Fin 4, ∑ κ : Fin 4,
          (∑ μ : Fin 4, ∑ σ : Fin 4,
            (pderiv4 ρ (pderiv4 α (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ κ +
             JT μ α * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam ρ) * JT σ κ +
             JT μ α * g₂ (T z) μ σ * pderiv4 ρ (pderiv4 κ (fun w => T w σ)) z)) * V α * V κ) =
          (∑ α : Fin 4, ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
            pderiv4 ρ (pderiv4 α (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ κ * V α * V κ) +
          (∑ α : Fin 4, ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
            JT μ α * g₂ (T z) μ σ * pderiv4 ρ (pderiv4 κ (fun w => T w σ)) z * V α * V κ) +
          (∑ α : Fin 4, ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
            JT μ α * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam ρ) * JT σ κ * V α * V κ) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun κ _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        have hm : (∑ μ : Fin 4, (∑ σ : Fin 4,
            (pderiv4 ρ (pderiv4 α (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ κ +
             JT μ α * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam ρ) * JT σ κ +
             JT μ α * g₂ (T z) μ σ * pderiv4 ρ (pderiv4 κ (fun w => T w σ)) z)) * V α * V κ) =
            ∑ μ : Fin 4, ∑ σ : Fin 4,
              (pderiv4 ρ (pderiv4 α (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ κ * V α * V κ +
               JT μ α * g₂ (T z) μ σ * pderiv4 ρ (pderiv4 κ (fun w => T w σ)) z * V α * V κ +
               JT μ α * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam ρ) * JT σ κ * V α * V κ) := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => by ring
        rw [hm]
      rw [hsplit]
      have hB1 : (∑ α : Fin 4, ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
            pderiv4 ρ (pderiv4 α (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ κ * V α * V κ) = C_hess := by
        dsimp only [C_hess]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun κ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun μ _ => ?_
        rw [hT_comm μ ρ α, hsym₂.apply μ σ]; ring
      have hB2 : (∑ α : Fin 4, ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
            JT μ α * g₂ (T z) μ σ * pderiv4 ρ (pderiv4 κ (fun w => T w σ)) z * V α * V κ) = C_hess := by
        dsimp only [C_hess]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun α _ =>
          Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [hT_comm σ ρ κ]; ring
      have hB3 : (∑ α : Fin 4, ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
            JT μ α * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam ρ) * JT σ κ * V α * V κ) =
          ∑ lam : Fin 4, JT lam ρ *
            (∑ μ : Fin 4, ∑ σ : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * W μ * W σ) := by
        calc _ = ∑ α : Fin 4, ∑ κ : Fin 4, ∑ lam : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
              JT lam ρ * pderiv4 lam (fun y => g₂ y μ σ) (T z) * (JT μ α * V α) * (JT σ κ * V κ) := by
              refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun κ _ => ?_
              have hinner : (∑ μ : Fin 4, ∑ σ : Fin 4,
                  JT μ α * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam ρ) * JT σ κ * V α * V κ) =
                  ∑ μ : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4,
                    JT lam ρ * pderiv4 lam (fun y => g₂ y μ σ) (T z) * (JT μ α * V α) * (JT σ κ * V κ) := by
                refine Finset.sum_congr rfl fun μ _ => ?_
                have hσl : (∑ σ : Fin 4,
                    JT μ α * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam ρ) * JT σ κ * V α * V κ) =
                    ∑ σ : Fin 4, ∑ lam : Fin 4,
                      JT lam ρ * pderiv4 lam (fun y => g₂ y μ σ) (T z) * (JT μ α * V α) * (JT σ κ * V κ) := by
                  refine Finset.sum_congr rfl fun σ _ => ?_
                  simp only [Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun lam _ => by ring
                rw [hσl, Finset.sum_comm]
              rw [hinner, Finset.sum_comm]
          _ = ∑ κ : Fin 4, ∑ lam : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
                JT lam ρ * pderiv4 lam (fun y => g₂ y μ σ) (T z) * W μ * (JT σ κ * V κ) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun κ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun lam _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [← hW_def μ, Finset.mul_sum, Finset.sum_mul]
          _ = ∑ lam : Fin 4, JT lam ρ *
                (∑ μ : Fin 4, ∑ σ : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * W μ * W σ) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun lam _ => ?_
              rw [Finset.mul_sum, Finset.sum_comm]
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [Finset.mul_sum, Finset.sum_comm]
              refine Finset.sum_congr rfl fun σ _ => ?_
              simp only [← hW_def σ, Finset.mul_sum]
              refine Finset.sum_congr rfl fun κ _ => by ring
      rw [hB1, hB2, hB3]; ring
    rw [hlhs_ρ, hrhs_ρ]
    change T0 - ((∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (fun w => g₁ w κ ρ) z * V α * V κ) -
      (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 ρ (fun w => g₁ w α κ) z * V α * V κ)) = _
    rw [hsum_A, hsum_B]
    have hrw : ∀ lam : Fin 4,
        JT lam ρ * (1 / 2 * ∑ μ : Fin 4, ∑ σ : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * W μ * W σ) =
        (1 / 2) * (JT lam ρ * ∑ μ : Fin 4, ∑ σ : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * W μ * W σ) :=
      fun _ => by ring
    simp only [mul_sub, Finset.sum_sub_distrib, hrw, ← Finset.mul_sum]
    ring
  have hunit_M : IsUnit M_mat.det := isUnit_iff_ne_zero.mpr hM_det
  have hdiff0 : M_mat *ᵥ (lhsVec - rhsVec) = 0 := by
    ext ρ
    rw [Matrix.mulVec_sub, Pi.sub_apply, hM_eq ρ, sub_self, Pi.zero_apply]
  have hzero : lhsVec - rhsVec = 0 := by
    calc lhsVec - rhsVec
        = (1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ (lhsVec - rhsVec) := (Matrix.one_mulVec _).symm
      _ = (M_mat⁻¹ * M_mat) *ᵥ (lhsVec - rhsVec) := by rw [Matrix.nonsing_inv_mul M_mat hunit_M]
      _ = M_mat⁻¹ *ᵥ (M_mat *ᵥ (lhsVec - rhsVec)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = M_mat⁻¹ *ᵥ 0 := by rw [hdiff0]
      _ = 0 := Matrix.mulVec_zero _
  exact sub_eq_zero.mp (congr_fun hzero ν)

/-- Pushing a Picard geodesic curve `γV` of `kerrIngoingPolarMetric4 b₁ M₁ a₁` forward by any `C²`
local isometry `T : U_src → kerrPositiveRadiusDomain4` produces a Picard geodesic curve of
`kerrIngoingPolarMetric4 b₂ M₁ a₁`. -/
lemma geodPicard_pushforward_isometry
    (b₁ b₂ : Bool) (M₁ a₁ : ℝ)
    {U_src : Set Vec4} (hU_src : IsOpen U_src) (hU_sub : U_src ⊆ kerrPositiveRadiusDomain4)
    {T : Vec4 → Vec4} (hT_cd : ContDiffOn ℝ 2 T U_src)
    (hT_maps : MapsTo T U_src kerrPositiveRadiusDomain4)
    (hJT_det : ∀ z ∈ U_src, (jacobianMat4 T z).det ≠ 0)
    (hpb : ∀ z ∈ U_src,
      pullbackSym2_4 T (kerrIngoingPolarMetric4 b₂ M₁ a₁) z =
        kerrIngoingPolarMetric4 b₁ M₁ a₁ z)
    {τ : ℝ} {x₀ L₀ : Vec4} {γV : GeodStateBCF}
    (hγ_in : ∀ s : UnitInterval01, vecAtBCF01 γV.1 s ∈ U_src)
    (hsol : γV = (fun i => constBCF01 (x₀ i), fun i => constBCF01 (L₀ i)) +
      τ • intGeodState (geodRHS_BCF b₁ M₁ a₁ γV)) :
    ∃ γV_T : GeodStateBCF,
      γV_T ∈ geodPosDomainBCF ∧
      (∀ s : UnitInterval01, vecAtBCF01 γV_T.1 s = T (vecAtBCF01 γV.1 s)) ∧
      γV_T =
        (fun i => constBCF01 (T x₀ i),
         fun i => constBCF01 ((jacobianMat4 T x₀ *ᵥ fun j => L₀ j) i)) +
        τ • intGeodState (geodRHS_BCF b₂ M₁ a₁ γV_T) := by
  have hpos₁ : γV ∈ geodPosDomainBCF := fun s => hU_sub (hγ_in s)
  have hγ_cont : Continuous (fun s : UnitInterval01 => vecAtBCF01 γV.1 s) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp
      (continuous_pi fun i => (γV.1 i).continuous)
  have hJT_cd1 : ∀ ν β : Fin 4, ContDiffOn ℝ 1 (fun z => jacobianMat4 T z ν β) U_src :=
    fun ν β => contDiffOn_pderiv4_of_open 1 β hU_src
      ((coordCLM4 ν).contDiff.comp_contDiffOn hT_cd)
  let γV_T : GeodStateBCF :=
    (fun i => BoundedContinuousFunction.mkOfCompact
      ⟨fun s : UnitInterval01 => T (vecAtBCF01 γV.1 s) i,
       ((coordCLM4 i).continuous.comp_continuousOn hT_cd.continuousOn).comp_continuous hγ_cont hγ_in⟩,
     fun ν => BoundedContinuousFunction.mkOfCompact
      ⟨fun s : UnitInterval01 => ∑ β : Fin 4, jacobianMat4 T (vecAtBCF01 γV.1 s) ν β * γV.2 β s,
       continuous_finsetSum Finset.univ fun β _ =>
         (((hJT_cd1 ν β).continuousOn.comp_continuous hγ_cont hγ_in).mul (γV.2 β).continuous)⟩)
  have hpos₂ : γV_T ∈ geodPosDomainBCF := fun s => hT_maps (hγ_in s)
  have hvec_T : ∀ s : UnitInterval01, vecAtBCF01 γV_T.1 s = T (vecAtBCF01 γV.1 s) := by
    intro s; ext i; rfl
  let s0 : UnitInterval01 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hγ0 : vecAtBCF01 γV.1 s0 = x₀ := by
    ext i
    have h1 := congr_arg (fun q : GeodStateBCF => q.1 i s0) hsol
    simpa [s0] using h1
  have hV0 : (fun j : Fin 4 => γV.2 j s0) = fun j => L₀ j := by
    ext j
    have h2 := congr_arg (fun q : GeodStateBCF => q.2 j s0) hsol
    simpa [s0] using h2
  -- Extend `γ` and `V` globally to `ℝ` via `rawIntBCF01` so derivatives on `[0, 1]` are two-sided:
  let γ_ext : ℝ → Vec4 := fun u =>
    WithLp.toLp 2 fun i => x₀ i + τ * rawIntBCF01 ((geodRHS_BCF b₁ M₁ a₁ γV).1 i) u
  let V_ext : ℝ → Fin 4 → ℝ := fun u j =>
    L₀ j + τ * rawIntBCF01 ((geodRHS_BCF b₁ M₁ a₁ γV).2 j) u
  have hγ_ext_mem : ∀ {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1), γ_ext u = vecAtBCF01 γV.1 ⟨u, hu⟩ := by
    intro u hu; ext i
    have h1 := congr_arg (fun q : GeodStateBCF => q.1 i ⟨u, hu⟩) hsol
    simpa [γ_ext] using h1.symm
  have hV_ext_mem : ∀ {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (j : Fin 4),
      V_ext u j = γV.2 j ⟨u, hu⟩ := by
    intro u hu j
    have h2 := congr_arg (fun q : GeodStateBCF => q.2 j ⟨u, hu⟩) hsol
    simpa [V_ext] using h2.symm
  have hγ_ext_deriv : ∀ {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1),
      HasDerivAt γ_ext (WithLp.toLp 2 fun i => τ * γV.2 i ⟨u, hu⟩) u := by
    intro u hu
    let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
    refine (eLp.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_pi.mpr fun i =>
      (((hasStrictDerivAt_rawIntBCF01 ((geodRHS_BCF b₁ M₁ a₁ γV).1 i) u).hasDerivAt.const_mul τ).const_add (x₀ i)))).congr_deriv ?_
    ext i
    simp [eLp, geodRHS_BCF, extBCF01_of_mem _ hu]
  have hV_ext_deriv : ∀ {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (β : Fin 4),
      HasDerivAt (fun r => V_ext r β)
        (-τ * ∑ α : Fin 4, ∑ κ : Fin 4,
          christoffel4 (kerrIngoingPolarMetric4 b₁ M₁ a₁) (vecAtBCF01 γV.1 ⟨u, hu⟩) β α κ *
            γV.2 α ⟨u, hu⟩ * γV.2 κ ⟨u, hu⟩) u := by
    intro u hu β
    refine (((hasStrictDerivAt_rawIntBCF01 ((geodRHS_BCF b₁ M₁ a₁ γV).2 β) u).hasDerivAt.const_mul τ).const_add (L₀ β)).congr_deriv ?_
    rw [extBCF01_of_mem _ hu]
    let su : UnitInterval01 := ⟨u, hu⟩
    have hRHS_β : (geodRHS_BCF b₁ M₁ a₁ γV).2 β su =
        - ∑ α : Fin 4, ∑ κ : Fin 4,
          christoffel4 (kerrIngoingPolarMetric4 b₁ M₁ a₁) (vecAtBCF01 γV.1 su) β α κ *
            γV.2 α su * γV.2 κ su := by
      show (-(∑ α : Fin 4, ∑ κ : Fin 4, chrisBCF b₁ M₁ a₁ β α κ γV.1 * γV.2 α * γV.2 κ)) su = _
      simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply,
        BoundedContinuousFunction.coe_sum, Finset.sum_apply,
        BoundedContinuousFunction.coe_mul, Pi.mul_apply]
      congr 1
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun κ _ => ?_
      rw [chrisBCF_apply b₁ M₁ a₁ β α κ hpos₁ su]
    change τ * (geodRHS_BCF b₁ M₁ a₁ γV).2 β su = _
    rw [hRHS_β]; ring
  have hvac₂ := satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 b₂ M₁ a₁
  -- Verify integral equations for `γV_T.1` and `γV_T.2` via 1D Grönwall (`K = 0, ε = 0`) on `[0, 1]`:
  refine ⟨γV_T, hpos₂, hvec_T, Prod.ext (funext fun i => ?_) (funext fun ν => ?_)⟩
  · ext s
    let diff1 : ℝ → ℝ := fun u =>
      T (γ_ext u) i - (T x₀ i + τ * rawIntBCF01 ((geodRHS_BCF b₂ M₁ a₁ γV_T).1 i) u)
    have hdiff1_deriv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt diff1 0 u := by
      intro u hu
      let su : UnitInterval01 := ⟨u, hu⟩
      have hTi_d : DifferentiableAt ℝ (fun z => T z i) (γ_ext u) := by
        rw [hγ_ext_mem hu]
        exact (((coordCLM4 i).contDiff.comp_contDiffOn hT_cd).contDiffAt
          (hU_src.mem_nhds (hγ_in su))).differentiableAt (by norm_num)
      have hd_left := hTi_d.hasFDerivAt.comp_hasDerivAt u (hγ_ext_deriv hu)
      have hd_right := (((hasStrictDerivAt_rawIntBCF01 ((geodRHS_BCF b₂ M₁ a₁ γV_T).1 i) u).hasDerivAt).const_mul τ).const_add (T x₀ i)
      refine (hd_left.sub hd_right).congr_deriv ?_
      have hl_val : fderiv ℝ (fun z => T z i) (γ_ext u) (WithLp.toLp 2 fun j => τ * γV.2 j su) =
          τ * ∑ β : Fin 4, jacobianMat4 T (vecAtBCF01 γV.1 su) i β * γV.2 β su := by
        have hdecomp : (WithLp.toLp 2 fun j : Fin 4 => τ * γV.2 j su) =
            ∑ β : Fin 4, (τ * γV.2 β su) • basisVec4 β := by
          ext j; simp [basisVec4_apply]
        rw [hdecomp, hγ_ext_mem hu, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [map_smul, smul_eq_mul]; dsimp [jacobianMat4, pderiv4]; ring
      rw [hl_val, extBCF01_of_mem _ hu]
      change τ * (∑ β : Fin 4, jacobianMat4 T (vecAtBCF01 γV.1 su) i β * γV.2 β su) -
        τ * (γV_T.2 i su) = 0
      dsimp [γV_T]; ring
    have hcont1 : ContinuousOn diff1 (Icc 0 1) :=
      fun u hu =>
        (hdiff1_deriv u hu).continuousAt.continuousWithinAt
    have h0_1 : ‖diff1 0‖ ≤ 0 := by
      have hz : diff1 0 = 0 := by
        have h00 : γ_ext 0 = x₀ := by
          rw [hγ_ext_mem (left_mem_Icc.mpr zero_le_one), hγ0]
        simp [diff1, h00]
      simp [hz]
    have hgr1 := norm_le_gronwallBound_of_norm_deriv_right_le (K := 0) (ε := 0) hcont1
      (fun u hu => (hdiff1_deriv u ⟨hu.1, le_of_lt hu.2⟩).hasDerivWithinAt)
      h0_1 (fun _ _ => by simp) s.1 s.2
    rw [gronwallBound_ε0_δ0] at hgr1
    have hzero1 : diff1 s.1 = 0 := norm_le_zero_iff.mp hgr1
    dsimp [diff1] at hzero1
    rw [hγ_ext_mem s.2] at hzero1
    exact sub_eq_zero.mp hzero1
  · ext s
    let diff2 : ℝ → ℝ := fun u =>
      (∑ β : Fin 4, jacobianMat4 T (γ_ext u) ν β * V_ext u β) -
        ((jacobianMat4 T x₀ *ᵥ fun j => L₀ j) ν +
          τ * rawIntBCF01 ((geodRHS_BCF b₂ M₁ a₁ γV_T).2 ν) u)
    have hdiff2_deriv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt diff2 0 u := by
      intro u hu
      let su : UnitInterval01 := ⟨u, hu⟩
      have hd_sum : HasDerivAt (fun r => ∑ β : Fin 4, jacobianMat4 T (γ_ext r) ν β * V_ext r β)
          (τ * ((∑ α : Fin 4, ∑ κ : Fin 4,
              pderiv4 α (pderiv4 κ (fun w => T w ν)) (vecAtBCF01 γV.1 su) * γV.2 α su * γV.2 κ su) -
            (∑ β : Fin 4, jacobianMat4 T (vecAtBCF01 γV.1 su) ν β *
              (∑ α : Fin 4, ∑ κ : Fin 4,
                christoffel4 (kerrIngoingPolarMetric4 b₁ M₁ a₁) (vecAtBCF01 γV.1 su) β α κ *
                  γV.2 α su * γV.2 κ su)))) u := by
        have heach : ∀ β : Fin 4,
            HasDerivAt (fun r => jacobianMat4 T (γ_ext r) ν β * V_ext r β)
              ((∑ α : Fin 4, pderiv4 α (pderiv4 β (fun w => T w ν)) (vecAtBCF01 γV.1 su) *
                  (τ * γV.2 α su)) * γV.2 β su +
               jacobianMat4 T (vecAtBCF01 γV.1 su) ν β *
                 (-τ * ∑ α : Fin 4, ∑ κ : Fin 4,
                   christoffel4 (kerrIngoingPolarMetric4 b₁ M₁ a₁) (vecAtBCF01 γV.1 su) β α κ *
                     γV.2 α su * γV.2 κ su)) u := by
          intro β
          have hJ_d : DifferentiableAt ℝ (fun z => jacobianMat4 T z ν β) (γ_ext u) := by
            rw [hγ_ext_mem hu]
            exact ((hJT_cd1 ν β).contDiffAt (hU_src.mem_nhds (hγ_in su))).differentiableAt one_ne_zero
          have hdJ : HasDerivAt (fun r => jacobianMat4 T (γ_ext r) ν β)
              (∑ α : Fin 4, pderiv4 α (pderiv4 β (fun w => T w ν)) (vecAtBCF01 γV.1 su) *
                (τ * γV.2 α su)) u := by
            refine (hJ_d.hasFDerivAt.comp_hasDerivAt u (hγ_ext_deriv hu)).congr_deriv ?_
            have hdecomp : (WithLp.toLp 2 fun j : Fin 4 => τ * γV.2 j su) =
                ∑ α : Fin 4, (τ * γV.2 α su) • basisVec4 α := by
              ext j; simp [basisVec4_apply]
            rw [hdecomp, hγ_ext_mem hu, map_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [map_smul, smul_eq_mul]
            change (τ * γV.2 α su) * pderiv4 α (pderiv4 β (fun w => T w ν)) (vecAtBCF01 γV.1 su) = _
            ring
          refine (hdJ.mul (hV_ext_deriv hu β)).congr_deriv ?_
          rw [hγ_ext_mem hu, hV_ext_mem hu β]
        refine (HasDerivAt.fun_sum fun β _ => heach β).congr_deriv ?_
        rw [Finset.sum_add_distrib, mul_sub]
        have hp1 : (∑ β : Fin 4, (∑ α : Fin 4,
            pderiv4 α (pderiv4 β (fun w => T w ν)) (vecAtBCF01 γV.1 su) * (τ * γV.2 α su)) * γV.2 β su) =
            τ * ∑ α : Fin 4, ∑ κ : Fin 4,
              pderiv4 α (pderiv4 κ (fun w => T w ν)) (vecAtBCF01 γV.1 su) * γV.2 α su * γV.2 κ su := by
          have hs1 : (∑ β : Fin 4, (∑ α : Fin 4,
              pderiv4 α (pderiv4 β (fun w => T w ν)) (vecAtBCF01 γV.1 su) * (τ * γV.2 α su)) * γV.2 β su) =
              ∑ β : Fin 4, ∑ α : Fin 4,
                τ * (pderiv4 α (pderiv4 β (fun w => T w ν)) (vecAtBCF01 γV.1 su) * γV.2 α su * γV.2 β su) := by
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => by ring
          rw [hs1, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => (Finset.mul_sum _ _ _).symm
        have hp2 : (∑ β : Fin 4, jacobianMat4 T (vecAtBCF01 γV.1 su) ν β *
            (-τ * ∑ α : Fin 4, ∑ κ : Fin 4,
              christoffel4 (kerrIngoingPolarMetric4 b₁ M₁ a₁) (vecAtBCF01 γV.1 su) β α κ *
                γV.2 α su * γV.2 κ su)) =
            -(τ * ∑ β : Fin 4, jacobianMat4 T (vecAtBCF01 γV.1 su) ν β *
              (∑ α : Fin 4, ∑ κ : Fin 4,
                christoffel4 (kerrIngoingPolarMetric4 b₁ M₁ a₁) (vecAtBCF01 γV.1 su) β α κ *
                  γV.2 α su * γV.2 κ su)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun β _ => by ring
        rw [hp1, hp2]; ring
      have hd_right := (((hasStrictDerivAt_rawIntBCF01 ((geodRHS_BCF b₂ M₁ a₁ γV_T).2 ν) u).hasDerivAt).const_mul τ).const_add ((jacobianMat4 T x₀ *ᵥ fun j => L₀ j) ν)
      refine (hd_sum.sub hd_right).congr_deriv ?_
      have hquad := christoffel4_pullback_quadratic hU_src isOpen_kerrPositiveRadiusDomain4
        hT_cd hT_maps (fun μ σ => (hvac₂.smooth μ σ).of_le (by simp))
        (fun y hy => (hvac₂.lorentzian y hy).isSymm)
        (fun y hy => ne_of_lt (hvac₂.lorentzian y hy).det_neg)
        hpb (hγ_in su) (hJT_det _ (hγ_in su)) (fun j => γV.2 j su) ν
      dsimp only at hquad
      rw [hquad, extBCF01_of_mem _ hu]
      have hRHS₂ : (geodRHS_BCF b₂ M₁ a₁ γV_T).2 ν su =
          - ∑ μ : Fin 4, ∑ σ : Fin 4,
            christoffel4 (kerrIngoingPolarMetric4 b₂ M₁ a₁) (T (vecAtBCF01 γV.1 su)) ν μ σ *
              (jacobianMat4 T (vecAtBCF01 γV.1 su) *ᵥ fun j => γV.2 j su) μ *
              (jacobianMat4 T (vecAtBCF01 γV.1 su) *ᵥ fun j => γV.2 j su) σ := by
        show (-(∑ μ : Fin 4, ∑ σ : Fin 4, chrisBCF b₂ M₁ a₁ ν μ σ γV_T.1 * γV_T.2 μ * γV_T.2 σ)) su = _
        simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply,
          BoundedContinuousFunction.coe_sum, Finset.sum_apply,
          BoundedContinuousFunction.coe_mul, Pi.mul_apply]
        congr 1
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [chrisBCF_apply b₂ M₁ a₁ ν μ σ hpos₂ su, hvec_T su]
        rfl
      change τ * (- ∑ μ : Fin 4, ∑ σ : Fin 4,
          christoffel4 (kerrIngoingPolarMetric4 b₂ M₁ a₁) (T (vecAtBCF01 γV.1 su)) ν μ σ *
            (jacobianMat4 T (vecAtBCF01 γV.1 su) *ᵥ fun j => γV.2 j su) μ *
            (jacobianMat4 T (vecAtBCF01 γV.1 su) *ᵥ fun j => γV.2 j su) σ) -
        τ * (geodRHS_BCF b₂ M₁ a₁ γV_T).2 ν su = 0
      rw [hRHS₂]; ring
    have hcont2 : ContinuousOn diff2 (Icc 0 1) :=
      fun u hu =>
        (hdiff2_deriv u hu).continuousAt.continuousWithinAt
    have h0_2 : ‖diff2 0‖ ≤ 0 := by
      have hz : diff2 0 = 0 := by
        have h00 : γ_ext 0 = x₀ := by
          rw [hγ_ext_mem (left_mem_Icc.mpr zero_le_one), hγ0]
        have hV00 : ∀ β : Fin 4, V_ext 0 β = L₀ β := fun β => by
          rw [hV_ext_mem (left_mem_Icc.mpr zero_le_one) β]
          exact congr_fun hV0 β
        simp [diff2, h00, hV00, Matrix.mulVec, dotProduct]
      simp [hz]
    have hgr2 := norm_le_gronwallBound_of_norm_deriv_right_le (K := 0) (ε := 0) hcont2
      (fun u hu => (hdiff2_deriv u ⟨hu.1, le_of_lt hu.2⟩).hasDerivWithinAt)
      h0_2 (fun _ _ => by simp) s.1 s.2
    rw [gronwallBound_ε0_δ0] at hgr2
    have hzero2 : diff2 s.1 = 0 := norm_le_zero_iff.mp hgr2
    dsimp [diff2] at hzero2
    rw [hγ_ext_mem s.2] at hzero2
    simp_rw [hV_ext_mem s.2] at hzero2
    exact sub_eq_zero.mp hzero2


lemma blSlicePhi0_halfTurn (isNorth : Bool) (M₁ a₁ v₁ vK₁ r₁ : ℝ)
    {δ_ode : ℝ}
    (hspec : ∀ p : ℝ × ℝ × ℝ, |p.1| < δ_ode → p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 →
      ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blGeodSol isNorth M₁ a₁ vK₁ r₁) p ∧
      blGeodSol isNorth M₁ a₁ vK₁ r₁ p ∈ geodPosDomainBCF ∧
      blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, blGeodSol isNorth M₁ a₁ vK₁ r₁ p) = 0)
    {w : Vec4} (hτ : |w 1 - v₁| < δ_ode) (hXY : (w 2) ^ 2 + (w 3) ^ 2 ≤ 4) :
    halfTurnPolar4 (blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁ w) =
      blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁ (halfTurnPolar4 w) := by
  let p := (w 1 - v₁, w 2, w 3)
  let p_ht := (w 1 - v₁, -w 2, -w 3)
  obtain ⟨_, hpos, hsol⟩ := hspec p hτ hXY
  have hht_cd : ContDiff ℝ 2 halfTurnPolar4 := by
    let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
    change ContDiff ℝ 2 (fun z : Vec4 => eLp ![z 0, z 1, -z 2, -z 3])
    refine eLp.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i <;> simp
    · exact (coordCLM4 0).contDiff
    · exact (coordCLM4 1).contDiff
    · exact (coordCLM4 2).contDiff.neg
    · exact (coordCLM4 3).contDiff.neg
  have hJ_det : ∀ z ∈ kerrPositiveRadiusDomain4, (jacobianMat4 halfTurnPolar4 z).det ≠ 0 := by
    intro z _
    rw [jacobianMat4_halfTurnPolar4 z, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three]
  obtain ⟨γV_T, hpos_T, hvec_T, hsol_T⟩ :=
    geodPicard_pushforward_isometry isNorth isNorth M₁ a₁
      isOpen_kerrPositiveRadiusDomain4 Subset.rfl hht_cd.contDiffOn
      (fun z hz => by have hz1 : 0 < z 1 := hz; show 0 < (halfTurnPolar4 z) 1; simpa [halfTurnPolar4] using hz1)
      hJ_det (fun z _ => pullback_halfTurnPolar4_kerrIngoingPolarMetric4 isNorth M₁ a₁ z)
      (x₀ := mkVec4 vK₁ r₁ (w 2) (w 3))
      (L₀ := blOutgoingNullVec4 isNorth M₁ a₁ r₁ (w 2) (w 3))
      hpos ((blPicardMap_eq_zero_iff isNorth M₁ a₁ vK₁ r₁ p _).mp hsol)
  have hinit_T :
      (fun i => constBCF01 (halfTurnPolar4 (mkVec4 vK₁ r₁ (w 2) (w 3)) i),
       fun i => constBCF01 ((jacobianMat4 halfTurnPolar4 (mkVec4 vK₁ r₁ (w 2) (w 3)) *ᵥ
         fun j => blOutgoingNullVec4 isNorth M₁ a₁ r₁ (w 2) (w 3) j) i)) =
      blInitGeodState isNorth M₁ a₁ vK₁ r₁ p_ht := by
    have hL_ht := blOutgoingNullVec4_halfTurn isNorth M₁ a₁ r₁ (w 2) (w 3)
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · ext s; fin_cases i <;> simp [blInitGeodState, halfTurnPolar4, p_ht]
    · ext s
      rw [jacobianMat4_halfTurnPolar4]
      have hhi := congr_arg (fun v : Vec4 => v i) hL_ht.symm
      fin_cases i <;>
        simp [blInitGeodState, Matrix.mulVec, dotProduct, Fin.sum_univ_four, p_ht] at hhi ⊢ <;>
        simpa [halfTurnPolar4] using hhi
  rw [hinit_T] at hsol_T
  have hsol_ht : blGeodSol isNorth M₁ a₁ vK₁ r₁ p_ht = γV_T :=
    blGeodSol_eq_of_sol isNorth M₁ a₁ vK₁ r₁ p_ht hpos_T
      ((blPicardMap_eq_zero_iff isNorth M₁ a₁ vK₁ r₁ p_ht γV_T).mpr hsol_T)
  have harg : ((halfTurnPolar4 w) 1 - v₁, (halfTurnPolar4 w) 2, (halfTurnPolar4 w) 3) = p_ht := by
    simp [halfTurnPolar4, p_ht]
  unfold blSlicePhi0
  rw [harg, hsol_ht, hvec_T sOne01]

lemma blSlicePhi0_stereoTransition (M₁ a₁ v₁ vK₁ r₁ : ℝ)
    {δ_ode : ℝ}
    (hspecT : ∀ p : ℝ × ℝ × ℝ, |p.1| < δ_ode → p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 →
      ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blGeodSol true M₁ a₁ vK₁ r₁) p ∧
      blGeodSol true M₁ a₁ vK₁ r₁ p ∈ geodPosDomainBCF ∧
      blPicardMap true M₁ a₁ vK₁ r₁ (p, blGeodSol true M₁ a₁ vK₁ r₁ p) = 0)
    {w : Vec4} (hτ : |w 1 - v₁| < δ_ode)
    (hXY_lo : (1 / 4 : ℝ) < (w 2) ^ 2 + (w 3) ^ 2) (hXY_hi : (w 2) ^ 2 + (w 3) ^ 2 < 4)
    (hcurve_ne : ∀ s : UnitInterval01,
      let γ := (blGeodSol true M₁ a₁ vK₁ r₁ (w 1 - v₁, w 2, w 3)).1
      (γ 2 s) ^ 2 + (γ 3 s) ^ 2 ≠ 0) :
    stereoTransition4 (blSlicePhi0 true M₁ a₁ v₁ vK₁ r₁ w) =
      blSlicePhi0 false M₁ a₁ v₁ vK₁ r₁ (stereoTransition4 w) := by
  let p := (w 1 - v₁, w 2, w 3)
  let ρ2 := (w 2) ^ 2 + (w 3) ^ 2
  have hρ2_ne : ρ2 ≠ 0 := ne_of_gt (by linarith)
  let p_st := (w 1 - v₁, w 2 / ρ2, w 3 / ρ2)
  obtain ⟨_, hpos, hsol⟩ := hspecT p hτ (le_of_lt hXY_hi)
  let U_src : Set Vec4 := {z ∈ kerrPositiveRadiusDomain4 | (z 2) ^ 2 + (z 3) ^ 2 ≠ 0}
  have hU_src_open : IsOpen U_src :=
    isOpen_kerrPositiveRadiusDomain4.inter
      (isOpen_ne_fun (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2))
        continuous_const)
  have hJ_det : ∀ z ∈ U_src, (jacobianMat4 stereoTransition4 z).det ≠ 0 := by
    intro z hz
    have hρz : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 := hz.2
    rw [jacobianMat4_stereoTransition4 hρz, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three]
    intro h0
    apply div_ne_zero (by norm_num : (-1 : ℝ) ≠ 0) (pow_ne_zero 2 hρz)
    rw [← h0]
    field_simp [hρz]
    ring
  obtain ⟨γV_T, hpos_T, hvec_T, hsol_T⟩ :=
    geodPicard_pushforward_isometry true false M₁ a₁
      hU_src_open (fun _ hz => hz.1)
      (contDiffOn_stereoTransition4.mono fun _ hz => hz.2)
      (fun z hz => by have hz1 : 0 < z 1 := hz.1; show 0 < (stereoTransition4 z) 1; simpa [stereoTransition4] using hz1)
      hJ_det (fun z hz => pullback_stereoTransition4_kerrIngoingPolarMetric4 M₁ a₁ hz.2)
      (x₀ := mkVec4 vK₁ r₁ (w 2) (w 3))
      (L₀ := blOutgoingNullVec4 true M₁ a₁ r₁ (w 2) (w 3))
      (fun s => ⟨hpos s, hcurve_ne s⟩)
      ((blPicardMap_eq_zero_iff true M₁ a₁ vK₁ r₁ p _).mp hsol)
  have hinit_T :
      (fun i => constBCF01 (stereoTransition4 (mkVec4 vK₁ r₁ (w 2) (w 3)) i),
       fun i => constBCF01 ((jacobianMat4 stereoTransition4 (mkVec4 vK₁ r₁ (w 2) (w 3)) *ᵥ
         fun j => blOutgoingNullVec4 true M₁ a₁ r₁ (w 2) (w 3) j) i)) =
      blInitGeodState false M₁ a₁ vK₁ r₁ p_st := by
    have hL_st := blOutgoingNullVec4_stereoTransition M₁ a₁ vK₁ r₁ hρ2_ne
    dsimp only at hL_st
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · ext s; fin_cases i <;> simp [blInitGeodState, stereoTransition4, p_st, ρ2]
    · ext s
      have hhi := congr_fun hL_st i
      simpa [blInitGeodState, p_st, ρ2] using hhi
  rw [hinit_T] at hsol_T
  have hsol_st : blGeodSol false M₁ a₁ vK₁ r₁ p_st = γV_T :=
    blGeodSol_eq_of_sol false M₁ a₁ vK₁ r₁ p_st hpos_T
      ((blPicardMap_eq_zero_iff false M₁ a₁ vK₁ r₁ p_st γV_T).mpr hsol_T)
  have harg : ((stereoTransition4 w) 1 - v₁, (stereoTransition4 w) 2, (stereoTransition4 w) 3) = p_st := by
    simp [stereoTransition4, p_st, ρ2]
  unfold blSlicePhi0
  rw [harg, hsol_st, hvec_T sOne01]

/-- **Uniform Exterior Boyer–Lindquist Outgoing Null Slice Package (`0 ≤ M₁`, `|a₁| ≤ M₁`,
`r₁ > r_+(M₁, a₁)`, including flat 4D Minkowski `M₁ = a₁ = 0`)**:
Produces a uniform collar half-width `δ₁ > 0` around `v = v₁` on which `blSlicePhi0` satisfies
`OutgoingNullSliceData4` (with `κ = 0`), `halfTurnPolar4` equivariance, `stereoTransition4`
intertwining on `annulusCylH4`, and initial Boyer–Lindquist sphere embedding `{v_K = vK₁, r = r₁}`
with radial velocity `blOutgoingRdot > 0`. -/
theorem exists_boyerLindquistOutgoingSliceData4 {M₁ a₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (ha₁ : |a₁| ≤ M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁ < r₁)
    (v₁ vK₁ : ℝ) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧
      (∀ isNorth : Bool,
        OutgoingNullSliceData4 (v₁ - δ₁) (v₁ + δ₁) v₁ 0
          kerrPositiveRadiusDomain4
          (kerrIngoingPolarMetric4 isNorth M₁ a₁)
          (blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁)) ∧
      (∀ (isNorth : Bool), ∀ w ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁),
        halfTurnPolar4 (blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁ w) =
          blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁ (halfTurnPolar4 w)) ∧
      (∀ w ∈ annulusCylH4 (v₁ - δ₁) (v₁ + δ₁) (1 / 4 : ℝ),
        (blSlicePhi0 true M₁ a₁ v₁ vK₁ r₁ w 2) ^ 2 +
          (blSlicePhi0 true M₁ a₁ v₁ vK₁ r₁ w 3) ^ 2 ≠ 0 ∧
        stereoTransition4 (blSlicePhi0 true M₁ a₁ v₁ vK₁ r₁ w) =
          blSlicePhi0 false M₁ a₁ v₁ vK₁ r₁ (stereoTransition4 w)) ∧
      (∀ (isNorth : Bool), ∀ w ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁), w 1 = v₁ →
        blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁ w = mkVec4 vK₁ r₁ (w 2) (w 3) ∧
        sliceTangentVec4 (blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁) 1 w =
          blOutgoingNullVec4 isNorth M₁ a₁ r₁ (w 2) (w 3)) := by
  have hr_pos : 0 < r₁ := pos_of_gt_kerrOuterHorizonRadius hM₁ hr₁
  obtain ⟨δ_ode, hδ_ode_pos, hspec⟩ := exists_blGeodDelta hM₁ ha₁ hr₁ vK₁
  let δ₀ : ℝ := δ_ode / 4
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; linarith
  have h2δ₀ : 2 * δ₀ ≤ δ_ode := by dsimp [δ₀]; linarith
  -- Open neighborhood `Cyl₀ = cylH4 (v₁ - δ₀) (v₁ + δ₀)`? Wait: to cover the COMPACT closed disk
  -- `K_disk = {XY | XY.1² + XY.2² ≤ 4}`, we need `Φ₀` and its tangents to be continuous on an
  -- OPEN neighborhood of `{0} × {v₁} × K_disk`!
  --Wait: `exists_blGeodDelta` gave `ContDiffAt ℝ ω (blGeodSol b ...)` at EVERY `p` with
  -- `|p.1| < δ_ode` and `p.2.1² + p.2.2² ≤ 4`!
  -- Therefore `blSlicePhi0 b ...` is `ContDiffAt ℝ ω` at EVERY `z = mkVec4 0 v₁ X Y` with `X² + Y² ≤ 4`!
  let Φ₀ := fun b => blSlicePhi0 b M₁ a₁ v₁ vK₁ r₁
  let g_K := fun b => kerrIngoingPolarMetric4 b M₁ a₁
  have hAt_v1 : ∀ (b : Bool) (XY : ℝ × ℝ), XY.1 ^ 2 + XY.2 ^ 2 ≤ 4 →
      ∃ r_xy : ℝ, 0 < r_xy ∧ r_xy ≤ δ₀ ∧
        ∀ u : Vec4, |u 1 - v₁| < r_xy → dist (u 2, u 3) XY < r_xy →
          0 < slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 2 u) (sliceTangentVec4 (Φ₀ b) 2 u) ∧
          0 < slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 2 u) (sliceTangentVec4 (Φ₀ b) 2 u) *
                slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 3 u) (sliceTangentVec4 (Φ₀ b) 3 u) -
              (slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 2 u) (sliceTangentVec4 (Φ₀ b) 3 u)) ^ 2 ∧
          0 < slicePair4 (g_K b) (Φ₀ b) u (basisVec4 1) (sliceTangentVec4 (Φ₀ b) 1 u) ∧
          (let V₁ := sliceTangentVec4 (Φ₀ b) 1 u
           let V₂ := sliceTangentVec4 (Φ₀ b) 2 u
           let V₃ := sliceTangentVec4 (Φ₀ b) 3 u
           0 < V₁ 0 * (V₂ 2 * V₃ 3 - V₂ 3 * V₃ 2) -
               V₂ 0 * (V₁ 2 * V₃ 3 - V₁ 3 * V₃ 2) +
               V₃ 0 * (V₁ 2 * V₂ 3 - V₁ 3 * V₂ 2)) ∧
          ‖(blGeodSol b M₁ a₁ vK₁ r₁ (u 1 - v₁, u 2, u 3)).1 -
            (blInitGeodState b M₁ a₁ vK₁ r₁ (u 1 - v₁, u 2, u 3)).1‖ < (1 / 8 : ℝ) := by
    intro b XY hXY
    let z₀ := mkVec4 0 v₁ XY.1 XY.2
    let p₀ : ℝ × ℝ × ℝ := (0, XY.1, XY.2)
    have hp₀_cd := (hspec b p₀ (by simp [p₀, hδ_ode_pos]) hXY).1
    have hΦ_z₀ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (Φ₀ b) z₀ :=
      (contDiffAt_blSlicePhi0_and_Vel b M₁ a₁ v₁ vK₁ r₁
        (by simpa [z₀, p₀] using hp₀_cd)).1
    -- Values of `Φ₀ b` and `sliceTangentVec4 (Φ₀ b) j` at `z₀`:
    have hz₀_0 : z₀ 0 = 0 := by simp [z₀]
    have hz₀_1 : z₀ 1 = v₁ := by simp [z₀]
    have hproj_z₀ : projH4 z₀ = z₀ := projH4_eq_self hz₀_0
    have hΦ_val : Φ₀ b z₀ = mkVec4 vK₁ r₁ XY.1 XY.2 := by
      simpa [Φ₀, z₀] using (blSlicePhi0_at_v1 b hM₁ hr_pos a₁ v₁ vK₁).1 z₀ hz₀_1
    -- Compute `sliceTangentVec4 (Φ₀ b) j z₀` for `j = 1, 2, 3` (works even at `X² + Y² = 4`!):
    have hV1_z₀ : sliceTangentVec4 (Φ₀ b) 1 z₀ = blOutgoingNullVec4 b M₁ a₁ r₁ XY.1 XY.2 := by
      -- Approach `z₀` along `(X, Y) ↦ c • (X, Y)` for `c < 1` (`c → 1`), where `z_c ∈ cylH4`!
      have hV1_cont : ContinuousAt (sliceTangentVec4 (Φ₀ b) 1) z₀ := by
        have hV_cd : ContDiffAt ℝ 1 (sliceTangentVec4 (Φ₀ b) 1) z₀ := by
          let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
          have h1 : ∀ i : Fin 4, ContDiffAt ℝ 1 (pderiv4 1 (fun u => Φ₀ b u i)) z₀ := fun i =>
            contDiffAt_pderiv4 (n := 1) 1
              (((coordCLM4 i).contDiff.contDiffAt.comp z₀ hΦ_z₀).of_le (le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ⊤)) (by norm_num)
          change ContDiffAt ℝ 1 (fun w => eLp fun i => pderiv4 1 (fun u => Φ₀ b u i) (projH4 w)) z₀
          refine eLp.contDiff.contDiffAt.comp z₀ (contDiffAt_pi.mpr fun i => ?_)
          have h1i : ContDiffAt ℝ 1 (pderiv4 1 (fun u => Φ₀ b u i)) (projH4 z₀) := by
            rw [hproj_z₀]; exact h1 i
          exact h1i.comp z₀ contDiff_projH4.contDiffAt
        exact hV_cd.continuousAt
      have hL_cont : ContinuousAt (fun w : Vec4 => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3)) z₀ :=
        ((contDiff_blOutgoingNullVec4 (n := 1) b hM₁ hr_pos a₁).continuous.comp
          (((coordCLM4 2).continuous).prodMk (coordCLM4 3).continuous)).continuousAt
      let z_seq : ℝ → Vec4 := fun c => mkVec4 0 v₁ (c * XY.1) (c * XY.2)
      have hseq_tend : Filter.Tendsto z_seq (𝓝[<] (1 : ℝ)) (𝓝 z₀) := by
        have hc : Continuous z_seq := by
          let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
          change Continuous (fun c : ℝ => eLp ![0, v₁, c * XY.1, c * XY.2])
          refine eLp.continuous.comp (continuous_pi fun i => ?_)
          fin_cases i <;> simp
          · exact continuous_const
          · exact continuous_const
          · exact continuous_id.mul continuous_const
          · exact continuous_id.mul continuous_const
        exact (hc.tendsto' 1 z₀ (by ext i; fin_cases i <;> simp [z_seq, z₀])).mono_left nhdsWithin_le_nhds
      have hnt : (𝓝[<] (1 : ℝ)).NeBot := inferInstance
      have hev : (fun c : ℝ => sliceTangentVec4 (Φ₀ b) 1 (z_seq c)) =ᶠ[𝓝[<] (1 : ℝ)]
          fun c : ℝ => blOutgoingNullVec4 b M₁ a₁ r₁ ((z_seq c) 2) ((z_seq c) 3) := by
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with c hc
        have hzc_cyl : z_seq c ∈ cylH4 (v₁ - δ₀) (v₁ + δ₀) := by
          refine ⟨⟨by show v₁ - δ₀ < v₁; linarith, by show v₁ < v₁ + δ₀; linarith⟩, ?_⟩
          show (c * XY.1) ^ 2 + (c * XY.2) ^ 2 < 4
          have hc2 : c ^ 2 < 1 := by nlinarith [hc.1, hc.2]
          calc (c * XY.1) ^ 2 + (c * XY.2) ^ 2 = c ^ 2 * (XY.1 ^ 2 + XY.2 ^ 2) := by ring
            _ ≤ c ^ 2 * 4 := mul_le_mul_of_nonneg_left hXY (sq_nonneg c)
            _ < 1 * 4 := by linarith
            _ = 4 := one_mul 4
        exact ((blSlicePhi0_at_v1 b hM₁ hr_pos a₁ v₁ vK₁).2 hδ₀_pos h2δ₀ (hspec b)
          (z_seq c) hzc_cyl (by simp [z_seq])).1
      simpa [z₀] using tendsto_nhds_unique
        ((hV1_cont.tendsto.comp hseq_tend).congr' hev)
        (hL_cont.tendsto.comp hseq_tend)
    have hV2_z₀ : sliceTangentVec4 (Φ₀ b) 2 z₀ = basisVec4 2 := by
      ext i
      show pderiv4 2 (fun u => Φ₀ b u i) (projH4 z₀) = basisVec4 2 i
      rw [hproj_z₀]
      have hd : DifferentiableAt ℝ (fun u => Φ₀ b u i) z₀ :=
        (((coordCLM4 i).contDiff.contDiffAt.comp z₀ hΦ_z₀).differentiableAt (by simp))
      refine pderiv4_eq_of_hasDerivAt hd ?_
      have hline : (fun t : ℝ => Φ₀ b (z₀ + t • basisVec4 2) i) =
          fun t : ℝ => (mkVec4 vK₁ r₁ (XY.1 + t) XY.2) i := by
        ext t
        dsimp [Φ₀]; rw [(blSlicePhi0_at_v1 b hM₁ hr_pos a₁ v₁ vK₁).1 (z₀ + t • basisVec4 2)
          (by simp [z₀, basisVec4_apply])]
        simp [z₀, basisVec4_apply]
      rw [hline]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, basisVec4_apply, Fin.reduceEq, ↓reduceIte]
      · exact hasDerivAt_const 0 vK₁
      · exact hasDerivAt_const 0 r₁
      · exact ((hasDerivAt_id (0 : ℝ)).const_add XY.1).congr_deriv (by ring)
      · exact hasDerivAt_const 0 XY.2
    have hV3_z₀ : sliceTangentVec4 (Φ₀ b) 3 z₀ = basisVec4 3 := by
      ext i
      show pderiv4 3 (fun u => Φ₀ b u i) (projH4 z₀) = basisVec4 3 i
      rw [hproj_z₀]
      have hd : DifferentiableAt ℝ (fun u => Φ₀ b u i) z₀ :=
        (((coordCLM4 i).contDiff.contDiffAt.comp z₀ hΦ_z₀).differentiableAt (by simp))
      refine pderiv4_eq_of_hasDerivAt hd ?_
      have hline : (fun t : ℝ => Φ₀ b (z₀ + t • basisVec4 3) i) =
          fun t : ℝ => (mkVec4 vK₁ r₁ XY.1 (XY.2 + t)) i := by
        ext t
        dsimp [Φ₀]; rw [(blSlicePhi0_at_v1 b hM₁ hr_pos a₁ v₁ vK₁).1 (z₀ + t • basisVec4 3)
          (by simp [z₀, basisVec4_apply])]
        simp [z₀, basisVec4_apply]
      rw [hline]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, basisVec4_apply, Fin.reduceEq, ↓reduceIte]
      · exact hasDerivAt_const 0 vK₁
      · exact hasDerivAt_const 0 r₁
      · exact hasDerivAt_const 0 XY.1
      · exact ((hasDerivAt_id (0 : ℝ)).const_add XY.2).congr_deriv (by ring)
    -- Continuity in `(τ, X, Y)` at `p₀ = (0, XY.1, XY.2)` (independent of `u 0`!):
    let embP : ℝ × ℝ × ℝ → Vec4 := fun p => mkVec4 0 (v₁ + p.1) p.2.1 p.2.2
    have hembP_cd : ContDiff ℝ (⊤ : WithTop ℕ∞) embP := by
      let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
      have hp2 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × ℝ × ℝ => p.2) := contDiff_snd
      change ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × ℝ × ℝ => eLp ![0, v₁ + p.1, p.2.1, p.2.2])
      refine eLp.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i <;> simp
      · exact contDiff_const
      · exact contDiff_const.add contDiff_fst
      · exact contDiff_fst.comp hp2
      · exact contDiff_snd.comp hp2
    have hembP_0 : embP p₀ = z₀ := by ext i; fin_cases i <;> simp [embP, p₀, z₀]
    have hVj_cont_p : ∀ j : Fin 4,
        ContinuousAt (fun p : ℝ × ℝ × ℝ => sliceTangentVec4 (Φ₀ b) j (embP p)) p₀ := by
      intro j
      let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
      have h1 : ∀ i : Fin 4, ContDiffAt ℝ 1 (pderiv4 j (fun u => Φ₀ b u i)) z₀ := fun i =>
        contDiffAt_pderiv4 (n := 1) j
          (((coordCLM4 i).contDiff.contDiffAt.comp z₀ hΦ_z₀).of_le (le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ⊤)) (by norm_num)
      have hVj_z₀ : ContinuousAt (sliceTangentVec4 (Φ₀ b) j) z₀ := by
        have hcd : ContDiffAt ℝ 1 (sliceTangentVec4 (Φ₀ b) j) z₀ := by
          change ContDiffAt ℝ 1 (fun w => eLp fun i => pderiv4 j (fun u => Φ₀ b u i) (projH4 w)) z₀
          refine eLp.contDiff.contDiffAt.comp z₀ (contDiffAt_pi.mpr fun i => ?_)
          have h1i : ContDiffAt ℝ 1 (pderiv4 j (fun u => Φ₀ b u i)) (projH4 z₀) := by
            rw [hproj_z₀]; exact h1 i
          exact h1i.comp z₀ contDiff_projH4.contDiffAt
        exact hcd.continuousAt
      have hVj_emb : ContinuousAt (sliceTangentVec4 (Φ₀ b) j) (embP p₀) := by
        rw [hembP_0]; exact hVj_z₀
      exact hVj_emb.comp hembP_cd.continuous.continuousAt
    have hvac := satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 b M₁ a₁
    have hg_cont_p : ∀ α β : Fin 4,
        ContinuousAt (fun p : ℝ × ℝ × ℝ => g_K b (Φ₀ b (embP p)) α β) p₀ := fun α β => by
      have hpos_z₀ : 0 < (Φ₀ b z₀) 1 := by rw [hΦ_val]; simpa using hr_pos
      have hg_at : ContinuousAt (fun y => g_K b y α β) (Φ₀ b (embP p₀)) := by
        rw [hembP_0]
        exact ((hvac.smooth α β).contDiffAt
          (isOpen_kerrPositiveRadiusDomain4.mem_nhds hpos_z₀)).continuousAt
      have hΦ_p : ContinuousAt (fun p => Φ₀ b (embP p)) p₀ := by
        have hc1 : ContinuousAt (Φ₀ b) (embP p₀) := by rw [hembP_0]; exact hΦ_z₀.continuousAt
        exact hc1.comp hembP_cd.continuous.continuousAt
      exact hg_at.tendsto.comp hΦ_p.tendsto
    have hpair_cont : ∀ (A B : ℝ × ℝ × ℝ → Vec4),
        ContinuousAt A p₀ → ContinuousAt B p₀ →
        ContinuousAt (fun p => slicePair4 (g_K b) (Φ₀ b) (embP p) (A p) (B p)) p₀ := by
      intro A B hA hB
      have hfn : (fun p => slicePair4 (g_K b) (Φ₀ b) (embP p) (A p) (B p)) =
          fun p => ∑ α : Fin 4, ∑ β : Fin 4, g_K b (Φ₀ b (embP p)) α β * A p α * B p β := by
        ext p; dsimp [Φ₀]; simp [slicePair4, bilinForm4, blSlicePhi0_projH4]
      rw [hfn]
      exact tendsto_finsetSum Finset.univ fun α _ =>
        tendsto_finsetSum Finset.univ fun β _ =>
          (((hg_cont_p α β).mul (((coordCLM4 α).continuous.continuousAt).comp hA)).mul
            (((coordCLM4 β).continuous.continuousAt).comp hB)).tendsto
    -- Check strict positivity of all 4 invariants and `< 1 / 8` norm bound at `p₀`:
    have hang := kerrIngoingPolarMetric4_angular_pos b hM₁ a₁
      (z := mkVec4 vK₁ r₁ XY.1 XY.2) (by simpa using hr_pos)
      (V₂ := basisVec4 2) (V₃ := basisVec4 3)
      (by simp [basisVec4_apply]) (by simp [basisVec4_apply])
      (by simp [basisVec4_apply]) (by simp [basisVec4_apply])
    have hg22_0 : 0 < slicePair4 (g_K b) (Φ₀ b) (embP p₀)
        (sliceTangentVec4 (Φ₀ b) 2 (embP p₀)) (sliceTangentVec4 (Φ₀ b) 2 (embP p₀)) := by
      rw [hembP_0]; unfold slicePair4
      rw [hproj_z₀, hΦ_val, hV2_z₀]
      exact hang.1 (by simp [basisVec4_apply])
    have hdet0_0 : 0 < slicePair4 (g_K b) (Φ₀ b) (embP p₀)
          (sliceTangentVec4 (Φ₀ b) 2 (embP p₀)) (sliceTangentVec4 (Φ₀ b) 2 (embP p₀)) *
        slicePair4 (g_K b) (Φ₀ b) (embP p₀)
          (sliceTangentVec4 (Φ₀ b) 3 (embP p₀)) (sliceTangentVec4 (Φ₀ b) 3 (embP p₀)) -
        (slicePair4 (g_K b) (Φ₀ b) (embP p₀)
          (sliceTangentVec4 (Φ₀ b) 2 (embP p₀)) (sliceTangentVec4 (Φ₀ b) 3 (embP p₀))) ^ 2 := by
      rw [hembP_0]; unfold slicePair4
      rw [hproj_z₀, hΦ_val, hV2_z₀, hV3_z₀]
      exact hang.2 (by simp [basisVec4_apply])
    have hcr_0 : 0 < slicePair4 (g_K b) (Φ₀ b) (embP p₀)
        (basisVec4 1) (sliceTangentVec4 (Φ₀ b) 1 (embP p₀)) := by
      rw [hembP_0]; unfold slicePair4
      rw [hproj_z₀, hΦ_val, hV1_z₀]
      exact blOutgoingNull_cr_pos b hM₁ hr_pos a₁ vK₁ XY.1 XY.2
    let orientFn : ℝ × ℝ × ℝ → ℝ := fun p =>
      let V₁ := sliceTangentVec4 (Φ₀ b) 1 (embP p)
      let V₂ := sliceTangentVec4 (Φ₀ b) 2 (embP p)
      let V₃ := sliceTangentVec4 (Φ₀ b) 3 (embP p)
      V₁ 0 * (V₂ 2 * V₃ 3 - V₂ 3 * V₃ 2) -
        V₂ 0 * (V₁ 2 * V₃ 3 - V₁ 3 * V₃ 2) +
        V₃ 0 * (V₁ 2 * V₂ 3 - V₁ 3 * V₂ 2)
    have horient_cont : ContinuousAt orientFn p₀ := by
      have hc : ∀ (j c : Fin 4), ContinuousAt (fun p => sliceTangentVec4 (Φ₀ b) j (embP p) c) p₀ :=
        fun j c => ((coordCLM4 c).continuous.continuousAt).comp (hVj_cont_p j)
      exact ((((hc 1 0).mul (((hc 2 2).mul (hc 3 3)).sub ((hc 2 3).mul (hc 3 2)))).sub
        ((hc 2 0).mul (((hc 1 2).mul (hc 3 3)).sub ((hc 1 3).mul (hc 3 2))))).add
        ((hc 3 0).mul (((hc 1 2).mul (hc 2 3)).sub ((hc 1 3).mul (hc 2 2)))))
    have horient_0 : 0 < orientFn p₀ := by
      dsimp only [orientFn]
      rw [hembP_0, hV1_z₀, hV2_z₀, hV3_z₀]
      simp [blOutgoingNullVec4, basisVec4_apply]
    let normDiffFn : ℝ × ℝ × ℝ → ℝ := fun p =>
      ‖(blGeodSol b M₁ a₁ vK₁ r₁ p).1 - (blInitGeodState b M₁ a₁ vK₁ r₁ p).1‖
    have hnorm_cont : ContinuousAt normDiffFn p₀ :=
      (((continuous_fst.continuousAt).comp hp₀_cd.continuousAt).sub
        ((continuous_fst.continuousAt).comp
          (contDiff_blInitGeodState b hM₁ hr_pos a₁ vK₁).continuous.continuousAt)).norm
    have hnorm_0 : normDiffFn p₀ < (1 / 8 : ℝ) := by
      dsimp [normDiffFn, p₀]
      rw [blGeodSol_zero b hM₁ hr_pos a₁ vK₁ XY.1 XY.2, sub_self, norm_zero]
      norm_num
    have hev1 : ∀ᶠ p in 𝓝 p₀,
        0 < slicePair4 (g_K b) (Φ₀ b) (embP p)
          (sliceTangentVec4 (Φ₀ b) 2 (embP p)) (sliceTangentVec4 (Φ₀ b) 2 (embP p)) :=
      (hpair_cont _ _ (hVj_cont_p 2) (hVj_cont_p 2)).eventually (Ioi_mem_nhds hg22_0)
    have hev2 : ∀ᶠ p in 𝓝 p₀,
        0 < slicePair4 (g_K b) (Φ₀ b) (embP p)
              (sliceTangentVec4 (Φ₀ b) 2 (embP p)) (sliceTangentVec4 (Φ₀ b) 2 (embP p)) *
            slicePair4 (g_K b) (Φ₀ b) (embP p)
              (sliceTangentVec4 (Φ₀ b) 3 (embP p)) (sliceTangentVec4 (Φ₀ b) 3 (embP p)) -
          (slicePair4 (g_K b) (Φ₀ b) (embP p)
            (sliceTangentVec4 (Φ₀ b) 2 (embP p)) (sliceTangentVec4 (Φ₀ b) 3 (embP p))) ^ 2 :=
      (((hpair_cont _ _ (hVj_cont_p 2) (hVj_cont_p 2)).mul
        (hpair_cont _ _ (hVj_cont_p 3) (hVj_cont_p 3))).sub
        ((hpair_cont _ _ (hVj_cont_p 2) (hVj_cont_p 3)).pow 2)).eventually (Ioi_mem_nhds hdet0_0)
    have hev3 : ∀ᶠ p in 𝓝 p₀,
        0 < slicePair4 (g_K b) (Φ₀ b) (embP p)
          (basisVec4 1) (sliceTangentVec4 (Φ₀ b) 1 (embP p)) :=
      (hpair_cont _ _ continuousAt_const (hVj_cont_p 1)).eventually (Ioi_mem_nhds hcr_0)
    have hev4 : ∀ᶠ p in 𝓝 p₀, 0 < orientFn p :=
      horient_cont.eventually (Ioi_mem_nhds horient_0)
    have hev5 : ∀ᶠ p in 𝓝 p₀, normDiffFn p < (1 / 8 : ℝ) :=
      hnorm_cont.eventually (Iio_mem_nhds hnorm_0)
    obtain ⟨r_b, hr_b_pos, hball⟩ :=
      Metric.eventually_nhds_iff_ball.mp (hev1.and (hev2.and (hev3.and (hev4.and hev5))))
    let r_xy := min r_b δ₀
    refine ⟨r_xy, lt_min hr_b_pos hδ₀_pos, min_le_right _ _, fun u hu_τ hu_xy => ?_⟩
    let pu : ℝ × ℝ × ℝ := (u 1 - v₁, u 2, u 3)
    have hpu_ball : pu ∈ Metric.ball p₀ r_b := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt
        (by simpa [pu, p₀, Real.dist_eq] using lt_of_lt_of_le hu_τ (min_le_left _ _))
        (lt_of_lt_of_le hu_xy (min_le_left _ _))
    have hproj_eq : projH4 (embP pu) = projH4 u := by
      ext i; fin_cases i <;> simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply, embP, pu]
    have hV_eq : ∀ j : Fin 4, sliceTangentVec4 (Φ₀ b) j (embP pu) = sliceTangentVec4 (Φ₀ b) j u := by
      intro j
      rw [← sliceTangentVec4_projH4 (Φ₀ b) j (embP pu), hproj_eq, sliceTangentVec4_projH4]
    have hsp_eq : ∀ A B : Vec4,
        slicePair4 (g_K b) (Φ₀ b) (embP pu) A B = slicePair4 (g_K b) (Φ₀ b) u A B := by
      intro A B
      rw [← slicePair4_projH4 (g_K b) (Φ₀ b) (embP pu) A B, hproj_eq, slicePair4_projH4]
    rcases hball pu hpu_ball with ⟨h1, h2, h3, h4, h5⟩
    simp only [hV_eq, hsp_eq, orientFn] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4, h5⟩
  -- Finite subcover over compact `K_disk = {XY | XY.1² + XY.2² ≤ 4}` across `Bool`:
  let K_disk : Set (ℝ × ℝ) := {XY | XY.1 ^ 2 + XY.2 ^ 2 ≤ 4}
  have hK_closed : IsClosed K_disk :=
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hK_bdd : Bornology.IsBounded K_disk := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
    refine ⟨3, fun XY hXY => ?_⟩
    have hXY' : XY.1 ^ 2 + XY.2 ^ 2 ≤ 4 := hXY
    rw [Metric.mem_closedBall, Prod.dist_eq]
    have h1 : |XY.1| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg XY.2, hXY'],
      by nlinarith [sq_nonneg XY.2, hXY']⟩
    have h2 : |XY.2| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg XY.1, hXY'],
      by nlinarith [sq_nonneg XY.1, hXY']⟩
    simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
    exact max_le (by linarith) (by linarith)
  have hK_comp : IsCompact K_disk := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  choose r_xy hr_xy_pos hr_xy_le hr_xy_spec using fun XY : {q : ℝ × ℝ // q ∈ K_disk} =>
    show ∃ r : ℝ, 0 < r ∧ r ≤ δ₀ ∧ ∀ (b : Bool) (u : Vec4),
        |u 1 - v₁| < r → dist (u 2, u 3) XY.1 < r →
          0 < slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 2 u) (sliceTangentVec4 (Φ₀ b) 2 u) ∧
          0 < slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 2 u) (sliceTangentVec4 (Φ₀ b) 2 u) *
                slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 3 u) (sliceTangentVec4 (Φ₀ b) 3 u) -
              (slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 2 u) (sliceTangentVec4 (Φ₀ b) 3 u)) ^ 2 ∧
          0 < slicePair4 (g_K b) (Φ₀ b) u (basisVec4 1) (sliceTangentVec4 (Φ₀ b) 1 u) ∧
          (let V₁ := sliceTangentVec4 (Φ₀ b) 1 u
           let V₂ := sliceTangentVec4 (Φ₀ b) 2 u
           let V₃ := sliceTangentVec4 (Φ₀ b) 3 u
           0 < V₁ 0 * (V₂ 2 * V₃ 3 - V₂ 3 * V₃ 2) -
               V₂ 0 * (V₁ 2 * V₃ 3 - V₁ 3 * V₃ 2) +
               V₃ 0 * (V₁ 2 * V₂ 3 - V₁ 3 * V₂ 2)) ∧
          ‖(blGeodSol b M₁ a₁ vK₁ r₁ (u 1 - v₁, u 2, u 3)).1 -
            (blInitGeodState b M₁ a₁ vK₁ r₁ (u 1 - v₁, u 2, u 3)).1‖ < (1 / 8 : ℝ) from by
      obtain ⟨rT, hrT_pos, hrT_le, hT⟩ := hAt_v1 true XY.1 XY.2
      obtain ⟨rF, hrF_pos, hrF_le, hF⟩ := hAt_v1 false XY.1 XY.2
      refine ⟨min rT rF, lt_min hrT_pos hrF_pos, le_trans (min_le_left _ _) hrT_le,
        fun b u hτ hxy => ?_⟩
      cases b
      · exact hF u (lt_of_lt_of_le hτ (min_le_right _ _)) (lt_of_lt_of_le hxy (min_le_right _ _))
      · exact hT u (lt_of_lt_of_le hτ (min_le_left _ _)) (lt_of_lt_of_le hxy (min_le_left _ _))
  let ball_sub : (ℝ × ℝ) → Set (ℝ × ℝ) := fun XY =>
    if h : XY ∈ K_disk then Metric.ball XY (r_xy ⟨XY, h⟩) else Set.univ
  obtain ⟨t_fin, ht_sub, hcover⟩ :=
    hK_comp.elim_nhds_subcover ball_sub fun XY hXY => by
      dsimp [ball_sub]; rw [dite_eq_left_of_eq_true (eq_true hXY)]; exact Metric.ball_mem_nhds XY (hr_xy_pos ⟨XY, hXY⟩)
  have ht_ne : t_fin.Nonempty := by
    have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ K_disk := by show (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 4; norm_num
    have hu := hcover h0_mem
    rw [Set.mem_iUnion₂] at hu
    rcases hu with ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  let r_on_fin : (ℝ × ℝ) → ℝ := fun XY => if h : XY ∈ K_disk then r_xy ⟨XY, h⟩ else δ₀
  let δ₁ : ℝ := t_fin.inf' ht_ne r_on_fin
  have hδ₁_pos : 0 < δ₁ := (Finset.lt_inf'_iff ht_ne).mpr fun XY hXY => by
    dsimp [r_on_fin]; rw [dite_eq_left_of_eq_true (eq_true (ht_sub XY hXY))]; exact hr_xy_pos _
  have hδ₁_le_δ₀ : δ₁ ≤ δ₀ := by
    rcases ht_ne with ⟨XY₀, hXY₀⟩
    refine le_trans (Finset.inf'_le r_on_fin hXY₀) ?_
    dsimp [r_on_fin]; rw [dite_eq_left_of_eq_true (eq_true (ht_sub XY₀ hXY₀))]; exact hr_xy_le _
  have h2δ₁ : 2 * δ₁ ≤ δ_ode := by linarith
  have hpos_all : ∀ (b : Bool), ∀ u ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁),
      0 < slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 2 u) (sliceTangentVec4 (Φ₀ b) 2 u) ∧
      0 < slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 2 u) (sliceTangentVec4 (Φ₀ b) 2 u) *
            slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 3 u) (sliceTangentVec4 (Φ₀ b) 3 u) -
          (slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 2 u) (sliceTangentVec4 (Φ₀ b) 3 u)) ^ 2 ∧
      0 < slicePair4 (g_K b) (Φ₀ b) u (basisVec4 1) (sliceTangentVec4 (Φ₀ b) 1 u) ∧
      (let V₁ := sliceTangentVec4 (Φ₀ b) 1 u
       let V₂ := sliceTangentVec4 (Φ₀ b) 2 u
       let V₃ := sliceTangentVec4 (Φ₀ b) 3 u
       0 < V₁ 0 * (V₂ 2 * V₃ 3 - V₂ 3 * V₃ 2) -
           V₂ 0 * (V₁ 2 * V₃ 3 - V₁ 3 * V₃ 2) +
           V₃ 0 * (V₁ 2 * V₂ 3 - V₁ 3 * V₂ 2)) ∧
      ‖(blGeodSol b M₁ a₁ vK₁ r₁ (u 1 - v₁, u 2, u 3)).1 -
        (blInitGeodState b M₁ a₁ vK₁ r₁ (u 1 - v₁, u 2, u 3)).1‖ < (1 / 8 : ℝ) := by
    intro b u hu
    have hXY_mem : (u 2, u 3) ∈ K_disk := le_of_lt hu.2
    have hcov := hcover hXY_mem
    rw [Set.mem_iUnion₂] at hcov
    rcases hcov with ⟨XY₀, hXY₀_t, hball_mem⟩
    have hXY₀_K : XY₀ ∈ K_disk := ht_sub XY₀ hXY₀_t
    dsimp [ball_sub] at hball_mem
    rw [dite_eq_left_of_eq_true (eq_true hXY₀_K)] at hball_mem
    have hδ₁_le : δ₁ ≤ r_xy ⟨XY₀, hXY₀_K⟩ := by
      have h1 := Finset.inf'_le r_on_fin hXY₀_t
      dsimp [r_on_fin] at h1; rwa [dite_eq_left_of_eq_true (eq_true hXY₀_K)] at h1
    have hτ : |u 1 - v₁| < r_xy ⟨XY₀, hXY₀_K⟩ :=
      lt_of_lt_of_le (abs_lt.mpr ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩) hδ₁_le
    exact hr_xy_spec ⟨XY₀, hXY₀_K⟩ b u hτ (Metric.mem_ball.mp hball_mem)
  refine ⟨δ₁, hδ₁_pos, fun b => ?_, fun b w hw => ?_, fun w hw => ?_, fun b w hw hw1 => ?_⟩
  · have hvac := satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 b M₁ a₁
    have hmem_ode : ∀ u ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁),
        |u 1 - v₁| < δ_ode ∧ (u 2) ^ 2 + (u 3) ^ 2 ≤ 4 := fun u hu =>
      ⟨by rw [abs_lt]; constructor <;> linarith [hu.1.1, hu.1.2], le_of_lt hu.2⟩
    have hgauss := blSlicePhi0_gauss_null b hM₁ hr_pos a₁ v₁ vK₁ hδ₁_pos h2δ₁ (hspec b)
    have hacc := (blSlicePhi0_tangent1_and_covAccel b M₁ a₁ v₁ vK₁ r₁ hδ₁_pos h2δ₁ (hspec b)).2
    exact
      { v₀_mem := ⟨by linarith, by linarith⟩
        isOpen_UK := isOpen_kerrPositiveRadiusDomain4
        convex_UK := convex_kerrPositiveRadiusDomain4
        gK_cd := fun s α β => (hvac.smooth α β).of_le (by simp)
        gK_symm := fun z hz => (hvac.lorentzian z hz).isSymm
        gK_det := fun z hz => ne_of_lt (hvac.lorentzian z hz).det_neg
        gK_ric := fun z hz μ ν => hvac.ricci_zero z hz μ ν
        Φ₀_proj := blSlicePhi0_projH4 b M₁ a₁ v₁ vK₁ r₁
        Φ₀_cd := fun s u hu =>
          (((contDiffAt_blSlicePhi0_and_Vel b M₁ a₁ v₁ vK₁ r₁
            (hspec b _ (hmem_ode u hu).1 (hmem_ode u hu).2).1).1).of_le (by simp)).contDiffWithinAt
        Φ₀_maps := fun u hu => (hspec b _ (hmem_ode u hu).1 (hmem_ode u hu).2).2.1 sOne01
        null_11 := fun u hu => (hgauss u hu).1
        null_12 := fun u hu => (hgauss u hu).2.1
        null_13 := fun u hu => (hgauss u hu).2.2
        g22_pos := fun u hu => (hpos_all b u hu).1
        det0_pos := fun u hu => (hpos_all b u hu).2.1
        cr_pos := fun u hu => (hpos_all b u hu).2.2.1
        orient_pos := fun u hu => (hpos_all b u hu).2.2.2.1
        covAccel := fun p hp hp0 => hacc p hp hp0 }
  · exact blSlicePhi0_halfTurn b M₁ a₁ v₁ vK₁ r₁ (hspec b)
      (by rw [abs_lt]; constructor <;> linarith [hw.1.1, hw.1.2]) (le_of_lt hw.2)
  · have hcurve_ne : ∀ s : UnitInterval01,
        let γ := (blGeodSol true M₁ a₁ vK₁ r₁ (w 1 - v₁, w 2, w 3)).1
        (γ 2 s) ^ 2 + (γ 3 s) ^ 2 ≠ 0 := by
      intro s
      let γ := (blGeodSol true M₁ a₁ vK₁ r₁ (w 1 - v₁, w 2, w 3)).1
      let init := (blInitGeodState true M₁ a₁ vK₁ r₁ (w 1 - v₁, w 2, w 3)).1
      have hnbd : ‖γ - init‖ < (1 / 8 : ℝ) := (hpos_all true w hw.1).2.2.2.2
      have hd2 : |γ 2 s - w 2| < (1 / 8 : ℝ) := by
        have h1 : |γ 2 s - init 2 s| ≤ ‖γ 2 - init 2‖ := by
          simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (γ 2 - init 2) s
        have h2 : ‖γ 2 - init 2‖ ≤ ‖γ - init‖ := norm_le_pi_norm (γ - init) 2
        have hi : init 2 s = w 2 := rfl
        rw [hi] at h1; linarith
      have hd3 : |γ 3 s - w 3| < (1 / 8 : ℝ) := by
        have h1 : |γ 3 s - init 3 s| ≤ ‖γ 3 - init 3‖ := by
          simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (γ 3 - init 3) s
        have h2 : ‖γ 3 - init 3‖ ≤ ‖γ - init‖ := norm_le_pi_norm (γ - init) 3
        have hi : init 3 s = w 3 := rfl
        rw [hi] at h1; linarith
      have hmax : (1 / 3 : ℝ) < |w 2| ∨ (1 / 3 : ℝ) < |w 3| := by
        by_contra! hle
        have hsq2 : (w 2) ^ 2 ≤ (1 / 9 : ℝ) := by
          rw [← sq_abs]; nlinarith [abs_nonneg (w 2), hle.1]
        have hsq3 : (w 3) ^ 2 ≤ (1 / 9 : ℝ) := by
          rw [← sq_abs]; nlinarith [abs_nonneg (w 3), hle.2]
        linarith [hw.2]
      rcases hmax with h2 | h3
      · have hg2 : (0 : ℝ) < |γ 2 s| := by
          have htri : |w 2| - |γ 2 s| ≤ |γ 2 s - w 2| := by
            simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (w 2) (γ 2 s)
          linarith
        exact ne_of_gt (by nlinarith [sq_pos_of_pos hg2, sq_nonneg (γ 3 s), sq_abs (γ 2 s)])
      · have hg3 : (0 : ℝ) < |γ 3 s| := by
          have htri : |w 3| - |γ 3 s| ≤ |γ 3 s - w 3| := by
            simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (w 3) (γ 3 s)
          linarith
        exact ne_of_gt (by nlinarith [sq_pos_of_pos hg3, sq_nonneg (γ 2 s), sq_abs (γ 3 s)])
    refine ⟨hcurve_ne sOne01, ?_⟩
    exact blSlicePhi0_stereoTransition M₁ a₁ v₁ vK₁ r₁ (hspec true)
      (by rw [abs_lt]; constructor <;> linarith [hw.1.1.1, hw.1.1.2]) hw.2 hw.1.2 hcurve_ne
  · obtain ⟨hΦ_v1, hV_v1⟩ := blSlicePhi0_at_v1 b hM₁ hr_pos a₁ v₁ vK₁
    exact ⟨hΦ_v1 w hw1, (hV_v1 hδ₁_pos h2δ₁ (hspec b) w hw hw1).1⟩

/-- **Complete Initial-End Collar Specification (`boyerLindquistCollarEnd_spec`)**:
For any exterior Kerr, Schwarzschild, or flat Minkowski Boyer–Lindquist sphere `(M₁, a₁, r₁)`
(`0 ≤ M₁`, `|a₁| ≤ M₁`, `r₁ > r_+(M₁, a₁)`, explicitly including flat 4D Minkowski `M₁ = a₁ = 0`),
given the slice data from `exists_boyerLindquistOutgoingSliceData4` on `(v₁ - δ₁, v₁ + δ₁)` and any
collar half-width `0 < δ ≤ δ₁`, the unified cubic collar builder produces two-chart `C^{k+4}`
diffeomorphisms `Φ₁ : Bool → Vec4 → Vec4` and double-null jets `J₁ : Bool → DoubleNullJetData4`
satisfying:
* `halfTurnPolar4` (`R_π`) and `stereoTransition4` North-South compatibility,
* `MapsStartToBoyerLindquistSphere4 v₁ vK₁ r₁ Φ₁` (`Φ₁(0, v₁, X, Y) = (vK₁, r₁, X, Y)` and
  `∂_v r = blOutgoingRdot > 0`), and
* `MatchesMetricTwoJetAlong4 k v₁ δ` (`j ≤ 2` Fréchet derivatives in all 4 spacetime directions)
  against `(M₁, a₁)`-Kerr for any vacuum double-null bridge jet `J_bridge` matching `J₁`'s Stage-0
  data on `|v - v₁| < δ` and 9-field initial data at `v = v₁`. -/
theorem boyerLindquistCollarEnd_spec {k : ℕ} (hk : 3 ≤ k)
    {v_lo' v_hi' v₁ vK₁ r₁ δ₁ δ M₁ a₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (ha₁ : |a₁| ≤ M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁ < r₁)
    (hδ : 0 < δ) (hδ_le : δ ≤ δ₁)
    (hlo' : v_lo' ≤ v₁ - δ) (hhi' : v₁ + δ ≤ v_hi')
    (hS : ∀ b : Bool,
      OutgoingNullSliceData4 (v₁ - δ₁) (v₁ + δ₁) v₁ 0
        kerrPositiveRadiusDomain4
        (kerrIngoingPolarMetric4 b M₁ a₁)
        (blSlicePhi0 b M₁ a₁ v₁ vK₁ r₁))
    (hΦ₀_ht : ∀ (b : Bool), ∀ w ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁),
      halfTurnPolar4 (blSlicePhi0 b M₁ a₁ v₁ vK₁ r₁ w) =
        blSlicePhi0 b M₁ a₁ v₁ vK₁ r₁ (halfTurnPolar4 w))
    (hΦ₀_st : ∀ w ∈ annulusCylH4 (v₁ - δ₁) (v₁ + δ₁) (1 / 4 : ℝ),
      (blSlicePhi0 true M₁ a₁ v₁ vK₁ r₁ w 2) ^ 2 +
        (blSlicePhi0 true M₁ a₁ v₁ vK₁ r₁ w 3) ^ 2 ≠ 0 ∧
      stereoTransition4 (blSlicePhi0 true M₁ a₁ v₁ vK₁ r₁ w) =
        blSlicePhi0 false M₁ a₁ v₁ vK₁ r₁ (stereoTransition4 w))
    (hΦ₀_v1 : ∀ (b : Bool), ∀ w ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁), w 1 = v₁ →
      blSlicePhi0 b M₁ a₁ v₁ vK₁ r₁ w = mkVec4 vK₁ r₁ (w 2) (w 3) ∧
      sliceTangentVec4 (blSlicePhi0 b M₁ a₁ v₁ vK₁ r₁) 1 w =
        blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3))
    {w1_init w2_init : Bool → Vec4 → ℝ}
    (hw1 : ∀ b : Bool,
      ContDiffOn ℝ (((k + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) (w1_init b) (cylH4 (v₁ - δ₁) (v₁ + δ₁)))
    (hw2 : ∀ b : Bool,
      ContDiffOn ℝ (((k + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (w2_init b) (cylH4 (v₁ - δ₁) (v₁ + δ₁)))
    (hw1_ht : ∀ (b : Bool), ∀ w ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁), w 0 = 0 → w 1 = v₁ →
      w1_init b (halfTurnPolar4 w) = w1_init b w)
    (hw2_ht : ∀ (b : Bool), ∀ w ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁), w 0 = 0 → w 1 = v₁ →
      w2_init b (halfTurnPolar4 w) = w2_init b w)
    (hw1_st : ∀ w ∈ annulusCylH4 (v₁ - δ₁) (v₁ + δ₁) (1 / 4 : ℝ), w 0 = 0 → w 1 = v₁ →
      w1_init true w = w1_init false (stereoTransition4 w))
    (hw2_st : ∀ w ∈ annulusCylH4 (v₁ - δ₁) (v₁ + δ₁) (1 / 4 : ℝ), w 0 = 0 → w 1 = v₁ →
      w2_init true w = w2_init false (stereoTransition4 w)) :
    let Φ₁ := fun b => doubleNullCubicCollarPhi4 (hS b) (hw1 b) (w2_init b)
    let J₁ := fun b => doubleNullCubicCollarJet4 (hS b) (hw1 b) (w2_init b)
    (∀ b : Bool,
      ContDiffOn ℝ (((k + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (Φ₁ b) (cylH4 (v₁ - δ₁) (v₁ + δ₁)) ∧
      JetDataContDiffOn4 (k + 4) (v₁ - δ₁) (v₁ + δ₁) (J₁ b) ∧
      JetDataProjInvOn4 (cylH4 (v₁ - δ₁) (v₁ + δ₁)) (J₁ b)) ∧
    (∀ b : Bool,
      (∀ w ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁),
        (J₁ b).Ω₀ (halfTurnPolar4 w) = (J₁ b).Ω₀ w ∧
        (J₁ b).g22 (halfTurnPolar4 w) = (J₁ b).g22 w ∧
        (J₁ b).g23 (halfTurnPolar4 w) = (J₁ b).g23 w ∧
        (J₁ b).g33 (halfTurnPolar4 w) = (J₁ b).g33 w) ∧
      (∀ w ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁), w 0 = 0 → w 1 = v₁ →
        -(J₁ b).b12 (halfTurnPolar4 w) = (J₁ b).b12 w ∧
        -(J₁ b).b13 (halfTurnPolar4 w) = (J₁ b).b13 w ∧
        (J₁ b).k22 (halfTurnPolar4 w) = (J₁ b).k22 w ∧
        (J₁ b).k23 (halfTurnPolar4 w) = (J₁ b).k23 w ∧
        (J₁ b).k33 (halfTurnPolar4 w) = (J₁ b).k33 w ∧
        (J₁ b).w1 (halfTurnPolar4 w) = (J₁ b).w1 w ∧
        (J₁ b).h22 (halfTurnPolar4 w) = (J₁ b).h22 w ∧
        (J₁ b).h23 (halfTurnPolar4 w) = (J₁ b).h23 w ∧
        (J₁ b).w2 (halfTurnPolar4 w) = (J₁ b).w2 w)) ∧
    (let J' := stereoPullbackJetData4 (J₁ false);
      (∀ w ∈ annulusCylH4 (v₁ - δ₁) (v₁ + δ₁) (1 / 4 : ℝ),
        (J₁ true).Ω₀ w = J'.Ω₀ w ∧ (J₁ true).g22 w = J'.g22 w ∧
        (J₁ true).g23 w = J'.g23 w ∧ (J₁ true).g33 w = J'.g33 w) ∧
      (∀ w ∈ annulusCylH4 (v₁ - δ₁) (v₁ + δ₁) (1 / 4 : ℝ), w 0 = 0 → w 1 = v₁ →
        (J₁ true).b12 w = J'.b12 w ∧ (J₁ true).b13 w = J'.b13 w ∧
        (J₁ true).k22 w = J'.k22 w ∧ (J₁ true).k23 w = J'.k23 w ∧
        (J₁ true).k33 w = J'.k33 w ∧
        (J₁ true).w1 w = J'.w1 w ∧
        (J₁ true).h22 w = J'.h22 w ∧ (J₁ true).h23 w = J'.h23 w ∧
        (J₁ true).w2 w = J'.w2 w)) ∧
    MapsStartToBoyerLindquistSphere4 v₁ vK₁ r₁ Φ₁ ∧
    (∀ {J_bridge : Bool → DoubleNullJetData4},
      (∀ b : Bool, JetDataContDiffOn4 3 v_lo' v_hi' (J_bridge b)) →
      (∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', 0 < (J_bridge b).Ω₀ w) →
      (∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', 0 < (J_bridge b).g22 w) →
      (∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi',
        0 < (J_bridge b).g22 w * (J_bridge b).g33 w - ((J_bridge b).g23 w) ^ 2) →
      (∀ b : Bool, JetDataProjInvOn4 (cylH4 v_lo' v_hi') (J_bridge b)) →
      (∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', w 0 = 0 →
        ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 (J_bridge b)) w μ ν = 0) →
      (∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', w 0 = 0 →
        pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 (J_bridge b)) u 2 2) w = 0 ∧
        pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 (J_bridge b)) u 2 3) w = 0 ∧
        pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 (J_bridge b)) u 0 1) w = 0) →
      (∀ (b : Bool), ∀ w ∈ cylH4 (v₁ - δ) (v₁ + δ),
        (J_bridge b).Ω₀ w = (J₁ b).Ω₀ w ∧ (J_bridge b).g22 w = (J₁ b).g22 w ∧
        (J_bridge b).g23 w = (J₁ b).g23 w ∧ (J_bridge b).g33 w = (J₁ b).g33 w) →
      (∀ (b : Bool), ∀ w ∈ cylH4 (v₁ - δ) (v₁ + δ), w 0 = 0 → w 1 = v₁ →
        (J_bridge b).b12 w = (J₁ b).b12 w ∧ (J_bridge b).b13 w = (J₁ b).b13 w ∧
        (J_bridge b).k22 w = (J₁ b).k22 w ∧ (J_bridge b).k23 w = (J₁ b).k23 w ∧
        (J_bridge b).k33 w = (J₁ b).k33 w ∧
        (J_bridge b).w1 w = (J₁ b).w1 w ∧
        (J_bridge b).h22 w = (J₁ b).h22 w ∧ (J_bridge b).h23 w = (J₁ b).h23 w ∧
        (J_bridge b).w2 w = (J₁ b).w2 w) →
      MatchesMetricTwoJetAlong4 k v₁ δ
        (fun b => jetDoubleNullMetric4 (J_bridge b))
        (fun b => kerrIngoingPolarMetric4 b M₁ a₁)
        (fun b => jetDoubleNullDomain4 v_lo' v_hi' (J_bridge b))
        (fun _ => kerrPositiveRadiusDomain4)
        Φ₁) := by
  intro Φ₁ J₁
  let U_T_tgt : Set Vec4 := {y ∈ kerrPositiveRadiusDomain4 | (y 2) ^ 2 + (y 3) ^ 2 ≠ 0}
  have hUT_tgt_open : IsOpen U_T_tgt :=
    isOpen_kerrPositiveRadiusDomain4.inter
      (isOpen_ne_fun (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2))
        continuous_const)
  have hlo : v₁ - δ₁ ≤ v₁ - δ := by linarith
  have hhi : v₁ + δ ≤ v₁ + δ₁ := by linarith
  refine ⟨fun b => contDiffOn_doubleNullCubicCollar4 (hS b) (hw1 b) (hw2 b),
    fun b => doubleNullCubicCollarJet4_halfTurn_compat (hS b)
      (fun y hy => by have hy1 : 0 < y 1 := hy; show 0 < (halfTurnPolar4 y) 1; simpa [halfTurnPolar4] using hy1)
      (fun y _ => pullback_halfTurnPolar4_kerrIngoingPolarMetric4 b M₁ a₁ y)
      (hΦ₀_ht b)
      (hw1 b) (hw2 b) (hw1_ht b) (hw2_ht b),
    doubleNullCubicCollarJet4_stereoTransition_compat hS
      hUT_tgt_open (fun _ hy => hy.2)
      (fun y hy => by have hy1 : 0 < y 1 := hy.1; show 0 < (stereoTransition4 y) 1; simpa [stereoTransition4] using hy1)
      (fun w hw => ⟨(hS true).Φ₀_maps hw.1, (hΦ₀_st w hw).1⟩)
      (fun y hy => pullback_stereoTransition4_kerrIngoingPolarMetric4 M₁ a₁ hy.2)
      (fun w hw => (hΦ₀_st w hw).2)
      hw1 hw2 hw1_st hw2_st,
    ?_,
    fun hJb3 hΩb hg22b hdetb hprojb hRicb hdRicb hst0 hini =>
      matchesMetricTwoJetAlong4_of_doubleNullCubicCollar hk hδ hlo hhi hlo' hhi' hS
        (fun z _ hzv hz14 hz4 => by
          have habs := abs_lt.mp hzv
          have hz_ann : z ∈ annulusCylH4 (v₁ - δ₁) (v₁ + δ₁) (1 / 4 : ℝ) :=
            ⟨⟨⟨by linarith, by linarith⟩, hz4⟩, hz14⟩
          exact (hΦ₀_st z hz_ann).2.symm)
        hw1 hw2 hJb3 hΩb hg22b hdetb hprojb hRicb hdRicb hst0 hini⟩
  -- Verify `MapsStartToBoyerLindquistSphere4 v₁ vK₁ r₁ Φ₁`:
  intro b X Y hXY
  let z := mkVec4 0 v₁ X Y
  have hδ₁_pos : 0 < δ₁ := lt_of_lt_of_le hδ hδ_le
  have hz_cyl : z ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁) :=
    ⟨⟨by show v₁ - δ₁ < v₁; linarith, by show v₁ < v₁ + δ₁; linarith⟩, by simpa [z] using hXY⟩
  have hz0 : z 0 = 0 := by simp [z]
  have hz1 : z 1 = v₁ := by simp [z]
  have hosc := doubleNullCubicCollar_osculation_at (hS b) (hw1 b) (hw2 b) hz_cyl hz0
  obtain ⟨hΦ0_z, hV1_z⟩ := hΦ₀_v1 b z hz_cyl hz1
  dsimp only at hosc
  refine ⟨?_, ?_⟩
  · show Φ₁ b z = mkVec4 vK₁ r₁ X Y
    dsimp [Φ₁]
    rw [hosc.1, hΦ0_z]; simp [z]
  · show 0 < jacobianMat4 (Φ₁ b) z 1 1
    dsimp [jacobianMat4, Φ₁]
    rw [hosc.2.2.1 1 (by decide) 1]
    have hV1_1 := congr_arg (fun v : Vec4 => v 1) hV1_z
    dsimp at hV1_1
    rw [hV1_1]
    simpa [blOutgoingNullVec4, z] using blOutgoingRdot_pos b hM₁ ha₁ hr₁ X Y

end TruthMines.SubextremalKerrHorizonGluing
