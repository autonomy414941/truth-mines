module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.Core.Geometry.RadoBallCovering
public import TruthMines.Results.RadoLatticeCovering.OrthogonalHaar
public import TruthMines.Results.RadoLatticeCovering.Statement

/-!
# General-Dimension Ball-Cone Bound and Closed-Form Voronoi Shell Integral

This module develops the zero-trigonometry analytic core of the general-dimension shrunken-lattice
engine in ambient dimension `n = d + 1 ≥ 2` (`[NeZero d]`):

1. `splitFirstRestFun`: the volume-preserving splitting `ℝ^{d+1} → ℝ × ℝ^d` built from
   `PiLp.volume_preserving_ofLp`, `volume_preserving_piFinSuccAbove`, and
   `PiLp.volume_preserving_toLp`.
2. `volume_ball_cone_le`: an elementary Fubini upper bound on the volume of the spherical cone
   `{q ∈ B^{d+1} \ {0} | c * ‖q‖ ≤ q 0}` for `c ∈ (0, 1]`, expressed purely in terms of
   `volume B^d` and rational powers of `1 - c`.
3. `orthHaar_collision_le`: combining `orthHaar_cap_mul_volume_ball_eq_cone` with
   `volume_ball_cone_le` and `1 - c(r) ≤ K_s * (r - (s - 3))` (`K_s = 3 / (s * (s - 3))`), bounds
   the `O(d + 1)` Haar probability of a lattice collision `‖a + orthApply g w‖ ≤ 3` by the explicit
   increasing radial majorant `coneCapBound d s ‖a‖`.
4. `sum_lintegral_voronoi_coneCap_le`: applies 1D Tonelli on `(s - 3, 1]` together with the
   general-dimension Voronoi outer-shell bound (`VoronoiShell.volume_outerShell_le`) and
   `1 - r^(d + 1) ≤ (d + 1) * (1 - r)` to obtain the closed-form penalty `closedShellPenalty d s`
   of order `O((4 - s)^((d + 2) / 2))`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace TruthMines.Results.RadoLatticeCovering

open MeasureTheory Set Finset
open TruthMines.Core.Geometry.RadoCovering
  (unionClosedBalls unionOpenBalls voronoiCell mem_voronoiCell_iff dist_le_of_mem_voronoiCell
    measurableSet_voronoiCell pairwise_disjoint_voronoiCell volume_outerShell_le)

/-! ## Unit-ball volumes and elementary scaling -/

theorem volume_closedBall_one_pos (m : ℕ) :
    0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  refine lt_of_lt_of_le ?_ (measure_mono Metric.ball_subset_closedBall)
  exact Metric.measure_ball_pos volume 0 zero_lt_one

theorem volume_closedBall_one_ne_top (m : ℕ) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) ≠ ⊤ :=
  measure_closedBall_lt_top.ne

theorem unitBallVol_pos (m : ℕ) : 0 < unitBallVol m :=
  ENNReal.toReal_pos (volume_closedBall_one_pos m).ne' (volume_closedBall_one_ne_top m)

theorem ofReal_unitBallVol (m : ℕ) :
    ENNReal.ofReal (unitBallVol m) =
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :=
  ENNReal.ofReal_toReal (volume_closedBall_one_ne_top m)

theorem volume_closedBall_eq_pow_mul_one (m : ℕ) [NeZero m] {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r) =
      ENNReal.ofReal (r ^ m) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩⟩
  rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall]
  simp [Fintype.card_fin, ENNReal.ofReal_pow hr]

theorem volume_closedBall_prev_eq_ratio_mul (d : ℕ) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) =
      ENNReal.ofReal (unitBallVol d / unitBallVol (d + 1)) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  have hpos : 0 < unitBallVol (d + 1) := unitBallVol_pos (d + 1)
  have hpos_d : 0 ≤ unitBallVol d := (unitBallVol_pos d).le
  rw [← ofReal_unitBallVol d, ← ofReal_unitBallVol (d + 1),
    ← ENNReal.ofReal_mul (div_nonneg hpos_d hpos.le), div_mul_cancel₀ _ hpos.ne']

/-! ## Volume-preserving splitting `ℝ^{d+1} → ℝ × ℝ^d` and ball-cone bound -/

/-- Coordinate splitting `q ↦ (q 0, tail q)` from `ℝ^{d+1}` to `ℝ × ℝ^d`. -/
def splitFirstRestFun (d : ℕ) (q : EuclideanSpace ℝ (Fin (d + 1))) :
    ℝ × EuclideanSpace ℝ (Fin d) :=
  (q.ofLp 0, WithLp.toLp 2 (Fin.removeNth 0 q.ofLp))

theorem volume_preserving_splitFirstRest (d : ℕ) :
    MeasurePreserving (splitFirstRestFun d) volume (volume.prod volume) := by
  have h1 : MeasurePreserving (@WithLp.ofLp 2 (Fin (d + 1) → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin (d + 1))
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0)
      volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have h3 : MeasurePreserving (Prod.map id (@WithLp.toLp 2 (Fin d → ℝ)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin d))
  have hcomp := h3.comp (h2.comp h1)
  have hfun : (Prod.map id (@WithLp.toLp 2 (Fin d → ℝ))) ∘
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0) ∘
        (@WithLp.ofLp 2 (Fin (d + 1) → ℝ))) = splitFirstRestFun d := by
    funext q
    rfl
  simpa only [hfun] using hcomp

theorem norm_sq_splitFirstRest (d : ℕ) (q : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖q‖ ^ 2 = (splitFirstRestFun d q).1 ^ 2 + ‖(splitFirstRestFun d q).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [splitFirstRestFun, Real.norm_eq_abs, sq_abs]
  congr 1

/-- Elementary Fubini upper bound on the volume of the `B^{d+1}` spherical cone
`{q ∈ B^{d+1} \ {0} | c * ‖q‖ ≤ q 0}` for `c ∈ (0, 1]`. -/
theorem volume_ball_cone_le {d : ℕ} [NeZero d] {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    volume {q : EuclideanSpace ℝ (Fin (d + 1)) |
        q ∈ Metric.closedBall 0 1 ∧ q ≠ 0 ∧ c * ‖q‖ ≤ q.ofLp 0} ≤
      ENNReal.ofReal
        ((2 * (1 - c)) ^ ((d : ℝ) / 2) / ((d : ℝ) + 1) +
          (2 / ((d : ℝ) + 2)) * (2 : ℝ) ^ ((d : ℝ) / 2) * (1 - c) ^ (((d : ℝ) + 2) / 2)) *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  let R : ℝ → ℝ := fun x => min (√(1 - x ^ 2)) ((√(1 - c ^ 2) / c) * x)
  let coneProd : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    {p | p.1 ∈ Set.Ioc 0 1 ∧ ‖p.2‖ ≤ R p.1}
  have hR_cont : Continuous R := by
    unfold R
    fun_prop
  have hconeProd_meas : MeasurableSet coneProd := by
    have h1 : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin d) | p.1 ∈ Set.Ioc 0 1} :=
      measurableSet_Ioc.preimage measurable_fst
    have h2 : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin d) | ‖p.2‖ ≤ R p.1} :=
      (isClosed_le (continuous_norm.comp continuous_snd) (hR_cont.comp continuous_fst)).measurableSet
    exact h1.inter h2
  have hsub : {q : EuclideanSpace ℝ (Fin (d + 1)) |
        q ∈ Metric.closedBall 0 1 ∧ q ≠ 0 ∧ c * ‖q‖ ≤ q.ofLp 0} ⊆
      splitFirstRestFun d ⁻¹' coneProd := by
    intro q hq
    rcases hq with ⟨hqB, hqne, hcone⟩
    have hq1 : ‖q‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hqB
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hqne
    have hnsq := norm_sq_splitFirstRest d q
    set x : ℝ := (splitFirstRestFun d q).1
    set y : EuclideanSpace ℝ (Fin d) := (splitFirstRestFun d q).2
    have hx_eq : x = q.ofLp 0 := rfl
    have hx_pos : 0 < x := by
      have : 0 < c * ‖q‖ := mul_pos hc0 hq_pos
      linarith
    have hq_sq1 : ‖q‖ ^ 2 ≤ 1 := by nlinarith
    have hx1 : x ≤ 1 := by
      have hsq : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖y‖]
      nlinarith
    have hy1 : ‖y‖ ≤ √(1 - x ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith
    have hy2 : ‖y‖ ≤ (√(1 - c ^ 2) / c) * x := by
      have h1mc2 : 0 ≤ 1 - c ^ 2 := by nlinarith
      have hsq_cone : c ^ 2 * ‖q‖ ^ 2 ≤ x ^ 2 := by
        have h0 : 0 ≤ c * ‖q‖ := by positivity
        nlinarith
      have hcy : c ^ 2 * ‖y‖ ^ 2 ≤ (1 - c ^ 2) * x ^ 2 := by nlinarith
      have hrhs_nn : 0 ≤ (√(1 - c ^ 2) / c) * x := by positivity
      have hrhs_sq : ((√(1 - c ^ 2) / c) * x) ^ 2 = (1 - c ^ 2) / c ^ 2 * x ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt h1mc2]
      have hy_sq : ‖y‖ ^ 2 ≤ ((√(1 - c ^ 2) / c) * x) ^ 2 := by
        rw [hrhs_sq, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hc0)]
        linarith
      nlinarith [norm_nonneg y]
    exact ⟨⟨hx_pos, hx1⟩, le_min hy1 hy2⟩
  -- Pull back along `splitFirstRestFun` and evaluate via Tonelli.
  have hvol_pull :
      volume {q : EuclideanSpace ℝ (Fin (d + 1)) |
          q ∈ Metric.closedBall 0 1 ∧ q ≠ 0 ∧ c * ‖q‖ ≤ q.ofLp 0} ≤
        volume coneProd := by
    calc
      volume {q : EuclideanSpace ℝ (Fin (d + 1)) |
          q ∈ Metric.closedBall 0 1 ∧ q ≠ 0 ∧ c * ‖q‖ ≤ q.ofLp 0}
          ≤ volume (splitFirstRestFun d ⁻¹' coneProd) := measure_mono hsub
      _ = volume coneProd :=
          (volume_preserving_splitFirstRest d).measure_preimage hconeProd_meas.nullMeasurableSet
  have hvol_prod : volume coneProd =
      (∫⁻ x in Set.Ioc 0 1, ENNReal.ofReal ((R x) ^ d)) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    have hprod_eq : volume coneProd =
        ∫⁻ p : ℝ × EuclideanSpace ℝ (Fin d), coneProd.indicator (fun _ => (1 : ENNReal)) p := by
      rw [lintegral_indicator hconeProd_meas, lintegral_one, Measure.restrict_apply_univ]
    rw [hprod_eq]
    change ∫⁻ p, coneProd.indicator (fun _ => (1 : ENNReal)) p ∂(volume.prod volume) = _
    rw [lintegral_prod _ (measurable_const.indicator hconeProd_meas).aemeasurable]
    have hinner : ∀ x : ℝ,
        (∫⁻ y : EuclideanSpace ℝ (Fin d),
          coneProd.indicator (fun _ => (1 : ENNReal)) (x, y)) =
        (Set.Ioc 0 1).indicator
          (fun x => ENNReal.ofReal ((R x) ^ d) *
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) x := by
      intro x
      by_cases hx : x ∈ Set.Ioc 0 1
      · have hRx_nn : 0 ≤ R x :=
          le_min (Real.sqrt_nonneg _) (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hc0.le) hx.1.le)
        have hind : (fun y : EuclideanSpace ℝ (Fin d) =>
              coneProd.indicator (fun _ => (1 : ENNReal)) (x, y)) =
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R x)).indicator
              (fun _ => (1 : ENNReal)) := by
          funext y
          by_cases hy : ‖y‖ ≤ R x <;>
            simp [coneProd, Set.indicator, hx.1, hx.2, Metric.mem_closedBall, dist_zero_right, hy]
        rw [hind, lintegral_indicator measurableSet_closedBall, lintegral_one,
          Measure.restrict_apply_univ, volume_closedBall_eq_pow_mul_one d hRx_nn,
          Set.indicator_of_mem hx]
      · have hzero : ∀ y : EuclideanSpace ℝ (Fin d),
            coneProd.indicator (fun _ => (1 : ENNReal)) (x, y) = 0 := by
          intro y
          apply Set.indicator_of_notMem
          rintro ⟨h, _⟩
          exact hx h
        simp_rw [hzero]
        rw [lintegral_zero, Set.indicator_of_notMem hx]
    simp_rw [hinner]
    rw [lintegral_indicator measurableSet_Ioc,
      lintegral_mul_const' _ _ (volume_closedBall_one_ne_top d)]
  -- Split `Set.Ioc 0 1 = Set.Ioc 0 c ∪ Set.Ioc c 1` and bound each 1D integral explicitly.
  have hunion : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 c ∪ Set.Ioc c 1 :=
    (Set.Ioc_union_Ioc_eq_Ioc hc0.le hc1).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) c) (Set.Ioc c 1) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hsplit : (∫⁻ x in Set.Ioc 0 1, ENNReal.ofReal ((R x) ^ d)) =
      (∫⁻ x in Set.Ioc 0 c, ENNReal.ofReal ((R x) ^ d)) +
        (∫⁻ x in Set.Ioc c 1, ENNReal.ofReal ((R x) ^ d)) := by
    rw [hunion, lintegral_union measurableSet_Ioc hdisj]
  -- Part 1: integral on `(0, c]`.
  have hpart1 : (∫⁻ x in Set.Ioc 0 c, ENNReal.ofReal ((R x) ^ d)) ≤
      ENNReal.ofReal ((2 * (1 - c)) ^ ((d : ℝ) / 2) / ((d : ℝ) + 1)) := by
    let α : ℝ := (√(1 - c ^ 2) / c) ^ d
    have hα_nn : 0 ≤ α := by positivity
    have hmono : ∀ x ∈ Set.Ioc 0 c,
        ENNReal.ofReal ((R x) ^ d) ≤ ENNReal.ofReal (α * x ^ d) := by
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      have hRx_nn : 0 ≤ R x :=
        le_min (Real.sqrt_nonneg _) (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hc0.le) hx.1.le)
      have hle : R x ≤ (√(1 - c ^ 2) / c) * x := min_le_right _ _
      calc
        (R x) ^ d ≤ ((√(1 - c ^ 2) / c) * x) ^ d := pow_le_pow_left₀ hRx_nn hle d
        _ = α * x ^ d := by rw [mul_pow]
    have hint1 : (∫⁻ x in Set.Ioc 0 c, ENNReal.ofReal ((R x) ^ d)) ≤
        ∫⁻ x in Set.Ioc 0 c, ENNReal.ofReal (α * x ^ d) :=
      setLIntegral_mono_ae' measurableSet_Ioc (Filter.Eventually.of_forall hmono)
    have hint_eq : (∫⁻ x in Set.Ioc 0 c, ENNReal.ofReal (α * x ^ d)) =
        ENNReal.ofReal (∫ x in (0 : ℝ)..c, α * x ^ d) := by
      have hcont : Continuous (fun x : ℝ => α * x ^ d) := by fun_prop
      have hintg : IntegrableOn (fun x : ℝ => α * x ^ d) (Set.Ioc 0 c) volume :=
        hcont.integrableOn_Ioc
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 c)] (fun x : ℝ => α * x ^ d) := by
        refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
        exact mul_nonneg hα_nn (pow_nonneg hx.1.le d)
      rw [← ofReal_integral_eq_lintegral_ofReal hintg hnn, intervalIntegral.integral_of_le hc0.le]
    have heval : (∫ x in (0 : ℝ)..c, α * x ^ d) =
        (√(1 - c ^ 2)) ^ d * c / ((d : ℝ) + 1) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      have hcne : c ^ d ≠ 0 := pow_ne_zero d hc0.ne'
      have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [α]
      rw [div_pow, zero_pow (Nat.succ_ne_zero d), sub_zero, pow_succ]
      field_simp [hcne, hd1]
      ring
    have hbound1 : (√(1 - c ^ 2)) ^ d * c / ((d : ℝ) + 1) ≤
        (2 * (1 - c)) ^ ((d : ℝ) / 2) / ((d : ℝ) + 1) := by
      have h1mc_nn : 0 ≤ 1 - c := sub_nonneg.mpr hc1
      have h1mc2_le : 1 - c ^ 2 ≤ 2 * (1 - c) := by nlinarith
      have hsqrt_le : (√(1 - c ^ 2)) ^ d ≤ (√(2 * (1 - c))) ^ d :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h1mc2_le) d
      have hsqrt_pow : (√(2 * (1 - c))) ^ d = (2 * (1 - c)) ^ ((d : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        ring_nf
      have hmul : (√(1 - c ^ 2)) ^ d * c ≤ (2 * (1 - c)) ^ ((d : ℝ) / 2) := by
        calc
          (√(1 - c ^ 2)) ^ d * c ≤ (√(2 * (1 - c))) ^ d * 1 :=
            mul_le_mul hsqrt_le hc1 hc0.le (pow_nonneg (Real.sqrt_nonneg _) d)
          _ = (2 * (1 - c)) ^ ((d : ℝ) / 2) := by rw [mul_one, hsqrt_pow]
      exact div_le_div_of_nonneg_right hmul (by positivity)
    exact hint1.trans (hint_eq ▸ heval ▸ ENNReal.ofReal_le_ofReal hbound1)
  -- Part 2: integral on `(c, 1]`.
  have hpart2 : (∫⁻ x in Set.Ioc c 1, ENNReal.ofReal ((R x) ^ d)) ≤
      ENNReal.ofReal ((2 / ((d : ℝ) + 2)) * (2 : ℝ) ^ ((d : ℝ) / 2) *
        (1 - c) ^ (((d : ℝ) + 2) / 2)) := by
    let β : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2)
    have hβ_nn : 0 ≤ β := by positivity
    have hmono : ∀ x ∈ Set.Ioc c 1,
        ENNReal.ofReal ((R x) ^ d) ≤ ENNReal.ofReal (β * (1 - x) ^ ((d : ℝ) / 2)) := by
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      have hx0 : 0 ≤ x := le_trans hc0.le hx.1.le
      have hRx_nn : 0 ≤ R x := le_min (Real.sqrt_nonneg _) (by positivity)
      have hle : R x ≤ √(1 - x ^ 2) := min_le_left _ _
      have h1mx2 : 1 - x ^ 2 ≤ 2 * (1 - x) := by nlinarith [hx.2]
      have h1mx_nn : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
      calc
        (R x) ^ d ≤ (√(1 - x ^ 2)) ^ d := pow_le_pow_left₀ hRx_nn hle d
        _ ≤ (√(2 * (1 - x))) ^ d :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h1mx2) d
        _ = (2 * (1 - x)) ^ ((d : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            ring_nf
        _ = β * (1 - x) ^ ((d : ℝ) / 2) := by
            rw [Real.mul_rpow (by norm_num) h1mx_nn]
    have hint2 : (∫⁻ x in Set.Ioc c 1, ENNReal.ofReal ((R x) ^ d)) ≤
        ∫⁻ x in Set.Ioc c 1, ENNReal.ofReal (β * (1 - x) ^ ((d : ℝ) / 2)) :=
      setLIntegral_mono_ae' measurableSet_Ioc (Filter.Eventually.of_forall hmono)
    have hd2_nn : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    have hcont2 : Continuous (fun x : ℝ => β * (1 - x) ^ ((d : ℝ) / 2)) :=
      continuous_const.mul ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hd2_nn))
    have hint_eq : (∫⁻ x in Set.Ioc c 1, ENNReal.ofReal (β * (1 - x) ^ ((d : ℝ) / 2))) =
        ENNReal.ofReal (∫ x in c..1, β * (1 - x) ^ ((d : ℝ) / 2)) := by
      have hintg : IntegrableOn (fun x : ℝ => β * (1 - x) ^ ((d : ℝ) / 2)) (Set.Ioc c 1) volume :=
        hcont2.integrableOn_Ioc
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc c 1)]
          (fun x : ℝ => β * (1 - x) ^ ((d : ℝ) / 2)) := by
        refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
        exact mul_nonneg hβ_nn (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _)
      rw [← ofReal_integral_eq_lintegral_ofReal hintg hnn, intervalIntegral.integral_of_le hc1]
    have heval : (∫ x in c..1, β * (1 - x) ^ ((d : ℝ) / 2)) =
        (2 / ((d : ℝ) + 2)) * β * (1 - c) ^ (((d : ℝ) + 2) / 2) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun t => t ^ ((d : ℝ) / 2)) (1 : ℝ)]
      have hexp : (-1 : ℝ) < (d : ℝ) / 2 := by linarith
      rw [sub_self, integral_rpow (Or.inl hexp)]
      have hpow_eq : (d : ℝ) / 2 + 1 = ((d : ℝ) + 2) / 2 := by ring
      rw [hpow_eq, Real.zero_rpow (by positivity), sub_zero]
      field_simp [show (d : ℝ) + 2 ≠ 0 by positivity]
    exact hint2.trans (hint_eq ▸ heval ▸ le_rfl)
  -- Assemble the two parts.
  have hsum_le : (∫⁻ x in Set.Ioc 0 1, ENNReal.ofReal ((R x) ^ d)) ≤
      ENNReal.ofReal
        ((2 * (1 - c)) ^ ((d : ℝ) / 2) / ((d : ℝ) + 1) +
          (2 / ((d : ℝ) + 2)) * (2 : ℝ) ^ ((d : ℝ) / 2) * (1 - c) ^ (((d : ℝ) + 2) / 2)) := by
    rw [hsplit, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add hpart1 hpart2
  calc
    volume {q : EuclideanSpace ℝ (Fin (d + 1)) |
        q ∈ Metric.closedBall 0 1 ∧ q ≠ 0 ∧ c * ‖q‖ ≤ q.ofLp 0}
        ≤ volume coneProd := hvol_pull
    _ = (∫⁻ x in Set.Ioc 0 1, ENNReal.ofReal ((R x) ^ d)) *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := hvol_prod
    _ ≤ _ := by gcongr

/-! ## Radial collision majorant and closed-form Voronoi-shell penalty -/

/-- The geometric slope `K_s = 3 / (s * (s - 3))` satisfying `1 - c(r) ≤ K_s * (r - (s - 3))`
on `[s - 3, 1]` for every `s ∈ (3, 4)`. -/
def capSlope (s : ℝ) : ℝ :=
  3 / (s * (s - 3))

/-- Leading coefficient of the radial collision majorant `coneCapBound d s r`. -/
def coneCapCoeffA (d : ℕ) (s : ℝ) : ℝ :=
  (unitBallVol d / unitBallVol (d + 1)) *
    ((2 * capSlope s) ^ ((d : ℝ) / 2) / ((d : ℝ) + 1))

/-- Second-order coefficient of the radial collision majorant `coneCapBound d s r`. -/
def coneCapCoeffB (d : ℕ) (s : ℝ) : ℝ :=
  (unitBallVol d / unitBallVol (d + 1)) *
    ((2 / ((d : ℝ) + 2)) * (2 : ℝ) ^ ((d : ℝ) / 2) *
      (capSlope s) ^ (((d : ℝ) + 2) / 2))

/-- Explicit increasing radial majorant for the `O(d + 1)` collision probability at radius `r`. -/
def coneCapBound (d : ℕ) (s r : ℝ) : ℝ :=
  if r ≤ s - 3 then 0
  else
    coneCapCoeffA d s * (r - (s - 3)) ^ ((d : ℝ) / 2) +
      coneCapCoeffB d s * (r - (s - 3)) ^ (((d : ℝ) + 2) / 2)

/-- Radial derivative of `coneCapBound d s r` on `(s - 3, ∞)`. -/
def coneCapDeriv (d : ℕ) (s r : ℝ) : ℝ :=
  coneCapCoeffA d s * ((d : ℝ) / 2) * (r - (s - 3)) ^ ((d : ℝ) / 2 - 1) +
    coneCapCoeffB d s * (((d : ℝ) + 2) / 2) * (r - (s - 3)) ^ ((d : ℝ) / 2)

/-- Closed-form Voronoi-shell collision penalty in ambient dimension `d + 1 ≥ 2` at lattice
spacing `s ∈ (3, 4)` (`ε = 4 - s`, `K_s = 3 / (s * (s - 3))`):
`(vol B^d / vol B^{d+1}) * [ (2 / (d + 2)) * (2 K_s)^(d/2) * ε^((d+2)/2)
  + (4 (d + 1) / ((d + 2)(d + 4))) * 2^(d/2) * K_s^((d+2)/2) * ε^((d+4)/2) ]`. -/
def closedShellPenalty (d : ℕ) (s : ℝ) : ℝ :=
  (unitBallVol d / unitBallVol (d + 1)) *
    ((2 / ((d : ℝ) + 2)) * (2 * capSlope s) ^ ((d : ℝ) / 2) * (4 - s) ^ (((d : ℝ) + 2) / 2) +
      (4 * ((d : ℝ) + 1) / (((d : ℝ) + 2) * ((d : ℝ) + 4))) * (2 : ℝ) ^ ((d : ℝ) / 2) *
        (capSlope s) ^ (((d : ℝ) + 2) / 2) * (4 - s) ^ (((d : ℝ) + 4) / 2))

theorem capSlope_pos {s : ℝ} (hs3 : 3 < s) : 0 < capSlope s := by
  unfold capSlope
  have hs0 : 0 < s := by linarith
  have hs3' : 0 < s - 3 := by linarith
  positivity

theorem coneCapCoeffA_nonneg (d : ℕ) {s : ℝ} (hs3 : 3 < s) : 0 ≤ coneCapCoeffA d s := by
  unfold coneCapCoeffA
  have h1 := (unitBallVol_pos d).le
  have h2 := (unitBallVol_pos (d + 1)).le
  have h3 := (capSlope_pos hs3).le
  positivity

theorem coneCapCoeffB_nonneg (d : ℕ) {s : ℝ} (hs3 : 3 < s) : 0 ≤ coneCapCoeffB d s := by
  unfold coneCapCoeffB
  have h1 := (unitBallVol_pos d).le
  have h2 := (unitBallVol_pos (d + 1)).le
  have h3 := (capSlope_pos hs3).le
  positivity

theorem closedShellPenalty_nonneg (d : ℕ) {s : ℝ} (hs3 : 3 < s) (hs4 : s < 4) :
    0 ≤ closedShellPenalty d s := by
  unfold closedShellPenalty
  have h1 := (unitBallVol_pos d).le
  have h2 := (unitBallVol_pos (d + 1)).le
  have h3 := (capSlope_pos hs3).le
  have h4 : 0 ≤ 4 - s := by linarith
  positivity

/-- Pointwise `O(d + 1)` Haar probability upper bound for a lattice collision
`‖a + orthApply g w‖ ≤ 3`, valid for every `s ∈ (3, 4)`, `‖a‖ ≤ 1`, and `‖w‖ = s`. -/
theorem orthHaar_collision_le {d : ℕ} [NeZero d] {s : ℝ} (hs3 : 3 < s) (hs4 : s < 4)
    (a w : EuclideanSpace ℝ (Fin (d + 1))) (ha1 : ‖a‖ ≤ 1) (hw : ‖w‖ = s) :
    orthHaar (d + 1) {g : Orth (d + 1) | ‖a + orthApply g w‖ ≤ 3} ≤
      ENNReal.ofReal (coneCapBound d s ‖a‖) := by
  have hs_pos : 0 < s := by linarith
  by_cases hlt : ‖a‖ < s - 3
  · have hempty : {g : Orth (d + 1) | ‖a + orthApply g w‖ ≤ 3} = ∅ := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have htri : ‖orthApply g w‖ - ‖a‖ ≤ ‖a + orthApply g w‖ := by
        have h2 : ‖orthApply g w‖ ≤ ‖a + orthApply g w‖ + ‖a‖ := by
          simpa [add_comm a (orthApply g w)] using norm_add_le (a + orthApply g w) (-a)
        linarith
      rw [norm_orthApply, hw] at htri
      linarith
    rw [hempty, measure_empty]
    exact zero_le
  · push Not at hlt
    have hr_pos : 0 < ‖a‖ := lt_of_lt_of_le (by linarith) hlt
    let aHat : EuclideanSpace ℝ (Fin (d + 1)) := (-(‖a‖⁻¹)) • a
    let wHat : EuclideanSpace ℝ (Fin (d + 1)) := s⁻¹ • w
    have haHat : ‖aHat‖ = 1 := by
      simp only [aHat, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        inv_mul_cancel₀ hr_pos.ne']
    have hwHat : ‖wHat‖ = 1 := by
      simp only [wHat, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), hw,
        inv_mul_cancel₀ hs_pos.ne']
    let cThr : ℝ := (s ^ 2 + ‖a‖ ^ 2 - 9) / (2 * s * ‖a‖)
    have hc0 : 0 < cThr := by
      dsimp only [cThr]
      exact div_pos (by nlinarith) (by positivity)
    have hc1 : cThr ≤ 1 := by
      dsimp only [cThr]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hset : {g : Orth (d + 1) | ‖a + orthApply g w‖ ≤ 3} =
        {g : Orth (d + 1) | cThr ≤ inner ℝ aHat (orthApply g wHat)} := by
      ext g
      simp only [Set.mem_ofPred_eq]
      have hrot_smul : orthApply g wHat = s⁻¹ • orthApply g w :=
        (orthToLinearIsometryEquiv g).map_smul s⁻¹ w
      have hinner_eq : inner ℝ aHat (orthApply g wHat) =
          -(inner ℝ a (orthApply g w)) / (s * ‖a‖) := by
        rw [hrot_smul]
        simp only [aHat, inner_smul_left, inner_smul_right, conj_trivial]
        field_simp [hs_pos.ne', hr_pos.ne']
      have hsq_exp : ‖a + orthApply g w‖ ^ 2 =
          ‖a‖ ^ 2 + 2 * inner ℝ a (orthApply g w) + s ^ 2 := by
        rw [norm_add_sq_real, norm_orthApply, hw]
      have hle_sq : ‖a + orthApply g w‖ ≤ 3 ↔ ‖a + orthApply g w‖ ^ 2 ≤ 9 := by
        constructor <;> intro h <;> nlinarith [norm_nonneg (a + orthApply g w)]
      rw [hle_sq, hsq_exp, hinner_eq]
      dsimp only [cThr]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      constructor <;> intro h <;> nlinarith [mul_pos hs_pos hr_pos]
    -- Bound `1 - cThr ≤ capSlope s * (‖a‖ - (s - 3))`.
    have h1mc_le : 1 - cThr ≤ capSlope s * (‖a‖ - (s - 3)) := by
      dsimp only [cThr, capSlope]
      have hden : 0 < 2 * s * ‖a‖ := by positivity
      have hden2 : 0 < s * (s - 3) := by nlinarith
      have hsub : 1 - (s ^ 2 + ‖a‖ ^ 2 - 9) / (2 * s * ‖a‖) =
          (‖a‖ - (s - 3)) * (3 + s - ‖a‖) / (2 * s * ‖a‖) := by
        field_simp [hden.ne']
        ring
      rw [hsub, div_mul_eq_mul_div, div_le_div_iff₀ hden hden2]
      have h3sr : 3 + s - ‖a‖ ≤ 6 := by linarith
      have hu_nn : 0 ≤ ‖a‖ - (s - 3) := sub_nonneg.mpr hlt
      have hstep1 : (‖a‖ - (s - 3)) * (3 + s - ‖a‖) * (s * (s - 3)) ≤
          (‖a‖ - (s - 3)) * 6 * (s * (s - 3)) := by
        nlinarith [mul_nonneg hu_nn hden2.le]
      have hstep2 : (‖a‖ - (s - 3)) * 6 * (s * (s - 3)) ≤ 3 * (‖a‖ - (s - 3)) * (2 * s * ‖a‖) := by
        nlinarith [mul_nonneg hu_nn hs_pos.le]
      exact hstep1.trans hstep2
    have h1mc_nn : 0 ≤ 1 - cThr := sub_nonneg.mpr hc1
    have hu_nn : 0 ≤ ‖a‖ - (s - 3) := sub_nonneg.mpr hlt
    have hcap_bound_le :
        (unitBallVol d / unitBallVol (d + 1)) *
          ((2 * (1 - cThr)) ^ ((d : ℝ) / 2) / ((d : ℝ) + 1) +
            (2 / ((d : ℝ) + 2)) * (2 : ℝ) ^ ((d : ℝ) / 2) * (1 - cThr) ^ (((d : ℝ) + 2) / 2)) ≤
          coneCapBound d s ‖a‖ := by
      rcases eq_or_lt_of_le hlt with heq | hgt
      · have hcThr1 : cThr = 1 := by
          dsimp only [cThr]
          rw [← heq]
          have hs3ne : s - 3 ≠ 0 := by linarith
          field_simp [hs_pos.ne', hs3ne]
          ring
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
        rw [hcThr1, sub_self, mul_zero, Real.zero_rpow (by positivity),
          Real.zero_rpow (by positivity)]
        simp [coneCapBound, heq.symm.le]
      · unfold coneCapBound coneCapCoeffA coneCapCoeffB
        rw [ite_eq_right (not_le.mpr hgt), mul_add]
        have hrat_nn : 0 ≤ unitBallVol d / unitBallVol (d + 1) :=
          div_nonneg (unitBallVol_pos d).le (unitBallVol_pos (d + 1)).le
        refine add_le_add ?_ ?_
        · rw [mul_assoc (unitBallVol d / unitBallVol (d + 1))]
          refine mul_le_mul_of_nonneg_left ?_ hrat_nn
          rw [div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hmul2 : 2 * (1 - cThr) ≤ (2 * capSlope s) * (‖a‖ - (s - 3)) := by linarith
          calc
            (2 * (1 - cThr)) ^ ((d : ℝ) / 2)
                ≤ ((2 * capSlope s) * (‖a‖ - (s - 3))) ^ ((d : ℝ) / 2) :=
                  Real.rpow_le_rpow (by positivity) hmul2 (by positivity)
            _ = (2 * capSlope s) ^ ((d : ℝ) / 2) * (‖a‖ - (s - 3)) ^ ((d : ℝ) / 2) :=
                  Real.mul_rpow (by linarith [capSlope_pos hs3]) hu_nn
        · rw [mul_assoc (unitBallVol d / unitBallVol (d + 1)),
            mul_assoc ((2 / ((d : ℝ) + 2)) * (2 : ℝ) ^ ((d : ℝ) / 2))]
          refine mul_le_mul_of_nonneg_left ?_ hrat_nn
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc
            (1 - cThr) ^ (((d : ℝ) + 2) / 2)
                ≤ (capSlope s * (‖a‖ - (s - 3))) ^ (((d : ℝ) + 2) / 2) :=
                  Real.rpow_le_rpow h1mc_nn h1mc_le (by positivity)
            _ = (capSlope s) ^ (((d : ℝ) + 2) / 2) * (‖a‖ - (s - 3)) ^ (((d : ℝ) + 2) / 2) :=
                  Real.mul_rpow (capSlope_pos hs3).le hu_nn
    -- Multiply by `volume B^{d+1}`, apply `orthHaar_cap_mul_volume_ball_eq_cone` and
    -- `volume_ball_cone_le`, then cancel `volume B^{d+1}`.
    have hmul_le :
        orthHaar (d + 1) {g : Orth (d + 1) | ‖a + orthApply g w‖ ≤ 3} *
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ≤
          ENNReal.ofReal (coneCapBound d s ‖a‖) *
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
      rw [hset, orthHaar_cap_mul_volume_ball_eq_cone aHat wHat haHat hwHat cThr]
      refine (volume_ball_cone_le hc0 hc1).trans ?_
      rw [volume_closedBall_prev_eq_ratio_mul d, ← mul_assoc, mul_comm (ENNReal.ofReal _),
        ← ENNReal.ofReal_mul (div_nonneg (unitBallVol_pos d).le (unitBallVol_pos (d + 1)).le)]
      gcongr
    exact (ENNReal.mul_le_mul_iff_left (volume_closedBall_one_pos (d + 1)).ne'
      (volume_closedBall_one_ne_top (d + 1))).mp hmul_le

/-! ## 1D rpow integration helpers and Voronoi-shell Tonelli bound -/

private theorem integral_mul_sub_rpow {p ε : ℝ} (hp : -1 < p) (hε : 0 ≤ ε) :
    ∫ u in (0 : ℝ)..ε, (p + 1) * u ^ p * (ε - u) = ε ^ (p + 2) / (p + 2) := by
  have hint1 : IntervalIntegrable (fun u : ℝ => ε * u ^ p) volume 0 ε :=
    (intervalIntegral.intervalIntegrable_rpow' hp).const_mul ε
  have hint2 : IntervalIntegrable (fun u : ℝ => u ^ (p + 1)) volume 0 ε :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hcongr : Set.EqOn (fun u : ℝ => (p + 1) * u ^ p * (ε - u))
      (fun u : ℝ => (p + 1) * (ε * u ^ p - u ^ (p + 1))) (Set.uIcc 0 ε) := by
    intro u hu
    rw [Set.uIcc_of_le hε] at hu
    have hmul : u ^ p * u = u ^ (p + 1) := by
      rcases eq_or_lt_of_le hu.1 with rfl | hpos
      · rw [mul_zero, Real.zero_rpow (by linarith)]
      · exact (Real.rpow_add_one hpos.ne' p).symm
    calc
      (p + 1) * u ^ p * (ε - u) = (p + 1) * (ε * u ^ p - u ^ p * u) := by ring
      _ = (p + 1) * (ε * u ^ p - u ^ (p + 1)) := by rw [hmul]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl hp), integral_rpow (Or.inl (by linarith))]
  rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), sub_zero, sub_zero]
  have hp1 : p + 1 ≠ 0 := by linarith
  have hp2 : p + 2 ≠ 0 := by linarith
  have hpow : ε * ε ^ (p + 1) = ε ^ (p + 2) := by
    rcases eq_or_lt_of_le hε with rfl | hpos
    · rw [zero_mul, Real.zero_rpow (by linarith)]
    · rw [mul_comm, ← Real.rpow_add_one hpos.ne', show p + 1 + 1 = p + 2 by ring]
  have hring : p + 1 + 1 = p + 2 := by ring
  rw [hring]
  calc
    (p + 1) * (ε * (ε ^ (p + 1) / (p + 1)) - ε ^ (p + 2) / (p + 2))
        = ε * ε ^ (p + 1) - (p + 1) * ε ^ (p + 2) / (p + 2) := by
            field_simp [hp1, hp2]
    _ = ε ^ (p + 2) - (p + 1) * ε ^ (p + 2) / (p + 2) := by rw [hpow]
    _ = ε ^ (p + 2) / (p + 2) := by field_simp [hp2]; ring

private theorem one_sub_pow_le_mul (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    1 - r ^ m ≤ (m : ℝ) * (1 - r) := by
  have hgeom : 1 - r ^ m = (1 - r) * ∑ k ∈ Finset.range m, r ^ k := by
    have := geom_sum_mul r m
    linarith
  have hsum_le : ∑ k ∈ Finset.range m, r ^ k ≤ (m : ℝ) := by
    calc
      ∑ k ∈ Finset.range m, r ^ k ≤ ∑ _k ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => pow_le_one₀ hr0 hr1
      _ = (m : ℝ) := by simp
  rw [hgeom, mul_comm (m : ℝ)]
  exact mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hr1)

private theorem coneCapBound_eq_lintegral_indicator {d : ℕ} [NeZero d] {s r : ℝ}
    (hs3 : 3 < s) (hs4 : s < 4) (hr1 : r ≤ 1) :
    ENNReal.ofReal (coneCapBound d s r) =
      ∫⁻ t in Set.Ioc (s - 3) 1,
        ENNReal.ofReal (coneCapDeriv d s t) * (if t < r then (1 : ENNReal) else 0) := by
  by_cases hle : r ≤ s - 3
  · have hzero : ∀ t ∈ Set.Ioc (s - 3) 1,
        ENNReal.ofReal (coneCapDeriv d s t) * (if t < r then (1 : ENNReal) else 0) = 0 := by
      intro t ht
      have : ¬ t < r := by linarith [ht.1]
      simp [this]
    rw [setLIntegral_congr_fun measurableSet_Ioc hzero, lintegral_zero]
    simp [coneCapBound, hle]
  · push Not at hle
    have hsplit_set : Set.Ioc (s - 3) 1 = Set.Ioc (s - 3) r ∪ Set.Ioc r 1 :=
      (Set.Ioc_union_Ioc_eq_Ioc hle.le hr1).symm
    have hdisj : Disjoint (Set.Ioc (s - 3) r) (Set.Ioc r 1) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    rw [hsplit_set, lintegral_union measurableSet_Ioc hdisj]
    have hzero_hi : ∀ t ∈ Set.Ioc r 1,
        ENNReal.ofReal (coneCapDeriv d s t) * (if t < r then (1 : ENNReal) else 0) = 0 := by
      intro t ht
      have : ¬ t < r := by linarith [ht.1]
      simp [this]
    rw [setLIntegral_congr_fun measurableSet_Ioc hzero_hi, lintegral_zero, add_zero]
    have hae_lo : ∀ᵐ t ∂(volume.restrict (Set.Ioc (s - 3) r)),
        ENNReal.ofReal (coneCapDeriv d s t) * (if t < r then (1 : ENNReal) else 0) =
          ENNReal.ofReal (coneCapDeriv d s t) := by
      have hne_r : ∀ᵐ t ∂(volume.restrict (Set.Ioc (s - 3) r)), t ≠ r := by
        rw [ae_iff]
        have hsub : {t : ℝ | ¬ t ≠ r} ⊆ {r} := fun t ht => by simpa using ht
        exact le_antisymm
          ((Measure.restrict_apply_le _ _).trans
            ((measure_mono hsub).trans (le_of_eq (measure_singleton r))))
          zero_le
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_r] with t ht hne
      have hlt : t < r := lt_of_le_of_ne ht.2 hne
      simp [hlt]
    rw [lintegral_congr_ae hae_lo]
    -- Evaluate `∫⁻ t in Ioc (s - 3) r, ofReal (coneCapDeriv d s t)` via `integral_rpow`.
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    have hp1 : (-1 : ℝ) < (d : ℝ) / 2 - 1 := by linarith
    have hp2 : (-1 : ℝ) < (d : ℝ) / 2 := by linarith
    have hA_nn : 0 ≤ coneCapCoeffA d s := coneCapCoeffA_nonneg d hs3
    have hB_nn : 0 ≤ coneCapCoeffB d s := coneCapCoeffB_nonneg d hs3
    have hint_A : IntervalIntegrable
        (fun t : ℝ => coneCapCoeffA d s * ((d : ℝ) / 2) * (t - (s - 3)) ^ ((d : ℝ) / 2 - 1))
        volume (s - 3) r := by
      have h0 : IntervalIntegrable (fun u : ℝ => u ^ ((d : ℝ) / 2 - 1)) volume
          ((s - 3) - (s - 3)) (r - (s - 3)) :=
        intervalIntegral.intervalIntegrable_rpow' hp1
      simpa [sub_add_cancel] using (h0.comp_sub_right (s - 3)).const_mul
        (coneCapCoeffA d s * ((d : ℝ) / 2))
    have hint_B : IntervalIntegrable
        (fun t : ℝ => coneCapCoeffB d s * (((d : ℝ) + 2) / 2) * (t - (s - 3)) ^ ((d : ℝ) / 2))
        volume (s - 3) r := by
      have h0 : IntervalIntegrable (fun u : ℝ => u ^ ((d : ℝ) / 2)) volume
          ((s - 3) - (s - 3)) (r - (s - 3)) :=
        intervalIntegral.intervalIntegrable_rpow' hp2
      simpa [sub_add_cancel] using (h0.comp_sub_right (s - 3)).const_mul
        (coneCapCoeffB d s * (((d : ℝ) + 2) / 2))
    have hint_sum : IntervalIntegrable (coneCapDeriv d s) volume (s - 3) r :=
      hint_A.add hint_B
    have hintg : IntegrableOn (coneCapDeriv d s) (Set.Ioc (s - 3) r) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle.le).mp hint_sum
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (s - 3) r)] (coneCapDeriv d s) := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
      have hu : 0 ≤ t - (s - 3) := sub_nonneg.mpr ht.1.le
      unfold coneCapDeriv
      exact add_nonneg
        (mul_nonneg (mul_nonneg hA_nn (by positivity)) (Real.rpow_nonneg hu _))
        (mul_nonneg (mul_nonneg hB_nn (by positivity)) (Real.rpow_nonneg hu _))
    rw [← ofReal_integral_eq_lintegral_ofReal hintg hnn,
      ← intervalIntegral.integral_of_le hle.le]
    congr 1
    unfold coneCapDeriv
    rw [intervalIntegral.integral_add hint_A hint_B,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u => u ^ ((d : ℝ) / 2 - 1)) (s - 3),
      intervalIntegral.integral_comp_sub_right (fun u => u ^ ((d : ℝ) / 2)) (s - 3),
      sub_self, integral_rpow (Or.inl hp1), integral_rpow (Or.inl hp2)]
    have he1 : (d : ℝ) / 2 - 1 + 1 = (d : ℝ) / 2 := by ring
    have he2 : (d : ℝ) / 2 + 1 = ((d : ℝ) + 2) / 2 := by ring
    rw [he1, he2, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity),
      sub_zero, sub_zero]
    unfold coneCapBound
    rw [ite_eq_right (not_le.mpr hle)]
    field_simp [show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) + 2 ≠ 0 by positivity]

private theorem lintegral_coneCapDeriv_mul_shell_le {d : ℕ} [NeZero d] {s : ℝ}
    (hs3 : 3 < s) (hs4 : s < 4) :
    (∫⁻ r in Set.Ioc (s - 3) 1,
        ENNReal.ofReal (coneCapDeriv d s r) * ENNReal.ofReal (1 - r ^ (d + 1))) ≤
      ENNReal.ofReal (closedShellPenalty d s) := by
  have hε_pos : 0 < 4 - s := by linarith
  have hs3_pos : 0 < s - 3 := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hA_nn : 0 ≤ coneCapCoeffA d s := coneCapCoeffA_nonneg d hs3
  have hB_nn : 0 ≤ coneCapCoeffB d s := coneCapCoeffB_nonneg d hs3
  let g : ℝ → ℝ := fun r => coneCapDeriv d s r * (((d : ℝ) + 1) * (1 - r))
  have hmono : ∀ r ∈ Set.Ioc (s - 3) 1,
      ENNReal.ofReal (coneCapDeriv d s r) * ENNReal.ofReal (1 - r ^ (d + 1)) ≤
        ENNReal.ofReal (g r) := by
    intro r hr
    have hr0 : 0 ≤ r := (lt_trans hs3_pos hr.1).le
    have hu : 0 ≤ r - (s - 3) := sub_nonneg.mpr hr.1.le
    have hderiv_nn : 0 ≤ coneCapDeriv d s r := by
      unfold coneCapDeriv
      exact add_nonneg
        (mul_nonneg (mul_nonneg hA_nn (by positivity)) (Real.rpow_nonneg hu _))
        (mul_nonneg (mul_nonneg hB_nn (by positivity)) (Real.rpow_nonneg hu _))
    rw [← ENNReal.ofReal_mul hderiv_nn]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hderiv_nn)
    simpa [Nat.cast_add, Nat.cast_one] using one_sub_pow_le_mul (d + 1) hr0 hr.2
  have hstep1 :
      (∫⁻ r in Set.Ioc (s - 3) 1,
          ENNReal.ofReal (coneCapDeriv d s r) * ENNReal.ofReal (1 - r ^ (d + 1))) ≤
        ∫⁻ r in Set.Ioc (s - 3) 1, ENNReal.ofReal (g r) :=
    setLIntegral_mono_ae' measurableSet_Ioc (Filter.Eventually.of_forall hmono)
  have hp1 : (-1 : ℝ) < (d : ℝ) / 2 - 1 := by linarith
  have hp2 : (-1 : ℝ) < (d : ℝ) / 2 := by linarith
  have hint_g1 : IntervalIntegrable
      (fun u : ℝ => ((d : ℝ) / 2 - 1 + 1) * u ^ ((d : ℝ) / 2 - 1) * ((4 - s) - u))
      volume 0 (4 - s) := by
    have h1 : IntervalIntegrable (fun u : ℝ => ((d : ℝ) / 2 - 1 + 1) * u ^ ((d : ℝ) / 2 - 1))
        volume 0 (4 - s) :=
      (intervalIntegral.intervalIntegrable_rpow' hp1).const_mul ((d : ℝ) / 2 - 1 + 1)
    exact h1.mul_continuousOn (continuousOn_const.sub continuousOn_id)
  have hint_g2 : IntervalIntegrable
      (fun u : ℝ => ((d : ℝ) / 2 + 1) * u ^ ((d : ℝ) / 2) * ((4 - s) - u))
      volume 0 (4 - s) := by
    have h2 : IntervalIntegrable (fun u : ℝ => ((d : ℝ) / 2 + 1) * u ^ ((d : ℝ) / 2))
        volume 0 (4 - s) :=
      (intervalIntegral.intervalIntegrable_rpow' hp2).const_mul ((d : ℝ) / 2 + 1)
    exact h2.mul_continuousOn (continuousOn_const.sub continuousOn_id)
  let hfun : ℝ → ℝ := fun u =>
    coneCapCoeffA d s * ((d : ℝ) + 1) *
        (((d : ℝ) / 2 - 1 + 1) * u ^ ((d : ℝ) / 2 - 1) * ((4 - s) - u)) +
      coneCapCoeffB d s * ((d : ℝ) + 1) *
        (((d : ℝ) / 2 + 1) * u ^ ((d : ℝ) / 2) * ((4 - s) - u))
  have hg_eq : ∀ r : ℝ, g r = hfun (r - (s - 3)) := by
    intro r
    dsimp only [g, hfun, coneCapDeriv]
    ring
  have hint_hfun : IntervalIntegrable hfun volume 0 (4 - s) :=
    (hint_g1.const_mul _).add (hint_g2.const_mul _)
  have hint_g : IntervalIntegrable g volume (s - 3) 1 := by
    have hcomp : IntervalIntegrable (fun r : ℝ => hfun (r - (s - 3))) volume (s - 3) 1 := by
      have h0 : IntervalIntegrable hfun volume ((s - 3) - (s - 3)) (1 - (s - 3)) := by
        simpa [sub_self, show (1 : ℝ) - (s - 3) = 4 - s by ring] using hint_hfun
      simpa [sub_add_cancel] using h0.comp_sub_right (s - 3)
    exact hcomp.congr fun r _ => (hg_eq r).symm
  have hintg_g : IntegrableOn g (Set.Ioc (s - 3) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hint_g
  have hnn_g : 0 ≤ᵐ[volume.restrict (Set.Ioc (s - 3) 1)] g := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_
    have hu : 0 ≤ r - (s - 3) := sub_nonneg.mpr hr.1.le
    dsimp only [g, coneCapDeriv]
    exact mul_nonneg
      (add_nonneg
        (mul_nonneg (mul_nonneg hA_nn (by positivity)) (Real.rpow_nonneg hu _))
        (mul_nonneg (mul_nonneg hB_nn (by positivity)) (Real.rpow_nonneg hu _)))
      (mul_nonneg (by positivity) (sub_nonneg.mpr hr.2))
  have hstep2 : (∫⁻ r in Set.Ioc (s - 3) 1, ENNReal.ofReal (g r)) =
      ENNReal.ofReal (∫ r in (s - 3)..1, g r) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hintg_g hnn_g,
      intervalIntegral.integral_of_le (by linarith)]
  have heval_g : (∫ r in (s - 3)..1, g r) = closedShellPenalty d s := by
    have hcongr : (∫ r in (s - 3)..1, g r) = ∫ r in (s - 3)..1, hfun (r - (s - 3)) :=
      intervalIntegral.integral_congr fun r _ => hg_eq r
    rw [hcongr, intervalIntegral.integral_comp_sub_right hfun (s - 3), sub_self,
      show (1 : ℝ) - (s - 3) = 4 - s by ring]
    dsimp only [hfun]
    rw [intervalIntegral.integral_add (hint_g1.const_mul _) (hint_g2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_mul_sub_rpow hp1 hε_pos.le, integral_mul_sub_rpow hp2 hε_pos.le]
    have he1 : (d : ℝ) / 2 - 1 + 2 = ((d : ℝ) + 2) / 2 := by ring
    have he2 : (d : ℝ) / 2 + 2 = ((d : ℝ) + 4) / 2 := by ring
    rw [he1, he2]
    unfold closedShellPenalty coneCapCoeffA coneCapCoeffB
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
    have hd4 : (d : ℝ) + 4 ≠ 0 := by positivity
    field_simp [hd1, hd2, hd4]
    ring
  exact hstep1.trans (hstep2 ▸ heval_g ▸ le_rfl)

/-- **General-Dimension Voronoi-Shell Integral Bound**: for every `d ≥ 1` (ambient dimension
`d + 1 ≥ 2`), every spacing `s ∈ (3, 4)`, and every finite indexed family `c : Fin n → ℝ^{d+1}`
with image `X`,
`∑ i, ∫⁻ p in voronoiCell c i, ofReal (coneCapBound d s (dist p (c i)))
  ≤ ofReal (closedShellPenalty d s) * volume (unionClosedBalls X 1)`. -/
theorem sum_lintegral_voronoi_coneCap_le {d n : ℕ} [NeZero d] {s : ℝ}
    (hs3 : 3 < s) (hs4 : s < 4)
    (c : Fin n → EuclideanSpace ℝ (Fin (d + 1)))
    (X : Finset (EuclideanSpace ℝ (Fin (d + 1)))) (hX : X = Finset.univ.image c) :
    (∑ i : Fin n, ∫⁻ p in voronoiCell c i, ENNReal.ofReal (coneCapBound d s (dist p (c i)))) ≤
      ENNReal.ofReal (closedShellPenalty d s) * volume (unionClosedBalls X 1) := by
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
  have hmeas_deriv : Measurable (fun t : ℝ => ENNReal.ofReal (coneCapDeriv d s t)) := by
    unfold coneCapDeriv
    have hm1 : Measurable (fun t : ℝ => (t - (s - 3)) ^ ((d : ℝ) / 2 - 1)) :=
      (measurable_id.sub measurable_const).pow_const _
    have hm2 : Measurable (fun t : ℝ => (t - (s - 3)) ^ ((d : ℝ) / 2)) :=
      (measurable_id.sub measurable_const).pow_const _
    exact ENNReal.measurable_ofReal.comp
      ((measurable_const.mul hm1).add (measurable_const.mul hm2))
  have hterm : ∀ i : Fin n,
      (∫⁻ p in voronoiCell c i, ENNReal.ofReal (coneCapBound d s (dist p (c i)))) =
        ∫⁻ r in Set.Ioc (s - 3) 1,
          ENNReal.ofReal (coneCapDeriv d s r) *
            volume {p ∈ voronoiCell c i | r < dist p (c i)} := by
    intro i
    have hcongr : ∀ p ∈ voronoiCell c i,
        ENNReal.ofReal (coneCapBound d s (dist p (c i))) =
          ∫⁻ r in Set.Ioc (s - 3) 1,
            ENNReal.ofReal (coneCapDeriv d s r) * (if r < dist p (c i) then 1 else 0) := by
      intro p hp
      exact coneCapBound_eq_lintegral_indicator hs3 hs4 ((mem_voronoiCell_iff c i p).mp hp).1
    rw [setLIntegral_congr_fun (measurableSet_voronoiCell c i) hcongr]
    let μp : Measure (EuclideanSpace ℝ (Fin (d + 1))) := volume.restrict (voronoiCell c i)
    let μr : Measure ℝ := volume.restrict (Set.Ioc (s - 3) 1)
    let f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ → ENNReal := fun p r =>
      ENNReal.ofReal (coneCapDeriv d s r) * (if r < dist p (c i) then 1 else 0)
    have hf_meas : Measurable (Function.uncurry f) := by
      have h1 : Measurable (fun pr : EuclideanSpace ℝ (Fin (d + 1)) × ℝ =>
          ENNReal.ofReal (coneCapDeriv d s pr.2)) := hmeas_deriv.comp measurable_snd
      have hopen : IsOpen {pr : EuclideanSpace ℝ (Fin (d + 1)) × ℝ | pr.2 < dist pr.1 (c i)} :=
        isOpen_lt continuous_snd ((continuous_id.dist continuous_const).comp continuous_fst)
      have h2 : Measurable (fun pr : EuclideanSpace ℝ (Fin (d + 1)) × ℝ =>
          if pr.2 < dist pr.1 (c i) then (1 : ENNReal) else 0) :=
        Measurable.ite hopen.measurableSet measurable_const measurable_const
      exact h1.mul h2
    change ∫⁻ p, ∫⁻ r, f p r ∂μr ∂μp = _
    rw [lintegral_lintegral_swap hf_meas.aemeasurable]
    refine lintegral_congr fun r => ?_
    dsimp only [f, μp]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hind : (fun p : EuclideanSpace ℝ (Fin (d + 1)) =>
          if r < dist p (c i) then (1 : ENNReal) else 0) =
        Set.indicator {p | r < dist p (c i)} 1 := by
      funext p; by_cases h : r < dist p (c i) <;> simp [h]
    have hopen_r : MeasurableSet {p : EuclideanSpace ℝ (Fin (d + 1)) | r < dist p (c i)} :=
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
    rw [hind, lintegral_indicator hopen_r, Measure.restrict_restrict hopen_r]
    simp only [Pi.one_apply, lintegral_const, one_mul, Measure.restrict_apply_univ]
    congr 1
    ext p
    simp [Set.mem_inter_iff, and_comm]
  simp_rw [hterm]
  have hmeas_term : ∀ i : Fin n, Measurable (fun r : ℝ =>
      ENNReal.ofReal (coneCapDeriv d s r) * volume {p ∈ voronoiCell c i | r < dist p (c i)}) := by
    intro i
    have hanti : Antitone (fun r : ℝ => volume {p ∈ voronoiCell c i | r < dist p (c i)}) := by
      intro r₁ r₂ hr
      exact measure_mono (fun p hp => ⟨hp.1, lt_of_le_of_lt hr hp.2⟩)
    exact hmeas_deriv.mul hanti.measurable
  rw [← lintegral_finsetSum Finset.univ (fun i _ => hmeas_term i)]
  have hpoint : ∀ r ∈ Set.Ioc (s - 3) 1,
      (∑ i : Fin n, ENNReal.ofReal (coneCapDeriv d s r) *
          volume {p ∈ voronoiCell c i | r < dist p (c i)}) ≤
        (ENNReal.ofReal (coneCapDeriv d s r) * ENNReal.ofReal (1 - r ^ (d + 1))) *
          volume (unionClosedBalls X 1) := by
    intro r hr
    rw [← Finset.mul_sum, mul_assoc]
    gcongr
    have hpiece_meas : ∀ i : Fin n, MeasurableSet {p ∈ voronoiCell c i | r < dist p (c i)} :=
      fun i => (measurableSet_voronoiCell c i).inter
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
      _ ≤ ENNReal.ofReal (1 - r ^ (d + 1)) * volume (unionClosedBalls X 1) :=
            volume_outerShell_le X (lt_trans (by linarith) hr.1).le hr.2
  calc
    ∫⁻ r in Set.Ioc (s - 3) 1,
        ∑ i : Fin n, ENNReal.ofReal (coneCapDeriv d s r) *
          volume {p ∈ voronoiCell c i | r < dist p (c i)}
        ≤ ∫⁻ r in Set.Ioc (s - 3) 1,
            (ENNReal.ofReal (coneCapDeriv d s r) * ENNReal.ofReal (1 - r ^ (d + 1))) *
              volume (unionClosedBalls X 1) :=
          setLIntegral_mono_ae' measurableSet_Ioc (Filter.Eventually.of_forall hpoint)
    _ = (∫⁻ r in Set.Ioc (s - 3) 1,
          ENNReal.ofReal (coneCapDeriv d s r) * ENNReal.ofReal (1 - r ^ (d + 1))) *
          volume (unionClosedBalls X 1) := by
          rw [lintegral_mul_const']
          exact (TruthMines.Core.Geometry.RadoCovering.volume_unionClosedBalls_lt_top X 1).ne
    _ ≤ ENNReal.ofReal (closedShellPenalty d s) * volume (unionClosedBalls X 1) := by
          gcongr
          exact lintegral_coneCapDeriv_mul_shell_le hs3 hs4

end TruthMines.Results.RadoLatticeCovering
