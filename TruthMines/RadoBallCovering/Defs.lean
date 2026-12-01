import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TruthMines.RadoDiskCovering.Defs

/-!
# General-Dimension Definitions and Basic Bounds for Radó's Covering Problem on Unit Balls

This module defines the covering constant `f(B^d)` (`radoUnitBallConstant d`) for congruent closed
unit balls in `ℝ^d` (`EuclideanSpace ℝ (Fin d)`), reuses `unionClosedBalls` and `unionOpenBalls`
from `TruthMines.RadoDiskCovering.Defs`, and establishes:

- Explicit volume formulas for 3D and 4D closed balls (`volume_closedBall_three`,
  `volume_closedBall_four`).
- The classical upper bound `f(B^d) ≤ 1 / 2^d` for every dimension `d ≥ 1`
  (`unitBallCoveringRatio_le_inv_two_pow`, `radoUnitBallConstant_le_inv_two_pow`) via compactness
  of the unit ball `B̄(0, 1)`.
- Scaling invariance to congruent closed balls of any radius `r > 0`
  (`unitBallCoveringRatio_closedBalls_of_pos`) and equivalence to congruent open balls
  (`unitBallCoveringRatio_openBalls_of_pos`) in every dimension `d ≥ 1`.
-/

set_option autoImplicit false

namespace TruthMines.RadoBallCovering

open MeasureTheory Set Finset
open scoped Pointwise
open TruthMines.RadoDiskCovering (unionClosedBalls unionOpenBalls)

/-- `UnitBallCoveringRatio d c` means that every finite collection of closed unit balls in `ℝ^d`
contains a pairwise-disjoint subcollection whose union occupies at least a fraction `c` of the
total volume of the union. -/
def UnitBallCoveringRatio (d : ℕ) (c : ℝ) : Prop :=
  ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
    ∃ Y ⊆ X,
      (Y : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint (fun x => Metric.closedBall x 1) ∧
      ENNReal.ofReal c * volume (unionClosedBalls X 1) ≤ volume (unionClosedBalls Y 1)

/-- Radó's covering constant `f(B^d)` for congruent closed unit balls in `ℝ^d`. -/
noncomputable def radoUnitBallConstant (d : ℕ) : ℝ :=
  sSup {c : ℝ | UnitBallCoveringRatio d c}

/-- Monotonicity of `UnitBallCoveringRatio` in the ratio `c`. -/
theorem unitBallCoveringRatio_mono {d : ℕ} {c₁ c₂ : ℝ} (h : c₁ ≤ c₂)
    (hc₂ : UnitBallCoveringRatio d c₂) : UnitBallCoveringRatio d c₁ := by
  intro X
  obtain ⟨Y, hYX, hdisj, hvol⟩ := hc₂ X
  refine ⟨Y, hYX, hdisj, ?_⟩
  exact le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _) hvol

/-- Two closed balls of radius `r > 0` in `ℝ^d` are disjoint iff their centers are at distance
strictly greater than `2 * r`. -/
theorem disjoint_closedBall_iff {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Disjoint (Metric.closedBall x r) (Metric.closedBall y r) ↔ 2 * r < dist x y := by
  constructor
  · intro hdisj
    by_contra hle
    push Not at hle
    let m : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (x + y)
    have hmx : dist m x ≤ r := by
      rw [dist_eq_norm]
      have hsub : m - x = (1 / 2 : ℝ) • (y - x) := by
        simp only [m]
        module
      rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← dist_eq_norm,
        dist_comm]
      linarith
    have hmy : dist m y ≤ r := by
      rw [dist_eq_norm]
      have hsub : m - y = (1 / 2 : ℝ) • (x - y) := by
        simp only [m]
        module
      rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← dist_eq_norm]
      linarith
    exact Set.disjoint_left.mp hdisj (Metric.mem_closedBall.mpr hmx) (Metric.mem_closedBall.mpr hmy)
  · intro hgt
    rw [Set.disjoint_left]
    intro p hpx hpy
    have h1 : dist p x ≤ r := Metric.mem_closedBall.mp hpx
    have h2 : dist p y ≤ r := Metric.mem_closedBall.mp hpy
    have htri : dist x y ≤ dist x p + dist p y := dist_triangle x p y
    rw [dist_comm x p] at htri
    linarith

/-- Two closed unit balls in `ℝ^d` are disjoint iff their centers are at distance `> 2`. -/
theorem disjoint_closedBall_one_iff {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    Disjoint (Metric.closedBall x 1) (Metric.closedBall y 1) ↔ 2 < dist x y := by
  simpa using disjoint_closedBall_iff x y 1

/-- For any `d ≥ 1` and `r ≥ 0`, the Lebesgue measure of `Metric.closedBall c r` in `ℝ^d` scales as
`r^d` times the unit-ball volume. -/
theorem volume_closedBall_eq_pow_mul {d : ℕ} [NeZero d] (c : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) :
    volume (Metric.closedBall c r) =
      ENNReal.ofReal (r ^ d) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.ofReal_pow hr]

/-- The closed unit ball in `ℝ^d` (`d ≥ 1`) has strictly positive, finite Lebesgue measure. -/
theorem volume_closedBall_one_pos {d : ℕ} [NeZero d] :
    0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  exact Metric.measure_closedBall_pos volume 0 zero_lt_one

theorem volume_closedBall_one_ne_top {d : ℕ} [NeZero d] :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
  measure_closedBall_lt_top.ne

/-- The 3D Lebesgue measure of a closed ball of radius `r ≥ 0` in `ℝ³` is `(4 / 3) * r^3 * π`. -/
theorem volume_closedBall_three (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall c r) = ENNReal.ofReal (4 / 3 * r ^ 3 * Real.pi) := by
  rw [EuclideanSpace.volume_closedBall]
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hgamma : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * √Real.pi := by
    have h1 : (3 : ℝ) / 2 + 1 = (3 / 2 : ℝ) + 1 := rfl
    rw [h1, Real.Gamma_add_one (by norm_num : (3 : ℝ) / 2 ≠ 0)]
    have h2 : (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h2, Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq]
    ring
  simp only [Fintype.card_fin, Nat.cast_ofNat, hgamma]
  have hsqrt_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hrat : √Real.pi ^ 3 / (3 / 4 * √Real.pi) = 4 / 3 * Real.pi := by
    have hsq : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi
    have hcube : √Real.pi ^ 3 = Real.pi * √Real.pi := by
      calc √Real.pi ^ 3 = √Real.pi ^ 2 * √Real.pi := by ring
        _ = Real.pi * √Real.pi := by rw [hsq]
    rw [hcube]
    field_simp [hsqrt_ne]
  rw [hrat, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 3)]
  congr 1
  ring

/-- The 3D Lebesgue measure of a closed unit ball in `ℝ³` is `(4 / 3) * π`. -/
theorem volume_closedBall_three_one (c : EuclideanSpace ℝ (Fin 3)) :
    volume (Metric.closedBall c 1) = ENNReal.ofReal (4 / 3 * Real.pi) := by
  rw [volume_closedBall_three c zero_le_one]
  norm_num

/-- The 4D Lebesgue measure of a closed ball of radius `r ≥ 0` in `ℝ⁴` is `(1 / 2) * r^4 * π^2`. -/
theorem volume_closedBall_four (c : EuclideanSpace ℝ (Fin 4)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall c r) = ENNReal.ofReal (1 / 2 * r ^ 4 * Real.pi ^ 2) := by
  rw [EuclideanSpace.volume_closedBall]
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hgamma : Real.Gamma ((4 : ℝ) / 2 + 1) = 2 := by
    have : (4 : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]
    norm_num
  simp only [Fintype.card_fin, Nat.cast_ofNat, hgamma]
  have hpow : √Real.pi ^ 4 = Real.pi ^ 2 := by
    calc √Real.pi ^ 4 = (√Real.pi ^ 2) ^ 2 := by ring
      _ = Real.pi ^ 2 := by rw [Real.sq_sqrt hpi]
  rw [hpow, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 4)]
  congr 1
  ring

/-- The 4D Lebesgue measure of a closed unit ball in `ℝ⁴` is `π^2 / 2`. -/
theorem volume_closedBall_four_one (c : EuclideanSpace ℝ (Fin 4)) :
    volume (Metric.closedBall c 1) = ENNReal.ofReal (Real.pi ^ 2 / 2) := by
  rw [volume_closedBall_four c zero_le_one]
  congr 1
  ring

/-- For a pairwise-disjoint collection of closed unit balls in `ℝ^d` (`d ≥ 1`), the volume of
their union equals `Y.card` times the volume of a single unit ball. -/
theorem volume_unionClosedBalls_pairwiseDisjoint {d : ℕ} [NeZero d]
    (Y : Finset (EuclideanSpace ℝ (Fin d)))
    (hdisj : (Y : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
      (fun x => Metric.closedBall x 1)) :
    volume (unionClosedBalls Y 1) =
      (Y.card : ENNReal) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  unfold unionClosedBalls
  rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_closedBall)]
  have htrans : ∀ x : EuclideanSpace ℝ (Fin d),
      volume (Metric.closedBall x 1) = volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    fun x => by
      rw [volume_closedBall_eq_pow_mul x zero_le_one]
      simp
  simp only [htrans, Finset.sum_const, nsmul_eq_mul]

/-- Classical upper bound in every dimension `d ≥ 1`: every valid covering ratio for
congruent unit balls in `ℝ^d` satisfies `c ≤ 1 / 2^d`, witnessed by finite `δ`-nets of centers in
`B̄(0, 1)` (whose closed unit balls pairwise contain the origin and cover `B̄(0, 2 - δ)`). -/
theorem unitBallCoveringRatio_le_inv_two_pow {d : ℕ} [NeZero d] {c : ℝ}
    (hc : UnitBallCoveringRatio d c) :
    c ≤ 1 / (2 : ℝ) ^ d := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  by_contra hgt
  push Not at hgt
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hc_pos : 0 < c := lt_trans (div_pos one_pos h2d_pos) hgt
  have h2dc_gt : 1 < c * (2 : ℝ) ^ d := by
    have := (div_lt_iff₀ h2d_pos).mp hgt
    linarith
  -- Choose δ ∈ (0, 1) small enough that (2 - δ)^d * c > 1 by continuity at δ = 0.
  have hcont : Continuous (fun t : ℝ => c * (2 - t) ^ d) := by fun_prop
  have hnhds : ∀ᶠ t in nhds (0 : ℝ), 1 < c * (2 - t) ^ d := by
    have hopen : IsOpen {t : ℝ | 1 < c * (2 - t) ^ d} :=
      isOpen_lt continuous_const hcont
    exact hopen.mem_nhds (by simpa using h2dc_gt)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨η, hη_pos, hη⟩ := hnhds
  let δ : ℝ := min (1 / 2) (η / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hη_pos)
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_lt_η : dist δ 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη_pos)
  have hpow_gt : 1 < c * (2 - δ) ^ d := hη hδ_lt_η
  -- Cover B̄(0, 1) by finitely many open balls of radius δ centered in B̄(0, 1).
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isCompact_closedBall 0 1
  obtain ⟨X, hXsub, hXcov⟩ := hcomp.elim_nhds_subcover (fun x => Metric.ball x δ)
    (fun x _ => Metric.ball_mem_nhds x hδ_pos)
  obtain ⟨Y, hYX, hdisj, hvol⟩ := hc X
  have hYcard_le : Y.card ≤ 1 := by
    by_contra hcard
    push Not at hcard
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
    have hd_gt : 2 < dist a b := (disjoint_closedBall_one_iff a b).mp (hdisj ha hb hab)
    have ha1 : dist a 0 ≤ 1 := Metric.mem_closedBall.mp (hXsub a (hYX ha))
    have hb1 : dist b 0 ≤ 1 := Metric.mem_closedBall.mp (hXsub b (hYX hb))
    have htri : dist a b ≤ dist a 0 + dist 0 b := dist_triangle a 0 b
    have hsym : dist 0 b = dist b 0 := dist_comm 0 b
    linarith
  let v1 : ENNReal := volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hv1_pos : 0 < v1 := volume_closedBall_one_pos
  have hv1_ne_top : v1 ≠ ⊤ := volume_closedBall_one_ne_top
  have hYvol_le : volume (unionClosedBalls Y 1) ≤ v1 := by
    rw [volume_unionClosedBalls_pairwiseDisjoint Y hdisj]
    have h1 : (Y.card : ENNReal) ≤ 1 := by exact_mod_cast hYcard_le
    calc
      (Y.card : ENNReal) * v1 ≤ 1 * v1 := by gcongr
      _ = v1 := one_mul _
  -- The union of closed unit balls centered at X covers B̄(0, 2 - δ).
  have hcov2 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 - δ) ⊆ unionClosedBalls X 1 := by
    intro p hp
    have hp_norm : ‖p‖ ≤ 2 - δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
    by_cases hp1 : ‖p‖ ≤ 1
    · have hp_mem : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hp1
      rcases Set.mem_iUnion₂.mp (hXcov hp_mem) with ⟨x, hxX, hpx⟩
      have hdist : dist p x ≤ 1 := (Metric.mem_ball.mp hpx).le.trans hδ_lt_one.le
      exact Set.mem_iUnion₂.mpr ⟨x, hxX, Metric.mem_closedBall.mpr hdist⟩
    · push Not at hp1
      have hp_pos : 0 < ‖p‖ := lt_trans zero_lt_one hp1
      let q : EuclideanSpace ℝ (Fin d) := ‖p‖⁻¹ • p
      have hq_norm : ‖q‖ = 1 := by
        simp only [q, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le),
          inv_mul_cancel₀ hp_pos.ne']
      have hq_mem : q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simp [Metric.mem_closedBall, dist_zero_right, hq_norm]
      rcases Set.mem_iUnion₂.mp (hXcov hq_mem) with ⟨x, hxX, hqx⟩
      have hpq : dist p q = ‖p‖ - 1 := by
        rw [dist_eq_norm]
        have hsub : p - q = (1 - ‖p‖⁻¹) • p := by
          simp only [q, sub_smul, one_smul]
        have hcoeff_nn : 0 ≤ 1 - ‖p‖⁻¹ := by
          have : ‖p‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le
          linarith
        rw [hsub, norm_smul, Real.norm_of_nonneg hcoeff_nn, sub_mul, one_mul,
          inv_mul_cancel₀ hp_pos.ne']
      have hqx_lt : dist q x < δ := Metric.mem_ball.mp hqx
      have htri : dist p x ≤ dist p q + dist q x := dist_triangle p q x
      exact Set.mem_iUnion₂.mpr ⟨x, hxX, Metric.mem_closedBall.mpr (by linarith)⟩
  have hXvol_ge : ENNReal.ofReal ((2 - δ) ^ d) * v1 ≤ volume (unionClosedBalls X 1) := by
    rw [← volume_closedBall_eq_pow_mul 0 (by linarith : 0 ≤ 2 - δ)]
    exact measure_mono hcov2
  have hle_enn : ENNReal.ofReal (c * (2 - δ) ^ d) * v1 ≤ 1 * v1 := by
    rw [one_mul, ENNReal.ofReal_mul hc_pos.le, mul_assoc]
    calc
      ENNReal.ofReal c * (ENNReal.ofReal ((2 - δ) ^ d) * v1)
          ≤ ENNReal.ofReal c * volume (unionClosedBalls X 1) := by gcongr
      _ ≤ volume (unionClosedBalls Y 1) := hvol
      _ ≤ v1 := hYvol_le
  have hle_one : ENNReal.ofReal (c * (2 - δ) ^ d) ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    exact (ENNReal.mul_le_mul_iff_left hv1_pos.ne' hv1_ne_top).mp hle_enn
  have hle_real : c * (2 - δ) ^ d ≤ 1 :=
    (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle_one
  linarith

/-- Every valid covering ratio for unit balls in `ℝ^d` (`d ≥ 1`) is bounded above by `1 / 2^d`. -/
theorem bddAbove_unitBallCoveringRatio (d : ℕ) [NeZero d] :
    BddAbove {c : ℝ | UnitBallCoveringRatio d c} :=
  ⟨1 / (2 : ℝ) ^ d, fun _ hc => unitBallCoveringRatio_le_inv_two_pow hc⟩

/-- Classical upper bound on Radó's covering constant in every dimension `d ≥ 1`:
`f(B^d) ≤ 1 / 2^d`. -/
theorem radoUnitBallConstant_le_inv_two_pow (d : ℕ) [NeZero d] :
    radoUnitBallConstant d ≤ 1 / (2 : ℝ) ^ d := by
  refine csSup_le ?_ (fun _ hc => unitBallCoveringRatio_le_inv_two_pow hc)
  refine ⟨0, fun X => ⟨∅, Finset.empty_subset X, by simp, by simp⟩⟩

/-- Any valid unit-ball covering ratio `c` is a lower bound on `f(B^d)`. -/
theorem le_radoUnitBallConstant {d : ℕ} [NeZero d] {c : ℝ}
    (hc : UnitBallCoveringRatio d c) :
    c ≤ radoUnitBallConstant d :=
  le_csSup (bddAbove_unitBallCoveringRatio d) hc

/-- Scaling invariance: any valid unit-ball covering ratio `c` holds for congruent closed balls
of any radius `r > 0` in `ℝ^d`. -/
theorem unitBallCoveringRatio_closedBalls_of_pos {d : ℕ} {c r : ℝ} (hr : 0 < r)
    (hc : UnitBallCoveringRatio d c) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ Y ⊆ X,
      (Y : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint (fun x => Metric.closedBall x r) ∧
      ENNReal.ofReal c * volume (unionClosedBalls X r) ≤ volume (unionClosedBalls Y r) := by
  let invScale : EuclideanSpace ℝ (Fin d) ↪ EuclideanSpace ℝ (Fin d) :=
    ⟨fun x => r⁻¹ • x, fun x y hxy => by
      have := congr_arg (fun z => r • z) hxy
      simpa [smul_smul, mul_inv_cancel₀ hr.ne'] using this⟩
  let X' : Finset (EuclideanSpace ℝ (Fin d)) := X.map invScale
  obtain ⟨Y', hY'X', hdisj', hvol'⟩ := hc X'
  let scale : EuclideanSpace ℝ (Fin d) ↪ EuclideanSpace ℝ (Fin d) :=
    ⟨fun x => r • x, fun x y hxy => by
      have := congr_arg (fun z => r⁻¹ • z) hxy
      simpa [smul_smul, inv_mul_cancel₀ hr.ne'] using this⟩
  have hscale_inv : ∀ x : EuclideanSpace ℝ (Fin d), scale (invScale x) = x := fun x => by
    change r • (r⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let Y : Finset (EuclideanSpace ℝ (Fin d)) := Y'.map scale
  have hYX : Y ⊆ X := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
    rcases Finset.mem_map.mp (hY'X' hy') with ⟨x, hx, rfl⟩
    simpa [hscale_inv] using hx
  have hsmul_union : ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
      unionClosedBalls (S.map scale) r = r • unionClosedBalls S 1 := by
    intro S
    ext p
    simp only [unionClosedBalls, Set.mem_iUnion, Finset.mem_map, Set.mem_smul_set]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, hp⟩
      refine ⟨r⁻¹ • p, ⟨s, hs, ?_⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : r⁻¹ • p - s = r⁻¹ • (p - r • s) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
        rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← dist_eq_norm]
        have hp' : dist p (r • s) ≤ r := Metric.mem_closedBall.mp hp
        calc r⁻¹ * dist p (r • s) ≤ r⁻¹ * r := by gcongr
          _ = 1 := inv_mul_cancel₀ hr.ne'
      · simp [smul_smul, mul_inv_cancel₀ hr.ne']
    · rintro ⟨q, ⟨s, hs, hq⟩, rfl⟩
      refine ⟨scale s, ⟨s, hs, rfl⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      change ‖r • q - r • s‖ ≤ r
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, ← dist_eq_norm]
      have hq' : dist q s ≤ 1 := Metric.mem_closedBall.mp hq
      calc r * dist q s ≤ r * 1 := by gcongr
        _ = r := mul_one r
  have hXeq : X'.map scale = X := by
    ext x
    simp only [Finset.mem_map, X']
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simpa [hscale_inv] using hz
    · intro hx
      exact ⟨invScale x, ⟨x, hx, rfl⟩, hscale_inv x⟩
  have hdisj : (Y : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
      (fun x => Metric.closedBall x r) := by
    intro a ha b hb hab
    rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
    have hab' : a' ≠ b' := fun h => hab (congr_arg scale h)
    have hgt1 : 2 < dist a' b' := (disjoint_closedBall_one_iff a' b').mp (hdisj' ha' hb' hab')
    rw [Function.onFun, disjoint_closedBall_iff]
    change 2 * r < dist (r • a') (r • b')
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, ← dist_eq_norm]
    nlinarith
  have hvol : ENNReal.ofReal c * volume (unionClosedBalls X r) ≤ volume (unionClosedBalls Y r) := by
    have h1 : unionClosedBalls X r = r • unionClosedBalls X' 1 := by
      rw [← hXeq, hsmul_union]
    have h2 : unionClosedBalls Y r = r • unionClosedBalls Y' 1 := hsmul_union Y'
    rw [h1, h2, Measure.addHaar_smul, Measure.addHaar_smul]
    rw [mul_left_comm]
    exact mul_le_mul_right hvol' _
  exact ⟨Y, hYX, hdisj, hvol⟩

/-- Open-ball version in every dimension `d ≥ 1`: any valid unit-ball covering ratio `c` holds
verbatim for finite collections of congruent open balls of radius `r > 0`. -/
theorem unitBallCoveringRatio_openBalls_of_pos {d : ℕ} [NeZero d] {c r : ℝ} (hr : 0 < r)
    (hc : UnitBallCoveringRatio d c) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ Y ⊆ X,
      (Y : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint (fun x => Metric.ball x r) ∧
      ENNReal.ofReal c * volume (unionOpenBalls X r) ≤ volume (unionOpenBalls Y r) := by
  obtain ⟨Y, hYX, hdisj, hvol⟩ := unitBallCoveringRatio_closedBalls_of_pos hr hc X
  refine ⟨Y, hYX, ?_, ?_⟩
  · intro a ha b hb hab
    exact (hdisj ha hb hab).mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  · rw [← TruthMines.RadoDiskCovering.volume_unionClosedBalls_eq_unionOpenBalls X r,
      ← TruthMines.RadoDiskCovering.volume_unionClosedBalls_eq_unionOpenBalls Y r]
    exact hvol

end TruthMines.RadoBallCovering
