module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Insert
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# General-Dimension Radó Unit-Ball Covering, Voronoi Homothety, and Blichfeldt Lattice Counting

Dimension-generic (`d : ℕ`) foundations for Radó's covering problem on congruent Euclidean balls
shared across `TruthMines.RadoDiskCovering`, `TruthMines.RadoBallCovering`, and
`TruthMines.RadoLatticeCovering`:

* **Finite ball unions and Radó covering constants** (`unionClosedBalls`, `unionOpenBalls`,
  `UnitBallCoveringRatio`, `radoUnitBallConstant`, compactness upper bound
  `radoUnitBallConstant_le_inv_two_pow : f(B^d) ≤ 1 / 2^d`, scaling invariance, and open/closed
  ball equivalence).
* **Conflict-graph edge-deletion independent sets** (`exists_indep_card_add_edges_ge`).
* **Tie-broken Borel Voronoi partition, radial homothety, and outer-shell measure bound**
  (`voronoiCell`, `volume_unionClosedBalls_homothety`, `volume_outerShell_le`).
* **Blichfeldt fundamental parallelepiped and sum-lintegral lattice-counting identity**
  (`intVec`, `fundCell`, `exists_finset_box_covering`, `lintegral_lattice_count_eq_volume`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.RadoCovering

open MeasureTheory Set Finset Function
open scoped Pointwise

/-! ## Finite Ball Unions and General-Dimension Radó Covering Constants -/

/-- Union of closed Euclidean balls of radius `r` centered at `X`. -/
def unionClosedBalls {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ c ∈ X, Metric.closedBall c r

/-- Union of open Euclidean balls of radius `r` centered at `X`. -/
def unionOpenBalls {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ c ∈ X, Metric.ball c r

/-- Measurability of `unionClosedBalls`. -/
theorem measurableSet_unionClosedBalls {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    MeasurableSet (unionClosedBalls X r) :=
  Finset.measurableSet_biUnion X (fun _ _ => measurableSet_closedBall)

/-- Measurability of `unionOpenBalls`. -/
theorem measurableSet_unionOpenBalls {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    MeasurableSet (unionOpenBalls X r) :=
  Finset.measurableSet_biUnion X (fun _ _ => measurableSet_ball)

/-- `unionClosedBalls` is bounded. -/
theorem isBounded_unionClosedBalls {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    Bornology.IsBounded (unionClosedBalls X r) := by
  induction X using Finset.induction_on with
  | empty =>
    simp [unionClosedBalls]
  | insert a s _ ih =>
    have heq : unionClosedBalls (insert a s) r = Metric.closedBall a r ∪ unionClosedBalls s r := by
      simp [unionClosedBalls]
    rw [heq]
    exact Metric.isBounded_closedBall.union ih

/-- `unionClosedBalls` has finite Lebesgue measure. -/
theorem volume_unionClosedBalls_lt_top {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    volume (unionClosedBalls X r) < ⊤ :=
  (isBounded_unionClosedBalls X r).measure_lt_top

/-- In any dimension `d ≥ 1`, `unionClosedBalls` and `unionOpenBalls` have the same volume,
since each boundary sphere has measure zero. -/
theorem volume_unionClosedBalls_eq_unionOpenBalls {d : ℕ} [NeZero d]
    (X : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    volume (unionClosedBalls X r) = volume (unionOpenBalls X r) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    let idx : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    refine ⟨⟨0, EuclideanSpace.single idx 1, ?_⟩⟩
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin d) => v idx) h
    simp [idx] at h0
  apply le_antisymm
  · have hsub : unionClosedBalls X r ⊆ unionOpenBalls X r ∪ ⋃ c ∈ X, Metric.sphere c r := by
      intro p hp
      rcases Set.mem_iUnion₂.mp hp with ⟨c, hc, hpc⟩
      rw [Metric.mem_closedBall] at hpc
      rcases lt_or_eq_of_le hpc with hlt | heq
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨c, hc, hlt⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨c, hc, heq⟩)
    calc
      volume (unionClosedBalls X r)
          ≤ volume (unionOpenBalls X r ∪ ⋃ c ∈ X, Metric.sphere c r) := measure_mono hsub
      _ ≤ volume (unionOpenBalls X r) + volume (⋃ c ∈ X, Metric.sphere c r) := measure_union_le _ _
      _ = volume (unionOpenBalls X r) + 0 := by
          congr 1
          refine le_antisymm ?_ bot_le
          calc
            volume (⋃ c ∈ X, Metric.sphere c r)
                ≤ ∑ c ∈ X, volume (Metric.sphere c r) := measure_biUnion_finset_le X _
            _ = 0 := by simp [Measure.addHaar_sphere]
      _ = volume (unionOpenBalls X r) := add_zero _
  · exact measure_mono (Set.iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall)

/-- Translation invariance of Lebesgue measure on `ℝ^d` under right-addition images. -/
theorem volume_image_add_right {d : ℕ} (s : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) :
    volume ((fun x => x + a) '' s) = volume s := by
  have heq : (fun x => x + a) '' s = (fun y => y + (-a)) ⁻¹' s := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨y + (-a), hy, by abel⟩
  rw [heq, measure_preimage_add_right]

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
  · rw [← volume_unionClosedBalls_eq_unionOpenBalls X r,
      ← volume_unionClosedBalls_eq_unionOpenBalls Y r]
    exact hvol


/-! ## Edge-Deletion Independent-Set Lemma -/

/-- If `E` covers every colliding pair of distinct vertices in `V` (in at least one orientation),
then deleting at most one endpoint per edge in `E` leaves an independent subset `I ⊆ V` with
`V.card ≤ I.card + E.card`. -/
theorem exists_indep_card_add_edges_ge {α : Type*} [DecidableEq α]
    (adj : α → α → Prop) (V : Finset α) (E : Finset (α × α))
    (hcover : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → adj u v → (u, v) ∈ E ∨ (v, u) ∈ E) :
    ∃ I ⊆ V, (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ adj u v) ∧ V.card ≤ I.card + E.card := by
  classical
  induction E using Finset.induction_on generalizing V with
  | empty =>
    refine ⟨V, Finset.Subset.rfl, ?_, by simp⟩
    intro u hu v hv huv hadj
    rcases hcover u hu v hv huv hadj with h | h <;> exact absurd h (Finset.notMem_empty _)
  | @insert e E' he ih =>
    rcases e with ⟨a, b⟩
    by_cases ha : a ∈ V
    · let V' : Finset α := V.erase a
      have hcover' : ∀ u ∈ V', ∀ v ∈ V', u ≠ v → adj u v → (u, v) ∈ E' ∨ (v, u) ∈ E' := by
        intro u hu v hv huv hadj
        have hua : u ≠ a := (Finset.mem_erase.mp hu).1
        have hva : v ≠ a := (Finset.mem_erase.mp hv).1
        have huV : u ∈ V := (Finset.mem_erase.mp hu).2
        have hvV : v ∈ V := (Finset.mem_erase.mp hv).2
        rcases hcover u huV v hvV huv hadj with h | h
        · rcases Finset.mem_insert.mp h with hpair | hmem
          · exact absurd (congr_arg Prod.fst hpair) hua
          · exact Or.inl hmem
        · rcases Finset.mem_insert.mp h with hpair | hmem
          · exact absurd (congr_arg Prod.fst hpair) hva
          · exact Or.inr hmem
      obtain ⟨I, hIV', hindep, hcard⟩ := ih V' hcover'
      refine ⟨I, hIV'.trans (Finset.erase_subset a V), hindep, ?_⟩
      have hVcard : V.card = V'.card + 1 := (Finset.card_erase_add_one ha).symm
      rw [hVcard, Finset.card_insert_of_notMem he]
      omega
    · have hcover' : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → adj u v → (u, v) ∈ E' ∨ (v, u) ∈ E' := by
        intro u hu v hv huv hadj
        rcases hcover u hu v hv huv hadj with h | h
        · rcases Finset.mem_insert.mp h with hpair | hmem
          · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
            exact absurd hu ha
          · exact Or.inl hmem
        · rcases Finset.mem_insert.mp h with hpair | hmem
          · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
            exact absurd hv ha
          · exact Or.inr hmem
      obtain ⟨I, hIV, hindep, hcard⟩ := ih V hcover'
      refine ⟨I, hIV, hindep, ?_⟩
      rw [Finset.card_insert_of_notMem he]
      omega


/-! ## Tie-Broken Voronoi Partition, Radial Homothety, and Outer-Shell Bound -/

/-- Tie-broken Voronoi cell of center `c i` inside the closed unit ball `B̄(c i, 1)`:
points `p ∈ B̄(c i, 1)` for which `i` is the smallest index minimizing `dist p (c j)`. -/
def voronoiCell {d n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall (c i) 1 ∩
    (⋂ j : Fin n, if j < i then {p | dist p (c i) < dist p (c j)}
                  else {p | dist p (c i) ≤ dist p (c j)})

/-- Membership characterization of `voronoiCell`. -/
theorem mem_voronoiCell_iff {d n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n)
    (p : EuclideanSpace ℝ (Fin d)) :
    p ∈ voronoiCell c i ↔
      dist p (c i) ≤ 1 ∧
      (∀ j : Fin n, j < i → dist p (c i) < dist p (c j)) ∧
      (∀ j : Fin n, ¬ j < i → dist p (c i) ≤ dist p (c j)) := by
  simp only [voronoiCell, Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_iInter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j hlt => ?_, fun j hnot => ?_⟩
    · have := h2 j
      simpa [hlt] using this
    · have := h2 j
      simpa [hnot] using this
  · rintro ⟨h1, hlt, hge⟩
    refine ⟨h1, fun j => ?_⟩
    by_cases h : j < i
    · simpa [h] using hlt j h
    · simpa [h] using hge j h

/-- Every point of `voronoiCell c i` attains the minimum distance to `{c j}` at `c i`. -/
theorem dist_le_of_mem_voronoiCell {d n : ℕ} {c : Fin n → EuclideanSpace ℝ (Fin d)}
    {i : Fin n} {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ voronoiCell c i) (j : Fin n) :
    dist p (c i) ≤ dist p (c j) := by
  rcases (mem_voronoiCell_iff c i p).mp hp with ⟨_, hlt, hge⟩
  by_cases h : j < i
  · exact (hlt j h).le
  · exact hge j h

/-- Each tie-broken Voronoi cell is Borel measurable. -/
theorem measurableSet_voronoiCell {d n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    MeasurableSet (voronoiCell c i) := by
  refine measurableSet_closedBall.inter (MeasurableSet.iInter fun j => ?_)
  split_ifs
  · exact (isOpen_lt (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)).measurableSet
  · exact (isClosed_le (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)).measurableSet

/-- Distinct tie-broken Voronoi cells are pairwise disjoint. -/
theorem pairwise_disjoint_voronoiCell {d n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin d)) :
    Pairwise (Disjoint on voronoiCell c) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro p hpi hpj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h1 : dist p (c j) < dist p (c i) := ((mem_voronoiCell_iff c j p).mp hpj).2.1 i hlt
    have h2 : dist p (c i) ≤ dist p (c j) := dist_le_of_mem_voronoiCell hpi j
    linarith
  · have h1 : dist p (c i) < dist p (c j) := ((mem_voronoiCell_iff c i p).mp hpi).2.1 j hgt
    have h2 : dist p (c j) ≤ dist p (c i) := dist_le_of_mem_voronoiCell hpj i
    linarith

/-- The union of all tie-broken Voronoi cells equals the union of the closed unit balls. -/
theorem iUnion_voronoiCell_eq {d n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin d)) :
    (⋃ i : Fin n, voronoiCell c i) = ⋃ i : Fin n, Metric.closedBall (c i) 1 := by
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, ((mem_voronoiCell_iff c i p).mp hi).1⟩
  · rintro ⟨i₀, hi₀⟩
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    obtain ⟨k, _, hkmin⟩ := Finset.exists_min_image Finset.univ (fun j : Fin n => dist p (c j)) hne
    let S : Finset (Fin n) := Finset.univ.filter (fun j => dist p (c j) = dist p (c k))
    have hSne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩⟩
    let i : Fin n := S.min' hSne
    have hiS : i ∈ S := Finset.min'_mem S hSne
    have hi_eq : dist p (c i) = dist p (c k) := (Finset.mem_filter.mp hiS).2
    refine ⟨i, (mem_voronoiCell_iff c i p).mpr ⟨?_, ?_, ?_⟩⟩
    · rw [hi_eq]
      exact (hkmin i₀ (Finset.mem_univ i₀)).trans (Metric.mem_closedBall.mp hi₀)
    · intro j hji
      have hle : dist p (c i) ≤ dist p (c j) := by
        rw [hi_eq]
        exact hkmin j (Finset.mem_univ j)
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.symm.trans hi_eq⟩
      have hij : i ≤ j := Finset.min'_le S j hjS
      exact not_lt_of_ge hij hji
    · intro j _
      rw [hi_eq]
      exact hkmin j (Finset.mem_univ j)

/-- Key geometric contraction: for any `r ∈ [0, 1]`, the homothety `p ↦ c i + r • (p - c i)`
maps `voronoiCell c i` into `voronoiCell c i ∩ Metric.closedBall (c i) r`. -/
theorem homothety_maps_voronoiCell_subset {d n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (fun p => r • p + (1 - r) • c i) '' voronoiCell c i ⊆
      voronoiCell c i ∩ Metric.closedBall (c i) r := by
  rintro _ ⟨p, hp, rfl⟩
  set q : EuclideanSpace ℝ (Fin d) := r • p + (1 - r) • c i
  have hqc : dist q (c i) = r * dist p (c i) := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : q - c i = r • (p - c i) := by
      simp only [q]
      module
    rw [hsub, norm_smul, Real.norm_of_nonneg hr0]
  have hpq : dist p q = (1 - r) * dist p (c i) := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : p - q = (1 - r) • (p - c i) := by
      simp only [q]
      module
    rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr1)]
  rcases (mem_voronoiCell_iff c i p).mp hp with ⟨hp1, hlt, hge⟩
  have hqr : dist q (c i) ≤ r := by
    rw [hqc]
    nlinarith
  refine ⟨(mem_voronoiCell_iff c i q).mpr ⟨hqr.trans hr1, ?_, ?_⟩, hqr⟩
  · intro j hji
    have htri : dist p (c j) ≤ dist p q + dist q (c j) := dist_triangle p q (c j)
    have hstrict := hlt j hji
    linarith
  · intro j hjnot
    have htri : dist p (c j) ≤ dist p q + dist q (c j) := dist_triangle p q (c j)
    have hweak := hge j hjnot
    linarith

/-- **General-Dimension Voronoi Homothety Theorem**: For every dimension `d`, every finite set
`X ⊂ ℝ^d`, and every `r ∈ [0, 1]`,
`ENNReal.ofReal (r ^ d) * volume (unionClosedBalls X 1) ≤ volume (unionClosedBalls X r)`. -/
theorem volume_unionClosedBalls_homothety {d : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ENNReal.ofReal (r ^ d) * volume (unionClosedBalls X 1) ≤ volume (unionClosedBalls X r) := by
  let e := X.equivFin
  let c : Fin X.card → EuclideanSpace ℝ (Fin d) := fun i => (e.symm i).1
  have hU : ∀ s : ℝ, unionClosedBalls X s = ⋃ i : Fin X.card, Metric.closedBall (c i) s := by
    intro s
    ext p
    simp only [unionClosedBalls, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨x, hx, hpx⟩
      refine ⟨e ⟨x, hx⟩, ?_⟩
      simpa [c] using hpx
    · rintro ⟨i, hi⟩
      exact ⟨(e.symm i).1, (e.symm i).2, hi⟩
  rw [hU 1, hU r, ← iUnion_voronoiCell_eq c]
  have hdisj := pairwise_disjoint_voronoiCell c
  have hmeas := measurableSet_voronoiCell c
  rw [measure_iUnion hdisj hmeas]
  have hUr_decomp : (⋃ i : Fin X.card, Metric.closedBall (c i) r) =
      ⋃ i : Fin X.card, (voronoiCell c i ∩ Metric.closedBall (c i) r) := by
    ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      have hp1 : p ∈ ⋃ i : Fin X.card, Metric.closedBall (c i) 1 :=
        Set.mem_iUnion.mpr ⟨j, Metric.closedBall_subset_closedBall hr1 hj⟩
      rw [← iUnion_voronoiCell_eq c] at hp1
      rcases Set.mem_iUnion.mp hp1 with ⟨i, hi⟩
      exact ⟨i, hi, (dist_le_of_mem_voronoiCell hi j).trans hj⟩
    · rintro ⟨i, _, hi⟩
      exact ⟨i, hi⟩
  rw [hUr_decomp]
  have hdisj_r : Pairwise (Disjoint on fun i : Fin X.card =>
      voronoiCell c i ∩ Metric.closedBall (c i) r) := fun i j hij =>
    (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
  rw [measure_iUnion hdisj_r (fun i => (hmeas i).inter measurableSet_closedBall)]
  simp_rw [tsum_fintype]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hsub := homothety_maps_voronoiCell_subset c i hr0 hr1
  have himg : volume ((fun p => r • p + (1 - r) • c i) '' voronoiCell c i) =
      ENNReal.ofReal (r ^ d) * volume (voronoiCell c i) := by
    have hcomp : (fun p => r • p + (1 - r) • c i) '' voronoiCell c i =
        (fun q => q + (1 - r) • c i) '' (r • voronoiCell c i) := by
      ext y
      simp only [Set.mem_image, Set.mem_smul_set]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨r • p, ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, rfl⟩
    rw [hcomp, volume_image_add_right, Measure.addHaar_smul]
    have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
      simp
    rw [hfinrank, abs_of_nonneg (pow_nonneg hr0 d)]
  rw [← himg]
  exact measure_mono hsub

/-- Outer-shell volume bound in general dimension `d ≥ 1`: for every `r ∈ [0, 1]`,
`volume (unionClosedBalls X 1 \ unionOpenBalls X r) ≤ ENNReal.ofReal (1 - r ^ d) * volume (unionClosedBalls X 1)`. -/
theorem volume_outerShell_le {d : ℕ} [NeZero d]
    (X : Finset (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    volume (unionClosedBalls X 1 \ unionOpenBalls X r) ≤
      ENNReal.ofReal (1 - r ^ d) * volume (unionClosedBalls X 1) := by
  have hsub : unionOpenBalls X r ⊆ unionClosedBalls X 1 :=
    Set.iUnion₂_mono fun _ _ =>
      Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr1)
  have hfin : volume (unionOpenBalls X r) ≠ ⊤ := by
    rw [← volume_unionClosedBalls_eq_unionOpenBalls]
    exact (volume_unionClosedBalls_lt_top X r).ne
  rw [measure_sdiff hsub (measurableSet_unionOpenBalls X r).nullMeasurableSet hfin]
  rw [← volume_unionClosedBalls_eq_unionOpenBalls]
  have hhom := volume_unionClosedBalls_homothety X hr0 hr1
  have hrpow_le : r ^ d ≤ 1 := pow_le_one₀ hr0 hr1
  have hadd : ENNReal.ofReal (1 - r ^ d) * volume (unionClosedBalls X 1) +
      ENNReal.ofReal (r ^ d) * volume (unionClosedBalls X 1) = volume (unionClosedBalls X 1) := by
    rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr hrpow_le) (pow_nonneg hr0 d)]
    simp
  calc
    volume (unionClosedBalls X 1) - volume (unionClosedBalls X r)
        ≤ volume (unionClosedBalls X 1) -
            ENNReal.ofReal (r ^ d) * volume (unionClosedBalls X 1) := tsub_le_tsub_left hhom _
    _ = ENNReal.ofReal (1 - r ^ d) * volume (unionClosedBalls X 1) := by
          have hsub_eq : volume (unionClosedBalls X 1) -
              ENNReal.ofReal (r ^ d) * volume (unionClosedBalls X 1) =
              (ENNReal.ofReal (1 - r ^ d) * volume (unionClosedBalls X 1) +
                ENNReal.ofReal (r ^ d) * volume (unionClosedBalls X 1)) -
              ENNReal.ofReal (r ^ d) * volume (unionClosedBalls X 1) := by
            rw [hadd]
          rw [hsub_eq]
          exact ENNReal.add_sub_cancel_right
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_unionClosedBalls_lt_top X 1).ne)


/-! ## Blichfeldt Fundamental Parallelepiped and Lattice-Counting Identity -/

/-- The half-open unit cube `[0, 1)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, 0 ≤ x k ∧ x k < 1}

/-- The closed unit cube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def closedUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, 0 ≤ x k ∧ x k ≤ 1}

/-- The open unit cube `(0, 1)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def openUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, 0 < x k ∧ x k < 1}

/-- Embed an integer lattice coordinate `z : Fin d → ℤ` into `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def intVec {d : ℕ} (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun k => (z k : ℝ))

@[simp]
theorem intVec_apply {d : ℕ} (z : Fin d → ℤ) (k : Fin d) :
    intVec z k = (z k : ℝ) := rfl

/-- The half-open fundamental parallelepiped `L '' [0, 1)^d` of an invertible linear map `L`. -/
def fundCell {d : ℕ} (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  L '' unitCube d

theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) := by
  have heq : unitCube d = ⋂ k : Fin d,
      {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x k} ∩ {x : EuclideanSpace ℝ (Fin d) | x k < 1} := by
    ext x
    simp [unitCube]
  rw [heq]
  refine MeasurableSet.iInter fun k => ?_
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => x k) :=
    PiLp.continuous_apply 2 (fun _ => ℝ) k
  exact (isClosed_le continuous_const hcont).measurableSet.inter
    (isOpen_lt hcont continuous_const).measurableSet

theorem measurableSet_fundCell {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (fundCell L) := by
  have heq : fundCell L = L.symm ⁻¹' unitCube d := by
    ext y
    simp only [fundCell, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨L.symm y, hy, by simp⟩
  rw [heq]
  exact (measurableSet_unitCube d).preimage L.symm.continuous.measurable

/-- `closedUnitCube d` equals the parallelepiped of the standard orthonormal basis of `ℝ^d`. -/
theorem closedUnitCube_eq_parallelepiped (d : ℕ) :
    closedUnitCube d = parallelepiped (EuclideanSpace.basisFun (Fin d) ℝ) := by
  ext x
  simp only [closedUnitCube, parallelepiped, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
  constructor
  · intro hx
    refine ⟨fun k => x k, ⟨fun k => (hx k).1, fun k => (hx k).2⟩, ?_⟩
    ext k
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩ k
    have hk : (∑ i : Fin d, t i • (EuclideanSpace.basisFun (Fin d) ℝ) i) k = t k := by
      simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
    rw [hk]
    exact ⟨ht0 k, ht1 k⟩

theorem volume_unitCube_le_one (d : ℕ) : volume (unitCube d) ≤ 1 := by
  have hsub : unitCube d ⊆ closedUnitCube d := fun x hx k => ⟨(hx k).1, (hx k).2.le⟩
  calc
    volume (unitCube d) ≤ volume (closedUnitCube d) := measure_mono hsub
    _ = volume (parallelepiped (EuclideanSpace.basisFun (Fin d) ℝ)) := by
          rw [closedUnitCube_eq_parallelepiped]
    _ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).volume_parallelepiped

theorem volume_fundCell_le {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    volume (fundCell L) ≤ ENNReal.ofReal |LinearMap.det L.toLinearMap| := by
  unfold fundCell
  have himg : (L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) '' unitCube d =
      (L.toLinearMap) '' unitCube d := rfl
  rw [himg, Measure.addHaar_image_linearMap]
  calc
    ENNReal.ofReal |LinearMap.det L.toLinearMap| * volume (unitCube d)
        ≤ ENNReal.ofReal |LinearMap.det L.toLinearMap| * 1 := by
            gcongr
            exact volume_unitCube_le_one d
    _ = ENNReal.ofReal |LinearMap.det L.toLinearMap| := mul_one _

theorem volume_fundCell_pos {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    0 < volume (fundCell L) := by
  have hopen_cube : IsOpen (openUnitCube d) := by
    have heq : openUnitCube d = ⋂ k : Fin d,
        {x : EuclideanSpace ℝ (Fin d) | 0 < x k} ∩ {x : EuclideanSpace ℝ (Fin d) | x k < 1} := by
      ext x
      simp [openUnitCube]
    rw [heq]
    refine isOpen_iInter_of_finite fun k => ?_
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => x k) :=
      PiLp.continuous_apply 2 (fun _ => ℝ) k
    exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
  have hne_cube : (openUnitCube d).Nonempty := by
    refine ⟨(WithLp.equiv 2 (Fin d → ℝ)).symm (fun _ => (1 / 2 : ℝ)), fun k => ?_⟩
    change (0 : ℝ) < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1
    constructor <;> norm_num
  have hopen_img : IsOpen (L '' openUnitCube d) := by
    have heq : L '' openUnitCube d = L.symm ⁻¹' openUnitCube d := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · intro hy
        exact ⟨L.symm y, hy, by simp⟩
    rw [heq]
    exact hopen_cube.preimage L.symm.continuous
  have hsub : L '' openUnitCube d ⊆ fundCell L :=
    Set.image_mono (fun x hx k => ⟨(hx k).1.le, (hx k).2⟩)
  exact (hopen_img.measure_pos volume (hne_cube.image L)).trans_le (measure_mono hsub)

/-- Every point `y ∈ ℝ^d` admits a unique decomposition `y = t + L (intVec z)` with
`t ∈ fundCell L` and `z : Fin d → ℤ`. -/
theorem existsUnique_fundCell_add_lattice {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    ∃! p : EuclideanSpace ℝ (Fin d) × (Fin d → ℤ),
      p.1 ∈ fundCell L ∧ y = p.1 + L (intVec p.2) := by
  let x : EuclideanSpace ℝ (Fin d) := L.symm y
  let z : Fin d → ℤ := fun k => ⌊x k⌋
  let u : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm (fun k => x k - (z k : ℝ))
  have hu : u ∈ unitCube d := fun k => by
    change 0 ≤ x k - (⌊x k⌋ : ℝ) ∧ x k - (⌊x k⌋ : ℝ) < 1
    exact ⟨sub_nonneg.mpr (Int.floor_le (x k)), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x k))⟩
  have hsum : u + intVec z = x := by
    ext k
    change (x k - (z k : ℝ)) + (z k : ℝ) = x k
    ring
  refine ⟨(L u, z), ⟨⟨u, hu, rfl⟩, ?_⟩, ?_⟩
  · calc
      y = L x := (L.apply_symm_apply y).symm
      _ = L (u + intVec z) := by rw [hsum]
      _ = L u + L (intVec z) := map_add L u (intVec z)
  · rintro ⟨t, z'⟩ ⟨⟨u', hu', rfl⟩, hy⟩
    have hEq : u' + intVec z' = x := by
      apply L.injective
      rw [map_add, L.apply_symm_apply, ← hy]
    have hz : z' = z := by
      funext k
      have hk : u' k + (z' k : ℝ) = x k := by
        simpa [intVec] using congr_arg (fun v : EuclideanSpace ℝ (Fin d) => v k) hEq
      have hlo : (z' k : ℝ) ≤ x k := by linarith [(hu' k).1]
      have hhi : x k < (z' k : ℝ) + 1 := by linarith [(hu' k).2]
      exact (Int.floor_eq_iff.mpr ⟨hlo, hhi⟩).symm
    subst hz
    have hu'eq : u' = u := by
      have : u' + intVec z = u + intVec z := hEq.trans hsum.symm
      exact add_right_cancel this
    subst hu'eq
    rfl

/-- Distinct lattice translates of `fundCell L` are pairwise disjoint. -/
theorem pairwise_disjoint_fundCell_translates {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Pairwise (Disjoint on fun z : Fin d → ℤ =>
      (fun t => t + L (intVec z)) '' fundCell L) := by
  intro z₁ z₂ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro y ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hy⟩
  have huniq := existsUnique_fundCell_add_lattice L (t₁ + L (intVec z₁))
  have h1 : (t₁, z₁) = (t₂, z₂) := huniq.unique ⟨ht₁, rfl⟩ ⟨ht₂, hy.symm⟩
  exact hne (congr_arg Prod.snd h1)

/-- For any bounded set `S ⊆ ℝ^d` and invertible `L`, there exists a finite integer box
`B : Finset (Fin d → ℤ)` containing every `z` whose translated cell `(fundCell L + L z)` meets `S`. -/
theorem exists_finset_box_covering {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S) :
    ∃ B : Finset (Fin d → ℤ),
      ∀ t ∈ fundCell L, ∀ z : Fin d → ℤ, t + L (intVec z) ∈ S → z ∈ B := by
  have hpre : Bornology.IsBounded (L.symm '' S) := L.symm.lipschitzWith.isBounded_image hS
  obtain ⟨R, hR⟩ := hpre.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let N : ℕ := Nat.ceil (max R 0) + 1
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let B : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => I)
  refine ⟨B, fun t ht z hz => ?_⟩
  rcases ht with ⟨u, hu, rfl⟩
  have hmem : u + intVec z ∈ L.symm '' S := by
    refine ⟨L u + L (intVec z), hz, ?_⟩
    rw [← map_add, L.symm_apply_apply]
  have hnorm : ‖u + intVec z‖ ≤ R := by
    have := hR hmem
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  rw [Fintype.mem_piFinset]
  intro k
  rw [Finset.mem_Icc]
  have hcoord : |u k + (z k : ℝ)| ≤ R := by
    have h1 : |((u + intVec z) k)| ≤ ‖u + intVec z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u + intVec z) k
    simpa [intVec] using h1.trans hnorm
  have hN : max R 0 ≤ (N : ℝ) - 1 := by
    have hceil : max R 0 ≤ (Nat.ceil (max R 0) : ℝ) := Nat.le_ceil _
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith
  have hRle : R ≤ (N : ℝ) - 1 := (le_max_left R 0).trans hN
  have habs := abs_le.mp hcoord
  have hu0 : 0 ≤ u k := (hu k).1
  have hu1 : u k < 1 := (hu k).2
  have hzlo : (-(N : ℤ) : ℝ) ≤ (z k : ℝ) := by
    push_cast
    linarith
  have hzhi : (z k : ℝ) ≤ (N : ℤ) := by
    push_cast
    linarith
  exact ⟨by exact_mod_cast hzlo, by exact_mod_cast hzhi⟩

/-- **Blichfeldt Sum-Lintegral Identity**: for any measurable set `S ⊆ ℝ^d` and any finite set
`B : Finset (Fin d → ℤ)` covering all `z` with `(fundCell L + L z) ∩ S ≠ ∅`,
`∫⁻ t in fundCell L, (∑ z ∈ B, S.indicator 1 (t + L (intVec z))) = volume S`. -/
theorem lintegral_lattice_count_eq_volume {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    {B : Finset (Fin d → ℤ)}
    (hB : ∀ t ∈ fundCell L, ∀ z : Fin d → ℤ, t + L (intVec z) ∈ S → z ∈ B) :
    ∫⁻ t in fundCell L,
      (∑ z ∈ B, S.indicator (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ENNReal)) (t + L (intVec z))) =
      volume S := by
  have hmeas_term : ∀ z : Fin d → ℤ,
      Measurable (fun t : EuclideanSpace ℝ (Fin d) =>
        S.indicator (fun _ => (1 : ENNReal)) (t + L (intVec z))) := by
    intro z
    exact (measurable_const.indicator hS).comp (measurable_id.add measurable_const)
  rw [lintegral_finsetSum _ (fun z _ => hmeas_term z)]
  have hterm : ∀ z : Fin d → ℤ,
      ∫⁻ t in fundCell L, S.indicator (fun _ => (1 : ENNReal)) (t + L (intVec z)) =
        volume (S ∩ ((fun t => t + L (intVec z)) '' fundCell L)) := by
    intro z
    have hind : (fun t => S.indicator (fun _ => (1 : ENNReal)) (t + L (intVec z))) =
        ((fun t => t + L (intVec z)) ⁻¹' S).indicator (fun _ => (1 : ENNReal)) := by
      funext t
      by_cases h : t + L (intVec z) ∈ S <;> simp [Set.indicator, h]
    have hpre_meas : MeasurableSet ((fun t => t + L (intVec z)) ⁻¹' S) :=
      hS.preimage (measurable_id.add measurable_const)
    rw [hind, lintegral_indicator hpre_meas, lintegral_const, one_mul,
      Measure.restrict_apply_univ, Measure.restrict_apply hpre_meas]
    have himg : volume (((fun t => t + L (intVec z)) ⁻¹' S) ∩ fundCell L) =
        volume ((fun t => t + L (intVec z)) '' (((fun t => t + L (intVec z)) ⁻¹' S) ∩ fundCell L)) :=
      (volume_image_add_right _ _).symm
    rw [himg]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨t, ⟨htS, htf⟩, rfl⟩
      exact ⟨htS, t, htf, rfl⟩
    · rintro ⟨hyS, t, htf, rfl⟩
      exact ⟨t, ⟨hyS, htf⟩, rfl⟩
  simp_rw [hterm]
  have hdisj : (B : Set (Fin d → ℤ)).PairwiseDisjoint
      (fun z => S ∩ ((fun t => t + L (intVec z)) '' fundCell L)) := by
    intro z₁ _ z₂ _ hne
    exact (pairwise_disjoint_fundCell_translates L hne).mono
      Set.inter_subset_right Set.inter_subset_right
  have hmeas_piece : ∀ z ∈ B, MeasurableSet (S ∩ ((fun t => t + L (intVec z)) '' fundCell L)) := by
    intro z _
    refine hS.inter ?_
    have heq : (fun t => t + L (intVec z)) '' fundCell L =
        (fun y => y - L (intVec z)) ⁻¹' fundCell L := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨t, ht, rfl⟩
        simpa using ht
      · intro hy
        exact ⟨y - L (intVec z), hy, sub_add_cancel y _⟩
    rw [heq]
    exact (measurableSet_fundCell L).preimage (measurable_id.sub measurable_const)
  rw [← measure_biUnion_finset hdisj hmeas_piece]
  congr 1
  ext y
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨z, _, hyS, _⟩
    exact hyS
  · intro hyS
    obtain ⟨⟨t, z⟩, ⟨ht, hy⟩, _⟩ := existsUnique_fundCell_add_lattice L y
    have hzB : z ∈ B := hB t ht z (hy ▸ hyS)
    exact ⟨z, hzB, hyS, t, ht, hy.symm⟩

end TruthMines.RadoCovering
