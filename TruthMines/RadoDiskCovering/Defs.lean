import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Core Definitions for Radó's Covering Problem on Congruent Euclidean Balls

This module defines the finite-union ball covering predicates, the planar congruent-unit-disk
covering constant `f(B²)` (`radoUnitDiskConstant`), and basic volume/disjointness lemmas in
`EuclideanSpace ℝ (Fin d)`.

For a real constant `c`, `UnitDiskCoveringRatio c` states that every finite collection of closed
unit disks `{B̄(c_i, 1) : c_i ∈ X}` in `ℝ²` admits a pairwise-disjoint subcollection `Y ⊆ X`
whose union occupies at least a fraction `c` of the total planar Lebesgue measure of the union.
R. Rado (1949, Theorem 10) established `UnitDiskCoveringRatio (π / (8 √3))`; Dall'Ara and
Dumitrescu (`arXiv:2604.17509v3`, Section 7.2, Open Problem 2) ask whether this bound can be
improved.
-/

set_option autoImplicit false

namespace TruthMines.RadoDiskCovering

open MeasureTheory Set Finset
open scoped Pointwise

/-- Union of closed Euclidean balls of radius `r` centered at `X`. -/
def unionClosedBalls {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ c ∈ X, Metric.closedBall c r

/-- Union of open Euclidean balls of radius `r` centered at `X`. -/
def unionOpenBalls {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ c ∈ X, Metric.ball c r

/-- A real number `c` is a valid covering ratio for congruent unit disks in `ℝ²` if every finite
collection of closed unit disks admits a pairwise-disjoint subcollection covering at least a
fraction `c` of the total area of the union. -/
def UnitDiskCoveringRatio (c : ℝ) : Prop :=
  ∀ X : Finset (EuclideanSpace ℝ (Fin 2)),
    ∃ Y ⊆ X,
      (Y : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint (fun x => Metric.closedBall x 1) ∧
      ENNReal.ofReal c * volume (unionClosedBalls X 1) ≤ volume (unionClosedBalls Y 1)

/-- Radó's covering constant `f(B²)` for congruent unit disks in `ℝ²`. -/
noncomputable def radoUnitDiskConstant : ℝ :=
  sSup {c : ℝ | UnitDiskCoveringRatio c}

/-- Two closed unit balls in Euclidean space are disjoint if and only if their centers are at
distance strictly greater than `2`. -/
theorem disjoint_closedBall_one_iff {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    Disjoint (Metric.closedBall x 1) (Metric.closedBall y 1) ↔ 2 < dist x y := by
  constructor
  · intro hdisj
    by_contra hle
    push Not at hle
    let m : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (x + y)
    have hmx : dist m x ≤ 1 := by
      rw [dist_eq_norm]
      have hsub : m - x = (1 / 2 : ℝ) • (y - x) := by
        simp only [m]
        module
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm]
      linarith
    have hmy : dist m y ≤ 1 := by
      rw [dist_eq_norm]
      have hsub : m - y = (1 / 2 : ℝ) • (x - y) := by
        simp only [m]
        module
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
      linarith
    exact Set.disjoint_left.mp hdisj hmx hmy
  · intro hgt
    rw [Set.disjoint_left]
    intro p hpx hpy
    have h1 : dist x p ≤ 1 := by simpa [Metric.mem_closedBall, dist_comm] using hpx
    have h2 : dist p y ≤ 1 := by simpa [Metric.mem_closedBall] using hpy
    have htri : dist x y ≤ dist x p + dist p y := dist_triangle x p y
    linarith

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

/-- The planar Lebesgue measure of a closed disk of radius `r ≥ 0` in `ℝ²` is `r² * π`. -/
theorem volume_closedBall_two (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall c r) = ENNReal.ofReal (r ^ 2 * Real.pi) := by
  rw [EuclideanSpace.volume_closedBall]
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hgamma : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    have : (2 : ℝ) / 2 + 1 = ((1 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]
    norm_num
  simp only [Fintype.card_fin, Nat.cast_ofNat, hgamma, div_one, Real.sq_sqrt hpi]
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 2)]

/-- The planar Lebesgue measure of a closed unit disk in `ℝ²` is `π`. -/
theorem volume_closedBall_two_one (c : EuclideanSpace ℝ (Fin 2)) :
    volume (Metric.closedBall c 1) = ENNReal.ofReal Real.pi := by
  rw [volume_closedBall_two c zero_le_one]
  norm_num

/-- For a pairwise-disjoint collection of closed unit disks in `ℝ²`, the volume of their union
equals `π` times the number of disks. -/
theorem volume_unionClosedBalls_pairwiseDisjoint
    (Y : Finset (EuclideanSpace ℝ (Fin 2)))
    (hdisj : (Y : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint
      (fun x => Metric.closedBall x 1)) :
    volume (unionClosedBalls Y 1) = (Y.card : ENNReal) * ENNReal.ofReal Real.pi := by
  unfold unionClosedBalls
  rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_closedBall)]
  simp only [volume_closedBall_two_one, Finset.sum_const, nsmul_eq_mul]

/-- Sharp classical upper bound: every valid covering ratio for congruent unit disks in `ℝ²`
satisfies `c ≤ 1 / 4`, witnessed by finite `δ`-nets of centers in `B̄(0, 1)` (whose closed unit
disks pairwise intersect at the origin and cover `B̄(0, 2 - δ)`). -/
theorem unitDiskCoveringRatio_le_quarter {c : ℝ} (hc : UnitDiskCoveringRatio c) :
    c ≤ 1 / 4 := by
  by_contra hgt
  push Not at hgt
  -- Choose δ ∈ (0, 1) small enough that (2 - δ)² * c > 1.
  let δ : ℝ := min (1 / 2) ((4 * c - 1) / (8 * c))
  have hc_pos : 0 < c := by linarith
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ (4 * c - 1) / (8 * c) := min_le_right _ _
  have hδ_lt_one : δ < 1 := by linarith
  -- Cover the compact unit disk B̄(0, 1) by finitely many open balls of radius δ centered in B̄(0, 1).
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_closedBall 0 1
  obtain ⟨X, hXsub, hXcov⟩ := hcomp.elim_nhds_subcover (fun x => Metric.ball x δ)
    (fun x _ => Metric.ball_mem_nhds x hδ_pos)
  -- Every two centers in X lie in B̄(0, 1), so their distance is ≤ 2 and their unit disks intersect.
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
  have hYvol_le : volume (unionClosedBalls Y 1) ≤ ENNReal.ofReal Real.pi := by
    rw [volume_unionClosedBalls_pairwiseDisjoint Y hdisj]
    have h1 : (Y.card : ENNReal) ≤ 1 := by exact_mod_cast hYcard_le
    calc
      (Y.card : ENNReal) * ENNReal.ofReal Real.pi ≤ 1 * ENNReal.ofReal Real.pi := by gcongr
      _ = ENNReal.ofReal Real.pi := one_mul _
  -- The union of closed unit disks centered at X covers B̄(0, 2 - δ).
  have hcov2 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 - δ) ⊆ unionClosedBalls X 1 := by
    intro p hp
    have hp_norm : ‖p‖ ≤ 2 - δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
    by_cases hp1 : ‖p‖ ≤ 1
    · have hp_mem : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hp1
      rcases Set.mem_iUnion₂.mp (hXcov hp_mem) with ⟨x, hxX, hpx⟩
      have hdist : dist p x ≤ 1 := (Metric.mem_ball.mp hpx).le.trans hδ_lt_one.le
      exact Set.mem_iUnion₂.mpr ⟨x, hxX, Metric.mem_closedBall.mpr hdist⟩
    · push Not at hp1
      have hp_pos : 0 < ‖p‖ := lt_trans zero_lt_one hp1
      let q : EuclideanSpace ℝ (Fin 2) := ‖p‖⁻¹ • p
      have hq_norm : ‖q‖ = 1 := by
        simp only [q, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le),
          inv_mul_cancel₀ hp_pos.ne']
      have hq_mem : q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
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
  have hXvol_ge : ENNReal.ofReal ((2 - δ) ^ 2 * Real.pi) ≤ volume (unionClosedBalls X 1) := by
    rw [← volume_closedBall_two 0 (by linarith)]
    exact measure_mono hcov2
  have hle_enn : ENNReal.ofReal (c * ((2 - δ) ^ 2 * Real.pi)) ≤ ENNReal.ofReal Real.pi := by
    rw [ENNReal.ofReal_mul hc_pos.le]
    calc
      ENNReal.ofReal c * ENNReal.ofReal ((2 - δ) ^ 2 * Real.pi)
          ≤ ENNReal.ofReal c * volume (unionClosedBalls X 1) := by gcongr
      _ ≤ volume (unionClosedBalls Y 1) := hvol
      _ ≤ ENNReal.ofReal Real.pi := hYvol_le
  have hle_real : c * ((2 - δ) ^ 2 * Real.pi) ≤ Real.pi :=
    (ENNReal.ofReal_le_ofReal_iff Real.pi_pos.le).mp hle_enn
  have h4c : 1 < c * (2 - δ) ^ 2 := by
    have h1 : 4 * c - 1 ≥ 8 * c * δ := by
      have := (le_div_iff₀ (by linarith : 0 < 8 * c)).mp hδ_le_eps
      linarith
    have h2 : c * (2 - δ) ^ 2 = 4 * c - 4 * c * δ + c * δ ^ 2 := by ring
    nlinarith [mul_nonneg hc_pos.le (sq_nonneg δ)]
  nlinarith [Real.pi_pos]

/-- Every valid covering ratio for unit disks is at most `1 / 4`. -/
theorem bddAbove_unitDiskCoveringRatio :
    BddAbove {c : ℝ | UnitDiskCoveringRatio c} :=
  ⟨1 / 4, fun _ hc => unitDiskCoveringRatio_le_quarter hc⟩

/-- Classical upper bound on Radó's covering constant: `f(B²) ≤ 1 / 4`. -/
theorem radoUnitDiskConstant_le_quarter :
    radoUnitDiskConstant ≤ 1 / 4 := by
  refine csSup_le ?_ (fun _ hc => unitDiskCoveringRatio_le_quarter hc)
  refine ⟨0, fun X => ⟨∅, Finset.empty_subset X, by simp, by simp⟩⟩

/-- Scaling invariance: any valid unit-disk covering ratio `c` holds for congruent closed disks
of any radius `r > 0`. -/
theorem unitDiskCoveringRatio_closedBalls_of_pos {c r : ℝ} (hr : 0 < r)
    (hc : UnitDiskCoveringRatio c) (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ Y ⊆ X,
      (Y : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint (fun x => Metric.closedBall x r) ∧
      ENNReal.ofReal c * volume (unionClosedBalls X r) ≤ volume (unionClosedBalls Y r) := by
  let invScale : EuclideanSpace ℝ (Fin 2) ↪ EuclideanSpace ℝ (Fin 2) :=
    ⟨fun x => r⁻¹ • x, fun x y hxy => by
      have := congr_arg (fun z => r • z) hxy
      simpa [smul_smul, mul_inv_cancel₀ hr.ne'] using this⟩
  let X' : Finset (EuclideanSpace ℝ (Fin 2)) := X.map invScale
  obtain ⟨Y', hY'X', hdisj', hvol'⟩ := hc X'
  let scale : EuclideanSpace ℝ (Fin 2) ↪ EuclideanSpace ℝ (Fin 2) :=
    ⟨fun x => r • x, fun x y hxy => by
      have := congr_arg (fun z => r⁻¹ • z) hxy
      simpa [smul_smul, inv_mul_cancel₀ hr.ne'] using this⟩
  have hscale_inv : ∀ x : EuclideanSpace ℝ (Fin 2), scale (invScale x) = x := fun x => by
    change r • (r⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let Y : Finset (EuclideanSpace ℝ (Fin 2)) := Y'.map scale
  have hYX : Y ⊆ X := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
    rcases Finset.mem_map.mp (hY'X' hy') with ⟨x, hx, rfl⟩
    simpa [hscale_inv] using hx
  have hsmul_union : ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
      unionClosedBalls (S.map scale) r = r • unionClosedBalls S 1 := by
    intro S
    ext p
    simp only [unionClosedBalls, Set.mem_iUnion, Finset.mem_map, Set.mem_smul_set,
      Metric.mem_closedBall, exists_prop]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hdist⟩
      refine ⟨r⁻¹ • p, ⟨z, hz, ?_⟩, ?_⟩
      · change dist (r⁻¹ • p) z ≤ 1
        change dist p (r • z) ≤ r at hdist
        rw [dist_eq_norm] at hdist ⊢
        have hsub : r⁻¹ • p - z = r⁻¹ • (p - r • z) := by
          simp [smul_sub, smul_smul, inv_mul_cancel₀ hr.ne']
        rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        calc
          r⁻¹ * ‖p - r • z‖ ≤ r⁻¹ * r := by gcongr
          _ = 1 := inv_mul_cancel₀ hr.ne'
      · simp [smul_smul, mul_inv_cancel₀ hr.ne']
    · rintro ⟨q, ⟨z, hz, hdist⟩, rfl⟩
      refine ⟨scale z, ⟨z, hz, rfl⟩, ?_⟩
      change dist (r • q) (r • z) ≤ r
      rw [dist_eq_norm] at hdist ⊢
      have hsub : r • q - r • z = r • (q - z) := (smul_sub r q z).symm
      rw [hsub, norm_smul, Real.norm_of_nonneg hr.le]
      calc
        r * ‖q - z‖ ≤ r * 1 := by gcongr
        _ = r := mul_one r
  have hXeq : X'.map scale = X := by
    ext x
    simp only [X', Finset.mem_map]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa [hscale_inv] using hz
    · intro hx
      exact ⟨invScale x, ⟨x, hx, rfl⟩, hscale_inv x⟩
  have hdisj : (Y : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint
      (fun x => Metric.closedBall x r) := by
    intro a ha b hb hab
    rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
    have hab' : a' ≠ b' := fun h => hab (congr_arg scale h)
    have hd : 2 < dist a' b' := (disjoint_closedBall_one_iff a' b').mp (hdisj' ha' hb' hab')
    rw [Function.onFun, Set.disjoint_left]
    intro p hpa hpb
    change p ∈ Metric.closedBall (r • a') r at hpa
    change p ∈ Metric.closedBall (r • b') r at hpb
    have hdist_ab : dist (r • a') (r • b') = r * dist a' b' := by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
    have h1 : dist (r • a') p ≤ r := by simpa [Metric.mem_closedBall, dist_comm] using hpa
    have h2 : dist p (r • b') ≤ r := by simpa [Metric.mem_closedBall] using hpb
    have htri : dist (r • a') (r • b') ≤ dist (r • a') p + dist p (r • b') := dist_triangle _ _ _
    have hgt : 2 * r < r * dist a' b' := by nlinarith
    linarith
  refine ⟨Y, hYX, hdisj, ?_⟩
  have hUX : unionClosedBalls X r = r • unionClosedBalls X' 1 := by
    rw [← hXeq, hsmul_union]
  have hUY : unionClosedBalls Y r = r • unionClosedBalls Y' 1 := hsmul_union Y'
  rw [hUX, hUY, Measure.addHaar_smul, Measure.addHaar_smul]
  calc
    ENNReal.ofReal c * (ENNReal.ofReal |r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))| *
        volume (unionClosedBalls X' 1))
        = ENNReal.ofReal |r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))| *
            (ENNReal.ofReal c * volume (unionClosedBalls X' 1)) := by ring
    _ ≤ ENNReal.ofReal |r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))| *
          volume (unionClosedBalls Y' 1) := by gcongr

/-- Open-disk corollary: any valid unit-disk covering ratio `c` also holds for congruent open
disks of any radius `r > 0`. -/
theorem unitDiskCoveringRatio_openBalls_of_pos {c r : ℝ} (hr : 0 < r)
    (hc : UnitDiskCoveringRatio c) (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ Y ⊆ X,
      (Y : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint (fun x => Metric.ball x r) ∧
      ENNReal.ofReal c * volume (unionOpenBalls X r) ≤ volume (unionOpenBalls Y r) := by
  obtain ⟨Y, hYX, hdisj, hvol⟩ := unitDiskCoveringRatio_closedBalls_of_pos hr hc X
  refine ⟨Y, hYX, ?_, ?_⟩
  · intro a ha b hb hab
    exact (hdisj ha hb hab).mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  · rwa [← volume_unionClosedBalls_eq_unionOpenBalls,
      ← volume_unionClosedBalls_eq_unionOpenBalls]

end TruthMines.RadoDiskCovering
