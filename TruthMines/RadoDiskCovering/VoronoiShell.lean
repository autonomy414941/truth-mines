import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TruthMines.RadoDiskCovering.Defs

/-!
# General-Dimension Voronoi Partition and Radial Homothety

For any finite indexed family of centers `c : Fin n → ℝ^d`, this module builds the tie-broken
Borel Voronoi partition `{V_i}` of `U₁ = ⋃_i B̄(c_i, 1)`, proves that each cell `V_i` is
star-shaped with respect to `c_i` via a three-line triangle-inequality argument, and deduces the
general-dimension radial contraction inequality

  `ENNReal.ofReal (r ^ d) * volume (unionClosedBalls X 1) ≤ volume (unionClosedBalls X r)`

for every `r ∈ [0, 1]`, together with (for `d ≥ 1`, i.e., `[NeZero d]`) the outer-shell measure
bound

  `volume (unionClosedBalls X 1 \ unionOpenBalls X r) ≤ ENNReal.ofReal (1 - r ^ d) * volume (unionClosedBalls X 1)`.
-/

set_option autoImplicit false

namespace TruthMines.RadoDiskCovering

open MeasureTheory Set Finset Function
open scoped Pointwise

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

/-- Inside `voronoiCell c i`, membership in `⋃ j, B̄(c j, r)` is equivalent to membership in
`B̄(c i, r)`. -/
theorem voronoiCell_inter_iUnion_closedBall {d n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (r : ℝ) :
    voronoiCell c i ∩ (⋃ j : Fin n, Metric.closedBall (c j) r) =
      voronoiCell c i ∩ Metric.closedBall (c i) r := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Metric.mem_closedBall]
  constructor
  · rintro ⟨hp, j, hj⟩
    exact ⟨hp, (dist_le_of_mem_voronoiCell hp j).trans hj⟩
  · rintro ⟨hp, hi⟩
    exact ⟨hp, i, hi⟩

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

end TruthMines.RadoDiskCovering
