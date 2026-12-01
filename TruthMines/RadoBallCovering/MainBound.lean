import Mathlib.Analysis.Real.Pi.Bounds
import TruthMines.RadoDiskCovering.Defs
import TruthMines.RadoDiskCovering.ConflictGraph
import TruthMines.RadoDiskCovering.VoronoiShell
import TruthMines.RadoDiskCovering.LatticeCounting
import TruthMines.RadoBallCovering.Defs
import TruthMines.RadoBallCovering.QuaternionRotation
import TruthMines.RadoBallCovering.FCCLattice

/-!
# Breaking the Classical Blichfeldt–FCC Lower Bound for Congruent Unit Balls in `ℝ³`

This module combines:
- finite conflict-graph edge deletion (`ConflictGraph.exists_indep_card_add_edges_ge`),
- general-dimension Voronoi homothety (`VoronoiShell.volume_outerShell_le`),
- general-dimension Blichfeldt lattice counting (`LatticeCounting.lintegral_lattice_count_eq_volume`),
- exact quaternion `B⁴` rotational averaging on `SO(3)` (`QuaternionRotation.volume_b4_cap_eq`), and
- the shrunken FCC lattice `D₃(s)` and exact 1D Voronoi-shell integral (`FCCLattice`),

to prove with zero rotational or radial discretization error:

- `unitBallCoveringRatio_3_of_spacing`: for every `s ∈ (3, 4)` with `10 < s²`,
  `UnitBallCoveringRatio 3 ((4 / s)³ * (1 - 6 * shellPenaltyIntegral s) * (π / (24 √2)))`.
- `unitBallCoveringRatio_3_symbolic` (at `s = 35 / 9`):
  `UnitBallCoveringRatio 3 (65267 * π / (1500625 * √2))`
  (a factor `1566408 / 1500625 ≈ 1.043837` above the classical Blichfeldt–FCC bound `π / (24 √2)`).
- `unitBallCoveringRatio_3_9661_100000`: `UnitBallCoveringRatio 3 (9661 / 100000)` (`0.09661`).
- `rado_3d_beats_fcc`: `π / (24 √2) < radoUnitBallConstant 3`.
- `radoUnitBallConstant_3_le_eighth`: `radoUnitBallConstant 3 ≤ 1 / 8`.
-/

set_option autoImplicit false

noncomputable section

namespace TruthMines.RadoBallCovering

open MeasureTheory Set Finset Function
open TruthMines.RadoDiskCovering
  (unionClosedBalls voronoiCell mem_voronoiCell_iff dist_le_of_mem_voronoiCell
    measurableSet_voronoiCell pairwise_disjoint_voronoiCell iUnion_voronoiCell_eq
    exists_indep_card_add_edges_ge intVec fundCell measurableSet_fundCell
    volume_fundCell_le exists_finset_box_covering lintegral_lattice_count_eq_volume)

/-! ## Lexicographic strict order on `Fin 3 → ℤ` for undirected edge splitting -/

private def ltZ (a b : Fin 3 → ℤ) : Bool :=
  decide (a 0 < b 0) ||
    (decide (a 0 = b 0) && decide (a 1 < b 1)) ||
    (decide (a 0 = b 0) && decide (a 1 = b 1) && decide (a 2 < b 2))

private theorem ltZ_antisymm {a b : Fin 3 → ℤ} (h1 : ltZ a b = true) (h2 : ltZ b a = true) :
    False := by
  simp only [ltZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  rcases h1 with ((h1 | ⟨h1a, h1b⟩) | ⟨⟨h1a, h1b⟩, h1c⟩) <;>
    rcases h2 with ((h2 | ⟨h2a, h2b⟩) | ⟨⟨h2a, h2b⟩, h2c⟩) <;> omega

private theorem ltZ_total {a b : Fin 3 → ℤ} (hne : a ≠ b) :
    ltZ a b = true ∨ ltZ b a = true := by
  have hcoord : a 0 ≠ b 0 ∨ a 1 ≠ b 1 ∨ a 2 ≠ b 2 := by
    by_contra h
    push Not at h
    apply hne
    funext k
    fin_cases k
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  simp only [ltZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases lt_trichotomy (a 0) (b 0) with h0 | h0 | h0
  · exact Or.inl (Or.inl (Or.inl h0))
  · rcases lt_trichotomy (a 1) (b 1) with h1 | h1 | h1
    · exact Or.inl (Or.inl (Or.inr ⟨h0, h1⟩))
    · rcases lt_trichotomy (a 2) (b 2) with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨⟨h0, h1⟩, h2⟩)
      · exfalso; rcases hcoord with hc | hc | hc <;> exact hc (by assumption)
      · exact Or.inr (Or.inr ⟨⟨h0.symm, h1.symm⟩, h2⟩)
    · exact Or.inr (Or.inl (Or.inr ⟨h0.symm, h1⟩))
  · exact Or.inr (Or.inl (Or.inl h0))

/-! ## Rotated FCC lattice and bad-collision cells -/

/-- The rotated shrunken FCC lattice map `R(q) ∘ fccEquiv s` for `q ≠ 0`. -/
def rotFccEquiv {s : ℝ} (hs : 0 < s) {q : EuclideanSpace ℝ (Fin 4)} (hq : q ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (fccEquiv s hs).trans (quatRotLinearIsometry q hq).toContinuousLinearEquiv

private theorem volume_fundCell_rotFccEquiv_le {s : ℝ} (hs : 0 < s)
    {q : EuclideanSpace ℝ (Fin 4)} (hq : q ≠ 0) :
    volume (fundCell (rotFccEquiv hs hq)) ≤ ENNReal.ofReal (s ^ 3 / √2) := by
  have hpre : fundCell (rotFccEquiv hs hq) =
      (quatRotLinearIsometry q hq).symm ⁻¹' fundCell (fccEquiv s hs) := by
    ext y
    simp only [fundCell, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      exact ((quatRotLinearIsometry q hq).symm_apply_apply (fccEquiv s hs x)).symm
    · rintro ⟨x, hx, heq⟩
      refine ⟨x, hx, ?_⟩
      exact (quatRotLinearIsometry q hq).symm.injective (by simpa [rotFccEquiv] using heq)
  rw [hpre, (quatRotLinearIsometry q hq).symm.measurePreserving.measure_preimage
      (measurableSet_fundCell (fccEquiv s hs)).nullMeasurableSet]
  exact (volume_fundCell_le (fccEquiv s hs)).trans_eq (by rw [abs_det_fccEquiv s hs])

/-- Bad-collision subset of Voronoi cell `i` for kissing step `u` and rotation quaternion `q`:
points `p ∈ voronoiCell c i` such that `‖(p - c i) + quatRotMap q (fccEquiv s hs (intVec u))‖ ≤ 3`. -/
def badCell {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3)) {s : ℝ} (hs : 0 < s)
    (q : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℤ) (i : Fin n) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p ∈ voronoiCell c i | ‖(p - c i) + quatRotMap q (fccEquiv s hs (intVec u))‖ ≤ 3}

/-- Union of `badCell c hs q u i` across all Voronoi cells `i : Fin n`. -/
def badSet {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3)) {s : ℝ} (hs : 0 < s)
    (q : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℤ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ i : Fin n, badCell c hs q u i

private theorem measurableSet_badCell {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3))
    {s : ℝ} (hs : 0 < s) (q : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℤ) (i : Fin n) :
    MeasurableSet (badCell c hs q u i) := by
  refine (measurableSet_voronoiCell c i).inter ?_
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 3) =>
      ‖(p - c i) + quatRotMap q (fccEquiv s hs (intVec u))‖) := by fun_prop
  exact (isClosed_le hcont continuous_const).measurableSet

private theorem measurableSet_badSet {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3))
    {s : ℝ} (hs : 0 < s) (q : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℤ) :
    MeasurableSet (badSet c hs q u) :=
  MeasurableSet.iUnion (measurableSet_badCell c hs q u)

/-! ## Pointwise fixed-rotation Blichfeldt inequality -/

/-- For any fixed nonzero rotation quaternion `q`, averaging over shifts `t ∈ fundCell (rotFccEquiv hs hq)`
gives `2 * volume U₁ ≤ 2 * α_max * (s³ / √2) + ∑ u ∈ fccKissing12, volume (badSet c hs q u)`. -/
private theorem fixed_rotation_bound {n : ℕ} {s : ℝ} (hs3 : 3 < s)
    (c : Fin n → EuclideanSpace ℝ (Fin 3))
    (X : Finset (EuclideanSpace ℝ (Fin 3))) (hX : X = Finset.univ.image c)
    (α : ℕ)
    (hα : ∀ Y ⊆ X, (Y : Set (EuclideanSpace ℝ (Fin 3))).PairwiseDisjoint
      (fun x => Metric.closedBall x 1) → Y.card ≤ α)
    {q : EuclideanSpace ℝ (Fin 4)} (hq : q ≠ 0) :
    (2 : ENNReal) * volume (unionClosedBalls X 1) ≤
      (2 : ENNReal) * (α : ENNReal) * ENNReal.ofReal (s ^ 3 / √2) +
        ∑ u ∈ fccKissing12, volume (badSet c (by linarith) q u) := by
  have hs : 0 < s := by linarith
  have hs8 : 8 < s ^ 2 := by nlinarith
  let L := rotFccEquiv hs hq
  let U : Set (EuclideanSpace ℝ (Fin 3)) := unionClosedBalls X 1
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion X (fun _ _ => measurableSet_closedBall)
  have hU_bdd : Bornology.IsBounded U := by
    refine (Bornology.isBounded_biUnion (Finset.finite_toSet X)).mpr ?_
    intro x _
    exact Metric.isBounded_closedBall
  obtain ⟨B, hB⟩ := exists_finset_box_covering L hU_bdd
  have hU_eq : U = ⋃ i : Fin n, Metric.closedBall (c i) 1 := by
    ext p
    simp only [U, unionClosedBalls, hX, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hp⟩; exact ⟨i, hp⟩
    · rintro ⟨i, hp⟩; exact ⟨c i, ⟨i, rfl⟩, hp⟩
  -- For every t ∈ fundCell L, prove the pointwise counting inequality.
  have hpt : ∀ t ∈ fundCell L,
      (2 : ENNReal) * (∑ z ∈ B, U.indicator (fun _ => (1 : ENNReal)) (t + L (intVec z))) ≤
        (2 : ENNReal) * (α : ENNReal) +
          ∑ u ∈ fccKissing12,
            ∑ z ∈ B, (badSet c hs q u).indicator (fun _ => (1 : ENNReal)) (t + L (intVec z)) := by
    intro t _
    classical
    let V : Finset (Fin 3 → ℤ) := B.filter (fun z => t + L (intVec z) ∈ U)
    -- Assign each z ∈ V its unique Voronoi-cell index `idx z : Fin n`.
    have hcell : ∀ z ∈ V, ∃ i : Fin n, t + L (intVec z) ∈ voronoiCell c i := by
      intro z hz
      have hpU : t + L (intVec z) ∈ ⋃ i : Fin n, Metric.closedBall (c i) 1 := by
        rw [← hU_eq]; exact (Finset.mem_filter.mp hz).2
      rw [← iUnion_voronoiCell_eq] at hpU
      exact Set.mem_iUnion.mp hpU
    by_cases hV_empty : V = ∅
    · have hzero : (∑ z ∈ B, U.indicator (fun _ => (1 : ENNReal)) (t + L (intVec z))) = 0 := by
        refine Finset.sum_eq_zero fun z hz => ?_
        have hnot : t + L (intVec z) ∉ U := by
          intro hmem
          have hzV : z ∈ V := Finset.mem_filter.mpr ⟨hz, hmem⟩
          rw [hV_empty] at hzV
          exact Finset.notMem_empty z hzV
        simp [Set.indicator, hnot]
      rw [hzero, mul_zero]
      exact zero_le
    · obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hV_empty
      obtain ⟨i₀, _⟩ := hcell z₀ hz₀
      let cellIdx : (Fin 3 → ℤ) → Fin n := fun z =>
        if h : z ∈ V then Classical.choose (hcell z h) else i₀
      have hcellIdx : ∀ z ∈ V, t + L (intVec z) ∈ voronoiCell c (cellIdx z) := by
        intro z hz
        simp only [cellIdx, dif_pos hz]
        exact Classical.choose_spec (hcell z hz)
      let adj : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Prop := fun z₁ z₂ =>
        ¬ Disjoint (Metric.closedBall (c (cellIdx z₁)) 1) (Metric.closedBall (c (cellIdx z₂)) 1)
      let E_dir : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)) :=
        V.biUnion (fun z =>
          (fccKissing12.filter (fun u =>
            ‖(t + L (intVec z) - c (cellIdx z)) + L (intVec u)‖ ≤ 3)).image
            (fun u => (z, z + u)))
      -- Every colliding pair z₁ ≠ z₂ in V produces BOTH (z₁, z₂) and (z₂, z₁) in E_dir.
      have hdir_cover : ∀ z₁ ∈ V, ∀ z₂ ∈ V, z₁ ≠ z₂ → adj z₁ z₂ → (z₁, z₂) ∈ E_dir := by
        intro z₁ hz₁ z₂ hz₂ hne hadj
        have hdist_c : dist (c (cellIdx z₁)) (c (cellIdx z₂)) ≤ 2 := by
          by_contra hgt
          push Not at hgt
          exact hadj ((disjoint_closedBall_one_iff _ _).mpr hgt)
        have hv₁ := hcellIdx z₁ hz₁
        have hv₂ := hcellIdx z₂ hz₂
        have hd₁ : dist (t + L (intVec z₁)) (c (cellIdx z₁)) ≤ 1 :=
          ((mem_voronoiCell_iff c _ _).mp hv₁).1
        have hd₂ : dist (t + L (intVec z₂)) (c (cellIdx z₂)) ≤ 1 :=
          ((mem_voronoiCell_iff c _ _).mp hv₂).1
        -- Bound ‖L (intVec (z₂ - z₁))‖ ≤ 4 to prove z₂ - z₁ ∈ fccKissing12.
        have hint_sub : intVec (z₂ - z₁) = intVec z₂ - intVec z₁ := by
          ext k; simp [intVec]
        have hdiff_p : L (intVec (z₂ - z₁)) = (t + L (intVec z₂)) - (t + L (intVec z₁)) := by
          rw [hint_sub, map_sub]; abel
        have hnorm_step : ‖fccEquiv s hs (intVec (z₂ - z₁))‖ ≤ 4 := by
          have hrot_norm : ‖L (intVec (z₂ - z₁))‖ = ‖fccEquiv s hs (intVec (z₂ - z₁))‖ :=
            quatRotMap_norm hq _
          rw [← hrot_norm, hdiff_p, ← dist_eq_norm]
          have htri1 := dist_triangle (t + L (intVec z₂)) (c (cellIdx z₂)) (t + L (intVec z₁))
          have htri2 := dist_triangle (c (cellIdx z₂)) (c (cellIdx z₁)) (t + L (intVec z₁))
          rw [dist_comm (c (cellIdx z₂)) (c (cellIdx z₁)),
            dist_comm (c (cellIdx z₁)) (t + L (intVec z₁))] at htri2
          linarith
        have hsub_ne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hne.symm
        have hmem_k : z₂ - z₁ ∈ fccKissing12 :=
          fcc_close_step_mem_kissing12 hs hs8 hsub_ne hnorm_step
        -- Check ‖(p₁ - c₁) + L (intVec (z₂ - z₁))‖ = dist p₂ c₁ ≤ 3.
        have hnorm3 : ‖(t + L (intVec z₁) - c (cellIdx z₁)) + L (intVec (z₂ - z₁))‖ ≤ 3 := by
          have heq : (t + L (intVec z₁) - c (cellIdx z₁)) + L (intVec (z₂ - z₁)) =
              (t + L (intVec z₂)) - c (cellIdx z₁) := by
            rw [hdiff_p]; abel
          rw [heq, ← dist_eq_norm]
          have htri := dist_triangle (t + L (intVec z₂)) (c (cellIdx z₂)) (c (cellIdx z₁))
          rw [dist_comm (c (cellIdx z₂)) (c (cellIdx z₁))] at htri
          linarith
        refine Finset.mem_biUnion.mpr ⟨z₁, hz₁, Finset.mem_image.mpr ⟨z₂ - z₁, ?_, ?_⟩⟩
        · exact Finset.mem_filter.mpr ⟨hmem_k, hnorm3⟩
        · ext <;> simp
      -- Split E_dir into two disjoint halves `E_fwd` and `E_bwd`, each covering all edges!
      let E_fwd := E_dir.filter (fun e => ltZ e.1 e.2 = true)
      let E_bwd := E_dir.filter (fun e => ltZ e.2 e.1 = true)
      have hdisj_fb : Disjoint E_fwd E_bwd := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact ltZ_antisymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hcard_fb : E_fwd.card + E_bwd.card ≤ E_dir.card := by
        rw [← Finset.card_union_of_disjoint hdisj_fb]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
      have hcov_fwd : ∀ z₁ ∈ V, ∀ z₂ ∈ V, z₁ ≠ z₂ → adj z₁ z₂ →
          (z₁, z₂) ∈ E_fwd ∨ (z₂, z₁) ∈ E_fwd := by
        intro z₁ hz₁ z₂ hz₂ hne hadj
        have hadj' : adj z₂ z₁ := fun h => hadj h.symm
        rcases ltZ_total hne with hlt | hlt
        · exact Or.inl (Finset.mem_filter.mpr ⟨hdir_cover z₁ hz₁ z₂ hz₂ hne hadj, hlt⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hdir_cover z₂ hz₂ z₁ hz₁ hne.symm hadj', hlt⟩)
      have hcov_bwd : ∀ z₁ ∈ V, ∀ z₂ ∈ V, z₁ ≠ z₂ → adj z₁ z₂ →
          (z₁, z₂) ∈ E_bwd ∨ (z₂, z₁) ∈ E_bwd := by
        intro z₁ hz₁ z₂ hz₂ hne hadj
        have hadj' : adj z₂ z₁ := fun h => hadj h.symm
        rcases ltZ_total hne with hlt | hlt
        · exact Or.inr (Finset.mem_filter.mpr ⟨hdir_cover z₂ hz₂ z₁ hz₁ hne.symm hadj', hlt⟩)
        · exact Or.inl (Finset.mem_filter.mpr ⟨hdir_cover z₁ hz₁ z₂ hz₂ hne hadj, hlt⟩)
      obtain ⟨I₁, hI₁V, hI₁_ind, hI₁_card⟩ := exists_indep_card_add_edges_ge adj V E_fwd hcov_fwd
      obtain ⟨I₂, hI₂V, hI₂_ind, hI₂_card⟩ := exists_indep_card_add_edges_ge adj V E_bwd hcov_bwd
      -- Any `adj`-independent subset `I ⊆ V` maps injectively to a pairwise-disjoint subset of `X`.
      have hind_le_α : ∀ I ⊆ V, (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ adj u v) → I.card ≤ α := by
        intro I _ hind
        let Y : Finset (EuclideanSpace ℝ (Fin 3)) := I.image (fun z => c (cellIdx z))
        have hYX : Y ⊆ X := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩
          rw [hX]
          exact Finset.mem_image.mpr ⟨cellIdx z, Finset.mem_univ _, rfl⟩
        have hY_disj : (Y : Set (EuclideanSpace ℝ (Fin 3))).PairwiseDisjoint
            (fun x => Metric.closedBall x 1) := by
          intro a ha b hb hab
          rcases Finset.mem_image.mp ha with ⟨z₁, hz₁, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨z₂, hz₂, rfl⟩
          have hz_ne : z₁ ≠ z₂ := fun h => hab (by rw [h])
          exact Classical.not_not.mp (hind z₁ hz₁ z₂ hz₂ hz_ne)
        have hinj : Set.InjOn (fun z => c (cellIdx z)) (I : Set (Fin 3 → ℤ)) := by
          intro z₁ hz₁ z₂ hz₂ heq
          dsimp only at heq
          by_contra hne
          have hdisj := Classical.not_not.mp (hind z₁ hz₁ z₂ hz₂ hne)
          rw [heq] at hdisj
          exact Set.disjoint_left.mp hdisj
            (Metric.mem_closedBall_self zero_le_one) (Metric.mem_closedBall_self zero_le_one)
        have hcard_eq : Y.card = I.card := Finset.card_image_of_injOn hinj
        rw [← hcard_eq]
        exact hα Y hYX hY_disj
      have hI₁_le : I₁.card ≤ α := hind_le_α I₁ hI₁V hI₁_ind
      have hI₂_le : I₂.card ≤ α := hind_le_α I₂ hI₂V hI₂_ind
      -- Bound E_dir.card by the double sum over u ∈ fccKissing12 and z ∈ B.
      have hE_card : (E_dir.card : ENNReal) ≤
          ∑ u ∈ fccKissing12,
            ∑ z ∈ B, (badSet c hs q u).indicator (fun _ => (1 : ENNReal)) (t + L (intVec z)) := by
        have hcard1 : E_dir.card ≤
            ∑ z ∈ V, (fccKissing12.filter (fun u =>
              ‖(t + L (intVec z) - c (cellIdx z)) + L (intVec u)‖ ≤ 3)).card := by
          refine (Finset.card_biUnion_le).trans ?_
          exact Finset.sum_le_sum fun z _ => Finset.card_image_le
        have hcast : (E_dir.card : ENNReal) ≤
            ∑ z ∈ V, ∑ u ∈ fccKissing12,
              (if ‖(t + L (intVec z) - c (cellIdx z)) + L (intVec u)‖ ≤ 3 then (1 : ENNReal) else 0) := by
          have h1 : (E_dir.card : ENNReal) ≤
              (∑ z ∈ V, (fccKissing12.filter (fun u =>
                ‖(t + L (intVec z) - c (cellIdx z)) + L (intVec u)‖ ≤ 3)).card : ℕ) := by
            exact_mod_cast hcard1
          refine h1.trans_eq ?_
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          split_ifs <;> simp
        refine hcast.trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun u _ => ?_
        have hsub_VB : V ⊆ B := Finset.filter_subset _ _
        calc
          ∑ z ∈ V, (if ‖(t + L (intVec z) - c (cellIdx z)) + L (intVec u)‖ ≤ 3 then (1 : ENNReal) else 0)
              ≤ ∑ z ∈ V, (badSet c hs q u).indicator (fun _ => (1 : ENNReal)) (t + L (intVec z)) := by
                refine Finset.sum_le_sum fun z hz => ?_
                split_ifs with hle
                · have hmem : t + L (intVec z) ∈ badSet c hs q u :=
                    Set.mem_iUnion.mpr ⟨cellIdx z, hcellIdx z hz, hle⟩
                  simp [Set.indicator, hmem]
                · exact zero_le
          _ ≤ ∑ z ∈ B, (badSet c hs q u).indicator (fun _ => (1 : ENNReal)) (t + L (intVec z)) :=
                Finset.sum_le_sum_of_subset hsub_VB
      -- Relate `V.card` to the indicator sum over `B`.
      have hV_sum : (∑ z ∈ B, U.indicator (fun _ => (1 : ENNReal)) (t + L (intVec z))) =
          (V.card : ENNReal) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases h : t + L (intVec z) ∈ U <;> simp [Set.indicator, h]
      rw [hV_sum]
      have hnat : 2 * V.card ≤ 2 * α + E_dir.card := by omega
      have henn : (2 : ENNReal) * (V.card : ENNReal) ≤ (2 : ENNReal) * (α : ENNReal) + (E_dir.card : ENNReal) := by
        exact_mod_cast hnat
      exact henn.trans (add_le_add le_rfl hE_card)
  -- Integrate `hpt` over `t ∈ fundCell L` and evaluate each Blichfeldt sum.
  have hint_le :
      (∫⁻ t in fundCell L,
        (2 : ENNReal) * (∑ z ∈ B, U.indicator (fun _ => (1 : ENNReal)) (t + L (intVec z)))) ≤
      (∫⁻ t in fundCell L,
        ((2 : ENNReal) * (α : ENNReal) +
          ∑ u ∈ fccKissing12,
            ∑ z ∈ B, (badSet c hs q u).indicator (fun _ => (1 : ENNReal)) (t + L (intVec z)))) :=
    setLIntegral_mono_ae' (measurableSet_fundCell L) (Filter.Eventually.of_forall hpt)
  have hLHS :
      (∫⁻ t in fundCell L,
        (2 : ENNReal) * (∑ z ∈ B, U.indicator (fun _ => (1 : ENNReal)) (t + L (intVec z)))) =
      (2 : ENNReal) * volume U := by
    rw [lintegral_const_mul' _ _ (by simp : (2 : ENNReal) ≠ ⊤),
      lintegral_lattice_count_eq_volume L hU_meas hB]
  have hmeas_bad_sum : ∀ u ∈ fccKissing12,
      Measurable (fun t : EuclideanSpace ℝ (Fin 3) =>
        ∑ z ∈ B, (badSet c hs q u).indicator (fun _ => (1 : ENNReal)) (t + L (intVec z))) := by
    intro u _
    refine Finset.measurable_sum B fun z _ => ?_
    exact (measurable_const.indicator (measurableSet_badSet c hs q u)).comp
      (measurable_id.add measurable_const)
  have hRHS :
      (∫⁻ t in fundCell L,
        ((2 : ENNReal) * (α : ENNReal) +
          ∑ u ∈ fccKissing12,
            ∑ z ∈ B, (badSet c hs q u).indicator (fun _ => (1 : ENNReal)) (t + L (intVec z)))) =
      (2 : ENNReal) * (α : ENNReal) * volume (fundCell L) +
        ∑ u ∈ fccKissing12, volume (badSet c hs q u) := by
    rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
      lintegral_finsetSum fccKissing12 hmeas_bad_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    have hBu : ∀ t ∈ fundCell L, ∀ z : Fin 3 → ℤ, t + L (intVec z) ∈ badSet c hs q u → z ∈ B := by
      intro t ht z hz
      apply hB t ht z
      rcases Set.mem_iUnion.mp hz with ⟨i, hpv, _⟩
      rw [hU_eq]
      exact Set.mem_iUnion.mpr ⟨i, ((mem_voronoiCell_iff c i _).mp hpv).1⟩
    exact lintegral_lattice_count_eq_volume L (measurableSet_badSet c hs q u) hBu
  rw [hLHS, hRHS] at hint_le
  refine hint_le.trans ?_
  have hfc := volume_fundCell_rotFccEquiv_le hs hq
  gcongr

/-! ## Integrating over `q ∈ B⁴` via Tonelli and `volume_b4_cap_eq` -/

/-- Exact 4D measure of `{q ∈ B⁴ \ {0} | ‖a + quatRotMap q w‖ ≤ 3}` for `‖a‖ ≤ 1`, `‖w‖ = s`:
equals `ENNReal.ofReal (capPenalty s ‖a‖) * volume B⁴`. -/
private theorem volume_b4_collision_eq {s : ℝ} (hs3 : 3 < s) (hs4 : s < 4)
    (a w : EuclideanSpace ℝ (Fin 3)) (ha1 : ‖a‖ ≤ 1) (hw : ‖w‖ = s) :
    volume {q : EuclideanSpace ℝ (Fin 4) |
      q ∈ Metric.closedBall 0 1 ∧ q ≠ 0 ∧ ‖a + quatRotMap q w‖ ≤ 3} =
    ENNReal.ofReal (capPenalty s ‖a‖) *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hs_pos : 0 < s := by linarith
  by_cases hlt : ‖a‖ < s - 3
  · have hempty : {q : EuclideanSpace ℝ (Fin 4) |
        q ∈ Metric.closedBall 0 1 ∧ q ≠ 0 ∧ ‖a + quatRotMap q w‖ ≤ 3} = ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hqne, hle⟩
      have htri : ‖quatRotMap q w‖ - ‖a‖ ≤ ‖a + quatRotMap q w‖ := by
        have h2 : ‖quatRotMap q w‖ ≤ ‖a + quatRotMap q w‖ + ‖a‖ := by
          simpa [add_comm a (quatRotMap q w)] using norm_add_le (a + quatRotMap q w) (-a)
        linarith
      rw [quatRotMap_norm hqne, hw] at htri
      linarith
    rw [hempty, measure_empty]
    simp [capPenalty, hlt.le]
  · push Not at hlt
    have hr_pos : 0 < ‖a‖ := lt_of_lt_of_le (by linarith) hlt
    let aHat : EuclideanSpace ℝ (Fin 3) := (-(‖a‖⁻¹)) • a
    let wHat : EuclideanSpace ℝ (Fin 3) := s⁻¹ • w
    have haHat : ‖aHat‖ = 1 := by
      simp only [aHat, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        inv_mul_cancel₀ hr_pos.ne']
    have hwHat : ‖wHat‖ = 1 := by
      simp only [wHat, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), hw,
        inv_mul_cancel₀ hs_pos.ne']
    let cThr : ℝ := (s ^ 2 + ‖a‖ ^ 2 - 9) / (2 * s * ‖a‖)
    have hc1 : -1 < cThr := by
      dsimp only [cThr]
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    have hc2 : cThr ≤ 1 := by
      dsimp only [cThr]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hset : {q : EuclideanSpace ℝ (Fin 4) |
          q ∈ Metric.closedBall 0 1 ∧ q ≠ 0 ∧ ‖a + quatRotMap q w‖ ≤ 3} =
        {q : EuclideanSpace ℝ (Fin 4) |
          q ∈ Metric.closedBall 0 1 ∧ q ≠ 0 ∧ cThr ≤ inner ℝ aHat (quatRotMap q wHat)} := by
      ext q
      simp only [Set.mem_ofPred_eq]
      refine and_congr_right fun _ => and_congr_right fun hqne => ?_
      have hrot_smul : quatRotMap q wHat = s⁻¹ • quatRotMap q w :=
        (quatRotLinearIsometry q hqne).map_smul s⁻¹ w
      have hinner_eq : inner ℝ aHat (quatRotMap q wHat) =
          -(inner ℝ a (quatRotMap q w)) / (s * ‖a‖) := by
        rw [hrot_smul]
        simp only [aHat, inner_smul_left, inner_smul_right, conj_trivial]
        field_simp [hs_pos.ne', hr_pos.ne']
      have hsq_exp : ‖a + quatRotMap q w‖ ^ 2 =
          ‖a‖ ^ 2 + 2 * inner ℝ a (quatRotMap q w) + s ^ 2 := by
        rw [norm_add_sq_real, quatRotMap_norm hqne, hw]
      have hle_sq : ‖a + quatRotMap q w‖ ≤ 3 ↔ ‖a + quatRotMap q w‖ ^ 2 ≤ 9 := by
        constructor
        · intro h; nlinarith [norm_nonneg (a + quatRotMap q w)]
        · intro h; nlinarith [norm_nonneg (a + quatRotMap q w)]
      rw [hle_sq, hsq_exp, hinner_eq]
      dsimp only [cThr]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      constructor <;> intro h <;> nlinarith [mul_pos hs_pos hr_pos]
    rw [hset, volume_b4_cap_eq aHat wHat haHat hwHat hc1 hc2]
    congr 1
    have hval : (1 - cThr) / 2 = capPenalty s ‖a‖ := by
      dsimp only [cThr, capPenalty]
      rcases eq_or_lt_of_le hlt with heq | hgt
      · rw [if_pos heq.symm.le]
        have ha_ne : s - 3 ≠ 0 := by linarith
        rw [← heq]
        field_simp [hs_pos.ne', ha_ne]
        ring
      · rw [if_neg (not_le.mpr hgt)]
        field_simp [hs_pos.ne', hr_pos.ne']
        ring
    rw [hval]

private theorem measurable_volume_badCell {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3))
    {s : ℝ} (hs : 0 < s) (u : Fin 3 → ℤ) (i : Fin n) :
    Measurable (fun q : EuclideanSpace ℝ (Fin 4) => volume (badCell c hs q u i)) := by
  let w : EuclideanSpace ℝ (Fin 3) := fccEquiv s hs (intVec u)
  let S : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 3)) :=
    {qp | ‖(qp.2 - c i) + quatRotMap qp.1 w‖ ≤ 3}
  have hS_meas : MeasurableSet S := by
    have hm1 : Measurable (fun qp : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 3) =>
        qp.2 - c i) := (continuous_snd.sub continuous_const).measurable
    have hm2 : Measurable (fun qp : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 3) =>
        quatRotMap qp.1 w) := (measurable_quatRotMap_const w).comp measurable_fst
    exact measurableSet_le (continuous_norm.measurable.comp (hm1.add hm2)) measurable_const
  have heq : (fun q : EuclideanSpace ℝ (Fin 4) => volume (badCell c hs q u i)) =
      fun q => ∫⁻ p in voronoiCell c i, S.indicator (fun _ => (1 : ENNReal)) (q, p) := by
    funext q
    have hfib : (fun p : EuclideanSpace ℝ (Fin 3) => S.indicator (fun _ => (1 : ENNReal)) (q, p)) =
        Set.indicator {p | ‖(p - c i) + quatRotMap q w‖ ≤ 3} 1 := by
      funext p; by_cases h : ‖(p - c i) + quatRotMap q w‖ ≤ 3 <;> simp [S, Set.indicator, h]
    have hfib_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin 3) | ‖(p - c i) + quatRotMap q w‖ ≤ 3} :=
      (isClosed_le (by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin 3) =>
        ‖(p - c i) + quatRotMap q w‖)) continuous_const).measurableSet
    rw [hfib, lintegral_indicator hfib_meas, Measure.restrict_restrict hfib_meas]
    simp only [Pi.one_apply, lintegral_const, one_mul, Measure.restrict_apply_univ]
    congr 1
    exact Set.inter_comm _ _
  rw [heq]
  exact Measurable.lintegral_prod_right' (measurable_const.indicator hS_meas)

/-- Integrating `volume (badSet c hs q u)` over `q ∈ B⁴` yields at most
`shellPenaltyIntegral s * volume B⁴ * volume U₁` for every kissing vector `u ∈ fccKissing12`. -/
private theorem lintegral_b4_volume_badSet_le {n : ℕ} {s : ℝ} (hs3 : 3 < s) (hs4 : s < 4)
    (hs10 : 10 < s ^ 2) (c : Fin n → EuclideanSpace ℝ (Fin 3))
    (X : Finset (EuclideanSpace ℝ (Fin 3))) (hX : X = Finset.univ.image c)
    {u : Fin 3 → ℤ} (hu : u ∈ fccKissing12) :
    (∫⁻ q in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        volume (badSet c (by linarith) q u)) ≤
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) *
        (ENNReal.ofReal (shellPenaltyIntegral s) * volume (unionClosedBalls X 1)) := by
  have hs : 0 < s := by linarith
  let w : EuclideanSpace ℝ (Fin 3) := fccEquiv s hs (intVec u)
  have hw : ‖w‖ = s := norm_fccEquiv_kissing12 s hs hu
  have hcell_le : ∀ q : EuclideanSpace ℝ (Fin 4),
      volume (badSet c hs q u) ≤ ∑ i : Fin n, volume (badCell c hs q u i) := by
    intro q
    unfold badSet
    exact (measure_iUnion_le _).trans_eq (tsum_fintype _)
  have hcell_int : ∀ i : Fin n,
      (∫⁻ q in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
          volume (badCell c hs q u i)) =
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) *
          (∫⁻ p in voronoiCell c i, ENNReal.ofReal (capPenalty s (dist p (c i)))) := by
    intro i
    let B4 : Set (EuclideanSpace ℝ (Fin 4)) := Metric.closedBall 0 1
    let S : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 3)) :=
      {qp | ‖(qp.2 - c i) + quatRotMap qp.1 w‖ ≤ 3}
    have hS_meas : MeasurableSet S := by
      have hm1 : Measurable (fun qp : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 3) =>
          qp.2 - c i) := (continuous_snd.sub continuous_const).measurable
      have hm2 : Measurable (fun qp : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 3) =>
          quatRotMap qp.1 w) := (measurable_quatRotMap_const w).comp measurable_fst
      have hnorm : Measurable (fun qp : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 3) =>
          ‖(qp.2 - c i) + quatRotMap qp.1 w‖) := continuous_norm.measurable.comp (hm1.add hm2)
      exact measurableSet_le hnorm measurable_const
    let μq : Measure (EuclideanSpace ℝ (Fin 4)) := volume.restrict B4
    let μp : Measure (EuclideanSpace ℝ (Fin 3)) := volume.restrict (voronoiCell c i)
    let indS : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3) → ENNReal :=
      fun q p => S.indicator (fun _ => (1 : ENNReal)) (q, p)
    have hind_meas : Measurable (Function.uncurry indS) :=
      measurable_const.indicator hS_meas
    have hLHS : (∫⁻ q in B4, volume (badCell c hs q u i)) =
        ∫⁻ q, ∫⁻ p, indS q p ∂μp ∂μq := by
      refine lintegral_congr fun q => ?_
      have hfib : (fun p : EuclideanSpace ℝ (Fin 3) => indS q p) =
          Set.indicator {p | ‖(p - c i) + quatRotMap q w‖ ≤ 3} 1 := by
        funext p
        by_cases h : ‖(p - c i) + quatRotMap q w‖ ≤ 3 <;> simp [indS, S, Set.indicator, h]
      have hfib_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin 3) | ‖(p - c i) + quatRotMap q w‖ ≤ 3} := by
        have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 3) => ‖(p - c i) + quatRotMap q w‖) := by
          fun_prop
        exact (isClosed_le hcont continuous_const).measurableSet
      rw [hfib, lintegral_indicator hfib_meas, Measure.restrict_restrict hfib_meas]
      simp only [Pi.one_apply, lintegral_const, one_mul, Measure.restrict_apply_univ]
      congr 1
      exact Set.inter_comm _ _
    rw [hLHS, lintegral_lintegral_swap hind_meas.aemeasurable]
    have hinner : ∀ p ∈ voronoiCell c i,
        (∫⁻ q, indS q p ∂μq) =
          volume B4 * ENNReal.ofReal (capPenalty s (dist p (c i))) := by
      intro p hp
      have hfib : (fun q : EuclideanSpace ℝ (Fin 4) => indS q p) =
          Set.indicator {q | ‖(p - c i) + quatRotMap q w‖ ≤ 3} 1 := by
        funext q
        by_cases h : ‖(p - c i) + quatRotMap q w‖ ≤ 3 <;> simp [indS, S, Set.indicator, h]
      have hfib_meas : MeasurableSet {q : EuclideanSpace ℝ (Fin 4) | ‖(p - c i) + quatRotMap q w‖ ≤ 3} := by
        have hm : Measurable (fun q : EuclideanSpace ℝ (Fin 4) => ‖(p - c i) + quatRotMap q w‖) :=
          continuous_norm.measurable.comp (measurable_const.add (measurable_quatRotMap_const w))
        exact measurableSet_le hm measurable_const
      rw [hfib, lintegral_indicator hfib_meas, Measure.restrict_restrict hfib_meas]
      simp only [Pi.one_apply, lintegral_const, one_mul, Measure.restrict_apply_univ]
      have hdiff0 : ({q : EuclideanSpace ℝ (Fin 4) | ‖(p - c i) + quatRotMap q w‖ ≤ 3} ∩ B4) \ {0} =
          {q : EuclideanSpace ℝ (Fin 4) |
            q ∈ B4 ∧ q ≠ 0 ∧ ‖(p - c i) + quatRotMap q w‖ ≤ 3} := by
        ext q
        simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        tauto
      have hvol_eq : volume ({q : EuclideanSpace ℝ (Fin 4) | ‖(p - c i) + quatRotMap q w‖ ≤ 3} ∩ B4) =
          volume {q : EuclideanSpace ℝ (Fin 4) |
            q ∈ B4 ∧ q ≠ 0 ∧ ‖(p - c i) + quatRotMap q w‖ ≤ 3} := by
        rw [← hdiff0, measure_sdiff_null (measure_singleton 0)]
      have hnorm1 : ‖p - c i‖ ≤ 1 := by
        rw [← dist_eq_norm]; exact ((mem_voronoiCell_iff c i p).mp hp).1
      rw [hvol_eq, volume_b4_collision_eq hs3 hs4 (p - c i) w hnorm1 hw, ← dist_eq_norm, mul_comm]
    change ∫⁻ p in voronoiCell c i, (∫⁻ q, indS q p ∂μq) = _
    rw [setLIntegral_congr_fun (measurableSet_voronoiCell c i) hinner,
      lintegral_const_mul' _ _ measure_closedBall_lt_top.ne]
  calc
    (∫⁻ q in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, volume (badSet c hs q u))
        ≤ ∫⁻ q in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
            ∑ i : Fin n, volume (badCell c hs q u i) :=
          lintegral_mono hcell_le
    _ = ∑ i : Fin n,
          ∫⁻ q in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, volume (badCell c hs q u i) :=
          lintegral_finsetSum Finset.univ (fun i _ => measurable_volume_badCell c hs u i)
    _ = ∑ i : Fin n,
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) *
            (∫⁻ p in voronoiCell c i, ENNReal.ofReal (capPenalty s (dist p (c i)))) := by
          refine Finset.sum_congr rfl fun i _ => hcell_int i
    _ = volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) *
          (∑ i : Fin n, ∫⁻ p in voronoiCell c i, ENNReal.ofReal (capPenalty s (dist p (c i)))) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) *
          (ENNReal.ofReal (shellPenaltyIntegral s) * volume (unionClosedBalls X 1)) := by
          gcongr
          exact sum_lintegral_voronoi_capPenalty_le hs3 hs4 hs10 c X hX

/-! ## Main parametric and explicit 3D theorems -/

/-- **Parametric Exact 3D Covering Bound**: for any FCC spacing `s ∈ (3, 4)` with `10 < s²`,
every finite collection of closed unit balls in `ℝ³` admits a pairwise-disjoint subcollection
covering at least a fraction `(4 / s)³ * (1 - 6 * shellPenaltyIntegral s) * (π / (24 √2))`
of the total union volume. -/
theorem unitBallCoveringRatio_3_of_spacing {s : ℝ} (hs3 : 3 < s) (hs4 : s < 4)
    (hs10 : 10 < s ^ 2) :
    UnitBallCoveringRatio 3
      ((4 / s) ^ 3 * (1 - 6 * shellPenaltyIntegral s) * (Real.pi / (24 * √2))) := by
  have hs : 0 < s := by linarith
  intro X
  by_cases hXe : X = ∅
  · subst hXe
    exact ⟨∅, Finset.Subset.rfl, by simp, by simp [unionClosedBalls]⟩
  · -- Pick a maximum-cardinality pairwise-disjoint subcollection `Y_max ⊆ X`.
    classical
    let valid : Finset (Finset (EuclideanSpace ℝ (Fin 3))) :=
      X.powerset.filter (fun Y =>
        (Y : Set (EuclideanSpace ℝ (Fin 3))).PairwiseDisjoint (fun x => Metric.closedBall x 1))
    have hvalid_ne : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset X), by simp⟩⟩
    obtain ⟨Ymax, hYmax_mem, hYmax_max⟩ := Finset.exists_max_image valid Finset.card hvalid_ne
    have hYmax_sub : Ymax ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hYmax_mem).1
    have hYmax_disj : (Ymax : Set (EuclideanSpace ℝ (Fin 3))).PairwiseDisjoint
        (fun x => Metric.closedBall x 1) := (Finset.mem_filter.mp hYmax_mem).2
    have hα : ∀ Y ⊆ X, (Y : Set (EuclideanSpace ℝ (Fin 3))).PairwiseDisjoint
        (fun x => Metric.closedBall x 1) → Y.card ≤ Ymax.card := by
      intro Y hYX hdisj
      exact hYmax_max Y (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hYX, hdisj⟩)
    -- Index `X` as `c : Fin X.card → ℝ³`.
    let n : ℕ := X.card
    let e := X.equivFin
    let c : Fin n → EuclideanSpace ℝ (Fin 3) := fun i => (e.symm i).val
    have hX_img : X = Finset.univ.image c := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, c]
      constructor
      · intro hx
        exact ⟨e ⟨x, hx⟩, by simp⟩
      · rintro ⟨i, rfl⟩
        exact (e.symm i).property
    -- Integrate `fixed_rotation_bound` over `B⁴ \ {0}` (a.e. equal to `B⁴`).
    let B4 : Set (EuclideanSpace ℝ (Fin 4)) := Metric.closedBall 0 1
    have hB4_pos : 0 < volume B4 := volume_closedBall_one_pos
    have hB4_ne_top : volume B4 ≠ ⊤ := volume_closedBall_one_ne_top
    have hae_ne : ∀ᵐ q ∂(volume.restrict B4), q ≠ (0 : EuclideanSpace ℝ (Fin 4)) := by
      rw [ae_iff]
      have hzero : volume ({0} : Set (EuclideanSpace ℝ (Fin 4))) = 0 := measure_singleton 0
      have hsub : {q : EuclideanSpace ℝ (Fin 4) | ¬ q ≠ 0} ⊆ {0} := by
        intro q hq; simpa using hq
      exact le_antisymm
        ((Measure.restrict_apply_le _ _).trans ((measure_mono hsub).trans (le_of_eq hzero)))
        zero_le
    have hae_ineq : ∀ᵐ q ∂(volume.restrict B4),
        (2 : ENNReal) * volume (unionClosedBalls X 1) ≤
          (2 : ENNReal) * (Ymax.card : ENNReal) * ENNReal.ofReal (s ^ 3 / √2) +
            ∑ u ∈ fccKissing12, volume (badSet c hs q u) :=
      hae_ne.mono fun q hq => fixed_rotation_bound hs3 c X hX_img Ymax.card hα hq
    have hint := lintegral_mono_ae hae_ineq
    rw [lintegral_const, Measure.restrict_apply_univ] at hint
    -- Bound the RHS integral using `lintegral_add_left`, `lintegral_finsetSum`, and `lintegral_b4_volume_badSet_le`.
    have hmeas_badSet : ∀ u ∈ fccKissing12,
        Measurable (fun q : EuclideanSpace ℝ (Fin 4) => volume (badSet c hs q u)) := by
      intro u _
      have hdisj : ∀ q : EuclideanSpace ℝ (Fin 4),
          Pairwise (Function.onFun Disjoint (badCell c hs q u)) := by
        intro q i j hij
        exact (pairwise_disjoint_voronoiCell c hij).mono (fun _ h => h.1) (fun _ h => h.1)
      have heq : (fun q : EuclideanSpace ℝ (Fin 4) => volume (badSet c hs q u)) =
          fun q => ∑ i : Fin n, volume (badCell c hs q u i) := by
        funext q
        unfold badSet
        rw [measure_iUnion (hdisj q) (measurableSet_badCell c hs q u), tsum_fintype]
      rw [heq]
      exact Finset.measurable_sum Finset.univ (fun i _ => measurable_volume_badCell c hs u i)
    rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
      lintegral_finsetSum fccKissing12 hmeas_badSet] at hint
    have hsum_bad :
        (∑ u ∈ fccKissing12, ∫⁻ q in B4, volume (badSet c hs q u)) ≤
          volume B4 * (ENNReal.ofReal (12 * shellPenaltyIntegral s) * volume (unionClosedBalls X 1)) := by
      have hstep :
          (∑ u ∈ fccKissing12, ∫⁻ q in B4, volume (badSet c hs q u)) ≤
            ∑ _u ∈ fccKissing12,
              volume B4 * (ENNReal.ofReal (shellPenaltyIntegral s) * volume (unionClosedBalls X 1)) :=
        Finset.sum_le_sum fun u hu => lintegral_b4_volume_badSet_le hs3 hs4 hs10 c X hX_img hu
      refine hstep.trans_eq ?_
      rw [Finset.sum_const, card_fccKissing12, nsmul_eq_mul]
      have h12 : (12 : ENNReal) * ENNReal.ofReal (shellPenaltyIntegral s) =
          ENNReal.ofReal (12 * shellPenaltyIntegral s) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 12)]
        simp
      calc
        (12 : ENNReal) * (volume B4 * (ENNReal.ofReal (shellPenaltyIntegral s) * volume (unionClosedBalls X 1)))
            = volume B4 * (((12 : ENNReal) * ENNReal.ofReal (shellPenaltyIntegral s)) * volume (unionClosedBalls X 1)) := by
              ring
        _ = volume B4 * (ENNReal.ofReal (12 * shellPenaltyIntegral s) * volume (unionClosedBalls X 1)) := by
              rw [h12]
    have hint2 :
        volume B4 * ((2 : ENNReal) * volume (unionClosedBalls X 1)) ≤
          volume B4 * ((2 : ENNReal) * (Ymax.card : ENNReal) * ENNReal.ofReal (s ^ 3 / √2) +
            ENNReal.ofReal (12 * shellPenaltyIntegral s) * volume (unionClosedBalls X 1)) := by
      calc
        volume B4 * ((2 : ENNReal) * volume (unionClosedBalls X 1))
            = (2 : ENNReal) * volume (unionClosedBalls X 1) * volume B4 := mul_comm _ _
        _ ≤ (2 : ENNReal) * (Ymax.card : ENNReal) * ENNReal.ofReal (s ^ 3 / √2) * volume B4 +
              ∑ u ∈ fccKissing12, ∫⁻ q in B4, volume (badSet c hs q u) := hint
        _ ≤ (2 : ENNReal) * (Ymax.card : ENNReal) * ENNReal.ofReal (s ^ 3 / √2) * volume B4 +
              volume B4 * (ENNReal.ofReal (12 * shellPenaltyIntegral s) * volume (unionClosedBalls X 1)) :=
            add_le_add le_rfl hsum_bad
        _ = volume B4 * ((2 : ENNReal) * (Ymax.card : ENNReal) * ENNReal.ofReal (s ^ 3 / √2) +
              ENNReal.ofReal (12 * shellPenaltyIntegral s) * volume (unionClosedBalls X 1)) := by
            ring
    have hmain_enn :
        (2 : ENNReal) * volume (unionClosedBalls X 1) ≤
          (2 : ENNReal) * (Ymax.card : ENNReal) * ENNReal.ofReal (s ^ 3 / √2) +
            ENNReal.ofReal (12 * shellPenaltyIntegral s) * volume (unionClosedBalls X 1) :=
      (ENNReal.mul_le_mul_iff_right hB4_pos.ne' hB4_ne_top).mp hint2
    -- Convert to `ℝ` (finite volumes!) to rearrange cleanly.
    refine ⟨Ymax, hYmax_sub, hYmax_disj, ?_⟩
    have hU_ne_top : volume (unionClosedBalls X 1) ≠ ⊤ :=
      (TruthMines.RadoDiskCovering.volume_unionClosedBalls_lt_top X 1).ne
    have hYvol : volume (unionClosedBalls Ymax 1) =
        (Ymax.card : ENNReal) * ENNReal.ofReal (4 / 3 * Real.pi) := by
      rw [volume_unionClosedBalls_pairwiseDisjoint Ymax hYmax_disj, volume_closedBall_three_one]
    rw [hYvol]
    let uReal : ℝ := (volume (unionClosedBalls X 1)).toReal
    have huReal_nn : 0 ≤ uReal := ENNReal.toReal_nonneg
    have hU_eq_ofReal : volume (unionClosedBalls X 1) = ENNReal.ofReal uReal :=
      (ENNReal.ofReal_toReal hU_ne_top).symm
    have hP_nn : 0 ≤ shellPenaltyIntegral s := by
      have hfac : shellPenaltyIntegral s =
          (4 - s) ^ 2 * (36 - 16 * (4 - s) + (4 - s) ^ 2) / (16 * s) := by
        unfold shellPenaltyIntegral
        field_simp [hs.ne']
        ring
      rw [hfac]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith)) (by positivity)
    have hs3_pos : 0 < s ^ 3 / √2 := div_pos (pow_pos hs 3) (Real.sqrt_pos.mpr (by norm_num))
    have hterm1_nn : 0 ≤ 2 * (Ymax.card : ℝ) * (s ^ 3 / √2) :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hs3_pos.le
    have hterm2_nn : 0 ≤ (12 * shellPenaltyIntegral s) * uReal :=
      mul_nonneg (by linarith) huReal_nn
    have hmain_real : 2 * uReal ≤ 2 * (Ymax.card : ℝ) * (s ^ 3 / √2) +
        (12 * shellPenaltyIntegral s) * uReal := by
      have hL : (2 : ENNReal) * volume (unionClosedBalls X 1) = ENNReal.ofReal (2 * uReal) := by
        rw [hU_eq_ofReal, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        simp
      have hR : (2 : ENNReal) * (Ymax.card : ENNReal) * ENNReal.ofReal (s ^ 3 / √2) +
            ENNReal.ofReal (12 * shellPenaltyIntegral s) * volume (unionClosedBalls X 1) =
          ENNReal.ofReal (2 * (Ymax.card : ℝ) * (s ^ 3 / √2) +
            (12 * shellPenaltyIntegral s) * uReal) := by
        rw [hU_eq_ofReal,
          ENNReal.ofReal_add hterm1_nn hterm2_nn,
          ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg _)),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_mul (by linarith : 0 ≤ 12 * shellPenaltyIntegral s)]
        simp [ENNReal.ofReal_natCast]
      rw [hL, hR] at hmain_enn
      exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hterm1_nn hterm2_nn)).mp hmain_enn
    -- Solve for `Ymax.card * (4/3 * π)`.
    have hkey : (4 / s) ^ 3 * (1 - 6 * shellPenaltyIntegral s) * (Real.pi / (24 * √2)) * uReal ≤
        (Ymax.card : ℝ) * (4 / 3 * Real.pi) := by
      have h1 : (1 - 6 * shellPenaltyIntegral s) * uReal ≤ (Ymax.card : ℝ) * (s ^ 3 / √2) := by
        linarith
      have hcoeff_pos : 0 < (4 / 3 * Real.pi) / (s ^ 3 / √2) :=
        div_pos (mul_pos (by norm_num) Real.pi_pos) hs3_pos
      have hmul := mul_le_mul_of_nonneg_right h1 hcoeff_pos.le
      have hLHS_eq :
          (1 - 6 * shellPenaltyIntegral s) * uReal * ((4 / 3 * Real.pi) / (s ^ 3 / √2)) =
          (4 / s) ^ 3 * (1 - 6 * shellPenaltyIntegral s) * (Real.pi / (24 * √2)) * uReal := by
        have h2ne : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [hs.ne', h2ne]
        rw [hsq2]
        ring
      have hRHS_eq :
          (Ymax.card : ℝ) * (s ^ 3 / √2) * ((4 / 3 * Real.pi) / (s ^ 3 / √2)) =
          (Ymax.card : ℝ) * (4 / 3 * Real.pi) := by
        rw [mul_assoc, mul_div_cancel₀ _ hs3_pos.ne']
      linarith
    rw [hU_eq_ofReal]
    by_cases hc_nn : 0 ≤ (4 / s) ^ 3 * (1 - 6 * shellPenaltyIntegral s) * (Real.pi / (24 * √2))
    · rw [← ENNReal.ofReal_mul hc_nn]
      have hRHS_enn : (Ymax.card : ENNReal) * ENNReal.ofReal (4 / 3 * Real.pi) =
          ENNReal.ofReal ((Ymax.card : ℝ) * (4 / 3 * Real.pi)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rw [hRHS_enn]
      exact ENNReal.ofReal_le_ofReal hkey
    · push Not at hc_nn
      rw [ENNReal.ofReal_of_nonpos hc_nn.le, zero_mul]
      exact zero_le

/-! ## Explicit instantiation at `s = 35 / 9` -/

/-- Exact evaluation of `shellPenaltyIntegral (35 / 9) = 2773 / 408240`. -/
theorem shellPenaltyIntegral_35_9 :
    shellPenaltyIntegral (35 / 9) = 2773 / 408240 := by
  unfold shellPenaltyIntegral
  norm_num

/-- **Exact Symbolic 3D Improvement**: every finite collection of closed unit balls in `ℝ³`
contains a pairwise-disjoint subcollection covering at least `65267 * π / (1500625 * √2)`
(`= (1566408 / 1500625) * (π / (24 √2)) ≈ 0.0966176`) of the union volume. -/
theorem unitBallCoveringRatio_3_symbolic :
    UnitBallCoveringRatio 3 (65267 * Real.pi / (1500625 * √2)) := by
  have h := unitBallCoveringRatio_3_of_spacing
    (by norm_num : (3 : ℝ) < 35 / 9)
    (by norm_num : (35 / 9 : ℝ) < 4)
    (by norm_num : (10 : ℝ) < (35 / 9) ^ 2)
  have heq :
      (4 / (35 / 9 : ℝ)) ^ 3 * (1 - 6 * shellPenaltyIntegral (35 / 9)) * (Real.pi / (24 * √2)) =
      65267 * Real.pi / (1500625 * √2) := by
    rw [shellPenaltyIntegral_35_9]
    ring
  rwa [heq] at h

/-- The symbolic bound `65267 * π / (1500625 * √2)` strictly beats the classical Blichfeldt–FCC
bound `π / (24 √2)` by a factor `1566408 / 1500625 > 1.0438`. -/
theorem fcc_bound_lt_symbolic :
    Real.pi / (24 * √2) < 65267 * Real.pi / (1500625 * √2) := by
  have hpos : 0 < Real.pi / √2 := div_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))
  have h1 : Real.pi / (24 * √2) = (1 / 24 : ℝ) * (Real.pi / √2) := by ring
  have h2 : 65267 * Real.pi / (1500625 * √2) = (65267 / 1500625 : ℝ) * (Real.pi / √2) := by ring
  rw [h1, h2]
  exact mul_lt_mul_of_pos_right (by norm_num) hpos

/-- Explicit rational comparison: `9661 / 100000 ≤ 65267 * π / (1500625 * √2)`. -/
theorem rat_9661_100000_le_symbolic :
    (9661 / 100000 : ℝ) ≤ 65267 * Real.pi / (1500625 * √2) := by
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hsqrt2 : √2 < (1414214 / 1000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hden_pos : 0 < (1500625 : ℝ) * √2 := by positivity
  rw [le_div_iff₀ hden_pos]
  nlinarith

/-- Explicit rational lower bound for 3D congruent unit balls: `UnitBallCoveringRatio 3 (9661 / 100000)`. -/
theorem unitBallCoveringRatio_3_9661_100000 :
    UnitBallCoveringRatio 3 (9661 / 100000) :=
  unitBallCoveringRatio_mono rat_9661_100000_le_symbolic unitBallCoveringRatio_3_symbolic

/-- The explicit rational bound `9661 / 100000` (`0.09661`) strictly exceeds the classical
Blichfeldt–FCC lower bound `π / (24 √2)` (`≈ 0.092560`). -/
theorem fcc_bound_lt_9661_100000 :
    Real.pi / (24 * √2) < 9661 / 100000 := by
  have hpi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hsqrt2 : (1414213 / 1000000 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hden_pos : 0 < (24 : ℝ) * √2 := by positivity
  rw [div_lt_iff₀ hden_pos]
  nlinarith

/-- `9661 / 100000 ≤ f(B³)`. -/
theorem le_radoUnitBallConstant_3_9661_100000 :
    9661 / 100000 ≤ radoUnitBallConstant 3 :=
  le_radoUnitBallConstant unitBallCoveringRatio_3_9661_100000

/-- **Main 3D Result**: Radó's covering constant `f(B³)` strictly exceeds the classical
Blichfeldt–FCC bound `π / (24 √2)`. -/
theorem rado_3d_beats_fcc :
    Real.pi / (24 * √2) < radoUnitBallConstant 3 :=
  lt_of_lt_of_le fcc_bound_lt_9661_100000 le_radoUnitBallConstant_3_9661_100000

/-- Classical sharp upper bound at `d = 3`: `f(B³) ≤ 1 / 8`. -/
theorem radoUnitBallConstant_3_le_eighth :
    radoUnitBallConstant 3 ≤ 1 / 8 := by
  have h := radoUnitBallConstant_le_inv_two_pow 3
  norm_num at h
  exact h

end TruthMines.RadoBallCovering
