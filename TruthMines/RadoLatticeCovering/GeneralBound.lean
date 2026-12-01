import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant
import TruthMines.RadoDiskCovering.ConflictGraph
import TruthMines.RadoDiskCovering.VoronoiShell
import TruthMines.RadoDiskCovering.LatticeCounting
import TruthMines.RadoBallCovering.Defs
import TruthMines.RadoLatticeCovering.OrthogonalHaar
import TruthMines.RadoLatticeCovering.ConeVolume

/-!
# General-Dimension Shrunken-Lattice Covering Engine and Universal Non-Sharpness of Blichfeldt

This module combines:
- finite conflict-graph edge deletion (`ConflictGraph.exists_indep_card_add_edges_ge`),
- general-dimension Voronoi homothety (`VoronoiShell.volume_outerShell_le`),
- general-dimension Blichfeldt lattice counting (`LatticeCounting.lintegral_lattice_count_eq_volume`),
- left-invariant `O(d)` Haar averaging (`OrthogonalHaar`), and
- the zero-trigonometry `B^{d}` cone and closed-form Voronoi-shell penalty (`ConeVolume`),

to prove two general-dimension theorems:

1. `unitBallCoveringRatio_of_shrunkenLattice`: for every dimension `d + 1 ≥ 2`, every lattice
   `L : ℝ^{d+1} ≃L[ℝ] ℝ^{d+1}`, every spacing `s ∈ (3, 4)`, and every finite set `K` containing all
   nonzero integer steps `z` with `‖L (intVec z)‖ ≤ 4` (each of norm `s`),
   ```text
     UnitBallCoveringRatio (d + 1)
       ((1 - (K.card / 2) * closedShellPenalty d s) * (unitBallVol (d + 1) / |det L|)).
   ```
2. `exists_unitBallCoveringRatio_gt_blichfeldt` & `radoUnitBallConstant_gt_blichfeldt`
   (**Universal Non-Sharpness of Blichfeldt's 1949 Bound**): for EVERY dimension `d ≥ 2` and EVERY
   full-rank lattice `L` in `ℝ^d` with minimal nonzero vector length `≥ λ₁ > 0`,
   ```text
     unitBallVol d / (|det L| * (4 / λ₁)^d) < radoUnitBallConstant d.
   ```
   The proof uses an explicit parameter choice: shrinking `L` from spacing `4` to `4 - ε`
   multiplies the density by `(4 / (4 - ε))^d ≥ 1 + d ε / 4` while incurring only an
   `O(ε^{(d + 1) / 2})` Voronoi-shell collision penalty; because `(d + 1) / 2 ≥ 3 / 2 > 1` for
   every `d ≥ 2`, an explicit small `ε > 0` strictly beats Blichfeldt's bound for every lattice in
   every dimension `d ≥ 2`.
-/

set_option autoImplicit false

noncomputable section

namespace TruthMines.RadoLatticeCovering

open MeasureTheory Set Finset Function
open TruthMines.RadoDiskCovering
  (unionClosedBalls voronoiCell mem_voronoiCell_iff dist_le_of_mem_voronoiCell
    measurableSet_voronoiCell pairwise_disjoint_voronoiCell iUnion_voronoiCell_eq
    exists_indep_card_add_edges_ge intVec fundCell measurableSet_fundCell
    volume_fundCell_le exists_finset_box_covering lintegral_lattice_count_eq_volume)
open TruthMines.RadoBallCovering
  (UnitBallCoveringRatio radoUnitBallConstant disjoint_closedBall_one_iff
    volume_unionClosedBalls_pairwiseDisjoint le_radoUnitBallConstant)

/-! ## General-dimension lexicographic strict order on `Fin m → ℤ` -/

private def ltZ {m : ℕ} (a b : Fin m → ℤ) : Prop :=
  ∃ i : Fin m, (∀ j : Fin m, j < i → a j = b j) ∧ a i < b i

private theorem ltZ_antisymm {m : ℕ} {a b : Fin m → ℤ} (h1 : ltZ a b) (h2 : ltZ b a) : False := by
  rcases h1 with ⟨i₁, heq₁, hlt₁⟩
  rcases h2 with ⟨i₂, heq₂, hlt₂⟩
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have := heq₂ i₁ hlt
    omega
  · omega
  · have := heq₁ i₂ hgt
    omega

private theorem ltZ_total {m : ℕ} {a b : Fin m → ℤ} (hne : a ≠ b) : ltZ a b ∨ ltZ b a := by
  classical
  let diff : Finset (Fin m) := Finset.univ.filter (fun k => a k ≠ b k)
  have hne_diff : diff.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    funext k
    by_contra hk
    have : k ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    rw [hempty] at this
    exact Finset.notMem_empty k this
  let i : Fin m := diff.min' hne_diff
  have hi_mem : i ∈ diff := Finset.min'_mem diff hne_diff
  have hi_ne : a i ≠ b i := (Finset.mem_filter.mp hi_mem).2
  have hprev : ∀ j : Fin m, j < i → a j = b j := by
    intro j hj
    by_contra hne_j
    have hj_mem : j ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩
    exact not_lt_of_ge (Finset.min'_le diff j hj_mem) hj
  rcases lt_or_gt_of_ne hi_ne with hlt | hgt
  · exact Or.inl ⟨i, hprev, hlt⟩
  · exact Or.inr ⟨i, fun j hj => (hprev j hj).symm, hgt⟩

/-! ## Rotated lattice, bad-collision sets, and fixed-orientation Blichfeldt bound -/

/-- Orthogonal rotation `g ∘ L` of a lattice map `L : ℝ^m ≃L[ℝ] ℝ^m` by `g ∈ O(m)`. -/
def rotLattice {m : ℕ} (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (g : Orth m) : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
  L.trans (orthToLinearIsometryEquiv g).toContinuousLinearEquiv

private theorem det_cle_ne_zero {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) :
    LinearMap.det (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) ≠ 0 := by
  intro h0
  have hcomp :
      LinearMap.det
        ((L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).comp
          (L.symm : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))) = 1 := by
    have hid :
        ((L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).comp
          (L.symm : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))) =
        LinearMap.id := by
      ext x; simp
    rw [hid, LinearMap.det_id]
  rw [LinearMap.det_comp, h0, zero_mul] at hcomp
  exact zero_ne_one hcomp

private theorem volume_fundCell_rotLattice_le {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) (g : Orth m) :
    volume (fundCell (rotLattice L g)) ≤
      ENNReal.ofReal
        |LinearMap.det (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))| := by
  have hpre : fundCell (rotLattice L g) =
      (orthToLinearIsometryEquiv g).symm ⁻¹' fundCell L := by
    ext y
    simp only [fundCell, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      exact ((orthToLinearIsometryEquiv g).symm_apply_apply (L x)).symm
    · rintro ⟨x, hx, heq⟩
      refine ⟨x, hx, ?_⟩
      exact (orthToLinearIsometryEquiv g).symm.injective (by simpa [rotLattice] using heq)
  rw [hpre, (orthToLinearIsometryEquiv g).symm.measurePreserving.measure_preimage
      (measurableSet_fundCell L).nullMeasurableSet]
  exact volume_fundCell_le L

/-- Bad-collision subset of Voronoi cell `i` for integer step `u` and orientation `g ∈ O(m)`. -/
def badCell {m n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (g : Orth m) (u : Fin m → ℤ) (i : Fin n) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {p ∈ voronoiCell c i | ‖(p - c i) + orthApply g (L (intVec u))‖ ≤ 3}

/-- Union of `badCell c L g u i` across all Voronoi cells `i : Fin n`. -/
def badSet {m n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (g : Orth m) (u : Fin m → ℤ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  ⋃ i : Fin n, badCell c L g u i

private theorem measurableSet_badCell {m n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (g : Orth m) (u : Fin m → ℤ) (i : Fin n) :
    MeasurableSet (badCell c L g u i) := by
  refine (measurableSet_voronoiCell c i).inter ?_
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin m) =>
      ‖(p - c i) + orthApply g (L (intVec u))‖) := by fun_prop
  exact (isClosed_le hcont continuous_const).measurableSet

private theorem measurableSet_badSet {m n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (g : Orth m) (u : Fin m → ℤ) :
    MeasurableSet (badSet c L g u) :=
  MeasurableSet.iUnion (measurableSet_badCell c L g u)

/-- **Fixed-Orientation Blichfeldt Edge-Deletion Inequality in `ℝ^m`**:
for any fixed orientation `g ∈ O(m)`, averaging over translates `t ∈ fundCell (rotLattice L g)`
yields `2 * vol(U₁) ≤ 2 * α * |det L| + ∑ u ∈ K, vol(badSet c L g u)`. -/
private theorem fixed_orth_bound {m n : ℕ}
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (K : Finset (Fin m → ℤ))
    (hK_close : ∀ z : Fin m → ℤ, z ≠ 0 → ‖L (intVec z)‖ ≤ 4 → z ∈ K)
    (c : Fin n → EuclideanSpace ℝ (Fin m))
    (X : Finset (EuclideanSpace ℝ (Fin m))) (hX : X = Finset.univ.image c)
    (α : ℕ)
    (hα : ∀ Y ⊆ X, (Y : Set (EuclideanSpace ℝ (Fin m))).PairwiseDisjoint
      (fun x => Metric.closedBall x 1) → Y.card ≤ α)
    (g : Orth m) :
    (2 : ENNReal) * volume (unionClosedBalls X 1) ≤
      (2 : ENNReal) * (α : ENNReal) *
          ENNReal.ofReal
            |LinearMap.det (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))| +
        ∑ u ∈ K, volume (badSet c L g u) := by
  let Lg := rotLattice L g
  let U : Set (EuclideanSpace ℝ (Fin m)) := unionClosedBalls X 1
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion X (fun _ _ => measurableSet_closedBall)
  have hU_bdd : Bornology.IsBounded U := by
    refine (Bornology.isBounded_biUnion (Finset.finite_toSet X)).mpr ?_
    intro x _
    exact Metric.isBounded_closedBall
  obtain ⟨B, hB⟩ := exists_finset_box_covering Lg hU_bdd
  have hU_eq : U = ⋃ i : Fin n, Metric.closedBall (c i) 1 := by
    ext p
    simp only [U, unionClosedBalls, hX, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hp⟩; exact ⟨i, hp⟩
    · rintro ⟨i, hp⟩; exact ⟨c i, ⟨i, rfl⟩, hp⟩
  have hpt : ∀ t ∈ fundCell Lg,
      (2 : ENNReal) * (∑ z ∈ B, U.indicator (fun _ => (1 : ENNReal)) (t + Lg (intVec z))) ≤
        (2 : ENNReal) * (α : ENNReal) +
          ∑ u ∈ K,
            ∑ z ∈ B, (badSet c L g u).indicator (fun _ => (1 : ENNReal)) (t + Lg (intVec z)) := by
    intro t _
    classical
    let V : Finset (Fin m → ℤ) := B.filter (fun z => t + Lg (intVec z) ∈ U)
    have hcell : ∀ z ∈ V, ∃ i : Fin n, t + Lg (intVec z) ∈ voronoiCell c i := by
      intro z hz
      have hpU : t + Lg (intVec z) ∈ ⋃ i : Fin n, Metric.closedBall (c i) 1 := by
        rw [← hU_eq]; exact (Finset.mem_filter.mp hz).2
      rw [← iUnion_voronoiCell_eq] at hpU
      exact Set.mem_iUnion.mp hpU
    by_cases hV_empty : V = ∅
    · have hzero : (∑ z ∈ B, U.indicator (fun _ => (1 : ENNReal)) (t + Lg (intVec z))) = 0 := by
        refine Finset.sum_eq_zero fun z hz => ?_
        have hnot : t + Lg (intVec z) ∉ U := by
          intro hmem
          have hzV : z ∈ V := Finset.mem_filter.mpr ⟨hz, hmem⟩
          rw [hV_empty] at hzV
          exact Finset.notMem_empty z hzV
        simp [Set.indicator, hnot]
      rw [hzero, mul_zero]
      exact zero_le
    · obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hV_empty
      obtain ⟨i₀, _⟩ := hcell z₀ hz₀
      let cellIdx : (Fin m → ℤ) → Fin n := fun z =>
        if h : z ∈ V then Classical.choose (hcell z h) else i₀
      have hcellIdx : ∀ z ∈ V, t + Lg (intVec z) ∈ voronoiCell c (cellIdx z) := by
        intro z hz
        simp only [cellIdx, dif_pos hz]
        exact Classical.choose_spec (hcell z hz)
      let adj : (Fin m → ℤ) → (Fin m → ℤ) → Prop := fun z₁ z₂ =>
        ¬ Disjoint (Metric.closedBall (c (cellIdx z₁)) 1) (Metric.closedBall (c (cellIdx z₂)) 1)
      let E_dir : Finset ((Fin m → ℤ) × (Fin m → ℤ)) :=
        V.biUnion (fun z =>
          (K.filter (fun u =>
            ‖(t + Lg (intVec z) - c (cellIdx z)) + Lg (intVec u)‖ ≤ 3)).image
            (fun u => (z, z + u)))
      have hdir_cover : ∀ z₁ ∈ V, ∀ z₂ ∈ V, z₁ ≠ z₂ → adj z₁ z₂ → (z₁, z₂) ∈ E_dir := by
        intro z₁ hz₁ z₂ hz₂ hne hadj
        have hdist_c : dist (c (cellIdx z₁)) (c (cellIdx z₂)) ≤ 2 := by
          by_contra hgt
          push Not at hgt
          exact hadj ((disjoint_closedBall_one_iff _ _).mpr hgt)
        have hv₁ := hcellIdx z₁ hz₁
        have hv₂ := hcellIdx z₂ hz₂
        have hd₁ : dist (t + Lg (intVec z₁)) (c (cellIdx z₁)) ≤ 1 :=
          ((mem_voronoiCell_iff c _ _).mp hv₁).1
        have hd₂ : dist (t + Lg (intVec z₂)) (c (cellIdx z₂)) ≤ 1 :=
          ((mem_voronoiCell_iff c _ _).mp hv₂).1
        have hint_sub : intVec (z₂ - z₁) = intVec z₂ - intVec z₁ := by
          ext k; simp [intVec]
        have hdiff_p : Lg (intVec (z₂ - z₁)) = (t + Lg (intVec z₂)) - (t + Lg (intVec z₁)) := by
          rw [hint_sub, map_sub]; abel
        have hnorm_step : ‖L (intVec (z₂ - z₁))‖ ≤ 4 := by
          have hrot_norm : ‖Lg (intVec (z₂ - z₁))‖ = ‖L (intVec (z₂ - z₁))‖ :=
            norm_orthApply g _
          rw [← hrot_norm, hdiff_p, ← dist_eq_norm]
          have htri1 := dist_triangle (t + Lg (intVec z₂)) (c (cellIdx z₂)) (t + Lg (intVec z₁))
          have htri2 := dist_triangle (c (cellIdx z₂)) (c (cellIdx z₁)) (t + Lg (intVec z₁))
          rw [dist_comm (c (cellIdx z₂)) (c (cellIdx z₁)),
            dist_comm (c (cellIdx z₁)) (t + Lg (intVec z₁))] at htri2
          linarith
        have hsub_ne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hne.symm
        have hmem_k : z₂ - z₁ ∈ K := hK_close (z₂ - z₁) hsub_ne hnorm_step
        have hnorm3 : ‖(t + Lg (intVec z₁) - c (cellIdx z₁)) + Lg (intVec (z₂ - z₁))‖ ≤ 3 := by
          have heq : (t + Lg (intVec z₁) - c (cellIdx z₁)) + Lg (intVec (z₂ - z₁)) =
              (t + Lg (intVec z₂)) - c (cellIdx z₁) := by
            rw [hdiff_p]; abel
          rw [heq, ← dist_eq_norm]
          have htri := dist_triangle (t + Lg (intVec z₂)) (c (cellIdx z₂)) (c (cellIdx z₁))
          rw [dist_comm (c (cellIdx z₂)) (c (cellIdx z₁))] at htri
          linarith
        refine Finset.mem_biUnion.mpr ⟨z₁, hz₁, Finset.mem_image.mpr ⟨z₂ - z₁, ?_, ?_⟩⟩
        · exact Finset.mem_filter.mpr ⟨hmem_k, hnorm3⟩
        · ext <;> simp
      let E_fwd := E_dir.filter (fun e => ltZ e.1 e.2)
      let E_bwd := E_dir.filter (fun e => ltZ e.2 e.1)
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
      have hind_le_α : ∀ I ⊆ V, (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ adj u v) → I.card ≤ α := by
        intro I _ hind
        let Y : Finset (EuclideanSpace ℝ (Fin m)) := I.image (fun z => c (cellIdx z))
        have hYX : Y ⊆ X := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩
          rw [hX]
          exact Finset.mem_image.mpr ⟨cellIdx z, Finset.mem_univ _, rfl⟩
        have hY_disj : (Y : Set (EuclideanSpace ℝ (Fin m))).PairwiseDisjoint
            (fun x => Metric.closedBall x 1) := by
          intro a ha b hb hab
          rcases Finset.mem_image.mp ha with ⟨z₁, hz₁, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨z₂, hz₂, rfl⟩
          have hz_ne : z₁ ≠ z₂ := fun h => hab (by rw [h])
          exact Classical.not_not.mp (hind z₁ hz₁ z₂ hz₂ hz_ne)
        have hinj : Set.InjOn (fun z => c (cellIdx z)) (I : Set (Fin m → ℤ)) := by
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
      have hE_card : (E_dir.card : ENNReal) ≤
          ∑ u ∈ K,
            ∑ z ∈ B, (badSet c L g u).indicator (fun _ => (1 : ENNReal)) (t + Lg (intVec z)) := by
        have hcard1 : E_dir.card ≤
            ∑ z ∈ V, (K.filter (fun u =>
              ‖(t + Lg (intVec z) - c (cellIdx z)) + Lg (intVec u)‖ ≤ 3)).card := by
          refine (Finset.card_biUnion_le).trans ?_
          exact Finset.sum_le_sum fun z _ => Finset.card_image_le
        have hcast : (E_dir.card : ENNReal) ≤
            ∑ z ∈ V, ∑ u ∈ K,
              (if ‖(t + Lg (intVec z) - c (cellIdx z)) + Lg (intVec u)‖ ≤ 3
                then (1 : ENNReal) else 0) := by
          have h1 : (E_dir.card : ENNReal) ≤
              (∑ z ∈ V, (K.filter (fun u =>
                ‖(t + Lg (intVec z) - c (cellIdx z)) + Lg (intVec u)‖ ≤ 3)).card : ℕ) := by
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
          ∑ z ∈ V, (if ‖(t + Lg (intVec z) - c (cellIdx z)) + Lg (intVec u)‖ ≤ 3
              then (1 : ENNReal) else 0)
              ≤ ∑ z ∈ V, (badSet c L g u).indicator (fun _ => (1 : ENNReal)) (t + Lg (intVec z)) := by
                refine Finset.sum_le_sum fun z hz => ?_
                split_ifs with hle
                · have hmem : t + Lg (intVec z) ∈ badSet c L g u :=
                    Set.mem_iUnion.mpr ⟨cellIdx z, hcellIdx z hz, hle⟩
                  simp [Set.indicator, hmem]
                · exact zero_le
          _ ≤ ∑ z ∈ B, (badSet c L g u).indicator (fun _ => (1 : ENNReal)) (t + Lg (intVec z)) :=
                Finset.sum_le_sum_of_subset hsub_VB
      have hV_sum : (∑ z ∈ B, U.indicator (fun _ => (1 : ENNReal)) (t + Lg (intVec z))) =
          (V.card : ENNReal) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases h : t + Lg (intVec z) ∈ U <;> simp [Set.indicator, h]
      rw [hV_sum]
      have hnat : 2 * V.card ≤ 2 * α + E_dir.card := by omega
      have henn : (2 : ENNReal) * (V.card : ENNReal) ≤
          (2 : ENNReal) * (α : ENNReal) + (E_dir.card : ENNReal) := by
        exact_mod_cast hnat
      exact henn.trans (add_le_add le_rfl hE_card)
  -- Integrate `hpt` over `t ∈ fundCell Lg`.
  have hint_le :
      (∫⁻ t in fundCell Lg,
        (2 : ENNReal) * (∑ z ∈ B, U.indicator (fun _ => (1 : ENNReal)) (t + Lg (intVec z)))) ≤
      (∫⁻ t in fundCell Lg,
        ((2 : ENNReal) * (α : ENNReal) +
          ∑ u ∈ K,
            ∑ z ∈ B, (badSet c L g u).indicator (fun _ => (1 : ENNReal)) (t + Lg (intVec z)))) :=
    setLIntegral_mono_ae' (measurableSet_fundCell Lg) (Filter.Eventually.of_forall hpt)
  have hLHS :
      (∫⁻ t in fundCell Lg,
        (2 : ENNReal) * (∑ z ∈ B, U.indicator (fun _ => (1 : ENNReal)) (t + Lg (intVec z)))) =
      (2 : ENNReal) * volume U := by
    rw [lintegral_const_mul' _ _ (by simp : (2 : ENNReal) ≠ ⊤),
      lintegral_lattice_count_eq_volume Lg hU_meas hB]
  have hmeas_bad_sum : ∀ u ∈ K,
      Measurable (fun t : EuclideanSpace ℝ (Fin m) =>
        ∑ z ∈ B, (badSet c L g u).indicator (fun _ => (1 : ENNReal)) (t + Lg (intVec z))) := by
    intro u _
    refine Finset.measurable_sum B fun z _ => ?_
    exact (measurable_const.indicator (measurableSet_badSet c L g u)).comp
      (measurable_id.add measurable_const)
  have hRHS :
      (∫⁻ t in fundCell Lg,
        ((2 : ENNReal) * (α : ENNReal) +
          ∑ u ∈ K,
            ∑ z ∈ B, (badSet c L g u).indicator (fun _ => (1 : ENNReal)) (t + Lg (intVec z)))) =
      (2 : ENNReal) * (α : ENNReal) * volume (fundCell Lg) +
        ∑ u ∈ K, volume (badSet c L g u) := by
    rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
      lintegral_finsetSum K hmeas_bad_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    have hBu : ∀ t ∈ fundCell Lg, ∀ z : Fin m → ℤ, t + Lg (intVec z) ∈ badSet c L g u → z ∈ B := by
      intro t ht z hz
      apply hB t ht z
      rcases Set.mem_iUnion.mp hz with ⟨i, hpv, _⟩
      rw [hU_eq]
      exact Set.mem_iUnion.mpr ⟨i, ((mem_voronoiCell_iff c i _).mp hpv).1⟩
    exact lintegral_lattice_count_eq_volume Lg (measurableSet_badSet c L g u) hBu
  rw [hLHS, hRHS] at hint_le
  refine hint_le.trans ?_
  have hfc := volume_fundCell_rotLattice_le L g
  gcongr

/-! ## Integrating over `O(d + 1)` with Haar measure -/

private theorem measurable_volume_badCell {m n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (u : Fin m → ℤ) (i : Fin n) :
    Measurable (fun g : Orth m => volume (badCell c L g u i)) := by
  let w : EuclideanSpace ℝ (Fin m) := L (intVec u)
  let S : Set (Orth m × EuclideanSpace ℝ (Fin m)) :=
    {gp | ‖(gp.2 - c i) + orthApply gp.1 w‖ ≤ 3}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun gp : Orth m × EuclideanSpace ℝ (Fin m) =>
        ‖(gp.2 - c i) + orthApply gp.1 w‖) :=
      ((continuous_snd.sub continuous_const).add
        ((continuous_orthApply_const w).comp continuous_fst)).norm
    exact (isClosed_le hcont continuous_const).measurableSet
  have heq : (fun g : Orth m => volume (badCell c L g u i)) =
      fun g => ∫⁻ p in voronoiCell c i, S.indicator (fun _ => (1 : ENNReal)) (g, p) := by
    funext g
    have hfib : (fun p : EuclideanSpace ℝ (Fin m) => S.indicator (fun _ => (1 : ENNReal)) (g, p)) =
        Set.indicator {p | ‖(p - c i) + orthApply g w‖ ≤ 3} 1 := by
      funext p; by_cases h : ‖(p - c i) + orthApply g w‖ ≤ 3 <;> simp [S, Set.indicator, h]
    have hfib_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin m) | ‖(p - c i) + orthApply g w‖ ≤ 3} :=
      (isClosed_le (by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin m) =>
        ‖(p - c i) + orthApply g w‖)) continuous_const).measurableSet
    rw [hfib, lintegral_indicator hfib_meas, Measure.restrict_restrict hfib_meas]
    simp only [Pi.one_apply, lintegral_const, one_mul, Measure.restrict_apply_univ]
    congr 1
    exact Set.inter_comm _ _
  rw [heq]
  exact Measurable.lintegral_prod_right' (measurable_const.indicator hS_meas)

private theorem lintegral_orth_volume_badSet_le {d n : ℕ} [NeZero d]
    (L : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    {s : ℝ} (hs3 : 3 < s) (hs4 : s < 4)
    (c : Fin n → EuclideanSpace ℝ (Fin (d + 1)))
    (X : Finset (EuclideanSpace ℝ (Fin (d + 1)))) (hX : X = Finset.univ.image c)
    {u : Fin (d + 1) → ℤ} (hu : ‖L (intVec u)‖ = s) :
    (∫⁻ g : Orth (d + 1), volume (badSet c L g u) ∂(orthHaar (d + 1))) ≤
      ENNReal.ofReal (closedShellPenalty d s) * volume (unionClosedBalls X 1) := by
  let w : EuclideanSpace ℝ (Fin (d + 1)) := L (intVec u)
  have hcell_le : ∀ g : Orth (d + 1),
      volume (badSet c L g u) ≤ ∑ i : Fin n, volume (badCell c L g u i) := by
    intro g
    unfold badSet
    exact (measure_iUnion_le _).trans_eq (tsum_fintype _)
  have hcell_int : ∀ i : Fin n,
      (∫⁻ g : Orth (d + 1), volume (badCell c L g u i) ∂(orthHaar (d + 1))) ≤
        ∫⁻ p in voronoiCell c i, ENNReal.ofReal (coneCapBound d s (dist p (c i))) := by
    intro i
    let S : Set (Orth (d + 1) × EuclideanSpace ℝ (Fin (d + 1))) :=
      {gp | ‖(gp.2 - c i) + orthApply gp.1 w‖ ≤ 3}
    have hS_meas : MeasurableSet S := by
      have hcont : Continuous (fun gp : Orth (d + 1) × EuclideanSpace ℝ (Fin (d + 1)) =>
          ‖(gp.2 - c i) + orthApply gp.1 w‖) :=
        ((continuous_snd.sub continuous_const).add
          ((continuous_orthApply_const w).comp continuous_fst)).norm
      exact (isClosed_le hcont continuous_const).measurableSet
    let μp : Measure (EuclideanSpace ℝ (Fin (d + 1))) := volume.restrict (voronoiCell c i)
    let indS : Orth (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ENNReal :=
      fun g p => S.indicator (fun _ => (1 : ENNReal)) (g, p)
    have hind_meas : Measurable (Function.uncurry indS) :=
      measurable_const.indicator hS_meas
    have hLHS : (∫⁻ g : Orth (d + 1), volume (badCell c L g u i) ∂(orthHaar (d + 1))) =
        ∫⁻ g, ∫⁻ p, indS g p ∂μp ∂(orthHaar (d + 1)) := by
      refine lintegral_congr fun g => ?_
      have hfib : (fun p : EuclideanSpace ℝ (Fin (d + 1)) => indS g p) =
          Set.indicator {p | ‖(p - c i) + orthApply g w‖ ≤ 3} 1 := by
        funext p; by_cases h : ‖(p - c i) + orthApply g w‖ ≤ 3 <;> simp [indS, S, Set.indicator, h]
      have hfib_meas : MeasurableSet
          {p : EuclideanSpace ℝ (Fin (d + 1)) | ‖(p - c i) + orthApply g w‖ ≤ 3} :=
        (isClosed_le (by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin (d + 1)) =>
          ‖(p - c i) + orthApply g w‖)) continuous_const).measurableSet
      rw [hfib, lintegral_indicator hfib_meas, Measure.restrict_restrict hfib_meas]
      simp only [Pi.one_apply, lintegral_const, one_mul, Measure.restrict_apply_univ]
      congr 1
      exact Set.inter_comm _ _
    rw [hLHS, lintegral_lintegral_swap hind_meas.aemeasurable]
    change ∫⁻ p in voronoiCell c i, (∫⁻ g, indS g p ∂(orthHaar (d + 1))) ≤ _
    refine setLIntegral_mono_ae' (measurableSet_voronoiCell c i)
      (Filter.Eventually.of_forall fun p hp => ?_)
    have hfib : (fun g : Orth (d + 1) => indS g p) =
        Set.indicator {g | ‖(p - c i) + orthApply g w‖ ≤ 3} 1 := by
      funext g; by_cases h : ‖(p - c i) + orthApply g w‖ ≤ 3 <;> simp [indS, S, Set.indicator, h]
    have hfib_meas : MeasurableSet {g : Orth (d + 1) | ‖(p - c i) + orthApply g w‖ ≤ 3} := by
      have hcont : Continuous (fun g : Orth (d + 1) => ‖(p - c i) + orthApply g w‖) :=
        (continuous_const.add (continuous_orthApply_const w)).norm
      exact (isClosed_le hcont continuous_const).measurableSet
    rw [hfib, lintegral_indicator hfib_meas]
    simp only [Pi.one_apply, lintegral_const, one_mul, Measure.restrict_apply_univ]
    have hnorm1 : ‖p - c i‖ ≤ 1 := by
      rw [← dist_eq_norm]; exact ((mem_voronoiCell_iff c i p).mp hp).1
    rw [dist_eq_norm]
    exact orthHaar_collision_le hs3 hs4 (p - c i) w hnorm1 hu
  calc
    (∫⁻ g : Orth (d + 1), volume (badSet c L g u) ∂(orthHaar (d + 1)))
        ≤ ∫⁻ g : Orth (d + 1), ∑ i : Fin n, volume (badCell c L g u i) ∂(orthHaar (d + 1)) :=
          lintegral_mono hcell_le
    _ = ∑ i : Fin n, ∫⁻ g : Orth (d + 1), volume (badCell c L g u i) ∂(orthHaar (d + 1)) :=
          lintegral_finsetSum Finset.univ (fun i _ => measurable_volume_badCell c L u i)
    _ ≤ ∑ i : Fin n, ∫⁻ p in voronoiCell c i, ENNReal.ofReal (coneCapBound d s (dist p (c i))) :=
          Finset.sum_le_sum fun i _ => hcell_int i
    _ ≤ ENNReal.ofReal (closedShellPenalty d s) * volume (unionClosedBalls X 1) :=
          sum_lintegral_voronoi_coneCap_le hs3 hs4 c X hX

/-! ## Main Parametric General-Dimension Shrunken-Lattice Theorem -/

/-- **General-Dimension Parametric Shrunken-Lattice Covering Theorem**:
for any dimension `d + 1 ≥ 2` (`[NeZero d]`), any full-rank lattice `L` in `ℝ^{d+1}`, any spacing
`s ∈ (3, 4)`, and any finite set `K` containing all nonzero lattice steps of norm `≤ 4` (each of
norm `s`), every finite collection of closed unit balls in `ℝ^{d+1}` contains a pairwise-disjoint
subcollection covering at least the fraction
`(1 - (K.card / 2) * closedShellPenalty d s) * (unitBallVol (d + 1) / |det L|)`
of the total union volume. -/
theorem unitBallCoveringRatio_of_shrunkenLattice {d : ℕ} [NeZero d]
    (L : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    {s : ℝ} (hs3 : 3 < s) (hs4 : s < 4)
    (K : Finset (Fin (d + 1) → ℤ))
    (hK_close : ∀ z : Fin (d + 1) → ℤ, z ≠ 0 → ‖L (intVec z)‖ ≤ 4 → z ∈ K)
    (hK_norm : ∀ u ∈ K, ‖L (intVec u)‖ = s) :
    UnitBallCoveringRatio (d + 1)
      ((1 - ((K.card : ℝ) / 2) * closedShellPenalty d s) *
        (unitBallVol (d + 1) /
          |LinearMap.det (L : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin (d + 1)))|)) := by
  intro X
  by_cases hXe : X = ∅
  · subst hXe
    exact ⟨∅, Finset.Subset.rfl, by simp, by simp [unionClosedBalls]⟩
  · classical
    let valid : Finset (Finset (EuclideanSpace ℝ (Fin (d + 1)))) :=
      X.powerset.filter (fun Y =>
        (Y : Set (EuclideanSpace ℝ (Fin (d + 1)))).PairwiseDisjoint
          (fun x => Metric.closedBall x 1))
    have hvalid_ne : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset X), by simp⟩⟩
    obtain ⟨Ymax, hYmax_mem, hYmax_max⟩ := Finset.exists_max_image valid Finset.card hvalid_ne
    have hYmax_sub : Ymax ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hYmax_mem).1
    have hYmax_disj : (Ymax : Set (EuclideanSpace ℝ (Fin (d + 1)))).PairwiseDisjoint
        (fun x => Metric.closedBall x 1) := (Finset.mem_filter.mp hYmax_mem).2
    have hα : ∀ Y ⊆ X, (Y : Set (EuclideanSpace ℝ (Fin (d + 1)))).PairwiseDisjoint
        (fun x => Metric.closedBall x 1) → Y.card ≤ Ymax.card := by
      intro Y hYX hdisj
      exact hYmax_max Y (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hYX, hdisj⟩)
    let n : ℕ := X.card
    let e := X.equivFin
    let c : Fin n → EuclideanSpace ℝ (Fin (d + 1)) := fun i => (e.symm i).val
    have hX_img : X = Finset.univ.image c := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, c]
      constructor
      · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩
      · rintro ⟨i, rfl⟩; exact (e.symm i).property
    let detAbs : ℝ :=
      |LinearMap.det (L : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))|
    have hdet_pos : 0 < detAbs := abs_pos.mpr (det_cle_ne_zero L)
    -- Integrate `fixed_orth_bound` over `g ∈ Orth (d + 1)` using `orthHaar (d + 1)`.
    have hmeas_badSet : ∀ u ∈ K,
        Measurable (fun g : Orth (d + 1) => volume (badSet c L g u)) := by
      intro u _
      have hdisj : ∀ g : Orth (d + 1),
          Pairwise (Function.onFun Disjoint (badCell c L g u)) := by
        intro g i j hij
        exact (pairwise_disjoint_voronoiCell c hij).mono (fun _ h => h.1) (fun _ h => h.1)
      have heq : (fun g : Orth (d + 1) => volume (badSet c L g u)) =
          fun g => ∑ i : Fin n, volume (badCell c L g u i) := by
        funext g
        unfold badSet
        rw [measure_iUnion (hdisj g) (measurableSet_badCell c L g u), tsum_fintype]
      rw [heq]
      exact Finset.measurable_sum Finset.univ (fun i _ => measurable_volume_badCell c L u i)
    have hint := lintegral_mono (μ := orthHaar (d + 1))
      (fun g => fixed_orth_bound L K hK_close c X hX_img Ymax.card hα g)
    rw [lintegral_const, orthHaar_univ, mul_one,
      lintegral_add_left measurable_const, lintegral_const, orthHaar_univ, mul_one,
      lintegral_finsetSum K hmeas_badSet] at hint
    have hsum_bad :
        (∑ u ∈ K, ∫⁻ g : Orth (d + 1), volume (badSet c L g u) ∂(orthHaar (d + 1))) ≤
          ENNReal.ofReal ((K.card : ℝ) * closedShellPenalty d s) *
            volume (unionClosedBalls X 1) := by
      have hstep :
          (∑ u ∈ K, ∫⁻ g : Orth (d + 1), volume (badSet c L g u) ∂(orthHaar (d + 1))) ≤
            ∑ _u ∈ K, ENNReal.ofReal (closedShellPenalty d s) * volume (unionClosedBalls X 1) :=
        Finset.sum_le_sum fun u hu => lintegral_orth_volume_badSet_le L hs3 hs4 c X hX_img (hK_norm u hu)
      refine hstep.trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        ENNReal.ofReal_mul (Nat.cast_nonneg K.card), ENNReal.ofReal_natCast]
    have hmain_enn :
        (2 : ENNReal) * volume (unionClosedBalls X 1) ≤
          (2 : ENNReal) * (Ymax.card : ENNReal) * ENNReal.ofReal detAbs +
            ENNReal.ofReal ((K.card : ℝ) * closedShellPenalty d s) *
              volume (unionClosedBalls X 1) :=
      hint.trans (add_le_add le_rfl hsum_bad)
    -- Convert finite volumes to `ℝ` and rearrange to obtain the covering ratio.
    refine ⟨Ymax, hYmax_sub, hYmax_disj, ?_⟩
    have hU_ne_top : volume (unionClosedBalls X 1) ≠ ⊤ :=
      (TruthMines.RadoDiskCovering.volume_unionClosedBalls_lt_top X 1).ne
    have hYvol : volume (unionClosedBalls Ymax 1) =
        (Ymax.card : ENNReal) * ENNReal.ofReal (unitBallVol (d + 1)) := by
      rw [volume_unionClosedBalls_pairwiseDisjoint Ymax hYmax_disj, ofReal_unitBallVol]
    rw [hYvol]
    let uReal : ℝ := (volume (unionClosedBalls X 1)).toReal
    have huReal_nn : 0 ≤ uReal := ENNReal.toReal_nonneg
    have hU_eq_ofReal : volume (unionClosedBalls X 1) = ENNReal.ofReal uReal :=
      (ENNReal.ofReal_toReal hU_ne_top).symm
    have hP_nn : 0 ≤ closedShellPenalty d s := closedShellPenalty_nonneg d hs3 hs4
    have hmain_real :
        2 * uReal ≤
          2 * (Ymax.card : ℝ) * detAbs + ((K.card : ℝ) * closedShellPenalty d s) * uReal := by
      have hLHS_r : (2 : ENNReal) * volume (unionClosedBalls X 1) = ENNReal.ofReal (2 * uReal) := by
        rw [hU_eq_ofReal, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        simp
      have hRHS_r :
          (2 : ENNReal) * (Ymax.card : ENNReal) * ENNReal.ofReal detAbs +
              ENNReal.ofReal ((K.card : ℝ) * closedShellPenalty d s) *
                volume (unionClosedBalls X 1) =
            ENNReal.ofReal
              (2 * (Ymax.card : ℝ) * detAbs +
                ((K.card : ℝ) * closedShellPenalty d s) * uReal) := by
        have h1 : (2 : ENNReal) * (Ymax.card : ENNReal) * ENNReal.ofReal detAbs =
            ENNReal.ofReal (2 * (Ymax.card : ℝ) * detAbs) := by
          have h2y : (0 : ℝ) ≤ 2 * (Ymax.card : ℝ) :=
            mul_nonneg (by norm_num) (Nat.cast_nonneg _)
          rw [ENNReal.ofReal_mul h2y, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
        have h2 : ENNReal.ofReal ((K.card : ℝ) * closedShellPenalty d s) *
              volume (unionClosedBalls X 1) =
            ENNReal.ofReal (((K.card : ℝ) * closedShellPenalty d s) * uReal) := by
          rw [hU_eq_ofReal, ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hP_nn)]
        have hr1 : 0 ≤ 2 * (Ymax.card : ℝ) * detAbs :=
          mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hdet_pos.le
        have hr2 : 0 ≤ ((K.card : ℝ) * closedShellPenalty d s) * uReal :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hP_nn) huReal_nn
        rw [h1, h2, ← ENNReal.ofReal_add hr1 hr2]
      rw [hLHS_r, hRHS_r] at hmain_enn
      have hrhs_nn : 0 ≤ 2 * (Ymax.card : ℝ) * detAbs +
          ((K.card : ℝ) * closedShellPenalty d s) * uReal :=
        add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hdet_pos.le)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hP_nn) huReal_nn)
      exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hmain_enn
    let ratio : ℝ :=
      (1 - ((K.card : ℝ) / 2) * closedShellPenalty d s) * (unitBallVol (d + 1) / detAbs)
    by_cases hratio : ratio ≤ 0
    · rw [ENNReal.ofReal_of_nonpos hratio, zero_mul]
      exact zero_le
    · push Not at hratio
      have hratio_real : ratio * uReal ≤ (Ymax.card : ℝ) * unitBallVol (d + 1) := by
        have h1 : (1 - ((K.card : ℝ) / 2) * closedShellPenalty d s) * uReal ≤
            (Ymax.card : ℝ) * detAbs := by
          linarith
        have hmul := mul_le_mul_of_nonneg_right h1
          (div_nonneg (unitBallVol_pos (d + 1)).le hdet_pos.le)
        calc
          ratio * uReal
              = (1 - ((K.card : ℝ) / 2) * closedShellPenalty d s) * uReal *
                  (unitBallVol (d + 1) / detAbs) := by
                dsimp only [ratio]; ring
          _ ≤ (Ymax.card : ℝ) * detAbs * (unitBallVol (d + 1) / detAbs) := hmul
          _ = (Ymax.card : ℝ) * unitBallVol (d + 1) := by
                rw [mul_assoc, mul_div_cancel₀ _ hdet_pos.ne']
      rw [hU_eq_ofReal, ← ENNReal.ofReal_mul hratio.le,
        show (Ymax.card : ENNReal) * ENNReal.ofReal (unitBallVol (d + 1)) =
            ENNReal.ofReal ((Ymax.card : ℝ) * unitBallVol (d + 1)) by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]]
      exact ENNReal.ofReal_le_ofReal hratio_real

/-! ## Universal Non-Sharpness of Blichfeldt's 1949 Bound in Every Dimension `d ≥ 2` -/

/-- Scaling continuous linear equivalence `x ↦ t • x` on `ℝ^m` for `t ≠ 0`. -/
private def scaleCLE {m : ℕ} (t : ℝ) (ht : t ≠ 0) :
    EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun x := t • x
  map_add' x y := smul_add t x y
  map_smul' r x := by
    change t • (r • x) = r • (t • x)
    exact smul_comm t r x
  invFun x := t⁻¹ • x
  left_inv x := by simp [smul_smul, inv_mul_cancel₀ ht]
  right_inv x := by simp [smul_smul, mul_inv_cancel₀ ht]
  continuous_toFun := continuous_id.const_smul t
  continuous_invFun := continuous_id.const_smul t⁻¹

private theorem det_scaleCLE_comp {m : ℕ} (t : ℝ) (ht : t ≠ 0)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) :
    LinearMap.det ((L.trans (scaleCLE t ht) :
        EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) :
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) =
      t ^ m * LinearMap.det (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) := by
  have hcomp :
      ((L.trans (scaleCLE t ht) :
          EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) :
        EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) =
      (t • (LinearMap.id : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))).comp
        (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) := by
    ext x; simp [scaleCLE]
  rw [hcomp, LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one,
    finrank_euclideanSpace_fin]

/-- Finite box containing all integer steps `z : Fin m → ℤ` with `‖L (intVec z)‖ ≤ R`. -/
private theorem exists_finset_norm_le {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) (R : ℝ) :
    ∃ S : Finset (Fin m → ℤ), ∀ z : Fin m → ℤ, ‖L (intVec z)‖ ≤ R → z ∈ S := by
  let Lsymm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) := L.symm
  let M : ℕ := Nat.ceil (‖Lsymm‖ * max R 0)
  let box : Finset (Fin m → ℤ) := Fintype.piFinset (fun _ : Fin m => Finset.Icc (-(M : ℤ)) (M : ℤ))
  refine ⟨box, fun z hz => ?_⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hnorm_z : ‖intVec z‖ ≤ ‖Lsymm‖ * max R 0 := by
    calc
      ‖intVec z‖ = ‖Lsymm (L (intVec z))‖ := by simp [Lsymm]
      _ ≤ ‖Lsymm‖ * ‖L (intVec z)‖ := Lsymm.le_opNorm (L (intVec z))
      _ ≤ ‖Lsymm‖ * max R 0 :=
          mul_le_mul_of_nonneg_left (hz.trans (le_max_left R 0)) (norm_nonneg _)
  have hcoord : |(z i : ℝ)| ≤ ‖intVec z‖ := by
    have hle := PiLp.norm_apply_le (intVec z) i
    simpa [intVec, Real.norm_eq_abs] using hle
  have hle_M : |(z i : ℝ)| ≤ (M : ℝ) := (hcoord.trans hnorm_z).trans (Nat.le_ceil _)
  have hle_abs : -(M : ℝ) ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ (M : ℝ) := abs_le.mp hle_M
  exact ⟨by exact_mod_cast hle_abs.1, by exact_mod_cast hle_abs.2⟩

/-- Explicit `O(ε^(3/2))` upper bound on `closedShellPenalty m (4 - ε)` for `ε ∈ (0, 1/2)`. -/
private theorem closedShellPenalty_le_const_mul_eps_sqrt {m : ℕ} [NeZero m] {ε : ℝ}
    (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    closedShellPenalty m (4 - ε) ≤
      (unitBallVol m / unitBallVol (m + 1)) *
        ((2 / ((m : ℝ) + 2)) * (4 : ℝ) ^ ((m : ℝ) / 2) +
          (4 * ((m : ℝ) + 1) / (((m : ℝ) + 2) * ((m : ℝ) + 4))) *
            (2 : ℝ) ^ ((m : ℝ) / 2) * (2 : ℝ) ^ (((m : ℝ) + 2) / 2)) *
        (ε * √ε) := by
  have hs3 : 3 < 4 - ε := by linarith
  have hs_ge : (7 : ℝ) / 2 ≤ 4 - ε := by linarith
  have hs3_ge : (1 : ℝ) / 2 ≤ (4 - ε) - 3 := by linarith
  have hslope_le : capSlope (4 - ε) ≤ 2 := by
    unfold capSlope
    have hden : (0 : ℝ) < (4 - ε) * ((4 - ε) - 3) := by nlinarith
    rw [div_le_iff₀ hden]
    nlinarith
  have hslope_nn : 0 ≤ capSlope (4 - ε) := (capSlope_pos hs3).le
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hε1 : ε ≤ 1 := by linarith
  have hε_sqrt : ε * √ε = ε ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show ε * ε ^ ((1 : ℝ) / 2) = ε ^ (1 : ℝ) * ε ^ ((1 : ℝ) / 2) by
      rw [Real.rpow_one], ← Real.rpow_add hε0]
    norm_num
  have hpow1 : ε ^ (((m : ℝ) + 2) / 2) ≤ ε * √ε := by
    rw [hε_sqrt]
    exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by linarith)
  have hpow2 : ε ^ (((m : ℝ) + 4) / 2) ≤ ε * √ε := by
    rw [hε_sqrt]
    exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by linarith)
  have hrat_nn : 0 ≤ unitBallVol m / unitBallVol (m + 1) :=
    div_nonneg (unitBallVol_pos m).le (unitBallVol_pos (m + 1)).le
  unfold closedShellPenalty
  have h4sub : 4 - (4 - ε) = ε := by ring
  rw [h4sub]
  rw [mul_assoc (unitBallVol m / unitBallVol (m + 1))]
  refine mul_le_mul_of_nonneg_left ?_ hrat_nn
  rw [add_mul _ _ (ε * √ε)]
  refine add_le_add ?_ ?_
  · have h2k : (2 * capSlope (4 - ε)) ^ ((m : ℝ) / 2) ≤ (4 : ℝ) ^ ((m : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left h2k (by positivity))
      hpow1 (by positivity) (by positivity)
  · have hk2 : (capSlope (4 - ε)) ^ (((m : ℝ) + 2) / 2) ≤ (2 : ℝ) ^ (((m : ℝ) + 2) / 2) :=
      Real.rpow_le_rpow hslope_nn hslope_le (by positivity)
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hk2 (by positivity))
      hpow2 (by positivity) (by positivity)

private theorem gain_product_gt_one {C ε pen g : ℝ} (hC : 0 ≤ C) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 4) (hεC : ε ≤ 1 / (32 * (C + 1) ^ 2))
    (hpen : pen ≤ C * (ε * √ε)) (hg : 1 + ε / 2 ≤ g) :
    1 < (1 - pen) * g := by
  have hC1 : 0 < C + 1 := by linarith
  have hsq : ε < (1 / (4 * (C + 1))) ^ 2 := by
    have h1 : (1 / (4 * (C + 1))) ^ 2 = 1 / (16 * (C + 1) ^ 2) := by
      rw [div_pow, one_pow]
      congr 1
      ring
    rw [h1]
    refine lt_of_le_of_lt hεC ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hC1]
  have hsqrt_lt : √ε < 1 / (4 * (C + 1)) := by
    calc
      √ε < √((1 / (4 * (C + 1))) ^ 2) := Real.sqrt_lt_sqrt hε0.le hsq
      _ = 1 / (4 * (C + 1)) := Real.sqrt_sq (by positivity)
  have hCsqrt : C * √ε < 1 / 4 := by
    have hle1 : C * √ε ≤ (C + 1) * √ε := by nlinarith [Real.sqrt_nonneg ε]
    have hlt2 : (C + 1) * √ε < (C + 1) * (1 / (4 * (C + 1))) :=
      mul_lt_mul_of_pos_left hsqrt_lt hC1
    have heq3 : (C + 1) * (1 / (4 * (C + 1))) = 1 / 4 := by
      field_simp [hC1.ne']
    linarith
  have hstrict : 1 < (1 - C * (ε * √ε)) * (1 + ε / 2) := by
    have hexp : (1 - C * (ε * √ε)) * (1 + ε / 2) =
        1 + ε * (1 / 2 - (C * √ε) * (1 + ε / 2)) := by ring
    rw [hexp]
    have hinner : 0 < 1 / 2 - (C * √ε) * (1 + ε / 2) := by nlinarith
    nlinarith
  have h1m_pos : 0 < 1 - C * (ε * √ε) := by nlinarith
  have hprod_ge : (1 - C * (ε * √ε)) * (1 + ε / 2) ≤ (1 - pen) * g :=
    mul_le_mul (by linarith) hg (by linarith) (by linarith)
  exact lt_of_lt_of_le hstrict hprod_ge

private theorem exists_unitBallCoveringRatio_gt_blichfeldt_succ {m : ℕ} [NeZero m]
    (L : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    {l₁ : ℝ} (hl₁ : 0 < l₁)
    (hmin : ∀ z : Fin (m + 1) → ℤ, z ≠ 0 → l₁ ≤ ‖L (intVec z)‖) :
    ∃ c : ℝ,
      unitBallVol (m + 1) /
          (|LinearMap.det (L : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin (m + 1)))| *
            (4 / l₁) ^ (m + 1)) < c ∧
        UnitBallCoveringRatio (m + 1) c := by
  classical
  -- Find the finite kissing set `K` and a strict second-shell gap `l₂ > l₁`.
  obtain ⟨Sbox, hSbox⟩ := exists_finset_norm_le L (2 * l₁)
  let S₂ : Finset (Fin (m + 1) → ℤ) := Sbox.filter (fun z => z ≠ 0 ∧ ‖L (intVec z)‖ ≤ 2 * l₁)
  let K : Finset (Fin (m + 1) → ℤ) := S₂.filter (fun z => ‖L (intVec z)‖ = l₁)
  let Sgt : Finset (Fin (m + 1) → ℤ) := S₂.filter (fun z => l₁ < ‖L (intVec z)‖)
  have hgap : ∃ l₂ : ℝ, l₁ < l₂ ∧ ∀ z : Fin (m + 1) → ℤ, z ≠ 0 → ‖L (intVec z)‖ < l₂ → z ∈ K := by
    by_cases hne : Sgt.Nonempty
    · obtain ⟨z₂, hz₂_mem, hz₂_min⟩ := Finset.exists_min_image Sgt (fun z => ‖L (intVec z)‖) hne
      have hl₂_gt : l₁ < ‖L (intVec z₂)‖ := (Finset.mem_filter.mp hz₂_mem).2
      have hl₂_le : ‖L (intVec z₂)‖ ≤ 2 * l₁ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hz₂_mem).1).2.2
      refine ⟨‖L (intVec z₂)‖, hl₂_gt, fun z hz_ne hz_lt => ?_⟩
      have hz_S₂ : z ∈ S₂ :=
        Finset.mem_filter.mpr ⟨hSbox z (hz_lt.le.trans hl₂_le), hz_ne, hz_lt.le.trans hl₂_le⟩
      have hz_ge : l₁ ≤ ‖L (intVec z)‖ := hmin z hz_ne
      have hz_eq : ‖L (intVec z)‖ = l₁ := by
        rcases eq_or_lt_of_le hz_ge with h | h
        · exact h.symm
        · exfalso
          have hz_Sgt : z ∈ Sgt := Finset.mem_filter.mpr ⟨hz_S₂, h⟩
          exact not_lt_of_ge (hz₂_min z hz_Sgt) hz_lt
      exact Finset.mem_filter.mpr ⟨hz_S₂, hz_eq⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨2 * l₁, by linarith, fun z hz_ne hz_lt => ?_⟩
      have hz_S₂ : z ∈ S₂ := Finset.mem_filter.mpr ⟨hSbox z hz_lt.le, hz_ne, hz_lt.le⟩
      have hz_ge : l₁ ≤ ‖L (intVec z)‖ := hmin z hz_ne
      have hz_eq : ‖L (intVec z)‖ = l₁ := by
        rcases eq_or_lt_of_le hz_ge with h | h
        · exact h.symm
        · exfalso
          have hz_Sgt : z ∈ Sgt := Finset.mem_filter.mpr ⟨hz_S₂, h⟩
          rw [hne] at hz_Sgt
          exact Finset.notMem_empty z hz_Sgt
      exact Finset.mem_filter.mpr ⟨hz_S₂, hz_eq⟩
  obtain ⟨l₂, hl₂_gt, hl₂_close⟩ := hgap
  have hl₂_pos : 0 < l₂ := lt_trans hl₁ hl₂_gt
  have hK_norm_L : ∀ u ∈ K, ‖L (intVec u)‖ = l₁ := fun u hu => (Finset.mem_filter.mp hu).2
  -- Define the explicit constant `C ≥ 0` bounding `(K.card / 2) * closedShellPenalty m (4 - ε) / (ε √ε)`.
  let C₀ : ℝ :=
    (unitBallVol m / unitBallVol (m + 1)) *
      ((2 / ((m : ℝ) + 2)) * (4 : ℝ) ^ ((m : ℝ) / 2) +
        (4 * ((m : ℝ) + 1) / (((m : ℝ) + 2) * ((m : ℝ) + 4))) *
          (2 : ℝ) ^ ((m : ℝ) / 2) * (2 : ℝ) ^ (((m : ℝ) + 2) / 2))
  let C : ℝ := ((K.card : ℝ) / 2) * C₀
  have hC₀_nn : 0 ≤ C₀ := by
    dsimp only [C₀]
    have h1 := (unitBallVol_pos m).le
    have h2 := (unitBallVol_pos (m + 1)).le
    positivity
  have hC_nn : 0 ≤ C := mul_nonneg (by positivity) hC₀_nn
  -- Choose an explicit small `ε > 0` below `1/4`, the second-shell gap, and `1 / (32 (C + 1)^2)`.
  let gapEps : ℝ := (4 - 4 * l₁ / l₂) / 2
  have hgapEps_pos : 0 < gapEps := by
    dsimp only [gapEps]
    have hfrac : 4 * l₁ / l₂ < 4 := by
      rw [div_lt_iff₀ hl₂_pos]
      linarith
    linarith
  let ε : ℝ := min (1 / 4) (min gapEps (1 / (32 * (C + 1) ^ 2)))
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    refine lt_min (by norm_num) (lt_min hgapEps_pos (by positivity))
  have hε_le_quarter : ε ≤ 1 / 4 := min_le_left _ _
  have hε_half : ε < 1 / 2 := by linarith
  have hε_le_gap : ε ≤ gapEps := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_C : ε ≤ 1 / (32 * (C + 1) ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  let s : ℝ := 4 - ε
  have hs3 : 3 < s := by dsimp only [s]; linarith
  have hs4 : s < 4 := by dsimp only [s]; linarith
  have hs_pos : 0 < s := by linarith
  have hs_gt_gap : 4 * l₁ / l₂ < s := by
    dsimp only [s, gapEps] at *
    linarith
  -- Scale `L` by `s / l₁` so the kissing vectors have exact length `s` and no other vector has norm `≤ 4`.
  have ht_pos : 0 < s / l₁ := div_pos hs_pos hl₁
  let Ls : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    L.trans (scaleCLE (s / l₁) ht_pos.ne')
  have hLs_norm : ∀ z : Fin (m + 1) → ℤ, ‖Ls (intVec z)‖ = (s / l₁) * ‖L (intVec z)‖ := by
    intro z
    change ‖(s / l₁) • L (intVec z)‖ = _
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
  have hK_close_Ls : ∀ z : Fin (m + 1) → ℤ, z ≠ 0 → ‖Ls (intVec z)‖ ≤ 4 → z ∈ K := by
    intro z hz_ne hle
    apply hl₂_close z hz_ne
    rw [hLs_norm] at hle
    have hmul : s * ‖L (intVec z)‖ ≤ 4 * l₁ := by
      have := mul_le_mul_of_nonneg_right hle hl₁.le
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hl₁.ne'] at this
      exact this
    have hlt_s : 4 * l₁ < s * l₂ := (div_lt_iff₀ hl₂_pos).mp hs_gt_gap
    nlinarith
  have hK_norm_Ls : ∀ u ∈ K, ‖Ls (intVec u)‖ = s := by
    intro u hu
    rw [hLs_norm, hK_norm_L u hu, div_mul_cancel₀ _ hl₁.ne']
  -- Apply the parametric theorem to `Ls` and show the resulting ratio strictly beats Blichfeldt.
  have hcov := unitBallCoveringRatio_of_shrunkenLattice Ls hs3 hs4 K hK_close_Ls hK_norm_Ls
  refine ⟨_, ?_, hcov⟩
  -- Compare `|det Ls|` with `|det L| * (s / l₁)^(m + 1)`.
  have hdet_Ls :
      |LinearMap.det (Ls : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (m + 1)))| =
        (s / l₁) ^ (m + 1) *
          |LinearMap.det (L : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin (m + 1)))| := by
    rw [det_scaleCLE_comp (s / l₁) ht_pos.ne' L, abs_mul, abs_of_pos (pow_pos ht_pos _)]
  let detAbsL : ℝ :=
    |LinearMap.det (L : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))|
  have hdetL_pos : 0 < detAbsL := abs_pos.mpr (det_cle_ne_zero L)
  have hblic_pos : 0 < unitBallVol (m + 1) / (detAbsL * (4 / l₁) ^ (m + 1)) := by
    have h1 := unitBallVol_pos (m + 1)
    have h2 : 0 < (4 / l₁) ^ (m + 1) := pow_pos (div_pos (by norm_num) hl₁) _
    positivity
  have hrewrite :
      (1 - ((K.card : ℝ) / 2) * closedShellPenalty m s) *
          (unitBallVol (m + 1) /
            |LinearMap.det (Ls : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ]
                EuclideanSpace ℝ (Fin (m + 1)))|) =
        ((1 - ((K.card : ℝ) / 2) * closedShellPenalty m s) * (4 / s) ^ (m + 1)) *
          (unitBallVol (m + 1) / (detAbsL * (4 / l₁) ^ (m + 1))) := by
    rw [hdet_Ls]
    change (1 - ((K.card : ℝ) / 2) * closedShellPenalty m s) *
        (unitBallVol (m + 1) / ((s / l₁) ^ (m + 1) * detAbsL)) = _
    have hpow_ne1 : (s / l₁) ^ (m + 1) ≠ 0 := (pow_pos ht_pos _).ne'
    have hpow_ne2 : (4 / l₁) ^ (m + 1) ≠ 0 := (pow_pos (div_pos (by norm_num) hl₁) _).ne'
    have hpow_ratio : (4 / s) ^ (m + 1) * (s / l₁) ^ (m + 1) = (4 / l₁) ^ (m + 1) := by
      rw [← mul_pow]
      congr 1
      field_simp [hs_pos.ne', hl₁.ne']
    rw [← hpow_ratio]
    field_simp [hdetL_pos.ne', hpow_ne1, hs_pos.ne', hl₁.ne']
  rw [hrewrite]
  suffices hgain : 1 < (1 - ((K.card : ℝ) / 2) * closedShellPenalty m s) * (4 / s) ^ (m + 1) by
    nlinarith
  -- Lower bound `(4 / s)^(m + 1) ≥ 1 + ε / 2` via Bernoulli's inequality.
  have hbern : 1 + ε / 2 ≤ (4 / s) ^ (m + 1) := by
    have h4s : 4 / s = 1 + ε / s := by
      have hsum : (4 : ℝ) = s + ε := by dsimp only [s]; ring
      rw [hsum, add_div, div_self hs_pos.ne']
    have hge_add : 1 + ((m + 1 : ℕ) : ℝ) * (ε / s) ≤ (1 + ε / s) ^ (m + 1) := by
      have hnn : (-2 : ℝ) ≤ ε / s := by
        have : 0 ≤ ε / s := div_nonneg hε_pos.le hs_pos.le
        linarith
      simpa using one_add_mul_le_pow hnn (m + 1)
    have hm_ge2 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      have : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
      exact_mod_cast Nat.succ_le_succ this
    have hε_div : ε / 4 ≤ ε / s :=
      div_le_div_of_nonneg_left hε_pos.le hs_pos hs4.le
    rw [h4s]
    have h2 : ε / 2 ≤ ((m + 1 : ℕ) : ℝ) * (ε / s) := by nlinarith
    linarith
  -- Upper bound `(K.card / 2) * closedShellPenalty m s ≤ C * ε * √ε`.
  have hpen_le : ((K.card : ℝ) / 2) * closedShellPenalty m s ≤ C * (ε * √ε) := by
    dsimp only [s, C, C₀]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (closedShellPenalty_le_const_mul_eps_sqrt hε_pos hε_half)
      (by positivity)
  exact gain_product_gt_one hC_nn hε_pos hε_le_quarter hε_le_C hpen_le hbern

/-- **Universal Non-Sharpness of Blichfeldt's 1949 Bound (Explicit Witness Form)**:
in every dimension `d ≥ 2`, for every full-rank lattice `L` in `ℝ^d` with minimal nonzero vector
length `≥ l₁ > 0`, there exists an explicit covering ratio strictly exceeding Blichfeldt's bound
`vol(B^d) / (|det L| * (4 / l₁)^d)`. -/
theorem exists_unitBallCoveringRatio_gt_blichfeldt {d : ℕ} (hd : 2 ≤ d)
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {l₁ : ℝ} (hl₁ : 0 < l₁)
    (hmin : ∀ z : Fin d → ℤ, z ≠ 0 → l₁ ≤ ‖L (intVec z)‖) :
    ∃ c : ℝ,
      unitBallVol d /
          (|LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| *
            (4 / l₁) ^ d) < c ∧
        UnitBallCoveringRatio d c := by
  cases d with
  | zero => omega
  | succ m =>
    have : NeZero m := ⟨by omega⟩
    exact exists_unitBallCoveringRatio_gt_blichfeldt_succ L hl₁ hmin

/-- **Universal Non-Sharpness of Blichfeldt's 1949 Bound**:
in every dimension `d ≥ 2`, Radó's covering constant `f(B^d)` strictly exceeds the classical
Blichfeldt lattice bound `vol(B^d) / (|det L| * (4 / l₁)^d)` of EVERY full-rank lattice `L` in
`ℝ^d`. -/
theorem radoUnitBallConstant_gt_blichfeldt {d : ℕ} (hd : 2 ≤ d)
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {l₁ : ℝ} (hl₁ : 0 < l₁)
    (hmin : ∀ z : Fin d → ℤ, z ≠ 0 → l₁ ≤ ‖L (intVec z)‖) :
    unitBallVol d /
        (|LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| *
          (4 / l₁) ^ d) < radoUnitBallConstant d := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c, hlt, hc⟩ := exists_unitBallCoveringRatio_gt_blichfeldt hd L hl₁ hmin
  exact lt_of_lt_of_le hlt (le_radoUnitBallConstant hc)

end TruthMines.RadoLatticeCovering
