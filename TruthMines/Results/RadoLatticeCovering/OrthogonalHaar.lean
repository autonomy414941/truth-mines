module

public import TruthMines.Core.MeasureTheory.OrthogonalHaar

/-!
# Orthogonal Group Haar Averaging and Exact Spherical-Cap Identity in `ℝ^d`

The imported orthogonal action supplies the left-invariant probability Haar measure `orthHaar d` on the compact
orthogonal group `Orth d := Matrix.orthogonalGroup (Fin d) ℝ`, as well as transitivity of `Orth d` on
the unit sphere `S^{d-1}` via explicit Householder reflections, and this module establishes the exact
general-dimension spherical-cap averaging identity (`orthHaar_cap_mul_volume_ball_eq_cone`):

For every `d ≥ 1`, every pair of unit vectors `a, w ∈ S^{d-1}`, and every threshold `c ∈ ℝ`,
```text
  orthHaar d {g | c ≤ ⟨a, orthApply g w⟩} * volume B^d
    = volume {q ∈ B^d \ {0} | c * ‖q‖ ≤ q 0}.
```
The proof uses only left-invariance of Haar measure, Tonelli's theorem on `Orth d × ℝ^d`, and
orthogonal invariance of `d`-dimensional Lebesgue measure — with zero trigonometry and zero
discretization.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.RadoLatticeCovering

open MeasureTheory Set Finset
open scoped Matrix BigOperators

export TruthMines.Core.MeasureTheory.OrthogonalHaar (
  Orth instCompactSpaceOrth instIsTopologicalGroupOrth instMeasurableSpaceOrth
  instBorelSpaceOrth orthUniv orthHaar orthHaar_univ
  instIsProbabilityMeasureOrthHaar instIsMulLeftInvariantOrthHaar orthApply orthApply_coord
  orthApply_add orthApply_smul orthApply_one orthApply_mul
  orthApply_inv_apply orthApply_apply_inv inner_eq_sum norm_sq_eq_sum
  inner_orthApply norm_orthApply inner_orthApply_left_inv orthToLinearIsometryEquiv
  orthToLinearIsometryEquiv_apply continuous_orthApply continuous_orthApply_const householderMat
  householderMat_mem_orth exists_orth_apply_eq e0 norm_e0
  inner_e0
)

/-- **Master `O(d)` Spherical-Cap Identity**: for every `d ≥ 1`, unit vectors `a, w ∈ S^{d-1}`,
and threshold `c ∈ ℝ`, the `O(d)` Haar probability of `{g | c ≤ ⟨a, g w⟩}` times `volume B^d`
equals the `d`-dimensional Lebesgue volume of the polar cone `{q ∈ B^d \ {0} | c * ‖q‖ ≤ q₀}`. -/
theorem orthHaar_cap_mul_volume_ball_eq_cone {d : ℕ} [NeZero d]
    (a w : EuclideanSpace ℝ (Fin d)) (ha : ‖a‖ = 1) (hw : ‖w‖ = 1) (c : ℝ) :
    orthHaar d {g : Orth d | c ≤ inner ℝ a (orthApply g w)} *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) =
      volume {q : EuclideanSpace ℝ (Fin d) |
        q ∈ Metric.closedBall 0 1 ∧ q ≠ 0 ∧
        c * ‖q‖ ≤ q.ofLp ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩} := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  let S : Set (Orth d × EuclideanSpace ℝ (Fin d)) :=
    {p | p.2 ∈ B ∧ p.2 ≠ 0 ∧ c * ‖p.2‖ ≤ inner ℝ p.2 (orthApply p.1 w)}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {p : Orth d × EuclideanSpace ℝ (Fin d) | p.2 ∈ B} :=
      measurableSet_closedBall.preimage measurable_snd
    have h2 : MeasurableSet {p : Orth d × EuclideanSpace ℝ (Fin d) | p.2 ≠ 0} :=
      (isClosed_singleton.measurableSet.compl).preimage measurable_snd
    have hc1 : Continuous (fun p : Orth d × EuclideanSpace ℝ (Fin d) => c * ‖p.2‖) :=
      continuous_const.mul (continuous_norm.comp continuous_snd)
    have hc2 : Continuous (fun p : Orth d × EuclideanSpace ℝ (Fin d) =>
        inner ℝ p.2 (orthApply p.1 w)) :=
      continuous_snd.inner ((continuous_orthApply_const w).comp continuous_fst)
    have h3 : MeasurableSet {p : Orth d × EuclideanSpace ℝ (Fin d) |
        c * ‖p.2‖ ≤ inner ℝ p.2 (orthApply p.1 w)} :=
      (isClosed_le hc1 hc2).measurableSet
    exact h1.inter (h2.inter h3)
  have hf_meas : Measurable (S.indicator (fun _ => (1 : ENNReal))) :=
    measurable_const.indicator hS_meas
  let coneSet : Set (EuclideanSpace ℝ (Fin d)) :=
    {q | q ∈ B ∧ q ≠ 0 ∧ c * ‖q‖ ≤ q.ofLp ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩}
  have hcone_meas : MeasurableSet coneSet := by
    have h1 : MeasurableSet B := measurableSet_closedBall
    have h2 : MeasurableSet {q : EuclideanSpace ℝ (Fin d) | q ≠ 0} :=
      isClosed_singleton.measurableSet.compl
    have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin d) => c * ‖q‖) :=
      continuous_const.mul continuous_norm
    have hc2 : Continuous (fun q : EuclideanSpace ℝ (Fin d) =>
        q.ofLp ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩) :=
      PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) _
    exact h1.inter (h2.inter (isClosed_le hc1 hc2).measurableSet)
  -- Way 1: integrate over `q` first, then `g`.
  have hway1 :
      (∫⁻ p, S.indicator (fun _ => (1 : ENNReal)) p ∂((orthHaar d).prod volume)) =
        volume coneSet := by
    rw [lintegral_prod _ hf_meas.aemeasurable]
    have hinner : ∀ g : Orth d,
        (∫⁻ q, S.indicator (fun _ => (1 : ENNReal)) (g, q)) = volume coneSet := by
      intro g
      have hgw_norm : ‖orthApply g w‖ = 1 := by rw [norm_orthApply, hw]
      obtain ⟨k, hk⟩ := exists_orth_apply_eq (norm_e0 d) hgw_norm
      let e := orthToLinearIsometryEquiv k
      have hslice : Prod.mk g ⁻¹' S = e.symm ⁻¹' coneSet := by
        ext q
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, coneSet, B, Metric.mem_closedBall,
          dist_zero_right]
        have heq_inner : inner ℝ q (orthApply g w) = (e.symm q).ofLp ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ := by
          rw [← hk, ← inner_e0]
          change inner ℝ q (orthApply k (e0 d)) = inner ℝ (orthApply k⁻¹ q) (e0 d)
          rw [real_inner_comm, inner_orthApply_left_inv, real_inner_comm]
        have hnorm : ‖e.symm q‖ = ‖q‖ := e.symm.norm_map q
        have hne : e.symm q ≠ 0 ↔ q ≠ 0 := by
          constructor <;> intro h h0
          · exact h (by simp [h0])
          · exact h (e.symm.injective (by simpa using h0))
        rw [heq_inner, hnorm, hne]
      have hind : (fun q => S.indicator (fun _ => (1 : ENNReal)) (g, q)) =
          (Prod.mk g ⁻¹' S).indicator (fun _ => (1 : ENNReal)) := by
        funext q; by_cases hq : (g, q) ∈ S <;> simp [Set.indicator, hq]
      rw [hind, lintegral_indicator (hS_meas.preimage (measurable_prodMk_left)),
        lintegral_one, Measure.restrict_apply_univ, hslice,
        e.symm.measurePreserving.measure_preimage hcone_meas.nullMeasurableSet]
    simp_rw [hinner]
    rw [lintegral_const, orthHaar_univ, mul_one]
  -- Way 2: integrate over `g` first, then `q`.
  let capSet : Set (Orth d) := {g : Orth d | c ≤ inner ℝ a (orthApply g w)}
  have hcap_meas : MeasurableSet capSet := by
    have hc : Continuous (fun g : Orth d => inner ℝ a (orthApply g w)) :=
      continuous_const.inner (continuous_orthApply_const w)
    exact (isClosed_le continuous_const hc).measurableSet
  have hway2 :
      (∫⁻ p, S.indicator (fun _ => (1 : ENNReal)) p ∂((orthHaar d).prod volume)) =
        orthHaar d capSet * volume B := by
    rw [lintegral_prod_symm _ hf_meas.aemeasurable]
    have hinner : ∀ q : EuclideanSpace ℝ (Fin d),
        (∫⁻ g, S.indicator (fun _ => (1 : ENNReal)) (g, q) ∂(orthHaar d)) =
          (B \ {0}).indicator (fun _ => orthHaar d capSet) q := by
      intro q
      by_cases hq : q ∈ B \ {0}
      · rcases hq with ⟨hqB, hqne⟩
        have hqne' : q ≠ 0 := hqne
        have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hqne'
        let qHat : EuclideanSpace ℝ (Fin d) := ‖q‖⁻¹ • q
        have hqHat : ‖qHat‖ = 1 := by
          simp [qHat, norm_smul, inv_mul_cancel₀ hq_pos.ne']
        obtain ⟨h, hh⟩ := exists_orth_apply_eq ha hqHat
        have hslice : (fun g => (g, q)) ⁻¹' S = (fun g : Orth d => h⁻¹ * g) ⁻¹' capSet := by
          ext g
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, capSet, hqB, true_and]
          have hscale : c * ‖q‖ ≤ inner ℝ q (orthApply g w) ↔
              c ≤ inner ℝ qHat (orthApply g w) := by
            rw [show inner ℝ qHat (orthApply g w) = ‖q‖⁻¹ * inner ℝ q (orthApply g w) by
              simp [qHat, inner_smul_left]]
            constructor
            · intro hle
              have := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hq_pos.le)
              rwa [← mul_assoc, mul_comm ‖q‖⁻¹ c, mul_assoc, inv_mul_cancel₀ hq_pos.ne', mul_one] at this
            · intro hle
              have := mul_le_mul_of_nonneg_left hle hq_pos.le
              rw [← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul] at this
              linarith
          rw [hscale, ← hh, inner_orthApply_left_inv, ← orthApply_mul]
          exact ⟨fun h => h.2, fun h => ⟨hqne', h⟩⟩
        have hind : (fun g => S.indicator (fun _ => (1 : ENNReal)) (g, q)) =
            ((fun g => (g, q)) ⁻¹' S).indicator (fun _ => (1 : ENNReal)) := by
          funext g; by_cases hg : (g, q) ∈ S <;> simp [Set.indicator, hg]
        rw [hind, lintegral_indicator (hS_meas.preimage (measurable_prodMk_right)),
          lintegral_one, Measure.restrict_apply_univ, hslice,
          measure_preimage_mul (orthHaar d) h⁻¹ capSet,
          Set.indicator_of_mem (show q ∈ B \ {0} from ⟨hqB, hqne⟩)]
      · have hzero : ∀ g : Orth d, S.indicator (fun _ => (1 : ENNReal)) (g, q) = 0 := by
          intro g
          apply Set.indicator_of_notMem
          rintro ⟨hqB, hqne, _⟩
          exact hq ⟨hqB, hqne⟩
        simp_rw [hzero]
        rw [lintegral_zero, Set.indicator_of_notMem hq]
    simp_rw [hinner]
    have hBs_meas : MeasurableSet (B \ {0}) :=
      measurableSet_closedBall.diff isClosed_singleton.measurableSet
    rw [lintegral_indicator hBs_meas, lintegral_const, Measure.restrict_apply_univ]
    have hvol_diff : volume (B \ {0}) = volume B := by
      have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
      exact measure_sdiff_null (measure_singleton 0)
    rw [hvol_diff]
  exact hway2.symm.trans hway1

end TruthMines.Results.RadoLatticeCovering
