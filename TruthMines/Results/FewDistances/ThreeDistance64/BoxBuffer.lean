module

public import TruthMines.Results.FewDistances.ThreeDistance64.BoxReflection
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Coordinate-box buffers for an arbitrary norm unit ball -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open Set MeasureTheory
open scoped Pointwise ENNReal

theorem volume_coord_smul {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (A : Set (Fin n → ℝ)) :
    volume (s • A) = ENNReal.ofReal (s ^ n) * volume A := by
  simpa only [Module.finrank_fin_fun] using
    Measure.addHaar_smul_of_nonneg (volume : Measure (Fin n → ℝ)) hs A

theorem volume_coord_translate {n : ℕ} (z : Fin n → ℝ) (A : Set (Fin n → ℝ)) :
    volume ((z + ·) '' A) = volume A := by
  have he : (z + ·) '' A = ((-z) + ·) ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_preimage, neg_add_cancel_left] using hy
    · intro hx
      refine ⟨-z + x, hx, ?_⟩
      exact add_neg_cancel_left z x
  rw [he, measure_preimage_add]

theorem coord_closedBall_eq_Icc {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall x r = Icc (fun j => x j - r) (fun j => x j + r) := by
  rw [closedBall_pi x hr]
  ext y
  simp [Real.closedBall_eq_Icc, Pi.le_def]

theorem volume_coord_closedBall_pos {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    0 < volume (Metric.closedBall x r) := by
  rw [coord_closedBall_eq_Icc x hr.le, Real.volume_Icc_pi]
  have h (i : Fin n) : x i + r - (x i - r) = 2 * r := by ring
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by linarith)).ne')

/-- The ball of an arbitrary norm, written in linear coordinates. -/
def pulledBall {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin n → ℝ) ≃L[ℝ] E) (s : ℝ) : Set (Fin n → ℝ) :=
  e ⁻¹' Metric.closedBall 0 s

/-- A finite union of coordinate boxes surrounds a pulled-back unit ball
with arbitrarily small norm slack. Only the box union needs a volume. -/
theorem exists_axisBox_buffer {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (e : (Fin n → ℝ) ≃L[ℝ] E) {eta : ℝ} (heta : 0 < eta) :
    ∃ Q : Set (Fin n → ℝ), IsAxisBoxUnion Q ∧ pulledBall e 1 ⊆ Q ∧
      Q ⊆ pulledBall e (1 + eta) ∧ 0 < volume Q ∧ volume Q ≠ ∞ := by
  classical
  let K := pulledBall e 1
  let δ := eta / (‖(e : (Fin n → ℝ) →L[ℝ] E)‖ + 1)
  have hd : 0 < δ := div_pos heta (by positivity)
  have hK0 : (0 : Fin n → ℝ) ∈ K := by simp [K, pulledBall]
  have hK : IsCompact K := by
    have heq : K = e.symm '' Metric.closedBall (0 : E) 1 := by
      ext z
      constructor
      · intro hz
        exact ⟨e z, hz, e.symm_apply_apply z⟩
      · rintro ⟨y, hy, rfl⟩
        change e (e.symm y) ∈ Metric.closedBall (0 : E) 1
        rwa [e.apply_symm_apply]
    rw [heq]
    exact (isCompact_closedBall (0 : E) 1).image e.symm.continuous
  have hCover : K ⊆ ⋃ (x : K), Metric.ball (x : Fin n → ℝ) δ := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self hd⟩
  obtain ⟨I, hI⟩ := hK.elim_finite_subcover
    (fun x : K => Metric.ball (x : Fin n → ℝ) δ) (fun _ => Metric.isOpen_ball) hCover
  let Q := ⋃ x ∈ I, Metric.closedBall (x : Fin n → ℝ) δ
  have hQBox : IsAxisBoxUnion Q :=
    axisBoxUnion_biUnion_Icc I _ (fun x _ => ⟨_, _, coord_closedBall_eq_Icc x.val hd.le⟩)
  have hKQ : K ⊆ Q := by
    intro z hz
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hI hz)
    obtain ⟨hi,hball⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hi, Metric.ball_subset_closedBall hball⟩⟩
  have hnorm : ‖(e : (Fin n → ℝ) →L[ℝ] E)‖ * δ ≤ eta := by
    have hden : 0 < ‖(e : (Fin n → ℝ) →L[ℝ] E)‖ + 1 := by positivity
    have hprod : δ * (‖(e : (Fin n → ℝ) →L[ℝ] E)‖ + 1) = eta := div_mul_cancel₀ _ hden.ne'
    nlinarith
  have hQK : Q ⊆ pulledBall e (1 + eta) := by
    intro z hz
    obtain ⟨x, hx⟩ := mem_iUnion.mp hz
    obtain ⟨_, hball⟩ := mem_iUnion.mp hx
    have hzx : ‖z - (x : Fin n → ℝ)‖ ≤ δ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hball
    have hdist : ‖e z - e x‖ ≤ eta := by
      rw [← map_sub]
      exact ((e : (Fin n → ℝ) →L[ℝ] E).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left hzx (norm_nonneg _)).trans hnorm)
    have hx1 : ‖e (x : Fin n → ℝ)‖ ≤ 1 := by
      have hx := x.property
      simpa only [K, pulledBall, mem_preimage, Metric.mem_closedBall, dist_zero_right] using hx
    change e z ∈ Metric.closedBall 0 (1 + eta)
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖e z‖ = ‖(e z - e x) + e x‖ := by rw [sub_add_cancel]
      _ ≤ ‖e z - e x‖ + ‖e x‖ := norm_add_le _ _
      _ ≤ 1 + eta := by linarith
  have hQpos : 0 < volume Q := by
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hKQ hK0)
    obtain ⟨hi,_⟩ := mem_iUnion.mp hx
    have hsub : Metric.closedBall (x : Fin n → ℝ) δ ⊆ Q :=
      fun y hy => mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hi, hy⟩⟩
    exact (volume_coord_closedBall_pos x.val hd).trans_le (measure_mono hsub)
  exact ⟨Q, hQBox, hKQ, hQK, hQpos, hQBox.isCompact.measure_ne_top⟩

end TruthMines.FewDistances.ThreeDistance64
