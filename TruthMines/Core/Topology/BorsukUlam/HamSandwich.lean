/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TruthMines.Core.Topology.BorsukUlam.BorsukUlam
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Ham Sandwich Theorem (Measure-Theoretic, Lebesgue, and Discrete Forms)

Proves the arbitrary-dimension Ham Sandwich theorem as a direct application of the
Borsuk–Ulam theorem (`borsuk_ulam_sphere`):

* `ham_sandwich_measure`: For any `n ≥ 1` and `n` finite Borel measures `μ 0, …, μ (n - 1)` on
  `EuclideanSpace ℝ (Fin n)` that vanish on every affine hyperplane, there exist a unit vector
  `v` (`‖v‖ = 1`) and `c : ℝ` such that the hyperplane `{x | ⟪v, x⟫_ℝ = c}` simultaneously
  bisects every `μ i`:
  `μ i {x | c < ⟪v, x⟫_ℝ} = μ i {x | ⟪v, x⟫_ℝ < c}` (and both equal the closed half-space
  measures and half the total mass). (Matoušek 2003, Theorem 3.1.1.)
* `ham_sandwich_volume`: Specialization to `n` subsets of `EuclideanSpace ℝ (Fin n)` of finite
  Lebesgue measure.
* `ham_sandwich_finset`: Discrete Ham Sandwich theorem for `n` finite point sets
  `P 0, …, P (n - 1)` in `EuclideanSpace ℝ (Fin n)`, deduced from `ham_sandwich_measure` via
  `ε`-ball smoothing and compactness of `S^n`, with no general-position assumption required.
  (Matoušek 2003, Theorem 3.1.2.)

## References

* J. Matoušek, *Using the Borsuk–Ulam Theorem: Lectures on Topological Methods in Combinatorics
  and Geometry*, Springer Universitext (2003), Section 3.1, Theorems 3.1.1 and 3.1.2.
* A. H. Stone and J. W. Tukey, *Generalized "sandwich" theorems*, Duke Mathematical Journal
  **9** (1942), 356–359.
-/

@[expose] public section

set_option autoImplicit false

open scoped InnerProductSpace ENNReal
open Filter MeasureTheory Set Topology

namespace TruthMines.Core.Topology.BorsukUlam

/-! ### 1. Half-Space Measures and Continuity on `S^n` -/

/-- Extract the normal direction `v ∈ ℝ^n` (first `n` coordinates) from a unit vector
`u ∈ S^n ⊂ ℝ^{n + 1}`. -/
private noncomputable def sphereNormal {n : ℕ}
    (u : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n => u i.castSucc)

/-- Extract the offset `t ∈ ℝ` (last coordinate) from `u ∈ S^n ⊂ ℝ^{n + 1}`. -/
private noncomputable def sphereOffset {n : ℕ}
    (u : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  u (Fin.last n)

private lemma sphereNormal_neg {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereNormal (-u) = -sphereNormal u := by
  ext i; simp [sphereNormal]

private lemma sphereOffset_neg {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereOffset (-u) = -sphereOffset u := by
  simp [sphereOffset]

private lemma continuous_sphereNormal {n : ℕ} :
    Continuous (@sphereNormal n) := by
  unfold sphereNormal
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  exact (EuclideanSpace.proj i.castSucc).continuous

private lemma continuous_sphereOffset {n : ℕ} :
    Continuous (@sphereOffset n) :=
  (EuclideanSpace.proj (Fin.last n)).continuous

private lemma norm_sq_sphereNormal_add_offset {n : ℕ}
    (u : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖sphereNormal u‖ ^ 2 + (sphereOffset u) ^ 2 = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [sphereNormal, sphereOffset, Real.norm_eq_abs, sq_abs]

/-- The open positive half-space `{x ∈ ℝ^n | 0 < ⟪sphereNormal u, x⟫_ℝ + sphereOffset u}`. -/
private def openPosHalfSpace {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 < ⟪sphereNormal u, x⟫_ℝ + sphereOffset u}

private lemma isOpen_openPosHalfSpace {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1))) :
    IsOpen (openPosHalfSpace u) :=
  isOpen_lt continuous_const ((continuous_const.inner continuous_id).add continuous_const)

private lemma openPosHalfSpace_neg {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1))) :
    openPosHalfSpace (-u) = {x | ⟪sphereNormal u, x⟫_ℝ + sphereOffset u < 0} := by
  ext x
  simp only [openPosHalfSpace, sphereNormal_neg, sphereOffset_neg, inner_neg_left,
    Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- Continuity of `u ↦ (μ (openPosHalfSpace u)).toReal` on `S^n` for any finite Borel measure `μ`
that vanishes on every affine hyperplane. -/
private lemma continuous_measure_openPosHalfSpace {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ]
    (hhyper : ∀ (v : EuclideanSpace ℝ (Fin n)), v ≠ 0 → ∀ c : ℝ,
      μ {x | ⟪v, x⟫_ℝ = c} = 0) :
    Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      (μ (openPosHalfSpace u.1)).toReal) := by
  rw [continuous_iff_seqContinuous]
  intro u u₀ hu
  let F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k =>
    Set.indicator (openPosHalfSpace (u k).1) (1 : EuclideanSpace ℝ (Fin n) → ℝ)
  let f : EuclideanSpace ℝ (Fin n) → ℝ :=
    Set.indicator (openPosHalfSpace u₀.1) (1 : EuclideanSpace ℝ (Fin n) → ℝ)
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) μ := fun k =>
    aestronglyMeasurable_const.indicator (isOpen_openPosHalfSpace _).measurableSet
  have hbound : Integrable (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ)) μ :=
    integrable_const 1
  have hF_le : ∀ k, ∀ᵐ x ∂μ, ‖F k x‖ ≤ 1 := fun k =>
    Eventually.of_forall fun x => by
      by_cases hx : x ∈ openPosHalfSpace (u k).1
      · simp [F, hx]
      · simp [F, hx]
  have hnull : μ {x | ⟪sphereNormal u₀.1, x⟫_ℝ + sphereOffset u₀.1 = 0} = 0 := by
    by_cases hv : sphereNormal u₀.1 = 0
    · have hnorm1 : ‖u₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
      have hoff : (sphereOffset u₀.1) ^ 2 = 1 := by
        have hsq := norm_sq_sphereNormal_add_offset u₀.1
        rw [hv, norm_zero, zero_pow two_ne_zero, zero_add, hnorm1, one_pow] at hsq
        exact hsq
      have hoff_ne : sphereOffset u₀.1 ≠ 0 := by
        intro h0; rw [h0] at hoff; norm_num at hoff
      have hemp : {x : EuclideanSpace ℝ (Fin n) |
          ⟪sphereNormal u₀.1, x⟫_ℝ + sphereOffset u₀.1 = 0} = ∅ := by
        ext x; simp [hv, hoff_ne]
      rw [hemp, measure_empty]
    · have heq : {x : EuclideanSpace ℝ (Fin n) |
          ⟪sphereNormal u₀.1, x⟫_ℝ + sphereOffset u₀.1 = 0} =
          {x | ⟪sphereNormal u₀.1, x⟫_ℝ = -sphereOffset u₀.1} := by
        ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
      rw [heq]
      exact hhyper (sphereNormal u₀.1) hv (-sphereOffset u₀.1)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun k => F k x) atTop (𝓝 (f x)) := by
    have hae : ∀ᵐ x ∂μ, ⟪sphereNormal u₀.1, x⟫_ℝ + sphereOffset u₀.1 ≠ 0 := by
      rw [ae_iff]
      simpa using hnull
    filter_upwards [hae] with x hx
    have hval_tend : Tendsto (fun k => ⟪sphereNormal (u k).1, x⟫_ℝ + sphereOffset (u k).1)
        atTop (𝓝 (⟪sphereNormal u₀.1, x⟫_ℝ + sphereOffset u₀.1)) := by
      have hu_val : Tendsto (fun k => (u k).1) atTop (𝓝 u₀.1) :=
        continuous_subtype_val.tendsto u₀ |>.comp hu
      exact ((continuous_sphereNormal.tendsto u₀.1 |>.comp hu_val).inner tendsto_const_nhds).add
        (continuous_sphereOffset.tendsto u₀.1 |>.comp hu_val)
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hev : ∀ᶠ k in atTop, ⟪sphereNormal (u k).1, x⟫_ℝ + sphereOffset (u k).1 < 0 :=
        hval_tend.eventually (Iio_mem_nhds hlt)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with k hk
      have h1 : x ∉ openPosHalfSpace (u k).1 := by
        simp only [openPosHalfSpace, Set.mem_ofPred_eq]; linarith
      have h2 : x ∉ openPosHalfSpace u₀.1 := by
        simp only [openPosHalfSpace, Set.mem_ofPred_eq]; linarith
      simp [F, f, h1, h2]
    · have hev : ∀ᶠ k in atTop, 0 < ⟪sphereNormal (u k).1, x⟫_ℝ + sphereOffset (u k).1 :=
        hval_tend.eventually (Ioi_mem_nhds hgt)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with k hk
      have h1 : x ∈ openPosHalfSpace (u k).1 := hk
      have h2 : x ∈ openPosHalfSpace u₀.1 := hgt
      simp [F, f, h1, h2]
  have hdct := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    hF_meas hbound hF_le hlim
  have hInt : ∀ s : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet s →
      ∫ x, s.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x ∂μ = (μ s).toReal := fun s hs => by
    rw [integral_indicator_one hs, Measure.real]
  change Tendsto (fun k => (μ (openPosHalfSpace (u k).1)).toReal) atTop
    (𝓝 (μ (openPosHalfSpace u₀.1)).toReal)
  simpa only [F, f, hInt _ (isOpen_openPosHalfSpace _).measurableSet] using hdct

/-! ### 2. Measure-Theoretic Ham Sandwich Theorem -/

/-- **Ham Sandwich Theorem (Measure-Theoretic Form)** (Matoušek 2003, Theorem 3.1.1).
Given `n ≥ 1` and `n` finite Borel measures `μ 0, …, μ (n - 1)` on `EuclideanSpace ℝ (Fin n)`
each vanishing on every affine hyperplane, there exist a unit vector `v` (`‖v‖ = 1`) and a
threshold `c : ℝ` such that for every `i : Fin n`:
- `μ i {x | c < ⟪v, x⟫_ℝ} = μ i {x | ⟪v, x⟫_ℝ < c}`,
- `μ i {x | c ≤ ⟪v, x⟫_ℝ} = μ i {x | ⟪v, x⟫_ℝ ≤ c}`, and
- `2 * μ i {x | c < ⟪v, x⟫_ℝ} = μ i Set.univ`. -/
theorem ham_sandwich_measure {n : ℕ} (hn : 0 < n)
    (μ : Fin n → Measure (EuclideanSpace ℝ (Fin n)))
    [∀ i, IsFiniteMeasure (μ i)]
    (hhyper : ∀ (i : Fin n) (v : EuclideanSpace ℝ (Fin n)), v ≠ 0 → ∀ c : ℝ,
      μ i {x | ⟪v, x⟫_ℝ = c} = 0) :
    ∃ (v : EuclideanSpace ℝ (Fin n)) (c : ℝ), ‖v‖ = 1 ∧
      ∀ i : Fin n,
        μ i {x | c < ⟪v, x⟫_ℝ} = μ i {x | ⟪v, x⟫_ℝ < c} ∧
        μ i {x | c ≤ ⟪v, x⟫_ℝ} = μ i {x | ⟪v, x⟫_ℝ ≤ c} ∧
        2 * μ i {x | c < ⟪v, x⟫_ℝ} = μ i Set.univ := by
  have hfinish : ∀ (v : EuclideanSpace ℝ (Fin n)) (c : ℝ), ‖v‖ = 1 →
      (∀ i, μ i {x | c < ⟪v, x⟫_ℝ} = μ i {x | ⟪v, x⟫_ℝ < c}) →
      ∀ i : Fin n,
        μ i {x | c < ⟪v, x⟫_ℝ} = μ i {x | ⟪v, x⟫_ℝ < c} ∧
        μ i {x | c ≤ ⟪v, x⟫_ℝ} = μ i {x | ⟪v, x⟫_ℝ ≤ c} ∧
        2 * μ i {x | c < ⟪v, x⟫_ℝ} = μ i Set.univ := by
    intro v c hv heq i
    have hv0 : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv; norm_num at hv
    have h0 : μ i {x | ⟪v, x⟫_ℝ = c} = 0 := hhyper i v hv0 c
    have hneg_m : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ⟪v, x⟫_ℝ < c} :=
      (isOpen_lt (continuous_const.inner continuous_id) continuous_const).measurableSet
    have hzero_m : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ⟪v, x⟫_ℝ = c} :=
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
    have hge_eq : μ i {x | c ≤ ⟪v, x⟫_ℝ} = μ i {x | c < ⟪v, x⟫_ℝ} := by
      have hunion : {x : EuclideanSpace ℝ (Fin n) | c ≤ ⟪v, x⟫_ℝ} =
          {x | c < ⟪v, x⟫_ℝ} ∪ {x | ⟪v, x⟫_ℝ = c} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_union]; exact le_iff_lt_or_eq.trans (by tauto)
      have hdisj : Disjoint {x : EuclideanSpace ℝ (Fin n) | c < ⟪v, x⟫_ℝ}
          {x | ⟪v, x⟫_ℝ = c} := Set.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [Set.mem_ofPred_eq] at hx1 hx2; linarith
      rw [hunion, measure_union hdisj hzero_m, h0, add_zero]
    have hle_eq : μ i {x | ⟪v, x⟫_ℝ ≤ c} = μ i {x | ⟪v, x⟫_ℝ < c} := by
      have hunion : {x : EuclideanSpace ℝ (Fin n) | ⟪v, x⟫_ℝ ≤ c} =
          {x | ⟪v, x⟫_ℝ < c} ∪ {x | ⟪v, x⟫_ℝ = c} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_union]; exact le_iff_lt_or_eq
      have hdisj : Disjoint {x : EuclideanSpace ℝ (Fin n) | ⟪v, x⟫_ℝ < c}
          {x | ⟪v, x⟫_ℝ = c} := Set.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [Set.mem_ofPred_eq] at hx1 hx2; linarith
      rw [hunion, measure_union hdisj hzero_m, h0, add_zero]
    have htot : μ i {x | c < ⟪v, x⟫_ℝ} + μ i {x | ⟪v, x⟫_ℝ < c} = μ i Set.univ := by
      have hunion : ({x : EuclideanSpace ℝ (Fin n) | c < ⟪v, x⟫_ℝ} ∪
          {x | ⟪v, x⟫_ℝ < c}) ∪ {x | ⟪v, x⟫_ℝ = c} = Set.univ := by
        ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rcases lt_trichotomy c ⟪v, x⟫_ℝ with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h.symm
        · exact Or.inl (Or.inr h)
      have hdisj1 : Disjoint {x : EuclideanSpace ℝ (Fin n) | c < ⟪v, x⟫_ℝ}
          {x | ⟪v, x⟫_ℝ < c} := Set.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [Set.mem_ofPred_eq] at hx1 hx2; linarith
      have hdisj2 : Disjoint ({x : EuclideanSpace ℝ (Fin n) | c < ⟪v, x⟫_ℝ} ∪
          {x | ⟪v, x⟫_ℝ < c}) {x | ⟪v, x⟫_ℝ = c} := Set.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [Set.mem_union, Set.mem_ofPred_eq] at hx1 hx2
        rcases hx1 with h1 | h1 <;> linarith
      rw [← hunion, measure_union hdisj2 hzero_m, h0, add_zero, measure_union hdisj1 hneg_m]
    refine ⟨heq i, by rw [hge_eq, hle_eq, heq i], ?_⟩
    rw [two_mul, ← htot, heq i]
  by_cases hall_zero : ∀ i : Fin n, μ i Set.univ = 0
  · let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    refine ⟨e₀, 0, he₀, hfinish e₀ 0 he₀ fun i => ?_⟩
    have h1 : μ i {x | 0 < ⟪e₀, x⟫_ℝ} = 0 :=
      le_antisymm ((measure_mono (Set.subset_univ _)).trans (le_of_eq (hall_zero i))) bot_le
    have h2 : μ i {x | ⟪e₀, x⟫_ℝ < 0} = 0 :=
      le_antisymm ((measure_mono (Set.subset_univ _)).trans (le_of_eq (hall_zero i))) bot_le
    rw [h1, h2]
  · push Not at hall_zero
    rcases hall_zero with ⟨i₀, hi₀⟩
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → (Fin n → ℝ) :=
      fun u i => (μ i (openPosHalfSpace u.1)).toReal
    have hf_cont : Continuous f :=
      continuous_pi fun i => continuous_measure_openPosHalfSpace (μ i) (hhyper i)
    obtain ⟨u, hu⟩ := borsuk_ulam_sphere hf_cont
    have hmeas_eq : ∀ i : Fin n, μ i (openPosHalfSpace (-u.1)) = μ i (openPosHalfSpace u.1) := by
      intro i
      have hreal : (μ i (openPosHalfSpace (-u.1))).toReal =
          (μ i (openPosHalfSpace u.1)).toReal := congrFun hu i
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
    have hv_ne : sphereNormal u.1 ≠ 0 := by
      intro hv0
      have hnorm1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hoff : (sphereOffset u.1) ^ 2 = 1 := by
        have hsq := norm_sq_sphereNormal_add_offset u.1
        rw [hv0, norm_zero, zero_pow two_ne_zero, zero_add, hnorm1, one_pow] at hsq
        exact hsq
      have hpm : sphereOffset u.1 = 1 ∨ sphereOffset u.1 = -1 := sq_eq_one_iff.mp hoff
      have heq₀ := hmeas_eq i₀
      rw [openPosHalfSpace_neg] at heq₀
      rcases hpm with h1 | h1
      · have hpos : openPosHalfSpace u.1 = Set.univ := by
          ext x; simp [openPosHalfSpace, hv0, h1]
        have hneg : {x : EuclideanSpace ℝ (Fin n) |
            ⟪sphereNormal u.1, x⟫_ℝ + sphereOffset u.1 < 0} = ∅ := by
          ext x; simp [hv0, h1]
        rw [hpos, hneg, measure_empty] at heq₀
        exact hi₀ heq₀.symm
      · have hpos : openPosHalfSpace u.1 = ∅ := by
          ext x; simp [openPosHalfSpace, hv0, h1]
        have hneg : {x : EuclideanSpace ℝ (Fin n) |
            ⟪sphereNormal u.1, x⟫_ℝ + sphereOffset u.1 < 0} = Set.univ := by
          ext x; simp [hv0, h1]
        rw [hpos, hneg, measure_empty] at heq₀
        exact hi₀ heq₀
    set v₀ := sphereNormal u.1
    set r := ‖v₀‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hv_ne
    let v : EuclideanSpace ℝ (Fin n) := r⁻¹ • v₀
    let c : ℝ := -sphereOffset u.1 / r
    have hv_norm : ‖v‖ = 1 := by
      simp only [v, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos]
      exact inv_mul_cancel₀ hr_pos.ne'
    refine ⟨v, c, hv_norm, hfinish v c hv_norm fun i => ?_⟩
    have hgt : {x : EuclideanSpace ℝ (Fin n) | c < ⟪v, x⟫_ℝ} = openPosHalfSpace u.1 := by
      ext x
      simp only [Set.mem_ofPred_eq, openPosHalfSpace, v, c, real_inner_smul_left]
      constructor <;> intro h
      · have := mul_lt_mul_of_pos_left h hr_pos
        rw [mul_div_cancel₀ _ hr_pos.ne', ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at this
        linarith
      · rw [div_lt_iff₀ hr_pos, mul_comm, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
        linarith
    have hlt : {x : EuclideanSpace ℝ (Fin n) | ⟪v, x⟫_ℝ < c} = openPosHalfSpace (-u.1) := by
      ext x
      rw [openPosHalfSpace_neg]
      simp only [Set.mem_ofPred_eq, v, c, real_inner_smul_left]
      constructor <;> intro h
      · have := mul_lt_mul_of_pos_left h hr_pos
        rw [mul_div_cancel₀ _ hr_pos.ne', ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at this
        linarith
      · rw [lt_div_iff₀ hr_pos, mul_comm, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
        linarith
    rw [hgt, hlt, hmeas_eq i]

/-! ### 3. Lebesgue-Volume and Discrete Ham Sandwich Corollaries -/

/-- Every affine hyperplane `{x | ⟪v, x⟫_ℝ = c}` (`v ≠ 0`) has zero Lebesgue measure in
`EuclideanSpace ℝ (Fin n)`. -/
private lemma volume_hyperplane_eq_zero {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (c : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) {x | ⟪v, x⟫_ℝ = c} = 0 := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker (innerSL ℝ v).toLinearMap
  have hK_ne : K ≠ ⊤ := by
    intro htop
    have hv_mem : v ∈ K := htop ▸ Submodule.mem_top
    have h0 : ⟪v, v⟫_ℝ = 0 := hv_mem
    exact hv (inner_self_eq_zero.mp h0)
  let x₀ : EuclideanSpace ℝ (Fin n) := (c / ‖v‖ ^ 2) • v
  have hx₀ : ⟪v, x₀⟫_ℝ = c := by
    simp only [x₀, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    exact div_mul_cancel₀ c hnorm
  have hpre : {x : EuclideanSpace ℝ (Fin n) | ⟪v, x⟫_ℝ = c} =
      (fun x => x + (-x₀)) ⁻¹' (K : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, K, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_add_right, inner_neg_right, hx₀]
    constructor <;> intro h <;> linarith
  rw [hpre, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume K hK_ne

/-- **Ham Sandwich Theorem (Lebesgue Measure Form)** (Matoušek 2003, §3.1).
Given `n ≥ 1` and `n` sets `A 0, …, A (n - 1)` in `EuclideanSpace ℝ (Fin n)` of finite Lebesgue
measure (`volume (A i) < ⊤`), there exist a unit vector `v` (`‖v‖ = 1`) and `c : ℝ` such that
the hyperplane `{x | ⟪v, x⟫_ℝ = c}` simultaneously bisects the volume of every `A i`. -/
theorem ham_sandwich_volume {n : ℕ} (hn : 0 < n)
    (A : Fin n → Set (EuclideanSpace ℝ (Fin n)))
    (hfin : ∀ i, volume (A i) < ⊤) :
    ∃ (v : EuclideanSpace ℝ (Fin n)) (c : ℝ), ‖v‖ = 1 ∧
      ∀ i : Fin n,
        volume (A i ∩ {x | c < ⟪v, x⟫_ℝ}) = volume (A i ∩ {x | ⟪v, x⟫_ℝ < c}) ∧
        volume (A i ∩ {x | c ≤ ⟪v, x⟫_ℝ}) = volume (A i ∩ {x | ⟪v, x⟫_ℝ ≤ c}) ∧
        2 * volume (A i ∩ {x | c < ⟪v, x⟫_ℝ}) = volume (A i) := by
  let μ : Fin n → Measure (EuclideanSpace ℝ (Fin n)) := fun i => volume.restrict (A i)
  have : ∀ i, IsFiniteMeasure (μ i) := fun i =>
    ⟨by simpa [μ, Measure.restrict_apply_univ] using hfin i⟩
  have hhyper : ∀ (i : Fin n) (v : EuclideanSpace ℝ (Fin n)), v ≠ 0 → ∀ c : ℝ,
      μ i {x | ⟪v, x⟫_ℝ = c} = 0 := by
    intro i v hv c
    have hcl : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ⟪v, x⟫_ℝ = c} :=
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
    rw [Measure.restrict_apply hcl]
    exact measure_mono_null Set.inter_subset_left (volume_hyperplane_eq_zero hv c)
  obtain ⟨v, c, hv, hbis⟩ := ham_sandwich_measure hn μ hhyper
  refine ⟨v, c, hv, fun i => ?_⟩
  rcases hbis i with ⟨h1, h2, h3⟩
  have hopen_gt : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | c < ⟪v, x⟫_ℝ} :=
    (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet
  have hopen_lt : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ⟪v, x⟫_ℝ < c} :=
    (isOpen_lt (continuous_const.inner continuous_id) continuous_const).measurableSet
  have hcl_ge : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | c ≤ ⟪v, x⟫_ℝ} :=
    (isClosed_le continuous_const (continuous_const.inner continuous_id)).measurableSet
  have hcl_le : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ⟪v, x⟫_ℝ ≤ c} :=
    (isClosed_le (continuous_const.inner continuous_id) continuous_const).measurableSet
  simp only [μ, Measure.restrict_apply hopen_gt, Measure.restrict_apply hopen_lt,
    Measure.restrict_apply hcl_ge, Measure.restrict_apply hcl_le, Measure.restrict_apply_univ,
    Set.inter_comm _ (A i)] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **Discrete Ham Sandwich Theorem** (Matoušek 2003, Theorem 3.1.2).
Given `n ≥ 1` and `n` finite point sets `P 0, …, P (n - 1)` in `EuclideanSpace ℝ (Fin n)`
(with no general-position assumption), there exist a unit vector `v` (`‖v‖ = 1`) and `c : ℝ`
such that each open half-space `{x | c < ⟪v, x⟫_ℝ}` and `{x | ⟪v, x⟫_ℝ < c}` contains at most
`⌊|P i| / 2⌋` points of `P i` (equivalently `2 * |P_i^±| ≤ |P_i|`). -/
theorem ham_sandwich_finset {n : ℕ} (hn : 0 < n)
    (P : Fin n → Finset (EuclideanSpace ℝ (Fin n))) :
    ∃ (v : EuclideanSpace ℝ (Fin n)) (c : ℝ), ‖v‖ = 1 ∧
      ∀ i : Fin n,
        2 * ((P i).filter (fun x => c < ⟪v, x⟫_ℝ)).card ≤ (P i).card ∧
        2 * ((P i).filter (fun x => ⟪v, x⟫_ℝ < c)).card ≤ (P i).card := by
  classical
  by_cases hempty : ∀ i : Fin n, P i = ∅
  · let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    refine ⟨e₀, 0, by simp [e₀], fun i => by simp [hempty i]⟩
  · push Not at hempty
    rcases hempty with ⟨i₀, hi₀⟩
    have hstep : ∀ k : ℕ, ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ∀ i : Fin n,
          let ε : ℝ := 1 / ((k : ℝ) + 1)
          2 * (∑ p ∈ P i, volume (Metric.ball p ε ∩ openPosHalfSpace u.1)) =
            ((P i).card : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε) ∧
          2 * (∑ p ∈ P i, volume (Metric.ball p ε ∩ openPosHalfSpace (-u.1))) =
            ((P i).card : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε) := by
      intro k
      let ε : ℝ := 1 / ((k : ℝ) + 1)
      have hε : 0 < ε := by positivity
      let μ : Fin n → Measure (EuclideanSpace ℝ (Fin n)) := fun i =>
        ∑ p ∈ P i, volume.restrict (Metric.ball p ε)
      have : ∀ i, IsFiniteMeasure (μ i) := by
        intro i
        refine ⟨?_⟩
        simp only [μ, Measure.coe_finsetSum, Finset.sum_apply, Measure.restrict_apply_univ]
        exact ENNReal.sum_lt_top.mpr fun p _ => measure_ball_lt_top
      have hhyper : ∀ (i : Fin n) (v : EuclideanSpace ℝ (Fin n)), v ≠ 0 → ∀ c : ℝ,
          μ i {x | ⟪v, x⟫_ℝ = c} = 0 := by
        intro i v hv c
        have hcl : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ⟪v, x⟫_ℝ = c} :=
          (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
        simp only [μ, Measure.coe_finsetSum, Finset.sum_apply, Measure.restrict_apply hcl]
        refine Finset.sum_eq_zero fun p _ =>
          measure_mono_null Set.inter_subset_left (volume_hyperplane_eq_zero hv c)
      obtain ⟨v, c, hv, hbis⟩ := ham_sandwich_measure hn μ hhyper
      let s : ℝ := Real.sqrt (1 + c ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
      let u_raw : EuclideanSpace ℝ (Fin (n + 1)) :=
        WithLp.toLp 2 (Fin.snoc (fun j => v j / s) (-c / s))
      have hu_sphere : u_raw ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        have hsq : ‖u_raw‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
          simp only [u_raw, Real.norm_eq_abs, sq_abs, Fin.snoc_castSucc, Fin.snoc_last]
          have hsum_v : ∑ j : Fin n, (v j / s) ^ 2 = ‖v‖ ^ 2 / s ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [div_pow]
          change ∑ j : Fin n, (v j / s) ^ 2 + (-c / s) ^ 2 = 1
          rw [hsum_v, hv, one_pow, div_pow, neg_sq, ← add_div, Real.sq_sqrt (by positivity),
            div_self (by positivity)]
        nlinarith [norm_nonneg u_raw]
      refine ⟨⟨u_raw, hu_sphere⟩, fun i => ?_⟩
      have hpos_eq : openPosHalfSpace u_raw = {x | c < ⟪v, x⟫_ℝ} := by
        ext x
        simp only [openPosHalfSpace, Set.mem_ofPred_eq]
        have hinner : ⟪sphereNormal u_raw, x⟫_ℝ = ⟪v, x⟫_ℝ / s := by
          rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [sphereNormal, u_raw, Fin.snoc_castSucc, RCLike.inner_apply, conj_trivial]
          ring
        have hoff : sphereOffset u_raw = -c / s := by simp [sphereOffset, u_raw]
        rw [hinner, hoff, ← add_div, div_pos_iff_of_pos_right hs_pos]
        constructor <;> intro h <;> linarith
      have hneg_eq : openPosHalfSpace (-u_raw) = {x | ⟪v, x⟫_ℝ < c} := by
        ext x
        rw [openPosHalfSpace_neg]
        simp only [Set.mem_ofPred_eq]
        have hinner : ⟪sphereNormal u_raw, x⟫_ℝ = ⟪v, x⟫_ℝ / s := by
          rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [sphereNormal, u_raw, Fin.snoc_castSucc, RCLike.inner_apply, conj_trivial]
          ring
        have hoff : sphereOffset u_raw = -c / s := by simp [sphereOffset, u_raw]
        rw [hinner, hoff, ← add_div, div_neg_iff]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith
        · intro h; exact Or.inr ⟨by linarith, hs_pos⟩
      have hball_vol : ∀ p : EuclideanSpace ℝ (Fin n),
          volume (Metric.ball p ε) = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε) := by
        intro p
        have hpre : Metric.ball p ε = (fun x => x + (-p)) ⁻¹' Metric.ball 0 ε := by
          ext x
          simp only [Metric.mem_ball, Set.mem_preimage, dist_eq_norm, sub_zero, ← sub_eq_add_neg]
        rw [hpre, measure_preimage_add_right]
      have htot : μ i Set.univ =
          ((P i).card : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε) := by
        simp only [μ, Measure.coe_finsetSum, Finset.sum_apply, Measure.restrict_apply_univ,
          hball_vol, Finset.sum_const, nsmul_eq_mul]
      rcases hbis i with ⟨h1, _, h3⟩
      have hpos_m : MeasurableSet (openPosHalfSpace u_raw) :=
        (isOpen_openPosHalfSpace u_raw).measurableSet
      have hneg_m : MeasurableSet (openPosHalfSpace (-u_raw)) :=
        (isOpen_openPosHalfSpace (-u_raw)).measurableSet
      have hsum_pos : μ i (openPosHalfSpace u_raw) =
          ∑ p ∈ P i, volume (Metric.ball p ε ∩ openPosHalfSpace u_raw) := by
        simp only [μ, Measure.coe_finsetSum, Finset.sum_apply, Measure.restrict_apply hpos_m,
          Set.inter_comm (openPosHalfSpace u_raw)]
      have hsum_neg : μ i (openPosHalfSpace (-u_raw)) =
          ∑ p ∈ P i, volume (Metric.ball p ε ∩ openPosHalfSpace (-u_raw)) := by
        simp only [μ, Measure.coe_finsetSum, Finset.sum_apply, Measure.restrict_apply hneg_m,
          Set.inter_comm (openPosHalfSpace (-u_raw))]
      rw [← hpos_eq] at h1 h3
      rw [← hneg_eq] at h1
      dsimp only
      change 2 * ∑ p ∈ P i, volume (Metric.ball p ε ∩ openPosHalfSpace u_raw) =
            ((P i).card : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε) ∧
          2 * ∑ p ∈ P i, volume (Metric.ball p ε ∩ openPosHalfSpace (-u_raw)) =
            ((P i).card : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε)
      rw [← hsum_pos, ← hsum_neg, ← htot]
      exact ⟨h3, by rw [← h1]; exact h3⟩
    choose u hu_bis using hstep
    have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      isCompact_sphere 0 1
    obtain ⟨u₀, hu₀_mem, φ, hφ_mono, hφ_tend⟩ :=
      hcomp.tendsto_subseq (x := fun k => (u k).1) fun k => (u k).2
    -- General counting limit: any unit-sphere sequence `seq m → w` bisecting the `ε`-ball sums bounds `|P_i ∩ H^+(w)|`.
    have hcard_le : ∀ (seq : ℕ → EuclideanSpace ℝ (Fin (n + 1)))
        (w : EuclideanSpace ℝ (Fin (n + 1)))
        (hnorm_seq : ∀ m, ‖seq m‖ = 1)
        (hseq : Tendsto seq atTop (𝓝 w))
        (hbis_seq : ∀ (m : ℕ) (i : Fin n),
          2 * (∑ p ∈ P i, volume (Metric.ball p (1 / ((φ m : ℝ) + 1)) ∩ openPosHalfSpace (seq m))) =
            ((P i).card : ℝ≥0∞) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / ((φ m : ℝ) + 1))))
        (i : Fin n),
        2 * ((P i).filter (fun x => x ∈ openPosHalfSpace w)).card ≤ (P i).card := by
      intro seq w hnorm_seq hseq hbis_seq i
      set Q := (P i).filter (fun x => x ∈ openPosHalfSpace w)
      have hev_p : ∀ p ∈ Q, ∀ᶠ m in atTop,
          Metric.ball p (1 / ((φ m : ℝ) + 1)) ⊆ openPosHalfSpace (seq m) := by
        intro p hp
        have hp_pos : 0 < ⟪sphereNormal w, p⟫_ℝ + sphereOffset w :=
          (Finset.mem_filter.mp hp).2
        set δ := (⟪sphereNormal w, p⟫_ℝ + sphereOffset w) / 2
        have hδ : 0 < δ := by positivity
        have hδ_lt : δ < ⟪sphereNormal w, p⟫_ℝ + sphereOffset w := by
          dsimp only [δ]; linarith
        have hval_tend : Tendsto (fun m => ⟪sphereNormal (seq m), p⟫_ℝ + sphereOffset (seq m))
            atTop (𝓝 (⟪sphereNormal w, p⟫_ℝ + sphereOffset w)) :=
          ((continuous_sphereNormal.tendsto w |>.comp hseq).inner tendsto_const_nhds).add
            (continuous_sphereOffset.tendsto w |>.comp hseq)
        have h1 : ∀ᶠ m in atTop, δ < ⟪sphereNormal (seq m), p⟫_ℝ + sphereOffset (seq m) :=
          hval_tend.eventually (Ioi_mem_nhds hδ_lt)
        have h2 : ∀ᶠ m in atTop, 1 / ((φ m : ℝ) + 1) < δ :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop).eventually
            (Iio_mem_nhds hδ)
        filter_upwards [h1, h2] with m hm1 hm2 x hx
        simp only [Metric.mem_ball, dist_eq_norm] at hx
        simp only [openPosHalfSpace, Set.mem_ofPred_eq]
        have hnorm_le : ‖sphereNormal (seq m)‖ ≤ 1 := by
          have hsq := norm_sq_sphereNormal_add_offset (seq m)
          rw [hnorm_seq m, one_pow] at hsq
          nlinarith [norm_nonneg (sphereNormal (seq m)), sq_nonneg (sphereOffset (seq m))]
        have hcs : |⟪sphereNormal (seq m), x - p⟫_ℝ| ≤ ‖x - p‖ := by
          calc |⟪sphereNormal (seq m), x - p⟫_ℝ|
              ≤ ‖sphereNormal (seq m)‖ * ‖x - p‖ := abs_real_inner_le_norm _ _
            _ ≤ 1 * ‖x - p‖ := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)
            _ = ‖x - p‖ := one_mul _
        have hdiff : ⟪sphereNormal (seq m), x⟫_ℝ =
            ⟪sphereNormal (seq m), p⟫_ℝ + ⟪sphereNormal (seq m), x - p⟫_ℝ := by
          rw [inner_sub_right]; ring
        have hlb : -‖x - p‖ ≤ ⟪sphereNormal (seq m), x - p⟫_ℝ := (abs_le.mp hcs).1
        linarith
      have hev_all : ∀ᶠ m in atTop, ∀ p ∈ Q,
          Metric.ball p (1 / ((φ m : ℝ) + 1)) ⊆ openPosHalfSpace (seq m) :=
        Q.eventually_all.mpr hev_p
      obtain ⟨m, hm⟩ := hev_all.exists
      set ε : ℝ := 1 / ((φ m : ℝ) + 1)
      have hε : 0 < ε := by positivity
      set V : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε)
      have hV_pos : 0 < V := Metric.measure_ball_pos volume 0 hε
      have hV_top : V ≠ ⊤ := measure_ball_lt_top.ne
      have hball_vol : ∀ p : EuclideanSpace ℝ (Fin n), volume (Metric.ball p ε) = V := by
        intro p
        have hpre : Metric.ball p ε = (fun x => x + (-p)) ⁻¹' Metric.ball 0 ε := by
          ext x
          simp only [Metric.mem_ball, Set.mem_preimage, dist_eq_norm, sub_zero, ← sub_eq_add_neg]
        rw [hpre, measure_preimage_add_right]
      have hle_sum : (Q.card : ℝ≥0∞) * V ≤
          ∑ p ∈ P i, volume (Metric.ball p ε ∩ openPosHalfSpace (seq m)) := by
        calc (Q.card : ℝ≥0∞) * V
            = ∑ p ∈ Q, volume (Metric.ball p ε) := by
                simp only [hball_vol, Finset.sum_const, nsmul_eq_mul]
          _ = ∑ p ∈ Q, volume (Metric.ball p ε ∩ openPosHalfSpace (seq m)) := by
                refine Finset.sum_congr rfl fun p hp => ?_
                rw [Set.inter_eq_left.mpr (hm p hp)]
          _ ≤ ∑ p ∈ P i, volume (Metric.ball p ε ∩ openPosHalfSpace (seq m)) :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have hmul : (2 * Q.card : ℝ≥0∞) * V ≤ ((P i).card : ℝ≥0∞) * V := by
        rw [mul_assoc, ← hbis_seq m i]
        gcongr
      have hnat : (2 * Q.card : ℝ≥0∞) ≤ ((P i).card : ℝ≥0∞) :=
        (ENNReal.mul_le_mul_iff_left hV_pos.ne' hV_top).mp (by simpa only [mul_comm _ V] using hmul)
      exact_mod_cast hnat
    have hpos_bound : ∀ i : Fin n,
        2 * ((P i).filter (fun x => x ∈ openPosHalfSpace u₀)).card ≤ (P i).card :=
      hcard_le (fun m => (u (φ m)).1) u₀
        (fun m => mem_sphere_zero_iff_norm.mp (u (φ m)).2)
        hφ_tend (fun m i => (hu_bis (φ m) i).1)
    have hneg_bound : ∀ i : Fin n,
        2 * ((P i).filter (fun x => x ∈ openPosHalfSpace (-u₀))).card ≤ (P i).card :=
      hcard_le (fun m => -(u (φ m)).1) (-u₀)
        (fun m => by rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp (u (φ m)).2)
        hφ_tend.neg (fun m i => (hu_bis (φ m) i).2)
    have hv_ne : sphereNormal u₀ ≠ 0 := by
      intro hv0
      have hnorm1 : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀_mem
      have hoff : (sphereOffset u₀) ^ 2 = 1 := by
        have hsq := norm_sq_sphereNormal_add_offset u₀
        rw [hv0, norm_zero, zero_pow two_ne_zero, zero_add, hnorm1, one_pow] at hsq
        exact hsq
      have hcard_pos : 0 < (P i₀).card := Finset.card_pos.mpr hi₀
      rcases sq_eq_one_iff.mp hoff with h1 | h1
      · have hfilt : (P i₀).filter (fun x => x ∈ openPosHalfSpace u₀) = P i₀ := by
          apply Finset.filter_true_of_mem
          intro x _; simp [openPosHalfSpace, hv0, h1]
        have hb := hpos_bound i₀
        rw [hfilt] at hb
        omega
      · have hfilt : (P i₀).filter (fun x => x ∈ openPosHalfSpace (-u₀)) = P i₀ := by
          apply Finset.filter_true_of_mem
          intro x _; rw [openPosHalfSpace_neg]; simp [hv0, h1]
        have hb := hneg_bound i₀
        rw [hfilt] at hb
        omega
    set v₀ := sphereNormal u₀
    set r := ‖v₀‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hv_ne
    let v : EuclideanSpace ℝ (Fin n) := r⁻¹ • v₀
    let c : ℝ := -sphereOffset u₀ / r
    have hv_norm : ‖v‖ = 1 := by
      simp only [v, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos]
      exact inv_mul_cancel₀ hr_pos.ne'
    refine ⟨v, c, hv_norm, fun i => ?_⟩
    have hgt : ∀ x : EuclideanSpace ℝ (Fin n), c < ⟪v, x⟫_ℝ ↔ x ∈ openPosHalfSpace u₀ := by
      intro x
      simp only [openPosHalfSpace, Set.mem_ofPred_eq, v, c, real_inner_smul_left]
      constructor <;> intro h
      · have := mul_lt_mul_of_pos_left h hr_pos
        rw [mul_div_cancel₀ _ hr_pos.ne', ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at this
        linarith
      · rw [div_lt_iff₀ hr_pos, mul_comm, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
        linarith
    have hlt : ∀ x : EuclideanSpace ℝ (Fin n), ⟪v, x⟫_ℝ < c ↔ x ∈ openPosHalfSpace (-u₀) := by
      intro x
      rw [openPosHalfSpace_neg]
      simp only [Set.mem_ofPred_eq, v, c, real_inner_smul_left]
      constructor <;> intro h
      · have := mul_lt_mul_of_pos_left h hr_pos
        rw [mul_div_cancel₀ _ hr_pos.ne', ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at this
        linarith
      · rw [lt_div_iff₀ hr_pos, mul_comm, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
        linarith
    constructor
    · have hfeq : (P i).filter (fun x => c < ⟪v, x⟫_ℝ) =
          (P i).filter (fun x => x ∈ openPosHalfSpace u₀) :=
        Finset.filter_congr fun x _ => hgt x
      rw [hfeq]
      exact hpos_bound i
    · have hfeq : (P i).filter (fun x => ⟪v, x⟫_ℝ < c) =
          (P i).filter (fun x => x ∈ openPosHalfSpace (-u₀)) :=
        Finset.filter_congr fun x _ => hlt x
      rw [hfeq]
      exact hneg_bound i

end TruthMines.Core.Topology.BorsukUlam
