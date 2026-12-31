/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TruthMines.Core.Topology.BorsukUlam.Tucker
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Borsuk–Ulam Theorem in Arbitrary Finite Dimension

Deduces the Borsuk–Ulam theorem and its equivalent odd-map formulations in arbitrary dimension
from the cubical-grid form of Tucker's combinatorial lemma (`tucker_grid`):

* `exists_zero_of_continuousOn_cube_odd_boundary`: Any continuous map `g : (Fin n → ℝ) → (Fin n → ℝ)`
  on the closed unit cube `[-1, 1]^n` that is odd on the boundary `∂([-1, 1]^n)` has a zero in
  `[-1, 1]^n`.
* `borsuk_ulam_sphere` and `borsuk_ulam_euclidean`: Every continuous map `S^n → ℝ^n` sends some
  pair of antipodal points `{x, -x}` to the same value (Matoušek 2003, Theorem 2.1.1 (BU1a)).
* `exists_zero_of_continuous_odd_sphere`: Every continuous odd map `S^n → ℝ^n` has a zero
  (Matoušek 2003, Theorem 2.1.1 (BU1b)).
* `not_exists_continuous_odd_sphere_to_ne_zero` and `not_exists_continuous_odd_sphere`: There is
  no continuous odd map `S^n → ℝ^n \ {0}` and no continuous odd map `S^n → S^{n - 1}`
  (Matoušek 2003, Theorem 2.1.1 (BU2a)).
* `borsuk_ulam_innerProductSpace` and `not_exists_continuous_odd_sphere_innerProductSpace`:
  Coordinate-free versions for spheres of any positive radius in arbitrary finite-dimensional
  real inner product spaces `E` and normed spaces `F` with `Module.finrank ℝ F < Module.finrank ℝ E`.

## References

* J. Matoušek, *Using the Borsuk–Ulam Theorem: Lectures on Topological Methods in Combinatorics
  and Geometry*, Springer Universitext (2003), Section 2.1, Theorem 2.1.1.
* K. Borsuk, *Drei Sätze über die n-dimensionale euklidische Sphäre*, Fundamenta Mathematicae
  **20** (1933), 177–190.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set Topology

namespace TruthMines.Core.Topology.BorsukUlam

/-! ### 1. Boundary-Odd Maps on the Unit Cube `[-1, 1]^n` -/

/-- The smallest coordinate index maximizing `|y i|` for `y : Fin n → ℝ` (`0 < n`). -/
private noncomputable def maxAbsIdx {n : ℕ} [Nonempty (Fin n)] (y : Fin n → ℝ) : Fin n :=
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n => |y i|)
  have hne : (Finset.univ.filter (fun i : Fin n => |y i| = M)).Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin n => |y i|)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩
  (Finset.univ.filter (fun i : Fin n => |y i| = M)).min' hne

private lemma abs_le_maxAbsIdx {n : ℕ} [Nonempty (Fin n)] (y : Fin n → ℝ) (j : Fin n) :
    |y j| ≤ |y (maxAbsIdx y)| := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n => |y i|)
  have hne : (Finset.univ.filter (fun i : Fin n => |y i| = M)).Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin n => |y i|)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩
  have hmem : maxAbsIdx y ∈ Finset.univ.filter (fun i : Fin n => |y i| = M) :=
    Finset.min'_mem _ hne
  have hEq : |y (maxAbsIdx y)| = M := (Finset.mem_filter.mp hmem).2
  rw [hEq]
  exact Finset.le_sup' (fun i : Fin n => |y i|) (Finset.mem_univ j)

private lemma maxAbsIdx_neg {n : ℕ} [Nonempty (Fin n)] (y : Fin n → ℝ) :
    maxAbsIdx (-y) = maxAbsIdx y := by
  have hEq : ∀ i : Fin n, |(-y) i| = |y i| := fun i => by simp
  simp only [maxAbsIdx, hEq]

private lemma apply_maxAbsIdx_ne_zero {n : ℕ} [Nonempty (Fin n)] {y : Fin n → ℝ} (hy : y ≠ 0) :
    y (maxAbsIdx y) ≠ 0 := by
  intro h0
  apply hy
  funext j
  have hle := abs_le_maxAbsIdx y j
  rw [h0, abs_zero] at hle
  exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))

/-- Every continuous map `g : (Fin n → ℝ) → (Fin n → ℝ)` on the unit cube
`Metric.closedBall 0 1 = [-1, 1]^n` that is odd on the boundary `Metric.sphere 0 1` vanishes at
some point of `[-1, 1]^n`. -/
theorem exists_zero_of_continuousOn_cube_odd_boundary {n : ℕ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : ContinuousOn g (Metric.closedBall 0 1))
    (hodd : ∀ x ∈ Metric.sphere (0 : Fin n → ℝ) 1, g (-x) = -g x) :
    ∃ x ∈ Metric.closedBall (0 : Fin n → ℝ) 1, g x = 0 := by
  classical
  cases n with
  | zero =>
    refine ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
    funext i; exact Fin.elim0 i
  | succ n =>
    by_contra hno
    push Not at hno
    -- For each grid resolution `m = k + 1`, label `v ∈ {-m, …, m}^{n+1}` by `(sign, maxAbsIdx)` of `g (v / m)`.
    have hstep : ∀ k : ℕ, ∃ (x y : Fin (n + 1) → ℝ) (idx : Fin (n + 1)),
        x ∈ Metric.closedBall (0 : Fin (n + 1) → ℝ) 1 ∧
        y ∈ Metric.closedBall (0 : Fin (n + 1) → ℝ) 1 ∧
        dist x y ≤ 1 / ((k : ℝ) + 1) ∧
        (∀ j, |g x j| ≤ |g x idx|) ∧
        g x idx * g y idx ≤ 0 := by
      intro k
      let m : ℕ := k + 1
      have hm_pos : 0 < m := Nat.succ_pos k
      have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      let toCube : (Fin (n + 1) → ℤ) → (Fin (n + 1) → ℝ) := fun v i => (v i : ℝ) / (m : ℝ)
      let ℓ : (Fin (n + 1) → ℤ) → Bool × Fin (n + 1) := fun v =>
        let y := g (toCube v)
        let idx := maxAbsIdx y
        (decide (0 < y idx), idx)
      have htoCube_mem : ∀ v : Fin (n + 1) → ℤ, (∀ i, |v i| ≤ (m : ℤ)) →
          toCube v ∈ Metric.closedBall (0 : Fin (n + 1) → ℝ) 1 := by
        intro v hv
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        rw [Real.norm_eq_abs]
        simp only [toCube, abs_div, abs_of_pos hmR_pos, div_le_one hmR_pos]
        exact_mod_cast hv i
      have hanti : ∀ v : Fin (n + 1) → ℤ, (∀ i, |v i| ≤ (m : ℤ)) → (∃ i, |v i| = (m : ℤ)) →
          ℓ (-v) = negLabel (ℓ v) := by
        intro v hv ⟨i₀, hi₀⟩
        have hmem := htoCube_mem v hv
        have hsphere : toCube v ∈ Metric.sphere (0 : Fin (n + 1) → ℝ) 1 := by
          rw [Metric.mem_sphere, dist_zero_right]
          refine le_antisymm ?_ ?_
          · simpa [Metric.mem_closedBall, dist_zero_right] using hmem
          · calc (1 : ℝ) = |toCube v i₀| := by
                  simp only [toCube, abs_div, abs_of_pos hmR_pos]
                  have hi₀R : |(v i₀ : ℝ)| = (m : ℝ) := by exact_mod_cast hi₀
                  rw [hi₀R, div_self hmR_pos.ne']
              _ = ‖toCube v i₀‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖toCube v‖ := norm_le_pi_norm (toCube v) i₀
        have hneg_cube : toCube (-v) = -toCube v := by
          funext i; simp [toCube, neg_div]
        have hgneg : g (toCube (-v)) = -g (toCube v) := by
          rw [hneg_cube]; exact hodd (toCube v) hsphere
        have hgne0 : g (toCube v) ≠ 0 := hno (toCube v) hmem
        have hval_ne0 : g (toCube v) (maxAbsIdx (g (toCube v))) ≠ 0 :=
          apply_maxAbsIdx_ne_zero hgne0
        simp only [ℓ, hgneg, maxAbsIdx_neg, negLabel, Pi.neg_apply]
        refine Prod.ext ?_ rfl
        by_cases hpos : 0 < g (toCube v) (maxAbsIdx (g (toCube v)))
        · rw [decide_eq_true hpos, decide_eq_false (by linarith : ¬ (0 < -g (toCube v) (maxAbsIdx (g (toCube v)))))]
          rfl
        · have hlt : g (toCube v) (maxAbsIdx (g (toCube v))) < 0 :=
            lt_of_le_of_ne (le_of_not_gt hpos) hval_ne0
          rw [decide_eq_false hpos, decide_eq_true (by linarith : 0 < -g (toCube v) (maxAbsIdx (g (toCube v))))]
          rfl
      obtain ⟨u, v, hu, hv, hdiff, _, hlab⟩ := tucker_grid hm_pos ℓ hanti
      have hidx : maxAbsIdx (g (toCube u)) = maxAbsIdx (g (toCube v)) :=
        congrArg Prod.snd hlab
      have hsgn : decide (0 < g (toCube u) (maxAbsIdx (g (toCube u)))) =
          !decide (0 < g (toCube v) (maxAbsIdx (g (toCube v)))) :=
        congrArg Prod.fst hlab
      refine ⟨toCube u, toCube v, maxAbsIdx (g (toCube u)), htoCube_mem u hu, htoCube_mem v hv,
        ?_, abs_le_maxAbsIdx (g (toCube u)), ?_⟩
      · rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        rw [Pi.sub_apply, Real.norm_eq_abs]
        simp only [toCube, ← sub_div, abs_div, abs_of_pos hmR_pos]
        have hd : |(u i : ℝ) - (v i : ℝ)| ≤ 1 := by exact_mod_cast hdiff i
        have hmeq : (m : ℝ) = (k : ℝ) + 1 := by simp [m]
        rw [hmeq]
        exact div_le_div_of_nonneg_right hd (by positivity)
      · rw [← hidx] at hsgn
        set a := g (toCube u) (maxAbsIdx (g (toCube u)))
        set b := g (toCube v) (maxAbsIdx (g (toCube u)))
        by_cases ha : 0 < a
        · rw [decide_eq_true ha] at hsgn
          have hb : ¬ (0 < b) := by
            intro hb
            rw [decide_eq_true hb] at hsgn
            cases hsgn
          exact mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hb)
        · rw [decide_eq_false ha] at hsgn
          have hb : 0 < b := by
            by_contra hb
            rw [decide_eq_false hb] at hsgn
            cases hsgn
          exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha) hb.le
    choose x y idx hx_mem hy_mem hdist hmax hprod using hstep
    -- Extract a convergent subsequence of `(x k, idx k)` in the compact product `closedBall 0 1 × Fin (n + 1)`.
    have hcomp : IsCompact ((Metric.closedBall (0 : Fin (n + 1) → ℝ) 1) ×ˢ (Set.univ : Set (Fin (n + 1)))) :=
      (isCompact_closedBall (0 : Fin (n + 1) → ℝ) 1).prod isCompact_univ
    obtain ⟨⟨x₀, i₀⟩, ⟨hx₀_mem, _⟩, φ, hφ_mono, hφ_tend⟩ :=
      hcomp.tendsto_subseq (x := fun k => (x k, idx k)) fun k => ⟨hx_mem k, Set.mem_univ _⟩
    have hx_tend : Tendsto (x ∘ φ) atTop (𝓝 x₀) :=
      (continuous_fst.tendsto (x₀, i₀)).comp hφ_tend
    have hidx_tend : Tendsto (idx ∘ φ) atTop (𝓝 i₀) :=
      (continuous_snd.tendsto (x₀, i₀)).comp hφ_tend
    have hidx_ev : ∀ᶠ k in atTop, idx (φ k) = i₀ := by
      simpa [nhds_discrete] using hidx_tend
    have hdist_tend : Tendsto (fun k => dist (y (φ k)) (x (φ k))) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun k => 1 / ((φ k : ℝ) + 1)) (fun k => dist_nonneg) (fun k => ?_) ?_
      · rw [dist_comm]; exact hdist (φ k)
      · exact (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
    have hy_tend : Tendsto (y ∘ φ) atTop (𝓝 x₀) :=
      tendsto_iff_dist_tendsto_zero.mpr <| by
        refine squeeze_zero (fun k => dist_nonneg) (fun k => dist_triangle (y (φ k)) (x (φ k)) x₀) ?_
        simpa using hdist_tend.add (tendsto_iff_dist_tendsto_zero.mp hx_tend)
    have hgx_tend : Tendsto (fun k => g (x (φ k))) atTop (𝓝 (g x₀)) :=
      (hg x₀ hx₀_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tend
          (Eventually.of_forall fun k => hx_mem (φ k)))
    have hgy_tend : Tendsto (fun k => g (y (φ k))) atTop (𝓝 (g x₀)) :=
      (hg x₀ hx₀_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_tend
          (Eventually.of_forall fun k => hy_mem (φ k)))
    have hgx_i₀ : Tendsto (fun k => g (x (φ k)) i₀) atTop (𝓝 (g x₀ i₀)) :=
      (continuous_apply i₀).tendsto (g x₀) |>.comp hgx_tend
    have hgy_i₀ : Tendsto (fun k => g (y (φ k)) i₀) atTop (𝓝 (g x₀ i₀)) :=
      (continuous_apply i₀).tendsto (g x₀) |>.comp hgy_tend
    have hprod_le : g x₀ i₀ * g x₀ i₀ ≤ 0 := by
      refine le_of_tendsto (hgx_i₀.mul hgy_i₀) ?_
      filter_upwards [hidx_ev] with k hk
      rw [← hk]
      exact hprod (φ k)
    have hgxi₀_zero : g x₀ i₀ = 0 := by nlinarith
    have hgx₀_zero : g x₀ = 0 := by
      funext j
      have hgj_tend : Tendsto (fun k => |g (x (φ k)) j|) atTop (𝓝 |g x₀ j|) :=
        continuous_abs.tendsto _ |>.comp ((continuous_apply j).tendsto (g x₀) |>.comp hgx_tend)
      have hgi₀_tend : Tendsto (fun k => |g (x (φ k)) i₀|) atTop (𝓝 |g x₀ i₀|) :=
        continuous_abs.tendsto _ |>.comp hgx_i₀
      have hle : |g x₀ j| ≤ |g x₀ i₀| := by
        refine le_of_tendsto_of_tendsto hgj_tend hgi₀_tend ?_
        filter_upwards [hidx_ev] with k hk
        rw [← hk]
        exact hmax (φ k) j
      rw [hgxi₀_zero, abs_zero] at hle
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    exact hno x₀ hx₀_mem hgx₀_zero

/-! ### 2. Antipodal Cube-to-Hemisphere Map -/

/-- Radial projection from `[-1, 1]^n` (in `L^∞` norm) onto the Euclidean closed unit ball
`{y : ∑ i, y i ^ 2 ≤ 1}` preserving antipodes and mapping `∂[-1, 1]^n` onto the Euclidean unit
sphere. -/
private noncomputable def cubeToBall {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  if x = 0 then 0
  else (‖x‖ / Real.sqrt (∑ i : Fin n, (x i) ^ 2)) • x

private lemma sum_sq_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < ∑ i : Fin n, (x i) ^ 2 := by
  have hex : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  rcases hex with ⟨i, hi⟩
  exact Finset.sum_pos' (fun j _ => sq_nonneg (x j))
    ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

private lemma sum_sq_cubeToBall {n : ℕ} (x : Fin n → ℝ) :
    ∑ i : Fin n, (cubeToBall x i) ^ 2 = ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · subst hx; simp [cubeToBall]
  · have hpos : 0 < ∑ i : Fin n, (x i) ^ 2 := sum_sq_pos_of_ne_zero hx
    simp only [cubeToBall, hx, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum]
    rw [div_pow, Real.sq_sqrt hpos.le, div_mul_cancel₀ _ hpos.ne']

private lemma cubeToBall_neg {n : ℕ} (x : Fin n → ℝ) : cubeToBall (-x) = -cubeToBall x := by
  by_cases hx : x = 0
  · subst hx; simp [cubeToBall]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    simp only [cubeToBall, hx, hnx, ↓reduceIte, norm_neg, Pi.neg_apply, neg_sq, smul_neg]

private lemma norm_cubeToBall_le {n : ℕ} (x : Fin n → ℝ) : ‖cubeToBall x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  rw [Real.norm_eq_abs]
  have hsq : (cubeToBall x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sum_sq_cubeToBall x]
    exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg x)] at h

private lemma continuous_cubeToBall {n : ℕ} : Continuous (@cubeToBall n) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    simp only [cubeToBall, ↓reduceIte, dist_zero_right] at hy ⊢
    exact (norm_cubeToBall_le y).trans_lt hy
  · have hcont : ContinuousAt (fun y : Fin n → ℝ =>
        (‖y‖ / Real.sqrt (∑ i : Fin n, (y i) ^ 2)) • y) x := by
      have hsum : Continuous (fun y : Fin n → ℝ => ∑ i : Fin n, (y i) ^ 2) :=
        continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
      have hden : Real.sqrt (∑ i : Fin n, (x i) ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (sum_sq_pos_of_ne_zero hx)).ne'
      exact ((continuous_norm.continuousAt.div
        (Real.continuous_sqrt.comp hsum).continuousAt hden).smul continuousAt_id)
    refine hcont.congr ?_
    filter_upwards [IsOpen.mem_nhds isOpen_ne hx] with y hy
    simp [cubeToBall, hy]

/-- Continuous lift from `[-1, 1]^n` onto the upper closed hemisphere of `S^n ⊂ ℝ^{n + 1}`
that is antipodal on `∂[-1, 1]^n`. -/
private noncomputable def upperHemisphere {n : ℕ} (x : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (cubeToBall x) (Real.sqrt (1 - ‖x‖ ^ 2)))

private lemma upperHemisphere_mem_sphere {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ Metric.closedBall (0 : Fin n → ℝ) 1) :
    upperHemisphere x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [Metric.mem_sphere, dist_zero_right]
  have h1 : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hsq : ‖upperHemisphere x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [upperHemisphere, Real.norm_eq_abs, sq_abs, Fin.sum_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last]
    change ∑ i : Fin n, (cubeToBall x i) ^ 2 + (Real.sqrt (1 - ‖x‖ ^ 2)) ^ 2 = 1
    rw [sum_sq_cubeToBall, Real.sq_sqrt h1]
    ring
  nlinarith [norm_nonneg (upperHemisphere x)]

private lemma upperHemisphere_neg_of_sphere {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ Metric.sphere (0 : Fin n → ℝ) 1) :
    upperHemisphere (-x) = -upperHemisphere x := by
  rw [Metric.mem_sphere, dist_zero_right] at hx
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [upperHemisphere, hx]
  · intro j
    simp [upperHemisphere, cubeToBall_neg]

private lemma continuous_upperHemisphere {n : ℕ} : Continuous (@upperHemisphere n) := by
  unfold upperHemisphere
  refine (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
    exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))
  · intro j
    simp only [Fin.snoc_castSucc]
    exact (continuous_apply j).comp continuous_cubeToBall

/-! ### 3. The Borsuk–Ulam Theorem on Spheres -/

/-- **Borsuk–Ulam Theorem** (Matoušek 2003, Theorem 2.1.1 (BU1a)).
Every continuous map from the unit `n`-sphere `S^n ⊂ ℝ^{n + 1}` to `Fin n → ℝ` identifies at
least one pair of antipodal points `x` and `-x`. -/
theorem borsuk_ulam_sphere {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → (Fin n → ℝ)}
    (hf : Continuous f) :
    ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, f (-x) = f x := by
  classical
  let H : Metric.closedBall (0 : Fin n → ℝ) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    fun x => ⟨upperHemisphere x.1, upperHemisphere_mem_sphere x.2⟩
  have hH_cont : Continuous H := continuous_upperHemisphere.comp continuous_subtype_val |>.subtype_mk _
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun x =>
    if hx : x ∈ Metric.closedBall (0 : Fin n → ℝ) 1 then
      f (H ⟨x, hx⟩) - f (-H ⟨x, hx⟩)
    else 0
  have hg_cont : ContinuousOn g (Metric.closedBall 0 1) := by
    have hcomp : Continuous (fun x : Metric.closedBall (0 : Fin n → ℝ) 1 =>
        f (H x) - f (-H x)) :=
      (hf.comp hH_cont).sub (hf.comp (continuous_neg.comp hH_cont))
    rw [continuousOn_iff_continuous_domRestrict]
    refine hcomp.congr fun ⟨x, hx⟩ => ?_
    simp only [Set.domRestrict, g, hx, ↓reduceDIte]
  have hg_odd : ∀ x ∈ Metric.sphere (0 : Fin n → ℝ) 1, g (-x) = -g x := by
    intro x hx
    have hx_ball : x ∈ Metric.closedBall (0 : Fin n → ℝ) 1 := Metric.sphere_subset_closedBall hx
    have hnx_ball : -x ∈ Metric.closedBall (0 : Fin n → ℝ) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx_ball
    have hH_neg : H ⟨-x, hnx_ball⟩ = -H ⟨x, hx_ball⟩ := by
      apply Subtype.ext
      exact upperHemisphere_neg_of_sphere hx
    simp only [g, hnx_ball, hx_ball, ↓reduceDIte, hH_neg, neg_neg, neg_sub]
  obtain ⟨x, hx_ball, hgx⟩ := exists_zero_of_continuousOn_cube_odd_boundary hg_cont hg_odd
  simp only [g, hx_ball, ↓reduceDIte, sub_eq_zero] at hgx
  exact ⟨H ⟨x, hx_ball⟩, hgx.symm⟩

/-- **Borsuk–Ulam Theorem (EuclideanSpace codomain)** (Matoušek 2003, Theorem 2.1.1). -/
theorem borsuk_ulam_euclidean {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) :
    ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, f (-x) = f x := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  obtain ⟨x, hx⟩ := borsuk_ulam_sphere (e.continuous.comp hf)
  exact ⟨x, e.injective hx⟩

/-- **Borsuk–Ulam Theorem (Odd-Map Zero Form)** (Matoušek 2003, Theorem 2.1.1 (BU1b)).
Every continuous odd map `S^n → ℝ^n` has a zero. -/
theorem exists_zero_of_continuous_odd_sphere {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hodd : ∀ x, f (-x) = -f x) :
    ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, f x = 0 := by
  obtain ⟨x, hx⟩ := borsuk_ulam_euclidean hf
  rw [hodd x] at hx
  refine ⟨x, ?_⟩
  have h2 : f x + f x = 0 := by
    calc f x + f x = -f x + f x := by rw [hx]
      _ = 0 := neg_add_cancel _
  have hsmul : (2 : ℝ) • f x = 0 := by rwa [two_smul]
  exact (smul_eq_zero.mp hsmul).resolve_left two_ne_zero

/-- **Borsuk–Ulam Theorem (No Odd Map `S^n → ℝ^n \ {0}`)** (Matoušek 2003, Theorem 2.1.1). -/
theorem not_exists_continuous_odd_sphere_to_ne_zero {n : ℕ}
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n))
    (hf : Continuous f) (hodd : ∀ x, f (-x) = -f x) (hne : ∀ x, f x ≠ 0) :
    False := by
  obtain ⟨x, hx⟩ := exists_zero_of_continuous_odd_sphere hf hodd
  exact hne x hx

/-- **Borsuk–Ulam Theorem (No Continuous Odd Map `S^n → S^{n - 1}`)** (Matoušek 2003,
Theorem 2.1.1 (BU2a)). Holds for all `n : ℕ` (including `n = 0`, where `S^{-1} = ∅`). -/
theorem not_exists_continuous_odd_sphere {n : ℕ}
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hf : Continuous f) (hodd : ∀ x, f (-x) = -f x) :
    False := by
  refine not_exists_continuous_odd_sphere_to_ne_zero (fun x => (f x : EuclideanSpace ℝ (Fin n)))
    (continuous_subtype_val.comp hf) (fun x => congrArg Subtype.val (hodd x)) (fun x => ?_)
  intro h0
  have hnorm : ‖(f x : EuclideanSpace ℝ (Fin n))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (f x).2
  rw [h0, norm_zero] at hnorm
  norm_num at hnorm

/-! ### 4. Coordinate-Free Version for Finite-Dimensional Real Inner Product Spaces -/

/-- **Borsuk–Ulam Theorem (Coordinate-Free Inner Product Space Form)**.
Let `E` be a finite-dimensional real inner product space, `F` a finite-dimensional real normed
space with `Module.finrank ℝ F < Module.finrank ℝ E`, and `r > 0`. Then every continuous map
`f : Metric.sphere (0 : E) r → F` identifies at least one antipodal pair `{x, -x}`. -/
theorem borsuk_ulam_innerProductSpace
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {r : ℝ} (hr : 0 < r)
    (hdim : Module.finrank ℝ F < Module.finrank ℝ E)
    {f : Metric.sphere (0 : E) r → F} (hf : Continuous f) :
    ∃ x : Metric.sphere (0 : E) r, f (-x) = f x := by
  set d := Module.finrank ℝ E
  set m := Module.finrank ℝ F
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (by omega)
  have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
  -- Linear isometry `E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)`.
  let bE := stdOrthonormalBasis ℝ E
  let eE : EuclideanSpace ℝ (Fin (d - 1 + 1)) ≃ₗᵢ[ℝ] E :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hd_eq)).trans bE.repr.symm
  -- Antipodal continuous map `S^{d - 1} → Metric.sphere (0 : E) r` via `x ↦ r • eE x`.
  let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1 + 1))) 1 → Metric.sphere (0 : E) r :=
    fun x => ⟨r • eE x.1, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le, eE.norm_map]
      have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
      rw [hx, mul_one]⟩
  have hφ_cont : Continuous φ :=
    (continuous_const.smul (eE.continuous.comp continuous_subtype_val)).subtype_mk _
  have hφ_neg : ∀ x, φ (-x) = -φ x := fun x => by
    apply Subtype.ext
    simp [φ, map_neg, smul_neg]
  -- Continuous linear equivalence `F ≃L[ℝ] (Fin m → ℝ)`, then embed into `Fin (d - 1) → ℝ`.
  let eF : F ≃L[ℝ] (Fin m → ℝ) :=
    (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  let emb : (Fin m → ℝ) → (Fin (d - 1) → ℝ) := fun y i =>
    if h : i.val < m then y ⟨i.val, h⟩ else 0
  have hemb_cont : Continuous emb := by
    rw [continuous_pi_iff]
    intro i
    by_cases h : i.val < m
    · simpa [emb, h] using continuous_apply (⟨i.val, h⟩ : Fin m)
    · simpa [emb, h] using continuous_const
  have hemb_inj : Function.Injective emb := by
    intro y₁ y₂ h
    funext j
    have hj : j.val < d - 1 := by omega
    have := congrFun h (⟨j.val, hj⟩ : Fin (d - 1))
    simpa [emb, j.isLt] using this
  obtain ⟨u, hu⟩ := borsuk_ulam_sphere (hemb_cont.comp (eF.continuous.comp (hf.comp hφ_cont)))
  refine ⟨φ u, ?_⟩
  rw [← hφ_neg u]
  exact eF.injective (hemb_inj hu)

/-- **Borsuk–Ulam Theorem (Coordinate-Free Odd-Map Zero Form)**.
Every continuous odd map from `Metric.sphere (0 : E) r` (`r > 0`) to `F` with
`Module.finrank ℝ F < Module.finrank ℝ E` has a zero. -/
theorem exists_zero_of_continuous_odd_innerProductSpace
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {r : ℝ} (hr : 0 < r)
    (hdim : Module.finrank ℝ F < Module.finrank ℝ E)
    {f : Metric.sphere (0 : E) r → F} (hf : Continuous f) (hodd : ∀ x, f (-x) = -f x) :
    ∃ x : Metric.sphere (0 : E) r, f x = 0 := by
  obtain ⟨x, hx⟩ := borsuk_ulam_innerProductSpace hr hdim hf
  rw [hodd x] at hx
  refine ⟨x, ?_⟩
  have h2 : (2 : ℝ) • f x = 0 := by
    rw [two_smul]
    calc f x + f x = -f x + f x := by rw [hx]
      _ = 0 := neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Borsuk–Ulam Theorem (Coordinate-Free Nonexistence of Continuous Odd Sphere Maps)**.
If `Module.finrank ℝ F < Module.finrank ℝ E` and `r, s > 0`, there is no continuous odd map
`Metric.sphere (0 : E) r → Metric.sphere (0 : F) s`. -/
theorem not_exists_continuous_odd_sphere_innerProductSpace
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hdim : Module.finrank ℝ F < Module.finrank ℝ E)
    (f : Metric.sphere (0 : E) r → Metric.sphere (0 : F) s)
    (hf : Continuous f) (hodd : ∀ x, f (-x) = -f x) :
    False := by
  obtain ⟨x, hx⟩ := exists_zero_of_continuous_odd_innerProductSpace hr hdim
    (continuous_subtype_val.comp hf) (fun x => congrArg Subtype.val (hodd x))
  have hnorm : ‖(f x : F)‖ = s :=
    mem_sphere_zero_iff_norm.mp (f x).2
  dsimp only [Function.comp_apply] at hx
  rw [hx, norm_zero] at hnorm
  linarith

end TruthMines.Core.Topology.BorsukUlam
