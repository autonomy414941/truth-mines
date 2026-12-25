module

public import TruthMines.Core.Probability.StatMech.Loewner.Chain
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The Loewner hulls are stable under changes of the driving function

The driving functions are the elements of `C(ℝ≥0, ℝ)`, with the topology of locally uniform
convergence. `drivingExt U` extends `U` to the real line by the constant `U 0`, so that the
definitions for driving functions on the real line apply.

For a fixed time `t ≥ 0`, the set of pairs `(U, z)` with `z ∈ H_t(U)` is open
(`isOpen_setOf_mem_loewnerDomain`). So for a compact set `C`, the driving functions with
`C ⊆ H_t(U)` form an open set (`isOpen_setOf_subset_loewnerDomain`).

The proof divides `[0, t]` into short steps. In a step of length `τ` with `16 τ ≤ y ^ 2`, every
trajectory which starts at height at least `y` exists, for every driving function, and its end point
depends continuously on the starting point and on the driving function (`norm_loewnerMap_sub_le`).

Reference: G. F. Lawler, *Conformally Invariant Processes in the Plane*, AMS, 2005, Section 4.7.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped NNReal

/-- The extension of a driving function on `[0, ∞)` to the real line, constant on `(-∞, 0]`. -/
def drivingExt (U : C(ℝ≥0, ℝ)) (r : ℝ) : ℝ := U r.toNNReal

@[fun_prop]
theorem continuous_drivingExt (U : C(ℝ≥0, ℝ)) : Continuous (drivingExt U) := by
  unfold drivingExt
  fun_prop

@[simp]
theorem drivingExt_coe (U : C(ℝ≥0, ℝ)) (r : ℝ≥0) : drivingExt U r = U r := by
  simp [drivingExt]

variable {U V : ℝ → ℝ} {s t τ y η : ℝ} {z w : ℂ}

/-- A point whose imaginary part is at least `y` stays in the domain up to every time `τ` with
`16 τ ≤ y ^ 2`, for every driving function. If two driving functions differ by at most `η` on
`[0, τ]`, then the images of two such points `z` and `w` differ by at most `2 |z - w| + η`. -/
theorem norm_loewnerMap_sub_le (hU : Continuous U) (hV : Continuous V) (hy : 0 < y) (hτ : 0 ≤ τ)
    (hτy : 16 * τ ≤ y ^ 2) (hz : y ≤ z.im) (hw : y ≤ w.im) (hη : 0 ≤ η)
    (hUV : ∀ r ∈ Icc 0 τ, |U r - V r| ≤ η) :
    z ∈ loewnerDomain U τ ∧ w ∈ loewnerDomain V τ ∧
      ‖loewnerMap U τ z - loewnerMap V τ w‖ ≤ 2 * ‖z - w‖ + η := by
  have hdist {x : ℂ} (hx : y ≤ x.im) (c : ℝ) : 2 * (y / 2) ≤ ‖x - c‖ := by
    have := Complex.abs_im_le_norm (x - c)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
    linarith [le_abs_self x.im]
  obtain ⟨u, hu, hu'⟩ := exists_isLoewnerTrajectory_of_le hU hτ (half_pos hy) (by nlinarith)
    (z := z) fun s _ ↦ hdist hz _
  obtain ⟨v, hv, hv'⟩ := exists_isLoewnerTrajectory_of_le hV hτ (half_pos hy) (by nlinarith)
    (z := w) fun s _ ↦ hdist hw _
  refine ⟨⟨hy.trans_le hz, u, hu⟩, ⟨hy.trans_le hw, v, hv⟩, ?_⟩
  rw [hu.loewnerMap_eq hU hτ, hv.loewnerMap_eq hV hτ]
  have hfar {x a : ℂ} {c : ℝ} (hx : y ≤ x.im) (ha : ‖a - x‖ ≤ y / 2) : y / 2 ≤ ‖a - c‖ := by
    have h1 := hdist hx c
    have h2 := norm_sub_le_norm_sub_add_norm_sub x a (c : ℂ)
    rw [norm_sub_rev] at ha
    linarith
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hτ)
    ((hu.continuousOn.sub hv.continuousOn).norm)
  set D := ‖u m - v m‖ with hD
  have hmax' (r : ℝ) (hr : r ∈ Icc 0 τ) : ‖u r - v r‖ ≤ D := hmax hr
  have hbound (r : ℝ) (hr : r ∈ Icc 0 τ) :
      ‖2 / (u r - U r) - 2 / (v r - V r)‖ ≤ 8 / y ^ 2 * (D + η) := by
    refine (norm_two_div_sub_le (half_pos hy) (hfar hz (hu' r)) (hfar hw (hv' r))).trans ?_
    have h1 : ‖u r - U r - (v r - V r)‖ ≤ D + η := by
      rw [show u r - U r - (v r - V r) = (u r - v r) - ((U r - V r : ℝ) : ℂ) by push_cast; ring]
      refine (norm_sub_le _ _).trans (add_le_add (hmax' r hr) ?_)
      rw [Complex.norm_real]
      exact hUV r hr
    have h2 : 2 / (y / 2) ^ 2 = 8 / y ^ 2 := by field_simp; norm_num
    rw [h2]
    gcongr
  have hmv (r : ℝ) (hr : r ∈ Icc 0 τ) : ‖u r - v r‖ ≤ ‖z - w‖ + 1 / 2 * (D + η) := by
    have h1 := (convex_Icc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r ↦ u r - v r)
      (fun q hq ↦ (hu.hasDerivWithinAt q hq).sub (hv.hasDerivWithinAt q hq))
      hbound ⟨le_rfl, hτ⟩ hr
    rw [hu.apply_zero, hv.apply_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hr.1] at h1
    have h2 : 8 / y ^ 2 * (D + η) * r ≤ 1 / 2 * (D + η) := by
      have h3 : 8 / y ^ 2 * r ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith [hr.2]
      calc 8 / y ^ 2 * (D + η) * r = 8 / y ^ 2 * r * (D + η) := by ring
        _ ≤ _ := by gcongr
    have h4 := norm_le_norm_add_norm_sub' (u r - v r) (z - w)
    linarith
  have h1 := hmv m hm
  have h2 := hmax' τ ⟨hτ, le_rfl⟩
  linarith

theorem loewnerDomain_zero (hU : Continuous U) : loewnerDomain U 0 = upperHalfPlaneSet := by
  refine loewnerDomain_subset.antisymm fun z hz ↦ ?_
  have hz : 0 < z.im := hz
  exact (norm_loewnerMap_sub_le hU hU hz le_rfl (by nlinarith) le_rfl le_rfl le_rfl
    (by simp)).1

theorem loewnerMap_zero (hU : Continuous U) (hz : 0 < z.im) : loewnerMap U 0 z = z := by
  have h : z ∈ loewnerDomain U 0 := by rwa [loewnerDomain_zero hU]
  exact (isLoewnerTrajectory_loewnerMap hU le_rfl h).apply_zero

/-- The set of pairs `(U, z)` with `z ∈ H_t(U)` is a neighbourhood of each of its points, and
`g_t(z)` is continuous there. -/
private theorem stability (U₀ : C(ℝ≥0, ℝ)) (ht : 0 ≤ t) (hz : z ∈ loewnerDomain (drivingExt U₀) t) :
    (∀ᶠ p : C(ℝ≥0, ℝ) × ℂ in 𝓝 (U₀, z), p.2 ∈ loewnerDomain (drivingExt p.1) t) ∧
      Tendsto (fun p : C(ℝ≥0, ℝ) × ℂ ↦ loewnerMap (drivingExt p.1) t p.2) (𝓝 (U₀, z))
        (𝓝 (loewnerMap (drivingExt U₀) t z)) := by
  have hU₀ := continuous_drivingExt U₀
  set y := (loewnerMap (drivingExt U₀) t z).im with hy
  have hy0 : 0 < y := (bijOn_loewnerMap hU₀ ht).mapsTo hz
  have htraj := isLoewnerTrajectory_loewnerMap hU₀ ht hz
  obtain ⟨n, hn⟩ := exists_nat_gt (16 * t / (y / 2) ^ 2)
  have hn0 : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  set τ := t / n with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτy : 16 * τ ≤ (y / 2) ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at hn
    rw [hτ, ← mul_div_assoc, div_le_iff₀ hn0]
    linarith
  suffices h : ∀ k : ℕ, k ≤ n →
      (∀ᶠ p : C(ℝ≥0, ℝ) × ℂ in 𝓝 (U₀, z), p.2 ∈ loewnerDomain (drivingExt p.1) (k * τ)) ∧
      Tendsto (fun p : C(ℝ≥0, ℝ) × ℂ ↦ loewnerMap (drivingExt p.1) (k * τ) p.2) (𝓝 (U₀, z))
        (𝓝 (loewnerMap (drivingExt U₀) (k * τ) z)) by
    have h1 := h n le_rfl
    rwa [hτ, mul_div_cancel₀ _ hn0.ne'] at h1
  intro k
  induction k with
  | zero =>
    intro _
    have him : ∀ᶠ p : C(ℝ≥0, ℝ) × ℂ in 𝓝 (U₀, z), 0 < p.2.im :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds hz.1
    rw [Nat.cast_zero, zero_mul]
    refine ⟨him.mono fun p hp ↦ ?_, ?_⟩
    · rw [loewnerDomain_zero (by fun_prop)]
      exact hp
    · rw [loewnerMap_zero hU₀ hz.1]
      refine (continuous_snd.tendsto (U₀, z)).congr' ?_
      filter_upwards [him] with p hp using (loewnerMap_zero (by fun_prop) hp).symm
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hk)
    set s := (k : ℝ) * τ with hs
    have hs0 : 0 ≤ s := by positivity
    have hst : s + τ ≤ t := by
      have : ((k + 1 : ℕ) : ℝ) * τ ≤ n * τ := by gcongr
      rw [hτ, mul_div_cancel₀ _ hn0.ne'] at this
      push_cast at this
      linarith
    have hsucc : ((k + 1 : ℕ) : ℝ) * τ = s + τ := by push_cast; ring
    rw [hsucc]
    set w := loewnerMap (drivingExt U₀) s z with hw
    have hzs : z ∈ loewnerDomain (drivingExt U₀) (s + τ) := loewnerDomain_anti hst hz
    have hwy : y ≤ w.im := htraj.im_le_im hU₀ hz.1 ⟨hs0, by linarith⟩
    have hwy' : ∀ᶠ p : C(ℝ≥0, ℝ) × ℂ in 𝓝 (U₀, z),
        y / 2 ≤ (loewnerMap (drivingExt p.1) s p.2).im := by
      have h3 := (Complex.continuous_im.tendsto w).comp h2
      exact (h3.eventually (lt_mem_nhds (show y / 2 < w.im by linarith))).mono fun _ h ↦ h.le
    have hdr {η : ℝ} (hη : 0 < η) : ∀ᶠ p : C(ℝ≥0, ℝ) × ℂ in 𝓝 (U₀, z),
        ∀ r ∈ Icc 0 τ, |drivingExt p.1 (s + r) - drivingExt U₀ (s + r)| ≤ η := by
      have h3 := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
        (continuous_fst.tendsto (U₀, z)) (Icc 0 (s + τ).toNNReal) isCompact_Icc
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 h3 η hη] with p hp r hr
      have := hp (s + r).toNNReal ⟨zero_le, Real.toNNReal_le_toNNReal (by linarith [hr.2])⟩
      rw [dist_comm, Real.dist_eq] at this
      exact this.le
    have hclose {η : ℝ} (hη : 0 < η) : ∀ᶠ p : C(ℝ≥0, ℝ) × ℂ in 𝓝 (U₀, z),
        p.2 ∈ loewnerDomain (drivingExt p.1) (s + τ) ∧
        ‖loewnerMap (drivingExt p.1) (s + τ) p.2 - loewnerMap (drivingExt U₀) (s + τ) z‖ ≤
          2 * ‖loewnerMap (drivingExt p.1) s p.2 - w‖ + η := by
      filter_upwards [h1, hwy', hdr hη] with p hp1 hp2 hp3
      obtain ⟨h4, -, h5⟩ := norm_loewnerMap_sub_le (U := fun r ↦ drivingExt p.1 (s + r))
        (V := fun r ↦ drivingExt U₀ (s + r)) (by fun_prop) (by fun_prop) (half_pos hy0) hτ0 hτy
        hp2 (show y / 2 ≤ w.im by linarith) hη.le hp3
      have h6 := (mem_loewnerDomain_add_iff (continuous_drivingExt p.1) hs0 hτ0).2 ⟨hp1, h4⟩
      refine ⟨h6, ?_⟩
      rwa [loewnerMap_add (continuous_drivingExt p.1) hs0 hτ0 h6, loewnerMap_add hU₀ hs0 hτ0 hzs]
    refine ⟨(hclose one_pos).mono fun p hp ↦ hp.1, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
    have h3 : ∀ᶠ p : C(ℝ≥0, ℝ) × ℂ in 𝓝 (U₀, z),
        ‖loewnerMap (drivingExt p.1) s p.2 - w‖ < ε / 4 := by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.1 h2 (ε / 4) (by positivity)
    filter_upwards [hclose (show 0 < ε / 4 by positivity), h3] with p hp hp'
    rw [dist_eq_norm]
    linarith [hp.2]

/-- The set of pairs `(U, z)` with `z ∈ H_t(U)` is open. -/
theorem isOpen_setOf_mem_loewnerDomain (ht : 0 ≤ t) :
    IsOpen {p : C(ℝ≥0, ℝ) × ℂ | p.2 ∈ loewnerDomain (drivingExt p.1) t} :=
  isOpen_iff_mem_nhds.2 fun _ hp ↦ (stability _ ht hp).1

/-- The driving functions whose hull at time `t` does not meet a compact set `C` of the upper
half-plane form an open set. -/
theorem isOpen_setOf_subset_loewnerDomain (ht : 0 ≤ t) {C : Set ℂ} (hC : IsCompact C) :
    IsOpen {U : C(ℝ≥0, ℝ) | C ⊆ loewnerDomain (drivingExt U) t} := by
  refine isOpen_iff_mem_nhds.2 fun U hU ↦ ?_
  exact hC.eventually_forall_of_forall_eventually
    (P := fun (U : C(ℝ≥0, ℝ)) z ↦ z ∈ loewnerDomain (drivingExt U) t)
    fun z hz ↦ (isOpen_setOf_mem_loewnerDomain ht).mem_nhds (hU hz)

end TruthMines.Core.Probability.StatMech
