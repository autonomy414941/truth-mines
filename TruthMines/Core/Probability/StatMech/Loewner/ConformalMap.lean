module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import TruthMines.Core.Probability.StatMech.Loewner.MappingOut
public import TruthMines.Core.Probability.StatMech.Loewner.Trajectory

/-!
# The conformal maps of the chordal Loewner equation

Let `U` be a continuous driving function. For a point `z` of the upper half-plane, let `g_t z` be
the value at time `t` of the trajectory which starts at `z` (`loewnerMap`). It is defined on the
set `H_t` of points whose trajectory exists up to time `t` (`loewnerDomain`). The complement `K_t`
of `H_t` in the upper half-plane is the Loewner hull (`loewnerHull`).

Here we prove that `H_t` is open (`isOpen_loewnerDomain`), and that `g_t` is a bijection of `H_t`
onto the upper half-plane (`bijOn_loewnerMap`) with the derivative
`g_t' z = exp (-∫₀ᵗ 2 / (g_s z - U_s)² ds)` (`hasDerivAt_loewnerMap`).

Proof. The formula for the difference of two trajectories gives the difference quotients of the
inverse of `g_t`, and dominated convergence gives its derivative, which is not `0`. So the inverse
is holomorphic and injective on the upper half-plane, hence open. The derivative of `g_t` follows.

References: N. Berestycki, J. R. Norris, *Lectures on Schramm–Loewner Evolution*, 2016, Propositions
8.1 and 8.2; G. F. Lawler, *Conformally Invariant Processes in the Plane*, AMS, 2005, Section 4.1.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Set Filter Topology Bornology Asymptotics
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {U : ℝ → ℝ} {s t : ℝ} {z w : ℂ} {u : ℝ → ℂ}

/-- The set `H_t` of points of the upper half-plane whose trajectory exists up to time `t`. -/
def loewnerDomain (U : ℝ → ℝ) (t : ℝ) : Set ℂ :=
  {z | 0 < z.im ∧ ∃ u, IsLoewnerTrajectory U t z u}

/-- The Loewner hull `K_t`: the points of the upper half-plane which meet the driving function up to
time `t`. -/
def loewnerHull (U : ℝ → ℝ) (t : ℝ) : Set ℂ := upperHalfPlaneSet \ loewnerDomain U t

open Classical in
/-- The Loewner map `g_t`: the value at time `t` of the trajectory which starts at `z`. The value is
`0` if there is no such trajectory. -/
noncomputable def loewnerMap (U : ℝ → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  if h : ∃ u, IsLoewnerTrajectory U t z u then h.choose t else 0

theorem loewnerDomain_subset : loewnerDomain U t ⊆ upperHalfPlaneSet := fun _ hz ↦ hz.1

theorem upperHalfPlaneSet_diff_loewnerHull :
    upperHalfPlaneSet \ loewnerHull U t = loewnerDomain U t :=
  sdiff_sdiff_cancel_left loewnerDomain_subset

theorem IsLoewnerTrajectory.loewnerMap_eq (hu : IsLoewnerTrajectory U t z u) (hU : Continuous U)
    (ht : 0 ≤ t) : loewnerMap U t z = u t := by
  have h : ∃ u, IsLoewnerTrajectory U t z u := ⟨u, hu⟩
  rw [loewnerMap, dite_eq_left h]
  exact h.choose_spec.eqOn hu hU ⟨ht, le_rfl⟩

/-- `s ↦ g_s z` is the trajectory of `z`: it solves the Loewner equation. -/
theorem isLoewnerTrajectory_loewnerMap (hU : Continuous U) (ht : 0 ≤ t)
    (hz : z ∈ loewnerDomain U t) : IsLoewnerTrajectory U t z (fun s ↦ loewnerMap U s z) := by
  obtain ⟨-, u, hu⟩ := hz
  exact hu.congr ht fun s hs ↦ (hu.mono hs.2).loewnerMap_eq hU hs.1

theorem loewnerDomain_anti (hst : s ≤ t) : loewnerDomain U t ⊆ loewnerDomain U s :=
  fun _ hz ↦ ⟨hz.1, hz.2.imp fun _ hu ↦ hu.mono hst⟩

/-- `g_t` is a bijection of `H_t` onto the upper half-plane. -/
theorem bijOn_loewnerMap (hU : Continuous U) (ht : 0 ≤ t) :
    BijOn (loewnerMap U t) (loewnerDomain U t) upperHalfPlaneSet := by
  refine ⟨fun z hz ↦ ?_, fun z hz w hw h ↦ ?_, fun w hw ↦ ?_⟩
  · exact (isLoewnerTrajectory_loewnerMap hU ht hz).im_pos hU hz.1 ⟨ht, le_rfl⟩
  · exact (isLoewnerTrajectory_loewnerMap hU ht hz).eq_of_apply_eq
      (isLoewnerTrajectory_loewnerMap hU ht hw) hU ht h
  · obtain ⟨z, u, hz, hu, rfl⟩ := exists_isLoewnerTrajectory_apply_eq hU ht hw
    exact ⟨z, ⟨hz, u, hu⟩, hu.loewnerMap_eq hU ht⟩

/-! ## Holomorphy -/

/-- The inverse of `g_t` is differentiable. -/
private theorem hasDerivAt_inverse (hU : Continuous U) (ht : 0 ≤ t) {Z : ℂ → ℂ} {u : ℂ → ℝ → ℂ}
    (hZ : ∀ w, 0 < w.im → 0 < (Z w).im ∧ IsLoewnerTrajectory U t (Z w) (u w) ∧ u w t = w)
    (hw : 0 < w.im) :
    HasDerivAt Z (Complex.exp (∫ r in (0 : ℝ)..t, 2 / (u w r - U r) ^ 2)) w := by
  set y := w.im with hy
  have hnear : ∀ᶠ x in 𝓝 w, y / 2 < x.im :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (show y / 2 < w.im by linarith)
  let F : ℂ → ℝ → ℂ := fun x r ↦ 2 / ((u x r - U r) * (u w r - U r))
  have hF {x : ℂ} (hx : y / 2 < x.im) {r : ℝ} (hr : r ∈ Icc 0 t) : ‖F x r‖ ≤ 4 / y ^ 2 := by
    obtain ⟨h1, h2, h3⟩ := hZ x (by linarith)
    obtain ⟨h1', h2', h3'⟩ := hZ w hw
    have h4 := h2.im_le_norm_sub hU h1 hr
    have h5 := h2'.im_le_norm_sub hU h1' hr
    rw [h3] at h4
    rw [h3', ← hy] at h5
    simp only [F, norm_div, norm_mul, Complex.norm_ofNat]
    rw [show 4 / y ^ 2 = 2 / (y / 2 * y) by field_simp; norm_num]
    gcongr
    exact hx.le.trans h4
  have hI {x : ℂ} (hx : y / 2 < x.im) {r : ℝ} (hr : r ∈ Icc 0 t) :
      ‖∫ q in (0 : ℝ)..r, F x q‖ ≤ 4 / y ^ 2 * t := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 / y ^ 2) fun q hq ↦ ?_).trans
      ?_
    · rw [uIoc_of_le hr.1] at hq
      exact hF hx ⟨hq.1.le, hq.2.trans hr.2⟩
    · rw [sub_zero, abs_of_nonneg hr.1]
      gcongr
      exact hr.2
  have hZsub {x : ℂ} (hx : y / 2 < x.im) :
      Z x - Z w = (x - w) * Complex.exp (∫ q in (0 : ℝ)..t, F x q) := by
    obtain ⟨-, h2, h3⟩ := hZ x (by linarith)
    obtain ⟨-, h2', h3'⟩ := hZ w hw
    have := h2.sub_eq h2' hU ⟨ht, le_rfl⟩
    rw [h3, h3'] at this
    rw [this, mul_assoc, ← Complex.exp_add]
    simp [F]
  have husub {x : ℂ} (hx : y / 2 < x.im) {r : ℝ} (hr : r ∈ Icc 0 t) :
      ‖u x r - u w r‖ ≤ ‖x - w‖ * (Real.exp (4 / y ^ 2 * t) * Real.exp (4 / y ^ 2 * t)) := by
    obtain ⟨-, h2, -⟩ := hZ x (by linarith)
    obtain ⟨-, h2', -⟩ := hZ w hw
    rw [h2.sub_eq h2' hU hr, hZsub hx, mul_assoc, norm_mul, norm_mul]
    gcongr
    · exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 (hI hx ⟨ht, le_rfl⟩))
    · refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_neg]
      exact hI hx hr
  have hu {r : ℝ} (hr : r ∈ Icc 0 t) : Tendsto (fun x ↦ u x r) (𝓝 w) (𝓝 (u w r)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun x ↦ norm_nonneg _)
      (hnear.mono fun x hx ↦ husub hx hr) ?_
    have h1 : Tendsto (fun x : ℂ ↦ ‖x - w‖) (𝓝 w) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).norm.tendsto (f := fun x : ℂ ↦ ‖x - w‖) w
    simpa using h1.mul_const (Real.exp (4 / y ^ 2 * t) * Real.exp (4 / y ^ 2 * t))
  have hlim : Tendsto (fun x ↦ ∫ q in (0 : ℝ)..t, F x q) (𝓝 w) (𝓝 (∫ q in (0 : ℝ)..t, F w q)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ 4 / y ^ 2) ?_ ?_ (by simp) ?_
    · filter_upwards [hnear] with x hx
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
      rw [uIoc_of_le ht]
      exact ((hZ x (by linarith)).2.1.continuousOn_two_div (hZ w hw).2.1 hU).mono
        Ioc_subset_Icc_self
    · filter_upwards [hnear] with x hx
      refine Eventually.of_forall fun r hr ↦ hF hx ?_
      rw [uIoc_of_le ht] at hr
      exact Ioc_subset_Icc_self hr
    · refine Eventually.of_forall fun r hr ↦ ?_
      rw [uIoc_of_le ht] at hr
      have h0 := (hZ w hw).2.1.sub_ne_zero (Ioc_subset_Icc_self hr)
      exact tendsto_const_nhds.div (((hu (Ioc_subset_Icc_self hr)).sub_const _).mul_const _)
        (mul_ne_zero h0 h0)
  rw [hasDerivAt_iff_tendsto_slope]
  have hval : ∫ r in (0 : ℝ)..t, 2 / (u w r - U r) ^ 2 = ∫ q in (0 : ℝ)..t, F w q := by
    simp only [F, sq]
  rw [hval]
  refine ((Complex.continuous_exp.tendsto _).comp hlim |>.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hnear, self_mem_nhdsWithin] with x hx hne
  have : x - w ≠ 0 := sub_ne_zero.2 hne
  rw [slope_def_field, hZsub hx, mul_div_cancel_left₀ _ this]
  rfl

private theorem exists_inverse (hU : Continuous U) (ht : 0 ≤ t) :
    ∃ (Z : ℂ → ℂ) (u : ℂ → ℝ → ℂ),
      ∀ w, 0 < w.im → 0 < (Z w).im ∧ IsLoewnerTrajectory U t (Z w) (u w) ∧ u w t = w := by
  have h (w : ℂ) : ∃ p : ℂ × (ℝ → ℂ), 0 < w.im →
      0 < p.1.im ∧ IsLoewnerTrajectory U t p.1 p.2 ∧ p.2 t = w := by
    by_cases hw : 0 < w.im
    · obtain ⟨z, u, h⟩ := exists_isLoewnerTrajectory_apply_eq hU ht hw
      exact ⟨(z, u), fun _ ↦ h⟩
    · exact ⟨0, fun h ↦ absurd h hw⟩
  choose p hp using h
  exact ⟨fun w ↦ (p w).1, fun w ↦ (p w).2, hp⟩

private theorem hasDerivAt_and_mem_nhds (hU : Continuous U) (ht : 0 ≤ t)
    (hz : z ∈ loewnerDomain U t) : loewnerDomain U t ∈ 𝓝 z ∧ HasDerivAt (loewnerMap U t)
      (Complex.exp (-∫ r in (0 : ℝ)..t, 2 / (loewnerMap U r z - U r) ^ 2)) z := by
  obtain ⟨Z, u, hZ⟩ := exists_inverse hU ht
  have hmap := bijOn_loewnerMap hU ht
  have hw : 0 < (loewnerMap U t z).im := hmap.mapsTo hz
  have hZdom {w : ℂ} (hw : 0 < w.im) : Z w ∈ loewnerDomain U t :=
    ⟨(hZ w hw).1, _, (hZ w hw).2.1⟩
  have hr {w : ℂ} (hw : 0 < w.im) : loewnerMap U t (Z w) = w :=
    ((hZ w hw).2.1.loewnerMap_eq hU ht).trans (hZ w hw).2.2
  have hl {x : ℂ} (hx : x ∈ loewnerDomain U t) : Z (loewnerMap U t x) = x :=
    hmap.injOn (hZdom (hmap.mapsTo hx)) hx (hr (hmap.mapsTo hx))
  have hd := hasDerivAt_inverse hU ht hZ hw
  have hdiff : DifferentiableOn ℂ Z upperHalfPlaneSet := fun w hw ↦
    (hasDerivAt_inverse hU ht hZ hw).differentiableAt.differentiableWithinAt
  have hnhds := isOpen_upperHalfPlaneSet.mem_nhds hw
  have hinj : InjOn Z upperHalfPlaneSet := fun a ha b hb h ↦ by rw [← hr ha, h, hr hb]
  have hopen := nhds_le_map_nhds_of_injOn isOpen_upperHalfPlaneSet hdiff hinj hw
  rw [hl hz] at hopen
  have hmem : loewnerDomain U t ∈ 𝓝 z :=
    hopen (mem_map.2 (mem_of_superset hnhds fun w hw ↦ hZdom hw))
  refine ⟨hmem, ?_⟩
  have hcont : ContinuousAt (loewnerMap U t) z := by
    refine Tendsto.mono_left ?_ hopen
    rw [tendsto_map'_iff]
    refine tendsto_id.congr' ?_
    filter_upwards [hnhds] with w hw using (hr hw).symm
  have h1 := HasDerivAt.of_local_left_inverse hcont hd (Complex.exp_ne_zero _)
    (by filter_upwards [hmem] with x hx using hl hx)
  convert h1 using 1
  rw [← Complex.exp_neg]
  congr 2
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le ht] at hr
  have h2 := (hZ _ hw).2.1
  rw [hl hz] at h2
  have h3 := (isLoewnerTrajectory_loewnerMap hU ht hz).eqOn h2 hU hr
  simp only at h3 ⊢
  rw [h3]

theorem isOpen_loewnerDomain (hU : Continuous U) (ht : 0 ≤ t) : IsOpen (loewnerDomain U t) :=
  isOpen_iff_mem_nhds.2 fun _ hz ↦ (hasDerivAt_and_mem_nhds hU ht hz).1

/-- The derivative `g_t' z = exp (-∫₀ᵗ 2 / (g_s z - U_s)² ds)`. -/
theorem hasDerivAt_loewnerMap (hU : Continuous U) (ht : 0 ≤ t) (hz : z ∈ loewnerDomain U t) :
    HasDerivAt (loewnerMap U t)
      (Complex.exp (-∫ r in (0 : ℝ)..t, 2 / (loewnerMap U r z - U r) ^ 2)) z :=
  (hasDerivAt_and_mem_nhds hU ht hz).2

end TruthMines.Core.Probability.StatMech
