module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Trajectories of the chordal Loewner equation

Let `U : ℝ → ℝ` be continuous. A trajectory of the chordal Loewner equation with driving function
`U` is a solution of `u' = 2 / (u - U)` on `[0, t]` which does not meet `U`
(`IsLoewnerTrajectory`). Only the values of `U` on `[0, t]` matter.

1. The difference of two trajectories is the difference of their initial points times
   `exp (-∫ 2 / ((u - U) (v - U)))` (`IsLoewnerTrajectory.sub_eq`). So a trajectory is determined by
   its initial point, and by its end point. No theorem on the smooth dependence on initial values is
   used here or in the sequel.
2. The imaginary part keeps its sign, and it decreases in the upper half-plane
   (`IsLoewnerTrajectory.im_eq`, `IsLoewnerTrajectory.im_le_im`).
3. Every point of the upper half-plane is the end point of a trajectory in the upper half-plane
   (`exists_isLoewnerTrajectory_apply_eq`). The reversed equation has a solution for all times,
   because its vector field is bounded and Lipschitz where the imaginary part is bounded below.
4. Trajectories exist up to time `t` for initial points far from the driving function
   (`exists_isLoewnerTrajectory_of_le`).
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Set Filter Topology MeasureTheory
open UpperHalfPlane (upperHalfPlaneSet)

/-! ## Linear equations -/

/-- The solution of `v' = a v` on `[0, t]` is `v 0 * exp (∫ a)`. -/
theorem eq_mul_exp_integral {v a : ℝ → ℂ} {t : ℝ} (ha : ContinuousOn a (Icc 0 t))
    (hv : ∀ s ∈ Icc 0 t, HasDerivWithinAt v (a s * v s) (Icc 0 t) s) {s : ℝ} (hs : s ∈ Icc 0 t) :
    v s = v 0 * Complex.exp (∫ r in (0 : ℝ)..s, a r) := by
  have ht : 0 ≤ t := hs.1.trans hs.2
  set b : ℝ → ℂ := IccExtend ht ((Icc 0 t).domRestrict a) with hb
  have hbc : Continuous b := (continuousOn_iff_continuous_domRestrict.1 ha).Icc_extend'
  have hba {r : ℝ} (hr : r ∈ Icc 0 t) : b r = a r := by simp [hb, IccExtend_of_mem ht _ hr]
  have hA (r : ℝ) : HasDerivAt (fun r ↦ ∫ x in (0 : ℝ)..r, b x) (b r) r :=
    intervalIntegral.integral_hasDerivAt_right (hbc.intervalIntegrable _ _)
      hbc.aestronglyMeasurable.stronglyMeasurableAtFilter hbc.continuousAt
  set w : ℝ → ℂ := fun r ↦ v r * Complex.exp (-∫ x in (0 : ℝ)..r, b x)
  have hw (r : ℝ) (hr : r ∈ Icc 0 t) : HasDerivWithinAt w 0 (Icc 0 t) r := by
    have := (hv r hr).mul ((hA r).neg.cexp.hasDerivWithinAt (s := Icc 0 t))
    convert this using 1
    rw [hba hr]; ring
  have hconst : w s = w 0 := by
    refine constant_of_has_deriv_right_zero (fun r hr ↦ (hw r hr).continuousWithinAt)
      (fun r hr ↦ ?_) s hs
    exact (hw r ⟨hr.1, hr.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr)
  have hint : ∫ r in (0 : ℝ)..s, a r = ∫ x in (0 : ℝ)..s, b x := by
    refine intervalIntegral.integral_congr fun r hr ↦ (hba ?_).symm
    rw [uIcc_of_le hs.1] at hr
    exact ⟨hr.1, hr.2.trans hs.2⟩
  have : v s * Complex.exp (-∫ x in (0 : ℝ)..s, b x) = v 0 := by simpa [w] using hconst
  rw [hint, ← this, mul_assoc, ← Complex.exp_add]
  simp

/-! ## Trajectories -/

/-- `u` solves the chordal Loewner equation `u' = 2 / (u - U)` on `[0, t]` with `u 0 = z`, and does
not meet the driving function `U` in this time. -/
structure IsLoewnerTrajectory (U : ℝ → ℝ) (t : ℝ) (z : ℂ) (u : ℝ → ℂ) : Prop where
  apply_zero : u 0 = z
  ne : ∀ s ∈ Icc 0 t, u s ≠ U s
  hasDerivWithinAt : ∀ s ∈ Icc 0 t, HasDerivWithinAt u (2 / (u s - U s)) (Icc 0 t) s

namespace IsLoewnerTrajectory

variable {U : ℝ → ℝ} {s t : ℝ} {z w : ℂ} {u v : ℝ → ℂ}

theorem sub_ne_zero (hu : IsLoewnerTrajectory U t z u) (hs : s ∈ Icc 0 t) : u s - U s ≠ 0 :=
  _root_.sub_ne_zero.2 (hu.ne s hs)

theorem continuousOn (hu : IsLoewnerTrajectory U t z u) : ContinuousOn u (Icc 0 t) :=
  fun s hs ↦ (hu.hasDerivWithinAt s hs).continuousWithinAt

theorem mono (hu : IsLoewnerTrajectory U t z u) (hst : s ≤ t) : IsLoewnerTrajectory U s z u where
  apply_zero := hu.apply_zero
  ne r hr := hu.ne r ⟨hr.1, hr.2.trans hst⟩
  hasDerivWithinAt r hr :=
    (hu.hasDerivWithinAt r ⟨hr.1, hr.2.trans hst⟩).mono (Icc_subset_Icc_right hst)

theorem congr (hu : IsLoewnerTrajectory U t z u) (ht : 0 ≤ t) (h : EqOn v u (Icc 0 t)) :
    IsLoewnerTrajectory U t z v where
  apply_zero := (h ⟨le_rfl, ht⟩).trans hu.apply_zero
  ne s hs := h hs ▸ hu.ne s hs
  hasDerivWithinAt s hs := by
    rw [h hs]
    exact (hu.hasDerivWithinAt s hs).congr h (h hs)

/-- The imaginary part of a trajectory is `Im z` times an exponential factor. -/
theorem im_eq (hu : IsLoewnerTrajectory U t z u) (hU : Continuous U) (hs : s ∈ Icc 0 t) :
    (u s).im = z.im * Real.exp (-∫ r in (0 : ℝ)..s, 2 / ‖u r - U r‖ ^ 2) := by
  have hc : ContinuousOn (fun r ↦ ((-(2 / ‖u r - U r‖ ^ 2) : ℝ) : ℂ)) (Icc 0 t) := by
    refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.neg ?_)
    refine continuousOn_const.div ?_ fun r hr ↦ by simpa using hu.sub_ne_zero hr
    exact ((hu.continuousOn.sub (Complex.continuous_ofReal.comp hU).continuousOn).norm).pow 2
  have key := eq_mul_exp_integral (v := fun r ↦ ((u r).im : ℂ)) hc (fun r hr ↦ ?_) hs
  · rw [intervalIntegral.integral_ofReal, hu.apply_zero, intervalIntegral.integral_neg] at key
    exact_mod_cast key
  · have h1 := (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt r
      (hu.hasDerivWithinAt r hr)).ofReal_comp
    have h2 : ‖u r - U r‖ ^ 2 = Complex.normSq (u r - U r) := (Complex.normSq_eq_norm_sq _).symm
    refine h1.congr_deriv ?_
    rw [h2, ← Complex.ofReal_mul]
    simp [Complex.div_im]
    ring

theorem im_pos (hu : IsLoewnerTrajectory U t z u) (hU : Continuous U) (hz : 0 < z.im)
    (hs : s ∈ Icc 0 t) : 0 < (u s).im := by
  rw [hu.im_eq hU hs]
  positivity

/-- The imaginary part of a trajectory in the upper half-plane decreases. -/
theorem im_le_im (hu : IsLoewnerTrajectory U t z u) (hU : Continuous U) (hz : 0 < z.im)
    (hs : s ∈ Icc 0 t) : (u t).im ≤ (u s).im := by
  have hc : ContinuousOn (fun r ↦ 2 / ‖u r - U r‖ ^ 2) (Icc 0 t) := by
    refine continuousOn_const.div ?_ fun r hr ↦ by simpa using hu.sub_ne_zero hr
    exact ((hu.continuousOn.sub (Complex.continuous_ofReal.comp hU).continuousOn).norm).pow 2
  rw [hu.im_eq hU hs, hu.im_eq hU ⟨hs.1.trans hs.2, le_rfl⟩]
  gcongr
  refine intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
    (Eventually.of_forall fun r ↦ by positivity) ?_
  exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le (hs.1.trans hs.2)])

/-- A trajectory in the upper half-plane stays away from the real line. -/
theorem im_le_norm_sub (hu : IsLoewnerTrajectory U t z u) (hU : Continuous U) (hz : 0 < z.im)
    (hs : s ∈ Icc 0 t) : (u t).im ≤ ‖u s - U s‖ :=
  (hu.im_le_im hU hz hs).trans <| by
    simpa using (le_abs_self _).trans (Complex.abs_im_le_norm (u s - U s))

/-- The factor `2 / ((u - U) (v - U))` for two trajectories is continuous. -/
theorem continuousOn_two_div (hu : IsLoewnerTrajectory U t z u) (hv : IsLoewnerTrajectory U t w v)
    (hU : Continuous U) : ContinuousOn (fun r ↦ 2 / ((u r - U r) * (v r - U r))) (Icc 0 t) := by
  have hU' : ContinuousOn (fun r ↦ (U r : ℂ)) (Icc 0 t) :=
    (Complex.continuous_ofReal.comp hU).continuousOn
  exact continuousOn_const.div ((hu.continuousOn.sub hU').mul (hv.continuousOn.sub hU'))
    fun r hr ↦ mul_ne_zero (hu.sub_ne_zero hr) (hv.sub_ne_zero hr)

/-- The difference of two trajectories is the difference of the initial points times an exponential
factor. -/
theorem sub_eq (hu : IsLoewnerTrajectory U t z u) (hv : IsLoewnerTrajectory U t w v)
    (hU : Continuous U) (hs : s ∈ Icc 0 t) :
    u s - v s = (z - w) *
      Complex.exp (-∫ r in (0 : ℝ)..s, 2 / ((u r - U r) * (v r - U r))) := by
  have key := eq_mul_exp_integral (v := fun r ↦ u r - v r) (hu.continuousOn_two_div hv hU).neg
    (fun r hr ↦ ?_) hs
  · simpa only [hu.apply_zero, hv.apply_zero, Pi.neg_apply, intervalIntegral.integral_neg]
      using key
  · refine ((hu.hasDerivWithinAt r hr).sub (hv.hasDerivWithinAt r hr)).congr_deriv ?_
    have h1 := hu.sub_ne_zero hr
    have h2 := hv.sub_ne_zero hr
    simp only [Pi.neg_apply]
    field_simp
    ring

/-- Trajectories are determined by their initial point. -/
theorem eqOn (hu : IsLoewnerTrajectory U t z u) (hv : IsLoewnerTrajectory U t z v)
    (hU : Continuous U) : EqOn u v (Icc 0 t) := fun s hs ↦ by
  simpa [_root_.sub_eq_zero] using hu.sub_eq hv hU hs

/-- Trajectories are determined by their end point. -/
theorem eq_of_apply_eq (hu : IsLoewnerTrajectory U t z u) (hv : IsLoewnerTrajectory U t w v)
    (hU : Continuous U) (ht : 0 ≤ t) (h : u t = v t) : z = w := by
  simpa [h, _root_.sub_eq_zero] using hu.sub_eq hv hU ⟨ht, le_rfl⟩

end IsLoewnerTrajectory

/-! ## Existence -/

/-- The Picard–Lindelöf theorem, with the information that the solution stays in the ball. -/
private theorem exists_solution_mem_closedBall {f : ℝ → ℂ → ℂ} {t : ℝ} (ht : 0 ≤ t) {x : ℂ}
    {a L K : ℝ} (ha : 0 ≤ a) (hL0 : 0 ≤ L) (hK0 : 0 ≤ K)
    (hK : ∀ s ∈ Icc 0 t, ∀ y ∈ Metric.closedBall x a, ∀ y' ∈ Metric.closedBall x a,
      ‖f s y - f s y'‖ ≤ K * ‖y - y'‖)
    (hc : ∀ y ∈ Metric.closedBall x a, ContinuousOn (f · y) (Icc 0 t))
    (hL : ∀ s ∈ Icc 0 t, ∀ y ∈ Metric.closedBall x a, ‖f s y‖ ≤ L) (hLa : L * t ≤ a) :
    ∃ u : ℝ → ℂ, u 0 = x ∧ (∀ s, u s ∈ Metric.closedBall x a) ∧
      ∀ s ∈ Icc 0 t, HasDerivWithinAt u (f s (u s)) (Icc 0 t) s := by
  lift a to NNReal using ha
  lift L to NNReal using hL0
  lift K to NNReal using hK0
  replace hK (s : ℝ) (hs : s ∈ Icc 0 t) : LipschitzOnWith K (f s) (Metric.closedBall x a) :=
    .of_dist_le_mul fun y hy y' hy' ↦ by simpa only [dist_eq_norm] using hK s hs y hy y' hy'
  have hf : IsPicardLindelof f (⟨0, le_rfl, ht⟩ : Icc 0 t) x a 0 L K :=
    ⟨hK, hc, hL, by simpa [ht] using hLa⟩
  obtain ⟨α, hα⟩ :=
    ODE.FunSpace.exists_isFixedPt_next hf (Metric.mem_closedBall_self (NNReal.coe_nonneg _))
  have hmem (s : ℝ) : α.compProj s ∈ Metric.closedBall x a :=
    α.compProj_mem_closedBall hf.mul_max_le
  have h0 : α ⟨0, le_rfl, ht⟩ = x := by rw [← hα, ODE.FunSpace.next_apply₀]
  refine ⟨α.compProj, (ODE.FunSpace.compProj_val (α := α)).trans h0, hmem, fun s hs ↦ ?_⟩
  apply ODE.hasDerivWithinAt_picard_Icc ⟨le_rfl, ht⟩ hf.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ _ ↦ hmem _) x hs |>.congr_of_mem _ hs
  intro r hr
  nth_rw 1 [← hα]
  rw [ODE.FunSpace.compProj_of_mem hr, ODE.FunSpace.next_apply]

/-- The map `a ↦ 2 / a` is Lipschitz with the constant `2 / m ^ 2` on `{|a| ≥ m}`. -/
theorem norm_two_div_sub_le {a b : ℂ} {m : ℝ} (hm : 0 < m) (ha : m ≤ ‖a‖) (hb : m ≤ ‖b‖) :
    ‖2 / a - 2 / b‖ ≤ 2 / m ^ 2 * ‖a - b‖ := by
  have ha' : a ≠ 0 := norm_pos_iff.1 (hm.trans_le ha)
  have hb' : b ≠ 0 := norm_pos_iff.1 (hm.trans_le hb)
  have : 2 / a - 2 / b = 2 / (a * b) * (b - a) := by field_simp
  rw [this, norm_mul, norm_div, norm_mul, norm_sub_rev b a, Complex.norm_ofNat, sq]
  gcongr

/-- Every point of the upper half-plane is the end point of a trajectory in the upper half-plane.
It is found by solving the reversed equation, along which the imaginary part increases. -/
theorem exists_isLoewnerTrajectory_apply_eq {U : ℝ → ℝ} (hU : Continuous U) {t : ℝ} (ht : 0 ≤ t)
    {w : ℂ} (hw : 0 < w.im) :
    ∃ z u, 0 < z.im ∧ IsLoewnerTrajectory U t z u ∧ u t = w := by
  set y := w.im with hy
  let π : ℂ → ℂ := fun h ↦ ⟨h.re, max h.im y⟩
  have hπ (h h' : ℂ) : ‖π h - π h'‖ ≤ 2 * ‖h - h'‖ := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 := Complex.abs_re_le_norm (h - h')
    have h2 := Complex.abs_im_le_norm (h - h')
    have h3 := abs_max_sub_max_le_abs h.im h'.im y
    simp only [Complex.sub_re, Complex.sub_im, π] at *
    linarith
  have hm (h : ℂ) (c : ℝ) : y ≤ ‖π h - c‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simpa [π] using (le_max_right h.im y).trans (le_abs_self _)
  let f : ℝ → ℂ → ℂ := fun s h ↦ -(2 / (π h - U (t - s)))
  obtain ⟨h, h0, -, hd⟩ := exists_solution_mem_closedBall (f := f) (x := w) ht
    (a := 2 / y * t) (L := 2 / y) (K := 2 / y ^ 2 * 2) (by positivity) (by positivity)
    (by positivity)
    (fun s _ a _ b _ ↦ by
      simp only [f, neg_sub_neg]
      rw [norm_sub_rev, mul_assoc]
      refine (norm_two_div_sub_le hw (hm a _) (hm b _)).trans ?_
      rw [sub_sub_sub_cancel_right]
      gcongr
      exact hπ a b)
    (fun a _ ↦ by
      refine (continuous_const.div ?_ fun s ↦
        norm_pos_iff.1 (hw.trans_le (hm a _))).neg.continuousOn
      fun_prop)
    (fun s _ a _ ↦ by
      simp only [f, norm_neg, norm_div, Complex.norm_ofNat]
      gcongr
      exact hm a _)
    le_rfl
  have him : ∀ s ∈ Icc 0 t, y ≤ (h s).im := by
    have hd' (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivWithinAt (fun s ↦ (h s).im)
        (f s (h s)).im (Icc 0 t) s :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt s (hd s hs)
    have hmono : MonotoneOn (fun s ↦ (h s).im) (Icc 0 t) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
        (fun s hs ↦ (hd' s hs).continuousWithinAt)
        (fun s hs ↦ (hd' s (interior_subset hs)).mono interior_subset) fun s hs ↦ ?_
      have : 0 ≤ max (h s).im y := hw.le.trans (le_max_right _ _)
      have h1 : (f s (h s)).im = 2 * max (h s).im y / Complex.normSq (π (h s) - U (t - s)) := by
        simp [f, π, Complex.div_im]
      rw [h1]
      exact div_nonneg (by positivity) (Complex.normSq_nonneg _)
    intro s hs
    simpa [h0] using hmono ⟨le_rfl, ht⟩ hs hs.1
  have hπh (s : ℝ) (hs : s ∈ Icc 0 t) : π (h s) = h s := by
    simp [π, max_eq_left (him s hs)]
  have hflip {s : ℝ} (hs : s ∈ Icc 0 t) : t - s ∈ Icc 0 t :=
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨h t, fun s ↦ h (t - s), hw.trans_le (him t ⟨ht, le_rfl⟩), ⟨by simp, fun s hs ↦ ?_,
    fun s hs ↦ ?_⟩, by simp [h0]⟩
  · intro h1
    have := him _ (hflip hs)
    rw [h1] at this
    simp at this
    linarith
  · have h1 := (hd _ (hflip hs)).scomp s (h := fun s ↦ t - s) (h' := -1) (s := Icc 0 t)
      ((hasDerivAt_id s).const_sub t).hasDerivWithinAt fun r hr ↦ hflip hr
    refine h1.congr_deriv ?_
    simp [f, hπh _ (hflip hs)]

/-- A point at distance at least `2 r` from the driving function up to a time `t ≤ r ^ 2 / 2` is
the initial point of a trajectory up to time `t`, which moves by at most `r`. -/
theorem exists_isLoewnerTrajectory_of_le {U : ℝ → ℝ} (hU : Continuous U) {r t : ℝ} (ht : 0 ≤ t)
    (hr : 0 < r) (htr : 2 * t ≤ r ^ 2) {z : ℂ} (hz : ∀ s ∈ Icc 0 t, 2 * r ≤ ‖z - U s‖) :
    ∃ u, IsLoewnerTrajectory U t z u ∧ ∀ s, ‖u s - z‖ ≤ r := by
  have hm {s : ℝ} (hs : s ∈ Icc 0 t) {a : ℂ} (ha : a ∈ Metric.closedBall z r) : r ≤ ‖a - U s‖ := by
    have h1 := hz s hs
    have h2 := norm_sub_le_norm_sub_add_norm_sub z a (U s : ℂ)
    rw [mem_closedBall_iff_norm'] at ha
    linarith
  obtain ⟨u, h0, hmem, hd⟩ := exists_solution_mem_closedBall (f := fun s a ↦ 2 / (a - U s)) (x := z)
    ht (a := r) (L := 2 / r) (K := 2 / r ^ 2) hr.le (by positivity) (by positivity)
    (fun s hs a ha b hb ↦ by
      refine (norm_two_div_sub_le hr (hm hs ha) (hm hs hb)).trans ?_
      rw [sub_sub_sub_cancel_right])
    (fun a ha ↦
      continuousOn_const.div (by fun_prop) fun s hs ↦ norm_pos_iff.1 (hr.trans_le (hm hs ha)))
    (fun s hs a ha ↦ by
      simp only [norm_div, Complex.norm_ofNat]
      gcongr
      exact hm hs ha)
    (by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr]
      linarith)
  exact ⟨u, ⟨h0, fun s hs h ↦ (hr.trans_le (hm hs (hmem s))).ne' (by simp [h]), hd⟩,
    fun s ↦ mem_closedBall_iff_norm.1 (hmem s)⟩

end TruthMines.Core.Probability.StatMech
