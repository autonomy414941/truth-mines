module

public import TruthMines.Core.Probability.StatMech.Loewner.BoundaryPoints

/-!
# Trajectories of real points

Let `U` be a continuous driving function. For a real point `x > U_0`, the trajectory `u` of `x`
for the Loewner equation stays on the real line and to the right of `U`, and it increases. Here we
prove the facts about these trajectories which do not involve probability.

* A trajectory survives up to time `t` if it exists on `[0, t]` (`Survives`). If the trajectory of
  `x` survives, then so does the trajectory of every `y > x` (`Survives.of_lt`).
* If the trajectory of `x` does not survive up to time `t`, then there is a time `T ≤ t` such that it
  survives up to every time before `T`, and `u_s - U_s` tends to `0` as `s → T`
  (`exists_death_time`).
* The reflection `x ↦ -x` exchanges the trajectories for `U` and `-U` (`survives_neg_iff`).

Reference: N. Berestycki, J. R. Norris, *Lectures on Schramm–Loewner Evolution*, 2016, the chapter
on the Bessel flow.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Set Filter Topology

variable {U : ℝ → ℝ} {s t x y m : ℝ} {z : ℂ} {u v : ℝ → ℂ}

/-- The trajectory of `z` survives up to time `t`: it does not meet the driving function `U` on
`[0, t]`. -/
def Survives (U : ℝ → ℝ) (t : ℝ) (z : ℂ) : Prop := ∃ u, IsLoewnerTrajectory U t z u

theorem Survives.mono (h : Survives U t z) (hst : s ≤ t) : Survives U s z :=
  h.imp fun _ hu ↦ hu.mono hst

theorem not_survives_of_le (h : ¬ Survives U s z) (hst : s ≤ t) : ¬ Survives U t z :=
  fun h' ↦ h (h'.mono hst)

/-- **The swallowing of real points**, for `Survives`. -/
theorem mem_closure_loewnerHull_iff_not_survives (hU : Continuous U) (ht : 0 ≤ t) (hx : x ≠ U 0) :
    (x : ℂ) ∈ closure (loewnerHull U t) ↔ ¬ Survives U t x :=
  mem_closure_loewnerHull_iff hU ht hx

/-! ## Reflection -/

theorem IsLoewnerTrajectory.neg (hu : IsLoewnerTrajectory U t z u) :
    IsLoewnerTrajectory (fun r ↦ -U r) t (-z) (fun r ↦ -u r) where
  apply_zero := by rw [hu.apply_zero]
  ne s hs h := hu.ne s hs (by
    rw [Complex.ofReal_neg] at h
    exact neg_injective h)
  hasDerivWithinAt s hs := (hu.hasDerivWithinAt s hs).neg.congr_deriv (by
    rw [Complex.ofReal_neg, ← neg_div, neg_sub_neg, ← neg_sub (u s) (U s : ℂ), div_neg, neg_div])

theorem survives_neg_iff : Survives (fun r ↦ -U r) t (-z) ↔ Survives U t z := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ⟨_, hu.neg⟩⟩
  have := hu.neg
  simp only [neg_neg] at this
  exact ⟨_, this⟩

/-! ## Order -/

namespace IsLoewnerTrajectory

/-- The trajectory of a real point is real. -/
theorem im_eq_zero (hu : IsLoewnerTrajectory U t x u) (hU : Continuous U) (hs : s ∈ Icc 0 t) :
    (u s).im = 0 := by
  rw [hu.im_eq hU hs, Complex.ofReal_im, zero_mul]

theorem ofReal_re (hu : IsLoewnerTrajectory U t x u) (hU : Continuous U) (hs : s ∈ Icc 0 t) :
    ((u s).re : ℂ) = u s :=
  Complex.ext rfl (by rw [Complex.ofReal_im, hu.im_eq_zero hU hs])

theorem norm_sub_eq (hu : IsLoewnerTrajectory U t x u) (hU : Continuous U) (hs : s ∈ Icc 0 t) :
    ‖u s - U s‖ = |(u s).re - U s| := by
  rw [← hu.ofReal_re hU hs, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Complex.ofReal_re]

/-- A continuous function without zeros on `[0, t]` which is positive at `0` is positive. -/
private theorem pos_of_ne_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 t)) (h0 : 0 < f 0)
    (hne : ∀ r ∈ Icc 0 t, f r ≠ 0) (hs : s ∈ Icc 0 t) : 0 < f s := by
  by_contra! h
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs.1 (hf.mono (Icc_subset_Icc_right hs.2))
    ⟨h, h0.le⟩
  exact hne r ⟨hr.1, hr.2.trans hs.2⟩ hr0

/-- The trajectory of a real point to the right of `U_0` stays to the right of `U`. -/
theorem lt_re (hu : IsLoewnerTrajectory U t x u) (hU : Continuous U) (hx : U 0 < x)
    (hs : s ∈ Icc 0 t) : U s < (u s).re := by
  refine sub_pos.1 (pos_of_ne_zero (f := fun r ↦ (u r).re - U r)
    ((Complex.continuous_re.comp_continuousOn hu.continuousOn).sub hU.continuousOn)
    (by rw [hu.apply_zero, Complex.ofReal_re]; linarith) (fun r hr h ↦ hu.ne r hr ?_) hs)
  rw [← hu.ofReal_re hU hr, sub_eq_zero.1 h]

/-- Trajectories of real points do not cross. -/
theorem re_lt_re (hu : IsLoewnerTrajectory U t x u) (hv : IsLoewnerTrajectory U t y v)
    (hU : Continuous U) (hxy : x < y) (hs : s ∈ Icc 0 t) : (u s).re < (v s).re := by
  refine sub_pos.1 (pos_of_ne_zero (f := fun r ↦ (v r).re - (u r).re)
    ((Complex.continuous_re.comp_continuousOn hv.continuousOn).sub
      (Complex.continuous_re.comp_continuousOn hu.continuousOn))
    (by rw [hu.apply_zero, hv.apply_zero, Complex.ofReal_re, Complex.ofReal_re]; linarith)
    (fun r hr h ↦ hxy.ne ?_) hs)
  have h1 := (hu.mono hr.2).eq_of_apply_eq (hv.mono hr.2) hU hr.1
    (by rw [← hu.ofReal_re hU hr, ← hv.ofReal_re hU hr, sub_eq_zero.1 h])
  exact_mod_cast h1

/-- The trajectory of a real point to the right of `U_0` increases. -/
theorem monotoneOn_re (hu : IsLoewnerTrajectory U t x u) (hU : Continuous U) (hx : U 0 < x) :
    MonotoneOn (fun r ↦ (u r).re) (Icc 0 t) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
    (Complex.continuous_re.comp_continuousOn hu.continuousOn)
    (fun r hr ↦ ((Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt r
      (hu.hasDerivWithinAt r (interior_subset hr)))).mono interior_subset) fun r hr ↦ ?_
  have hr' := interior_subset hr
  have h1 := hu.lt_re hU hx hr'
  rw [Complex.reCLM_apply, ← hu.ofReal_re hU hr', ← Complex.ofReal_sub]
  have h2 : (2 : ℂ) / (((u r).re - U r : ℝ) : ℂ) = ((2 / ((u r).re - U r) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h2, Complex.ofReal_re]
  exact div_nonneg zero_le_two (sub_pos.2 h1).le

/-- The distance of a surviving trajectory from the driving function has a positive minimum. -/
theorem exists_pos_forall_le (hu : IsLoewnerTrajectory U t z u) (hU : Continuous U) (ht : 0 ≤ t) :
    ∃ μ > 0, ∀ r ∈ Icc 0 t, μ ≤ ‖u r - U r‖ := by
  obtain ⟨q, hq, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ht)
    (hu.continuousOn.sub (Complex.continuous_ofReal.comp hU).continuousOn).norm
  exact ⟨_, norm_pos_iff.2 (hu.sub_ne_zero hq), fun r hr ↦ hmin hr⟩

end IsLoewnerTrajectory

/-- If the trajectory of `x > U_0` survives, then so do the trajectories of the points to the right
of `x`. -/
theorem Survives.of_lt (h : Survives U t x) (hU : Continuous U) (ht : 0 ≤ t) (hx : U 0 < x)
    (hxy : x < y) : Survives U t y := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨μ, hμ, hmin⟩ := hu.exists_pos_forall_le hU ht
  have h0 := hmin 0 ⟨le_rfl, ht⟩
  rw [hu.norm_sub_eq hU ⟨le_rfl, ht⟩, hu.apply_zero, Complex.ofReal_re,
    abs_of_pos (sub_pos.2 hx)] at h0
  obtain ⟨s, hs, v, hv, -, hvs⟩ := exists_isLoewnerTrajectory_exit (z := y) hU ht (half_pos hμ) (by
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact le_trans (by linarith) (le_abs_self _))
  rcases hvs with rfl | hvs
  · exact ⟨v, hv⟩
  have hs' : s ∈ Icc 0 s := ⟨hs.1, le_rfl⟩
  have h1 := (hu.mono hs.2).re_lt_re hv hU hxy hs'
  have h2 := hmin s hs
  rw [hu.norm_sub_eq hU hs, abs_of_pos (sub_pos.2 (hu.lt_re hU hx hs))] at h2
  rw [hv.norm_sub_eq hU hs', abs_of_pos (sub_pos.2 (hv.lt_re hU (hx.trans hxy) hs'))] at hvs
  linarith

/-- If the trajectory of `x > U_0` does not survive up to time `t`, then there is a time `T ≤ t`
such that it survives up to all times before `T`, and its distance from `U` tends to `0` at `T`. -/
theorem exists_death_time (hU : Continuous U) (ht : 0 ≤ t) (hx : U 0 < x)
    (h : ¬ Survives U t x) :
    ∃ T, 0 < T ∧ T ≤ t ∧ ¬ Survives U T x ∧ (∀ s < T, Survives U s x) ∧
      ∀ m > 0, ∃ s₁, 0 ≤ s₁ ∧ s₁ < T ∧ ∀ s ∈ Ico s₁ T, ∀ u, IsLoewnerTrajectory U s x u →
        (u s).re - U s < m := by
  -- the trajectory reaches every small distance `r` from `U`
  have hexit (r : ℝ) (hr : 0 < r) (hrx : r ≤ x - U 0) : ∃ σ, 0 ≤ σ ∧ ∃ v,
      IsLoewnerTrajectory U σ x v ∧ (v σ).re - U σ = r := by
    obtain ⟨σ, hσ, v, hv, -, hvσ⟩ := exists_isLoewnerTrajectory_exit (z := x) hU ht hr (by
      rw [← Complex.ofReal_sub, Complex.norm_real]
      exact hrx.trans (le_abs_self _))
    have hvσ := hvσ.resolve_left fun h1 ↦ h ⟨v, h1 ▸ hv⟩
    have hσ' : σ ∈ Icc 0 σ := ⟨hσ.1, le_rfl⟩
    rw [hv.norm_sub_eq hU hσ', abs_of_pos (sub_pos.2 (hv.lt_re hU hx hσ'))] at hvσ
    exact ⟨σ, hσ.1, v, hv, hvσ⟩
  let D : Set ℝ := {s | 0 ≤ s ∧ ¬ Survives U s x}
  have hDb : BddBelow D := ⟨0, fun s hs ↦ hs.1⟩
  have hDne : D.Nonempty := ⟨t, ht, h⟩
  set T := sInf D with hT
  have hT0 : 0 ≤ T := le_csInf hDne fun s hs ↦ hs.1
  have hσT {σ : ℝ} (hσ : Survives U σ x) : σ ≤ T :=
    le_csInf hDne fun s hs ↦ le_of_not_gt fun h1 ↦ hs.2 (hσ.mono h1.le)
  -- while the trajectory survives, small distances are reached later
  have hlater {s : ℝ} (hs : 0 ≤ s) {u : ℝ → ℂ} (hu : IsLoewnerTrajectory U s x u) {c : ℝ}
      (hc : 0 < c) : ∃ σ, s < σ ∧ ∃ v, IsLoewnerTrajectory U σ x v ∧ (v σ).re - U σ < c := by
    obtain ⟨μ, hμ, hmin⟩ := hu.exists_pos_forall_le hU hs
    obtain ⟨σ, hσ0, v, hv, hvσ⟩ := hexit (min (min (μ / 2) (c / 2)) (x - U 0))
      (by have := sub_pos.2 hx; positivity) (min_le_right _ _)
    have h1 : min (min (μ / 2) (c / 2)) (x - U 0) ≤ μ / 2 :=
      (min_le_left _ _).trans (min_le_left _ _)
    have h2 : min (min (μ / 2) (c / 2)) (x - U 0) ≤ c / 2 :=
      (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨σ, ?_, v, hv, by linarith⟩
    by_contra! h3
    have h4 := hmin σ ⟨hσ0, h3⟩
    rw [hu.norm_sub_eq hU ⟨hσ0, h3⟩, abs_of_pos (sub_pos.2 (hu.lt_re hU hx ⟨hσ0, h3⟩)),
      (hu.mono h3).eqOn hv hU ⟨hσ0, le_rfl⟩] at h4
    linarith
  have hTn : ¬ Survives U T x := fun ⟨u, hu⟩ ↦ by
    obtain ⟨σ, hσ, v, hv, -⟩ := hlater hT0 hu one_pos
    exact absurd (hσT ⟨v, hv⟩) (not_le.2 hσ)
  have hTpos : 0 < T := by
    obtain ⟨σ, hσ0, v, hv, -⟩ := hexit (x - U 0) (sub_pos.2 hx) le_rfl
    exact hσ0.trans_lt ((hσT ⟨v, hv⟩).lt_of_ne fun h1 ↦ hTn (h1 ▸ ⟨v, hv⟩))
  have hTs (s : ℝ) (hs : s < T) : Survives U s x := by
    rcases lt_or_ge s 0 with h1 | h1
    · obtain ⟨σ, hσ0, v, hv, -⟩ := hexit (x - U 0) (sub_pos.2 hx) le_rfl
      exact ⟨v, hv.mono (h1.le.trans hσ0)⟩
    · by_contra h2
      exact absurd (csInf_le hDb ⟨h1, h2⟩) (not_le.2 hs)
  refine ⟨T, hTpos, csInf_le hDb ⟨ht, h⟩, hTn, hTs, fun m hm ↦ ?_⟩
  obtain ⟨η, hη, hUη⟩ :=
    Metric.continuousAt_iff.1 (hU.continuousAt (x := T)) (m / 4) (by positivity)
  refine ⟨max 0 (T - η / 2), le_max_left _ _, max_lt hTpos (by linarith), fun s hs u hu ↦ ?_⟩
  have hs0 : 0 ≤ s := (le_max_left _ _).trans hs.1
  have hsη : T - η / 2 ≤ s := (le_max_right _ _).trans hs.1
  obtain ⟨σ, hσ, v, hv, hvσ⟩ := hlater hs0 hu (half_pos hm)
  have hσ1 := hσT ⟨v, hv⟩
  have h1 := hUη (x := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.2])
  have h2 := hUη (x := σ) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, abs_lt] at h1 h2
  have h3 := hv.monotoneOn_re hU hx ⟨hs0, hσ.le⟩ ⟨hs0.trans hσ.le, le_rfl⟩ hσ.le
  rw [hu.eqOn (hv.mono hσ.le) hU ⟨hs0, le_rfl⟩]
  simp only at h3
  linarith [h1.1, h2.2]

end TruthMines.Core.Probability.StatMech
