module

public import TruthMines.Core.Probability.StatMech.Loewner.BoundaryPoints

/-!
# Trajectories of real points

Let `U` be a continuous driving function. For a real point `x > U_0`, the trajectory `u` of `x`
for the Loewner equation stays on the real line and to the right of `U`. Here we prove the facts
about these trajectories which do not involve probability.

* A trajectory survives up to time `t` if it exists on `[0, t]` (`Survives`). If the trajectory of
  `x` survives, then so does the trajectory of every `y > x` (`Survives.of_lt`).
* The reflection `x ↦ -x` exchanges the trajectories for `U` and `-U` (`survives_neg_iff`).

Reference: N. Berestycki, J. R. Norris, *Lectures on Schramm–Loewner Evolution*, 2016, the chapter
on the Bessel flow.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Set Filter Topology

variable {U : ℝ → ℝ} {s t x y : ℝ} {z : ℂ} {u v : ℝ → ℂ}

/-- The trajectory of `z` survives up to time `t`: it does not meet the driving function `U` on
`[0, t]`. -/
def Survives (U : ℝ → ℝ) (t : ℝ) (z : ℂ) : Prop := ∃ u, IsLoewnerTrajectory U t z u

theorem Survives.mono (h : Survives U t z) (hst : s ≤ t) : Survives U s z :=
  h.imp fun _ hu ↦ hu.mono hst

/-- **Hull-closure membership of real points**, for `Survives`. -/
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

end TruthMines.Core.Probability.StatMech
