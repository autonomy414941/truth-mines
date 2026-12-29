module
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import TruthMines.Results.VacuumApparentHorizonPenrose.GraphFlux

/-!
# Regularity of the average through a pole

Integrating along the segment from c to x also covers x = c. Differentiation
under this integral replaces h by its derivative and increases the power of t.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces

namespace Pole

lemma window_open : IsOpen window := isOpen_Ioo

def radialAvg (h : ℝ → ℝ) (c : ℝ) (k : ℕ) (x : ℝ) :=
  ∫ t in (0 : ℝ)..1, t ^ k * h (c + (x - c) * t)

private lemma local_interval {x c : ℝ} (hx : x ∈ window) (hc : c ∈ window) :
    ∃ a b : ℝ, Icc a b ⊆ window ∧ c ∈ Icc a b ∧ Icc a b ∈ 𝓝 x := by
  obtain ⟨a,ha,hax⟩ := exists_between (lt_min hx.1 hc.1)
  obtain ⟨b,hbx,hb⟩ := exists_between (max_lt hx.2 hc.2)
  exact ⟨a,b,Icc_subset_Ioo ha hb,⟨(lt_min_iff.mp hax).2.le,(max_lt_iff.mp hbx).2.le⟩,
    Icc_mem_nhds (lt_min_iff.mp hax).1 (max_lt_iff.mp hbx).1⟩

private lemma seg_mem {c x a b t : ℝ} (hc : c ∈ Icc a b) (hx : x ∈ Icc a b)
    (ht : t ∈ Icc (0 : ℝ) 1) : c + (x - c) * t ∈ Icc a b := by
  simpa only [smul_eq_mul, mul_comm t] using (convex_Icc a b).add_smul_sub_mem hc hx ht

lemma avg_continuousOn {h : ℝ → ℝ} {c : ℝ} (hc : c ∈ window)
    (hh : ContinuousOn h window) (k : ℕ) : ContinuousOn (radialAvg h c k) window := by
  intro x hx
  obtain ⟨a,b,hs,hm,hn⟩ := local_interval hx hc
  let J := fun y : ℝ => (projIcc a b (hm.1.trans hm.2) y).val
  have hJ : Continuous J := continuous_subtype_val.comp continuous_projIcc
  have hj : Continuous (fun y => h (J y)) :=
    hh.comp_continuous hJ fun y => hs (projIcc a b (hm.1.trans hm.2) y).property
  have hA : Continuous (radialAvg (fun y => h (J y)) c k) := by
    unfold radialAvg
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun u t : ℝ => t ^ k * h (J (c + (u - c) * t))) _ continuous_const
    unfold Function.uncurry
    refine Continuous.mul (by fun_prop) (hj.comp ?_)
    fun_prop
  apply ContinuousAt.continuousWithinAt
  apply hA.continuousAt.congr
  filter_upwards [hn] with u hu
  unfold radialAvg
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  simp only [J,projIcc_of_mem _ (seg_mem hm hu ht)]

lemma avg_deriv {h : ℝ → ℝ} {c x : ℝ} (hc : c ∈ window)
    (hd : ∀ y ∈ window, DifferentiableAt ℝ h y)
    (hh : ContinuousOn (deriv h) window) (hx : x ∈ window) (k : ℕ) :
    HasDerivAt (radialAvg h c k) (radialAvg (deriv h) c (k+1) x) x := by
  obtain ⟨a,b,hs,hm,hn⟩ := local_interval hx hc
  have h0 : ContinuousOn h window := fun u hu => (hd u hu).continuousAt.continuousWithinAt
  let A (j : ℕ) (g : ℝ → ℝ) (u t : ℝ) := t ^ j * g (c + (u - c) * t)
  have ha (j : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g window)
      {u : ℝ} (hu : u ∈ Icc a b) : ContinuousOn (A j g u) (Icc 0 1) := by
    exact (continuousOn_id.pow j).mul (hg.comp (f := fun t => c + (u-c)*t)
      (by fun_prop) (fun t ht => hs (seg_mem hm hu ht)))
  have hmeas (j : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g window)
      {u : ℝ} (hu : u ∈ Icc a b) :
      AEStronglyMeasurable (A j g u) (volume.restrict (uIoc 0 1)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_uIoc
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (ha j hg hu).mono Ioc_subset_Icc_self
  have hx' : x ∈ Icc a b := mem_of_mem_nhds hn
  have hi : IntervalIntegrable (A k h x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ha k h0 hx'
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hh.mono hs)
  have hw : ∀ᵐ (t : ℝ) ∂volume, t ∈ uIoc (0 : ℝ) 1 → ∀ u ∈ Icc a b,
      ‖A (k+1) (deriv h) u t‖ ≤ C := by
    apply Eventually.of_forall
    intro t ht u hu
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have he : ‖t ^ (k + 1)‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ht.1.le _)]
      exact pow_le_one₀ ht.1.le ht.2
    unfold A
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) he).trans
      (hC _ (seg_mem hm hu (Ioc_subset_Icc_self ht)))
  have hdiff : ∀ᵐ (t : ℝ) ∂volume, t ∈ uIoc (0 : ℝ) 1 → ∀ u ∈ Icc a b,
      HasDerivAt (fun s => A k h s t) (A (k+1) (deriv h) u t) u := by
    apply Eventually.of_forall
    intro t ht u hu
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hl : HasDerivAt (fun s => c + (s-c)*t) t u := by
      simpa using ((((hasDerivAt_id' u).sub_const c).mul_const t).const_add c)
    have hd' := (hd _ (hs (seg_mem hm hu (Ioc_subset_Icc_self ht)))).hasDerivAt
    have hchain := (hd'.comp u hl).const_mul (t^k)
    unfold A
    rw [show t ^ (k+1) * deriv h (c + (u-c)*t) =
      t ^ k * (deriv h (c + (u-c)*t) * t) by ring]
    exact hchain
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := A k h) (F' := A (k+1) (deriv h)) (bound := fun _ => C) hn
    (by filter_upwards [hn] with u hu; exact hmeas k h0 hu)
    hi (hmeas (k+1) hh hx') hw intervalIntegrable_const hdiff).2

lemma avg_smooth {h : ℝ → ℝ} {c : ℝ} (hc : c ∈ window)
    {n : ℕ} (hh : ContDiffOn ℝ n h window) (k : ℕ) :
    ContDiffOn ℝ n (radialAvg h c k) window := by
  induction n generalizing h k with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact avg_continuousOn hc hh.continuousOn k
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen window_open] at hh ⊢
    have hd : ∀ u ∈ window, DifferentiableAt ℝ h u := fun u hu =>
      hh.1.differentiableAt (window_open.mem_nhds hu)
    have ha := fun u (hu : u ∈ window) => avg_deriv hc hd hh.2.2.continuousOn hu k
    refine ⟨fun u hu => (ha u hu).differentiableAt.differentiableWithinAt,
      (by simp), (ih hh.2.2 (k+1)).congr ?_⟩
    intro u hu
    exact (ha u hu).deriv

end Pole

end TruthMines.VacuumApparentHorizonPenrose
