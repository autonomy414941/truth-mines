import TruthMines.PlanarPhoton.Dilog

/-!
# Reflection of the primitive across the middle line
-/
noncomputable section

namespace TruthMines.PlanarPhoton

open Set Filter MeasureTheory
open scoped Topology Real

open Complex

private theorem matching (D : ℂ → ℝ)
    (hd : ∀ {w : ℝ → ℂ} {v : ℂ} {t : ℝ}, HasDerivAt w v t → w t ≠ 0 → (w t).re < 1 →
      HasDerivAt (fun s => D (w s)) (differential (w t) v) t)
    {z : ℂ} (ha : 0 < z.re) (hb : z.re < 1) :
    D z + D (1-z) = D (1/2) + D (1-1/2) := by
  let f (s : ℝ) : ℂ := 1/2 + s • (z-1/2)
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s => D (f s) + D (1-f s)) 0 t := by
    have hh : (f t).re = 1/2 + t * (z.re-1/2) := by simp [f, Complex.real_smul]
    have hpos : 0 < (f t).re := by nlinarith [ht.1, ht.2]
    have hlt : (f t).re < 1 := by nlinarith [ht.1, ht.2]
    have hf : HasDerivAt f (z-1/2) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (z-1/2)).const_add (1/2 : ℂ)
    have h1 : f t ≠ 0 := by intro h; simp [h] at hpos
    have h2 : (1 - f t).re < 1 := by rw [sub_re, one_re]; linarith
    have h3 : 1 - f t ≠ 0 := by
      intro h
      rw [← sub_eq_zero.mp h, one_re] at hlt
      exact lt_irrefl _ hlt
    simpa only [differential_flip, add_neg_cancel] using!
      (hd hf h1 hlt).add (hd (hf.const_sub 1) h3 h2)
  have hc := constant_of_has_deriv_right_zero (HasDerivAt.continuousOn he)
    (fun t ht => (he t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1
    (right_mem_Icc.mpr zero_le_one)
  simpa [f] using hc

/-- Only continuity is required at the two singularities. -/
theorem global_primitive :
    ∃ B : ℂ → ℝ, Continuous B ∧
      ∀ {w : ℝ → ℂ} {v : ℂ} {t : ℝ}, HasDerivAt w v t → w t ≠ 0 → w t ≠ 1 →
        HasDerivAt (fun s => B (w s)) (differential (w t) v) t := by
  obtain ⟨D, hc, hd⟩ := local_primitive
  let C := D (1/2) + D (1-1/2)
  let B (z : ℂ) := if z.re < 1 then D z else C - D (1-z)
  have left {z : ℂ} (h : z.re < 1) : B =ᶠ[𝓝 z] D := by
    filter_upwards [continuous_re.continuousAt.eventually (gt_mem_nhds h)] with u hu
    exact ite_eq_left hu
  have right {z : ℂ} (h : 0 < z.re) : B =ᶠ[𝓝 z] fun u => C - D (1-u) := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds h)] with u hu
    dsimp only [B]
    split_ifs with h'
    · exact eq_sub_iff_add_eq.mpr (matching D @hd hu h')
    · rfl
  refine ⟨B, continuous_iff_continuousAt.mpr ?_, ?_⟩
  · intro z
    by_cases h : z.re < 1
    · exact (hc z h).congr (left h).symm
    have hp : 0 < z.re := by linarith
    have he : (1-z).re < 1 := by rw [sub_re, one_re]; linarith
    exact (continuousAt_const.sub ((hc _ he).comp (continuousAt_const.sub continuousAt_id))).congr
      (right hp).symm
  · intro w v t hw hn hn'
    by_cases h : (w t).re < 1
    · exact (hd hw hn h).congr_of_eventuallyEq (hw.continuousAt.eventually (left h))
    have hp : 0 < (w t).re := by linarith
    have he : (1-w t).re < 1 := by rw [sub_re, one_re]; linarith
    have hd' := (hd (hw.const_sub 1) (sub_ne_zero.mpr hn'.symm) he).const_sub C
    rw [differential_flip, neg_neg] at hd'
    exact hd'.congr_of_eventuallyEq (hw.continuousAt.eventually (right hp))

end TruthMines.PlanarPhoton
