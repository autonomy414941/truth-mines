module

public import TruthMines.Results.SubextremalKerrHorizonGluing.BackwardOptics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Affine focusing tail: positivity and strictly expanding entrance

A compactly supported conformal shear of sufficiently small integrated
energy gives a positive area radius when the Raychaudhuri equation is
solved from the terminal non-expanding sphere. A shear which is nonzero
on each generator gives a strictly expanding entrance, including the
poles. These are exact inequalities for the characteristic radius,
rather than an approximate optical profile.
-/
@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

private theorem tail_speed_integral {φ p e : ℝ→ℝ}
    (hcφ : ContinuousOn φ (Icc (0:ℝ) 1))
    (hce : ContinuousOn e (Icc (0:ℝ) 1))
    (hp : ∀ t∈Icc (0:ℝ) 1,HasDerivAt p (-(e t*φ t)) t)
    (hp1 : p 1=0) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    p t=∫ s in t..1,e s*φ s := by
  have hi : IntervalIntegrable (fun s=>e s*φ s) volume t 1 :=
    ((hce.mul hcφ).mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun s=>-p s) (f':=fun s=>e s*φ s)
    (fun s hs=>by
      have h := (hp s (by
        rw [uIcc_of_le ht.2] at hs
        exact Icc_subset_Icc_left ht.1 hs)).neg
      change HasDerivAt (-p) (e s*φ s) s
      simpa only [neg_neg] using h) hi
  simpa [hp1] using h.symm

/-- Uniform optical control in terms of the integral shear budget. -/
theorem affine_tail_focusing {φ p e : ℝ→ℝ} {R : ℝ} (hR : 0<R)
    (hcφ : ContinuousOn φ (Icc (0:ℝ) 1))
    (hcp : ContinuousOn p (Icc (0:ℝ) 1))
    (hce : ContinuousOn e (Icc (0:ℝ) 1))
    (he : ∀ t∈Icc (0:ℝ) 1,0≤e t)
    (hφ : ∀ t∈Icc (0:ℝ) 1,HasDerivAt φ (p t) t)
    (hp : ∀ t∈Icc (0:ℝ) 1,HasDerivAt p (-(e t*φ t)) t)
    (hφ1 : φ 1=R) (hp1 : p 1=0)
    (hsmall : (∫ s in (0:ℝ)..1,e s)<1/2) :
    (∀ t∈Icc (0:ℝ) 1,0<φ t ∧ φ t≤R ∧ 0≤p t) ∧
      ((∃ t∈Icc (0:ℝ) 1,0<e t) → 0<p 0) := by
  let A := ∫ s in (0:ℝ)..1,e s
  have hA : 0≤A := intervalIntegral.integral_nonneg zero_le_one
    (fun t ht=>he t ht)
  obtain ⟨m,hm,hmax⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) hcφ.abs
  let B := |φ m|
  have hB : 0≤B := abs_nonneg _
  have hBmax (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : |φ t|≤B := hmax ht
  have hAcut (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      (∫ s in t..1,e s)≤A := by
    apply intervalIntegral.integral_mono_interval ht.1 ht.2 le_rfl
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact he s (Ioc_subset_Icc_self hs)
    · exact hce.intervalIntegrable_of_Icc zero_le_one
  have hspeed (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : |p t|≤B*A := by
    have hi : IntervalIntegrable (fun s=>e s*φ s) volume t 1 :=
      ((hce.mul hcφ).mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
    have hj : IntervalIntegrable (fun s=>B*e s) volume t 1 :=
      ((hce.const_mul B).mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
    rw [tail_speed_integral hcφ hce hp hp1 ht]
    refine (intervalIntegral.abs_integral_le_integral_abs ht.2).trans ?_
    calc
      _ ≤ ∫ s in t..1,B*e s := intervalIntegral.integral_mono_on ht.2 hi.abs hj (fun s hs=>by
        have hs' := Icc_subset_Icc_left ht.1 hs
        rw [abs_mul,abs_of_nonneg (he s hs'),mul_comm B]
        exact mul_le_mul_of_nonneg_left (hBmax s hs') (he s hs'))
      _ = B*(∫ s in t..1,e s) := intervalIntegral.integral_const_mul _ e
      _ ≤ _ := mul_le_mul_of_nonneg_left (hAcut t ht) hB
  have hdiff (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : |φ t-R|≤B*A := by
    have hi : IntervalIntegrable p volume t 1 :=
      (hcp.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs=>hφ s (by rw [uIcc_of_le ht.2] at hs; exact Icc_subset_Icc_left ht.1 hs)) hi
    rw [hφ1] at h
    have h' := intervalIntegral.norm_integral_le_of_norm_le_const (a:=t) (b:=1)
      (f:=p) (C:=B*A) (fun s hs=>by
        have hs' := uIoc_subset_uIcc hs
        rw [uIcc_of_le ht.2] at hs'
        rw [Real.norm_eq_abs]
        exact hspeed s (Icc_subset_Icc_left ht.1 hs'))
    rw [h,Real.norm_eq_abs,abs_sub_comm R,abs_of_nonneg (sub_nonneg.mpr ht.2)] at h'
    exact h'.trans (by nlinarith [mul_nonneg hB hA,ht.1])
  have hBineq : B≤R+B*A := by
    calc
      B = |φ m| := rfl
      _ = |(φ m-R)+R| := by ring_nf
      _ ≤ |φ m-R|+|R| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_pos hR]; linarith [hdiff m hm]
  have hBs : B*A<R := by
    have hpos : 0<B := by
      have hb := hBmax 1 (by norm_num)
      rw [hφ1,abs_of_pos hR] at hb
      linarith
    have hlt : 2*(B*A)<B := by nlinarith [mul_lt_mul_of_pos_left hsmall hpos]
    linarith
  have hφpos (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0<φ t := by
    have h := (abs_le.mp (hdiff t ht)).1
    linarith
  have hpnonneg (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0≤p t := by
    rw [tail_speed_integral hcφ hce hp hp1 ht]
    exact intervalIntegral.integral_nonneg ht.2 (fun s hs=>by
      have hs' := Icc_subset_Icc_left ht.1 hs
      exact mul_nonneg (he s hs') (hφpos s hs').le)
  constructor
  · intro t ht
    refine ⟨hφpos t ht,?_,hpnonneg t ht⟩
    have hi : IntervalIntegrable p volume t 1 :=
      (hcp.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs=>hφ s (by rw [uIcc_of_le ht.2] at hs; exact Icc_subset_Icc_left ht.1 hs)) hi
    have h' := intervalIntegral.integral_nonneg (μ:=volume) ht.2
      (fun s hs=>hpnonneg s (Icc_subset_Icc_left ht.1 hs))
    rw [h,hφ1] at h'
    linarith
  · rintro ⟨t,ht,hEt⟩
    rw [tail_speed_integral hcφ hce hp hp1 (by norm_num : (0:ℝ)∈Icc 0 1)]
    apply intervalIntegral.integral_pos zero_lt_one (hce.mul hcφ)
    · intro s hs
      exact mul_nonneg (he s (Ioc_subset_Icc_self hs)) (hφpos s (Ioc_subset_Icc_self hs)).le
    · exact ⟨t,ht,mul_pos hEt (hφpos t ht)⟩

end TruthMines.SubextremalKerrHorizonGluing.Optics
