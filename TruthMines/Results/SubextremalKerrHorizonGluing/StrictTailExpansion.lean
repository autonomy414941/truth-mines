module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ParametricAlgebraicLapse
public import TruthMines.Results.SubextremalKerrHorizonGluing.BackwardOptics

/-!
# Strict expansion from a nonzero shear on the future optical tail

For a positive definite determinant-normalized angular metric,
the shear norm is strictly positive exactly when its derivative
is nonzero. The true non-affine Raychaudhuri equation gives
the same strict expanding entrance as the affine one after
division of the area speed by the squared lapse.
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

open TruthMines.BlackHoleUniqueness

theorem tracefree_shear_square {l m n u v w : ℝ} (hl : 0<l)
    (hd : 0<l*n-m^2) (ht : n*u+l*w-2*m*v=0) :
    ((n*u-m*v)/(l*n-m^2))^2+
      2*((n*v-m*w)/(l*n-m^2))*((-m*u+l*v)/(l*n-m^2))+
      ((-m*v+l*w)/(l*n-m^2))^2=
      2*((l*v-m*u)^2+(l*n-m^2)*u^2)/(l^2*(l*n-m^2)) := by
  let d := l*n-m^2
  have hd' : d≠0 := hd.ne'
  change ((n*u-m*v)/d)^2+2*((n*v-m*w)/d)*((-m*u+l*v)/d)+
    ((-m*v+l*w)/d)^2=2*((l*v-m*u)^2+d*u^2)/(l^2*d)
  field_simp [hl.ne',hd']
  dsimp [d]
  linear_combination (l^2*(n*u+l*w-2*m*v)-2*(l*n-m^2)*l*u)*ht

theorem tracefree_shear_nonneg {l m n : Vec4→ℝ} {z : Vec4} (hl : 0<l z)
    (hd : 0<l z*n z-(m z)^2)
    (ht : n z*pderiv4 1 l z+l z*pderiv4 1 n z-2*m z*pderiv4 1 m z=0) :
    0≤sphereMetricVShearSq4 l m n z := by
  unfold sphereMetricVShearSq4
  rw [tracefree_shear_square hl hd ht]
  positivity

theorem tracefree_shear_pos {l m n : Vec4→ℝ} {z : Vec4} (hl : 0<l z)
    (hd : 0<l z*n z-(m z)^2)
    (ht : n z*pderiv4 1 l z+l z*pderiv4 1 n z-2*m z*pderiv4 1 m z=0)
    (hv : pderiv4 1 l z≠0 ∨ pderiv4 1 m z≠0 ∨ pderiv4 1 n z≠0) :
    0<sphereMetricVShearSq4 l m n z := by
  unfold sphereMetricVShearSq4
  rw [tracefree_shear_square hl hd ht]
  apply div_pos _ (mul_pos (sq_pos_of_pos hl) hd)
  apply mul_pos (by norm_num : (0:ℝ)<2)
  by_cases hu : pderiv4 1 l z=0
  · have hm : pderiv4 1 m z≠0 := by
      intro hm
      rw [hu,hm] at ht
      have he : pderiv4 1 n z=0 := by
        apply (mul_eq_zero.mp (show l z*pderiv4 1 n z=0 by linarith)).resolve_left hl.ne'
      exact hv.elim (fun h=>h hu) (fun h=>h.elim (fun h=>h hm) (fun h=>h he))
    rw [hu]
    simp [mul_ne_zero hl.ne' hm, sq_pos_of_ne_zero (mul_ne_zero hl.ne' hm)]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hu))

theorem nonaffine_tail_speed {a b : ℝ} (hab : a<b)
    {φ p Ω dΩ e : ℝ→ℝ}
    (hφ : ContinuousOn φ (Icc a b)) (hΩ : ContinuousOn Ω (Icc a b))
    (he : ContinuousOn e (Icc a b))
    (hφp : ∀ t∈Icc a b,0<φ t) (hΩp : ∀ t∈Icc a b,0<Ω t)
    (hep : ∀ t∈Icc a b,0≤e t)
    (hΩd : ∀ t∈Icc a b,HasDerivAt Ω (dΩ t) t)
    (hpd : ∀ t∈Icc a b,HasDerivAt p (2*dΩ t/Ω t*p t-e t*φ t) t)
    (hpb : p b=0) :
    (∀ t∈Icc a b,p t/(Ω t)^2=∫ s in t..b,e s*φ s/(Ω s)^2) ∧
      (∀ t∈Icc a b,0≤p t) ∧
      (∀ t∈Icc a b, t<b → (∃ v∈Icc t b,0<e v)→0<p t) := by
  let H (t : ℝ) := e t*φ t/(Ω t)^2
  have hH : ContinuousOn H (Icc a b) :=
    (he.mul hφ).div (hΩ.pow 2) (fun t ht=>pow_ne_zero 2 (hΩp t ht).ne')
  have hHp (t : ℝ) (ht : t∈Icc a b) : 0≤H t := by
    exact div_nonneg (mul_nonneg (hep t ht) (hφp t ht).le) (sq_nonneg _)
  have hF (t : ℝ) (ht : t∈Icc a b) : HasDerivAt (fun w=>p w/(Ω w)^2) (-H t) t := by
    have ht' := (hpd t ht).div ((hΩd t ht).pow 2) (pow_ne_zero 2 (hΩp t ht).ne')
    apply ht'.congr_deriv
    unfold H
    simp only [Pi.pow_apply, Nat.cast_ofNat,show 2-1=1 by decide,pow_one]
    field_simp [(hΩp t ht).ne']
    ring
  have hInt (t : ℝ) (ht : t∈Icc a b) : p t/(Ω t)^2=∫ s in t..b,H s := by
    have hI : IntervalIntegrable H volume t b := (hH.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:= -(fun w=>p w/(Ω w)^2)) (f':=H)
      (fun w hw=>by
        rw [uIcc_of_le ht.2] at hw
        simpa only [neg_neg] using (hF w (Icc_subset_Icc_left ht.1 hw)).neg) hI
    simpa [hpb,Pi.neg_apply] using hh.symm
  refine ⟨hInt,?_,?_⟩
  · intro t ht
    have hnon := intervalIntegral.integral_nonneg (μ:=volume) ht.2
      (fun w hw=>hHp w (Icc_subset_Icc_left ht.1 hw))
    rw [← hInt t ht] at hnon
    simpa using (le_div_iff₀ (sq_pos_of_pos (hΩp t ht))).mp hnon
  · intro t ht htb ⟨v,hv,heV⟩
    have hpos := intervalIntegral.integral_pos htb (hH.mono (Icc_subset_Icc_left ht.1))
      (fun w hw=>hHp w (Icc_subset_Icc_left ht.1 (Ioc_subset_Icc_self hw)))
      ⟨v,hv,div_pos (mul_pos heV (hφp v (Icc_subset_Icc_left ht.1 hv))) (sq_pos_of_pos (hΩp v (Icc_subset_Icc_left ht.1 hv)))⟩
    rw [← hInt t ht] at hpos
    simpa using (lt_div_iff₀ (sq_pos_of_pos (hΩp t ht))).mp hpos

end TruthMines.SubextremalKerrHorizonGluing.Optics
