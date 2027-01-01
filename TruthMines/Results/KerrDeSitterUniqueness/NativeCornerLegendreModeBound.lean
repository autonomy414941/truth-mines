/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerLegendreModes
public import TruthMines.Results.KerrDeSitterUniqueness.NativeStripPoincare
import all TruthMines.Results.KerrDeSitterUniqueness.NativeStripPoincare
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRectangleReferenceSqBound
import Mathlib.Tactic

/-! # Uniform actual angular mode bounds from strip moments

Positive-index weighted Legendre profiles annihilate the additive
reference level. Actual Cauchy–Schwarz and Fubini on the unit strip
control the quadratic coefficient and time-derivative moments, after
which one-dimensional FTC controls the value at the left endpoint.
No smoothness or moments of a weak solution are inferred.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.NativeStrip
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem mode_sq_integral_le (j : ℕ) {B s : ℝ} (_hB : 0≤B)
    (hW : ∀θ∈Icc (0:ℝ) (Real.pi/2),|Real.sin (2*θ)*cornerLegendreProfile j θ|≤B)
    (u : OrbitPlane→ℝ) (hu : ContDiff ℝ ∞ u) :
    (∫t in Icc s (s+1), (cornerLegendreMode u j t)^2)≤
      (B^2*(Real.pi/2))*(∫p in rect s (s+1) (Real.pi/2), (u p)^2) := by
  let W := fun θ:ℝ=>Real.sin (2*θ)*cornerLegendreProfile j θ
  have hWc : Continuous W :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (cornerLegendreProfile_smooth j).continuous
  have hW' (θ:ℝ) (hθ:θ∈Icc 0 (Real.pi/2)) : (W θ)^2≤B^2 := by
    have H := pow_le_pow_left₀ (abs_nonneg (W θ)) (hW θ hθ) 2
    simpa only [sq_abs] using H
  let J (t:ℝ) := ∫θ in Icc 0 (Real.pi/2), (u (t,θ))^2
  have hu2 : Continuous (fun p:OrbitPlane=>(u p)^2) := hu.continuous.pow 2
  have hJ : Continuous J := continuous_parametric_integral_of_continuous hu2 isCompact_Icc
  have hmode : Continuous (cornerLegendreMode u j) := (cornerLegendreMode_smooth j hu).continuous
  have hlocal (t:ℝ) : (cornerLegendreMode u j t)^2≤(B^2*(Real.pi/2))*J t := by
    let f := fun θ:ℝ=>W θ*u (t,θ)
    have hf : Continuous f := hWc.mul (hu.continuous.comp (continuous_const.prodMk continuous_id))
    have hM : |cornerLegendreMode u j t|≤∫θ in Icc 0 (Real.pi/2), |f θ| := by
      rw [cornerLegendreMode_eq_integral_Icc]
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ:=volume.restrict (Icc (0:ℝ) (Real.pi/2))) f)
    have hMS := pow_le_pow_left₀ (abs_nonneg _) hM 2
    rw [sq_abs] at hMS
    have hCS := line_sq_le hf.abs (fun _=>abs_nonneg _) (a:=0) (b:=Real.pi/2) (by positivity)
    rw [sub_zero] at hCS
    simp_rw [sq_abs] at hCS
    have hprod : (∫θ in Icc 0 (Real.pi/2), (f θ)^2)≤B^2*J t := by
      have e : B^2*J t=∫θ in Icc 0 (Real.pi/2), B^2*(u (t,θ))^2 := by
        rw [integral_const_mul]
      rw [e]
      refine setIntegral_mono_on (intI (hf.pow 2) _ _)
        (intI (continuous_const.mul ((hu.continuous.comp
          (continuous_const.prodMk continuous_id)).pow 2)) _ _) measurableSet_Icc ?_
      intro θ hθ
      dsimp [f]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (hW' θ hθ) (sq_nonneg _)
    calc
      _≤(∫θ in Icc 0 (Real.pi/2), |f θ|)^2:=hMS
      _≤(Real.pi/2)*(∫θ in Icc 0 (Real.pi/2), (f θ)^2):=hCS
      _≤(Real.pi/2)*(B^2*J t):=mul_le_mul_of_nonneg_left hprod (by positivity)
      _=_:=by ring
  calc
    _≤∫t in Icc s (s+1),(B^2*(Real.pi/2))*J t:=
      setIntegral_mono_on (intI (hmode.pow 2) _ _) (intI (continuous_const.mul hJ) _ _)
        measurableSet_Icc (fun t _=>hlocal t)
    _=(B^2*(Real.pi/2))*(∫t in Icc s (s+1),J t):=integral_const_mul _ _
    _=_:=by rw [fubiniR hu2]

private theorem mode_sub_reference (j : ℕ) (hj : 0<j)
    (h : OrbitPlane→ℝ) (hh : Continuous h) (m : ℝ) :
    cornerLegendreMode (fun p=>h p-m) j=cornerLegendreMode h j := by
  funext t
  let W := fun θ:ℝ=>Real.sin (2*θ)*cornerLegendreProfile j θ
  have hW : Continuous W :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (cornerLegendreProfile_smooth j).continuous
  rw [cornerLegendreMode_eq_integral_Icc,cornerLegendreMode_eq_integral_Icc]
  change (∫θ in Icc 0 (Real.pi/2), W θ*(h (t,θ)-m))=
    ∫θ in Icc 0 (Real.pi/2), W θ*h (t,θ)
  have e : (fun θ=>W θ*(h (t,θ)-m))=fun θ=>W θ*h (t,θ)-m*W θ:=by
    funext θ;ring
  have hFi : IntegrableOn (fun θ=>W θ*h (t,θ)) (Icc 0 (Real.pi/2)) volume :=
    intI (hW.mul (hh.comp (continuous_const.prodMk continuous_id))) _ _
  have hMi : IntegrableOn (fun θ=>m*W θ) (Icc 0 (Real.pi/2)) volume :=
    intI (continuous_const.mul hW) _ _
  rw [e,integral_sub hFi hMi,integral_const_mul]
  have hzero : (∫θ in Icc 0 (Real.pi/2),W θ)=0:=
    cornerLegendre_profile_weighted_mean_Icc_zero j hj
  rw [hzero,mul_zero,sub_zero]

/-- Smooth fields with uniformly controlled true mean-subtracted
quadratic moments and time-derivative moments on every unit rectangle
have bounded actual positive-index weighted Legendre modes. -/
theorem cornerLegendreMode_uniform_bound (j : ℕ) (hj : 0<j) {N : ℝ} (hN : 0≤N) :
    ∃ C≥0, ∀ h : OrbitPlane→ℝ, ContDiff ℝ ∞ h →
      (∀s:ℝ, ∃m:ℝ, (∫p in rect s (s+1) (Real.pi/2),
        (h p-m)^2+(orbD 0 h p)^2)≤N) →
      ∀s:ℝ, |cornerLegendreMode h j s|≤C := by
  let W := fun θ:ℝ=>Real.sin (2*θ)*cornerLegendreProfile j θ
  have hW : Continuous W :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (cornerLegendreProfile_smooth j).continuous
  obtain ⟨B0,hB0⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) (Real.pi/2))).exists_bound_of_continuousOn hW.continuousOn
  let B := max 0 B0
  have hB : 0≤B := le_max_left _ _
  have hB' (θ:ℝ) (hθ:θ∈Icc 0 (Real.pi/2)) :
      |Real.sin (2*θ)*cornerLegendreProfile j θ|≤B := by
    have H := (hB0 θ hθ).trans (le_max_right 0 B0)
    simpa only [Real.norm_eq_abs,W] using H
  let K := B^2*(Real.pi/2)*N
  have hK : 0≤K := mul_nonneg (by positivity) hN
  refine ⟨2*Real.sqrt K,by positivity,?_⟩
  intro h hs hmom s
  obtain ⟨m,hm⟩ := hmom s
  let u := fun p:OrbitPlane=>h p-m
  let a := cornerLegendreMode h j
  have hu : ContDiff ℝ ∞ u := hs.sub contDiff_const
  have hdt : ContDiff ℝ ∞ (orbD 0 h) := orbD_smooth hs 0
  have huc : Continuous (fun p:OrbitPlane=>(u p)^2) := hu.continuous.pow 2
  have hdc : Continuous (fun p:OrbitPlane=>(orbD 0 h p)^2) := hdt.continuous.pow 2
  change (∫p in rect s (s+1) (Real.pi/2),(u p)^2+(orbD 0 h p)^2)≤N at hm
  rw [integral_add (intR huc _ _ _) (intR hdc _ _ _)] at hm
  have hU : (∫p in rect s (s+1) (Real.pi/2),(u p)^2)≤N :=
    (le_add_of_nonneg_right (integral_nonneg fun _=>sq_nonneg _)).trans hm
  have hD : (∫p in rect s (s+1) (Real.pi/2),(orbD 0 h p)^2)≤N :=
    (le_add_of_nonneg_left (integral_nonneg fun _=>sq_nonneg _)).trans hm
  have hA : (∫t in Icc s (s+1),(a t)^2)≤K := by
    have H := mode_sq_integral_le j hB hB' u hu (s:=s)
    have e : cornerLegendreMode u j=a := mode_sub_reference j hj h hs.continuous m
    rw [e] at H
    exact H.trans (mul_le_mul_of_nonneg_left hU (by positivity))
  have hder : deriv a=cornerLegendreMode (orbD 0 h) j :=
    funext fun t=>(cornerLegendreMode_two_derivatives j hs t).1
  have hA' : (∫t in Icc s (s+1),(deriv a t)^2)≤K := by
    rw [hder]
    exact (mode_sq_integral_le j hB hB' (orbD 0 h) hdt (s:=s)).trans
      (mul_le_mul_of_nonneg_left hD (by positivity))
  have ha : ContDiff ℝ ∞ a := cornerLegendreMode_smooth j hs
  have had : Continuous (deriv a) := ((contDiff_infty_iff_deriv.mp ha).2).continuous
  have hl1 {f:ℝ→ℝ} (hf:Continuous f)
      (hfK:(∫t in Icc s (s+1),(f t)^2)≤K) :
      (∫t in Icc s (s+1),|f t|)≤Real.sqrt K := by
    have H := line_sq_le hf.abs (fun _=>abs_nonneg _) (a:=s) (b:=s+1) (by linarith)
    rw [show s+1-s=1 by ring,one_mul] at H
    simp_rw [sq_abs] at H
    exact (Real.le_sqrt (integral_nonneg fun _=>abs_nonneg _) hK).2 (H.trans hfK)
  let V := ∫t in Icc s (s+1),|deriv a t|
  have hleft : s∈Icc s (s+1) := ⟨le_rfl,by linarith⟩
  have hpoint (t:ℝ) (ht:t∈Icc s (s+1)) : |a s|≤|a t|+V := by
    have H : |a s-a t|≤V :=
      line_oscillation had (fun x=>(ha.differentiable (by simp) x).hasDerivAt) hleft ht
    have E := abs_add_le (a s-a t) (a t)
    rw [sub_add_cancel] at E
    linarith
  have hi1 : IntegrableOn (fun t:ℝ=>|a t|) (Icc s (s+1)) volume :=
    intI ha.continuous.abs _ _
  have hi2 : IntegrableOn (fun _ :ℝ=>V) (Icc s (s+1)) volume :=
    intI continuous_const _ _
  have H := setIntegral_mono_on (intI (f:=fun _=>|a s|) continuous_const s (s+1))
    (hi1.add hi2) measurableSet_Icc hpoint
  change (∫t in Icc s (s+1),|a s|)≤∫t in Icc s (s+1),|a t|+V at H
  rw [integral_add hi1 hi2,constI (by linarith : s≤s+1),constI (by linarith : s≤s+1),
    show s+1-s=1 by ring,one_mul,one_mul] at H
  have HV : V≤Real.sqrt K := hl1 had hA'
  change |a s|≤_
  linarith [hl1 ha.continuous hA]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
