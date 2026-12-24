module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.AnalyticBounds
import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Growth

/-!
# The two-contour identity for powers of the actual completed Dirichlet L-function

The native functional equation and polynomial growth of the native L-function
give a Gaussian-decaying entire integrand. The shifted line on the left is
reflected to the right, producing the dual character and its root number.
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic.DirichletAFE

open Complex DirichletCharacter MeasureTheory
open scoped Classical

variable {q:ℕ} [NeZero q]

private theorem LFunction_bound_right (χ:DirichletCharacter ℂ q) {z:ℂ}
    (hz:1/2≤z.re) (hz':z.re≤2) (ht:1≤|z.im|) :
    ‖LFunction χ z‖≤(9*(4*(q:ℝ)+2))*(1+|z.im|)^2 := by
  let A:ℝ:=4*q+2
  have hA:1≤A := by dsimp [A]; linarith [Nat.cast_nonneg (α:=ℝ) q]
  have hB:2*(q:ℝ)+1≤A*z.re := by
    dsimp [A]
    nlinarith [Nat.cast_nonneg (α:=ℝ) q,mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (sub_nonneg.mpr hz)]
  have h := norm_poleFreeLFunction_le_of_re χ (by linarith : 0<z.re) hA hB
  have hp : ‖LFunction χ z‖≤‖poleFreeLFunction χ z‖ := by
    by_cases hc:χ=1
    · have hn : z≠1 := by intro he; norm_num [he] at ht
      have he : poleFreeLFunction χ z=(z-1)*LFunction χ z := by
        rw [poleFreeLFunction,ite_eq_left hc,LFunctionTrivChar₁,Function.update_of_ne hn,
          LFunctionTrivChar,← hc]
      rw [he,norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _)
        (ht.trans (by simpa using abs_im_le_norm (z-1)))
    · rw [poleFreeLFunction,ite_eq_right hc]
  have hn : ‖z‖+1≤3*(1+|z.im|) := by
    have hcoord:=Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg (by linarith : 0≤z.re)] at hcoord
    linarith [abs_nonneg z.im]
  calc _ ≤ A*(‖z‖+1)^2 := hp.trans h
    _ ≤ A*(3*(1+|z.im|))^2 := by gcongr
    _ = _ := by unfold A; ring

private theorem normalizedCompletion_bound_right (χ:DirichletCharacter ℂ q) :
    ∃ D B:ℝ,0<D ∧ 0<B ∧ ∀ z:ℂ,1/2≤z.re→z.re≤2→1≤|z.im|→
      ‖normalizedCompletion χ z‖≤D*Real.exp (B*|z.im|)*(1+|z.im|)^2 := by
  obtain ⟨A,B,hA,hB,hg⟩:=gammaFactor_ratio (a:=1/2) (b:=2) (by norm_num) (by norm_num)
  let D:ℝ:=(q:ℝ)*A*‖gammaFactor χ 1‖*(9*(4*(q:ℝ)+2))
  have hγ : 0<‖gammaFactor χ 1‖ := norm_pos_iff.mpr (gammaFactor_ne_of_re_pos χ (by simp))
  have hq0 : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  refine ⟨D,B,by dsimp [D]; positivity,hB,?_⟩
  intro z hz hz' ht
  have hh := hg χ 1 z (by norm_num) (by norm_num) hz hz'
  simp only [one_im,sub_zero,abs_zero,add_zero,Real.one_rpow,norm_div,mul_one] at hh
  have hΓ := (div_le_iff₀ hγ).mp hh
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hqp : (q:ℝ)^(z.re/2)≤q := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq (by linarith : z.re/2≤1)
  rw [normalizedCompletion_eq χ (by linarith),archFactor,norm_mul,norm_mul,
    norm_natCast_cpow_of_pos (NeZero.pos q),div_ofNat_re]
  calc _ ≤ ((q:ℝ)*(A*Real.exp (B*|z.im|)*‖gammaFactor χ 1‖))*
      ((9*(4*(q:ℝ)+2))*(1+|z.im|)^2) :=
      mul_le_mul (mul_le_mul hqp hΓ (norm_nonneg _) (by positivity))
        (LFunction_bound_right χ hz hz' ht) (norm_nonneg _) (by positivity)
    _ = _ := by unfold D; ring

private theorem normalizedCompletion_bound {χ:DirichletCharacter ℂ q} (hχ:χ.IsPrimitive) :
    ∃ D B:ℝ,0<D ∧ 0<B ∧ ∀ z:ℂ,-1≤z.re→z.re≤2→1≤|z.im|→
      ‖normalizedCompletion χ z‖≤D*Real.exp (B*|z.im|)*(1+|z.im|)^2 := by
  obtain ⟨D₁,B₁,hd₁,hb₁,h₁⟩:=normalizedCompletion_bound_right χ
  obtain ⟨D₂,B₂,hd₂,hb₂,h₂⟩:=normalizedCompletion_bound_right χ⁻¹
  refine ⟨D₁+D₂,B₁+B₂,by positivity,by positivity,?_⟩
  intro z ha hb ht
  by_cases hr : 1/2≤z.re
  · exact (h₁ z hr hb ht).trans (by gcongr <;> linarith)
  · rw [normalizedCompletion_fe hχ,norm_mul,norm_rootNumber χ hχ,one_mul]
    have h := h₂ (1-z) (by simp; linarith [lt_of_not_ge hr]) (by simp; linarith)
      (by simpa using ht)
    simp only [sub_im,one_im,zero_sub,abs_neg] at h
    exact h.trans (by gcongr <;> linarith)

/-- The pole-cancelled completed test product decays quadratically on the entire
closed strip between the two contours. -/
theorem completedKernel_decay {χ:DirichletCharacter ℂ q} (hχ:χ.IsPrimitive) {s:ℂ}
    (hs:0<s.re) (hs':s.re<1) (k:ℕ) :
    ∃ C:ℝ,0≤C ∧ ∀ w:ℂ,-1≤w.re→w.re≤1→
      ‖completedKernel χ s k w‖≤C/(1+|w.im|)^2 := by
  obtain ⟨D,B,hD,hB,hg⟩:=normalizedCompletion_bound hχ
  obtain ⟨E,hE,he⟩:=gaussian_polynomial_decay ((k:ℝ)*B) (6*k)
  let δ:ℝ:=min s.re (1-s.re)
  let T:ℝ:=1+|s.im|
  let P:ℝ:=1+4/δ^2
  let K:ℝ:=Real.exp 1*P^(2*k)*(D*Real.exp (B*|s.im|)*T^2)^k
  have hδ:0<δ := lt_min hs (by linarith)
  have hK:0≤K := by dsimp [K,P]; positivity
  have h0:s≠0 := by intro hz; simp [hz] at hs
  have h1:s≠1 := by intro hz; simp [hz] at hs'
  apply strip_decay_of_tail (C:=K*E) (T:=T) (by positivity)
    (differentiable_completedKernel χ s k).continuous.continuousOn
  intro w hwa hwb ht
  have ht' : 1≤|(s+w).im| := by
    -- Use the triangle inequality in the form |w| ≤ |s+w|+|s|.
    have hh : |w.im|≤|s.im+w.im|+|s.im| := by
      simpa [show s.im+w.im+ -s.im=w.im by ring] using abs_add_le (s.im+w.im) (-s.im)
    dsimp [T] at ht
    simp only [add_im]
    linarith
  have hz0 : s+w≠0 := by intro hz; norm_num [hz] at ht'
  have hz1 : s+w≠1 := by intro hz; norm_num [hz] at ht'
  have hg' := hg (s+w) (by simp; linarith) (by simp; linarith) ht'
  have hIm : |(s+w).im|≤|s.im|+|w.im| := by simpa using abs_add_le s.im w.im
  have hheight : 1+|(s+w).im|≤T*(1+|w.im|) := by
    calc 1+|(s+w).im| ≤ 1+(|s.im|+|w.im|) := by gcongr
      _ ≤ T*(1+|w.im|) := by dsimp [T]; nlinarith [mul_nonneg (abs_nonneg s.im) (abs_nonneg w.im)]
  have hΓ : ‖normalizedCompletion χ (s+w)‖≤
      (D*Real.exp (B*|s.im|)*T^2)*Real.exp (B*|w.im|)*(1+|w.im|)^2 := by
    calc _ ≤ D*Real.exp (B*|(s+w).im|)*(1+|(s+w).im|)^2 := hg'
      _ ≤ D*Real.exp (B*(|s.im|+|w.im|))*(T*(1+|w.im|))^2 := by gcongr
      _ = _ := by rw [mul_add,Real.exp_add]; ring
  have htest := norm_testKernel_le (δ:=δ) (R:=1) hδ (by norm_num) k (min_le_left _ _)
    (by dsimp [δ]; linarith [min_le_right s.re (1-s.re)]) (abs_le.mpr ⟨hwa,hwb⟩)
  norm_num at htest
  change ‖testKernel s k w‖≤Real.exp (1-w.im^2)*P^(2*k)*(1+|w.im|)^(4*k) at htest
  rw [completedKernel_eq χ k h0 h1 hz0 hz1,norm_mul,norm_pow]
  calc _ ≤ (Real.exp (1-w.im^2)*P^(2*k)*(1+|w.im|)^(4*k))*
        (((D*Real.exp (B*|s.im|)*T^2)*Real.exp (B*|w.im|)*(1+|w.im|)^2)^k) := by
        gcongr
    _ = K*(Real.exp (-w.im^2+(k:ℝ)*B*|w.im|)*(1+|w.im|)^(6*k)) := by
      unfold K
      rw [mul_pow,mul_pow,← pow_mul,← Real.exp_nat_mul,
        show 6*k=4*k+2*k by omega,pow_add,
        show -w.im^2+(k:ℝ)*B*|w.im|= -w.im^2+(k:ℝ)*(B*|w.im|) by ring,
        Real.exp_add (-w.im^2) _,show 1-w.im^2=1+(-w.im^2) by ring,Real.exp_add 1 _]
      ring
    _ ≤ K*(E/(1+|w.im|)^2) := mul_le_mul_of_nonneg_left (he _) hK
    _ = _ := by ring

/-- The exact two-contour identity for native primitive Dirichlet L-functions.
The test function treats the conductor-one case without additional residues. -/
theorem completed_two_contour {χ:DirichletCharacter ℂ q} (hχ:χ.IsPrimitive) {s:ℂ}
    (hs:0<s.re) (hs':s.re<1) (k:ℕ) :
    (normalizedCompletion χ s)^k =
      verticalIntegral (fun w=>testKernel s k w*(normalizedCompletion χ (s+w))^k/w) 1+
      (rootNumber χ)^k*verticalIntegral
        (fun w=>testKernel (1-s) k w*(normalizedCompletion χ⁻¹ (1-s+w))^k/w) 1 := by
  obtain ⟨C,hC,hdec⟩:=completedKernel_decay hχ hs hs' k
  obtain ⟨_,_,hshift⟩:=vertical_shift_single_pole (F:=completedKernel χ s k)
    (a:=-1) (b:=1) (by norm_num) (by norm_num) (by norm_num) hC
    (differentiable_completedKernel χ s k).differentiableOn hdec
  have h0:s≠0 := by intro hz; simp [hz] at hs
  have h1:s≠1 := by intro hz; simp [hz] at hs'
  have hzero : completedKernel χ s k 0=(normalizedCompletion χ s)^k := by
    rw [completedKernel_eq χ k h0 h1 (by simpa using h0) (by simpa using h1),testKernel_zero,
      one_mul,add_zero]
  have hr (t:ℝ) : completedKernel χ s k (verticalPoint 1 t)=
      testKernel s k (verticalPoint 1 t)*(normalizedCompletion χ (s+verticalPoint 1 t))^k := by
    apply completedKernel_eq χ k h0 h1
    · intro hz
      have h:=congrArg Complex.re hz
      simp [verticalPoint_re] at h
      linarith
    · intro hz
      have h:=congrArg Complex.re hz
      simp [verticalPoint_re] at h
      linarith
  have hl (t:ℝ) : completedKernel χ s k (verticalPoint (-1) (-t))/verticalPoint (-1) (-t)=
      -((rootNumber χ)^k*
        (testKernel (1-s) k (verticalPoint 1 t)*(normalizedCompletion χ⁻¹ (1-s+verticalPoint 1 t))^k/
          verticalPoint 1 t)) := by
    have hw : verticalPoint (-1) (-t)= -verticalPoint 1 t := by unfold verticalPoint; push_cast; ring
    rw [hw,completedKernel_eq χ k h0 h1,normalizedCompletion_fe hχ,testKernel_neg,
      ← testKernel_one_sub s k,mul_pow,div_neg]
    · rw [show 1-(s+-verticalPoint 1 t)=1-s+verticalPoint 1 t by ring]
      ring
    · intro hz
      have h:=congrArg Complex.re hz
      simp [verticalPoint_re] at h
      linarith
    · intro hz
      have h:=congrArg Complex.re hz
      simp [verticalPoint_re] at h
      linarith
  have hright :
      verticalIntegral (fun w=>completedKernel χ s k w/w) 1=
        verticalIntegral (fun w=>testKernel s k w*(normalizedCompletion χ (s+w))^k/w) 1 := by
    unfold verticalIntegral
    simp_rw [hr]
  have hleft :
      verticalIntegral (fun w=>completedKernel χ s k w/w) (-1)=
        -((rootNumber χ)^k*verticalIntegral
          (fun w=>testKernel (1-s) k w*(normalizedCompletion χ⁻¹ (1-s+w))^k/w) 1) := by
    unfold verticalIntegral
    have he : (∫ t:ℝ,completedKernel χ s k (verticalPoint (-1) (-t))/verticalPoint (-1) (-t))=
        ∫ t:ℝ,completedKernel χ s k (verticalPoint (-1) t)/verticalPoint (-1) t := by
      simpa using Measure.integral_comp_mul_left
        (fun t:ℝ=>completedKernel χ s k (verticalPoint (-1) t)/verticalPoint (-1) t) (-1)
    rw [← he]
    simp_rw [hl,integral_neg,integral_const_mul]
    ring
  rw [hleft,hright,hzero] at hshift
  linear_combination -hshift

end TruthMines.Core.NumberTheory.Analytic.DirichletAFE
