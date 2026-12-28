-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.MultiResidueContour4
public import TruthMines.Results.GL4BeyondEndoscopy.ZeroModeContourGrowth4

/-! # Exact finite indentation residue at a real simple pole -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Complex
open scoped Classical Interval Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

def rectFlux4 (F : ℂ→ℂ) (x y T : ℝ) : ℂ :=
  ((∫ t : ℝ in (-T)..T,F (vertical4 y t))-(∫ t : ℝ in (-T)..T,F (vertical4 x t))) -
    I⁻¹*((∫ u : ℝ in x..y,F (vertical4 u T))-(∫ u : ℝ in x..y,F (vertical4 u (-T))))

private theorem rectangle_verticalIdentity4 (F : ℂ→ℂ) (x y a b : ℝ) (hxy : x≤y) (hab : a≤b)
    (hF : DifferentiableOn ℂ F (Icc x y ×ℂ Icc a b)) :
    (∫ t : ℝ in a..b,F (vertical4 y t))-(∫ t : ℝ in a..b,F (vertical4 x t))=
      I⁻¹*((∫ u : ℝ in x..y,F (vertical4 u b))-(∫ u : ℝ in x..y,F (vertical4 u a))) := by
  let z₀ := vertical4 x a
  let z₁ := vertical4 y b
  have hz₀r : z₀.re=x := by simp [z₀,vertical4]
  have hz₀i : z₀.im=a := by simp [z₀,vertical4]
  have hz₁r : z₁.re=y := by simp [z₁,vertical4]
  have hz₁i : z₁.im=b := by simp [z₁,vertical4]
  have hD : DifferentiableOn ℂ F (uIcc z₀.re z₁.re ×ℂ uIcc z₀.im z₁.im) := by
    simpa [hz₀r,hz₀i,hz₁r,hz₁i,uIcc_of_le hxy,uIcc_of_le hab] using hF
  have hC := integral_boundary_rect_eq_zero_of_differentiableOn F z₀ z₁ hD
  rw [hz₀r,hz₀i,hz₁r,hz₁i] at hC
  simp only [vertical4,smul_eq_mul,one_mul,neg_one_mul,mul_comm I] at hC ⊢
  have hlin : I*((∫ t : ℝ in a..b,F ((y:ℂ)+(t:ℂ)*I))-
      (∫ t : ℝ in a..b,F ((x:ℂ)+(t:ℂ)*I)))=
      (∫ u : ℝ in x..y,F ((u:ℂ)+(b:ℂ)*I))-
      ∫ u : ℝ in x..y,F ((u:ℂ)+(a:ℂ)*I) := by linear_combination hC
  rw [←hlin,inv_mul_cancel_left₀ I_ne_zero]

theorem rectFlux4_eq_zero (F : ℂ→ℂ) (x y T : ℝ) (hxy : x≤y) (hT : 0≤T)
    (hF : DifferentiableOn ℂ F (Icc x y ×ℂ Icc (-T) T)) :
    rectFlux4 F x y T=0 := by
  unfold rectFlux4
  rw [rectangle_verticalIdentity4 F x y (-T) T hxy (by linarith) hF,sub_self]

private theorem gaussianMellin_differentiableAt4 (z : ℂ) (hz : z≠0) :
    DifferentiableAt ℂ gaussianMellinTilde z := by
  unfold gaussianMellinTilde
  exact (differentiableAt_id.pow 2 |>.cexp).div differentiableAt_id hz

/-- The Gaussian pole has the same finite oriented rectangle integral for
every positive height, by the ordinary Cauchy identity in the two tails. -/
theorem gaussianRectFlux4_constant (x y T S : ℝ) (hx : x<0) (hy : 0<y) (hT : 0<T) (hTS : T≤S) :
    rectFlux4 gaussianMellinTilde x y T=rectFlux4 gaussianMellinTilde x y S := by
  have hxy : x≤y := by linarith
  have hTop : DifferentiableOn ℂ gaussianMellinTilde (Icc x y ×ℂ Icc T S) := by
    intro z hz
    apply (gaussianMellin_differentiableAt4 z fun h=>?_).differentiableWithinAt
    have ht := hz.2.1
    rw [h,Complex.zero_im] at ht
    linarith
  have hBot : DifferentiableOn ℂ gaussianMellinTilde (Icc x y ×ℂ Icc (-S) (-T)) := by
    intro z hz
    apply (gaussianMellin_differentiableAt4 z fun h=>?_).differentiableWithinAt
    have ht := hz.2.2
    rw [h,Complex.zero_im] at ht
    linarith
  have hA := rectangle_verticalIdentity4 _ _ _ _ _ hxy hTS hTop
  have hB := rectangle_verticalIdentity4 _ _ _ _ _ hxy (by linarith : -S≤-T) hBot
  have hI (v : ℝ) (hv : v≠0) (a b : ℝ) :
      IntervalIntegrable (fun t : ℝ=>gaussianMellinTilde (vertical4 v t)) volume a b :=
    (integrable_gaussianMellin_vertical4 v hv).intervalIntegrable
  have hSplit (v : ℝ) (hv : v≠0) :
      (∫ t : ℝ in (-S)..S,gaussianMellinTilde (vertical4 v t))=
       (∫ t : ℝ in (-S)..(-T),gaussianMellinTilde (vertical4 v t))+
       (∫ t : ℝ in (-T)..T,gaussianMellinTilde (vertical4 v t))+
       (∫ t : ℝ in T..S,gaussianMellinTilde (vertical4 v t)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hI v hv _ _) (hI v hv _ _),
      intervalIntegral.integral_add_adjacent_intervals (hI v hv _ _) (hI v hv _ _)]
  unfold rectFlux4
  rw [hSplit x hx.ne,hSplit y hy.ne']
  linear_combination -hA-hB

private theorem gaussianHorizontalIntegral4_tendsto (x y : ℝ) (hx : x<0) (hy : 0<y) (sgn : ℝ) (hs : |sgn|=1) :
    Tendsto (fun n : ℕ=>∫ u : ℝ in x..y,gaussianMellinTilde (vertical4 u (sgn*horizontalHeight4 n))) atTop (𝓝 0) := by
  let B := Real.exp ((y-x)^2)
  have hPow := (tendsto_pow_atTop (by decide : (2:ℕ)≠0) : Tendsto (fun t : ℝ=>t^2) atTop atTop).comp horizontalHeight4_tendsto
  have hExp := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hPow)
  have hlim : Tendsto (fun n : ℕ=>B * |y-x| * Real.exp (-horizontalHeight4 n^2)) atTop (𝓝 0) := by
    simpa using hExp.const_mul (B * |y-x|)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Filter.Eventually.of_forall fun _=>norm_nonneg _) ?_ hlim
  filter_upwards [horizontalHeight4_tendsto.eventually (Ici_mem_atTop 1)] with n hn
  have ht : 1≤|sgn*horizontalHeight4 n| := by rw [abs_mul,hs,one_mul,abs_of_nonneg (horizontalHeight4_pos n).le]; exact hn
  have hsq : sgn^2=1 := by nlinarith [sq_abs sgn]
  have hbound (u : ℝ) (hu : u∈uIoc x y) :
      ‖gaussianMellinTilde (vertical4 u (sgn*horizontalHeight4 n))‖≤B*Real.exp (-horizontalHeight4 n^2) := by
    have h := gaussianMellin_verticalTail4 x y u (sgn*horizontalHeight4 n)
      (by simpa [uIcc_of_le (show x≤y by linarith)] using uIoc_subset_uIcc hu) ht
    rw [mul_pow,hsq,one_mul] at h
    unfold B
    rwa [show |x|+|y|=y-x by rw [abs_of_neg hx,abs_of_pos hy]; ring] at h
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans_eq (by ring)

/-- The exact finite rectangle flux is 2π, in vertical-real coordinates. -/
theorem gaussianRectFlux4 (x y T : ℝ) (hx : x<0) (hy : 0<y) (hT : 0<T) :
    ((2*Real.pi:ℝ):ℂ)⁻¹*rectFlux4 gaussianMellinTilde x y T=1 := by
  have hA := intervalIntegral_tendsto_integral (integrable_gaussianMellin_vertical4 y hy.ne')
    (tendsto_neg_atTop_atBot.comp horizontalHeight4_tendsto) horizontalHeight4_tendsto
  have hB := intervalIntegral_tendsto_integral (integrable_gaussianMellin_vertical4 x hx.ne)
    (tendsto_neg_atTop_atBot.comp horizontalHeight4_tendsto) horizontalHeight4_tendsto
  have hTop := gaussianHorizontalIntegral4_tendsto x y hx hy 1 (by norm_num)
  have hBot := gaussianHorizontalIntegral4_tendsto x y hx hy (-1) (by norm_num)
  simp only [one_mul,neg_one_mul] at hTop hBot
  have hLim : Tendsto (fun n : ℕ=>rectFlux4 gaussianMellinTilde x y (horizontalHeight4 n)) atTop
      (𝓝 ((∫ t : ℝ,gaussianMellinTilde (vertical4 y t))-(∫ t : ℝ,gaussianMellinTilde (vertical4 x t)))) := by
    simpa [rectFlux4] using (hA.sub hB).sub ((hTop.sub hBot).const_mul (I:ℂ)⁻¹)
  have hEq : (fun n : ℕ=>rectFlux4 gaussianMellinTilde x y (horizontalHeight4 n)) =ᶠ[atTop]
      fun _=>rectFlux4 gaussianMellinTilde x y T := by
    filter_upwards [horizontalHeight4_tendsto.eventually (Ici_mem_atTop T)] with n hn
    exact (gaussianRectFlux4_constant x y T (horizontalHeight4 n) hx hy hT hn).symm
  rw [tendsto_nhds_unique (hLim.congr' hEq) tendsto_const_nhds |> Eq.symm]
  rw [mul_sub,gaussianMellin_center4 y hy,show x= -(-x) by ring,gaussianMellin_center_neg4 (-x) (by linarith)]
  norm_num

end TruthMines.Results.GL4BeyondEndoscopy
