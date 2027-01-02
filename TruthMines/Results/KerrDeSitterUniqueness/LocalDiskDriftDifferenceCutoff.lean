/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskCommonGradientWeakLimit
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! # Cutoff energy for the actual local drift difference

For a bounded scalar difference h satisfying the stated drift
equation with nonnegative source, test by the true compact
function phi² h. Green's identity and Young's inequality
absorb half the gradient term. This is conditional on the
local equation and bound, not an assertion that the actual
geometric relative potential already satisfies a global bound.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Finset
open scoped Topology ContDiff BigOperators InnerProductSpace
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.HolderSpaces
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem grad_norm_sq (u : Plane→ℝ)(x:Plane):
    ‖planarGradient u x‖^2=∑ i:Fin 2,(partialDeriv i u x)^2:=by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  simp [planarGradient,Real.norm_eq_abs,sq_abs]

private theorem grad_inner (f h:Plane→ℝ)(x:Plane):
    ⟪planarGradient f x,planarGradient h x⟫_ℝ=
      ∑ i:Fin 2,partialDeriv i f x*partialDeriv i h x:=by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [planarGradient,mul_comm]

private theorem integrable_supported {K:Set Plane}(hK:IsCompact K){g:Plane→ℝ}
    (hg:IntegrableOn g K volume)(hzero:∀x∉K,g x=0):Integrable g volume:=by
  have he:K.indicator g=g:=by
    funext x
    by_cases hx:x∈K
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,hzero x hx]
  rw [←he]
  exact (integrable_indicator_iff hK.measurableSet).mpr hg

private theorem integral_supported_continuous {K:Set Plane}(hK:IsCompact K)
    {g:Plane→ℝ}(hg:ContinuousOn g K)(hzero:∀x∉K,g x=0):Integrable g volume:=
  integrable_supported hK (hg.integrableOn_compact hK) hzero

private theorem cutoff_partial_zero {U:Set Plane}{φ:Plane→ℝ}
    (_hφ:IsSmoothTestOn U φ){x:Plane}(hx:x∉tsupport φ)(i:Fin 2):
    partialDeriv i φ x=0:=by
  exact image_eq_zero_of_notMem_tsupport
    (fun hm=>hx (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport φ i hm))

private theorem global_drift_difference_cutoff {B:ℝ}(hB:0≤B)
    (h f T φ:Plane→ℝ)(hh:ContDiff ℝ ∞ h)(hf:ContDiff ℝ ∞ f)
    (hφ:IsSmoothTestOn (univ:Set Plane) φ)
    (hT:IntegrableOn T (tsupport φ) volume)
    (hdata:∀z∈tsupport φ,|h z|≤B∧0≤T z∧
      Laplacian.laplacian h z+⟪planarGradient f z,planarGradient h z⟫_ℝ= -4*T z):
    (∫ z,φ z^2*‖planarGradient h z‖^2)≤
      (2*(4*B^2+B^2+4*B+1))*
        ((∫ z,‖planarGradient φ z‖^2)+(∫ z,φ z^2*‖planarGradient f z‖^2)+(∫ z,φ z^2*T z)):=by
  let K:=tsupport φ
  have hK:IsCompact K:=hφ.2.1
  let ψ:=fun z=>φ z^2*h z
  have hψ:ContDiff ℝ ∞ ψ:=(hφ.1.pow 2).mul hh
  have hψc:HasCompactSupport ψ:=by
    unfold ψ
    simp only [pow_two]
    exact (hφ.2.1.mul_right (f':=φ)).mul_right
  have hψtest:IsSmoothTestOn (univ:Set Plane) ψ:=⟨hψ,hψc,subset_univ _⟩
  have hD(i:Fin 2)(z:Plane):
      partialDeriv i ψ z=2*φ z*partialDeriv i φ z*h z+φ z^2*partialDeriv i h z:=by
    unfold ψ
    simp only [pow_two]
    rw [partialDeriv_mul ((hφ.1.mul hφ.1).differentiable (by simp) z) (hh.differentiable (by simp) z),
      partialDeriv_mul (hφ.1.differentiable (by simp) z) (hφ.1.differentiable (by simp) z)]
    ring
  let E:=fun z=>φ z^2*‖planarGradient h z‖^2
  let Dφ:=fun z=>‖planarGradient φ z‖^2
  let Df:=fun z=>φ z^2*‖planarGradient f z‖^2
  let S:=fun z=>φ z^2*T z
  let G:=fun z=>(∑ i:Fin 2,partialDeriv i h z*partialDeriv i ψ z)+Laplacian.laplacian h z*ψ z
  have hψI(i:Fin 2):Integrable (fun z=>partialDeriv i h z*partialDeriv i ψ z) volume:=
    ((partialDeriv_smooth hh i).continuous.mul (partialDeriv_smooth hψ i).continuous).integrable_of_hasCompactSupport
      (hψtest.hasCompactSupport_partialDeriv i).mul_left
  have hLapI:Integrable (fun z=>Laplacian.laplacian h z*ψ z) volume:=
    ((laplacian_continuous hh).mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have hSumI:Integrable (fun z=>∑ i:Fin 2,partialDeriv i h z*partialDeriv i ψ z) volume:=
    integrable_finsetSum _ fun i _=>hψI i
  have hGI:Integrable G volume:=hSumI.add hLapI
  have hGzero:(∫ z,G z)=0:=by
    unfold G
    rw [integral_add hSumI hLapI,integral_finsetSum _ (fun i _=>hψI i),
      ←weakSchauder_integral_green_second (hh.of_le (by simp)) (hψ.of_le (by simp)) hψc,
      weakSchauder_integral_green_first (hh.of_le (by simp)) (hψ.of_le (by simp)) hψc]
    ring
  have hzero(x:Plane)(hx:x∉K):φ x=0:=image_eq_zero_of_notMem_tsupport hx
  have hE:Integrable E volume:=integral_supported_continuous hK
    (((hφ.1.continuous.pow 2).mul ((planarGradient_smooth hh).continuous.norm.pow 2)).continuousOn)
    fun x hx=>by simp [E,hzero x hx]
  have hDf:Integrable Df volume:=integral_supported_continuous hK
    (((hφ.1.continuous.pow 2).mul ((planarGradient_smooth hf).continuous.norm.pow 2)).continuousOn)
    fun x hx=>by simp [Df,hzero x hx]
  have hDφ:Integrable Dφ volume:=integral_supported_continuous hK
    (((planarGradient_smooth hφ.1).continuous.norm.pow 2).continuousOn)
    fun x hx=>by
      unfold Dφ
      rw [grad_norm_sq]
      simp only [cutoff_partial_zero hφ hx,pow_two,mul_zero,Finset.sum_const_zero]
  have hφ2:ContinuousOn (fun z=>φ z^2) K:=(hφ.1.continuous.pow 2).continuousOn
  have hSI:Integrable S volume:=integrable_supported hK
    (IntegrableOn.continuousOn_mul hφ2 hT hK)
    fun x hx=>by simp [S,hzero x hx]
  have hpt(z:Plane):E z/2≤G z+4*B^2*Dφ z+B^2*Df z+4*B*S z:=by
    by_cases hz:z∈K
    · obtain ⟨habs,hT0,hEq⟩:=hdata z hz
      have hsq:(h z)^2≤B^2:=by
        rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hhle:h z≤B:=(le_abs_self _).trans habs
      have h1(i:Fin 2):-2*φ z*h z*partialDeriv i h z*partialDeriv i φ z≤
          (φ z)^2*(partialDeriv i h z)^2/4+4*B^2*(partialDeriv i φ z)^2:=by
        nlinarith [sq_nonneg (φ z*partialDeriv i h z/2+2*h z*partialDeriv i φ z),
          mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg (partialDeriv i φ z))]
      have h2(i:Fin 2):(φ z)^2*h z*partialDeriv i f z*partialDeriv i h z≤
          (φ z)^2*(partialDeriv i h z)^2/4+B^2*(φ z)^2*(partialDeriv i f z)^2:=by
        nlinarith [sq_nonneg (φ z*partialDeriv i h z/2-φ z*h z*partialDeriv i f z),
          mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg (φ z*partialDeriv i f z))]
      have h3:4*(φ z)^2*h z*T z≤4*B*(φ z)^2*T z:=by
        nlinarith [mul_le_mul_of_nonneg_right hhle (mul_nonneg (sq_nonneg (φ z)) hT0)]
      rw [grad_inner] at hEq
      unfold E G Dφ Df S ψ
      rw [grad_norm_sq,grad_norm_sq,grad_norm_sq,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two,hD 0,hD 1]
      rw [Fin.sum_univ_two] at hEq
      have hL:Laplacian.laplacian h z= -4*T z-(partialDeriv 0 f z*partialDeriv 0 h z+
          partialDeriv 1 f z*partialDeriv 1 h z):=by linarith
      rw [hL]
      nlinarith [h1 0,h1 1,h2 0,h2 1,h3]
    · have hφ0:=hzero z hz
      unfold E G Dφ Df S ψ
      rw [grad_norm_sq,grad_norm_sq,grad_norm_sq,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two,
        Fin.sum_univ_two,hD 0,hD 1,hφ0,cutoff_partial_zero hφ hz 0,cutoff_partial_zero hφ hz 1]
      ring_nf
      norm_num
  have hmono:=integral_mono (hE.div_const 2)
    (((hGI.add (hDφ.const_mul (4*B^2))).add (hDf.const_mul (B^2))).add (hSI.const_mul (4*B)))
    hpt
  rw [integral_div] at hmono
  change (∫ z,E z)/2≤∫ z,G z+4*B^2*Dφ z+B^2*Df z+4*B*S z at hmono
  have hI1:Integrable (fun z=>G z+4*B^2*Dφ z) volume:=by
    convert hGI.add (hDφ.const_mul (4*B^2)) using 1
  have hI2:Integrable (fun z=>G z+4*B^2*Dφ z+B^2*Df z) volume:=by
    convert hI1.add (hDf.const_mul (B^2)) using 1
  rw [integral_add hI2 (hSI.const_mul (4*B)),
    integral_add hI1 (hDf.const_mul (B^2)),
    integral_add hGI (hDφ.const_mul (4*B^2)),
    integral_const_mul,integral_const_mul,integral_const_mul,hGzero] at hmono
  have hφ0:0≤∫ z,Dφ z:=integral_nonneg fun _=>sq_nonneg _
  have hf0:0≤∫ z,Df z:=integral_nonneg fun _=>mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hS0:0≤∫ z,S z:=integral_nonneg fun z=>by
    by_cases hz:z∈K
    · exact mul_nonneg (sq_nonneg _) (hdata z hz).2.1
    · simp [S,hzero z hz]
  change (∫ z,E z)≤(2*(4*B^2+B^2+4*B+1))*((∫ z,Dφ z)+(∫ z,Df z)+(∫ z,S z))
  have hc0:0≤4*B^2+B^2+4*B+1:=by positivity
  nlinarith [mul_nonneg (show 0≤B^2+4*B+1 by positivity) hφ0,
    mul_nonneg (show 0≤4*B^2+4*B+1 by positivity) hf0,
    mul_nonneg (show 0≤4*B^2+B^2+1 by positivity) hS0]

/-- Equation (4.7) with only local smoothness: compact smooth
extensions agree in a neighborhood of every point in the test
support, so all derivative and weighted integrals are the genuine
original local quantities. -/
theorem drift_difference_cutoff_energy {U:Set Plane}(hU:IsOpen U){B:ℝ}(hB:0≤B)
    (h f T φ:Plane→ℝ)(hh:ContDiffOn ℝ ∞ h U)(hf:ContDiffOn ℝ ∞ f U)
    (hφ:IsSmoothTestOn U φ)(hT:IntegrableOn T (tsupport φ) volume)
    (hdata:∀z∈U,|h z|≤B∧0≤T z∧Laplacian.laplacian h z+
      ⟪planarGradient f z,planarGradient h z⟫_ℝ= -4*T z):
    (∫ z,φ z^2*‖planarGradient h z‖^2)≤
      (2*(4*B^2+B^2+4*B+1))*
        ((∫ z,‖planarGradient φ z‖^2)+(∫ z,φ z^2*‖planarGradient f z‖^2)+(∫ z,φ z^2*T z)):=by
  let K:=tsupport φ
  obtain ⟨H,hH,_,hEH⟩:=exists_compact_smooth_extension hφ.2.1 hU hφ.2.2
    (fun x hx=>hh.contDiffAt (hU.mem_nhds hx))
  obtain ⟨F,hF,_,hEF⟩:=exists_compact_smooth_extension hφ.2.1 hU hφ.2.2
    (fun x hx=>hf.contDiffAt (hU.mem_nhds hx))
  have gEq {q r:Plane→ℝ}(x:Plane)(he:q=ᶠ[𝓝 x] r):planarGradient q x=planarGradient r x:=by
    unfold planarGradient
    have he':fderiv ℝ q x=fderiv ℝ r x:=(he.fderiv (𝕜:=ℝ)).eq_of_nhds
    simp only [partialDeriv,he']
  have hdat:∀z∈K,|H z|≤B∧0≤T z∧Laplacian.laplacian H z+
      ⟪planarGradient F z,planarGradient H z⟫_ℝ= -4*T z:=by
    intro z hz
    have hd:=hdata z (hφ.2.2 hz)
    rw [(hEH z hz).eq_of_nhds,(InnerProductSpace.laplacian_congr_nhds (hEH z hz)).eq_of_nhds,
      gEq z (hEF z hz),gEq z (hEH z hz)]
    exact hd
  have hφ':IsSmoothTestOn (univ:Set Plane) φ:=⟨hφ.1,hφ.2.1,subset_univ _⟩
  have heH:(fun z=>φ z^2*‖planarGradient H z‖^2)=(fun z=>φ z^2*‖planarGradient h z‖^2):=by
    funext z
    by_cases hz:z∈K
    · rw [gEq z (hEH z hz)]
    · rw [image_eq_zero_of_notMem_tsupport hz];simp
  have heF:(fun z=>φ z^2*‖planarGradient F z‖^2)=(fun z=>φ z^2*‖planarGradient f z‖^2):=by
    funext z
    by_cases hz:z∈K
    · rw [gEq z (hEF z hz)]
    · rw [image_eq_zero_of_notMem_tsupport hz];simp
  have Hbound:=global_drift_difference_cutoff hB H F T φ hH hF hφ' hT hdat
  rw [heH,heF] at Hbound
  exact Hbound

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
