/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MeridianPoleCancellation5
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- The actual angular shear coefficient admits an even smooth extension
in each signed half-angle coordinate. The denominator is strictly
positive at the collapsed orbit by the uniform section-metric bound. -/
theorem exists_meridianPoleShear
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) (lower : Bool) (i : Fin 2) :
    ∃ f : ℝ→ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ t,f (-t)=f t) ∧ ∀ t>0,
        f t=meridianHorizontalNumerator5 S g (meridianPoleAngle lower t) i /
          (Real.sin (meridianPoleAngle lower t)*(meridianOrbitGram5 S g (meridianPoleAngle lower t)).det) := by
  let Θ := meridianPoleAngle lower
  let H := meridianOrbitGram5 S g
  let N := fun α => meridianHorizontalNumerator5 S g α i
  let e : ℝ := if lower then Real.pi else 0
  let c₀ : ℝ := if lower then 2*Real.pi else 0
  obtain ⟨a,b,href⟩ := meridianPoleAngle_reflection_data S lower
  have hΘ := meridianPoleAngle_smooth lower
  have hΘ0 : Θ 0=e := meridianPoleAngle_zero lower
  have he : e∈Icc (0:ℝ) Real.pi := by cases lower <;> simp [e,Real.pi_pos.le]
  have hsin : Real.sin e=0 := by cases lower <;> simp [e]
  have hcol := orbitGenerator_collapsed_at_endpoint S he hsin
  have hc₀ : c₀-e=e := by cases lower <;> simp [e,c₀]; ring
  have hN := meridianHorizontalNumerator_smooth D.vacuum i
  have hN0 := meridianHorizontalNumerator_deriv_zero_of_reflection D href hc₀ hcol i
  have hDet : ContDiff ℝ (⊤ : ℕ∞) (fun α => (H α).det) := by
    simp_rw [Matrix.det_fin_two]
    exact ((meridianOrbitGram5_smooth D.vacuum 0 0).mul (meridianOrbitGram5_smooth D.vacuum 1 1)).sub
      ((meridianOrbitGram5_smooth D.vacuum 0 1).mul (meridianOrbitGram5_smooth D.vacuum 1 0))
  have hEven (t : ℝ) : (H (Θ (-t))).det=(H (Θ t)).det := by
    change (H (meridianPoleAngle lower (-t))).det=(H (Θ t)).det
    rw [meridianPoleAngle_reflect]
    exact congr_arg Matrix.det (meridianOrbitGram_reflect D href (Θ t))
  have hOdd (t : ℝ) : N (Θ (-t))= -N (Θ t) := by
    change N (meridianPoleAngle lower (-t))=_
    rw [meridianPoleAngle_reflect]
    exact meridianHorizontalNumerator_reflect D href (Θ t) i
  have hD0 : (H (Θ 0)).det=0 := by rw [hΘ0]; exact meridianOrbitGram_det_zero_of_collapsed hcol
  have hNd : deriv (fun t => N (Θ t)) 0=0 := by
    change deriv (N ∘ Θ) 0=0
    rw [deriv_comp (0:ℝ) (hN.differentiable (by simp) _) (hΘ.differentiable (by simp) _)]
    change deriv N (Θ 0)*deriv Θ 0=0
    rw [hΘ0,hN0,zero_mul]
  obtain ⟨Fd,hFd,hFde,hFdf⟩ := smooth_even_factor_square (hDet.comp hΘ) hEven hD0
  obtain ⟨Fn,hFn,hFne,hFnf⟩ := smooth_odd_factor_cube (hN.comp hΘ) hOdd hNd
  change ∀ t,(H (Θ t)).det=t^2*Fd t at hFdf
  change ∀ t,N (Θ t)=t^3*Fn t at hFnf
  obtain ⟨c,hc,hb⟩ := sectionMetric_uniform_lower D
  let B := fun t : ℝ => c^2*(S.c_mer*4/(1+t^2)^2*(S.surfJac (Real.cos (Θ t)))^2)
  have hB : Continuous B := by
    unfold B
    exact continuous_const.mul ((continuous_const.div ((continuous_const.add (continuous_id.pow 2)).pow 2)
      fun t => by change (1+t^2)^2≠0; exact pow_ne_zero 2 (ne_of_gt (by nlinarith [sq_nonneg t]))).mul ((S.cont_surfJac.comp (Real.continuous_cos.comp hΘ.continuous)).pow 2))
  have hBpos (t : ℝ) : 0<B t := by
    have hp := S.surfJac_pos (Real.cos (Θ t)) ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    unfold B
    have hcmer := S.hc_mer
    positivity
  have hBd : ∀ t∈Ioi (0:ℝ), B t≤Fd t := by
    intro t ht
    have hα := meridianPoleAngle_belt (lower:=lower) ht
    have hL := angular_det_lower D hc hb (Θ t)
    rw [orbitNormProduct_meridian S ⟨hα.1.le,hα.2.le⟩] at hL
    change c^2*(S.c_mer*(Real.sin (Θ t))^2*(S.surfJac (Real.cos (Θ t)))^2)≤(H (Θ t)).det at hL
    rw [hFdf] at hL
    have hS : Real.sin (Θ t)=2*t/(1+t^2) := sin_meridianPoleAngle lower t
    rw [hS] at hL
    have hEq : c^2*(S.c_mer*(2*t/(1+t^2))^2*(S.surfJac (Real.cos (Θ t)))^2)=t^2*B t := by
      unfold B
      field_simp
      ring
    rw [hEq] at hL
    exact le_of_mul_le_mul_left hL (sq_pos_of_pos ht)
  have hBd' : ∀ t∈Ici (0:ℝ), B t≤Fd t := by
    have hh : closure (Ioi (0:ℝ)) ⊆ {t : ℝ | B t≤Fd t} :=
      closure_minimal (fun _ ht => hBd _ ht) (isClosed_le hB hFd.continuous)
    rw [closure_Ioi] at hh
    exact hh
  have hFdpos (t : ℝ) : 0<Fd t := by
    by_cases ht : 0≤t
    · exact (hBpos t).trans_le (hBd' t ht)
    · rw [←hFde t]
      exact (hBpos (-t)).trans_le (hBd' (-t) (neg_nonneg.mpr (le_of_not_ge ht)))
  let f := fun t => (1+t^2)*Fn t/(2*Fd t)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    ((contDiff_const.add (contDiff_id.pow 2)).mul hFn).div (contDiff_const.mul hFd)
      fun t => (mul_pos (by norm_num) (hFdpos t)).ne'
  refine ⟨f,hf,?_,?_⟩
  · intro t; simp [f,hFne,hFde]
  · intro t ht
    change f t=N (Θ t)/(Real.sin (Θ t)*(H (Θ t)).det)
    rw [hFnf,hFdf,show Real.sin (Θ t)=2*t/(1+t^2) from sin_meridianPoleAngle lower t]
    unfold f
    field_simp [(hFdpos t).ne',ht.ne']

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
