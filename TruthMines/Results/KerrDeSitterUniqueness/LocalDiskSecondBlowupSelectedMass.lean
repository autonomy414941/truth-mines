/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSecondBlowupScaledMass
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskDoublingSelection
import Mathlib.Tactic

/-! # Actual doubling selection with a fourth force and vanishing drift mass -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter
open scoped ContDiff ENNReal NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- Select a true inverse-energy scale. The same original disk has
positive hyperbolic energy and a small integral of the genuine
logarithmic drift's squared gradient. -/
theorem secondBlowup_selected_positive_mass {N:ℝ}(hN:0≤N):
    ∃a:ℝ,0<a∧a≤1∧∃e:ℝ,0<e∧
      ∀(p Y f V:Plane→ℝ)(U:Set Plane)(x:Plane)(R C L:ℝ),
      IsOpen U→ContDiffOn ℝ ∞ p U→ContDiffOn ℝ ∞ Y U→ContDiffOn ℝ ∞ f U→
      ContinuousOn V U→ball x R⊆U→
      0 < R → R ≤ 1 → 0 ≤ C → 16 ≤ L → C ≤ L →
      (∀z∈ball x R,R*Real.sqrt (gradSq f z)≤C)→
      (∀z∈ball x R,(Δ p) z=halfPlanePSource p Y (fun z i=>partialDeriv i f z) V z ∧
        (Δ Y) z=halfPlaneYSource p Y (fun z i=>partialDeriv i f z) z)→
      IntegrableOn (fun z=>|V z|^(4:ℕ)) (ball x R)→
      (∫z in ball x R,|V z|^(4:ℕ))≤N→
      L<R*Real.sqrt (hyperbolicEnergy p Y x)→
      ∃y∈ball x R,∃r>0,r≤R/L ∧closedBall y (8*r)⊆ball x R ∧
        IntegrableOn (hyperbolicEnergy p Y) (ball y (r*a)) ∧
        e≤(∫z in ball y (r*a),hyperbolicEnergy p Y z) ∧
        IntegrableOn (gradSq f) (ball y (r*a)) ∧
        (∫z in ball y (r*a),gradSq f z)≤Real.pi*(C/L)^2:=by
  obtain ⟨a,ha,ha1,e,he,H⟩:=secondBlowup_original_positive_mass hN
  refine ⟨a,ha,ha1,e,he,?_⟩
  intro p Y f V U x R C L hU hp hY hf hV hsub hR hR1 hC hL hCL hD hEq hVI hVN hlarge
  let M:=fun z:Plane=>Real.sqrt (hyperbolicEnergy p Y z)
  have hLp:0<L:=by linarith
  have hM:ContinuousOn M (ball x R):=
    Real.continuous_sqrt.comp_continuousOn ((hyperbolicEnergy_continuousOn hU hp hY).mono hsub)
  obtain ⟨y,hy,hMy,hyp,hball,hE⟩:=doubling_selection (k:=8) (by norm_num) hR hM
    (fun _ _=>Real.sqrt_nonneg _) (by change 2*8<M x*R;dsimp [M];linarith)
  let r:ℝ:=(M y)⁻¹
  have hr:0<r:=inv_pos.mpr hyp
  have hrL:r≤R/L:=by
    have hRy:L<R*M y:=hlarge.trans_le (mul_le_mul_of_nonneg_left hMy hR.le)
    apply (le_div_iff₀ hLp).2
    dsimp [r]
    rw [←div_eq_inv_mul]
    exact (div_le_iff₀ hyp).2 hRy.le
  have hr1:r≤1:=hrL.trans ((div_le_iff₀ hLp).2 (by linarith))
  have h8r:closedBall y (8*r)⊆ball x R:=by
    refine fun z hz=>hball ?_
    rwa [show 8/M y=8*r by rw [div_eq_mul_inv]]
  have hE0:r^2*hyperbolicEnergy p Y y=1:=by
    have hm:(M y)^2=hyperbolicEnergy p Y y:=Real.sq_sqrt (hyperbolicEnergy_nonneg _ _ _)
    rw [←hm]
    dsimp [r]
    field_simp [hyp.ne']
  have hE4(z:Plane)(hz:z∈closedBall y (4*r)):r^2*hyperbolicEnergy p Y z≤4:=by
    have hz8: z∈closedBall y (8*r):=closedBall_subset_closedBall (by linarith) hz
    have hm:=hE z (by simpa [r,div_eq_mul_inv] using hz8)
    have hMs:0≤M z:=Real.sqrt_nonneg _
    have hh:r*M z≤2:=by
      dsimp [r]
      rw [←div_eq_inv_mul]
      exact (div_le_iff₀ hyp).2 (by linarith)
    rw [←show (M z)^2=hyperbolicEnergy p Y z from Real.sq_sqrt (hyperbolicEnergy_nonneg _ _ _),←mul_pow]
    nlinarith [mul_nonneg hr.le hMs]
  have h3:ball y (3*r)⊆ball x R:=(ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith))).trans h8r
  have hgrad(z:Plane)(hz:z∈ball x R):Real.sqrt (gradSq f z)≤C/R:=
    (le_div_iff₀ hR).2 (by linarith [hD z hz])
  have hdrift(z:Plane)(hz:z∈ball y (3*r))(i:Fin 2):|r*partialDeriv i f z|≤1:=by
    have hsum:(partialDeriv i f z)^2≤gradSq f z:=
      Finset.single_le_sum (f:=fun j:Fin 2=>(partialDeriv j f z)^2)
        (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
    have hs:|partialDeriv i f z|≤Real.sqrt (gradSq f z):=by
      apply (Real.le_sqrt (abs_nonneg _) (gradSq_nonneg _ _)).2
      rwa [sq_abs]
    rw [abs_mul,abs_of_pos hr]
    calc
      _≤r*(C/R):=mul_le_mul_of_nonneg_left (hs.trans (hgrad z (h3 hz))) hr.le
      _≤(R/L)*(C/R):=mul_le_mul_of_nonneg_right hrL (by positivity)
      _=C/L:=by field_simp [hLp.ne',hR.ne']
      _≤1:=(div_le_iff₀ hLp).2 (by simpa using hCL)
  have hVI':IntegrableOn (fun z=>|V z|^(4:ℕ)) (ball y (3*r)):=hVI.mono_set h3
  have hVN':(∫z in ball y (3*r),|V z|^(4:ℕ))≤N:=
    (setIntegral_mono_set hVI (Eventually.of_forall fun _=>pow_nonneg (abs_nonneg _) _) h3.eventuallySubset).trans hVN
  obtain ⟨hEI,hEM⟩:=H p Y (fun z i=>partialDeriv i f z) V U y r hU hp hY hV
    hr hr1 (h8r.trans hsub) hE0 hE4 (fun z hz=>⟨hdrift z hz,hEq z (h3 hz)⟩) hVI' hVN'
  have hDsub:closedBall y (r*a)⊆ball x R:=
    (closedBall_subset_closedBall (by nlinarith [mul_le_mul_of_nonneg_left ha1 hr.le])).trans h8r
  have hfC:ContinuousOn (gradSq f) U:=by
    have H0:=hyperbolicEnergy_continuousOn hU hf (contDiff_const (c:=(0:ℝ))).contDiffOn
    have H1:hyperbolicEnergy f (fun _=>0)=gradSq f:=by
      funext z
      simp [hyperbolicEnergy,hyperbolicZ,partialDeriv]
    rwa [H1] at H0
  have hFI:IntegrableOn (gradSq f) (ball y (r*a)):=
    ((hfC.mono (hDsub.trans hsub)).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hFpoint:∀z∈ball y (r*a),gradSq f z≤(C/R)^2:=by
    intro z hz
    have H0:=hgrad z (hDsub (ball_subset_closedBall hz))
    rw [←Real.sq_sqrt (gradSq_nonneg f z)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) H0 2
  have hconst:IntegrableOn (fun _:Plane=>(C/R)^2) (ball y (r*a)):=
    integrableOn_const ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  have hFmass:=setIntegral_mono_on hFI hconst measurableSet_ball hFpoint
  rw [setIntegral_const,smul_eq_mul,plane_ball_real_volume _ (by positivity)] at hFmass
  have hrad:r*a≤R/L:=(mul_le_of_le_one_right hr.le ha1).trans hrL
  have hmul:(C/R)*(r*a)≤C/L:=by
    calc
      _≤(C/R)*(R/L):=mul_le_mul_of_nonneg_left hrad (by positivity)
      _=_:=by field_simp [hR.ne',hLp.ne']
  have Hm:Real.pi*((C/R)*(r*a))^2≤Real.pi*(C/L)^2:=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmul 2) Real.pi_pos.le
  refine ⟨y,hy,r,hr,hrL,h8r,hEI,hEM,hFI,?_⟩
  exact hFmass.trans ((le_of_eq (by ring : Real.pi*(r*a)^2*(C/R)^2=
    Real.pi*((C/R)*(r*a))^2)).trans Hm)

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
