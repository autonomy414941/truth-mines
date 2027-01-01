/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSecondBlowupBounds
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonHolder
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWhitneyScaling
import Mathlib.Tactic

/-! # A quantitative positive energy disk in the second blow-up

The true normalized center energy and the local signed Poisson fourth
norms give a common positive energy mass by the derivative Hölder
estimate. This is the finite-disk version of the C¹ argument in (5.3).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem center_large_derivative {p Y:Plane→ℝ} (hp:p 0=0)
    (hE:hyperbolicEnergy p Y 0=1):
    (∃ i:Fin 2,1/2≤|partialDeriv i p 0|)∨
    (∃ i:Fin 2,1/2≤|partialDeriv i Y 0|):=by
  by_contra! h
  have hp0:=abs_lt.mp (h.1 0)
  have hp1:=abs_lt.mp (h.1 1)
  have hY0:=abs_lt.mp (h.2 0)
  have hY1:=abs_lt.mp (h.2 1)
  have h1:(partialDeriv 0 p 0)^2<1/4:=by nlinarith
  have h2:(partialDeriv 1 p 0)^2<1/4:=by nlinarith
  have h3:(partialDeriv 0 Y 0)^2<1/4:=by nlinarith
  have h4:(partialDeriv 1 Y 0)^2<1/4:=by nlinarith
  simp only [hyperbolicEnergy,gradSq,hyperbolicZ,Fin.sum_univ_two,hp,mul_zero,Real.exp_zero,mul_one] at hE
  nlinarith

private theorem large_component_persists {u:Plane→ℝ}{C:ℝ≥0}
    (hH:HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ u) (closedBall 0 1))
    {r:ℝ}(hr:0<r)(hr1:r≤1)(hsmall:(C:ℝ)*r^(1/3:ℝ)≤1/4)
    (i:Fin 2)(hi:1/2≤|partialDeriv i u 0|){z:Plane}(hz:z∈ball 0 r):
    1/4≤|partialDeriv i u z|:=by
  have hz1:=closedBall_subset_closedBall hr1 (ball_subset_closedBall hz)
  have h0: (0:Plane)∈closedBall 0 1:=mem_closedBall_self (by norm_num)
  have hD:=hH.dist_le hz1 h0
  change dist (fderiv ℝ u z) (fderiv ℝ u 0)≤(C:ℝ)*(dist z 0)^(1/3:ℝ) at hD
  have hx:dist z 0≤r:=(mem_ball.mp hz).le
  have hL:‖fderiv ℝ u z-fderiv ℝ u 0‖≤1/4:=by
    rw [←dist_eq_norm]
    exact hD.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hx (by norm_num)) C.coe_nonneg).trans hsmall)
  have hdiff:|partialDeriv i u z-partialDeriv i u 0|≤1/4:=by
    unfold partialDeriv
    rw [←ContinuousLinearMap.sub_apply,←Real.norm_eq_abs]
    exact ((fderiv ℝ u z-fderiv ℝ u 0).le_opNorm (stdBasis i)).trans (by
      rw [stdBasis_norm,mul_one];exact hL)
  have htri:=abs_add_le (partialDeriv i u z) (-(partialDeriv i u z-partialDeriv i u 0))
  rw [show partialDeriv i u z+ -(partialDeriv i u z-partialDeriv i u 0)=partialDeriv i u 0 by ring,abs_neg] at htri
  linarith

/-- A common positive lower mass, with the actual normalized fields and
the ordinary fourth norms as input. No limit or compactness premise. -/
theorem normalized_halfPlane_positive_energy_mass {N:ℝ}(hN:0≤N):
    ∃ r:ℝ,0<r∧r≤1∧∃ e:ℝ,0<e∧
      ∀(p Y:Plane→ℝ),ContDiffOn ℝ ∞ p (ball 0 8)→
      ContDiffOn ℝ ∞ Y (ball 0 8)→p 0=0→Y 0=0→
      hyperbolicEnergy p Y 0=1→
      (∀z∈closedBall (0:Plane) 4,hyperbolicEnergy p Y z≤4)→
      MemLp (Δ p) 4 (volume.restrict (ball 0 3))→
      lpNorm (Δ p) 4 (volume.restrict (ball 0 3))≤N→
      MemLp (Δ Y) 4 (volume.restrict (ball 0 3))→
      lpNorm (Δ Y) 4 (volume.restrict (ball 0 3))≤N→
      IntegrableOn (hyperbolicEnergy p Y) (ball 0 r) ∧
      e≤∫z in ball 0 r,hyperbolicEnergy p Y z:=by
  obtain ⟨C,hC⟩:=bounded_poisson_local_derivative_holder (R:=1)
    (M:=32*Real.exp 32) (by norm_num) (by positivity) hN
  let b:ℝ:=1/(4*((C:ℝ)+1))
  have hb:0<b:=by dsimp [b];positivity
  have hb1:b≤1:=by
    dsimp [b]
    exact (div_le_iff₀ (by positivity)).2 (by linarith [C.coe_nonneg])
  let r:=b^3
  have hr:0<r:=by dsimp [r];positivity
  have hr1:r≤1:=by dsimp [r];nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hb1),sq_nonneg b]
  have hsmall:(C:ℝ)*r^(1/3:ℝ)≤1/4:=by
    have he:r^(1/3:ℝ)=b:=by
      dsimp [r];rw [←Real.rpow_natCast,←Real.rpow_mul hb.le];norm_num
    rw [he]
    dsimp [b]
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity)).2
    ring_nf;linarith
  let c:ℝ:=(Real.exp (-32)/8)^2
  have hc:0<c:=by dsimp [c];positivity
  have hc16:c≤1/16:=by
    have he:Real.exp (-32:ℝ)≤1:=Real.exp_le_one_iff.mpr (by norm_num)
    dsimp [c];nlinarith [Real.exp_pos (-32)]
  refine ⟨r,hr,hr1,c*Real.pi*r^2,by positivity,?_⟩
  intro p Y hp hY hp0 hY0 hE0 hE hMp hNp hMY hNY
  have hv:=normalized_halfPlane_value_bounds (L:=4) (by norm_num)
    (by simpa using hp) (by simpa using hY) hp0 hY0 hE
  have hp3:∀z∈closedBall (0:Plane) 3,|p z|≤32*Real.exp 32:=by
    intro z hz
    have hx: z∈closedBall (0:Plane) 4:=closedBall_subset_closedBall (by norm_num) hz
    have he:1≤Real.exp 32:=Real.one_le_exp_iff.mpr (by norm_num)
    linarith [(hv z hx).1]
  have hY3:∀z∈closedBall (0:Plane) 3,|Y z|≤32*Real.exp 32:=by
    intro z hz
    have hx: z∈closedBall (0:Plane) 4:=closedBall_subset_closedBall (by norm_num) hz
    have H:=(hv z hx).2.2.2.1
    convert H using 1 <;> ring
  have Hp:HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ p) (closedBall 0 1):=
    hC 0 p (hp.mono (ball_subset_ball (by norm_num))) (by simpa using hp3)
      (by simpa using hMp) (by simpa using hNp)
  have HY:HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ Y) (closedBall 0 1):=
    hC 0 Y (hY.mono (ball_subset_ball (by norm_num))) (by simpa using hY3)
      (by simpa using hMY) (by simpa using hNY)
  have hcB:∀z∈ball (0:Plane) r,c≤hyperbolicEnergy p Y z:=by
    intro z hz
    rcases center_large_derivative hp0 hE0 with ⟨i,hi⟩|⟨i,hi⟩
    · have h:=large_component_persists Hp hr hr1 hsmall i hi hz
      have hs:(1/16:ℝ)≤(partialDeriv i p z)^2:=by
        rw [←sq_abs];nlinarith [abs_nonneg (partialDeriv i p z)]
      have hsum:(partialDeriv i p z)^2≤gradSq p z:=
        Finset.single_le_sum (f:=fun j : Fin 2=>(partialDeriv j p z)^2)
          (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
      unfold hyperbolicEnergy
      exact (hc16.trans (hs.trans hsum)).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>sq_nonneg _))
    · have h:=large_component_persists HY hr hr1 hsmall i hi hz
      have hz4: z∈closedBall (0:Plane) 4:=
        closedBall_subset_closedBall (hr1.trans (by norm_num)) (ball_subset_closedBall hz)
      have he:Real.exp (-32:ℝ)≤Real.exp (-2*p z):=
        Real.exp_le_exp.mpr (by linarith [(hv z hz4).1,le_abs_self (p z)])
      have hZ:Real.exp (-32)/8≤|hyperbolicZ p Y i z|:=by
        unfold hyperbolicZ
        rw [abs_mul,abs_of_nonneg (by positivity : 0≤(1/2:ℝ)*Real.exp (-2*p z))]
        have H:=mul_le_mul he h (by norm_num) (Real.exp_pos _).le
        linarith
      have hs:c≤(hyperbolicZ p Y i z)^2:=by
        dsimp [c];rw [←sq_abs];nlinarith [abs_nonneg (hyperbolicZ p Y i z),Real.exp_pos (-32)]
      have hsum: (hyperbolicZ p Y i z)^2≤∑j:Fin 2,(hyperbolicZ p Y j z)^2:=
        Finset.single_le_sum (f:=fun j : Fin 2=>(hyperbolicZ p Y j z)^2)
          (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
      unfold hyperbolicEnergy
      exact (hs.trans hsum).trans (le_add_of_nonneg_left (gradSq_nonneg _ _))
  have hcont:=hyperbolicEnergy_continuousOn isOpen_ball hp hY
  have hsub:closedBall (0:Plane) r⊆ball 0 8:=closedBall_subset_ball (by linarith)
  have hI:IntegrableOn (hyperbolicEnergy p Y) (ball 0 r):=
    ((hcont.mono hsub).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  refine ⟨hI,?_⟩
  have hci:IntegrableOn (fun _ : Plane=>c) (ball 0 r):=
    (integrableOn_const.2 (Or.inr ((measure_mono ball_subset_closedBall).trans_lt
      (isCompact_closedBall _ _).measure_lt_top)))
  have H:=setIntegral_mono_on hci hI measurableSet_ball hcB
  rw [setIntegral_const,smul_eq_mul,plane_ball_real_volume _ hr.le] at H
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
