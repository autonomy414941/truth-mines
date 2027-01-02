/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannAxialGradient
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenHorizonConformalExponential
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientSup
import Mathlib.Tactic

/-! A uniform positive-radius open-horizon disk bound for the
actual axial radius. Finite exponential moments of the logarithm
bound its absolute mass, while the exact Busemann gradient bound
and conformal exponential moment give a gradient power above two. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem gradient_power_le_exp {f:E₂→ℝ}{z:E₂}{a t:ℝ}(ht:0≤t)
    (h:gradSq f z≤16*Real.exp (2*a)):
    ‖fderiv ℝ f z‖^t≤4^t*Real.exp (t*a):=by
  have hg:‖fderiv ℝ f z‖^2=gradSq f z:=gradientMagnitude_sq_eq_gradSq f z
  rw [←hg,show 2*a=a+a by ring,Real.exp_add] at h
  have hn:‖fderiv ℝ f z‖≤4*Real.exp a:=by
    nlinarith [norm_nonneg (fderiv ℝ f z),Real.exp_pos a]
  calc _≤(4*Real.exp a)^t:=Real.rpow_le_rpow (norm_nonneg _) hn ht
    _=4^t*Real.exp (t*a):=by
      rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le,←Real.exp_mul]
      congr 2
      ring

theorem nativeOpenHorizon_axial_upper_local {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(right:ℕ→Bool)(c:ℕ→ℝ)
    (hΛS:∀n,(S n).Λ=Λ)(hJT:∀n,(T n).J=J)
    (hLeft:∀n,(S n).horizonAreaLeft≤A)(hRight:∀n,(S n).horizonAreaRight≤A)
    (hc:∀n,c n∈Icc δ (Real.pi-δ)):
    ∃ r>0,∃ K≥0,∀ᶠ n in atTop,∀z∈ball (0:E₂) r,
      |nativeOpenHorizonPull (S n) (right n) (c n) (S n).V z|≤K:=by
  obtain ⟨R,hR,M,hM,H⟩:=nativeOpenHorizon_disk_bounds_local hΛ hJ hδ hδ'
  obtain ⟨d,hd,t,ht,Q,hQ,HQ⟩:=nativeOpenHorizon_conformal_exponential_uniform_local
    hΛ hJ hδ hδ' S T right c hΛS hJT hLeft hRight hc
  obtain ⟨ε,hε,hfloor⟩:=fixedSpin_modulus_floor hΛ hJ
  let r:=min (R/2) (min (d/4) (ε/4))
  have hr:0<r:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hrR:r≤R/2:=min_le_left _ _
  have hrd:r≤d/4:=(min_le_right _ _).trans (min_le_left _ _)
  have hrε:r≤ε/4:=(min_le_right _ _).trans (min_le_right _ _)
  let p:=fun n=>nativeOpenHorizonP (S n) (T n) (right n) (c n)
  let v:=fun n=>nativeOpenHorizonPull (S n) (right n) (c n) (S n).V
  let a:=fun n=>nativeOpenHorizonPull (S n) (right n) (c n) (S n).a
  have W(n:ℕ):=H (S n) (T n) (right n) (c n) (hΛS n) (hJT n) (hc n)
  have hRδ:R<δ/8:=by
    obtain ⟨_,_,_,_,_,_,_,_,_,h⟩:=W 0
    exact h
  have hp_s:∀ᶠ n in atTop,ContDiffOn ℝ ∞ (p n) (ball 0 (4*R)):=
    Eventually.of_forall fun n=>(W n).1
  have hp_grad:∀ᶠ n in atTop,diskDirichletEnergy (p n) 0 r≤M:=
    Eventually.of_forall fun n=>by
      obtain ⟨_,_,_,_,_,hi,_,_,hg,_⟩:=W n
      rw [diskDirichletEnergy_eq_gradSq]
      exact (setIntegral_mono_set hi
        (Eventually.of_forall fun z=>show 0≤gradSq (p n) z from Finset.sum_nonneg fun _ _=>sq_nonneg _)
        (ball_subset_ball (show 3*r≤3*R by linarith)).eventuallySubset).trans hg
  have hp_mass:∀ᶠ n in atTop,(∫z in ball (0:E₂) r,|p n z|)≤M:=
    Eventually.of_forall fun n=>by
      obtain ⟨_,_,_,hi,_,_,hm,_,_,_⟩:=W n
      exact (setIntegral_mono_set hi (Eventually.of_forall fun z=>abs_nonneg (p n z))
        (ball_subset_ball (show r≤3*R by linarith)).eventuallySubset).trans hm
  obtain ⟨P,hP,HP⟩:=disk_boundedEnergy_exponential_uniform p 0 hr
    (by linarith:3*r<4*R) hM (s:=1) (by norm_num) hp_s hp_grad hp_mass
  obtain ⟨K,hK,HK⟩:=disk_gradient_mass_local_sup hr ht hP
    (show 0≤4^t*Q from mul_nonneg (Real.rpow_nonneg (by norm_num) _) hQ)
  refine ⟨r,hr,K,hK,?_⟩
  filter_upwards [HP,HQ] with n hn hq
  have hv_s:ContDiff ℝ ∞ (v n):=by
    change ContDiff ℝ ∞ (nativeOpenHorizonPull (S n) (right n) (c n) (S n).V)
    rw [nativeOpenHorizonPull_eq]
    exact ((V_smooth (S n)).comp (physicalTargetPoint_smooth (S n))).comp
      (horizonAffine_smooth _ _ _)
  have hJ':actualSpin (S n)=(T n).J:=(T n).komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have hwidth:ε≤(S n).μ*Real.pi:=hfloor (S n) (hΛS n) (hJ'.trans (hJT n))
  have hband(z:E₂)(hz:z∈ball 0 (3*r)):
      |z 0|≤(S n).μ*Real.pi ∧ c n+z 1∈Ioo 0 Real.pi:=by
    have hn:‖z‖<3*r:=by simpa [mem_ball] using hz
    have h0:|z 0|<3*r:=(microscopic_coordinate_abs_le z 0).trans_lt hn
    have h1:|z 1|<3*r:=(microscopic_coordinate_abs_le z 1).trans_lt hn
    rw [abs_lt] at h1
    exact ⟨by linarith,⟨by linarith [(hc n).1],by linarith [(hc n).2]⟩⟩
  have hVmass:(∫z in ball (0:E₂) r,|v n z|)≤P:=by
    have hi:IntegrableOn (fun z=>|v n z|) (ball (0:E₂) r):=
      continuous_integrableOn_ball hv_s.continuous.abs _ _
    apply (setIntegral_mono_on hi hn.1 measurableSet_ball ?_).trans hn.2
    intro z hz
    have hY:=(hband z (ball_subset_ball (by linarith) hz)).2
    have hp:0<v n z:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hY.1 hY.2) (vProfile_pos (S n) _)
    have he:p n z=Real.log (v n z):=by
      change (actualTargetBackground (S n) (T n)).p _=_
      rw [nativeOpenHorizon_target_p_eq]
      rfl
    calc |v n z|=v n z:=abs_of_pos hp
      _=Real.exp (p n z):=by rw [he,Real.exp_log hp]
      _≤Real.exp (1*|p n z|):=Real.exp_le_exp.mpr (by rw [one_mul];exact le_abs_self _)
  have hGrad:(∫z in ball (0:E₂) (3*r),‖fderiv ℝ (v n) z‖^t)≤4^t*Q:=by
    have hi:IntegrableOn (fun z=>‖fderiv ℝ (v n) z‖^t) (ball (0:E₂) (3*r)):=
      continuous_integrableOn_ball ((gradientMagnitude_continuous hv_s).rpow_const
        (fun _=>Or.inr (by linarith))) _ _
    have hg:IntegrableOn (fun z=>4^t*Real.exp (t*a n z)) (ball (0:E₂) (3*r)):=
      (hq.2.1.mono_set (ball_subset_ball (by linarith))).const_mul _
    calc _≤∫z in ball (0:E₂) (3*r),4^t*Real.exp (t*a n z):=
          setIntegral_mono_on hi hg measurableSet_ball (fun z hz=>
            gradient_power_le_exp (by linarith) (nativeOpenHorizonAxialRadius_gradient_le
              (S n) (T n) (right n) (by rw [hJT n];exact hJ) (c n) (hband z hz).1 (hband z hz).2))
      _=4^t*(∫z in ball (0:E₂) (3*r),Real.exp (t*a n z)):=integral_const_mul _ _
      _≤_:=mul_le_mul_of_nonneg_left ((setIntegral_mono_set hq.2.1
        (Eventually.of_forall fun z=>(Real.exp_pos _).le)
        (ball_subset_ball (show 3*r≤d by linarith)).eventuallySubset).trans hq.2.2)
        (Real.rpow_nonneg (by norm_num) _)
  exact HK 0 (v n) hv_s hVmass hGrad

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
