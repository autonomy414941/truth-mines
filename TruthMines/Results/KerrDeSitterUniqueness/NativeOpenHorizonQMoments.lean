/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisQSource
import Mathlib.Tactic

/-! The actual open-horizon conformal logarithm has a uniformly
bounded L^p Poisson source for some p>1 on a common reflected disk.
This is a genuine ordinary-integral consequence of the positive
axial floor and the existing conformal exponential moment. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function MeasureTheory
open scoped Topology ContDiff BigOperators Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem nativeOpenHorizon_Q_source_moments {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(right:ℕ→Bool)(c:ℕ→ℝ)
    (hΛS:∀n,(S n).Λ=Λ)(hJT:∀n,(T n).J=J)
    (hLeft:∀n,(S n).horizonAreaLeft≤A)(hRight:∀n,(S n).horizonAreaRight≤A)
    (hc:∀n,c n∈Icc δ (Real.pi-δ)):
    ∃ r>0,∃ p:ℝ,1<p ∧ ∃ M≥0,∃ N≥0,∀ᶠ n in atTop,
      let q:=nativeOpenHorizonQ (S n) (T n) (right n) (c n)
      ContDiffOn ℝ ∞ q (ball 0 (4*r)) ∧
      (∀z∈ball (0:E₂) (3*r),Δ q z≤0) ∧
      IntegrableOn (fun z=>|q z|) (ball 0 (3*r)) ∧
      (∫ z in ball (0:E₂) (3*r),|q z|)≤M ∧
      IntegrableOn (fun z=>|Δ q z|^p) (ball 0 (3*r)) ∧
      (∫ z in ball (0:E₂) (3*r),|Δ q z|^p)≤N:=by
  obtain ⟨R,hR,M,hM,H⟩:=nativeOpenHorizon_disk_bounds_local hΛ hJ hδ hδ'
  obtain ⟨d,hd,t,ht,Q,hQ,HQ⟩:=nativeOpenHorizon_conformal_exponential_uniform_local
    hΛ hJ hδ hδ' S T right c hΛS hJT hLeft hRight hc
  obtain ⟨ε,hε,hfloor⟩:=fixedSpin_modulus_floor hΛ hJ
  obtain ⟨m,hm,hmF⟩:=fixedSpin_awayAxis_X_floor (A:=A) hΛ hJ
    (by linarith:0<δ/2) (by linarith:δ/2<Real.pi/2)
  let r:=min (R/2) (min (d/4) (ε/8))
  have hr:0<r:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hrR:r≤R/2:=min_le_left _ _
  have hrd:r≤d/4:=(min_le_right _ _).trans (min_le_left _ _)
  have hrε:r≤ε/8:=(min_le_right _ _).trans (min_le_right _ _)
  let p:=t/2
  have hp:1<p:=by dsimp [p];linarith
  let K:=16/m+Λ
  have hK:0<K:=by dsimp [K];positivity
  let q:=fun n=>nativeOpenHorizonQ (S n) (T n) (right n) (c n)
  let a:=fun n=>nativeOpenHorizonPull (S n) (right n) (c n) (S n).a
  have W(n:ℕ):=H (S n) (T n) (right n) (c n) (hΛS n) (hJT n) (hc n)
  have hsmall:R<δ/8:=by
    obtain ⟨_,_,_,_,_,_,_,_,_,h⟩:=W 0
    exact h
  refine ⟨r,hr,p,hp,M,hM,K^p*Q,mul_nonneg (Real.rpow_nonneg hK.le _) hQ,?_⟩
  filter_upwards [HQ] with n hn
  obtain ⟨_,hqs,hqneg,_,hIq,_,_,hqMass,_,_⟩:=W n
  have hs:ContDiffOn ℝ ∞ (q n) (ball 0 (4*r)):=
    hqs.mono (ball_subset_ball (by linarith : 4*r≤4*R))
  have hsub:ball (0:E₂) (3*r)⊆ball 0 (3*R):=ball_subset_ball (by linarith)
  have hL1:IntegrableOn (fun z=>|q n z|) (ball (0:E₂) (3*r)):=hIq.mono_set hsub
  have hL1B:(∫z in ball (0:E₂) (3*r),|q n z|)≤M:=
    (setIntegral_mono_set hIq (Eventually.of_forall fun z=>abs_nonneg (q n z))
      hsub.eventuallySubset).trans hqMass
  have hJ':actualSpin (S n)=(T n).J:=(T n).komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have hwidth:4*r<(S n).μ*Real.pi:=
    (show 4*r<ε by linarith).trans_le (hfloor (S n) (hΛS n) (hJ'.trans (hJT n)))
  have HB:=nativeOpenHorizon_Q_laplacian_bound (S n) (T n) (right n) (c n)
    (by rw [hJT n];exact hJ) hr hδ (by linarith:4*r<δ/2) hwidth (hc n) hm
    (hmF (S n) (T n) (hΛS n) (hJT n) (hLeft n) (hRight n))
  have hB(z:E₂)(hz:z∈ball (0:E₂) (3*r)):
      0≤ -Δ (q n) z ∧ -Δ (q n) z≤K*Real.exp (2*a n z):=by
    have E:=HB z hz
    rw [hΛS n] at E
    exact E
  obtain ⟨v,hv,_,he⟩:=exists_smooth_disk_extension (by linarith:0<3*r)
    (by linarith:3*r<4*r) hs
  have hIv:IntegrableOn (fun z=>|Δ v z|^p) (ball (0:E₂) (3*r)):=
    continuous_integrableOn_ball ((laplacian_continuous hv).abs.rpow_const (fun _=>Or.inr (by linarith))) _ _
  have hI:IntegrableOn (fun z=>|Δ (q n) z|^p) (ball (0:E₂) (3*r)):=
    hIv.congr_fun (fun z hz=>by change |Δ v z|^p=|Δ (q n) z|^p;rw [he hz]) measurableSet_ball
  have hG:IntegrableOn (fun z=>K^p*Real.exp (t*a n z)) (ball (0:E₂) (3*r)):=
    (hn.2.1.mono_set (ball_subset_ball (by linarith))).const_mul _
  have hP(z:E₂)(hz:z∈ball (0:E₂) (3*r)):|Δ (q n) z|^p≤K^p*Real.exp (t*a n z):=by
    have H0:=hB z hz
    rw [abs_of_nonpos (neg_nonneg.mp H0.1)]
    calc _≤(K*Real.exp (2*a n z))^p:=Real.rpow_le_rpow H0.1 H0.2 (by linarith)
      _=K^p*Real.exp (t*a n z):=by
        rw [Real.mul_rpow hK.le (Real.exp_nonneg _),←Real.exp_mul]
        congr 2
        dsimp [p]
        ring
  have hPB:(∫z in ball (0:E₂) (3*r),|Δ (q n) z|^p)≤K^p*Q:=by
    calc _≤∫z in ball (0:E₂) (3*r),K^p*Real.exp (t*a n z):=
          setIntegral_mono_on hI hG measurableSet_ball hP
      _=K^p*(∫z in ball (0:E₂) (3*r),Real.exp (t*a n z)):=integral_const_mul _ _
      _≤_:=mul_le_mul_of_nonneg_left ((setIntegral_mono_set hn.2.1
          (Eventually.of_forall fun z=>(Real.exp_pos _).le)
          (ball_subset_ball (show 3*r≤d by linarith)).eventuallySubset).trans hn.2.2)
          (Real.rpow_nonneg hK.le _)
  exact ⟨hs,fun z hz=>neg_nonneg.mp (hB z hz).1,hL1,hL1B,hI,hPB⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
