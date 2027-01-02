/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicCommonLimit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicLapseLocalBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRescaledLapseStripCauchy
import Mathlib.Tactic

/-! # Exclusion of the actual microscopic harmonic lapse limit

Uniform convergence preserves the two Dirichlet traces. The left
normal derivative is the actual unit-normalized surface gravity
times the exponential of the microscopic conformal logarithm.
Its L¹ limit is a positive constant, which by C¹ convergence is
the derivative of the harmonic limit itself. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function InnerProductSpace
open scoped Topology ContDiff BigOperators Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem orientedMicroscopicLapse_harmonic_limit_impossible
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(c:ℕ→ℝ)
    {a b qInf:ℝ}(ha:0<a)(hb:b<Real.pi)(hc:∀n,c n∈Icc a b)
    (hlim:Tendsto (fun n=>(S n).μ*Real.pi) atTop (𝓝 0))
    (htrace:∀R>0,
      (∀ᶠ n in atTop,IntegrableOn (fun y=>
        |Real.exp (orientedMicroscopicOrbitQ (S n) (T n) (c n) (0,y))-Real.exp qInf|) (Ioo (-R) R))∧
      Tendsto (fun n=>∫y in Ioo (-R) R,
        |Real.exp (orientedMicroscopicOrbitQ (S n) (T n) (c n) (0,y))-Real.exp qInf|) atTop (𝓝 0))
    {h:E₂→ℝ}(hs:ContDiff ℝ ∞ h)(hh:HarmonicOnNhd h univ)
    (hval:∀z,Tendsto (fun n=>orientedMicroscopicLapse (S n) (T n) (c n) z) atTop (𝓝 (h z)))
    (hgrad:∀R>0,∀ε>0,∀ᶠ n in atTop,∀z∈closedBall (0:E₂) R,
      ‖fderiv ℝ (orientedMicroscopicLapse (S n) (T n) (c n)) z-fderiv ℝ h z‖≤ε):False:=by
  let u:OrbitPlane→ℝ:=h∘microscopicEuclidean
  have us:ContDiff ℝ ∞ u:=hs.comp microscopicEuclidean_smooth
  have H0(y:ℝ):u (0,y)=0:=by
    apply tendsto_nhds_unique (hval (microscopicEuclidean (0,y)))
    exact tendsto_const_nhds.congr (fun n=>(orientedMicroscopicLapse_boundary (S n) (T n) (c n) y).1.symm)
  have H1(y:ℝ):u (1,y)=0:=by
    apply tendsto_nhds_unique (hval (microscopicEuclidean (1,y)))
    exact tendsto_const_nhds.congr (fun n=>(orientedMicroscopicLapse_boundary (S n) (T n) (c n) y).2.symm)
  have eqD(y:ℝ):orbD 0 u (0,y)=partialDeriv 0 h (microscopicEuclidean (0,y)):=by
    have E:h=u∘euclideanPlane:=funext fun z=>by
      change h z=h (microscopicEuclidean (euclideanPlane z))
      rw [microscopicEuclidean_leftInv]
    calc
      _=partialDeriv 0 (u∘euclideanPlane) (microscopicEuclidean (0,y)):=by
        rw [plane_partial ((us.differentiable (by simp)) _) 0,microscopicEuclidean_plane]
      _=partialDeriv 0 h (microscopicEuclidean (0,y)):=congrArg
        (fun f=>partialDeriv 0 f (microscopicEuclidean (0,y))) E.symm
  have derivative_constant(y₀:ℝ):orbD 0 u (0,y₀)=Real.exp qInf:=by
    let R:=|y₀|+1
    have hR:0<R:=by dsimp [R]; positivity
    let I:=Ioo (-R) R
    have hI:MeasurableSet I:=measurableSet_Ioo
    let d:ℝ→ℝ:=fun y=>|orbD 0 u (0,y)-Real.exp qInf|
    have dc:Continuous d:=(((orbD_smooth us 0).continuous.comp
      (continuous_const.prodMk continuous_id)).sub continuous_const).abs
    have di:IntegrableOn d I:=
      (dc.continuousOn.integrableOn_compact (isCompact_Icc (a:= -R) (b:=R))).mono_set Ioo_subset_Icc_self
    let q:ℕ→ℝ→ℝ:=fun n y=>Real.exp (orientedMicroscopicOrbitQ (S n) (T n) (c n) (0,y))
    obtain ⟨qi,qL⟩:=htrace R hR
    have hsmall:Tendsto (fun n=>(S n).μ*Real.pi*R) atTop (𝓝 0):=by
      simpa using hlim.mul_const R
    have hd:0<min a (Real.pi-b):=lt_min ha (sub_pos.mpr hb)
    have band:∀ᶠ n in atTop,∀y∈I,c n+(S n).μ*Real.pi*y∈Ioo (0:ℝ) Real.pi:=by
      filter_upwards [hsmall.eventually (gt_mem_nhds hd)] with n hn y hy
      have ep:0≤(S n).μ*Real.pi:=(mul_pos (S n).μ_pos Real.pi_pos).le
      have hlow:=mul_le_mul_of_nonneg_left hy.1.le ep
      have hhigh:=mul_le_mul_of_nonneg_left hy.2.le ep
      have hlo:=hn.trans_le (min_le_left _ _)
      have hhi:=hn.trans_le (min_le_right _ _)
      exact ⟨by nlinarith [(hc n).1],by nlinarith [(hc n).2]⟩
    let V:ℝ:=volume.real I
    have hV:0≤V:=measureReal_nonneg
    have H(ε:ℝ)(hε:0<ε):(∫y in I,d y)≤ε*V:=by
      have ev:∀ᶠ n in atTop,(∫y in I,d y)≤ε*V+∫y in I,|q n y-Real.exp qInf|:=by
        filter_upwards [band,qi,hgrad R hR ε hε] with n hn hqi hg
        have zi:IntegrableOn (fun _:ℝ=>ε) I:=
          (continuous_const.continuousOn.integrableOn_compact
            (isCompact_Icc (a:= -R) (b:=R))).mono_set Ioo_subset_Icc_self
        have E:=setIntegral_mono_on di (zi.add hqi) hI (fun y hy=>by
          change |orbD 0 u (0,y)-Real.exp qInf|≤ε+|q n y-Real.exp qInf|
          have zmem:microscopicEuclidean (0,y)∈closedBall (0:E₂) R:=by
            rw [mem_closedBall,dist_zero_right]
            have hy':|y|≤R:=abs_le.mpr ⟨hy.1.le,hy.2.le⟩
            have M:=microscopicEuclidean_norm_le (0,y)
            exact M.trans (by simpa using hy')
          have L:=ContinuousLinearMap.le_opNorm
            (fderiv ℝ (orientedMicroscopicLapse (S n) (T n) (c n)) (microscopicEuclidean (0,y))-
              fderiv ℝ h (microscopicEuclidean (0,y))) (stdBasis (0:Fin 2))
          rw [norm_stdBasis,mul_one,sub_apply,Real.norm_eq_abs] at L
          change |partialDeriv 0 (orientedMicroscopicLapse (S n) (T n) (c n)) (microscopicEuclidean (0,y))-
            partialDeriv 0 h (microscopicEuclidean (0,y))|≤_ at L
          rw [(orientedMicroscopicLapse_inward_derivatives (S n) (T n) (c n) y (hn y hy)).1,←eqD y] at L
          have L':|q n y-orbD 0 u (0,y)|≤ε:=L.trans (hg _ zmem)
          rw [abs_sub_comm] at L'
          exact (abs_sub_le (orbD 0 u (0,y)) (q n y) (Real.exp qInf)).trans (add_le_add L' le_rfl))

        change (∫y in I,d y)≤∫y in I,ε+|q n y-Real.exp qInf| at E
        have hqi' : IntegrableOn (fun y=>|q n y-Real.exp qInf|) I:=hqi
        rw [integral_add zi hqi',setIntegral_const,smul_eq_mul,mul_comm] at E
        simpa only [V] using E
      have qT:Tendsto (fun n=>∫y in I,|q n y-Real.exp qInf|) atTop (𝓝 0):=qL
      have HT:=qT.const_add (ε*V)
      rw [add_zero] at HT
      exact le_of_tendsto_of_tendsto tendsto_const_nhds HT ev
    have hz:(∫y in I,d y)=0:=by
      apply le_antisymm _ (setIntegral_nonneg hI (fun _ _=>abs_nonneg _))
      by_contra! hp
      have E:=H ((∫y in I,d y)/(2*(V+1))) (div_pos hp (by positivity))
      have E':(∫y in I,d y)*(2*(V+1))≤(∫y in I,d y)*V:=by
        calc
          _≤((∫y in I,d y)/(2*(V+1))*V)*(2*(V+1)):=mul_le_mul_of_nonneg_right E (by positivity)
          _=_:=by field_simp
      nlinarith only [E',hp,hV,mul_pos hp (show 0<V+2 by positivity)]
    have ae:d=ᵐ[volume.restrict I] fun _=>0:=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _=>abs_nonneg _) di).mp hz
    have Eq:=Measure.eqOn_open_of_ae_eq ae isOpen_Ioo dc.continuousOn continuous_const.continuousOn
    have hy:y₀∈Ioo (-R) R:=by
      dsimp [R]
      constructor <;> linarith [le_abs_self y₀,neg_abs_le y₀]
    exact sub_eq_zero.mp (abs_eq_zero.mp (Eq hy))
  exact rescaledHarmonicCauchy_contradiction us (ε:=1) zero_lt_one (Real.exp_pos qInf)
    (fun p _=>microscopicEuclidean_harmonic_lap hs hh p) H0 H1 derivative_constant

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
