/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicActualLimits
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHarmonicExhaustion
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-! # Native coordinate volume and periodization of microscopic Q

The coordinate packing sends product Lebesgue measure to Euclidean
Lebesgue measure. Positive or negative orientation preserves the
actual periodic Q and source on the physical transverse band. A
finite rectangle spanning complete periods has exactly the same
integral in each period.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function InnerProductSpace
open scoped Topology ContDiff Interval BigOperators Matrix
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def microscopicMeasureEquiv : OrbitPlane ≃ᵐ E₂ :=
  (MeasurableEquiv.finTwoArrow (α:=ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2→ℝ))

theorem microscopicMeasureEquiv_apply (p:OrbitPlane):
    microscopicMeasureEquiv p=microscopicEuclidean p:=rfl

theorem microscopicMeasureEquiv_symm_apply (z:E₂):
    microscopicMeasureEquiv.symm z=euclideanPlane z:=rfl

theorem microscopicMeasureEquiv_preserving:
    MeasurePreserving microscopicMeasureEquiv volume volume:=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

theorem microscopicEuclidean_leftInv (z:E₂):
    microscopicEuclidean (euclideanPlane z)=z:=by
  rw [←microscopicMeasureEquiv_apply,←microscopicMeasureEquiv_symm_apply]
  exact microscopicMeasureEquiv.apply_symm_apply z

theorem microscopicEuclidean_integral (f:E₂→ℝ)(U:Set E₂):
    (∫z in U,f z)=∫p in microscopicEuclidean ⁻¹' U,f (microscopicEuclidean p):=by
  rw [←microscopicMeasureEquiv_preserving.map_eq,setIntegral_map_equiv]
  rfl

theorem microscopicEuclidean_integrableOn (f:E₂→ℝ)(U:Set E₂):
    IntegrableOn f U volume↔IntegrableOn (fun p=>f (microscopicEuclidean p))
      (microscopicEuclidean ⁻¹' U) volume:=
  (microscopicMeasureEquiv_preserving.integrableOn_comp_preimage
    microscopicMeasureEquiv.measurableEmbedding).symm

def microscopicEuclideanCLM : OrbitPlane→L[ℝ]E₂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (stdBasis 0)+
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (stdBasis 1)

theorem microscopicEuclideanCLM_apply (p:OrbitPlane):
    microscopicEuclideanCLM p=microscopicEuclidean p:=by
  ext i
  fin_cases i <;> simp [microscopicEuclideanCLM,microscopicEuclidean,stdBasis]

theorem microscopicEuclidean_smooth:ContDiff ℝ ∞ microscopicEuclidean:=by
  rw [←funext microscopicEuclideanCLM_apply]
  exact microscopicEuclideanCLM.contDiff

theorem microscopic_coordinate_abs_le (z:E₂)(i:Fin 2):|z i|≤‖z‖:=by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i

theorem microscopicEuclidean_norm_le (p:OrbitPlane):‖microscopicEuclidean p‖≤|p.1|+|p.2|:=by
  rw [←microscopicEuclideanCLM_apply]
  change ‖p.1•stdBasis 0+p.2•stdBasis 1‖≤_
  exact (norm_add_le _ _).trans (by rw [norm_smul,norm_smul,norm_stdBasis,norm_stdBasis,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one])

/-- The actual Euclidean harmonic equation in the original product
coordinates, with no anisotropy introduced by packing. -/
theorem microscopicEuclidean_harmonic_lap {h:E₂→ℝ}(hs:ContDiff ℝ ∞ h)
    (hh:HarmonicOnNhd h univ)(p:OrbitPlane):lap 1 (h∘microscopicEuclidean) p=0:=by
  let Q:=h∘microscopicEuclidean
  have Qs:ContDiff ℝ ∞ Q:=hs.comp microscopicEuclidean_smooth
  have E:h=Q∘euclideanPlane:=funext fun z=>by
    change h z=h (microscopicEuclidean (euclideanPlane z))
    rw [microscopicEuclidean_leftInv]
  have P(i:Fin 2):partialDeriv i h=orbD i Q∘euclideanPlane:=by
    funext z
    rw [E]
    exact plane_partial (Qs.differentiable (by simp) _) i
  have PP(i:Fin 2):partialDeriv i (partialDeriv i h) (microscopicEuclidean p)=
      orbD i (orbD i Q) p:=by
    rw [P i,plane_partial ((orbD_smooth Qs i).differentiable (by simp) _) i,
      microscopicEuclidean_plane]
  have H:= (hh (microscopicEuclidean p) (mem_univ _)).2.self_of_nhds
  change Laplacian.laplacian h (microscopicEuclidean p)=0 at H
  rw [euclidean_laplacian_eq_partial_sum hs.contDiffAt,Fin.sum_univ_two,PP 0,PP 1] at H
  simpa only [lap,orbDD,inv_one,one_pow,one_mul,Q] using H

/-- The oriented point remains in the actual transverse band if its
second product coordinate is in the indicated transverse interval. -/
theorem orientedMicroscopic_band_map (S:Space)(c:ℝ){a b:ℝ}
    (ha:0<c+(S.μ*Real.pi)*a)(hb:c+(S.μ*Real.pi)*b<Real.pi):
    MapsTo (orientedMicroscopicOrbitPoint S c) {p:OrbitPlane|p.2∈Icc a b} microscopicPolarBand:=by
  intro p hp
  have ep:0≤S.μ*Real.pi:=(mul_pos S.μ_pos Real.pi_pos).le
  change (orientedMicroscopicOrbitPoint S c p).2∈Ioo 0 Real.pi
  rw [orientedMicroscopicOrbitPoint_snd]
  refine ⟨?_,?_⟩
  · exact ha.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hp.1 ep) _)
  · exact (add_le_add_right (mul_le_mul_of_nonneg_left hp.2 ep) _).trans_lt hb

theorem orientedMicroscopicQ_periodic (S:Space)(T:GlobalTwist S)(c x y:ℝ)
    (hy:c+(S.μ*Real.pi)*y∈Ioo 0 Real.pi):
    orientedMicroscopicOrbitQ S T c (x+2,y)=orientedMicroscopicOrbitQ S T c (x,y):=by
  unfold orientedMicroscopicOrbitQ orientedMicroscopicQ
  by_cases H:surfaceGravityProfile S (Real.pi,0)≤surfaceGravityProfile S (0,0)
  · simpa [microscopicOrient,H] using microscopicQ_periodic S T c x y hy
  · simp only [Function.comp_apply,microscopicOrient,H,ite_false,microscopicReverse_euclidean]
    have hh:=microscopicQ_periodic S T c (1-x-2) y hy
    rw [show 1-x-2+2=1-x by ring] at hh
    rw [show 1-(x+2)=1-x-2 by ring]
    exact hh.symm

theorem orientedMicroscopicSource_periodic (S:Space)(T:GlobalTwist S)(c x y:ℝ)
    (hy:c+(S.μ*Real.pi)*y∈Ioo 0 Real.pi):
    orientedMicroscopicSource S T c (microscopicEuclidean (x+2,y))=
      orientedMicroscopicSource S T c (microscopicEuclidean (x,y)):=by
  unfold orientedMicroscopicSource
  by_cases H:surfaceGravityProfile S (Real.pi,0)≤surfaceGravityProfile S (0,0)
  · simpa [microscopicOrient,H] using microscopicSource_periodic S T c x y hy
  · simp only [Function.comp_apply,microscopicOrient,H,ite_false,microscopicReverse_euclidean]
    have hh:=microscopicSource_periodic S T c (1-x-2) y hy
    rw [show 1-x-2+2=1-x by ring] at hh
    rw [show 1-(x+2)=1-x-2 by ring]
    exact hh.symm

theorem orientedMicroscopicQ_band_continuous (S:Space)(T:GlobalTwist S)(c:ℝ){a b:ℝ}
    (ha:0<c+(S.μ*Real.pi)*a)(hb:c+(S.μ*Real.pi)*b<Real.pi):
    ContinuousOn (orientedMicroscopicOrbitQ S T c) {p:OrbitPlane|p.2∈Icc a b}:=by
  rw [funext (orientedMicroscopicOrbitQ_eq S T c)]
  exact (microscopic_target_q_smooth S T).continuousOn.comp
    (orientedMicroscopicOrbitPoint_continuous S c).continuousOn (orientedMicroscopic_band_map S c ha hb)

theorem orientedMicroscopicP_band_continuous (S:Space)(T:GlobalTwist S)(c:ℝ){a b:ℝ}
    (ha:0<c+(S.μ*Real.pi)*a)(hb:c+(S.μ*Real.pi)*b<Real.pi):
    ContinuousOn (orientedMicroscopicOrbitP S T c) {p:OrbitPlane|p.2∈Icc a b}:=by
  rw [funext (orientedMicroscopicOrbitP_eq S T c)]
  exact (microscopic_target_p_smooth S T).continuousOn.comp
    (orientedMicroscopicOrbitPoint_continuous S c).continuousOn (orientedMicroscopic_band_map S c ha hb)

theorem orientedMicroscopicSource_band_continuous (S:Space)(T:GlobalTwist S)(c:ℝ){a b:ℝ}
    (ha:0<c+(S.μ*Real.pi)*a)(hb:c+(S.μ*Real.pi)*b<Real.pi):
    ContinuousOn (fun p:OrbitPlane=>orientedMicroscopicSource S T c (microscopicEuclidean p))
      {p:OrbitPlane|p.2∈Icc a b}:=by
  have H:ContinuousOn (fun p:OrbitPlane=>(S.μ*Real.pi)^2*
      microscopicPhysicalSource S T (orientedMicroscopicOrbitPoint S c p))
      {p:OrbitPlane|p.2∈Icc a b}:=
    continuousOn_const.mul ((microscopicPhysicalSource_continuousOn S T).comp
      (orientedMicroscopicOrbitPoint_continuous S c).continuousOn (orientedMicroscopic_band_map S c ha hb))
  apply H.congr
  intro p hp
  have hm:=orientedMicroscopic_band_map S c ha hb hp
  change orientedMicroscopicSource S T c (microscopicEuclidean p)=
      (S.μ*Real.pi)^2*microscopicPhysicalSource S T (orientedMicroscopicOrbitPoint S c p)
  rw [orientedMicroscopicOrbitPoint_eq] at hm ⊢
  unfold orientedMicroscopicSource
  exact microscopicSource_eq_physical S T c hm

end RadialLift

/-- Finite periodization on a genuine rectangular product-measure
window; no artificial periodic measure or implicit coordinate
normalization. -/
theorem microscopic_period_rectangle {f:OrbitPlane→ℝ}{a b:ℝ}(hab:a≤b)
    (hf:ContinuousOn f {p:OrbitPlane|p.2∈Icc a b})
    (hper:∀x y,y∈Icc a b→f (x+2,y)=f (x,y))(N:ℕ):
    (∫p in Icc (-2*(N:ℝ)) (2*(N:ℝ)) ×ˢ Icc a b,f p)=
      (2*(N:ℝ))*(∫p in Icc (0:ℝ) 2 ×ˢ Icc a b,f p):=by
  have fi (x y:ℝ):IntegrableOn f (Icc x y×ˢ Icc a b) volume:=
    (hf.mono (fun _ hp=>hp.2)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have ff (x y:ℝ)(hxy:x≤y):
      (∫p in Icc x y×ˢ Icc a b,f p)=∫u in x..y,∫v in a..b,f (u,v):=by
    have h:=fi x y
    rw [Measure.volume_eq_prod ℝ ℝ] at h ⊢
    rw [setIntegral_prod f h,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hxy]
    apply intervalIntegral.integral_congr
    intro u _
    change (∫v in Icc a b,f (u,v))=∫v in a..b,f (u,v)
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hab]
  let G:=fun x:ℝ=>∫y in a..b,f (x,y)
  have gp:Function.Periodic G 2:=by
    intro x
    unfold G
    apply intervalIntegral.integral_congr
    intro y hy
    exact hper x y (by rwa [uIcc_of_le hab] at hy)
  have gi' (x y:ℝ)(h:x≤y):IntervalIntegrable G volume x y:=by
    have H:=fi x y
    unfold IntegrableOn at H
    rw [Measure.volume_eq_prod ℝ ℝ,←Measure.prod_restrict] at H
    have H':=H.integral_prod_left
    change IntegrableOn (fun x=>∫y in Icc a b,f (x,y)) (Icc x y) volume at H'
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr
    convert H' using 1
    funext u
    unfold G
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hab]
  have gi(x y:ℝ):IntervalIntegrable G volume x y:=by
    rcases le_total x y with h|h
    · exact gi' x y h
    · exact (gi' y x h).symm
  rw [ff _ _ (by linarith [show (0:ℝ)≤N by positivity]),ff 0 2 (by norm_num)]
  change (∫x in (-2*(N:ℝ))..(2*(N:ℝ)),G x)=2*(N:ℝ)*(∫x in (0:ℝ)..2,G x)
  have H:=gp.intervalIntegral_add_zsmul_eq (2*(N:ℤ)) (-2*(N:ℝ)) gi
  have he:(-2*(N:ℝ))+(2*(N:ℤ))•(2:ℝ)=2*(N:ℝ):=by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [he,gp.intervalIntegral_add_eq (-2*(N:ℝ)) 0] at H
  simpa only [zero_add,zsmul_eq_mul,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using H

end TruthMines.Results.KerrDeSitterUniqueness
