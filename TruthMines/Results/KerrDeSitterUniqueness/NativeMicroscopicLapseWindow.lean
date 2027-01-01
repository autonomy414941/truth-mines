/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicLapseOrientation
import all TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicStripBounds
import all TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicStripEquations
import all TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicLapseOrientation
import Mathlib.Tactic

/-! # The same microscopic windows after orientation

Longitudinal reversal preserves an integral over a full period
for every continuous transverse weight. This applies to the actual
logarithms and the nonnegative q-source, not merely to an abstract
finite bound. The oriented lapse potential is pointwise dominated
by twice that source. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators Interval Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness

private theorem strip_integrable {f : OrbitPlane→ℝ} {a b : ℝ}
    (hf : ContinuousOn f {p:OrbitPlane | p.2∈Icc a b}) (x y : ℝ) :
    IntegrableOn f (Icc x y ×ˢ Icc a b) volume :=
  (hf.mono (fun _ hp=>hp.2)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private theorem strip_fubini {f : OrbitPlane→ℝ} {a b x y : ℝ} (hab : a≤b) (hxy : x≤y)
    (hf : ContinuousOn f {p:OrbitPlane | p.2∈Icc a b}) :
    (∫ p in Icc x y ×ˢ Icc a b,f p)=∫ u in x..y,∫ v in a..b,f (u,v) := by
  have h := strip_integrable hf x y
  rw [Measure.volume_eq_prod ℝ ℝ] at h ⊢
  rw [setIntegral_prod f h,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hxy]
  apply intervalIntegral.integral_congr
  intro u _
  change (∫ v in Icc a b,f (u,v))=∫ v in a..b,f (u,v)
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hab]

/-- Reversing the unit interval orientation preserves the integral
over a complete reflected period. No integrals across a singular
axis are used. -/
theorem microscopic_full_integral_reverse {a b : ℝ} (hab : a≤b) (f : OrbitPlane→ℝ)
    (hf : ContinuousOn f {p:OrbitPlane | p.2∈Icc a b})
    (hperiod : ∀ x y, y∈Icc a b → f (x+2,y)=f (x,y)) :
    (∫ p in Icc (0:ℝ) 2 ×ˢ Icc a b,f (1-p.1,p.2))=
      ∫ p in Icc (0:ℝ) 2 ×ˢ Icc a b,f p := by
  have hg : ContinuousOn (fun p:OrbitPlane=>f (1-p.1,p.2)) {p:OrbitPlane | p.2∈Icc a b} :=
    hf.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn (fun _ h=>h)
  rw [strip_fubini hab (by norm_num : (0:ℝ)≤2) hg,strip_fubini hab (by norm_num : (0:ℝ)≤2) hf]
  let G := fun x:ℝ=>∫ y in a..b,f (x,y)
  change (∫ x in (0:ℝ)..2,G (1-x))=∫ x in (0:ℝ)..2,G x
  have gi (x y : ℝ) (h : x≤y) : IntervalIntegrable G volume x y := by
    have H := strip_integrable hf x y
    unfold IntegrableOn at H
    rw [Measure.volume_eq_prod ℝ ℝ,←Measure.prod_restrict] at H
    have hG := H.integral_prod_left
    change IntegrableOn (fun x=>∫ y in Icc a b,f (x,y)) (Icc x y) volume at hG
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr
    convert hG using 1
    funext u
    unfold G
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hab]
  have per (x : ℝ) : G (x+2)=G x := by
    unfold G
    apply intervalIntegral.integral_congr
    intro y hy
    exact hperiod x y (by rwa [uIcc_of_le hab] at hy)
  have E : (∫ x in (0:ℝ)..2,G (1-x))=∫ x in (-1:ℝ)..1,G x := by
    simpa only [show (1:ℝ)-2= -1 by norm_num,sub_zero] using
      intervalIntegral.integral_comp_sub_left (f:=G) (a:=0) (b:=2) (1:ℝ)
  rw [E,←intervalIntegral.integral_add_adjacent_intervals (gi (-1) 0 (by norm_num)) (gi 0 1 (by norm_num)),
    ←intervalIntegral.integral_add_adjacent_intervals (gi 0 1 (by norm_num)) (gi 1 2 (by norm_num))]
  have H : (∫ x in (-1:ℝ)..0,G x)=∫ x in (1:ℝ)..2,G x := by
    simpa only [per,show (-1:ℝ)+2=1 by norm_num,zero_add] using
      intervalIntegral.integral_comp_add_right (f:=G) (a:= -1) (b:=0) (2:ℝ)
  rw [H]
  ring

private theorem microscopic_strip_map (S : Space) (c : ℝ) {a b : ℝ}
    (ha : 0<c+(S.μ*Real.pi)*a) (hb : c+(S.μ*Real.pi)*b<Real.pi) :
    MapsTo (microscopicPlane S c) {p:OrbitPlane | p.2∈Icc a b} microscopicPolarBand := by
  intro p hp
  change c+(S.μ*Real.pi)*p.2∈Ioo (0:ℝ) Real.pi
  have ep := (mul_pos S.μ_pos Real.pi_pos).le
  have hlo := mul_le_mul_of_nonneg_left hp.1 ep
  have hhi := mul_le_mul_of_nonneg_left hp.2 ep
  exact ⟨by linarith,by linarith⟩

/-- Both weighted windows and ordinary compact transverse windows
are unchanged by making the larger gravity the first endpoint. -/
theorem orientedMicroscopicLog_integral (S : Space) (T : GlobalTwist S) (c : ℝ)
    {a b : ℝ} (hab : a≤b) (ha : 0<c+(S.μ*Real.pi)*a)
    (hb : c+(S.μ*Real.pi)*b<Real.pi) (w : ℝ→ℝ) (hw : Continuous w) :
    (∫ p in Icc (0:ℝ) 2 ×ˢ Icc a b,w p.2*
      (|orientedMicroscopicP S T c (microscopicEuclidean p)|+|orientedMicroscopicQ S T c (microscopicEuclidean p)|))=
      ∫ p in Icc (0:ℝ) 2 ×ˢ Icc a b,w p.2*
        (|microscopicP S T c (microscopicEuclidean p)|+|microscopicQ S T c (microscopicEuclidean p)|) := by
  by_cases H:surfaceGravityProfile S (Real.pi,0)≤surfaceGravityProfile S (0,0)
  · simp [orientedMicroscopicP,orientedMicroscopicQ,microscopicOrient,H]
  · let f := fun p:OrbitPlane=>w p.2*microscopicLogDensity S T (microscopicPlane S c p)
    have hf : ContinuousOn f {p:OrbitPlane | p.2∈Icc a b} :=
      (hw.comp continuous_snd).continuousOn.mul
        ((microscopicLogDensity_continuousOn S T).comp (microscopicPlane_smooth S c).continuous.continuousOn
          (microscopic_strip_map S c ha hb))
    have he (x y : ℝ) : f (x,y)=w y*(|microscopicP S T c (microscopicEuclidean (x,y))|+
        |microscopicQ S T c (microscopicEuclidean (x,y))|) := by
      unfold f microscopicLogDensity microscopicP microscopicQ microscopicPull microscopicPoint
      rw [microscopicEuclidean_plane]
    have hp (x y : ℝ) (hy : y∈Icc a b) : f (x+2,y)=f (x,y) := by
      have H' := microscopic_strip_map S c ha hb (show (x,y)∈{p:OrbitPlane | p.2∈Icc a b} from hy)
      change c+(S.μ*Real.pi)*y∈Ioo (0:ℝ) Real.pi at H'
      rw [he,he,microscopicP_periodic S T c x y H',microscopicQ_periodic S T c x y H']
    have E := microscopic_full_integral_reverse hab f hf hp
    convert E using 1 <;> apply integral_congr_ae <;> filter_upwards with p
    · rcases p with ⟨x,y⟩
      rw [he]
      simp [orientedMicroscopicP,orientedMicroscopicQ,microscopicOrient,H,microscopicReverse_euclidean]
    · exact (he p.1 p.2).symm

theorem orientedMicroscopicSource_integral (S : Space) (T : GlobalTwist S) (c : ℝ)
    {a b : ℝ} (hab : a≤b) (ha : 0<c+(S.μ*Real.pi)*a)
    (hb : c+(S.μ*Real.pi)*b<Real.pi) (w : ℝ→ℝ) (hw : Continuous w) :
    (∫ p in Icc (0:ℝ) 2 ×ˢ Icc a b,w p.2*orientedMicroscopicSource S T c (microscopicEuclidean p))=
      ∫ p in Icc (0:ℝ) 2 ×ˢ Icc a b,w p.2*microscopicSource S T c (microscopicEuclidean p) := by
  by_cases H:surfaceGravityProfile S (Real.pi,0)≤surfaceGravityProfile S (0,0)
  · simp [orientedMicroscopicSource,microscopicOrient,H]
  · let f := fun p:OrbitPlane=>w p.2*((S.μ*Real.pi)^2*microscopicPhysicalSource S T (microscopicPlane S c p))
    have hf : ContinuousOn f {p:OrbitPlane | p.2∈Icc a b} :=
      (hw.comp continuous_snd).continuousOn.mul (continuousOn_const.mul
        ((microscopicPhysicalSource_continuousOn S T).comp (microscopicPlane_smooth S c).continuous.continuousOn
          (microscopic_strip_map S c ha hb)))
    have he (x y : ℝ) (hy : y∈Icc a b) : f (x,y)=w y*microscopicSource S T c (microscopicEuclidean (x,y)) := by
      have hp := microscopic_strip_map S c ha hb (show (x,y)∈{p:OrbitPlane | p.2∈Icc a b} from hy)
      rw [microscopicSource_eq_physical S T c (by simpa only [microscopicPoint,microscopicEuclidean_plane] using hp)]
      rfl
    have hp (x y : ℝ) (hy : y∈Icc a b) : f (x+2,y)=f (x,y) := by
      have H' := microscopic_strip_map S c ha hb (show (x,y)∈{p:OrbitPlane | p.2∈Icc a b} from hy)
      change c+(S.μ*Real.pi)*y∈Ioo (0:ℝ) Real.pi at H'
      unfold f microscopicPlane
      rw [show Real.pi*(x+2)=Real.pi*x+2*Real.pi by ring,microscopicPhysicalSource_periodic S T _ _ H']
    have E := microscopic_full_integral_reverse hab f hf hp
    have Hm := ae_restrict_mem (μ:=volume) (isClosed_Icc.prod isClosed_Icc :
      IsClosed (Icc (0:ℝ) 2 ×ˢ Icc a b)).measurableSet
    convert E using 1 <;> apply integral_congr_ae <;> filter_upwards [Hm] with p hp
    · rw [he _ _ hp.2]
      rcases p with ⟨x,y⟩
      simp [orientedMicroscopicSource,microscopicOrient,H,microscopicReverse_euclidean]
    · exact (he p.1 p.2 hp.2).symm

namespace RadialLift

theorem microscopicLapsePotential_le_source (S : Space) (T : GlobalTwist S) (c : ℝ) (z : E₂) :
    microscopicLapsePotential S T c z≤2*microscopicSource S T c z := by
  have H := actualTargetPotential_eq S T (microscopicPoint S c z)
  rw [microscopicLapsePotential_eq,←show 2*(S.μ*Real.pi)^2*targetPotential (actualTargetBackground S T) (microscopicPoint S c z)=
      2*(S.μ*Real.pi)^2*S.Λ*Real.exp (2*S.a (microscopicPoint S c z)) by rw [H];ring]
  unfold microscopicSource
  have a : 0≤∑i:Fin 2,(partialDeriv i (microscopicP S T c) z)^2 :=
    Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have b : 0≤(S.μ*Real.pi)^2*(∑i:Fin 2,(targetB S.μ (actualTargetBackground S T) i (microscopicPoint S c z))^2) :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  linarith

theorem orientedMicroscopicPotential_le_source (S : Space) (T : GlobalTwist S) (c : ℝ) (z : E₂) :
    orientedMicroscopicPotential S T c z≤2*orientedMicroscopicSource S T c z :=
  microscopicLapsePotential_le_source S T c (microscopicOrient S z)

private theorem microscopicReverse_laplacianOn {f : E₂→ℝ} {D : Set E₂} (hD : IsOpen D)
    (hf : ContDiffOn ℝ ∞ f D) {z : E₂} (hz : microscopicReverse z∈D) :
    Δ (f∘microscopicReverse) z=Δ f (microscopicReverse z) := by
  have hs := hf.contDiffAt (hD.mem_nhds hz)
  have hc := hs.comp z microscopicReverse_smooth.contDiffAt
  rw [euclidean_laplacian_eq_partial_sum hc,euclidean_laplacian_eq_partial_sum hs]
  apply Finset.sum_congr rfl
  intro i _
  have E : partialDeriv i (f∘microscopicReverse)=ᶠ[𝓝 z]
      fun z=>normalSign i*(partialDeriv i f ∘ microscopicReverse) z := by
    filter_upwards [(hD.preimage microscopicReverse_smooth.continuous).mem_nhds hz] with w hw
    exact microscopicReverse_partial ((hf.contDiffAt (hD.mem_nhds hw)).differentiableAt (by simp)) i
  have hd : ContDiffAt ℝ ∞ (partialDeriv i f) (microscopicReverse z) :=
    (hs.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have H := congrArg (fun A:E₂→L[ℝ]ℝ=>A (stdBasis i)) E.fderiv_eq
  change partialDeriv i (partialDeriv i (f∘microscopicReverse)) z=
    partialDeriv i (fun z=>normalSign i*(partialDeriv i f ∘ microscopicReverse) z) z at H
  rw [H]
  have C : partialDeriv i (fun z=>normalSign i*(partialDeriv i f ∘ microscopicReverse) z) z=
      normalSign i*partialDeriv i (partialDeriv i f ∘ microscopicReverse) z := by
    change fderiv ℝ (fun w=>normalSign i*(partialDeriv i f ∘ microscopicReverse) w) z (stdBasis i)=
      normalSign i*fderiv ℝ (partialDeriv i f ∘ microscopicReverse) z (stdBasis i)
    rw [(((hd.comp z microscopicReverse_smooth.contDiffAt).differentiableAt (by simp)).hasFDerivAt.const_mul _).fderiv]
    rfl
  rw [C,microscopicReverse_partial (hd.differentiableAt (by simp)) i]
  fin_cases i <;> simp [normalSign]

theorem orientedMicroscopic_q_equation (S : Space) (T : GlobalTwist S) (c : ℝ)
    {z : E₂} (hz : microscopicPoint S c z∈microscopicPolarBand) :
    -(Δ (orientedMicroscopicQ S T c) z)=orientedMicroscopicSource S T c z := by
  unfold orientedMicroscopicQ orientedMicroscopicSource
  by_cases H:surfaceGravityProfile S (Real.pi,0)≤surfaceGravityProfile S (0,0)
  · have E : microscopicOrient S=id := funext fun w=>by simp [microscopicOrient,H]
    rw [E,Function.comp_id,Function.comp_id]
    exact microscopic_q_equation S T c hz
  · have E : microscopicOrient S=microscopicReverse := funext fun w=>by simp [microscopicOrient,H]
    rw [E]
    simp only [Function.comp_apply]
    have h : microscopicPoint S c (microscopicReverse z)∈microscopicPolarBand := by
      change (microscopicPoint S c (microscopicReverse z)).2∈Ioo (0:ℝ) Real.pi
      unfold microscopicPoint microscopicPlane
      rw [microscopicReverse_coords]
      exact hz
    have hO := microscopicPolarBand_open.preimage (microscopicPoint_smooth S c).continuous
    have hs : ContDiffOn ℝ ∞ (microscopicQ S T c) (microscopicPoint S c ⁻¹' microscopicPolarBand) :=
      microscopicPull_smoothOn S c (microscopic_target_q_smooth S T)
    rw [microscopicReverse_laplacianOn hO hs h]
    exact microscopic_q_equation S T c h

/-- The reflected orientation preserves the genuine Dirichlet
density of the first logarithmic field. -/
theorem orientedMicroscopicP_gradient_eq (S : Space) (T : GlobalTwist S) (c : ℝ)
    {z : E₂} (hz : microscopicPoint S c z∈microscopicPolarBand) :
    (∑i:Fin 2,(partialDeriv i (orientedMicroscopicP S T c) z)^2)=
      ∑i:Fin 2,(partialDeriv i (microscopicP S T c) (microscopicOrient S z))^2 := by
  unfold orientedMicroscopicP
  by_cases H:surfaceGravityProfile S (Real.pi,0)≤surfaceGravityProfile S (0,0)
  · have E : microscopicOrient S=id := funext fun w=>by simp [microscopicOrient,H]
    rw [E,Function.comp_id,id_eq]
  · have E : microscopicOrient S=microscopicReverse := funext fun w=>by simp [microscopicOrient,H]
    rw [E]
    have h : microscopicPoint S c (microscopicReverse z)∈microscopicPolarBand := by
      change (microscopicPoint S c (microscopicReverse z)).2∈Ioo (0:ℝ) Real.pi
      unfold microscopicPoint microscopicPlane
      rw [microscopicReverse_coords]
      exact hz
    have hO := microscopicPolarBand_open.preimage (microscopicPoint_smooth S c).continuous
    have hs : ContDiffOn ℝ ∞ (microscopicP S T c) (microscopicPoint S c ⁻¹' microscopicPolarBand) :=
      microscopicPull_smoothOn S c (microscopic_target_p_smooth S T)
    have hd := (hs.contDiffAt (hO.mem_nhds h)).differentiableAt (by simp)
    apply Finset.sum_congr rfl
    intro i _
    rw [microscopicReverse_partial hd i]
    fin_cases i <;> simp [normalSign]

theorem orientedMicroscopicDirichlet_le_source (S : Space) (T : GlobalTwist S) (c : ℝ)
    {z : E₂} (hz : microscopicPoint S c z∈microscopicPolarBand) :
    (∑i:Fin 2,(partialDeriv i (orientedMicroscopicP S T c) z)^2)≤orientedMicroscopicSource S T c z := by
  rw [orientedMicroscopicP_gradient_eq S T c hz]
  unfold orientedMicroscopicSource microscopicSource
  have h : 0≤targetPotential (actualTargetBackground S T) (microscopicPoint S c (microscopicOrient S z)) :=
    mul_nonneg S.Λ_pos.le (Real.exp_pos _).le
  apply le_add_of_nonneg_right
  exact mul_nonneg (sq_nonneg _) (add_nonneg (Finset.sum_nonneg (fun _ _=>sq_nonneg _)) h)

end RadialLift
end TruthMines.Results.KerrDeSitterUniqueness
