/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicStripBounds
import all TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicStripBounds
import all TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicStripEquations
import Mathlib.Tactic

/-! # Local bounds on the selected microscopic strip

A positive lower bound on the averaging weight over each fixed
compact transverse interval converts the weighted estimates into
the local L¹ and vanishing nonnegative source/Dirichlet bounds.
The centre is chosen once, not separately for each compact
interval. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness

theorem microscopicWeight_lower {r t : ℝ} (_hr : 0≤r) (ht : t∈Icc (-r) r) :
    1≤(1+r^2)*microscopicWeight t := by
  have h : |t|≤r := abs_le.mpr ht
  have s : t^2≤r^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) h 2
  unfold microscopicWeight
  rw [←div_eq_mul_inv,le_div_iff₀ (show 0<1+t^2 by positivity),one_mul]
  linarith

private theorem microscopic_local_bound {R K:Set OrbitPlane} (hK : MeasurableSet K)
    (hR : MeasurableSet R) (hKR : K⊆R) {r : ℝ} (hr : 0≤r)
    (hband : ∀ z∈K,z.2∈Icc (-r) r) {f : OrbitPlane→ℝ}
    (hi : IntegrableOn f K volume)
    (hw : IntegrableOn (fun z=>microscopicWeight z.2*f z) R volume)
    (hn : ∀ z∈R,0≤f z) :
    (∫ z in K,f z)≤(1+r^2)*(∫ z in R,microscopicWeight z.2*f z) := by
  have L : (∫ z in K,f z)≤∫ z in K,(1+r^2)*(microscopicWeight z.2*f z) := by
    apply setIntegral_mono_on hi ((hw.mono_set hKR).const_mul _) hK
    intro z hz
    have E := mul_le_mul_of_nonneg_right (microscopicWeight_lower hr (hband z hz)) (hn z (hKR hz))
    rw [one_mul,mul_assoc] at E
    exact E
  rw [integral_const_mul] at L
  have H : (∫ z in K,microscopicWeight z.2*f z)≤∫ z in R,microscopicWeight z.2*f z := by
    apply setIntegral_mono_set hw _ hKR.eventuallySubset
    filter_upwards [ae_restrict_mem hR] with z hz
    exact mul_nonneg (microscopicWeight_pos _).le (hn z hz)
  exact L.trans (mul_le_mul_of_nonneg_left H (by positivity))

theorem microscopicPhysicalSource_periodic (S : Space) (T : GlobalTwist S) (x y : ℝ)
    (hy : y∈Ioo (0:ℝ) Real.pi) :
    microscopicPhysicalSource S T (x+2*Real.pi,y)=microscopicPhysicalSource S T (x,y) := by
  rw [microscopicPhysicalSource_eq S T hy,microscopicPhysicalSource_eq S T hy]
  have a := (energy_signed S T).px (x,y)
  have b := ((SignedPeriodic.of_reflected (regularLogV_smooth S) (regularLogV_reflected S)).derivY).px (x,y)
  change compactnessEnergy S T (x+2*Real.pi,y+0)=_ at a
  change orbD 1 (regularLogV S) (x+2*Real.pi,y+0)=_ at b
  rw [add_zero] at a b
  rw [a,b]

namespace RadialLift

theorem microscopicSource_periodic (S : Space) (T : GlobalTwist S) (c x y : ℝ)
    (hy : c+S.μ*Real.pi*y∈Ioo (0:ℝ) Real.pi) :
    microscopicSource S T c (microscopicEuclidean (x+2,y))=
      microscopicSource S T c (microscopicEuclidean (x,y)) := by
  have hz (x:ℝ) : microscopicPoint S c (microscopicEuclidean (x,y))∈microscopicPolarBand := by
    unfold microscopicPoint
    rw [microscopicEuclidean_plane]
    exact hy
  rw [microscopicSource_eq_physical S T c (hz (x+2)),microscopicSource_eq_physical S T c (hz x)]
  unfold microscopicPoint microscopicPlane
  simp only [microscopicEuclidean_plane]
  rw [show Real.pi*(x+2)=Real.pi*x+2*Real.pi by ring,microscopicPhysicalSource_periodic S T _ _ hy]

theorem microscopic_dirichlet_le_source (S : Space) (T : GlobalTwist S) (c : ℝ) (z : E₂) :
    (∑i:Fin 2,(partialDeriv i (microscopicP S T c) z)^2)≤microscopicSource S T c z := by
  unfold microscopicSource
  have h : 0≤targetPotential (actualTargetBackground S T) (microscopicPoint S c z) :=
    mul_nonneg S.Λ_pos.le (Real.exp_pos _).le
  exact le_add_of_nonneg_right (by positivity)

end RadialLift

theorem microscopic_same_centre_local_bounds {Λ J a b u v : ℝ}
    (hΛ : 0<Λ) (hJ : J≠0) (ha : 0<a) (hab : a≤b) (hb : b<Real.pi)
    (hu : a<u) (huv : u<v) (hv : v<b) :
    ∃ C>0, ∀ (S : Space) (T : GlobalTwist S), S.Λ=Λ → T.J=J →
      ∃ c∈Icc u v,
        (∫ z in microscopicRect S c a b 2,microscopicWeight z.2*
          (|microscopicP S T c (microscopicEuclidean z)|+|microscopicQ S T c (microscopicEuclidean z)|))≤C ∧
        (∫ z in microscopicRect S c a b 2,microscopicWeight z.2*
          microscopicSource S T c (microscopicEuclidean z))≤C*(S.μ*Real.pi)^2 ∧
        ∀ r≥0, (S.μ*Real.pi)*r≤u-a → (S.μ*Real.pi)*r≤b-v →
          (∫ z in Icc (0:ℝ) 2 ×ˢ Icc (-r) r,
            |microscopicP S T c (microscopicEuclidean z)|+|microscopicQ S T c (microscopicEuclidean z)|)≤(1+r^2)*C ∧
          (∫ z in Icc (0:ℝ) 2 ×ˢ Icc (-r) r,microscopicSource S T c (microscopicEuclidean z))≤
            (1+r^2)*C*(S.μ*Real.pi)^2 ∧
          (∫ z in Icc (0:ℝ) 2 ×ˢ Icc (-r) r,
            ∑i:Fin 2,(partialDeriv i (microscopicP S T c) (microscopicEuclidean z))^2)≤
            (1+r^2)*C*(S.μ*Real.pi)^2 := by
  obtain ⟨C,hC,H⟩ := microscopic_weighted_full_bounds hΛ hJ ha hab hb hu huv hv
  refine ⟨C,hC,?_⟩
  intro S T hS hT
  obtain ⟨c,hc,L,G⟩ := H S T hS hT
  refine ⟨c,hc,L,G,?_⟩
  intro r hr haR hbR
  let ell := S.μ*Real.pi
  have ep := mul_pos S.μ_pos Real.pi_pos
  let R := microscopicRect S c a b 2
  let K : Set OrbitPlane := Icc (0:ℝ) 2 ×ˢ Icc (-r) r
  have hKR : K⊆R := by
    intro z hz
    refine ⟨hz.1,?_⟩
    constructor
    · apply (div_le_iff₀ ep).2
      have M := mul_le_mul_of_nonneg_left hz.2.1 ep.le
      linarith only [M,hc.1,haR]
    · apply (le_div_iff₀ ep).2
      have M := mul_le_mul_of_nonneg_left hz.2.2 ep.le
      linarith only [M,hc.2,hbR]
  have hK : MeasurableSet K := (isClosed_Icc.prod isClosed_Icc).measurableSet
  have hR : MeasurableSet R := (isClosed_Icc.prod isClosed_Icc).measurableSet
  have band : MapsTo (microscopicPlane S c) R microscopicPolarBand := microscopic_rect_band S c ha hb
  let f := fun z:OrbitPlane=>|microscopicP S T c (microscopicEuclidean z)|+|microscopicQ S T c (microscopicEuclidean z)|
  let g := fun z:OrbitPlane=>microscopicSource S T c (microscopicEuclidean z)
  let e := fun z:OrbitPlane=>∑i:Fin 2,(partialDeriv i (microscopicP S T c) (microscopicEuclidean z))^2
  have fc : ContinuousOn f R := by
    have H := (microscopicLogDensity_continuousOn S T).comp (microscopicPlane_smooth S c).continuous.continuousOn band
    apply H.congr
    intro p hp
    unfold f microscopicLogDensity microscopicP microscopicQ microscopicPull microscopicPoint
    rw [microscopicEuclidean_plane]
    rfl
  have gc : ContinuousOn g R := by
    have H : ContinuousOn (fun p=>ell^2*microscopicPhysicalSource S T (microscopicPlane S c p)) R :=
      continuousOn_const.mul ((microscopicPhysicalSource_continuousOn S T).comp
      (microscopicPlane_smooth S c).continuous.continuousOn band)
    apply H.congr
    intro p hp
    have P : microscopicPoint S c (microscopicEuclidean p)∈microscopicPolarBand := by
      unfold microscopicPoint
      rw [microscopicEuclidean_plane]
      exact band hp
    change g p=ell^2*microscopicPhysicalSource S T (microscopicPlane S c p)
    unfold g
    rw [microscopicSource_eq_physical S T c P]
    unfold microscopicPoint
    rw [microscopicEuclidean_plane]
  have ec : ContinuousOn e R := by
    let A := actualTargetBackground S T
    have a : ContinuousOn (fun p:OrbitPlane=>∑i:Fin 2,(d S.μ i A.p p)^2) microscopicPolarBand := by
      have hps := (microscopic_target_p_smooth S T).of_le (by simp : (1:ℕ∞)≤∞)
      have f0 : ContinuousOn (dxConformal A.p) microscopicPolarBand :=
        (contDiffOn_dxConformal (k:=0) microscopicPolarBand_open hps).continuousOn
      have f1 : ContinuousOn (dyConformal A.p) microscopicPolarBand :=
        (contDiffOn_dyConformal (k:=0) microscopicPolarBand_open hps).continuousOn
      simp only [Fin.sum_univ_two,d0,d1]
      exact ((continuousOn_const.mul f0).pow 2).add (f1.pow 2)
    have H : ContinuousOn (fun p=>ell^2*∑i:Fin 2,(d S.μ i A.p (microscopicPlane S c p))^2) R :=
      continuousOn_const.mul (a.comp (microscopicPlane_smooth S c).continuous.continuousOn band)
    apply H.congr
    intro p hp
    have P : microscopicPoint S c (microscopicEuclidean p)∈microscopicPolarBand := by
      unfold microscopicPoint
      rw [microscopicEuclidean_plane]
      exact band hp
    have ps := (microscopic_target_p_smooth S T).contDiffAt (microscopicPolarBand_open.mem_nhds P)
    change e p=ell^2*∑i:Fin 2,(d S.μ i A.p (microscopicPlane S c p))^2
    unfold e microscopicP
    rw [microscopicPull_gradient S c (ps.differentiableAt (by simp))]
    unfold targetGradientDot microscopicPoint
    rw [microscopicEuclidean_plane]
    simp only [pow_two]
    rfl
  have fi : IntegrableOn f K volume := (fc.mono hKR).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have gi : IntegrableOn g K volume := (gc.mono hKR).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have ei : IntegrableOn e K volume := (ec.mono hKR).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have wc : ContinuousOn (fun z:OrbitPlane=>microscopicWeight z.2) R :=
    (microscopicWeight_continuous.comp continuous_snd).continuousOn
  have fw : IntegrableOn (fun z=>microscopicWeight z.2*f z) R volume :=
    (wc.mul fc).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have gw : IntegrableOn (fun z=>microscopicWeight z.2*g z) R volume :=
    (wc.mul gc).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have FL := microscopic_local_bound hK hR hKR hr (fun z hz=>hz.2) fi fw
    (fun z _=>by unfold f;positivity)
  have gBound := microscopic_local_bound hK hR hKR hr (fun z hz=>hz.2) gi gw
    (fun z _=>microscopicSource_nonneg S T c (microscopicEuclidean z))
  have EL : (∫ z in K,e z)≤∫ z in K,g z :=
    setIntegral_mono_on ei gi hK (fun z _=>microscopic_dirichlet_le_source S T c (microscopicEuclidean z))
  have H1 := FL.trans (mul_le_mul_of_nonneg_left L (by positivity:0≤1+r^2))
  have H2 := gBound.trans (mul_le_mul_of_nonneg_left G (by positivity:0≤1+r^2))
  have H3 : (∫ z in K,g z)≤(1+r^2)*C*ell^2 := H2.trans_eq (by ring)
  exact ⟨H1,H3,EL.trans H3⟩

end TruthMines.Results.KerrDeSitterUniqueness
