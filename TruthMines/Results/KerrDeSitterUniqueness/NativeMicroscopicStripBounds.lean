/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicStripEquations
import all TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicStripEquations
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCompactnessIntegralInterior
import Mathlib.Tactic

/-! # Same-centre weighted rescaled bounds

The real rescaled target fields on a full reflected period share
one selected centre. Their weighted logarithmic L¹ integral is
uniform, and the nonnegative rescaled source (including the true
Dirichlet energy) is bounded by a constant times ell². A fixed
compact transverse interval inherits the local bounds because
the weight is bounded below there. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators Interval
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness

def microscopicLogDensity (S : Space) (T : GlobalTwist S) (p : OrbitPlane) : ℝ :=
  |(actualTargetBackground S T).p p|+|(actualTargetBackground S T).q p|

def microscopicPhysicalSource (S : Space) (T : GlobalTwist S) (p : OrbitPlane) : ℝ :=
  let A := actualTargetBackground S T
  targetGradientDot S.μ A.p A.p p+(∑i:Fin 2,(targetB S.μ A i p)^2)+targetPotential A p

private theorem targetDot_conformal (μ : ℝ) (f g : OrbitPlane→ℝ) (p : OrbitPlane) :
    targetGradientDot μ f g p=conformalDot μ f g p := by
  rw [dot_eq_dsum]
  rfl

theorem microscopicDensity_split (S : Space) (T : GlobalTwist S) (p : OrbitPlane) :
    compactnessInteriorDensity S T p=microscopicLogDensity S T p+microscopicPhysicalSource S T p := by
  unfold compactnessInteriorDensity microscopicLogDensity microscopicPhysicalSource
  dsimp only
  rw [targetDot_conformal]
  ring

theorem microscopicPhysicalSource_nonneg (S : Space) (T : GlobalTwist S) (p : OrbitPlane) :
    0≤microscopicPhysicalSource S T p := by
  let A := actualTargetBackground S T
  have L : 0≤targetPotential A p := mul_nonneg S.Λ_pos.le (Real.exp_pos _).le
  change 0≤targetGradientDot S.μ A.p A.p p+(∑i:Fin 2,(targetB S.μ A i p)^2)+targetPotential A p
  unfold targetGradientDot
  simp only [Fin.sum_univ_two]
  rw [←pow_two,←pow_two]
  positivity

private theorem microscopicPhysicalSource_eq (S : Space) (T : GlobalTwist S) {p : OrbitPlane}
    (hp : p∈microscopicPolarBand) :
    microscopicPhysicalSource S T p = compactnessEnergy S T p+
      2*(Real.cos p.2/Real.sin p.2)*orbD 1 (regularLogV S) p+(Real.cos p.2/Real.sin p.2)^2 := by
  have E := interior_density_eq S T hp
  rw [microscopicDensity_split] at E
  have L : microscopicLogDensity S T p =
      |regularLogV S p+Real.log (Real.sin p.2)|+
      |regularLogV S p+Real.log (Real.sin p.2)+S.a p| := by
    unfold microscopicLogDensity
    rw [show (actualTargetBackground S T).q p=(actualTargetBackground S T).p p+S.a p from rfl,
      log_target_eq S T hp]
  rw [L] at E
  unfold compactnessEnergy conformalDot
  simp only [show dxConformal=orbD 0 from rfl,show dyConformal=orbD 1 from rfl]
  linarith only [E]

theorem microscopicLogDensity_continuousOn (S : Space) (T : GlobalTwist S) :
    ContinuousOn (microscopicLogDensity S T) microscopicPolarBand :=
  (microscopic_target_p_smooth S T).continuousOn.abs.add
    (microscopic_target_q_smooth S T).continuousOn.abs

theorem microscopicPhysicalSource_continuousOn (S : Space) (T : GlobalTwist S) :
    ContinuousOn (microscopicPhysicalSource S T) microscopicPolarBand := by
  have co : ContinuousOn (fun p:OrbitPlane=>Real.cos p.2) microscopicPolarBand :=
    (Real.continuous_cos.comp continuous_snd).continuousOn
  have si : ContinuousOn (fun p:OrbitPlane=>Real.sin p.2) microscopicPolarBand :=
    (Real.continuous_sin.comp continuous_snd).continuousOn
  have cot := co.div si (fun p hp=>(Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne')
  apply ContinuousOn.congr (((compactnessEnergy_smooth S T).continuous.continuousOn.add
    ((continuousOn_const.mul cot).mul (orbD_smooth (regularLogV_smooth S) 1).continuous.continuousOn)).add
    (cot.pow 2))
  intro p hp
  exact microscopicPhysicalSource_eq S T hp

private theorem signed_pi_reflect {f : OrbitPlane→ℝ} {s : ℝ} (h : SignedPeriodic f 1 s)
    (x y : ℝ) : f (2*Real.pi-x,y)=f (x,y) := by
  have E := h.px (-x,y)
  change f (-x+2*Real.pi,y+0)=f (-x,y) at E
  rw [add_zero,show -x+2*Real.pi=2*Real.pi-x by ring] at E
  rw [E,h.signX,one_mul]

theorem microscopicLogDensity_reflect (S : Space) (T : GlobalTwist S) (x y : ℝ)
    (hy : y∈Ioo (0:ℝ) Real.pi) :
    microscopicLogDensity S T (2*Real.pi-x,y)=microscopicLogDensity S T (x,y) := by
  unfold microscopicLogDensity
  rw [show (actualTargetBackground S T).q (2*Real.pi-x,y)=
    (actualTargetBackground S T).p (2*Real.pi-x,y)+S.a (2*Real.pi-x,y) from rfl,
    show (actualTargetBackground S T).q (x,y)=(actualTargetBackground S T).p (x,y)+S.a (x,y) from rfl]
  rw [log_target_eq S T hy,log_target_eq S T hy]
  rw [(regularLogV_reflected S x y).2.1,(S.a_reflected x y).2.1]

theorem microscopicPhysicalSource_reflect (S : Space) (T : GlobalTwist S) (x y : ℝ)
    (hy : y∈Ioo (0:ℝ) Real.pi) :
    microscopicPhysicalSource S T (2*Real.pi-x,y)=microscopicPhysicalSource S T (x,y) := by
  rw [microscopicPhysicalSource_eq S T hy,microscopicPhysicalSource_eq S T hy]
  rw [signed_pi_reflect (energy_signed S T) x y,
    signed_pi_reflect (by
      simpa only using (SignedPeriodic.of_reflected (regularLogV_smooth S)
        (regularLogV_reflected S)).derivY : SignedPeriodic (orbD 1 (regularLogV S)) 1 (-1)) x y]

namespace RadialLift

def microscopicEuclidean (p : OrbitPlane) : E₂ := WithLp.toLp 2 ![p.1,p.2]

theorem microscopicEuclidean_plane (p : OrbitPlane) :
    euclideanPlane (microscopicEuclidean p)=p := by
  rcases p with ⟨x,y⟩
  rfl

theorem microscopicP_periodic (S : Space) (T : GlobalTwist S) (c : ℝ)
    (x y : ℝ) (hy : c+(S.μ*Real.pi)*y∈Ioo (0:ℝ) Real.pi) :
    microscopicP S T c (microscopicEuclidean (x+2,y))=microscopicP S T c (microscopicEuclidean (x,y)) := by
  unfold microscopicP microscopicPull microscopicPoint
  simp only [microscopicEuclidean_plane]
  unfold microscopicPlane
  rw [log_target_eq S T hy,log_target_eq S T hy]
  have H := reflected_periodicX (regularLogV_reflected S) (Real.pi*x,c+S.μ*Real.pi*y)
  change regularLogV S (Real.pi*x+2*Real.pi,c+S.μ*Real.pi*y+0)=_ at H
  rw [add_zero,show Real.pi*x+2*Real.pi=Real.pi*(x+2) by ring] at H
  rw [H]

theorem microscopicQ_periodic (S : Space) (T : GlobalTwist S) (c : ℝ)
    (x y : ℝ) (hy : c+(S.μ*Real.pi)*y∈Ioo (0:ℝ) Real.pi) :
    microscopicQ S T c (microscopicEuclidean (x+2,y))=microscopicQ S T c (microscopicEuclidean (x,y)) := by
  change microscopicP S T c (microscopicEuclidean (x+2,y))+S.a (microscopicPoint S c (microscopicEuclidean (x+2,y)))=
    microscopicP S T c (microscopicEuclidean (x,y))+S.a (microscopicPoint S c (microscopicEuclidean (x,y)))
  rw [microscopicP_periodic S T c x y hy]
  unfold microscopicPoint microscopicPlane
  simp only [microscopicEuclidean_plane]
  have H := reflected_periodicX S.a_reflected (Real.pi*x,c+S.μ*Real.pi*y)
  change S.a (Real.pi*x+2*Real.pi,c+S.μ*Real.pi*y+0)=_ at H
  rw [add_zero,show Real.pi*x+2*Real.pi=Real.pi*(x+2) by ring] at H
  rw [H]

theorem microscopicSource_eq_physical (S : Space) (T : GlobalTwist S) (c : ℝ)
    {z : E₂} (hz : microscopicPoint S c z∈microscopicPolarBand) :
    microscopicSource S T c z=(S.μ*Real.pi)^2*microscopicPhysicalSource S T (microscopicPoint S c z) := by
  have s := (microscopic_target_p_smooth S T).contDiffAt (microscopicPolarBand_open.mem_nhds hz)
  have E := microscopicPull_gradient S c (s.differentiableAt (by simp))
  unfold microscopicSource microscopicP microscopicPhysicalSource
  rw [E]
  ring

end RadialLift

def microscopicRect (S : Space) (c a b k : ℝ) : Set OrbitPlane :=
  Icc 0 k ×ˢ Icc ((a-c)/(S.μ*Real.pi)) ((b-c)/(S.μ*Real.pi))

private theorem microscopic_rect_band (S : Space) (c : ℝ) {a b k : ℝ}
    (ha : 0<a) (hb : b<Real.pi) :
    MapsTo (microscopicPlane S c) (microscopicRect S c a b k) microscopicPolarBand := by
  intro z hz
  let ell := S.μ*Real.pi
  have ep : 0<ell := mul_pos S.μ_pos Real.pi_pos
  have lo := (div_le_iff₀ ep).1 hz.2.1
  have hi := (le_div_iff₀ ep).1 hz.2.2
  change c+ell*z.2∈Ioo (0:ℝ) Real.pi
  constructor <;> linarith

private theorem microscopic_integrable (S : Space) (c : ℝ) {a b k : ℝ}
    (ha : 0<a) (hb : b<Real.pi) {F : OrbitPlane→ℝ}
    (hF : ContinuousOn F microscopicPolarBand) :
    IntegrableOn (fun z=>microscopicWeight z.2*F (microscopicPlane S c z)) (microscopicRect S c a b k) volume := by
  have cont : ContinuousOn (F∘microscopicPlane S c) (microscopicRect S c a b k) :=
    hF.comp (microscopicPlane_smooth S c).continuous.continuousOn (microscopic_rect_band S c (k:=k) ha hb)
  exact ((microscopicWeight_continuous.comp continuous_snd).continuousOn.mul cont).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

private theorem microscopic_fubini (S : Space) (c a b k : ℝ) (hk : 0≤k) (hab : a≤b)
    {F : OrbitPlane→ℝ} (hF : IntegrableOn F (microscopicRect S c a b k) volume) :
    (∫ z in microscopicRect S c a b k,F z)=
      ∫ x in (0:ℝ)..k,∫ y in (a-c)/(S.μ*Real.pi)..(b-c)/(S.μ*Real.pi), F (x,y) := by
  have ep := mul_pos S.μ_pos Real.pi_pos
  unfold microscopicRect at hF ⊢
  rw [Measure.volume_eq_prod ℝ ℝ] at hF ⊢
  rw [setIntegral_prod F hF,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hk]
  apply intervalIntegral.integral_congr
  intro x hx
  change (∫ y in Icc ((a-c)/(S.μ*Real.pi)) ((b-c)/(S.μ*Real.pi)),F (x,y))=_
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (sub_le_sub_right hab c) ep.le)]

private theorem microscopic_half_eq (S : Space) (c : ℝ) {a b : ℝ}
    (ha : 0<a) (hab : a≤b) (hb : b<Real.pi) {F : OrbitPlane→ℝ}
    (hF : ContinuousOn F microscopicPolarBand) :
    (∫ z in microscopicRect S c a b 1,microscopicWeight z.2*F (microscopicPlane S c z))=
    microscopicWeightedIntegral S c a b F :=
  microscopic_fubini S c a b 1 zero_le_one hab (microscopic_integrable S c ha hb hF)

private theorem microscopic_full_eq_twice (S : Space) (c : ℝ) {a b : ℝ}
    (ha : 0<a) (hab : a≤b) (hb : b<Real.pi) {F : OrbitPlane→ℝ}
    (hF : ContinuousOn F microscopicPolarBand)
    (hre : ∀ x y, y∈Ioo (0:ℝ) Real.pi → F (2*Real.pi-x,y)=F (x,y)) :
    (∫ z in microscopicRect S c a b 2,microscopicWeight z.2*F (microscopicPlane S c z))=
      2*(∫ z in microscopicRect S c a b 1,microscopicWeight z.2*F (microscopicPlane S c z)) := by
  let lo := (a-c)/(S.μ*Real.pi)
  let hi := (b-c)/(S.μ*Real.pi)
  have hle : lo≤hi := div_le_div_of_nonneg_right (sub_le_sub_right hab c) (mul_pos S.μ_pos Real.pi_pos).le
  let f := fun z:OrbitPlane=>microscopicWeight z.2*F (microscopicPlane S c z)
  have hf : IntegrableOn f (microscopicRect S c a b 2) volume :=
    microscopic_integrable S c ha hb hF
  have hf1 : IntegrableOn f (microscopicRect S c a b 1) volume :=
    microscopic_integrable S c ha hb hF
  rw [microscopic_fubini S c a b 2 (by norm_num) hab hf,
    microscopic_fubini S c a b 1 zero_le_one hab hf1]
  let G (x:ℝ) := ∫ y in lo..hi,f (x,y)
  change (∫ x in (0:ℝ)..2,G x)=2*(∫ x in (0:ℝ)..1,G x)
  unfold microscopicRect IntegrableOn at hf
  rw [Measure.volume_eq_prod ℝ ℝ,←Measure.prod_restrict] at hf
  have gi : IntegrableOn G (Icc (0:ℝ) 2) volume := by
    have H := hf.integral_prod_left
    change IntegrableOn (fun x=>∫ y in Icc lo hi,f (x,y)) _ _ at H
    have E : G=fun x=>∫ y in Icc lo hi,f (x,y) := by
      funext x
      unfold G
      rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hle]
    rwa [E]
  have i01 : IntervalIntegrable G volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (gi.mono_set (Icc_subset_Icc le_rfl (by norm_num)))
  have i12 : IntervalIntegrable G volume 1 2 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr (gi.mono_set (Icc_subset_Icc zero_le_one le_rfl))
  have refl (x:ℝ) : G (2-x)=G x := by
    unfold G
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hle] at hy
    have ep : 0<S.μ*Real.pi := mul_pos S.μ_pos Real.pi_pos
    have lo' := (div_le_iff₀ ep).1 hy.1
    have hi' := (le_div_iff₀ ep).1 hy.2
    have hy' : c+S.μ*Real.pi*y∈Ioo (0:ℝ) Real.pi := by constructor <;> linarith
    change microscopicWeight y*F (Real.pi*(2-x),c+S.μ*Real.pi*y)=
      microscopicWeight y*F (Real.pi*x,c+S.μ*Real.pi*y)
    rw [show Real.pi*(2-x)=2*Real.pi-Real.pi*x by ring,hre _ _ hy']
  have E : (∫ x in (1:ℝ)..2,G x)=∫ x in (0:ℝ)..1,G x := by
    have H := intervalIntegral.integral_comp_sub_left (f:=G) (a:=0) (b:=1) (2:ℝ)
    simp only [refl] at H
    norm_num at H
    exact H.symm
  rw [←intervalIntegral.integral_add_adjacent_intervals i01 i12,E]
  ring

theorem microscopic_weighted_full_bounds {Λ J a b u v : ℝ}
    (hΛ : 0<Λ) (hJ : J≠0) (ha : 0<a) (hab : a≤b) (hb : b<Real.pi)
    (hu : a<u) (huv : u<v) (hv : v<b) :
    ∃ C>0, ∀ (S : Space) (T : GlobalTwist S), S.Λ=Λ → T.J=J →
      ∃ c∈Icc u v,
      (∫ z in microscopicRect S c a b 2,microscopicWeight z.2*
        (|microscopicP S T c (microscopicEuclidean z)|+|microscopicQ S T c (microscopicEuclidean z)|))≤C ∧
      (∫ z in microscopicRect S c a b 2,microscopicWeight z.2*
        microscopicSource S T c (microscopicEuclidean z))≤C*(S.μ*Real.pi)^2 := by
  obtain ⟨C,hC,H⟩ := microscopicActualCentre_select hΛ hJ ha hab hb hu huv hv
  refine ⟨2*(Real.pi⁻¹*C),by positivity,?_⟩
  intro S T hS hT
  obtain ⟨c,hc,hm⟩ := H S T hS hT
  let F := compactnessInteriorDensity S T
  let L := microscopicLogDensity S T
  let G := microscopicPhysicalSource S T
  let R := Icc (0:ℝ) Real.pi ×ˢ Icc a b
  let ell := S.μ*Real.pi
  have ep : 0<ell := mul_pos S.μ_pos Real.pi_pos
  have rs : R⊆microscopicPolarBand := fun p hp=>⟨ha.trans_le hp.2.1,hp.2.2.trans_lt hb⟩
  have wc : Continuous (fun p:OrbitPlane=>microscopicCentreWeight ell c p.2) :=
    (microscopicCentreWeight_continuous ell).comp (continuous_const.prodMk continuous_snd)
  have lc := microscopicLogDensity_continuousOn S T
  have gc := microscopicPhysicalSource_continuousOn S T
  have fc : ContinuousOn F microscopicPolarBand := by
    unfold F
    rw [funext (microscopicDensity_split S T)]
    exact lc.add gc
  have li : IntegrableOn (fun p=>microscopicCentreWeight ell c p.2*L p) R volume :=
    (wc.continuousOn.mul (lc.mono rs)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have gi : IntegrableOn (fun p=>microscopicCentreWeight ell c p.2*G p) R volume :=
    (wc.continuousOn.mul (gc.mono rs)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have fi : IntegrableOn (fun p=>microscopicCentreWeight ell c p.2*F p) R volume :=
    (wc.continuousOn.mul (fc.mono rs)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have Lm : (∫ p in R,microscopicCentreWeight ell c p.2*L p)≤C :=
    (setIntegral_mono_on li fi (isClosed_Icc.prod isClosed_Icc).measurableSet (fun p hp=>by
      apply mul_le_mul_of_nonneg_left _ (microscopicCentreWeight_nonneg ep _ _)
      unfold F
      rw [microscopicDensity_split]
      linarith only [microscopicPhysicalSource_nonneg S T p])).trans hm
  have Gm : (∫ p in R,microscopicCentreWeight ell c p.2*G p)≤C :=
    (setIntegral_mono_on gi fi (isClosed_Icc.prod isClosed_Icc).measurableSet (fun p hp=>by
      apply mul_le_mul_of_nonneg_left _ (microscopicCentreWeight_nonneg ep _ _)
      unfold F
      rw [microscopicDensity_split]
      have h : 0≤microscopicLogDensity S T p := by unfold microscopicLogDensity;positivity
      linarith only [h])).trans hm
  have L0 : (∫ z in microscopicRect S c a b 2,microscopicWeight z.2*L (microscopicPlane S c z))≤2*(Real.pi⁻¹*C) := by
    rw [microscopic_full_eq_twice S c ha hab hb lc (microscopicLogDensity_reflect S T),
      microscopic_half_eq S c ha hab hb lc,microscopicWeightedIntegral_eq S c a b hab L li]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Lm (inv_nonneg.mpr Real.pi_pos.le)) (by norm_num)
  have G0 : (∫ z in microscopicRect S c a b 2,microscopicWeight z.2*G (microscopicPlane S c z))≤2*(Real.pi⁻¹*C) := by
    rw [microscopic_full_eq_twice S c ha hab hb gc (microscopicPhysicalSource_reflect S T),
      microscopic_half_eq S c ha hab hb gc,microscopicWeightedIntegral_eq S c a b hab G gi]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Gm (inv_nonneg.mpr Real.pi_pos.le)) (by norm_num)
  refine ⟨c,hc,?_,?_⟩
  · have E : ∀ z:OrbitPlane,|microscopicP S T c (microscopicEuclidean z)|+
      |microscopicQ S T c (microscopicEuclidean z)|=L (microscopicPlane S c z) := by
      intro z
      unfold microscopicP microscopicQ microscopicPull microscopicPoint L microscopicLogDensity
      rw [microscopicEuclidean_plane]
    simp_rw [E]
    exact L0
  · have Ee : EqOn (fun z=>microscopicWeight z.2*microscopicSource S T c (microscopicEuclidean z))
      (fun z=>ell^2*(microscopicWeight z.2*G (microscopicPlane S c z))) (microscopicRect S c a b 2) := by
      intro z hz
      have H : microscopicPoint S c (microscopicEuclidean z)∈microscopicPolarBand := by
        unfold microscopicPoint
        rw [microscopicEuclidean_plane]
        exact microscopic_rect_band S c ha hb hz
      change microscopicWeight z.2*microscopicSource S T c (microscopicEuclidean z)=_
      rw [microscopicSource_eq_physical S T c H]
      unfold microscopicPoint G
      rw [microscopicEuclidean_plane]
      ring
    have I := setIntegral_congr_fun (μ:=volume) (isClosed_Icc.prod isClosed_Icc).measurableSet Ee
    change (∫ z in microscopicRect S c a b 2,microscopicWeight z.2*microscopicSource S T c (microscopicEuclidean z))=
      (∫ z in microscopicRect S c a b 2,ell^2*(microscopicWeight z.2*G (microscopicPlane S c z))) at I
    rw [I,integral_const_mul]
    calc _≤ell^2*(2*(Real.pi⁻¹*C)):=mul_le_mul_of_nonneg_left G0 (sq_nonneg _)
      _=_:=by ring

end TruthMines.Results.KerrDeSitterUniqueness
