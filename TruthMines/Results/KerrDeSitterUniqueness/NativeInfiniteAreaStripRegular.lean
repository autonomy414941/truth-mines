/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripLocalLSC
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.LocalRadialBoundary
import all TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripLocalLSC
import all TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripPolarBounds
import all TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ArcSubdivision
import Mathlib.Tactic

/-! A short distance in the infinite strip, rooted away from the two
collapsed axes, is exactly the distance in a fixed compact window.
Consequently the existing genuine local normal-chart regularity theorem
applies to the original infinite-strip isometry, not to a replacement
curve. No smoothness at a collapsed endpoint is asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Metric Filter
open scoped ContDiff ENNReal Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

/-- In a uniform short intrinsic neighborhood of a positive polar band,
every sufficiently short competitor can be localized to one fixed
longitudinal box. The finite and infinite distances genuinely agree. -/
theorem infiniteAreaStrip_short_distance_localization {c κ:ℝ}
    (hc:0<c)(hκ:0<κ):
    ∃δ>0,∀(G:Fields)(B:ℝ)(p q:OrbitPlane),
      ContinuousOn (completionDensity G) infiniteAreaStrip→
      (∀z∈infiniteAreaStrip,c*Real.sin z.2≤completionDensity G z)→
      p∈infiniteAreaStrip→q∈infiniteAreaStrip→areaCosineBand (2*κ) p→
      |p.1|≤B→finiteAreaDistance 1 G infiniteAreaStrip p q<δ/2→
      areaCosineBand κ q∧dist p q≤1∧p∈finiteAreaStrip (B+1)∧
      q∈finiteAreaStrip (B+1)∧
      finiteAreaDistance 1 G (finiteAreaStrip (B+1)) p q=
        finiteAreaDistance 1 G infiniteAreaStrip p q:=by
  obtain ⟨δ,hδ,H⟩:=finiteAreaStrip_short_ball_localization hc hκ
  refine ⟨δ,hδ,?_⟩
  intro G B p q hG hlo hp hq bp hb hd
  let E:=finiteAreaStrip (B+1)
  let d:=finiteAreaDistance 1 G infiniteAreaStrip p q
  have d0:0≤d:=ENNReal.toReal_nonneg
  have dfin:=infiniteAreaStrip_distance_finite hG hp hq
  have hpE:p∈E:=⟨abs_le.mp (by linarith),hp.2⟩
  have shift0 (z:OrbitPlane):areaStripShift 0 z=z:=by unfold areaStripShift;apply Prod.ext <;> simp
  have localize (e:ℝ)(he:0<e):
      ∃l,HasAreaChain 1 G E p q l∧l<ENNReal.ofReal (d+e)∧
        areaCosineBand κ q∧dist p q≤1:=by
    let a:=min (δ/4) e
    have ha:0<a:=lt_min (by positivity) he
    have hlt:areaDistance 1 G infiniteAreaStrip p q<ENNReal.ofReal (d+a):=by
      rw [←ENNReal.ofReal_toReal dfin]
      exact ENNReal.ofReal_lt_ofReal_iff (by dsimp[d];positivity) |>.2
        (lt_add_of_pos_right _ ha)
    obtain ⟨⟨l,chain⟩,hl⟩:=iInf_lt_iff.mp hlt
    obtain ⟨R,_,chainR⟩:=chain.finite_strip
    obtain ⟨hpR,hqR⟩:=chainR.endpoints
    have small:l≤ENNReal.ofReal δ:=hl.le.trans
      (ENNReal.ofReal_le_ofReal (by linarith [min_le_left (δ/4) e]))
    have hR:=hG.mono (finiteAreaStrip_subset R)
    have hL(z:OrbitPlane)(hz:z∈finiteAreaStrip R)
        (hdz:areaDistance 1 G (finiteAreaStrip R) p z≤ENNReal.ofReal δ):
        areaStripShift 0 z∈E∧
        |completionDensity G (areaStripShift 0 z)|≤1*|completionDensity G z|:=by
      obtain ⟨_,bd⟩:=H G R hR (fun z hz=>hlo z (finiteAreaStrip_subset R hz)) p hpR bp z hz hdz
      have A:|z.1-p.1|≤1:=(first_coord_distance z p).trans (by rwa [dist_comm])
      have hz1:|z.1|≤B+1:=by
        calc
          _=|(z.1-p.1)+p.1|:=by rw [sub_add_cancel]
          _≤|z.1-p.1|+|p.1|:=abs_add_le _ _
          _≤_:=by linarith
      have hE:z∈E:=⟨abs_le.mp hz1,hz.2⟩
      rw [shift0,one_mul]
      exact ⟨hE,le_rfl⟩
    obtain ⟨l',new,hl'⟩:=chainR.shift_compare_of_root_budget (s:=0) (L:=ENNReal.ofReal δ) (root:=p) (fac:=1) zero_le_one hR
      (hG.mono (finiteAreaStrip_subset (B+1))) hL
      (Or.inl (by simpa [areaDistance_self hpR] using small))
    have good:=H G R hR (fun z hz=>hlo z (finiteAreaStrip_subset R hz)) p hpR bp q hqR
      ((areaDistance_le chainR).trans small)
    refine ⟨l',by simpa only [shift0] using new,?_,good⟩
    have hle:l'≤l:=by simpa using hl'
    exact (hle.trans_lt hl).trans_le (ENNReal.ofReal_le_ofReal (by linarith [min_le_right (δ/4) e]))
  obtain ⟨l,chain,_,hqband,hclose⟩:=localize 1 zero_lt_one
  have hqE:=chain.endpoints.2
  refine ⟨hqband,hclose,hpE,hqE,le_antisymm ?_ ?_⟩
  · apply le_of_forall_pos_le_add
    intro e he
    obtain ⟨l',chain',hl',_⟩:=localize e he
    have H0:=ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((areaDistance_le chain').trans hl'.le)
    rw [ENNReal.toReal_ofReal (add_nonneg d0 he.le)] at H0
    simpa only [E,d,finiteAreaDistance] using H0
  · exact ENNReal.toReal_mono
      (window_distance_finite (hG.mono (finiteAreaStrip_subset (B+1))) hpE hqE)
      (areaDistance_domain_anti 1 G (finiteAreaStrip_subset (B+1)) p q)

/-- Interior regularity of an actual real-time infinite-strip isometry.
The fixed finite window used by the local normal-chart theorem is
obtained from the preceding chain localization, so no compactness
assumption on the whole infinite strip or on the original path is used. -/
theorem infiniteAreaStrip_isometric_regular {c D:ℝ}
    (hc:0<c)(G:Fields)
    (hG:ContinuousOn (completionDensity G) infiniteAreaStrip)
    (hlo:∀z∈infiniteAreaStrip,c*Real.sin z.2≤completionDensity G z)
    (hk:ContDiffOn ℝ ∞ G.k ((univ:Set ℝ)×ˢIoo 0 Real.pi))
    (γ:ℝ→OrbitPlane)
    (hγ:MapsTo γ (Ioo 0 D) ((univ:Set ℝ)×ˢIoo 0 Real.pi))
    (isom:∀s∈Ioo 0 D,∀t∈Ioo 0 D,
      finiteAreaDistance 1 G infiniteAreaStrip (γ s) (γ t)=|s-t|)
    {t:ℝ}(ht:t∈Ioo 0 D):
    ContDiffAt ℝ ∞ γ t ∧
      areaMetric 1 G (γ t) (deriv γ t) (deriv γ t)=1 ∧
      HasDerivAt (deriv γ)
        (-(2*directional (deriv γ t) G.k (γ t))•deriv γ t+
          ((1:ℝ)^2*(deriv γ t).1^2+(deriv γ t).2^2)•
          ((1:ℝ)⁻¹^2*orbitD 0 G.k (γ t),orbitD 1 G.k (γ t))) t:=by
  let p:=γ t
  have hp:=hγ ht
  have hcos1:Real.cos p.2<1:=by
    have A:=Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩
      ⟨(hp.2.1).le,(hp.2.2).le⟩ hp.2.1
    simpa using A
  have hcos2:-1<Real.cos p.2:=by
    have A:=Real.strictAntiOn_cos ⟨(hp.2.1).le,(hp.2.2).le⟩
      ⟨Real.pi_pos.le,le_rfl⟩ hp.2.2
    simpa using A
  let κ:=min (1-Real.cos p.2) (1+Real.cos p.2)/4
  have hκ:0<κ:=div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have bp:areaCosineBand (2*(2*κ)) p:=⟨Ioo_subset_Icc_self hp.2,by
    dsimp [κ];linarith [min_le_left (1-Real.cos p.2) (1+Real.cos p.2)],by
    dsimp [κ];linarith [min_le_right (1-Real.cos p.2) (1+Real.cos p.2)]⟩
  obtain ⟨δ₁,hδ₁,H₁⟩:=infiniteAreaStrip_short_distance_localization hc (mul_pos (show (0:ℝ)<2 by norm_num) hκ)
  obtain ⟨δ₂,hδ₂,H₂⟩:=infiniteAreaStrip_short_distance_localization hc hκ
  let B:=|p.1|+1
  let E:=finiteAreaStrip (B+1)
  let a:=min (min (δ₁/4) (δ₂/8)) (min (t/2) ((D-t)/2))
  have ha:0<a:=lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by have :=ht.1;positivity) (by have :=ht.2;positivity))
  have a1:a≤δ₁/4:=(min_le_left _ _).trans (min_le_left _ _)
  have a2:a≤δ₂/8:=(min_le_left _ _).trans (min_le_right _ _)
  have at0:a≤t/2:=(min_le_right _ _).trans (min_le_left _ _)
  have atD:a≤(D-t)/2:=(min_le_right _ _).trans (min_le_right _ _)
  let I:=Ioo (t-a) (t+a)
  have htI:t∈I:=⟨by linarith,by linarith⟩
  have hI:∀s∈I,s∈Ioo 0 D:=fun s hs=>⟨by
    have :=hs.1;linarith [ht.1],by have :=hs.2;linarith [ht.2]⟩
  have hmem(s:ℝ)(hs:s∈I):γ s∈infiniteAreaStrip:=
    ⟨mem_univ _,Ioo_subset_Icc_self (hγ (hI s hs)).2⟩
  have ctrl(s:ℝ)(hs:s∈I):areaCosineBand (2*κ) (γ s)∧|(γ s).1|≤B:=by
    have hshort:finiteAreaDistance 1 G infiniteAreaStrip p (γ s)<δ₁/2:=by
      change finiteAreaDistance 1 G infiniteAreaStrip (γ t) (γ s)<_
      rw [isom t ht s (hI s hs)]
      exact abs_lt.mpr ⟨by have :=hs.2;linarith,by have :=hs.1;linarith⟩
    obtain ⟨bs,_,_,hsE,_⟩:=H₁ G |p.1| p (γ s) hG hlo
      (hmem t htI) (hmem s hs) bp le_rfl hshort
    exact ⟨bs,abs_le.mpr hsE.1⟩
  have himg:MapsTo γ I E:=by
    intro s hs
    exact ⟨abs_le.mp (by have :=(ctrl s hs).2;linarith), (hmem s hs).2⟩
  have hi:∀s∈I,∀u∈I,finiteAreaDistance 1 G E (γ s) (γ u)=|s-u|:=by
    intro s hs u hu
    have hshort:finiteAreaDistance 1 G infiniteAreaStrip (γ s) (γ u)<δ₂/2:=by
      rw [isom s (hI s hs) u (hI u hu)]
      exact abs_lt.mpr ⟨by have :=hs.1;have :=hu.2;linarith,by have :=hs.2;have :=hu.1;linarith⟩
    exact (H₂ G B (γ s) (γ u) hG hlo (hmem s hs) (hmem u hu)
      (ctrl s hs).1 (ctrl s hs).2 hshort).2.2.2.2.trans (isom s (hI s hs) u (hI u hu))
  let Ω:=Ioo (-(B+1)) (B+1)×ˢIoo 0 Real.pi
  have hΩ:IsOpen Ω:=isOpen_Ioo.prod isOpen_Ioo
  have pΩ:p∈Ω:=⟨⟨by dsimp[B];linarith [neg_abs_le p.1],by dsimp[B];linarith [le_abs_self p.1]⟩,hp.2⟩
  have hΩE:Ω⊆E:=fun z hz=>⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  obtain ⟨k,hks,heq⟩:=Comparison.local_smooth_extension hΩ
    (hk.mono (fun z hz=>⟨mem_univ _,hz.2⟩)) pΩ
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (inter_mem (hΩ.mem_nhds pΩ) heq)
  let O:=ball p r
  have hO:IsOpen O:=isOpen_ball
  have pO:p∈O:=mem_ball_self hr
  have OE:O⊆E:=fun z hz=>hΩE (hball hz).1
  have same:EqOn k G.k O:=fun z hz=>(hball hz).2
  have pos(z:OrbitPlane)(hz:z∈O):0<G.axial z:=by
    have hzΩ: z∈Ω:=(hball hz).1
    have H:=((mul_pos hc (Real.sin_pos_of_pos_of_lt_pi hzΩ.2.1 hzΩ.2.2)).trans_le
      (hlo z (finiteAreaStrip_subset (B+1) (OE hz))))
    exact pos_of_mul_pos_left H (Real.exp_pos _).le
  have hE:Convex ℝ E:=(convex_Icc _ _).prod (convex_Icc _ _)
  have hK:IsCompact E:=isCompact_Icc.prod isCompact_Icc
  have hGE:=hG.mono (finiteAreaStrip_subset (B+1))
  obtain ⟨N⟩:=Comparison.exists_conformalNormalChart (μ:=1) one_ne_zero k hks p
  exact N.isometric_path_regular_acceleration zero_lt_one hE hK hGE hO
    ⟨pO,OE pO⟩ (fun z hz=>pos z hz.1) same
    (fun z hz=>Comparison.local_radial_interior zero_lt_one hks hE hK hGE hO hz.1 OE pos same)
    isOpen_Ioo himg hi htI rfl

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
end
