/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedEdgeSubcritical
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorDensityC1
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedDensity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorMatchedDiskInputs

/-! # Actual positive density comparison in the common matched gauge

At an edge point with a genuine potential power moment, the normalized
density divided by inward distance is compared to the positive interior
anchor in the same matched chart. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The same physical point in the normal-first absolute chart and the
matched edge-centred chart. Both the angular sign and the time shift are
literal. -/
def cornerEndpointNormalEquiv (upper:Bool)(t:ℝ):E₂≃ᵐ E₂:=
  (cornerNormalPlaneEquiv upper).trans (horizonAffineEquiv (-t) (-cornerNormalOffset upper) false)

theorem cornerEndpointNormalEquiv_apply (upper:Bool)(t:ℝ)(z:E₂):
    cornerEndpointNormalEquiv upper t z=microscopicEuclidean (z 1-t,cornerNormalSign upper*z 0):=by
  let w:=cornerNormalPlaneEquiv upper z
  have h:=horizonAffine_coords (-t) (-cornerNormalOffset upper) false w
  have hw:w=microscopicEuclidean (z 1,cornerNormalOffset upper+cornerNormalSign upper*z 0):=by
    rw [show w=cornerNormalPlaneEquiv upper z from rfl,cornerNormalPlaneEquiv_apply,
      cornerNormalOrbit_apply,euclideanPlane_apply]
  ext i
  fin_cases i
  · change (horizonAffine (-t) (-cornerNormalOffset upper) false w) 0=z 1-t
    rw [h.1,hw];change -t+z 1=z 1-t;ring
  · change (horizonAffine (-t) (-cornerNormalOffset upper) false w) 1=_
    rw [h.2,hw];change -cornerNormalOffset upper+(cornerNormalOffset upper+cornerNormalSign upper*z 0)=cornerNormalSign upper*z 0
    ring

theorem cornerEndpointNormalEquiv_preserving (upper:Bool)(t:ℝ):
    MeasurePreserving (cornerEndpointNormalEquiv upper t) volume volume:=
  (horizonAffine_preserving _ _ _).comp (cornerNormalPlaneEquiv_preserving upper)

theorem cornerEndpointNormalEquiv_dist (upper:Bool)(t:ℝ)(z w:E₂):
    dist (cornerEndpointNormalEquiv upper t z) (cornerEndpointNormalEquiv upper t w)=dist z w:=by
  let c:=microscopicEuclidean (-t,-cornerNormalOffset upper)
  have h(x:E₂):cornerEndpointNormalEquiv upper t x=c+cornerNormalPlaneEquiv upper x:=
    center_affine_eq_add c _
  rw [h,h,dist_eq_norm,show c+cornerNormalPlaneEquiv upper z-(c+cornerNormalPlaneEquiv upper w)=
    cornerNormalPlaneEquiv upper z-cornerNormalPlaneEquiv upper w by abel,←dist_eq_norm,
    cornerNormalPlaneEquiv_dist]

theorem cornerEndpointNormalEquiv_orbit (upper:Bool)(t:ℝ)(z:E₂):
    cornerMatchedEdgeEquiv upper t (cornerEndpointNormalEquiv upper t z)=
      cornerNormalOrbit upper (euclideanPlane z):=by
  rw [cornerEndpointNormalEquiv_apply,cornerMatchedEdgeEquiv_apply,cornerNormalOrbit_apply,euclideanPlane_apply]
  ext
  · change t+(z 1-t)=z 1
    ring
  · rfl

theorem cornerEndpoint_normalPotential_moment (S:Space)(left north upper:Bool)(r0 t s r pExp:ℝ):
    (∫z in ball (microscopicEuclidean (0,t+s)) r,
      |cornerNormalPotential S left north upper r0 z|^pExp)=
      ∫z in ball (microscopicEuclidean (s,0)) r,
      |cornerMatchedEdgePull upper t (logCornerQ S left north r0) z|^pExp:=by
  let A:=cornerEndpointNormalEquiv upper t
  let c:=microscopicEuclidean (0,t+s)
  let d:=microscopicEuclidean (s,0)
  have hdc:A c=d:=by
    rw [show A=cornerEndpointNormalEquiv upper t from rfl,cornerEndpointNormalEquiv_apply]
    congr 1
    ext
    · change t+s-t=s
      ring
    · change cornerNormalSign upper*0=0
      ring
  have hpre:A⁻¹' ball d r=ball c r:=by
    ext z
    change dist (A z) d<r↔dist z c<r
    rw [←hdc,cornerEndpointNormalEquiv_dist]
  have heq(z:E₂):cornerNormalPotential S left north upper r0 z=
      cornerMatchedEdgePull upper t (logCornerQ S left north r0) (A z):=by
    change logCornerQ S left north r0 (cornerNormalOrbit upper (euclideanPlane z)) =
      logCornerQ S left north r0 (cornerMatchedEdgeEquiv upper t (cornerEndpointNormalEquiv upper t z))
    rw [cornerEndpointNormalEquiv_orbit]
  have hpres:=cornerEndpointNormalEquiv_preserving upper t
  simp_rw [heq]
  rw [←hpre]
  conv_rhs=>rw [←hpres.map_eq,setIntegral_map_equiv]

private theorem edgeNormal_absComp {f:E₂→ℝ} (m y a C:ℝ)
    (_ha:0<a)(ha1:a≤1)(hC:0≤C)
    (hodd:∀x t:ℝ,f (microscopicEuclidean (-x,t))= -f (microscopicEuclidean (x,t)))
    (hpos:∀x t:ℝ,0<x→microscopicEuclidean (x,t)∈closedBall (microscopicEuclidean (0,y)) a→
      0≤f (microscopicEuclidean (x,t))/Real.exp m∧
      f (microscopicEuclidean (x,t))/Real.exp m≤C*x):
    ∀z∈closedBall (microscopicEuclidean (0,y)) a, |f z/Real.exp m|≤C:=by
  intro z hz
  let c:=microscopicEuclidean (0,y)
  have hz':‖z-c‖≤a:=by simpa [c,mem_closedBall,dist_eq_norm] using hz
  have hcoord:|z 0|≤a:=by
    have h:=(microscopic_coordinate_abs_le (z-c) 0).trans hz'
    simpa [c,PiLp.sub_apply,microscopicEuclidean] using h
  have heq:z=microscopicEuclidean (z 0,z 1):=by ext i;fin_cases i<;>rfl
  by_cases hx:0<z 0
  · have H:=hpos (z 0) (z 1) hx (by rwa [←heq])
    rw [←heq] at H
    rw [abs_of_nonneg H.1]
    exact H.2.trans ((mul_le_mul_of_nonneg_left (((abs_le.mp hcoord).2).trans ha1) hC).trans_eq (mul_one _))
  · by_cases hx0:z 0=0
    · have E:=hodd 0 (z 1)
      rw [neg_zero] at E
      rw [heq,hx0,show f (microscopicEuclidean (0,z 1))=0 by linarith]
      simp [hC]
    · have hx':0< -(z 0):=neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hx) hx0)
      let w:=microscopicEuclidean (-z 0,z 1)
      have hw:‖w-c‖=‖z-c‖:=by
        have E:‖w-c‖^2=‖z-c‖^2:=by
          rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_two,PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
          change (-z 0-0)^2+(z 1-y)^2=(z 0-0)^2+(z 1-y)^2
          ring
        simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt E
      have hwB:w∈closedBall c a:=by rw [mem_closedBall,dist_eq_norm,hw];exact hz'
      have H:=hpos (-z 0) (z 1) hx' hwB
      have E:f w= -f z:=by rw [show w=microscopicEuclidean (-z 0,z 1) from rfl,hodd,←heq]
      change 0≤f w/Real.exp m∧f w/Real.exp m≤C*(-z 0) at H
      rw [E,neg_div] at H
      rw [abs_of_nonpos (neg_nonneg.mp H.1)]
      exact H.2.trans ((mul_le_mul_of_nonneg_left (show -z 0≤1 by linarith [(abs_le.mp hcoord).1]) hC).trans_eq (mul_one _))

/-- The actual endpoint comparison is conditional only on the indicated
genuine potential moment. The anchor and its positive lower bound are
obtained from the already proved interior estimate on the same chart. -/
theorem nativeCornerMatchedEdge_normal_comparison_of_lp {Λ r0 δ B d Mmax r M pExp:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hr':0<r)(hrsmall:r≤(Real.pi/64)/8)(hM:0≤M)(hpExp:1<pExp):
    ∃tmin≥2,∃a>0,a≤r/8∧∃m₀>0,∃C≥0,
      ∀(S:Space)(T:GlobalTwist S)(left north upper:Bool)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∀s:ℝ,|s|≤2*(Real.pi/64) →
      let y:=t+s
      let m:=nativeCornerRetainedReference S T left north r0 t
      let c:=microscopicEuclidean (0,y)
      let f:=cornerNormalDensity S T left north upper r0
      let Q:=cornerMatchedEdgePull upper t (logCornerQ S left north r0)
      (∫z in ball (microscopicEuclidean (s,0)) r,|Q z|^pExp)≤M →
      (∀z∈closedBall c a, |f z/Real.exp m|≤C)∧
      (∀x v:ℝ,0<x→microscopicEuclidean (x,v)∈closedBall c a→
        m₀*x≤f (microscopicEuclidean (x,v))/Real.exp m ∧
        f (microscopicEuclidean (x,v))/Real.exp m≤C*x)∧
      (∀v:ℝ,microscopicEuclidean (0,v)∈closedBall c a→
        m₀≤partialDeriv 0 f (microscopicEuclidean (0,v))/Real.exp m∧
        partialDeriv 0 f (microscopicEuclidean (0,v))/Real.exp m≤C):=by
  obtain ⟨b,hb,hb1,H⟩:=retainedOddDensity_normal_comparison_lp hM hpExp
  let a:=r*b
  have ha:0<a:=mul_pos hr' hb
  have ha8:a≤r/8:=by
    have J:=mul_le_mul_of_nonneg_left hb1 hr'.le
    dsimp [a];linarith
  have ha1:a≤1:=by linarith [Real.pi_lt_four,show r≤(Real.pi/64)/8 from hrsmall]
  let η:=a/2
  have hη:0<η:=by dsimp [η];positivity
  have hη':η<Real.pi/4:=by dsimp [η];linarith [Real.pi_pos]
  obtain ⟨tmin,htmin,R,hR,L,hL,D,hD,_,_,_,HD⟩:=
    nativeCornerInterior_density_C1_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax hη hη'
  let m₀:=L/(512*a)/512
  let C:=512*(512*D/a)
  refine ⟨tmin,htmin,a,ha,ha8,m₀,by dsimp [m₀];positivity,C,by dsimp [C];positivity,?_⟩
  intro S T left north upper t ht hS hrx htw hNorm s hs y m c f Q hMom
  have he:=Real.exp_pos m
  have hx:r0<S.μ*Real.pi:=by linarith [mul_pos S.μ_pos Real.pi_pos]
  have hy:r0<Real.pi:=by linarith [Real.pi_pos]
  have hh:0<2*r:=by positivity
  have hht:2*r<y:=by
    have J:=abs_le.mp hs
    dsimp [y];linarith [htmin.trans ht,Real.pi_lt_four]
  have hhπ:2*r≤Real.pi/4:=by linarith [Real.pi_pos]
  have hh2:2*r≤2:=by linarith [Real.pi_lt_four]
  let V:=cornerNormalPotential S left north upper r0
  have data:=actualCorner_retainedOddDensityData S T left north upper hr hx hy hh hht hhπ
  have HM:(∫z in ball c ((2*r)/2),|V z|^pExp)≤M:=by
    rw [show (2*r)/2=r by ring]
    exact (cornerEndpoint_normalPotential_moment S left north upper r0 t s r pExp).trans_le hMom
  have K:=H f V y (2*r) hh hh2 data HM
  have K1:(∀x v:ℝ,0<x→microscopicEuclidean (x,v)∈closedBall c a→
    x*partialDeriv 0 f c/512≤f (microscopicEuclidean (x,v))∧
    f (microscopicEuclidean (x,v))≤512*x*partialDeriv 0 f c):=by
    simpa only [show 2*r*b/2=a by dsimp [a];ring] using K.1
  have K2:(∀v:ℝ,microscopicEuclidean (0,v)∈closedBall c a→
    partialDeriv 0 f c/512≤partialDeriv 0 f (microscopicEuclidean (0,v))∧
    partialDeriv 0 f (microscopicEuclidean (0,v))≤512*partialDeriv 0 f c):=by
    simpa only [show 2*r*b/2=a by dsimp [a];ring] using K.2
  let z₀:=microscopicEuclidean (s,cornerNormalOffset upper+cornerNormalSign upper*a)
  have hz₀:z₀∈cornerPackedRect (-1/2) (1/2) η (Real.pi/2-η):=by
    obtain ⟨hs1,hs2⟩:=abs_le.mp hs
    change euclideanPlane z₀∈Icc (-1/2:ℝ) (1/2)×ˢIcc η (Real.pi/2-η)
    rw [microscopicEuclidean_plane]
    constructor
    · constructor <;> linarith [Real.pi_lt_four]
    · cases upper <;> simp [cornerNormalOffset,cornerNormalSign,η] <;> constructor <;> linarith [Real.pi_pos]
  have Hval:=HD S T left north t ht hS hrx htw hNorm z₀ hz₀ (0:E₂)
    (by rw [mem_closedBall,dist_self];positivity)
  have hanchor:nativeCornerInteriorDensity S T left north r0 t z₀ 0=
      f (microscopicEuclidean (a,y))/Real.exp m:=by
    unfold nativeCornerInteriorDensity logCornerMatchedR f cornerNormalDensity
    rw [Function.comp_apply,cornerInteriorCenterEquiv_apply,microscopicEuclidean_plane,cornerNormalOrbit_apply]
    congr 1
    congr 1
    ext
    · change t+(s+0)=t+s
      ring
    · change cornerNormalOffset upper+cornerNormalSign upper*a+0=cornerNormalOffset upper+cornerNormalSign upper*a
      ring
  rw [hanchor] at Hval
  have hAnchorBall:microscopicEuclidean (a,y)∈closedBall c a:=by
    have E:microscopicEuclidean (a,y)-c=microscopicEuclidean (a,0):=by
      ext i;fin_cases i<;>simp [c,microscopicEuclidean,PiLp.sub_apply]
    rw [mem_closedBall,dist_eq_norm,E]
    simpa [abs_of_pos ha] using microscopicEuclidean_norm_le ((a,0):OrbitPlane)
  let D₀:=partialDeriv 0 f c/Real.exp m
  have hKN(x v:ℝ)(hx:0<x)(hz:microscopicEuclidean (x,v)∈closedBall c a):
      x*D₀/512≤f (microscopicEuclidean (x,v))/Real.exp m∧
      f (microscopicEuclidean (x,v))/Real.exp m≤512*x*D₀:=by
    obtain ⟨L1,L2⟩:=K1 x v hx hz
    constructor
    · convert div_le_div_of_nonneg_right L1 he.le using 1 <;> dsimp [D₀] <;> ring
    · convert div_le_div_of_nonneg_right L2 he.le using 1 <;> dsimp [D₀] <;> ring
  obtain ⟨Ha1,Ha2⟩:=hKN a y ha hAnchorBall
  have hDmin:L/(512*a)≤D₀:=by
    apply (div_le_iff₀ (by positivity:0<512*a)).mpr
    nlinarith only [Hval.1,Ha2]
  have hDmax:D₀≤512*D/a:=by
    apply (le_div_iff₀ ha).mpr
    nlinarith only [Hval.2.1,Ha1]
  have hpos(x v:ℝ)(hx:0<x)(hz:microscopicEuclidean (x,v)∈closedBall c a):
      m₀*x≤f (microscopicEuclidean (x,v))/Real.exp m∧
      f (microscopicEuclidean (x,v))/Real.exp m≤C*x:=by
    obtain ⟨Hlow,Hhigh⟩:=hKN x v hx hz
    constructor
    · calc
        _=x*(L/(512*a))/512:=by dsimp [m₀];ring
        _≤x*D₀/512:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDmin hx.le) (by norm_num)
        _≤_:=Hlow
    · calc
        _≤512*x*D₀:=Hhigh
        _≤512*x*(512*D/a):=mul_le_mul_of_nonneg_left hDmax (by positivity)
        _=C*x:=by dsimp [C];ring
  refine ⟨edgeNormal_absComp m y a C ha ha1 (by dsimp [C];positivity)
    (cornerNormalDensity_odd S T left north upper r0)
    (fun x v hx hz=>⟨(by dsimp [m₀];positivity : 0≤m₀*x).trans (hpos x v hx hz).1,
      (hpos x v hx hz).2⟩),hpos,?_⟩
  intro v hv
  obtain ⟨Klow,Khigh⟩:=K2 v hv
  have Klow':D₀/512≤partialDeriv 0 f (microscopicEuclidean (0,v))/Real.exp m:=by
    convert div_le_div_of_nonneg_right Klow he.le using 1 <;> dsimp [D₀] <;> ring
  have Khigh':partialDeriv 0 f (microscopicEuclidean (0,v))/Real.exp m≤512*D₀:=by
    convert div_le_div_of_nonneg_right Khigh he.le using 1 <;> dsimp [D₀] <;> ring
  exact ⟨(div_le_div_of_nonneg_right hDmin (by norm_num)).trans Klow',
    Khigh'.trans (mul_le_mul_of_nonneg_left hDmax (by norm_num))⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
