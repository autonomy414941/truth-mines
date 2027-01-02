/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteSegmentHarnack
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerAxisDensityHarnack
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonInteriorDensityHarnack
import Mathlib.Tactic

/-! # Genuine positive fields on translated physical belts

First fix the open-axis Harnack radius, then choose a strictly
smaller collar for the interior comparison. A finite straight
segment in the remaining physical rectangle and the actual
normal radial lift compare the positive field U*v₀ to its value
at the translated midpoint. Comparison of U itself requires the
explicit regular axial profile bounds; they are not inferred here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def nativePhysicalRegularDensity (S:Space)(x y:ℝ):ℝ:=
  S.U (x/S.μ,y)*S.v₀ (x/S.μ,y)

private theorem physicalU_pos (S:Space){x:ℝ}(y:ℝ)(hx:0<x)(hx':x<S.μ*Real.pi):
    0<S.U (x/S.μ,y):=by
  unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (div_pos hx S.μ_pos)
    ((div_lt_iff₀ S.μ_pos).mpr (by simpa [mul_comm] using hx'))) (uProfile_pos S _)

private theorem physicalRegularDensity_pos (S:Space){x:ℝ}(y:ℝ)(hx:0<x)(hx':x<S.μ*Real.pi):
    0<nativePhysicalRegularDensity S x y:=
  mul_pos (physicalU_pos S y hx hx') (vProfile_pos S _)

private def axisRay4 (d:ℝ):E₄:=WithLp.toLp 2 ![d,0,0,0]

private theorem axisRay4_norm {d:ℝ}(hd:0≤d):‖axisRay4 d‖=d:=by
  have h:‖axisRay4 d‖^2=d^2:=by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_four]
    simp [axisRay4,Real.norm_eq_abs,sq_abs]
  nlinarith [norm_nonneg (axisRay4 d)]

private theorem axisRay4_zero:axisRay4 0=0:=by
  ext i
  fin_cases i <;> rfl

private theorem axisRay4_profile {d:ℝ}(hd:0≤d):radialPoint4 (axisRay4 d)=(d,0):=by
  apply Prod.ext
  · have h:‖radialProj4 (axisRay4 d)‖^2=d^2:=by
      rw [radialNorm4_sq]
      simp [axisRay4]
    change ‖radialProj4 (axisRay4 d)‖=d
    nlinarith [norm_nonneg (radialProj4 (axisRay4 d))]
  · rfl

private theorem axisRay4_density (S:Space)(north:Bool)(x:ℝ){d:ℝ}(hd:0≤d):
    axisPhysicalDensityLift4 S north x (axisRay4 d)=
      sineRatio d*nativePhysicalRegularDensity S x (if north then d else Real.pi-d):=by
  unfold axisPhysicalDensityLift4 lift4
  rw [axisRay4_profile hd]
  unfold axisPhysicalDensityProfile nativePhysicalRegularDensity
  rw [nativeOpenAxisNormalChart_coords]
  change sineRatio d*S.U ((x+0)/S.μ,if north then d else Real.pi-d)*
    S.v₀ ((x+0)/S.μ,if north then d else Real.pi-d)=_
  rw [add_zero,mul_assoc]

private theorem sineRatio_half_bounds {d:ℝ}(hd:0≤d)(hd':d≤Real.pi/2):
    1/2≤sineRatio d∧sineRatio d≤1:=by
  rcases eq_or_lt_of_le hd with h|h
  · rw [←h,sineRatio_zero];norm_num
  · have L:=Real.mul_le_sin hd hd'
    have H:=Real.sin_le hd
    rw [sineRatio_factor d] at L H
    have l:2/Real.pi≤sineRatio d:=le_of_mul_le_mul_right (by simpa [mul_comm] using L) h
    have h':sineRatio d≤1:=le_of_mul_le_mul_left (by simpa using H) h
    exact ⟨((le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])).trans l,h'⟩

private theorem axis_same_meridian_compare (S:Space)(north:Bool){x R a K:ℝ}
    (hx:0<x)(hx':x<S.μ*Real.pi)(_ha:0≤a)(haR:a≤R)(haπ:a≤Real.pi/2)(hK:1≤K)
    (H:∀z∈closedBall (0:E₄) R,axisPhysicalDensityLift4 S north x 0/K≤
      axisPhysicalDensityLift4 S north x z∧axisPhysicalDensityLift4 S north x z≤
      K*axisPhysicalDensityLift4 S north x 0):
    ∀d e,d∈Icc 0 a→e∈Icc 0 a→
      nativePhysicalRegularDensity S x (if north then d else Real.pi-d)≤
        (2*K^2)*nativePhysicalRegularDensity S x (if north then e else Real.pi-e):=by
  let f(d:ℝ):ℝ:=nativePhysicalRegularDensity S x (if north then d else Real.pi-d)
  have hK0:0<K:=zero_lt_one.trans_le hK
  have hf(d:ℝ):0<f d:=physicalRegularDensity_pos S _ hx hx'
  have h0:axisPhysicalDensityLift4 S north x 0=f 0:=by
    rw [←axisRay4_zero,axisRay4_density S north x (d:=0) (by norm_num),sineRatio_zero,one_mul]
  have hcompare(d:ℝ)(hd:d∈Icc 0 a):f 0/K≤f d∧f d≤2*K*f 0:=by
    have hz:axisRay4 d∈closedBall (0:E₄) R:=by
      rw [mem_closedBall,dist_zero_right,axisRay4_norm hd.1]
      exact hd.2.trans haR
    obtain ⟨l,h⟩:=H _ hz
    rw [h0,axisRay4_density S north x hd.1] at l h
    obtain ⟨sl,sh⟩:=sineRatio_half_bounds hd.1 (hd.2.trans haπ)
    have L:=mul_le_mul_of_nonneg_right sl (hf d).le
    have U:=mul_le_mul_of_nonneg_right sh (hf d).le
    change f 0/K≤sineRatio d*f d at l
    change sineRatio d*f d≤K*f 0 at h
    constructor <;> linarith
  intro d e hd he
  have hE:f 0≤K*f e:=by
    have E: f 0≤f e*K:=(div_le_iff₀ hK0).mp (hcompare e he).1
    simpa [mul_comm] using E
  change f d≤(2*K^2)*f e
  calc
    f d≤2*K*f 0:=(hcompare d hd).2
    _≤(2*K)*(K*f e):=mul_le_mul_of_nonneg_left hE (by positivity)
    _=(2*K^2)*f e:=by ring

private theorem normal_density_eq (S:Space)(x y:ℝ):
    nativeOpenAxisNormalDensity S true 0 (microscopicEuclidean (y,x))=
      Real.sin y*nativePhysicalRegularDensity S x y:=by
  unfold nativeOpenAxisNormalDensity nativePhysicalRegularDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  rw [nativeOpenAxisNormalChart_coords]
  change S.U ((0+x)/S.μ,y)*(Real.sin y*S.v₀ ((0+x)/S.μ,y))=_
  rw [zero_add]
  ring

private theorem interpolate_Icc {l h x y s:ℝ}(hx:x∈Icc l h)(hy:y∈Icc l h)(hs:s∈Icc 0 1):
    x+s*(y-x)∈Icc l h:=by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hx.1),
      mul_nonneg hs.1 (sub_nonneg.mpr hy.1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hx.2),
      mul_nonneg hs.1 (sub_nonneg.mpr hy.2)]

private theorem midpoint_dist_bound {K t x y:ℝ}(hK:0≤K)(hx:x∈Icc (t-K) (t+K))
    (hy:y∈Icc (0:ℝ) Real.pi):
    dist (microscopicEuclidean (Real.pi/2,t)) (microscopicEuclidean (y,x))≤K+Real.pi:=by
  rw [dist_eq_norm]
  let z:=microscopicEuclidean (Real.pi/2,t)-microscopicEuclidean (y,x)
  have E:‖z‖^2=(Real.pi/2-y)^2+(t-x)^2:=by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    change ‖Real.pi/2-y‖^2+‖t-x‖^2=_
    simp [Real.norm_eq_abs,sq_abs]
  have h1:|Real.pi/2-y|≤Real.pi:=abs_le.mpr ⟨by linarith [hy.2,Real.pi_pos],by linarith [hy.1,Real.pi_pos]⟩
  have h2:|t-x|≤K:=abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have H1:=pow_le_pow_left₀ (abs_nonneg _) h1 2
  have H2:=pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs] at H1 H2
  change ‖z‖≤K+Real.pi
  by_contra! H
  have H':=mul_pos (sub_pos.mpr H) (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hK Real.pi_pos) (norm_nonneg z))
  nlinarith [mul_nonneg hK Real.pi_pos.le]

set_option maxHeartbeats 800000 in
/-- Actual regular density U*v₀ is comparable on every translated
belt satisfying the uniform physical distance to both horizons.
No uniform amplitude of U or v₀ is assumed. -/
theorem fixedSpin_translated_regular_density_ratio {Λ J A δ K:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hK:0≤K):
    ∃margin>0,∃C≥1,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀t:ℝ,margin≤t-K→t+K+margin≤S.μ*Real.pi→
      ∀x∈Icc (t-K) (t+K),∀y∈Icc (0:ℝ) Real.pi,
        nativePhysicalRegularDensity S t (Real.pi/2)≤C*nativePhysicalRegularDensity S x y∧
        nativePhysicalRegularDensity S x y≤C*nativePhysicalRegularDensity S t (Real.pi/2):=by
  obtain ⟨Ra,hRa,_,_,HA⟩:=fixedSpin_axis_physical_density_harnack (A:=A) hΛ hJ hδ hδπ
  let a:=min (Ra/4) (Real.pi/8)
  have ha:0<a:=lt_min (by positivity) (by positivity)
  have haRa:a≤Ra:= (min_le_left _ _).trans (by linarith)
  have haπ:a<Real.pi/2:=(min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  obtain ⟨Ri,hRi,Ki,hKi,HI⟩:=fixedSpin_interior_physical_density_harnack (A:=A) hΛ hJ ha haπ
  let Ka:=euclideanNewtonHarnackConstant 2
  have hKa:1≤Ka:=by unfold Ka euclideanNewtonHarnackConstant;norm_num
  let Ca:=2*Ka^2
  have hCa:1≤Ca:=by unfold Ca;nlinarith
  obtain ⟨Cseg,hCseg,Hseg⟩:=uniform_segment_ratio (E:=E₂) (D:=K+Real.pi) hRi (by positivity) hKi
  obtain ⟨ymin,hymin,hmin⟩:=isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show a≤Real.pi-a by linarith)) Real.continuous_sin.continuousOn
  let m:=Real.sin ymin
  have hm:0<m:=Real.sin_pos_of_pos_of_lt_pi (ha.trans_le hymin.1) (hymin.2.trans_lt (by linarith))
  have hm1:m≤1:=Real.sin_le_one _
  let Ci:=Cseg/m
  have hCi':Cseg≤Ci:=by
    apply (le_div_iff₀ hm).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (show 0≤Cseg by linarith)]
  have hCi:1≤Ci:=hCseg.trans hCi'
  let margin:=max (4*Ra) (2*Ri)
  have hmargin:0<margin:=(by positivity:0<4*Ra).trans_le (le_max_left _ _)
  refine ⟨margin,hmargin,Ca*Ci,by nlinarith [mul_nonneg (sub_nonneg.mpr hCa) (sub_nonneg.mpr hCi)],?_⟩
  intro S T hS hT hAl hAr t ht ht' x hx y hy
  let F:=nativePhysicalRegularDensity S
  have xpos(z:ℝ)(hz:z∈Icc (t-K) (t+K)):0<z∧z<S.μ*Real.pi:=⟨by linarith [hz.1],by linarith [hz.2]⟩
  have htI:t∈Icc (t-K) (t+K):=⟨by linarith,by linarith⟩
  have Fpos(z:ℝ)(hz:z∈Icc (t-K) (t+K))(w:ℝ):0<F z w:=
    physicalRegularDensity_pos S w (xpos z hz).1 (xpos z hz).2
  let u:=nativeOpenAxisNormalDensity S true 0
  let P:Set E₂:={z|z 0∈Icc a (Real.pi-a) ∧ z 1∈Icc (t-K) (t+K)}
  have Hlocal:∀z∈P,∀w∈P,dist z w≤Ri→u z/Ki≤u w∧u w≤Ki*u z:=by
    intro z hz w hw hdist
    have h1:2*Ri≤z 1:=(le_max_right _ _).trans (ht.trans hz.2.1)
    have h2:z 1+2*Ri≤S.μ*Real.pi:=by linarith [hz.2.2,le_max_right (4*Ra) (2*Ri)]
    exact HI S T hS hT hAl hAr z hz.1 h1 h2 w (by rw [mem_closedBall,dist_comm];exact hdist)
  have interior(y₀:ℝ)(hy₀:y₀∈Icc a (Real.pi-a)):
      F t (Real.pi/2)≤Ci*F x y₀∧F x y₀≤Ci*F t (Real.pi/2):=by
    let z:=microscopicEuclidean (Real.pi/2,t)
    let w:=microscopicEuclidean (y₀,x)
    have hdist:dist z w≤K+Real.pi:=midpoint_dist_bound hK hx
      ⟨ha.le.trans hy₀.1,hy₀.2.trans (by linarith)⟩
    have hseg:∀s∈Icc (0:ℝ) 1,z+s•(w-z)∈P:=by
      intro s hs
      change Real.pi/2+s*(y₀-Real.pi/2)∈Icc a (Real.pi-a)∧
        t+s*(x-t)∈Icc (t-K) (t+K)
      exact ⟨interpolate_Icc ⟨haπ.le,by linarith⟩ hy₀ hs,interpolate_Icc htI hx hs⟩
    obtain ⟨l,h⟩:=Hseg P u z w hdist hseg Hlocal
    change nativeOpenAxisNormalDensity S true 0 (microscopicEuclidean (Real.pi/2,t))≤
      Cseg*nativeOpenAxisNormalDensity S true 0 (microscopicEuclidean (y₀,x)) at l
    change nativeOpenAxisNormalDensity S true 0 (microscopicEuclidean (y₀,x))≤
      Cseg*nativeOpenAxisNormalDensity S true 0 (microscopicEuclidean (Real.pi/2,t)) at h
    rw [normal_density_eq,normal_density_eq,Real.sin_pi_div_two,one_mul] at l h
    change F t (Real.pi/2)≤Cseg*(Real.sin y₀*F x y₀) at l
    change Real.sin y₀*F x y₀≤Cseg*F t (Real.pi/2) at h
    have hSmin:m≤Real.sin y₀:=hmin hy₀
    constructor
    · calc
        _≤Cseg*(Real.sin y₀*F x y₀):=l
        _≤Cseg*(1*F x y₀):=mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Real.sin_le_one _) (Fpos x hx _).le) (by linarith)
        _≤Ci*F x y₀:=by rw [one_mul];exact mul_le_mul_of_nonneg_right hCi' (Fpos x hx _).le
    · have E:m*F x y₀≤Cseg*F t (Real.pi/2):=
        (mul_le_mul_of_nonneg_right hSmin (Fpos x hx _).le).trans h
      change F x y₀≤(Cseg/m)*F t (Real.pi/2)
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hm).mpr (by simpa [mul_comm] using E)
  have Axis(north:Bool):∀d e,d∈Icc 0 a→e∈Icc 0 a→
      F x (if north then d else Real.pi-d)≤Ca*F x (if north then e else Real.pi-e):=by
    have h1:4*Ra≤x:=(le_max_left _ _).trans (ht.trans hx.1)
    have h2:x+4*Ra≤S.μ*Real.pi:=by linarith [hx.2,le_max_left (4*Ra) (2*Ri)]
    obtain ⟨_,V,_,_,_,_,HH⟩:=HA S T hS hT hAl hAr north x h1 h2
    exact axis_same_meridian_compare S north (xpos x hx).1 (xpos x hx).2 ha.le haRa haπ.le hKa HH
  have finish(y₀:ℝ)(hy₀:y₀∈Icc a (Real.pi-a))
      (hh:F x y≤Ca*F x y₀∧F x y₀≤Ca*F x y):
      F t (Real.pi/2)≤Ca*Ci*F x y∧F x y≤Ca*Ci*F t (Real.pi/2):=by
    obtain ⟨l,h⟩:=interior y₀ hy₀
    constructor
    · calc
        _≤Ci*F x y₀:=l
        _≤Ci*(Ca*F x y):=mul_le_mul_of_nonneg_left hh.2 (by linarith)
        _=_:=by ring
    · calc
        _≤Ca*F x y₀:=hh.1
        _≤Ca*(Ci*F t (Real.pi/2)):=mul_le_mul_of_nonneg_left h (by linarith)
        _=_:=by ring
  by_cases hlow:y<a
  · apply finish a ⟨le_rfl,by linarith⟩
    have hya:y∈Icc 0 a:=⟨hy.1,hlow.le⟩
    have haa:a∈Icc 0 a:=⟨ha.le,le_rfl⟩
    simpa only [ite_true] using And.intro (Axis true y a hya haa) (Axis true a y haa hya)
  · by_cases hhigh:Real.pi-a<y
    · apply finish (Real.pi-a) ⟨by linarith,le_rfl⟩
      have hya:Real.pi-y∈Icc 0 a:=⟨by linarith [hy.2],by linarith⟩
      have haa:a∈Icc 0 a:=⟨ha.le,le_rfl⟩
      simpa only [Bool.false_eq_true,ite_false,sub_sub_cancel] using And.intro
        (Axis false (Real.pi-y) a hya haa) (Axis false a (Real.pi-y) haa hya)
    · apply finish y ⟨le_of_not_gt hlow,le_of_not_gt hhigh⟩
      have H:F x y≤Ca*F x y:=by nlinarith [mul_nonneg (sub_nonneg.mpr hCa) (Fpos x hx y).le]
      exact ⟨H,H⟩

/-- The actual positive lapse comparison, under explicit two-sided
regular axial-profile bounds on the translated belt. -/
theorem fixedSpin_translated_lapse_ratio_of_axial_caps {Λ J A δ K m M:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hK:0≤K)(hm:0<m)(hmM:m≤M):
    ∃margin>0,∃C≥1,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀t:ℝ,margin≤t-K→t+K+margin≤S.μ*Real.pi→
      (∀x∈Icc (t-K) (t+K),∀y∈Icc (0:ℝ) Real.pi,m≤S.v₀ (x/S.μ,y)∧S.v₀ (x/S.μ,y)≤M)→
      ∀x∈Icc (t-K) (t+K),∀y∈Icc (0:ℝ) Real.pi,
        S.U (t/S.μ,Real.pi/2)/C≤S.U (x/S.μ,y)∧
        S.U (x/S.μ,y)≤C*S.U (t/S.μ,Real.pi/2):=by
  obtain ⟨margin,hmargin,C,hC,H⟩:=fixedSpin_translated_regular_density_ratio (A:=A) hΛ hJ hδ hδπ hK
  let C':=C*(M/m)
  have hC':1≤C':=by
    have h:1≤M/m:=(le_div_iff₀ hm).mpr (by simpa using hmM)
    exact one_le_mul_of_one_le_of_one_le hC h
  refine ⟨margin,hmargin,C',hC',?_⟩
  intro S T hS hT hAl hAr t ht ht' hv x hx y hy
  have htI:t∈Icc (t-K) (t+K):=⟨by linarith,by linarith⟩
  obtain ⟨l,h⟩:=H S T hS hT hAl hAr t ht ht' x hx y hy
  obtain ⟨vl,vh⟩:=hv x hx y hy
  obtain ⟨vl₀,vh₀⟩:=hv t htI (Real.pi/2) ⟨by positivity,by linarith [Real.pi_pos]⟩
  have hU:=physicalU_pos S (x:=x) y (by linarith [hx.1]) (by linarith [hx.2])
  have hU₀:=physicalU_pos S (x:=t) (Real.pi/2) (by linarith) (by linarith)
  let U:=S.U (x/S.μ,y)
  let U₀:=S.U (t/S.μ,Real.pi/2)
  have l' : U₀*m≤C*(U*M):=
    (mul_le_mul_of_nonneg_left vl₀ hU₀.le).trans
      (l.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left vh hU.le) (by linarith)))
  have h' : U*m≤C*(U₀*M):=
    (mul_le_mul_of_nonneg_left vl hU.le).trans
      (h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left vh₀ hU₀.le) (by linarith)))
  have Cmul:C'*m=C*M:=by unfold C';field_simp [hm.ne']
  have A:U₀≤C'*U:=by
    apply le_of_mul_le_mul_right ?_ hm
    rw [mul_right_comm,Cmul]
    simpa [mul_assoc,mul_comm,mul_left_comm] using l'
  have B:U≤C'*U₀:=by
    apply le_of_mul_le_mul_right ?_ hm
    rw [mul_right_comm,Cmul]
    simpa [mul_assoc,mul_comm,mul_left_comm] using h'
  exact ⟨(div_le_iff₀ (zero_lt_one.trans_le hC')).mpr (by simpa [mul_comm] using A),B⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
