/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAwayWindowAllOrders
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualWindowProfileReconstruction
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualWindowJetBound
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalWindowAffineJet
public import TruthMines.Results.KerrDeSitterUniqueness.NativeUniformTranslatedLapseRatio
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedCylinderSmoothLimit
import all TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedCylinderSmoothLimit
import Mathlib.Tactic

/-! The genuine translated, midpoint-normalized lapse has local uniform
bounds for every finite jet order, even at the two axes. The ordinary-axis
radius is selected before the interior angular margin; the local
normalization is changed using the actual finite belt lapse ratio.
Polar reflection preserves the derivative norms of all four actual
profiles. The two positive floors use the same belt estimate and the
already uniform regular axial logarithm. No limit geometry is asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Metric Filter Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem translatedPacked_reflect (b:ℝ)(z:E₂):
    windowPolarReflectionIso true z+microscopicEuclidean (0,b)=
      microscopicEuclidean (z 0,b-z 1):=by
  rw [windowPolarReflectionIso_apply,add_comm]
  change polarAffine 0 b true z=_
  have H:=polarAffine_coords 0 b true z
  ext i
  fin_cases i
  · exact H.1.trans (zero_add _)
  · change (polarAffine 0 b true z) 1=b-z 1
    simpa [sub_eq_add_neg] using H.2

/-- Actual polar reflection is an isometry of the full derivative
norm, for any of the four profiles and any finite order. -/
theorem translatedCylinderProfile_jet_reflect (S:Space)(T:GlobalTwist S)
    (c:ℝ)(i:Fin 4)(k:ℕ)(z:E₂):
    let f:=translatedCylinderProfile S T c i
    ‖iteratedFDeriv ℝ k f (microscopicEuclidean (z 0,-z 1))‖=
      ‖iteratedFDeriv ℝ k f z‖ ∧
    ‖iteratedFDeriv ℝ k f (microscopicEuclidean (z 0,2*Real.pi-z 1))‖=
      ‖iteratedFDeriv ℝ k f z‖:=by
  dsimp only
  let f:=translatedCylinderProfile S T c i
  have H (b:ℝ)(h:∀w:E₂,f (microscopicEuclidean (w 0,b-w 1))=f w):
      ‖iteratedFDeriv ℝ k f (microscopicEuclidean (z 0,b-z 1))‖=‖iteratedFDeriv ℝ k f z‖:=by
    have he:(fun w:E₂=>f (windowPolarReflectionIso true w+microscopicEuclidean (0,b)))=f:=by
      funext w
      rw [translatedPacked_reflect]
      exact h w
    have J:=windowAffine_iteratedFDeriv_norm (windowPolarReflectionIso true)
      (microscopicEuclidean (0,b)) f k z
    rw [he,translatedPacked_reflect] at J
    exact J.symm
  constructor
  · simpa only [zero_sub] using H 0 (fun w=>by
      rw [zero_sub]
      exact (translatedCylinderProfile_reflect S T c i (w 0) (w 1)).1.trans
        (congrArg f (microscopicEuclidean_leftInv w)))
  · exact H (2*Real.pi) (fun w=>
      (translatedCylinderProfile_reflect S T c i (w 0) (w 1)).2.trans
        (congrArg f (microscopicEuclidean_leftInv w)))

private theorem translatedLapse_reference_eq (S:Space)(c:ℝ):
    translatedCylinderPoint S c (microscopicEuclidean (0,Real.pi/2))=(c/S.μ,Real.pi/2):=by
  rw [translatedCylinderPoint_packed,zero_add]

private theorem translatedLapse_reference_pos (S:Space){c:ℝ}
    (hc:0<c)(hc':c<S.μ*Real.pi):
    0<S.U (c/S.μ,Real.pi/2):=
  U_pos S ⟨⟨div_pos hc S.μ_pos,(div_lt_iff₀ S.μ_pos).2
    (by linarith only [hc',mul_comm S.μ Real.pi])⟩,
    ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩⟩

private theorem translatedLapse_jet_of_window {S:Space}(T:GlobalTwist S)
    {c:ℝ}{m k:ℕ}{α:ℝ≥0}{r N C:ℝ}{A:E₂→OrbitPlane}{w z:E₂}
    (hN:0≤N)(hk:k≤m)
    (hw:w∈ball 0 r)
    (hRef:0<S.U (c/S.μ,Real.pi/2))
    (hOrigin:0<S.U (A 0))
    (hRatio:S.U (A 0)≤C*S.U (c/S.μ,Real.pi/2))
    (H:LocalWindowHolderRep m α (fun x=>S.U (A x)/S.U (A 0)) r N)
    (htransport:∀f:OrbitPlane→ℝ,
      ‖iteratedFDeriv ℝ k (f∘A) w‖=
        ‖iteratedFDeriv ℝ k (physicalTargetScalar S f) (z+microscopicEuclidean (c,0))‖):
    ‖iteratedFDeriv ℝ k (translatedCylinderProfile S T c 0) z‖≤C*N:=by
  let d:=S.U (A 0)
  let a:=S.U (c/S.μ,Real.pi/2)
  let f:OrbitPlane→ℝ:=fun p=>S.U p/d
  let g:E₂→ℝ:=fun x=>physicalTargetScalar S f (x+microscopicEuclidean (c,0))
  have hlocal:‖iteratedFDeriv ℝ k (f∘A) w‖≤N:=H.jet_bound hN hk hw
  have hg:ContDiff ℝ ∞ g:=(((U_smooth S).div_const d).comp
    (physicalTargetPoint_smooth S)).comp (contDiff_id.add contDiff_const)
  have hscale:translatedCylinderProfile S T c 0=(d/a) • g:=by
    funext x
    change S.U (translatedCylinderPoint S c x) /
      S.U (translatedCylinderPoint S c (microscopicEuclidean (0,Real.pi/2))) =
      (d/a)*(S.U (translatedCylinderPoint S c x)/d)
    rw [translatedLapse_reference_eq]
    change _/a=_
    have hd:d≠0:=hOrigin.ne'
    have ha:a≠0:=hRef.ne'
    field_simp [ha,hd]
  have hgj:‖iteratedFDeriv ℝ k g z‖≤N:=by
    change ‖iteratedFDeriv ℝ k (fun x=>physicalTargetScalar S f
      (x+microscopicEuclidean (c,0))) z‖≤N
    rw [iteratedFDeriv_comp_add_right,←htransport f]
    exact hlocal
  have hcoef:0≤d/a:=div_nonneg hOrigin.le hRef.le
  have hcoef':d/a≤C:=(div_le_iff₀ hRef).2 hRatio
  rw [hscale,iteratedFDeriv_const_smul_apply ((hg.of_le (by simp)).contDiffAt),norm_smul,
    Real.norm_eq_abs,abs_of_nonneg hcoef]
  exact (mul_le_mul_of_nonneg_left hgj hcoef).trans (mul_le_mul_of_nonneg_right hcoef' hN)

/-- Uniform actual lapse jets on any fixed physical belt in the open
longitudinal region, including both poles. The margin and bound are
selected before the original spaces and all chart centers. -/
theorem fixedSpin_translated_lapse_principal_jet_bound {Λ J A δ K:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hK:0≤K)(m:ℕ):
    ∃margin>0,∃N≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀c:ℝ,margin≤c-K→c+K+margin≤S.μ*Real.pi→
      ∀k≤m,∀z:E₂,z 0∈Icc (-K) K→z 1∈Icc 0 Real.pi→
        ‖iteratedFDeriv ℝ k (translatedCylinderProfile S T c 0) z‖≤N:=by
  obtain ⟨ma,hma,_hmaCap,ra,hra,hram,hra1,Na,hNa,HA⟩:=
    fixedSpin_axis_physical_H_all_orders (A:=A) hΛ hJ hδ hδπ (Rcap:=1) zero_lt_one m
  obtain ⟨Ca,hCa,HCa⟩:=axisPhysicalWindow_profile_reconstruction_uniform
    (m:=m+1) (α:=1/3) (by omega) (by rw [←NNReal.coe_le_coe];norm_num) hNa
  let δi:=min (ra/4) (Real.pi/8)
  have hδi:0<δi:=lt_min (by positivity) (by positivity)
  have hδia:δi≤ra/4:=min_le_left _ _
  have hδiπ:δi<Real.pi/2:=(min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  obtain ⟨mi,hmi,_hmiCap,r,hr,_hrm,_hrδ,ri,hri,hrim,hriδ,hri1,hriR,Ki,_hKi,Ni,hNi,HI⟩:=
    fixedSpin_interior_physical_H_all_orders (A:=A) hΛ hJ hδi hδiπ (Rcap:=1) zero_lt_one m
  obtain ⟨Ci,hCi,HCi⟩:=interiorPhysicalWindow_profile_reconstruction_uniform
    (m:=m+1) (α:=1/3) (by omega) (by rw [←NNReal.coe_le_coe];norm_num) hNi hδi
  obtain ⟨M,hM,C,hC,HC⟩:=fixedSpin_translated_lapse_ratio (A:=A) hΛ hJ hδ hδπ hK
  let margin:=max M (max (4*ma) (2*mi))
  have hmargin:0<margin:=hM.trans_le (le_max_left _ _)
  refine ⟨margin,hmargin,C*max Ca Ci,mul_nonneg (by linarith) (hCa.trans (le_max_left _ _)),?_⟩
  intro S T hS hT hAl hAr c hc hc' k hk z hz0 hz1
  have hcM:M≤c-K:=(le_max_left _ _).trans hc
  have hcM':c+K+M≤S.μ*Real.pi:=by
    have h:=le_max_left M (max (4*ma) (2*mi));linarith
  have hRef:=translatedLapse_reference_pos S (c:=c) (by linarith) (by linarith)
  let x:=c+z 0
  have hx:x∈Icc (c-K) (c+K):=⟨by dsimp[x];linarith [hz0.1],by dsimp[x];linarith [hz0.2]⟩
  have hxa:4*ma≤x:=by
    have h:4*ma≤margin:=(le_max_left _ _).trans (le_max_right _ _)
    linarith [hx.1]
  have hxa':x+4*ma≤S.μ*Real.pi:=by
    have h:4*ma≤margin:=(le_max_left _ _).trans (le_max_right _ _)
    linarith [hx.2]
  have hxi:2*mi≤x:=by
    have h:2*mi≤margin:=(le_max_right _ _).trans (le_max_right _ _)
    linarith [hx.1]
  have hxi':x+2*mi≤S.μ*Real.pi:=by
    have h:2*mi≤margin:=(le_max_right _ _).trans (le_max_right _ _)
    linarith [hx.2]
  have ratio(y:ℝ)(hy:y∈Icc 0 Real.pi):
      0<S.U (x/S.μ,y)∧S.U (x/S.μ,y)≤C*S.U (c/S.μ,Real.pi/2):=by
    obtain ⟨H₁,H₂⟩:=HC S T hS hT hAl hAr c hcM hcM' x hx y hy
    exact ⟨(div_pos hRef (by linarith)).trans_le H₁,H₂⟩
  have axis (north:Bool)(d:ℝ)(hd:0≤d)(hd':d≤δi)
      (hy:z 1=(if north then d else Real.pi-d)):
      ‖iteratedFDeriv ℝ k (translatedCylinderProfile S T c 0) z‖≤C*max Ca Ci:=by
    let Aorb:=axisPhysicalOrbit S north x∘euclideanPlane
    let w:=microscopicEuclidean (d,0)
    have hw:w∈ball 0 ra:=by
      apply mem_ball_zero_iff.mpr
      exact (microscopicEuclidean_norm_le (d,0)).trans_lt (by
        simp only [abs_of_nonneg hd,abs_zero,add_zero];linarith)
    have H:=HA S T hS hT hAl hAr north x hxa hxa'
    have R:= (HCa S north x ra hra (by linarith) (by linarith)
      (by linarith) H.density_rep H.axial_rep).2
    have hO:Aorb 0=(x/S.μ,if north then 0 else Real.pi):=by
      simp [Aorb,axisPhysicalOrbit_coords,euclideanPlane_apply]
    have hY:(if north then (0:ℝ) else Real.pi)∈Icc 0 Real.pi:=by
      cases north <;> simp [Real.pi_pos.le]
    obtain ⟨hOrigin,hRatio⟩:=ratio _ hY
    have hwA:axisWindow_affine north x w=z+microscopicEuclidean (c,0):=by
      obtain ⟨h0,h1⟩:=axisWindow_affine_coords north x w
      ext i
      fin_cases i
      · simpa [x,w,microscopicEuclidean,PiLp.add_apply,add_comm] using h0
      · change (axisWindow_affine north x w) 1=z 1+0
        rw [h1,add_zero]
        exact hy.symm
    have HJ(f:OrbitPlane→ℝ):
        ‖iteratedFDeriv ℝ k (f∘Aorb) w‖=
        ‖iteratedFDeriv ℝ k (physicalTargetScalar S f) (z+microscopicEuclidean (c,0))‖:=by
      rw [←hwA]
      exact axisWindow_affine_jet_norm S north x f k w
    have H' := translatedLapse_jet_of_window (A:=Aorb) (C:=C) T hCa (by omega : k≤m+1) hw hRef
      (by rwa [hO]) (by rwa [hO]) R HJ
    exact H'.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
  by_cases hn:z 1≤δi
  · exact axis true (z 1) hz1.1 hn rfl
  by_cases hs:Real.pi-z 1≤δi
  · exact axis false (Real.pi-z 1) (sub_nonneg.mpr hz1.2) hs (by simp)
  have hyi:z 1∈Icc δi (Real.pi-δi):=⟨by linarith,by linarith⟩
  let ci:=microscopicEuclidean (z 1,x)
  let Aorb:=interiorAxialChart S ci
  have hci0:ci 0=z 1:=rfl
  have hci1:ci 1=x:=rfl
  have H:=HI S T hS hT hAl hAr ci (by rwa [hci0]) (by rwa [hci1]) (by rwa [hci1])
  have R:=(HCi S ci ri r hri (by linarith) hriR.le (by linarith)
    (by rw [hci0];exact hyi.1) (by rw [hci0];exact hyi.2)
    (by rw [hci1];linarith) (by rw [hci1];linarith) H.density_rep H.axial_rep).2
  have hO:Aorb 0=(x/S.μ,z 1):=by
    unfold Aorb interiorAxialChart
    rw [nativeOpenAxisNormalChart_coords]
    simp [hci0,hci1]
  obtain ⟨hOrigin,hRatio⟩:=ratio _ hz1
  have hW:interiorWindow_affine ci (0:E₂)=z+microscopicEuclidean (c,0):=by
    obtain ⟨h0,h1⟩:=interiorWindow_affine_coords ci 0
    ext i
    fin_cases i
    · simpa [hci1,x,PiLp.add_apply,microscopicEuclidean,add_comm] using h0
    · simpa [hci0,PiLp.add_apply,microscopicEuclidean] using h1
  have HJ(f:OrbitPlane→ℝ):
      ‖iteratedFDeriv ℝ k (f∘Aorb) (0:E₂)‖=
        ‖iteratedFDeriv ℝ k (physicalTargetScalar S f) (z+microscopicEuclidean (c,0))‖:=by
    rw [←hW]
    exact interiorWindow_affine_jet_norm S ci f k 0
  have H':=translatedLapse_jet_of_window (A:=Aorb) (C:=C) T hCi (by omega : k≤m+1)
    (mem_ball_self hri) hRef (by rwa [hO]) (by rwa [hO]) R HJ
  exact H'.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))

private theorem translatedCompact_horizontal_bound {K:Set E₂}(hK:IsCompact K):
    ∃B≥0,∀z∈K,z 0∈Icc (-B) B:=by
  obtain ⟨b,hb⟩:=hK.exists_bound_of_continuousOn
    (EuclideanSpace.proj (0:Fin 2)).continuous.continuousOn
  let B:=max b 0
  refine ⟨B,le_max_right _ _,fun z hz=>?_⟩
  have h:|z 0|≤B:=(hb z hz).trans (le_max_left _ _)
  exact abs_le.mp h

/-- The literal normalized-lapse component of the translated sequence
satisfies the full all-order local jet input to smooth extraction. -/
theorem translatedCylinder_lapse_profile_derivative_cap {Λ J A δ η:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(_hη:0<η)(hηπ:η≤Real.pi)
    (S:ℕ→Space)(T:(n:ℕ)→GlobalTwist (S n))(c:ℕ→ℝ)
    (hS:∀n,(S n).Λ=Λ)(hT:∀n,(T n).J=J)
    (hAl:∀n,(S n).horizonAreaLeft≤A)(hAr:∀n,(S n).horizonAreaRight≤A)
    (hleft:Tendsto c atTop atTop)
    (hright:Tendsto (fun n=>(S n).μ*Real.pi-c n) atTop atTop):
    ∀(m:ℕ)(K:Set E₂),IsCompact K→K⊆nativeCornerStrip (-η) (Real.pi+η)→
      ∃M≥0,∀ᶠ n in atTop,∀k≤m,∀z∈K,
        ‖iteratedFDeriv ℝ k (translatedCylinderProfile (S n) (T n) (c n) 0) z‖≤M:=by
  intro m K hK hKU
  obtain ⟨B,hB,HB⟩:=translatedCompact_horizontal_bound hK
  obtain ⟨margin,hmargin,M,hM,H⟩:=
    fixedSpin_translated_lapse_principal_jet_bound (A:=A) hΛ hJ hδ hδπ hB m
  refine ⟨M,hM,?_⟩
  filter_upwards [hleft.eventually (eventually_ge_atTop (margin+B)),
    hright.eventually (eventually_ge_atTop (margin+B))] with n hn hn'
  have Hp:=H (S n) (T n) (hS n) (hT n) (hAl n) (hAr n) (c n)
    (by linarith) (by linarith)
  intro k hk z hz
  have hZ:=HB z hz
  have hY:=hKU hz
  have hR:=translatedCylinderProfile_jet_reflect (S n) (T n) (c n) 0 k z
  by_cases h:z 1<0
  · rw [←hR.1]
    exact Hp k hk (microscopicEuclidean (z 0,-z 1)) hZ
      ⟨by change 0≤ -z 1;linarith,by change -z 1≤Real.pi;linarith [hY.1]⟩
  by_cases h':Real.pi<z 1
  · rw [←hR.2]
    exact Hp k hk (microscopicEuclidean (z 0,2*Real.pi-z 1)) hZ
      ⟨by change 0≤2*Real.pi-z 1;linarith [hY.2],
      by change 2*Real.pi-z 1≤Real.pi;linarith⟩
  exact Hp k hk z hZ ⟨le_of_not_gt h,le_of_not_gt h'⟩

/-- The two actual positive floors on every compact principal window. -/
theorem translatedCylinder_profile_positive_floors {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)
    (S:ℕ→Space)(T:(n:ℕ)→GlobalTwist (S n))(c:ℕ→ℝ)
    (hS:∀n,(S n).Λ=Λ)(hT:∀n,(T n).J=J)
    (hAl:∀n,(S n).horizonAreaLeft≤A)(hAr:∀n,(S n).horizonAreaRight≤A)
    (hleft:Tendsto c atTop atTop)
    (hright:Tendsto (fun n=>(S n).μ*Real.pi-c n) atTop atTop):
    ∀K:Set E₂,IsCompact K→K⊆translatedCylinderPrincipal→
      ∃m>0,∀ᶠ n in atTop,∀z∈K,
        m≤translatedCylinderProfile (S n) (T n) (c n) 0 z ∧
        m≤translatedCylinderProfile (S n) (T n) (c n) 1 z:=by
  intro K hK hKP
  obtain ⟨B,hB,HB⟩:=translatedCompact_horizontal_bound hK
  obtain ⟨margin,hmargin,C,hC,HC⟩:=fixedSpin_translated_lapse_ratio (A:=A) hΛ hJ hδ hδπ hB
  obtain ⟨N,_hN,HN⟩:=fixedSpin_regularLogV_uniform_bound (A:=A) hΛ hJ hδ hδπ
  let a:=min C⁻¹ (Real.exp (-N))
  refine ⟨a,lt_min (inv_pos.mpr (by linarith)) (Real.exp_pos _),?_⟩
  filter_upwards [hleft.eventually (eventually_ge_atTop (margin+B)),
    hright.eventually (eventually_ge_atTop (margin+B))] with n hn hn'
  intro z hz
  have hx:(c n+z 0)∈Icc (c n-B) (c n+B):=⟨by linarith [(HB z hz).1],by linarith [(HB z hz).2]⟩
  have hy:z 1∈Icc 0 Real.pi:=hKP hz
  have hRef:=translatedLapse_reference_pos (S n) (c:=c n) (by linarith) (by linarith)
  have hL:=(HC (S n) (T n) (hS n) (hT n) (hAl n) (hAr n)
    (c n) (by linarith) (by linarith) _ hx _ hy).1
  have hP:translatedCylinderPoint (S n) (c n) z∈Icc 0 Real.pi×ˢIcc 0 Real.pi:=by
    rw [translatedCylinderPoint_eq]
    exact ⟨⟨div_nonneg (by linarith [hx.1]) (S n).μ_pos.le,
      (div_le_iff₀ (S n).μ_pos).2 (by linarith [hx.2,mul_comm (S n).μ Real.pi])⟩,hy⟩
  have hV:=Real.exp_le_exp.mpr (abs_le.mp
    (HN (S n) (T n) (hS n) (hT n) (hAl n) (hAr n) _ hP)).1
  rw [regularLogV,Real.exp_log (vProfile_pos (S n) _)] at hV
  refine ⟨(min_le_left _ _).trans ?_,(min_le_right _ _).trans hV⟩
  change C⁻¹≤(S n).U (translatedCylinderPoint (S n) (c n) z)/
    (S n).U (translatedCylinderPoint (S n) (c n) (microscopicEuclidean (0,Real.pi/2)))
  rw [translatedLapse_reference_eq,translatedCylinderPoint_eq]
  apply (le_div_iff₀ hRef).2
  simpa [div_eq_mul_inv,mul_comm,add_comm] using hL

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
