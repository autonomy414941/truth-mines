/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0NormalizedDensity
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenHorizonDensityHarnack
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInteriorDensityBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisSigmaUpper
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisAxialBounds
import Mathlib.Tactic

/-! # Fixed-time positive first moment of the actual corner density

The away-axis horizon profile has a true lower bound after division
by its own constant surface gravity. A hypothetical sequence with
arbitrarily small first moment at a fixed time contradicts the actual
open-horizon density comparison and the interior logarithmic gradient
bound along a fixed physical inward segment. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem corner_horizonProfile_div_kappa (S:Space)(left:Bool){y:ℝ}(hy:y∈Icc 0 Real.pi):
    horizonDensityProfile S (!left) (0,y)/logCornerKappa S left=
      Real.exp (S.a (logCornerSide left,y))*S.V (logCornerSide left,y):=by
  have hside:horizonOrbit S (!left) (0,y)=(logCornerSide left,y):=by
    cases left <;> simp [horizonOrbit,logCornerSide]
  have hx:logCornerSide left=0∨logCornerSide left=Real.pi:=by cases left <;> simp [logCornerSide]
  have hκ:=horizon_surfaceGravity_constant S hx hy
  unfold logCornerKappa horizonDensityProfile horizonNumerator
  rw [hside,←hκ]
  simp only [zero_div,sineRatio_zero,mul_one]
  unfold surfaceGravityProfile
  rw [Real.exp_neg]
  field_simp [(uProfile_pos S (logCornerSide left,y)).ne',S.μ_pos.ne',Real.exp_ne_zero]

private def inwardPhysicalPoint (S:Space)(left:Bool)(s y:ℝ):E₂:=
  microscopicEuclidean (if left then s else S.μ*Real.pi-s,y)

private theorem inwardPhysicalPoint_target (S:Space)(left:Bool)(s y:ℝ):
    physicalTargetPoint S (inwardPhysicalPoint S left s y)=horizonOrbit S (!left) (s,y):=by
  unfold physicalTargetPoint inwardPhysicalPoint
  rw [microscopicEuclidean_plane]
  cases left <;> simp [horizonOrbit]
  field_simp [S.μ_pos.ne']

private theorem inwardPhysicalPoint_rho (S:Space)(T:GlobalTwist S)(left:Bool)(s y:ℝ):
    physicalCoord S T 0 (inwardPhysicalPoint S left s y)=s*horizonDensityProfile S (!left) (s,y):=by
  change (actualTargetBackground S T).ρ (physicalTargetPoint S (inwardPhysicalPoint S left s y))=_
  rw [inwardPhysicalPoint_target,show (actualTargetBackground S T).ρ=(fun z=>S.U z*S.V z) from nativeRegularFields_rho S T]
  exact (horizonDensityProfile_radius S (!left) (s,y)).symm

private theorem inwardPhysicalPoint_margin (S:Space)(left:Bool){δ s y:ℝ}
    (hs:δ≤s)(hs':s≤S.μ*Real.pi-δ)(hy:y∈Icc δ (Real.pi-δ)):
    (inwardPhysicalPoint S left s y) 0∈Icc δ (S.μ*Real.pi-δ)∧
      (inwardPhysicalPoint S left s y) 1∈Icc δ (Real.pi-δ):=by
  cases left <;> simp [inwardPhysicalPoint,microscopicEuclidean,hy,hs,hs']
  constructor <;> linarith

private theorem inwardPhysicalPoint_dist (S:Space)(left:Bool)(a b y:ℝ):
    ‖inwardPhysicalPoint S left b y-inwardPhysicalPoint S left a y‖=|b-a|:=by
  rw [PiLp.norm_eq_of_L2]
  cases left <;> simp [inwardPhysicalPoint,microscopicEuclidean,PiLp.sub_apply,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,Real.sqrt_sq_eq_abs]
  exact abs_sub_comm a b

private theorem inward_density_compare {Λ J δ:ℝ}(hΛ:0<Λ)(hJ:J≠0)
    (hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃C≥1,∀(S:Space)(T:GlobalTwist S)(left:Bool)(a b y:ℝ),S.Λ=Λ → T.J=J →
      δ≤a → a≤b → b≤S.μ*Real.pi-δ → y∈Icc δ (Real.pi-δ) →
      physicalCoord S T 0 (inwardPhysicalPoint S left a y)≤
        Real.exp (C*(b-a))*physicalCoord S T 0 (inwardPhysicalPoint S left b y):=by
  obtain ⟨C,hC,H⟩:=nativeInterior_density_harnack_gradient hΛ hJ hδ hδ'
    (R:=δ/16) (by positivity) (by linarith)
  refine ⟨C,hC,?_⟩
  intro S T left a b y hS hT ha hab hb hy
  let K:=euclideanPlane⁻¹' (Icc δ (S.μ*Real.pi-δ)×ˢIcc δ (Real.pi-δ))
  have hK:Convex ℝ K:=((convex_Icc _ _).prod (convex_Icc _ _)).linear_preimage euclideanPlane.toLinearMap
  have hsub:K⊆interiorDomain2 S:=by
    intro z hz
    change z 0∈Icc δ (S.μ*Real.pi-δ)∧z 1∈Icc δ (Real.pi-δ) at hz
    change z 0∈Ioo 0 (S.μ*Real.pi)∧z 1∈Ioo 0 Real.pi
    exact ⟨⟨hδ.trans_le hz.1.1,by linarith [hz.1.2]⟩,⟨hδ.trans_le hz.2.1,by linarith [hz.2.2]⟩⟩
  let f:=fun z=>Real.log (physicalCoord S T 0 z)
  have hfs:ContDiffOn ℝ ∞ f (interiorDomain2 S):=(physicalCoord_smoothOn S T 0).log
    (fun z hz=>(physicalCoord_rho_pos S T hz).ne')
  have hfg:∀z∈K,‖fderiv ℝ f z‖≤C:=by
    intro z hz
    have J:=H S T z hS hT hz.1 hz.2
    exact (J.2 z (mem_closedBall_self (by positivity))).2.2
  let x:=inwardPhysicalPoint S left a y
  let z:=inwardPhysicalPoint S left b y
  have hx:x∈K:=inwardPhysicalPoint_margin S left ha (hab.trans hb) hy
  have hz:z∈K:=inwardPhysicalPoint_margin S left (ha.trans hab) hb hy
  have HH:=hK.norm_image_sub_le_of_norm_fderiv_le
    (fun v hv=>(hfs.contDiffAt ((interiorDomain2_open S).mem_nhds (hsub hv))).differentiableAt (by simp)) hfg hz hx
  rw [Real.norm_eq_abs,show ‖x-z‖=|a-b| from inwardPhysicalPoint_dist S left b a y,
    abs_of_nonpos (sub_nonpos.mpr hab)] at HH
  have hDiff:f x-f z≤C*(b-a):=(le_abs_self _).trans (by convert HH using 1;ring)
  have hp:0<physicalCoord S T 0 x:=physicalCoord_rho_pos S T (hsub hx)
  have hq:0<physicalCoord S T 0 z:=physicalCoord_rho_pos S T (hsub hz)
  have HE:=Real.exp_le_exp.mpr (show f x≤C*(b-a)+f z by linarith)
  rw [Real.exp_add] at HE
  unfold f at HE
  rw [Real.exp_log hp,Real.exp_log hq] at HE
  exact HE

private theorem horizonLift4_radial_point (a y:ℝ)(ha:0≤a):
    radialPoint4 (WithLp.toLp 2 (![a,0,0,y]:Fin 4 → ℝ))=(a,y):=by
  unfold radialPoint4
  have H:=radialNorm4_sq (WithLp.toLp 2 (![a,0,0,y]:Fin 4 → ℝ))
  change ‖radialProj4 (WithLp.toLp 2 (![a,0,0,y]:Fin 4 → ℝ))‖^2=a^2+(0:ℝ)^2+0^2 at H
  norm_num at H
  have H':‖radialProj4 (WithLp.toLp 2 (![a,0,0,y]:Fin 4 → ℝ))‖=a:=by nlinarith [norm_nonneg (radialProj4 (WithLp.toLp 2 (![a,0,0,y]:Fin 4 → ℝ)))]
  rw [H']
  rfl

private theorem horizonLift4_radial_dist (a y:ℝ)(ha:0≤a):
    dist (WithLp.toLp 2 (![a,0,0,y]:Fin 4 → ℝ)) (nativeOpenHorizonCenter4 y)=a:=by
  rw [dist_eq_norm,PiLp.norm_eq_of_L2]
  simp [nativeOpenHorizonCenter4,PiLp.sub_apply,Fin.sum_univ_four,Real.norm_eq_abs,sq_abs,Real.sqrt_sq_eq_abs,abs_of_nonneg ha]

/-- At every prescribed sufficiently late but fixed cylinder time,
there is a genuine positive lower bound on the first sine density
moment throughout the fixed-spin admissible class. The lower bound
may depend on that fixed time; no rate or turning regime is claimed. -/
theorem nativeCornerDensityMoment_uniform_initial_floor {Λ J A r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(left north:Bool):
    ∃Tmin≥2,∀Tstar≥Tmin,∃m>0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ  →  T.J=J  →  S.horizonAreaLeft≤A  →  S.horizonAreaRight≤A  →  r0≤S.μ*Real.pi/2  →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      m≤nativeCornerDensityMoment S T left north r0 Tstar:=by
  obtain ⟨Tmin,hTmin,c,hc,C,hC,H⟩:=nativeCornerD0NormalizedDensity_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax (L:=0) (by norm_num) left north
  refine ⟨Tmin,hTmin,?_⟩
  intro t ht
  by_contra! hbad
  have Hbad(n:ℕ):∃(S:Space)(T:GlobalTwist S),S.Λ=Λ∧T.J=J∧
      S.horizonAreaLeft≤A∧S.horizonAreaRight≤A∧r0≤S.μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B)∧
      nativePolarNormalization S T r0 δ B d≤Mmax∧nativeCornerDensityMoment S T left north r0 t<1/((n:ℝ)+1):=
    hbad _ (by positivity)
  choose S T hS hT hLeft hRight hrx hb hM hsmall using Hbad
  let θ:=Real.pi/4
  let X:=logCornerX r0 (t,θ)
  let Y:=logCornerY r0 (t,θ)
  let y:=logCornerSide north+logCornerSign north*Y
  have ht0:0≤t:=by linarith [hTmin.trans ht]
  have hθ:θ∈Ioo 0 (Real.pi/2):=⟨by positivity,by dsimp [θ];linarith [Real.pi_pos]⟩
  have hX:0<X:=mul_pos (logCornerRadius_pos hr _) (Real.cos_pos_of_mem_Ioo ⟨by dsimp [θ];linarith [Real.pi_pos],hθ.2⟩)
  have hY:0<Y:=mul_pos (logCornerRadius_pos hr _) (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos]))
  have hXr:X≤r0:=(mul_le_of_le_one_right (logCornerRadius_pos hr _).le (Real.cos_le_one θ)).trans (logCornerRadius_le hr.le ht0)
  have hYr:Y≤r0:=(mul_le_of_le_one_right (logCornerRadius_pos hr _).le (Real.sin_le_one θ)).trans (logCornerRadius_le hr.le ht0)
  let δy:=min (Y/2) (Real.pi/4)
  have hδy:0<δy:=lt_min (by positivity) (by positivity)
  have hδy':δy<Real.pi/2:=(min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hy:y∈Icc δy (Real.pi-δy):=by
    have hδY:δy≤Y/2:=min_le_left _ _
    have hδπ':δy≤Real.pi/4:=min_le_right _ _
    cases north <;> simp [y,logCornerSide,logCornerSign] <;> constructor <;> linarith
  obtain ⟨Cσ,hCσ,Hσ⟩:=fixedSpin_awayAxis_sigma_bounds (A:=A) hΛ hJ hδy hδy'
  obtain ⟨V0,hV0,HV⟩:=fixedSpin_awayAxis_X_floor (A:=A) hΛ hJ hδy hδy'
  let F:=Real.exp (-Cσ)*Real.sqrt V0
  have hF:0<F:=mul_pos (Real.exp_pos _) (Real.sqrt_pos_of_pos hV0)
  have hfloor(n:ℕ):F≤horizonDensityProfile (S n) (!left) (0,y)/logCornerKappa (S n) left:=by
    let p:OrbitPlane:=(logCornerSide left,y)
    have hp:p∈Icc 0 Real.pi×ˢIcc δy (Real.pi-δy):=⟨by cases left <;> simp [p,logCornerSide,Real.pi_pos.le],hy⟩
    have hσ:=Hσ (S n) (T n) (hS n) (hT n) (hLeft n) (hRight n) p hp
    have hV:=HV (S n) (T n) (hS n) (hT n) (hLeft n) (hRight n) p hp
    have hv:0<(S n).V p:=by
      have hy0:0<y:=hδy.trans_le hy.1
      have hyπ:y<Real.pi:=by linarith [hy.2]
      exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hy0 hyπ) (vProfile_pos (S n) _)
    have hv':Real.sqrt V0≤(S n).V p:=(Real.sqrt_le_iff.mpr ⟨hv.le,hV⟩)
    have hσ':Real.exp (-Cσ)≤Real.exp ((S n).a p):=Real.exp_le_exp.mpr (abs_le.mp hσ).1
    rw [corner_horizonProfile_div_kappa (S n) left ⟨hδy.le.trans hy.1,by linarith [hy.2]⟩]
    exact mul_le_mul hσ' hv' (Real.sqrt_nonneg _) (Real.exp_nonneg _)
  obtain ⟨R,hR,HR⟩:=nativeOpenHorizon_density_harnack_local hΛ hJ hδy hδy'
    S T (fun _=> !left) (fun _=>y) hS hT hLeft hRight (fun _=>hy)
  let a:=min (R/2) (X/2)
  have ha:0<a:=lt_min (by positivity) (by positivity)
  have haX:a≤X/2:=min_le_right _ _
  have haR:a≤R/2:=min_le_left _ _
  let p4:E₄:=WithLp.toLp 2 ![a,0,0,y]
  have hp4:p4∈closedBall (nativeOpenHorizonCenter4 y) R:=mem_closedBall.mpr
    ((horizonLift4_radial_dist a y ha.le).trans_le (by linarith))
  let ε:=min (a/2) (min δy (r0/4))
  have hε:0<ε:=lt_min (by positivity) (lt_min hδy (by positivity))
  have hεa:ε≤a/2:=min_le_left _ _
  have hεy:ε≤δy:=(min_le_right _ _).trans (min_le_left _ _)
  have hεr:ε≤r0/4:=(min_le_right _ _).trans (min_le_right _ _)
  have hε':ε<Real.pi/2:=hεy.trans_lt hδy'
  obtain ⟨K,hK,HK⟩:=inward_density_compare hΛ hJ hε hε'
  let E:=Real.exp (K*(X-a))
  let m:=a*F/512/E
  have hm:0<m:=by unfold m E;positivity
  have hRlower:∀ᶠ n in atTop,m≤logCornerR (S n) (T n) left north r0 (t,θ):=by
    filter_upwards [HR] with n hn
    have hH: horizonDensityProfile (S n) (!left) (0,y)/512≤horizonDensityProfile (S n) (!left) (a,y):=by
      have h:= (hn.2 p4 hp4).1
      unfold horizonDensityLift4 lift4 at h
      have hcenter:radialPoint4 (nativeOpenHorizonCenter4 y)=(0,y):=by
        unfold radialPoint4
        rw [nativeOpenHorizonCenter4_radial,norm_zero]
        rfl
      rw [hcenter,horizonLift4_radial_point a y ha.le] at h
      exact h
    have hκ:0<logCornerKappa (S n) left:=logCornerKappa_pos (S n) left
    have hA:a*F/512≤physicalCoord (S n) (T n) 0 (inwardPhysicalPoint (S n) left a y)/logCornerKappa (S n) left:=by
      have H0:=mul_le_mul_of_nonneg_left (hfloor n) (show 0≤a/512 by positivity)
      rw [inwardPhysicalPoint_rho]
      calc
        _≤a/512*(horizonDensityProfile (S n) (!left) (0,y)/logCornerKappa (S n) left):=by convert H0 using 1;ring
        _=(a*(horizonDensityProfile (S n) (!left) (0,y)/512))/logCornerKappa (S n) left:=by ring
        _≤_:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH ha.le) hκ.le
    have hy':y∈Icc ε (Real.pi-ε):=⟨hεy.trans hy.1,by linarith [hy.2]⟩
    have Hcomp:=HK (S n) (T n) left a X y (hS n) (hT n) (by linarith) (by linarith) (by linarith [hrx n]) hy'
    have Hdiv:=div_le_div_of_nonneg_right Hcomp hκ.le
    have E0:logCornerR (S n) (T n) left north r0 (t,θ)=
      physicalCoord (S n) (T n) 0 (inwardPhysicalPoint (S n) left X y)/logCornerKappa (S n) left:=by
      change (actualTargetBackground (S n) (T n)).ρ (logCornerMap (S n).μ left north r0 (t,θ))/_=
        (actualTargetBackground (S n) (T n)).ρ (physicalTargetPoint (S n) (inwardPhysicalPoint (S n) left X y))/_
      rw [inwardPhysicalPoint_target]
      congr 2
      cases left <;> cases north <;> simp [logCornerMap,logCornerSide,logCornerSign,horizonOrbit,X,Y,y,sub_eq_add_neg,neg_div]
    rw [E0]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    change a*F/512≤_ * E
    exact hA.trans (by convert Hdiv using 1;ring)
  have Hupper(n:ℕ):logCornerR (S n) (T n) left north r0 (t,θ)≤C*(1/((n:ℝ)+1)):=by
    obtain ⟨hD,HD⟩:=H (S n) (T n) t ht (hS n) (hrx n) (hb n) (hM n)
    have HU: nativeCornerD0NormalizedDensity (S n) (T n) left north r0 t (microscopicEuclidean (0,θ))≤C*Real.sin (2*θ):=
      (HD 0 (by norm_num) θ (Ioo_subset_Icc_self hθ)).2.1
    rw [nativeCornerD0NormalizedDensity_eval,add_zero,show 2*θ=Real.pi/2 by unfold θ;ring,Real.sin_pi_div_two,mul_one] at HU
    exact ((div_le_iff₀ hD).1 HU).trans (mul_le_mul_of_nonneg_left (hsmall n).le hC)
  obtain ⟨n0,hn0⟩:=exists_nat_gt (C/m)
  obtain ⟨n,hn,hn'⟩:=((eventually_ge_atTop n0).and hRlower).exists
  have Hn:C/m<(n:ℝ)+1:=hn0.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
  have Hm:C<m*((n:ℝ)+1):=by simpa only [mul_comm] using (div_lt_iff₀ hm).mp Hn
  have Hlt:C*(1/((n:ℝ)+1))<m:=by
    rw [mul_one_div]
    exact (div_lt_iff₀ (by positivity)).2 Hm
  exact (not_lt_of_ge (hn'.trans (Hupper n))) Hlt

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
