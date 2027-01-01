/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonKatoHarnack
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenHorizonConformalExponential
public import TruthMines.Results.KerrDeSitterUniqueness.NativeModulusFloor
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonDensityLift
import Mathlib.Tactic

/-! Uniform positive density Harnack at a genuine open horizon. The
physical reflected two-dimensional exponential moment is transferred
by translation to the genuine four-dimensional radial Newton estimate.
The fixed nonzero-spin modulus floor and the actual angular margin
supply a common interior lifted ball; no lower density hypothesis is
introduced. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def nativeOpenHorizonCenter4 (c:ℝ):E₄:=WithLp.toLp 2 ![0,0,0,c]

theorem nativeOpenHorizonCenter4_radial (c:ℝ):
    radialProj4 (nativeOpenHorizonCenter4 c)=0:=by
  ext i;fin_cases i <;> rfl

theorem nativeOpenHorizonCenter4_flat (c:ℝ):
    newtonFlatPoint (nativeOpenHorizonCenter4 c)=microscopicEuclidean (0,c):=by
  unfold newtonFlatPoint radialPoint4
  rw [nativeOpenHorizonCenter4_radial,norm_zero]
  rfl

theorem nativeOpenHorizonCenter4_norms (c:ℝ)(x:E₄):
    ‖radialProj4 x‖≤dist x (nativeOpenHorizonCenter4 c) ∧
    |x 3-c|≤dist x (nativeOpenHorizonCenter4 c):=by
  rw [dist_eq_norm]
  have H:=radialSplit4_norm_sq (x-nativeOpenHorizonCenter4 c)
  rw [map_sub,nativeOpenHorizonCenter4_radial,sub_zero] at H
  change ‖x-nativeOpenHorizonCenter4 c‖^2=‖radialProj4 x‖^2+(x 3-c)^2 at H
  constructor
  · nlinarith [norm_nonneg (radialProj4 x),norm_nonneg (x-nativeOpenHorizonCenter4 c),sq_nonneg (x 3-c)]
  · nlinarith [abs_nonneg (x 3-c),norm_nonneg (x-nativeOpenHorizonCenter4 c),sq_abs (x 3-c),
      sq_nonneg ‖radialProj4 x‖]

def nativeOpenHorizonFlatPotential (S:Space)(right:Bool)(x:E₂):ℝ:=
  horizonDensityPotential S right (euclideanPlane x)

theorem nativeOpenHorizonFlatPotential_smooth (S:Space)(right:Bool):
    ContDiff ℝ ∞ (nativeOpenHorizonFlatPotential S right):=
  (horizonDensityPotential_smooth S right).comp euclideanPlane.contDiff

theorem nativeOpenHorizonFlatPotential_pos (S:Space)(right:Bool)(x:E₂):
    0<nativeOpenHorizonFlatPotential S right x:=by
  unfold nativeOpenHorizonFlatPotential horizonDensityPotential
  exact mul_pos (mul_pos (by norm_num) S.Λ_pos) (Real.exp_pos _)

theorem nativeOpenHorizonFlatPotential_lift (S:Space)(right:Bool)(x:E₄):
    nativeOpenHorizonFlatPotential S right (newtonFlatPoint x)=horizonDensityPotential4 S right x:=rfl

private theorem nativeOpenHorizonFlatPotential_power (S:Space)(right:Bool)(c t:ℝ)(x:E₂):
    nativeOpenHorizonFlatPotential S right x^(t/2:ℝ)=
      (2*S.Λ)^(t/2:ℝ)*Real.exp (t*nativeOpenHorizonPull S right c S.a
        (x-microscopicEuclidean (0,c))):=by
  have E:((x-microscopicEuclidean (0,c)) 0,c+(x-microscopicEuclidean (0,c)) 1)=euclideanPlane x:=by
    rw [euclideanPlane_apply]
    change (x 0-0,c+(x 1-c))=(x 0,x 1)
    ext <;> ring
  unfold nativeOpenHorizonFlatPotential horizonDensityPotential nativeOpenHorizonPull
  rw [E,Real.mul_rpow (mul_nonneg (by norm_num) S.Λ_pos.le) (Real.exp_pos _).le,←Real.exp_mul]
  congr 2
  ring

/-- A uniform physical disk of the true conformal factor yields the
actual translated flat source moment (not just an unshifted norm). -/
private theorem nativeOpenHorizonFlatPotential_moment (S:Space)(right:Bool)(c:ℝ)
    {r t C:ℝ}(ht:2<t)(hInt:IntegrableOn
      (fun x=>Real.exp (t*nativeOpenHorizonPull S right c S.a x)) (ball (0:E₂) r))
    (hMom:(∫ x in ball (0:E₂) r,Real.exp (t*nativeOpenHorizonPull S right c S.a x))≤C):
    MemLp (nativeOpenHorizonFlatPotential S right) (ENNReal.ofReal (t/2)) (volume.restrict (ball (microscopicEuclidean (0,c)) r)) ∧
      IntegrableOn (fun x=>nativeOpenHorizonFlatPotential S right x^(t/2:ℝ)) (ball (microscopicEuclidean (0,c)) r) ∧
      (∫ x in ball (microscopicEuclidean (0,c)) r,nativeOpenHorizonFlatPotential S right x^(t/2:ℝ))≤
        (2*S.Λ)^(t/2:ℝ)*C:=by
  let d:=microscopicEuclidean (0,c)
  let f:=nativeOpenHorizonFlatPotential S right
  let g:=fun x:E₂=>Real.exp (t*nativeOpenHorizonPull S right c S.a x)
  have E:(fun x=>f x^(t/2:ℝ))=fun x=>(2*S.Λ)^(t/2:ℝ)*g (x-d):=
    funext (nativeOpenHorizonFlatPotential_power S right c t)
  have hI:IntegrableOn (fun x=>f x^(t/2:ℝ)) (ball d r):=by
    rw [E]
    exact (integrableOn_ball_translate (z:=d) hInt).const_mul _
  have hs:0<t/2:=by linarith
  have hlp:MemLp f (ENNReal.ofReal (t/2)) (volume.restrict (ball d r)):=by
    apply (integrable_norm_rpow_iff (nativeOpenHorizonFlatPotential_smooth S right).continuous.measurable.aestronglyMeasurable
      (by simp [hs]) ENNReal.ofReal_ne_top).mp
    simp only [ENNReal.toReal_ofReal hs.le,Real.norm_eq_abs,
      abs_of_nonneg (nativeOpenHorizonFlatPotential_pos S right _).le]
    exact hI
  refine ⟨hlp,hI,?_⟩
  rw [E,integral_const_mul,integral_ball_sub_translate g d r]
  exact mul_le_mul_of_nonneg_left hMom (Real.rpow_nonneg (mul_nonneg (by norm_num) S.Λ_pos.le) _)

/-- Actual uniform radius for positive radial density Harnack, at either
open horizon in a fixed-spin bounded-area family, away from the axes.
The density need not previously have any positive lower bound. -/
theorem nativeOpenHorizon_density_harnack_local {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(right:ℕ→Bool)(c:ℕ→ℝ)
    (hΛS:∀n,(S n).Λ=Λ)(hJT:∀n,(T n).J=J)
    (hLeft:∀n,(S n).horizonAreaLeft≤A)(hRight:∀n,(S n).horizonAreaRight≤A)
    (hc:∀n,c n∈Icc δ (Real.pi-δ)):
    ∃R>0,∀ᶠ n in atTop,
      ball (nativeOpenHorizonCenter4 (c n)) (4*R)⊆horizonDensityDomain4 (S n) ∧
      ∀x∈closedBall (nativeOpenHorizonCenter4 (c n)) R,
        horizonDensityLift4 (S n) (right n) (nativeOpenHorizonCenter4 (c n))/512≤
          horizonDensityLift4 (S n) (right n) x ∧
        horizonDensityLift4 (S n) (right n) x≤
          512*horizonDensityLift4 (S n) (right n) (nativeOpenHorizonCenter4 (c n)):=by
  obtain ⟨r0,hr0,t,ht,C,hC,H⟩:=nativeOpenHorizon_conformal_exponential_uniform_local
    hΛ hJ hδ hδ' S T right c hΛS hJT hLeft hRight hc
  obtain ⟨ℓ,hℓ,hfloor⟩:=TruthMines.Results.KerrDeSitterUniqueness.fixedSpin_modulus_floor hΛ hJ
  have Hfloor(n:ℕ):ℓ≤(S n).μ*Real.pi:=by
    have HJ:actualSpin (S n)=(T n).J:=(T n).komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
    exact hfloor (S n) (hΛS n) (HJ.trans (hJT n))
  let p:=t/2
  let q:=p/(p-1)
  have hp1:1<p:=by dsimp [p];linarith
  have hp0:0<p:=by linarith
  have hpm:0<p-1:=sub_pos.mpr hp1
  have hpq:p.HolderConjugate q:=by
    apply Real.holderConjugate_iff.mpr
    refine ⟨hp1,?_⟩
    unfold q
    field_simp [hp0.ne',hpm.ne']
    ring
  have hq:0<q:=hpq.symm.pos
  let B:=(2*Λ)^p*C
  let M:=B^(1/p:ℝ)
  have hB:0≤B:=mul_nonneg (Real.rpow_nonneg (by positivity) _) hC
  have hM:0≤M:=Real.rpow_nonneg hB _
  have hsmall:∀ᶠ r:ℝ in 𝓝[>] 0,
      newtonLogConstant r0*(1+2*q)*M*(surfaceMass*r)^(1/q:ℝ)<surfaceMass4/16:=
    (tendsto_order.1 (horizonNewton_holder_rate_zero hq r0 M)).2 _ (div_pos surfaceMass4_pos (by norm_num))
  obtain ⟨η,hη,hηs⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  have hη0:0<η:=hη
  let R:=min (min (min (r0/8) (δ/8)) (ℓ/8)) (min 1 (η/2))
  have hR:0<R:=by
    dsimp [R]
    exact lt_min (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
      (lt_min (by norm_num) (by positivity))
  have HRa:R≤min (min (r0/8) (δ/8)) (ℓ/8):=min_le_left _ _
  have HRb:R≤min 1 (η/2):=min_le_right _ _
  have hRr0:R≤r0/8:=(HRa.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hRδ:R≤δ/8:=(HRa.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hRℓ:R≤ℓ/8:=HRa.trans (min_le_right _ _)
  have hR1:R≤1:=HRb.trans (min_le_left _ _)
  have hRη:R≤η/2:=HRb.trans (min_le_right _ _)
  refine ⟨R,hR,?_⟩
  filter_upwards [H] with n hn
  let z:=nativeOpenHorizonCenter4 (c n)
  let d:=microscopicEuclidean (0,c n)
  let f:=nativeOpenHorizonFlatPotential (S n) (right n)
  let u:=horizonDensityLift4 (S n) (right n)
  let V:=horizonDensityPotential4 (S n) (right n)
  have hInt:=nativeOpenHorizonFlatPotential_moment (S n) (right n) (c n) ht hn.2.1 hn.2.2
  change MemLp f (ENNReal.ofReal p) (volume.restrict (ball d r0)) ∧
    IntegrableOn (fun x=>f x^p) (ball d r0) ∧
    (∫ x in ball d r0,f x^p)≤(2*(S n).Λ)^p*C at hInt
  rw [hΛS n] at hInt
  have hdom:ball z (4*R)⊆horizonDensityDomain4 (S n):=by
    intro x hx
    have E:=nativeOpenHorizonCenter4_norms (c n) x
    have hd:dist x z<4*R:=hx
    have hxc:|x 3-c n|<4*R:=E.2.trans_lt hd
    have hcc:=hc n
    have hr:‖radialProj4 x‖<(S n).μ*Real.pi:=by
      linarith [E.1,hd,hRℓ,Hfloor n,hℓ]
    have hy:0<x 3 ∧ x 3<Real.pi:=by
      have e:=abs_lt.mp hxc
      constructor <;> linarith [hcc.1,hcc.2,hRδ,hδ]
    exact ⟨hr,hy⟩
  have huf:ContDiff ℝ ∞ u:=horizonDensityLift4_smooth (S n) (right n)
  have hEq:∀x∈ball z (4*R),0<u x ∧ 0≤V x ∧ Δ u x=-(V x*u x):=by
    intro x hx
    have hv:0≤V x:=by
      change 0≤horizonDensityPotential4 (S n) (right n) x
      rw [←nativeOpenHorizonFlatPotential_lift]
      exact (nativeOpenHorizonFlatPotential_pos (S n) (right n) _).le
    exact ⟨horizonDensityLift4_pos (S n) (right n) (hdom hx),hv,
      by simpa [u,V,neg_mul] using horizonDensityLift4_equation (S n) (T n) (right n) (hdom hx)⟩
  have hK:∀x∈ball z (3*R),∀r:ℝ,0<r → r≤R →
      IntegrableOn (fun y=>(‖x-y‖^2)⁻¹*V y) (ball x r) ∧
      (∫ y in ball x r,(‖x-y‖^2)⁻¹*V y)≤surfaceMass4/16:=by
    intro x hx r hr hrR
    have hxc:dist (newtonFlatPoint x) d<3*R:=by
      change dist (newtonFlatPoint x) (microscopicEuclidean (0,c n))<3*R
      rw [←nativeOpenHorizonCenter4_flat (c n)]
      exact (newtonFlatPoint_dist_le x z).trans_lt hx
    have hsub:ball (newtonFlatPoint x) r⊆ball d r0:=by
      intro y hy
      have h1:=mem_ball.mp hy
      exact mem_ball.mpr (by linarith [dist_triangle y (newtonFlatPoint x) d,hxc,hrR,hRr0,hr0])
    have hrad:‖radialProj4 x‖+r≤r0:=by
      have Hx:= (nativeOpenHorizonCenter4_norms (c n) x).1
      change ‖radialProj4 x‖≤dist x z at Hx
      linarith [Hx,mem_ball.mp hx,hRr0,hrR,hr0]
    have hlp:=hInt.1.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hMom:(∫ y in ball (newtonFlatPoint x) r,f y^p)≤B:=
      (setIntegral_mono_set hInt.2.1
        (Eventually.of_forall fun y=>Real.rpow_nonneg (nativeOpenHorizonFlatPotential_pos (S n) (right n) y).le _)
        (Eventually.of_forall hsub)).trans hInt.2.2
    have hMom0:0≤∫ y in ball (newtonFlatPoint x) r,f y^p:=
      integral_nonneg fun y=>Real.rpow_nonneg (nativeOpenHorizonFlatPotential_pos (S n) (right n) y).le _
    have hpMom:(∫ y in ball (newtonFlatPoint x) r,f y^p)^(1/p:ℝ)≤M:=
      Real.rpow_le_rpow hMom0 hMom (by positivity)
    have W:=horizonNewton_integral_le_holder x f
      (nativeOpenHorizonFlatPotential_smooth (S n) (right n)).continuous.measurable
      (fun y=>(nativeOpenHorizonFlatPotential_pos (S n) (right n) y).le)
      hr (hrR.trans hR1) hrad hpq hlp
    have EV:(fun y=>f (newtonFlatPoint y))=V:=funext (nativeOpenHorizonFlatPotential_lift (S n) (right n))
    have W1:IntegrableOn (fun y=>(‖x-y‖^2)⁻¹*V y) (ball x r):=by
      rw [←EV]
      exact W.1
    refine ⟨W1,?_⟩
    have hRate:newtonLogConstant r0*(1+2*q)*M*(surfaceMass*r)^(1/q:ℝ)<surfaceMass4/16:=
      hηs ⟨hr,by linarith [hRη,hrR,hη]⟩
    calc
      _=∫ y in ball x r,(‖x-y‖^2)⁻¹*f (newtonFlatPoint y):=by rw [←EV]
      _≤_:=W.2
      _≤newtonLogConstant r0*(1+2*q)*M*(surfaceMass*r)^(1/q:ℝ):=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpMom (mul_nonneg (newtonLogConstant_pos r0).le (by positivity)))
          (Real.rpow_nonneg (mul_nonneg surfaceMass_pos.le hr.le) _)
      _≤_:=hRate.le
  exact ⟨hdom,positive_horizon_newton_harnack hR z u V huf.contDiffOn hEq hK⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
