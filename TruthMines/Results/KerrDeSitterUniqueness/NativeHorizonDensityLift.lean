/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonDensityLiftCalculus
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonRadialEquation
public import TruthMines.Results.KerrDeSitterUniqueness.StaticTypeDScalar
import Mathlib.Tactic

/-! The true horizon density divided by physical normal distance
has a smooth positive even extension. The actual Einstein equation
for the area density gives the Euclidean four-dimensional equation
of that extension, including the whole radial axis. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def horizonDensityProfile (S:Space)(right:Bool)(p:OrbitPlane):ℝ:=
  horizonNumerator S right p * S.V (horizonOrbit S right p)

def horizonDensityPotential (S:Space)(right:Bool)(p:OrbitPlane):ℝ:=
  2*S.Λ*Real.exp (2*S.a (horizonOrbit S right p))

theorem horizonDensityProfile_smooth (S:Space)(right:Bool):
    ContDiff ℝ ∞ (horizonDensityProfile S right):=
  (horizonNumerator_smooth S right).mul ((V_smooth S).comp (horizonOrbit_smooth S right))

theorem horizonDensityProfile_even (S:Space)(right:Bool)(x y:ℝ):
    horizonDensityProfile S right (-x,y)=horizonDensityProfile S right (x,y):=by
  unfold horizonDensityProfile
  rw [horizonNumerator_even]
  unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  change _*(Real.sin y*S.v₀ (horizonOrbit S right (-x,y)))=
    _*(Real.sin y*S.v₀ (horizonOrbit S right (x,y)))
  rw [horizonOrbit_even S right S.v₀_reflected]

theorem horizonDensityPotential_smooth (S:Space)(right:Bool):
    ContDiff ℝ ∞ (horizonDensityPotential S right):=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul
    (S.a_smooth.comp (horizonOrbit_smooth S right))))

theorem horizonDensityPotential_even (S:Space)(right:Bool)(x y:ℝ):
    horizonDensityPotential S right (-x,y)=horizonDensityPotential S right (x,y):=by
  unfold horizonDensityPotential
  rw [horizonOrbit_even S right S.a_reflected]

theorem horizonDensityProfile_pos (S:Space)(right:Bool){p:OrbitPlane}
    (hx:p.1∈Ico 0 (S.μ*Real.pi))(hy:p.2∈Ioo (0:ℝ) Real.pi):
    0<horizonDensityProfile S right p:=by
  unfold horizonDensityProfile TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  exact mul_pos (horizonNumerator_pos S right hx)
    (mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S _))

theorem horizonDensityProfile_radius (S:Space)(right:Bool)(p:OrbitPlane):
    p.1*horizonDensityProfile S right p=
      S.U (horizonOrbit S right p)*S.V (horizonOrbit S right p):=by
  unfold horizonDensityProfile horizonNumerator
  have H:Real.sin (horizonOrbit S right p).1=Real.sin (p.1/S.μ):=by
    cases right
    · rfl
    · exact Real.sin_pi_sub _
  unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
  rw [H,sineRatio_factor (p.1/S.μ)]
  ring

private theorem areaDensity_equation (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    conformalLaplacian S.μ (fun z=>S.U z*S.V z) p=
      -(2*S.Λ*Real.exp (2*S.a p))*(S.U p*S.V p):=by
  let A:=actualTargetBackground S T
  have H:laplacian S.μ A.ρ p+2*targetPotential A p*A.ρ p=0:=
    (actualTargetBackground_equations S T hp).1
  have hρ:A.ρ=(fun z=>S.U z*S.V z):=nativeRegularFields_rho S T
  have hpot:targetPotential A p=S.Λ*Real.exp (2*S.a p):=by
    unfold targetPotential
    change S.Λ*Real.exp (2*((nativeRegularFields S T).conformalLogField p-
      (nativeRegularFields S T).logAxial p))=_
    unfold RegularTrialFields.conformalLogField
    congr 2
    change 2*((nativeRegularFields S T).logAxial p+S.a p-
      (nativeRegularFields S T).logAxial p)=2*S.a p
    ring
  rw [hρ,hpot] at H
  rw [laplacian_eq_dsum S.μ ((U_smooth S).mul (V_smooth S)).contDiffAt]
  change laplacian S.μ (fun z=>S.U z*S.V z) p=_
  linear_combination H

private theorem density_lap_horizonOrbit (S:Space)(right:Bool){f:OrbitPlane→ℝ}
    (hs:ContDiff ℝ ∞ f)(p:OrbitPlane):
    conformalLaplacian 1 (f∘horizonOrbit S right) p=
      conformalLaplacian S.μ f (horizonOrbit S right p):=by
  have E0:orbD 0 (f∘horizonOrbit S right)=
      fun z=>orbitNormalScale S right*(orbD 0 f∘horizonOrbit S right) z:=by
    funext z
    simpa using horizonOrbitD S right 0 (hs.differentiable (by simp) (horizonOrbit S right z))
  have E1:orbD 1 (f∘horizonOrbit S right)=orbD 1 f∘horizonOrbit S right:=by
    funext z
    simpa using horizonOrbitD S right 1 (hs.differentiable (by simp) (horizonOrbit S right z))
  change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 (f∘horizonOrbit S right)) p+
    orbD 1 (orbD 1 (f∘horizonOrbit S right)) p=_
  rw [E0,E1,orbD_scale_local 0 _ (((orbD_smooth hs 0).comp
    (horizonOrbit_smooth S right)).differentiable (by simp) p),
    horizonOrbitD S right 0 ((orbD_smooth hs 0).differentiable (by simp) _),
    horizonOrbitD S right 1 ((orbD_smooth hs 1).differentiable (by simp) _)]
  change _=S.μ⁻¹^2*orbD 0 (orbD 0 f) (horizonOrbit S right p)+
    orbD 1 (orbD 1 f) (horizonOrbit S right p)
  simp only [ite_true,Fin.isValue,one_ne_zero,ite_false,one_mul,inv_one,one_pow]
  rw [←orbitNormalScale_sq]
  ring

private theorem density_coordD0 : orbD 0 (Prod.fst : OrbitPlane→ℝ)=fun _=>1:=by
  funext p
  change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) p (planarBasis 0)=_
  rw [ContinuousLinearMap.fderiv]
  rfl

private theorem density_coordD1 : orbD 1 (Prod.fst : OrbitPlane→ℝ)=fun _=>0:=by
  funext p
  change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) p (planarBasis 1)=_
  rw [ContinuousLinearMap.fderiv]
  rfl

private theorem density_lap_radius_mul {f:OrbitPlane→ℝ}(hs:ContDiff ℝ ∞ f)(p:OrbitPlane):
    conformalLaplacian 1 (fun z=>z.1*f z) p=
      p.1*(orbD 0 (orbD 0 f) p+orbD 1 (orbD 1 f) p)+2*orbD 0 f p:=by
  rw [StaticTypeD.lap_product (F:=Prod.fst) contDiff_fst hs]
  change ((1:ℝ)⁻¹^2*orbD 0 (orbD 0 Prod.fst) p+orbD 1 (orbD 1 Prod.fst) p)*f p+
    2*((1:ℝ)⁻¹^2*(orbD 0 Prod.fst p*orbD 0 f p)+orbD 1 Prod.fst p*orbD 1 f p)+
    p.1*((1:ℝ)⁻¹^2*orbD 0 (orbD 0 f) p+orbD 1 (orbD 1 f) p)=_
  rw [density_coordD0,density_coordD1]
  simp [orbD]
  ring

/-- The exact radial product identity, also used for a locally
normalized odd density at a regular reflected edge. -/
theorem radial_density_mul_laplacian {f:OrbitPlane→ℝ}(hs:ContDiff ℝ ∞ f)(p:OrbitPlane):
    conformalLaplacian 1 (fun z=>z.1*f z) p=
      p.1*(orbD 0 (orbD 0 f) p+orbD 1 (orbD 1 f) p)+2*orbD 0 f p:=
  density_lap_radius_mul hs p

/-- The physical radial equation on the positive side of either horizon. -/
theorem horizonDensityProfile_equation (S:Space)(T:GlobalTwist S)(right:Bool){p:OrbitPlane}
    (hx:p.1∈Ioo 0 (S.μ*Real.pi))(hy:p.2∈Ioo (0:ℝ) Real.pi):
    orbD 0 (orbD 0 (horizonDensityProfile S right)) p+
      2/p.1*orbD 0 (horizonDensityProfile S right) p+
      orbD 1 (orbD 1 (horizonDensityProfile S right)) p=
      -horizonDensityPotential S right p*horizonDensityProfile S right p:=by
  let R:=horizonDensityProfile S right
  let f:=fun z=>S.U z*S.V z
  have E:(fun z=>z.1*R z)=f∘horizonOrbit S right:=
    funext (horizonDensityProfile_radius S right)
  have H:=areaDensity_equation S T (horizonOrbit_exterior S right hx hy)
  rw [←density_lap_horizonOrbit S right ((U_smooth S).mul (V_smooth S)) p,←E,
    density_lap_radius_mul (horizonDensityProfile_smooth S right)] at H
  change p.1*(orbD 0 (orbD 0 R) p+orbD 1 (orbD 1 R) p)+2*orbD 0 R p=
    -horizonDensityPotential S right p*((f∘horizonOrbit S right) p) at H
  rw [←E] at H
  change _= -horizonDensityPotential S right p*(p.1*R p) at H
  apply (mul_left_cancel₀ hx.1.ne')
  change p.1*(orbD 0 (orbD 0 R) p+2/p.1*orbD 0 R p+orbD 1 (orbD 1 R) p)=_
  have K:p.1*(2/p.1*orbD 0 R p)=2*orbD 0 R p:=by field_simp [hx.1.ne']
  calc _=p.1*(orbD 0 (orbD 0 R) p+orbD 1 (orbD 1 R) p)+2*orbD 0 R p:=by
        rw [←K];ring
    _=_:=by linear_combination H

def horizonDensityDomain4 (S:Space):Set E₄:=
  radialSplit4 ⁻¹' horizonCylinder S

theorem horizonDensityDomain4_open (S:Space):IsOpen (horizonDensityDomain4 S):=
  (horizonCylinder_open S).preimage radialSplit4.continuous

def horizonDensityLift4 (S:Space)(right:Bool):E₄→ℝ:=lift4 (horizonDensityProfile S right)
def horizonDensityPotential4 (S:Space)(right:Bool):E₄→ℝ:=lift4 (horizonDensityPotential S right)

theorem horizonDensityLift4_smooth (S:Space)(right:Bool):
    ContDiff ℝ ∞ (horizonDensityLift4 S right):=
  lift4_smooth (horizonDensityProfile_smooth S right) (horizonDensityProfile_even S right)

theorem horizonDensityPotential4_smooth (S:Space)(right:Bool):
    ContDiff ℝ ∞ (horizonDensityPotential4 S right):=
  lift4_smooth (horizonDensityPotential_smooth S right) (horizonDensityPotential_even S right)

theorem horizonDensityLift4_pos (S:Space)(right:Bool){z:E₄}(hz:z∈horizonDensityDomain4 S):
    0<horizonDensityLift4 S right z:=
  horizonDensityProfile_pos S right ⟨norm_nonneg _,hz.1⟩ hz.2

/-- The actual smooth positive radial lift satisfies the native four-dimensional
Euclidean equation, on the axis as well as at positive normal radius. -/
theorem horizonDensityLift4_equation (S:Space)(T:GlobalTwist S)(right:Bool){z:E₄}
    (hz:z∈horizonDensityDomain4 S):
    Δ (horizonDensityLift4 S right) z=
      -horizonDensityPotential4 S right z*horizonDensityLift4 S right z:=by
  let R:=horizonDensityProfile S right
  let Vpot:=horizonDensityPotential S right
  have hs:=horizonDensityProfile_smooth S right
  have he:=horizonDensityProfile_even S right
  obtain ⟨g,gs,ge,hg⟩:=even_normal_derivative_quotient hs he
  have E:orbD 0 R=fun p=>p.1*g p:=funext hg
  have second(p:OrbitPlane):orbD 0 (orbD 0 R) p=g p+p.1*orbD 0 g p:=by
    rw [E,orbD_mul contDiff_fst gs,density_coordD0,one_mul]
  let l:=fun p:OrbitPlane=>3*g p+p.1*orbD 0 g p+orbD 1 (orbD 1 R) p
  let r:=fun p:OrbitPlane=> -Vpot p*R p
  have lc:Continuous l:=(continuous_const.mul gs.continuous |>.add
    (continuous_fst.mul (orbD_smooth gs 0).continuous)).add (orbD_smooth (orbD_smooth hs 1) 1).continuous
  have rc:Continuous r:=(horizonDensityPotential_smooth S right).continuous.neg.mul hs.continuous
  have H:Ioo (0:ℝ) (S.μ*Real.pi) ×ˢ Ioo (0:ℝ) Real.pi ⊆ {p|l p=r p}:=by
    intro p hp
    have P:=horizonDensityProfile_equation S T right hp.1 hp.2
    change orbD 0 (orbD 0 R) p+2/p.1*orbD 0 R p+orbD 1 (orbD 1 R) p=r p at P
    rw [second,hg] at P
    have X:2/p.1*(p.1*g p)=2*g p:=by field_simp [hp.1.1.ne']
    rw [X] at P
    change l p=r p
    dsimp [l]
    linarith only [P]
  have C:=closure_minimal H (isClosed_eq lc rc)
  rw [closure_prod_eq,closure_Ioo (mul_pos S.μ_pos Real.pi_pos).ne,closure_Ioo Real.pi_pos.ne] at C
  have hp:radialPoint4 z∈Icc (0:ℝ) (S.μ*Real.pi) ×ˢ Icc (0:ℝ) Real.pi:=
    ⟨⟨norm_nonneg _,hz.1.le⟩,⟨hz.2.1.le,hz.2.2.le⟩⟩
  change Δ (lift4 R) z=r (radialPoint4 z)
  rw [lift4_laplacian hs he gs ge hg]
  exact C hp

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
