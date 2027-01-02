/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeDoubleRadialEuclidean6
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonDensityLift
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OppositeAxisReflection
import all TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonDensityLift
import Mathlib.Tactic

/-! The true physical inward corner density divided by the two
normal distances has a smooth positive doubly even extension.
Its actual Euclidean six-dimensional lift satisfies the density
equation, including the two radial axes and their intersection. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

local notation "E₆" => EuclideanSpace ℝ (Fin 6)

def cornerPhysicalAngle (north:Bool)(p:OrbitPlane):OrbitPlane:=
  (p.1,if north then p.2 else Real.pi-p.2)

theorem cornerPhysicalAngle_smooth (north:Bool):ContDiff ℝ ∞ (cornerPhysicalAngle north):=by
  cases north
  · exact verticalReflect_smooth _
  · exact contDiff_id

def cornerPhysicalOrbit (S:Space)(right north:Bool):OrbitPlane→OrbitPlane:=
  horizonOrbit S right∘cornerPhysicalAngle north

theorem cornerPhysicalOrbit_smooth (S:Space)(right north:Bool):
    ContDiff ℝ ∞ (cornerPhysicalOrbit S right north):=
  (horizonOrbit_smooth S right).comp (cornerPhysicalAngle_smooth north)

theorem cornerPhysicalOrbit_coords (S:Space)(right north:Bool)(p:OrbitPlane):
    cornerPhysicalOrbit S right north p=
      (if right then Real.pi-p.1/S.μ else p.1/S.μ,
        if north then p.2 else Real.pi-p.2):=rfl

theorem cornerPhysicalOrbit_exterior (S:Space)(right north:Bool){p:OrbitPlane}
    (hx:p.1∈Ioo 0 (S.μ*Real.pi))(hy:p.2∈Ioo 0 Real.pi):
    cornerPhysicalOrbit S right north p∈Exterior:=by
  apply horizonOrbit_exterior S right (p:=cornerPhysicalAngle north p) hx
  cases north
  · exact ⟨sub_pos.mpr hy.2,sub_lt_self _ hy.1⟩
  · exact hy

private theorem cornerPhysicalOrbit_evenX (S:Space)(right north:Bool)
    {f:OrbitPlane→ℝ}(he:IsReflectedEven2D f)(x y:ℝ):
    f (cornerPhysicalOrbit S right north (-x,y))=f (cornerPhysicalOrbit S right north (x,y)):=
  horizonOrbit_even S right he x (if north then y else Real.pi-y)

private theorem cornerPhysicalOrbit_evenY (S:Space)(right north:Bool)
    {f:OrbitPlane→ℝ}(he:IsReflectedEven2D f)(x y:ℝ):
    f (cornerPhysicalOrbit S right north (x,-y))=f (cornerPhysicalOrbit S right north (x,y)):=by
  rw [cornerPhysicalOrbit_coords,cornerPhysicalOrbit_coords]
  cases north
  · simp only [Bool.false_eq_true,ite_false]
    rw [show Real.pi- -y=2*Real.pi-(Real.pi-y) by ring]
    exact (he _ _).2.2.2
  · exact (he _ _).2.2.1

/-- No division by a zero coordinate: this is exactly the regular
sine quotient on the two inward sides. -/
def cornerPhysicalDensityProfile (S:Space)(right north:Bool)(p:OrbitPlane):ℝ:=
  S.μ⁻¹*sineRatio (p.1/S.μ)*sineRatio p.2*
    S.u₀ (cornerPhysicalOrbit S right north p)*S.v₀ (cornerPhysicalOrbit S right north p)

def cornerPhysicalDensityPotential (S:Space)(right north:Bool)(p:OrbitPlane):ℝ:=
  2*S.Λ*Real.exp (2*S.a (cornerPhysicalOrbit S right north p))

theorem cornerPhysicalDensityProfile_smooth (S:Space)(right north:Bool):
    ContDiff ℝ ∞ (cornerPhysicalDensityProfile S right north):=
  (((contDiff_const.mul (sineRatio_smooth.comp (contDiff_fst.div_const _))).mul
    (sineRatio_smooth.comp contDiff_snd)).mul
    (S.u₀_smooth.comp (cornerPhysicalOrbit_smooth S right north))).mul
      (S.v₀_smooth.comp (cornerPhysicalOrbit_smooth S right north))

theorem cornerPhysicalDensityPotential_smooth (S:Space)(right north:Bool):
    ContDiff ℝ ∞ (cornerPhysicalDensityPotential S right north):=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul
    (S.a_smooth.comp (cornerPhysicalOrbit_smooth S right north))))

theorem cornerPhysicalDensityProfile_even (S:Space)(right north:Bool):
    DoublyEven (cornerPhysicalDensityProfile S right north):=by
  constructor
  · intro x y
    simp only [cornerPhysicalDensityProfile,neg_div,sineRatio_even,
      cornerPhysicalOrbit_evenX S right north S.u₀_reflected,
      cornerPhysicalOrbit_evenX S right north S.v₀_reflected]
  · intro x y
    simp only [cornerPhysicalDensityProfile,sineRatio_even,
      cornerPhysicalOrbit_evenY S right north S.u₀_reflected,
      cornerPhysicalOrbit_evenY S right north S.v₀_reflected]

theorem cornerPhysicalDensityPotential_even (S:Space)(right north:Bool):
    DoublyEven (cornerPhysicalDensityPotential S right north):=by
  constructor
  · intro x y
    simp only [cornerPhysicalDensityPotential,cornerPhysicalOrbit_evenX S right north S.a_reflected]
  · intro x y
    simp only [cornerPhysicalDensityPotential,cornerPhysicalOrbit_evenY S right north S.a_reflected]

theorem cornerPhysicalDensityProfile_pos (S:Space)(right north:Bool){p:OrbitPlane}
    (hx:p.1∈Ico 0 (S.μ*Real.pi))(hy:p.2∈Ico 0 Real.pi):
    0<cornerPhysicalDensityProfile S right north p:=by
  have H:p.1/S.μ∈Ico 0 Real.pi:=
    ⟨div_nonneg hx.1 S.μ_pos.le,(div_lt_iff₀ S.μ_pos).2 (by simpa [mul_comm] using hx.2)⟩
  exact mul_pos (mul_pos (mul_pos (mul_pos (inv_pos.mpr S.μ_pos) (sineRatio_pos H))
    (sineRatio_pos hy)) (uProfile_pos S _)) (vProfile_pos S _)

theorem cornerPhysicalDensityProfile_radius (S:Space)(right north:Bool)(p:OrbitPlane):
    p.1*p.2*cornerPhysicalDensityProfile S right north p=
      S.U (cornerPhysicalOrbit S right north p)*S.V (cornerPhysicalOrbit S right north p):=by
  have Hx:Real.sin (cornerPhysicalOrbit S right north p).1=Real.sin (p.1/S.μ):=by
    rw [cornerPhysicalOrbit_coords]
    cases right <;> simp [Real.sin_pi_sub]
  have Hy:Real.sin (cornerPhysicalOrbit S right north p).2=Real.sin p.2:=by
    rw [cornerPhysicalOrbit_coords]
    cases north <;> simp [Real.sin_pi_sub]
  unfold cornerPhysicalDensityProfile TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
    TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  rw [Hx,Hy,sineRatio_factor (p.1/S.μ),sineRatio_factor p.2]
  ring

private theorem vertical_orbD {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (c:ℝ)(i:Fin 2)(p:OrbitPlane):
    orbD i (f∘verticalReflect c) p=(if i=0 then 1 else -1)*orbD i f (verticalReflect c p):=by
  unfold orbD
  rw [((fs.differentiable (by simp) _).hasFDerivAt.comp p (verticalReflect_deriv c p)).fderiv,
    ContinuousLinearMap.comp_apply]
  fin_cases i
  · simp [verticalReflectLinear,planarBasis]
  · have E:verticalReflectLinear (planarBasis 1)=-planarBasis 1:=by ext <;> simp [verticalReflectLinear,planarBasis]
    change (fderiv ℝ f (verticalReflect c p)) (verticalReflectLinear (planarBasis 1))=_
    rw [E,map_neg]
    simp

private theorem cornerPhysicalAngle_lap {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (north:Bool)(p:OrbitPlane):
    conformalLaplacian 1 (f∘cornerPhysicalAngle north) p=
      conformalLaplacian 1 f (cornerPhysicalAngle north p):=by
  cases north
  · change conformalLaplacian 1 (f∘verticalReflect Real.pi) p=_
    have H(i:Fin 2):orbD i (orbD i (f∘verticalReflect Real.pi)) p=
        orbD i (orbD i f) (verticalReflect Real.pi p):=by
      have E:orbD i (f∘verticalReflect Real.pi)=
          fun z=>(if i=0 then 1 else -1)*((orbD i f)∘verticalReflect Real.pi) z:=
        funext (vertical_orbD fs Real.pi i)
      rw [E,orbD_scale_local _ _ (((orbD_smooth fs i).comp (verticalReflect_smooth _)).differentiable (by simp) p),
        vertical_orbD (orbD_smooth fs i)]
      fin_cases i <;> simp
    change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 (f∘verticalReflect Real.pi)) p+
      orbD 1 (orbD 1 (f∘verticalReflect Real.pi)) p=
      (1:ℝ)⁻¹^2*orbD 0 (orbD 0 f) (verticalReflect Real.pi p)+orbD 1 (orbD 1 f) (verticalReflect Real.pi p)
    rw [H 0,H 1]
  · rfl

private theorem coordSndD0:orbD 0 (Prod.snd:OrbitPlane→ℝ)=fun _=>0:=by
  funext p
  change fderiv ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ) p (planarBasis 0)=_
  rw [ContinuousLinearMap.fderiv]
  rfl

private theorem coordSndD1:orbD 1 (Prod.snd:OrbitPlane→ℝ)=fun _=>1:=by
  funext p
  change fderiv ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ) p (planarBasis 1)=_
  rw [ContinuousLinearMap.fderiv]
  rfl

private theorem lap_snd_mul {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(p:OrbitPlane):
    conformalLaplacian 1 (fun z=>z.2*f z) p=
      p.2*(orbD 0 (orbD 0 f) p+orbD 1 (orbD 1 f) p)+2*orbD 1 f p:=by
  rw [StaticTypeD.lap_product (F:=Prod.snd) contDiff_snd fs]
  change ((1:ℝ)⁻¹^2*orbD 0 (orbD 0 Prod.snd) p+orbD 1 (orbD 1 Prod.snd) p)*f p+
    2*((1:ℝ)⁻¹^2*(orbD 0 Prod.snd p*orbD 0 f p)+orbD 1 Prod.snd p*orbD 1 f p)+
    p.2*((1:ℝ)⁻¹^2*orbD 0 (orbD 0 f) p+orbD 1 (orbD 1 f) p)=_
  rw [coordSndD0,coordSndD1]
  simp [orbD]
  ring

private theorem lap_two_radius_mul {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(p:OrbitPlane):
    conformalLaplacian 1 (fun z=>z.1*z.2*f z) p=
      p.1*p.2*(orbD 0 (orbD 0 f) p+orbD 1 (orbD 1 f) p)+
        2*p.2*orbD 0 f p+2*p.1*orbD 1 f p:=by
  rw [show (fun z:OrbitPlane=>z.1*z.2*f z)=fun z=>z.2*(z.1*f z) from funext fun _=>by ring]
  rw [lap_snd_mul (contDiff_fst.mul fs),orbD_mul contDiff_fst fs,density_coordD1,zero_mul,zero_add]
  have H:=radial_density_mul_laplacian fs p
  change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 (fun z=>z.1*f z)) p+orbD 1 (orbD 1 (fun z=>z.1*f z)) p=_ at H
  simp only [inv_one,one_pow,one_mul] at H
  rw [H]
  ring

/-- Exact double-radius divided equation on the physical positive
corner rectangle. -/
theorem cornerPhysicalDensityProfile_equation (S:Space)(T:GlobalTwist S)(right north:Bool)
    {p:OrbitPlane}(hx:p.1∈Ioo 0 (S.μ*Real.pi))(hy:p.2∈Ioo 0 Real.pi):
    let q:=cornerPhysicalDensityProfile S right north
    orbD 0 (orbD 0 q) p+2/p.1*orbD 0 q p+orbD 1 (orbD 1 q) p+2/p.2*orbD 1 q p=
      -cornerPhysicalDensityPotential S right north p*q p:=by
  let q:=cornerPhysicalDensityProfile S right north
  let A:=cornerPhysicalDensityPotential S right north
  let f:=fun z=>S.U z*S.V z
  have fs:ContDiff ℝ ∞ f:=(U_smooth S).mul (V_smooth S)
  have eq:(fun z=>z.1*z.2*q z)= (f∘horizonOrbit S right)∘cornerPhysicalAngle north:=
    funext (cornerPhysicalDensityProfile_radius S right north)
  have H:=areaDensity_equation S T (cornerPhysicalOrbit_exterior S right north hx hy)
  change conformalLaplacian S.μ f (horizonOrbit S right (cornerPhysicalAngle north p))=
    -A p*(f (cornerPhysicalOrbit S right north p)) at H
  rw [←density_lap_horizonOrbit S right fs,←cornerPhysicalAngle_lap (fs.comp (horizonOrbit_smooth S right)),←eq,
    lap_two_radius_mul (cornerPhysicalDensityProfile_smooth S right north)] at H
  have E:f (cornerPhysicalOrbit S right north p)=p.1*p.2*q p:=
    (cornerPhysicalDensityProfile_radius S right north p).symm
  rw [E] at H
  apply mul_left_cancel₀ (mul_ne_zero hx.1.ne' hy.1.ne')
  calc
    _=p.1*p.2*(orbD 0 (orbD 0 q) p+orbD 1 (orbD 1 q) p)+2*p.2*orbD 0 q p+2*p.1*orbD 1 q p:=by
      field_simp [hx.1.ne',hy.1.ne']; ring
    _=_:=by linear_combination H

def cornerPhysicalDensityDomain6 (S:Space):Set E₆:=
  {z|‖radialProj6Left z‖<S.μ*Real.pi ∧ ‖radialProj6Right z‖<Real.pi}

theorem cornerPhysicalDensityDomain6_open (S:Space):IsOpen (cornerPhysicalDensityDomain6 S):=
  (isOpen_lt radialProj6Left.continuous.norm continuous_const).inter
    (isOpen_lt radialProj6Right.continuous.norm continuous_const)

def cornerPhysicalDensityLift6 (S:Space)(right north:Bool):E₆→ℝ:=
  lift6 (cornerPhysicalDensityProfile S right north)

def cornerPhysicalDensityPotential6 (S:Space)(right north:Bool):E₆→ℝ:=
  lift6 (cornerPhysicalDensityPotential S right north)

theorem cornerPhysicalDensityLift6_smooth (S:Space)(right north:Bool):
    ContDiff ℝ ∞ (cornerPhysicalDensityLift6 S right north):=
  lift6_smooth (cornerPhysicalDensityProfile_smooth S right north)
    (cornerPhysicalDensityProfile_even S right north)

theorem cornerPhysicalDensityPotential6_smooth (S:Space)(right north:Bool):
    ContDiff ℝ ∞ (cornerPhysicalDensityPotential6 S right north):=
  lift6_smooth (cornerPhysicalDensityPotential_smooth S right north)
    (cornerPhysicalDensityPotential_even S right north)

theorem cornerPhysicalDensityLift6_pos (S:Space)(right north:Bool){z:E₆}
    (hz:z∈cornerPhysicalDensityDomain6 S):
    0<cornerPhysicalDensityLift6 S right north z:=
  cornerPhysicalDensityProfile_pos S right north ⟨norm_nonneg _,hz.1⟩ ⟨norm_nonneg _,hz.2⟩

theorem cornerPhysicalDensityLift6_equation (S:Space)(T:GlobalTwist S)(right north:Bool)
    {z:E₆}(hz:z∈cornerPhysicalDensityDomain6 S):
    Δ (cornerPhysicalDensityLift6 S right north) z=
      -cornerPhysicalDensityPotential6 S right north z*cornerPhysicalDensityLift6 S right north z:=by
  let q:=cornerPhysicalDensityProfile S right north
  let A:=cornerPhysicalDensityPotential S right north
  have qs:=cornerPhysicalDensityProfile_smooth S right north
  have qe:=cornerPhysicalDensityProfile_even S right north
  obtain ⟨g,gs,ge,hg⟩:=doublyEven_quotientX qs qe
  obtain ⟨h,hs,he,hh⟩:=doublyEven_quotientY qs qe
  have gx(p:OrbitPlane):orbD 0 (orbD 0 q) p=g p+p.1*orbD 0 g p:=by
    rw [show orbD 0 q=fun p=>p.1*g p from funext hg,orbD_mul contDiff_fst gs,density_coordD0,one_mul]
  have hy(p:OrbitPlane):orbD 1 (orbD 1 q) p=h p+p.2*orbD 1 h p:=by
    rw [show orbD 1 q=fun p=>p.2*h p from funext hh,orbD_mul contDiff_snd hs,coordSndD1,one_mul]
  let l:=fun p:OrbitPlane=>3*g p+p.1*orbD 0 g p+3*h p+p.2*orbD 1 h p
  let r:=fun p:OrbitPlane=> -A p*q p
  have lc:Continuous l:=(((continuous_const.mul gs.continuous).add
    (continuous_fst.mul (orbD_smooth gs 0).continuous)).add (continuous_const.mul hs.continuous)).add
      (continuous_snd.mul (orbD_smooth hs 1).continuous)
  have rc:Continuous r:=(cornerPhysicalDensityPotential_smooth S right north).continuous.neg.mul qs.continuous
  have H:Ioo (0:ℝ) (S.μ*Real.pi)×ˢIoo (0:ℝ) Real.pi ⊆ {p|l p=r p}:=by
    intro p hp
    have P:=cornerPhysicalDensityProfile_equation S T right north hp.1 hp.2
    change orbD 0 (orbD 0 q) p+2/p.1*orbD 0 q p+orbD 1 (orbD 1 q) p+2/p.2*orbD 1 q p=r p at P
    rw [gx,hy,hg,hh] at P
    have X:2/p.1*(p.1*g p)=2*g p:=by field_simp [hp.1.1.ne']
    have Y:2/p.2*(p.2*h p)=2*h p:=by field_simp [hp.2.1.ne']
    rw [X,Y] at P
    change l p=r p
    dsimp [l]
    linarith only [P]
  have C:=closure_minimal H (isClosed_eq lc rc)
  rw [closure_prod_eq,closure_Ioo (mul_pos S.μ_pos Real.pi_pos).ne,closure_Ioo Real.pi_pos.ne] at C
  have hp:radialPoint6 z∈Icc (0:ℝ) (S.μ*Real.pi)×ˢIcc (0:ℝ) Real.pi:=
    ⟨⟨norm_nonneg _,hz.1.le⟩,⟨norm_nonneg _,hz.2.le⟩⟩
  change Δ (lift6 q) z=r (radialPoint6 z)
  rw [lift6_laplacian qs qe gs ge hs he hg hh]
  exact C hp

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
