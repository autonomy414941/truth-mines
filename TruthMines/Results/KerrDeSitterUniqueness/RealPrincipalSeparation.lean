module

public import TruthMines.Results.KerrDeSitterUniqueness.PrincipalPhaseSynchronization
import Mathlib.Tactic

/-! # Real separated principal coordinates on the actual rectangle

A synchronized cube-root phase gives real cyclic coefficients. The
closed-rectangle line-integral identities then force the real and
imaginary coordinates to depend on separate variables, with genuine
smooth representatives given by the axis and horizon integrals. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)

/-- Multiplication by a cube root of unity preserves the exact normalized
principal potential and its derivative identities. -/
def rotate (ζ:ℂ)(hζ:ζ^3=1):PrincipalPotential S P where
  phi:=fun p=>ζ*Q.phi p
  cT:=ζ*Q.cT
  cP:=ζ*Q.cP
  diff:=fun p hp=>(ComplexDiffAt.const ζ p).mul (Q.diff p hp)
  cube:=by
    intro p hp
    rw [mul_pow,hζ,one_mul,Q.cube p hp]
  time:=by intro p hp;rw [mul_assoc,Q.time p hp]
  axial:=by intro p hp;rw [mul_assoc,Q.axial p hp]
  dz:=by
    intro p hp
    rw [dzConformal_const_mul S.μ ζ (Q.diff p hp),Q.dz p hp]
    ring
  dbar:=by
    intro p hp
    rw [dbarConformal_const_mul S.μ ζ (Q.diff p hp),Q.dbar p hp]
    ring

include Q in
theorem real_coefficients_exist (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)(hJ:P.J≠0):
    ∃Q':PrincipalPotential S P,Q'.cT.im=0∧Q'.cP.im=0:=by
  obtain ⟨ζ,hζ,ht,hp⟩:=Q.rotating_phase_coefficients S P hD hJ
  exact ⟨Q.rotate S P ζ hζ,ht,hp⟩

theorem boundaryPhi_rotate (ζ:ℂ)(hζ:ζ^3=1)(p:OrbitPlane)(hp:p∈closedOrbitRect2):
    (Q.rotate S P ζ hζ).boundaryPhi S P p=ζ*Q.boundaryPhi S P p:=by
  have e:EqOn ((Q.rotate S P ζ hζ).boundaryPhi S P) (fun p=>ζ*Q.boundaryPhi S P p) Exterior:=by
    intro p hp
    change _=ζ*Q.boundaryPhi S P p
    rw [(Q.rotate S P ζ hζ).boundaryPhi_eq S P hp,Q.boundaryPhi_eq S P hp]
    rfl
  have cl:closure Exterior=closedOrbitRect2:=by
    unfold Exterior closedOrbitRect2
    rw [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  exact e.of_subset_closure ((Q.rotate S P ζ hζ).boundaryPhi_cont S P).continuousOn
    (continuous_const.mul (Q.boundaryPhi_cont S P)).continuousOn
    (show Exterior⊆closedOrbitRect2 from cl ▸ subset_closure) (cl ▸ subset_rfl) hp

theorem gradient_components_real (ht:Q.cT.im=0)(hp:Q.cP.im=0)(q:OrbitPlane):
    (Q.X S P q).im=0∧(Q.Y S P q).re=0:=by
  unfold X Y xp xm cyclic
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.div_ofNat_re,Complex.div_ofNat_im,
    ht,hp]
  constructor <;> ring

def radialCoordinate (x:ℝ):ℝ:=(Q.boundaryPhi S P (0,0)).re+
  S.μ*Q.cT.re*(∫t in (0:ℝ)..x,Real.exp (S.a (t,0))*S.U (t,0))

def polarCoordinate (y:ℝ):ℝ:=(Q.boundaryPhi S P (0,0)).im-
  (Q.cP.re+S.drag (0,0)*Q.cT.re)*areaCoord S 0 y

theorem radial_derivative (x:ℝ):HasDerivAt (Q.radialCoordinate S P)
    (S.μ*Q.cT.re*Real.exp (S.a (x,0))*S.U (x,0)) x:=by
  have c:Continuous (fun t=>Real.exp (S.a (t,0))*S.U (t,0)):=
    (Real.continuous_exp.comp (S.a_smooth.continuous.comp (continuous_id.prodMk continuous_const))).mul
      ((U_smooth S).continuous.comp (continuous_id.prodMk continuous_const))
  have d:=intervalIntegral.integral_hasDerivAt_right
    (c.intervalIntegrable 0 x) c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  unfold radialCoordinate
  convert ((d.const_mul (S.μ*Q.cT.re)).const_add ((Q.boundaryPhi S P (0,0)).re)) using 1 <;> ring

theorem polar_derivative (y:ℝ):HasDerivAt (Q.polarCoordinate S P)
    (-(Q.cP.re+S.drag (0,0)*Q.cT.re)*horizonDensity S 0 y) y:=by
  unfold polarCoordinate
  convert (hasDerivAt_const y ((Q.boundaryPhi S P (0,0)).im)).sub
    ((areaCoord_derivative S 0 y).const_mul (Q.cP.re+S.drag (0,0)*Q.cT.re)) using 1 <;> ring

private theorem radial_axis {x:ℝ}(hx:x∈Icc 0 Real.pi):
    Q.radialCoordinate S P x=(Q.boundaryPhi S P (x,0)).re:=by
  have hp:(0:ℝ)∈Icc 0 Real.pi:=⟨le_rfl,Real.pi_pos.le⟩
  have e:=Q.boundaryPhi_x S P hp hx hp
  have q:EqOn (fun t=>(S.μ:ℂ)*Q.X S P (t,0))
      (fun t=>((Real.exp (S.a (t,0))*S.U (t,0):ℝ):ℂ)*((S.μ:ℂ)*Q.cT)) (uIcc 0 x):=by
    intro t ht
    rw [uIcc_of_le hx.1] at ht
    have ht':t∈Icc 0 Real.pi:=⟨ht.1,ht.2.trans hx.2⟩
    change (S.μ:ℂ)*Q.X S P (t,0)=_
    rw [(Q.axis_gradient S P (t,0) ⟨ht',hp⟩ Real.sin_zero).1]
    dsimp only
    rw [Complex.ofReal_mul]
    ring
  rw [intervalIntegral.integral_congr q,intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal] at e
  have ee:=congrArg Complex.re e
  simp only [Complex.sub_re,Complex.re_ofReal_mul] at ee
  unfold radialCoordinate
  linarith

private theorem polar_horizon {y:ℝ}(hy:y∈Icc 0 Real.pi):
    Q.polarCoordinate S P y=(Q.boundaryPhi S P (0,y)).im:=by
  have e:=Q.horizon_line S P (x:=0) (Or.inl rfl) hy
  have ee:=congrArg Complex.im e
  simp only [Complex.sub_im,Complex.mul_im,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im] at ee
  unfold polarCoordinate
  nlinarith

theorem real_separated_on_boundary (ht:Q.cT.im=0)(hp:Q.cP.im=0)(q:OrbitPlane)(hq:q∈closedOrbitRect2):
    Q.boundaryPhi S P q=(Q.radialCoordinate S P q.1:ℂ)+Complex.I*(Q.polarCoordinate S P q.2:ℂ):=by
  have h0:(0:ℝ)∈Icc 0 Real.pi:=⟨le_rfl,Real.pi_pos.le⟩
  have ex:=Q.boundaryPhi_x S P h0 hq.1 hq.2
  have ey:=Q.boundaryPhi_y S P h0 hq.2 hq.1
  have cx:ContinuousOn (fun t=>(S.μ:ℂ)*Q.X S P (t,q.2)) (uIcc 0 q.1):=by
    rw [uIcc_of_le hq.1.1]
    exact continuousOn_const.mul ((Q.continuous_gradients S P).1.comp
      ((continuous_id.prodMk continuous_const).continuousOn) (fun t ht=>⟨⟨ht.1,ht.2.trans hq.1.2⟩,hq.2⟩))
  have cy:ContinuousOn (fun t=>Q.Y S P (q.1,t)) (uIcc 0 q.2):=by
    rw [uIcc_of_le hq.2.1]
    exact (Q.continuous_gradients S P).2.comp
      ((continuous_const.prodMk continuous_id).continuousOn) (fun t ht=>⟨hq.1,⟨ht.1,ht.2.trans hq.2.2⟩⟩)
  have ix:(∫t in (0:ℝ)..q.1,((S.μ:ℂ)*Q.X S P (t,q.2)).im)=
      (∫t in (0:ℝ)..q.1,(S.μ:ℂ)*Q.X S P (t,q.2)).im:=
    intervalIntegral.intervalIntegral_im cx.intervalIntegrable
  have iy:(∫t in (0:ℝ)..q.2,(Q.Y S P (q.1,t)).re)=
      (∫t in (0:ℝ)..q.2,Q.Y S P (q.1,t)).re:=
    intervalIntegral.intervalIntegral_re cy.intervalIntegrable
  have ex0:=congrArg Complex.im ex
  have ey0:=congrArg Complex.re ey
  rw [←ix] at ex0
  rw [←iy] at ey0
  have hx:(∫t in (0:ℝ)..q.1,((S.μ:ℂ)*Q.X S P (t,q.2)).im)=0:=by
    simp_rw [Complex.im_ofReal_mul,fun t=>(Q.gradient_components_real S P ht hp (t,q.2)).1,mul_zero]
    exact intervalIntegral.integral_zero
  have hy:(∫t in (0:ℝ)..q.2,(Q.Y S P (q.1,t)).re)=0:=by
    simp_rw [fun t=>(Q.gradient_components_real S P ht hp (q.1,t)).2]
    exact intervalIntegral.integral_zero
  rw [hx] at ex0
  rw [hy] at ey0
  rw [Q.radial_axis S P hq.1,Q.polar_horizon S P hq.2]
  apply Complex.ext
  · simp only [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,mul_zero,sub_zero,add_zero]
    exact sub_eq_zero.mp ey0
  · simp only [Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,one_mul,zero_add]
    exact sub_eq_zero.mp ex0

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
