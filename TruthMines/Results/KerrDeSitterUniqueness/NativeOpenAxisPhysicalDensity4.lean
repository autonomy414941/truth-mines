/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisNormalDensity
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonDensityLift
import all TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonDensityLift
import Mathlib.Tactic

/-! The actual single-radius ordinary-axis density lift on its
physical normal-first domain. The explicit sine quotient is regular
through the axis and the equation follows from the genuine reflected
density equation. Positivity is restricted to the real physical
interior longitudinal interval. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Core.Analysis.EllipticRegularity

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def axisPhysicalDensityProfile (S:Space)(north:Bool)(c:ℝ)(p:OrbitPlane):ℝ:=
  sineRatio p.1*S.U (nativeOpenAxisNormalChart S north c (microscopicEuclidean p))*
    S.v₀ (nativeOpenAxisNormalChart S north c (microscopicEuclidean p))

def axisPhysicalDensityPotential (S:Space)(north:Bool)(c:ℝ):OrbitPlane→ℝ:=
  nativeOpenAxisNormalPotential S north c∘microscopicEuclidean

theorem axisPhysicalDensityProfile_smooth (S:Space)(north:Bool)(c:ℝ):
    ContDiff ℝ ∞ (axisPhysicalDensityProfile S north c):=
  ((sineRatio_smooth.comp contDiff_fst).mul
    ((U_smooth S).comp ((nativeOpenAxisNormalChart_smooth S north c).comp microscopicEuclidean_smooth))).mul
    (S.v₀_smooth.comp ((nativeOpenAxisNormalChart_smooth S north c).comp microscopicEuclidean_smooth))

theorem axisPhysicalDensityPotential_smooth (S:Space)(north:Bool)(c:ℝ):
    ContDiff ℝ ∞ (axisPhysicalDensityPotential S north c):=
  (nativeOpenAxisNormalPotential_smooth S north c).comp microscopicEuclidean_smooth

theorem axisPhysicalDensityProfile_radius (S:Space)(north:Bool)(c:ℝ)(p:OrbitPlane):
    p.1*axisPhysicalDensityProfile S north c p=
      nativeOpenAxisNormalDensity S north c (microscopicEuclidean p):=by
  have E:Real.sin (nativeOpenAxisNormalChart S north c (microscopicEuclidean p)).2=Real.sin p.1:=by
    rw [nativeOpenAxisNormalChart_coords]
    cases north <;> simp [Real.sin_pi_sub,microscopicEuclidean]
  unfold axisPhysicalDensityProfile nativeOpenAxisNormalDensity
    TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  rw [E,sineRatio_factor p.1]
  ring

theorem axisPhysicalDensityProfile_even (S:Space)(north:Bool)(c:ℝ)(x y:ℝ):
    axisPhysicalDensityProfile S north c (-x,y)=axisPhysicalDensityProfile S north c (x,y):=by
  by_cases h:x=0
  · simp [h]
  · have H:=nativeOpenAxisNormalDensity_odd S north c x y
    rw [←axisPhysicalDensityProfile_radius S north c (-x,y),
      ←axisPhysicalDensityProfile_radius S north c (x,y)] at H
    apply mul_left_cancel₀ h
    linear_combination -H

theorem axisPhysicalDensityPotential_even (S:Space)(north:Bool)(c:ℝ)(x y:ℝ):
    axisPhysicalDensityPotential S north c (-x,y)=axisPhysicalDensityPotential S north c (x,y):=
  nativeOpenAxisNormalPotential_even S north c x y

theorem axisPhysicalDensityProfile_pos (S:Space)(north:Bool)(c:ℝ){p:OrbitPlane}
    (hd:p.1∈Ico 0 Real.pi)(hx:0<c+p.2)(hx':c+p.2<S.μ*Real.pi):
    0<axisPhysicalDensityProfile S north c p:=by
  have hU:0<S.U (nativeOpenAxisNormalChart S north c (microscopicEuclidean p)):=by
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
    rw [nativeOpenAxisNormalChart_coords]
    have h:(c+p.2)/S.μ∈Ioo (0:ℝ) Real.pi:=
      ⟨div_pos hx S.μ_pos,(div_lt_iff₀ S.μ_pos).2 (by linarith)⟩
    change 0<Real.sin ((c+p.2)/S.μ)*S.u₀ _
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi h.1 h.2) (uProfile_pos S _)
  exact mul_pos (mul_pos (sineRatio_pos hd) hU) (vProfile_pos S _)

theorem axisPhysicalDensityProfile_equation (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ)
    {p:OrbitPlane}(hd:p.1≠0):
    let q:=axisPhysicalDensityProfile S north c
    orbD 0 (orbD 0 q) p+2/p.1*orbD 0 q p+orbD 1 (orbD 1 q) p=
      -axisPhysicalDensityPotential S north c p*q p:=by
  let q:=axisPhysicalDensityProfile S north c
  let A:=axisPhysicalDensityPotential S north c
  have H:=nativeOpenAxisNormalDensity_equation S T north c (microscopicEuclidean p)
  rw [←retainedPacked_laplacianOn (U:=univ) isOpen_univ
    (nativeOpenAxisNormalDensity_smooth S north c).contDiffOn (mem_univ _)] at H
  have eq:(fun p=>p.1*q p)=nativeOpenAxisNormalDensity S north c∘microscopicEuclidean:=
    funext (axisPhysicalDensityProfile_radius S north c)
  rw [←eq,radial_density_mul_laplacian (axisPhysicalDensityProfile_smooth S north c)] at H
  change p.1*(orbD 0 (orbD 0 q) p+orbD 1 (orbD 1 q) p)+2*orbD 0 q p=
    -(A p*((nativeOpenAxisNormalDensity S north c∘microscopicEuclidean) p)) at H
  rw [←eq] at H
  apply mul_left_cancel₀ hd
  have E:p.1*(2/p.1*orbD 0 q p)=2*orbD 0 q p:=by field_simp [hd]
  calc _=p.1*(orbD 0 (orbD 0 q) p+orbD 1 (orbD 1 q) p)+2*orbD 0 q p:=by
        rw [←E];ring
    _=_:=by linear_combination H

def axisPhysicalDensityDomain4 (S:Space)(c:ℝ):Set E₄:=
  {z|‖radialProj4 z‖<Real.pi ∧ 0<c+z 3 ∧ c+z 3<S.μ*Real.pi}

theorem axisPhysicalDensityDomain4_open (S:Space)(c:ℝ):
    IsOpen (axisPhysicalDensityDomain4 S c):=
  (isOpen_lt radialProj4.continuous.norm continuous_const).inter
    ((isOpen_lt continuous_const (continuous_const.add (EuclideanSpace.proj (3:Fin 4)).continuous)).inter
      (isOpen_lt (continuous_const.add (EuclideanSpace.proj (3:Fin 4)).continuous) continuous_const))

def axisPhysicalDensityLift4 (S:Space)(north:Bool)(c:ℝ):E₄→ℝ:=lift4 (axisPhysicalDensityProfile S north c)
def axisPhysicalDensityPotential4 (S:Space)(north:Bool)(c:ℝ):E₄→ℝ:=lift4 (axisPhysicalDensityPotential S north c)

theorem axisPhysicalDensityLift4_smooth (S:Space)(north:Bool)(c:ℝ):
    ContDiff ℝ ∞ (axisPhysicalDensityLift4 S north c):=
  lift4_smooth (axisPhysicalDensityProfile_smooth S north c) (axisPhysicalDensityProfile_even S north c)

theorem axisPhysicalDensityPotential4_smooth (S:Space)(north:Bool)(c:ℝ):
    ContDiff ℝ ∞ (axisPhysicalDensityPotential4 S north c):=
  lift4_smooth (axisPhysicalDensityPotential_smooth S north c) (axisPhysicalDensityPotential_even S north c)

theorem axisPhysicalDensityLift4_pos (S:Space)(north:Bool)(c:ℝ){z:E₄}
    (hz:z∈axisPhysicalDensityDomain4 S c):
    0<axisPhysicalDensityLift4 S north c z:=
  axisPhysicalDensityProfile_pos S north c ⟨norm_nonneg _,hz.1⟩ hz.2.1 hz.2.2

/-- The actual reflected density PDE holds on the entire lifted
space, in particular on the positive physical open-axis domain. -/
theorem axisPhysicalDensityLift4_equation (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ)(z:E₄):
    Δ (axisPhysicalDensityLift4 S north c) z=
      -axisPhysicalDensityPotential4 S north c z*axisPhysicalDensityLift4 S north c z:=by
  let q:=axisPhysicalDensityProfile S north c
  let A:=axisPhysicalDensityPotential S north c
  have qs:=axisPhysicalDensityProfile_smooth S north c
  have qe:=axisPhysicalDensityProfile_even S north c
  obtain ⟨g,gs,ge,hg⟩:=even_normal_derivative_quotient qs qe
  have gx(p:OrbitPlane):orbD 0 (orbD 0 q) p=g p+p.1*orbD 0 g p:=by
    rw [show orbD 0 q=fun p=>p.1*g p from funext hg,orbD_mul contDiff_fst gs,density_coordD0,one_mul]
  let l:=fun p:OrbitPlane=>3*g p+p.1*orbD 0 g p+orbD 1 (orbD 1 q) p
  let r:=fun p:OrbitPlane=> -A p*q p
  have lc:Continuous l:=(continuous_const.mul gs.continuous |>.add
    (continuous_fst.mul (orbD_smooth gs 0).continuous)).add (orbD_smooth (orbD_smooth qs 1) 1).continuous
  have rc:Continuous r:=(axisPhysicalDensityPotential_smooth S north c).continuous.neg.mul qs.continuous
  have H:Ioi (0:ℝ)×ˢ(univ:Set ℝ) ⊆ {p|l p=r p}:=by
    intro p hp
    have P:=axisPhysicalDensityProfile_equation S T north c hp.1.ne'
    change orbD 0 (orbD 0 q) p+2/p.1*orbD 0 q p+orbD 1 (orbD 1 q) p=r p at P
    rw [gx,hg] at P
    have E:2/p.1*(p.1*g p)=2*g p:=by field_simp [hp.1.ne']
    rw [E] at P
    change l p=r p
    dsimp [l]
    linarith only [P]
  have C:=closure_minimal H (isClosed_eq lc rc)
  rw [closure_prod_eq,closure_Ioi,closure_univ] at C
  have hp:radialPoint4 z∈Ici (0:ℝ)×ˢ(univ:Set ℝ):=
    ⟨norm_nonneg _,mem_univ _⟩
  change Δ (lift4 q) z=r (radialPoint4 z)
  rw [lift4_laplacian qs qe gs ge hg]
  exact C hp

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
