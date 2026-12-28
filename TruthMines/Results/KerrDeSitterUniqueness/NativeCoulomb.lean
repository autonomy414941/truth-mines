module

public import TruthMines.Results.KerrDeSitterUniqueness.GlobalTwist
public import TruthMines.Results.KerrDeSitterUniqueness.ReducedConformalDefinitions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Coulomb boost obtained from the genuine twist and axial field

The right-hand side of the constant-modulus Poisson problem is
globally smooth and odd in each coordinate: all apparent axis
denominators have been eliminated by the actual dragging factors.
The Fourier inverse therefore gives the exact Dirichlet gauge,
with a smooth signed-sine quotient at corners as well as edges. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

def coulombSource (S:Space)(p:OrbitPlane):ℝ :=
  2*S.μ⁻¹*((orbD 0 S.v₀ p/S.v₀ p)*(Real.sin p.2*jY S p)-
    (Real.cos p.2+Real.sin p.2*(orbD 1 S.v₀ p/S.v₀ p))*
      (Real.sin p.1*Real.sin p.2*jX S p))

theorem coulombSource_signed (S:Space):SignedPeriodic (coulombSource S) (-1) (-1):=by
  let V:=SignedPeriodic.of_reflected S.v₀_smooth S.v₀_reflected
  have x:SignedPeriodic (fun p=>orbD 0 S.v₀ p/S.v₀ p) (-1) 1:=by
    simpa using V.derivX.div V (fun p=>(vProfile_pos S p).ne')
  have y:SignedPeriodic (fun p=>orbD 1 S.v₀ p/S.v₀ p) 1 (-1):=by
    simpa using V.derivY.div V (fun p=>(vProfile_pos S p).ne')
  have A:SignedPeriodic (fun p=>(orbD 0 S.v₀ p/S.v₀ p)*(Real.sin p.2*jY S p)) (-1) (-1):=by
    simpa using x.mul (sinY_signed.mul (jY_signed S))
  have B:SignedPeriodic (fun p=>Real.sin p.2*(orbD 1 S.v₀ p/S.v₀ p)) 1 1:=by
    simpa using sinY_signed.mul y
  have C:SignedPeriodic (fun p=>Real.sin p.1*Real.sin p.2*jX S p) (-1) (-1):=by
    simpa using (sinX_signed.mul sinY_signed).mul (jX_signed S)
  have BC:SignedPeriodic (fun p=>(Real.cos p.2+Real.sin p.2*(orbD 1 S.v₀ p/S.v₀ p))*
      (Real.sin p.1*Real.sin p.2*jX S p)) (-1) (-1):=by
    simpa only [one_mul] using (cosY_signed.add B).mul C
  change SignedPeriodic
    (fun p=>2*S.μ⁻¹*((orbD 0 S.v₀ p/S.v₀ p)*(Real.sin p.2*jY S p)-
      (Real.cos p.2+Real.sin p.2*(orbD 1 S.v₀ p/S.v₀ p))*
        (Real.sin p.1*Real.sin p.2*jX S p))) (-1) (-1)
  simpa only [one_mul] using (SignedPeriodic.const (2*S.μ⁻¹)).mul
    (A.sub BC)

theorem twist_regularX (S:Space)(T:GlobalTwist S) {p:OrbitPlane}(hp:p∈Exterior):
    orbD 0 T.Y p/S.V p^2=Real.sin p.1*Real.sin p.2^2*jX S p:=by
  rw [T.dx]
  unfold twistX
  field_simp [(V_pos S hp).ne']

theorem twist_regularY (S:Space)(T:GlobalTwist S) {p:OrbitPlane}(hp:p∈Exterior):
    orbD 1 T.Y p/S.V p^2=Real.sin p.2*jY S p:=by
  rw [T.dy]
  unfold twistY
  field_simp [(V_pos S hp).ne']

theorem V_dx (S:Space)(p:OrbitPlane):
    orbD 0 S.V p=Real.sin p.2*orbD 0 S.v₀ p:=by
  have s:ContDiff ℝ ∞ (fun p:OrbitPlane=>Real.sin p.2):=Real.contDiff_sin.comp contDiff_snd
  have e:orbD 0 (fun p:OrbitPlane=>Real.sin p.2) p=0:=
    (sliceX_hasDeriv s p.1 p.2).unique (hasDerivAt_const p.1 (Real.sin p.2))
  change orbD 0 (fun p=>Real.sin p.2*S.v₀ p) p=_
  rw [orbD_mul s S.v₀_smooth,e,zero_mul,zero_add]

theorem V_dy (S:Space)(p:OrbitPlane):
    orbD 1 S.V p=Real.cos p.2*S.v₀ p+Real.sin p.2*orbD 1 S.v₀ p:=by
  have s:ContDiff ℝ ∞ (fun p:OrbitPlane=>Real.sin p.2):=Real.contDiff_sin.comp contDiff_snd
  have e:orbD 1 (fun p:OrbitPlane=>Real.sin p.2) p=Real.cos p.2:=
    (sliceY_hasDeriv s p.1 p.2).unique (Real.hasDerivAt_sin p.2)
  change orbD 1 (fun p=>Real.sin p.2*S.v₀ p) p=_
  rw [orbD_mul s S.v₀_smooth,e]

theorem coulombSource_eq (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    coulombSource S p=2*S.μ⁻¹*((orbD 0 S.V p/S.V p)*(orbD 1 T.Y p/S.V p^2)-
      (orbD 1 S.V p/S.V p)*(orbD 0 T.Y p/S.V p^2)):=by
  rw [twist_regularX S T hp,twist_regularY S T hp,V_dx,V_dy]
  unfold coulombSource TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  field_simp [(Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne',(vProfile_pos S p).ne']

structure GlobalCoulomb (S:Space)(T:GlobalTwist S) where
  lam: OrbitPlane→ℝ
  profile: OrbitPlane→ℝ
  smooth: ContDiff ℝ ∞ lam
  profileSmooth: ContDiff ℝ ∞ profile
  factor: ∀p,lam p=Real.sin p.1*Real.sin p.2*profile p
  equation: ∀p∈Exterior,coulombGaugeEq S.μ S.V T.Y lam p=0

theorem globalCoulomb_exists (S:Space)(T:GlobalTwist S):Nonempty (GlobalCoulomb S T):=by
  have H:=coulombSource_signed S
  obtain ⟨l,K,ls,Ks,Ke,Eq⟩:=odd_odd_poisson_factor S.μ_pos H.smooth H.px H.py
    (fun x y=>by simpa using H.signX x y) (fun x y=>by simpa using H.signY x y)
  refine ⟨⟨l,K,ls,Ks,Ke,?_⟩⟩
  intro p hp
  change lap S.μ l p-2*S.μ⁻¹*((orbD 0 S.V p/S.V p)*(orbD 1 T.Y p/S.V p^2)-
    (orbD 1 S.V p/S.V p)*(orbD 0 T.Y p/S.V p^2))=0
  rw [←coulombSource_eq S T hp]
  exact sub_eq_zero.mpr (Eq p)

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
