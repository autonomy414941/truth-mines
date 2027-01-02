/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RegularTwistProfile
public import TruthMines.Results.KerrDeSitterUniqueness.ScalarEinsteinEquations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # The actual regular logarithmic orbit equations

The frozen metric already supplies the smooth positive sine quotients.
Taking their real logarithms gives the regular `r,a,b` variables on
the entire reflected plane. Their three scalar residuals are the
literal normalized Einstein equations, including the cotangent
derivatives and the modulus factors. This precedes any choice of a
Banach function space for the nonlinear map. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

def regularLogU (S:Space) (p:OrbitPlane):ℝ:=Real.log (S.u₀ p)
def regularLogV (S:Space) (p:OrbitPlane):ℝ:=Real.log (S.v₀ p)
def regularRhoLog (S:Space) (p:OrbitPlane):ℝ:=regularLogU S p+regularLogV S p

theorem regularLogU_smooth (S:Space):ContDiff ℝ ∞ (regularLogU S):=
  S.u₀_smooth.log (fun p=>(uProfile_pos S p).ne')
theorem regularLogV_smooth (S:Space):ContDiff ℝ ∞ (regularLogV S):=
  S.v₀_smooth.log (fun p=>(vProfile_pos S p).ne')
theorem regularRhoLog_smooth (S:Space):ContDiff ℝ ∞ (regularRhoLog S):=
  (regularLogU_smooth S).add (regularLogV_smooth S)

theorem regularLogU_reflected (S:Space):IsReflectedEven2D (regularLogU S):=by
  intro x y
  unfold regularLogU
  obtain ⟨e1,e2,e3,e4⟩:=S.u₀_reflected x y
  rw [e1,e2,e3,e4]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem regularLogV_reflected (S:Space):IsReflectedEven2D (regularLogV S):=by
  intro x y
  unfold regularLogV
  obtain ⟨e1,e2,e3,e4⟩:=S.v₀_reflected x y
  rw [e1,e2,e3,e4]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem regularRhoLog_reflected (S:Space):IsReflectedEven2D (regularRhoLog S):=by
  intro x y
  unfold regularRhoLog
  obtain ⟨e1,e2,e3,e4⟩:=regularLogU_reflected S x y
  obtain ⟨d1,d2,d3,d4⟩:=regularLogV_reflected S x y
  rw [e1,e2,e3,e4,d1,d2,d3,d4]
  exact ⟨rfl,rfl,rfl,rfl⟩

def sineCoord (i:OrbitSlot) (p:OrbitPlane):ℝ :=
  if i=0 then Real.sin p.1 else Real.sin p.2
def cosineCoord (i:OrbitSlot) (p:OrbitPlane):ℝ :=
  if i=0 then Real.cos p.1 else Real.cos p.2

def sineExp (i:OrbitSlot) (h:OrbitPlane→ℝ) (p:OrbitPlane):ℝ :=
  sineCoord i p*Real.exp (h p)

theorem sineCoord_smooth (i:OrbitSlot):ContDiff ℝ ∞ (sineCoord i):=by
  fin_cases i
  · exact Real.contDiff_sin.comp contDiff_fst
  · exact Real.contDiff_sin.comp contDiff_snd

theorem cosineCoord_smooth (i:OrbitSlot):ContDiff ℝ ∞ (cosineCoord i):=by
  fin_cases i
  · exact Real.contDiff_cos.comp contDiff_fst
  · exact Real.contDiff_cos.comp contDiff_snd

theorem sineCoord_first (i j:OrbitSlot) (p:OrbitPlane):
    orbD j (sineCoord i) p=if j=i then cosineCoord i p else 0:=by
  fin_cases i <;> fin_cases j
  · exact (sliceX_hasDeriv (sineCoord_smooth 0) p.1 p.2).unique (Real.hasDerivAt_sin p.1)
  · exact (sliceY_hasDeriv (sineCoord_smooth 0) p.1 p.2).unique (hasDerivAt_const p.2 (Real.sin p.1))
  · exact (sliceX_hasDeriv (sineCoord_smooth 1) p.1 p.2).unique (hasDerivAt_const p.1 (Real.sin p.2))
  · exact (sliceY_hasDeriv (sineCoord_smooth 1) p.1 p.2).unique (Real.hasDerivAt_sin p.2)

theorem cosineCoord_first (i j:OrbitSlot) (p:OrbitPlane):
    orbD j (cosineCoord i) p=if j=i then -sineCoord i p else 0:=by
  fin_cases i <;> fin_cases j
  · exact (sliceX_hasDeriv (cosineCoord_smooth 0) p.1 p.2).unique (Real.hasDerivAt_cos p.1)
  · exact (sliceY_hasDeriv (cosineCoord_smooth 0) p.1 p.2).unique (hasDerivAt_const p.2 (Real.cos p.1))
  · exact (sliceX_hasDeriv (cosineCoord_smooth 1) p.1 p.2).unique (hasDerivAt_const p.1 (Real.cos p.2))
  · exact (sliceY_hasDeriv (cosineCoord_smooth 1) p.1 p.2).unique (Real.hasDerivAt_cos p.2)

theorem sineCoord_second (i j:OrbitSlot) (p:OrbitPlane):
    orbD j (orbD j (sineCoord i)) p=if j=i then -sineCoord i p else 0:=by
  by_cases h:j=i
  · rw [show orbD j (sineCoord i)=cosineCoord i from funext (fun q=>by simp [sineCoord_first,h]),
      cosineCoord_first]
  · rw [show orbD j (sineCoord i)=fun _=>0 from funext (fun q=>by simp [sineCoord_first,h])]
    simp [orbD,h]

theorem sineExp_first {h:OrbitPlane→ℝ} (hs:ContDiff ℝ ∞ h) (i j:OrbitSlot) (p:OrbitPlane):
    orbD j (sineExp i h) p =
      Real.exp (h p)*(orbD j (sineCoord i) p+sineCoord i p*orbD j h p):=by
  unfold sineExp
  have he:ContDiff ℝ ∞ (fun q=>Real.exp (h q)):=Real.contDiff_exp.comp hs
  rw [orbD_mul (F:=sineCoord i) (H:=fun q=>Real.exp (h q)) (sineCoord_smooth i) he,orbD_exp hs]
  ring

theorem sineExp_second {h:OrbitPlane→ℝ} (hs:ContDiff ℝ ∞ h) (i j:OrbitSlot) (p:OrbitPlane):
    orbD j (orbD j (sineExp i h)) p =
      Real.exp (h p)*(orbD j (orbD j (sineCoord i)) p+
        2*orbD j (sineCoord i) p*orbD j h p+
        sineCoord i p*((orbD j h p)^2+orbD j (orbD j h) p)):=by
  rw [show orbD j (sineExp i h)=fun q=>Real.exp (h q)*
    (orbD j (sineCoord i) q+sineCoord i q*orbD j h q) from funext (sineExp_first hs i j)]
  have si:=sineCoord_smooth i
  have sj:=orbD_smooth si j
  have hj:=orbD_smooth hs j
  have he:ContDiff ℝ ∞ (fun q=>Real.exp (h q)):=Real.contDiff_exp.comp hs
  rw [orbD_mul (F:=fun q=>Real.exp (h q))
    (H:=fun q=>orbD j (sineCoord i) q+sineCoord i q*orbD j h q)
    he (sj.add (si.mul hj)),orbD_exp hs,
    orbD_add (F:=orbD j (sineCoord i)) (H:=fun q=>sineCoord i q*orbD j h q) sj (si.mul hj),
    orbD_mul si hj]
  ring

theorem sineExp_ratio {h:OrbitPlane→ℝ} (hs:ContDiff ℝ ∞ h) (i j:OrbitSlot)
    {p:OrbitPlane} (hp:sineCoord i p≠0):
    orbD j (sineExp i h) p/sineExp i h p =
      orbD j h p+(if j=i then cosineCoord i p/sineCoord i p else 0):=by
  rw [sineExp_first hs,sineCoord_first]
  unfold sineExp
  split <;> field_simp [hp,Real.exp_ne_zero _] <;> ring

theorem sineExp_second_ratio {h:OrbitPlane→ℝ} (hs:ContDiff ℝ ∞ h) (i j:OrbitSlot)
    {p:OrbitPlane} (hp:sineCoord i p≠0):
    orbD j (orbD j (sineExp i h)) p/sineExp i h p =
      orbD j (orbD j h) p+(orbD j h p)^2+
      (if j=i then 2*(cosineCoord i p/sineCoord i p)*orbD j h p-1 else 0):=by
  rw [sineExp_second hs,sineCoord_first,sineCoord_second]
  unfold sineExp
  split <;> field_simp [hp,Real.exp_ne_zero _] <;> ring

theorem nativeU_sineExp (S:Space):S.U=sineExp 0 (regularLogU S):=by
  funext p
  simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U,sineExp,sineCoord,regularLogU,
    Real.exp_log (uProfile_pos S p)]
theorem nativeV_sineExp (S:Space):S.V=sineExp 1 (regularLogV S):=by
  funext p
  simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,sineExp,sineCoord,regularLogV,
    Real.exp_log (vProfile_pos S p)]

def twistEnergy (S:Space) (T:GlobalTwist S) (p:OrbitPlane):ℝ :=
  conformalDot S.μ T.Y T.Y p/(4*S.V p^4)

def cotX (p:OrbitPlane):ℝ := Real.cos p.1/Real.sin p.1
def cotY (p:OrbitPlane):ℝ := Real.cos p.2/Real.sin p.2

/-- The true radius residual in regular coordinates. The physical
longitudinal derivative is `μ⁻¹ ∂θ`. -/
def regularRadiusResidual (S:Space) (p:OrbitPlane):ℝ :=
  conformalLaplacian S.μ (regularRhoLog S) p+
    2*S.μ⁻¹^2*cotX p*orbD 0 (regularRhoLog S) p+
    2*cotY p*orbD 1 (regularRhoLog S) p+
    conformalDot S.μ (regularRhoLog S) (regularRhoLog S) p -
    S.μ⁻¹^2-1+2*S.Λ*Real.exp (2*S.a p)

def regularAxialResidual (S:Space) (T:GlobalTwist S) (p:OrbitPlane):ℝ :=
  conformalLaplacian S.μ (regularLogV S) p+
    S.μ⁻¹^2*cotX p*orbD 0 (regularLogV S) p+
    cotY p*orbD 1 (regularLogV S) p+
    cotY p*orbD 1 (regularRhoLog S) p+
    conformalDot S.μ (regularRhoLog S) (regularLogV S) p-1+
    2*twistEnergy S T p+S.Λ*Real.exp (2*S.a p)

def regularAreaResidual (S:Space) (T:GlobalTwist S) (p:OrbitPlane):ℝ :=
  conformalLaplacian S.μ (regularLogV S) p+conformalLaplacian S.μ S.a p-1+
    2*cotY p*orbD 1 (regularLogV S) p+
    conformalDot S.μ (regularLogV S) (regularLogV S) p+
    twistEnergy S T p+S.Λ*Real.exp (2*S.a p)

/-- Direct normalization of the three native Einstein residuals. -/
theorem regular_lapse_equations (S:Space) (T:GlobalTwist S) {p:OrbitPlane}
    (hp:p∈Exterior):
    regularRadiusResidual S p=0∧regularAxialResidual S T p=0∧regularAreaResidual S T p=0:=by
  have un: S.U p≠0:=(U_pos S hp).ne'
  have vn: S.V p≠0:=(V_pos S hp).ne'
  have sx:Real.sin p.1≠0:=(Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne'
  have sy:Real.sin p.2≠0:=(Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  let l:=regularLogU S
  let a:=regularLogV S
  have hu0:orbD 0 S.U p/S.U p=orbD 0 l p+cotX p:=by
    rw [nativeU_sineExp];exact sineExp_ratio (regularLogU_smooth S) 0 0 sx
  have hu1:orbD 1 S.U p/S.U p=orbD 1 l p:=by
    rw [nativeU_sineExp]
    simpa [l] using sineExp_ratio (regularLogU_smooth S) 0 1 (p:=p) sx
  have hv0:orbD 0 S.V p/S.V p=orbD 0 a p:=by
    rw [nativeV_sineExp]
    simpa [a] using sineExp_ratio (regularLogV_smooth S) 1 0 (p:=p) sy
  have hv1:orbD 1 S.V p/S.V p=orbD 1 a p+cotY p:=by
    rw [nativeV_sineExp];exact sineExp_ratio (regularLogV_smooth S) 1 1 sy
  have huu0:orbD 0 (orbD 0 S.U) p/S.U p =
      orbD 0 (orbD 0 l) p+(orbD 0 l p)^2+2*cotX p*orbD 0 l p-1:=by
    rw [nativeU_sineExp]
    have H:=sineExp_second_ratio (regularLogU_smooth S) 0 0 (p:=p) sx
    simpa [sineCoord,cosineCoord,cotX,l,add_sub_assoc] using H
  have huu1:orbD 1 (orbD 1 S.U) p/S.U p =
      orbD 1 (orbD 1 l) p+(orbD 1 l p)^2:=by
    rw [nativeU_sineExp]
    simpa using sineExp_second_ratio (regularLogU_smooth S) 0 1 (p:=p) sx
  have hvv0:orbD 0 (orbD 0 S.V) p/S.V p =
      orbD 0 (orbD 0 a) p+(orbD 0 a p)^2:=by
    rw [nativeV_sineExp]
    simpa using sineExp_second_ratio (regularLogV_smooth S) 1 0 (p:=p) sy
  have hvv1:orbD 1 (orbD 1 S.V) p/S.V p =
      orbD 1 (orbD 1 a) p+(orbD 1 a p)^2+2*cotY p*orbD 1 a p-1:=by
    rw [nativeV_sineExp]
    have H:=sineExp_second_ratio (regularLogV_smooth S) 1 1 (p:=p) sy
    simpa [sineCoord,cosineCoord,cotY,a,add_sub_assoc] using H
  let C:=S.μ⁻¹^2*(orbD 0 S.U p/S.U p)*(orbD 0 S.V p/S.V p)+
    (orbD 1 S.U p/S.U p)*(orbD 1 S.V p/S.V p)
  let LU:=S.μ⁻¹^2*(orbD 0 (orbD 0 S.U) p/S.U p)+orbD 1 (orbD 1 S.U) p/S.U p
  let LV:=S.μ⁻¹^2*(orbD 0 (orbD 0 S.V) p/S.V p)+orbD 1 (orbD 1 S.V) p/S.V p
  have eU:LU+C-2*twistEnergy S T p+S.Λ*Real.exp (2*S.a p)=0:=by
    have H:=scalar_U S T hp
    calc _=conformalEqU S.μ S.Λ S.U S.V S.a T.Y p/S.U p:=by
            simp only [conformalEqU, conformalLaplacian, conformalDot, twistEnergy, LU, C]
            simp only [show dxConformal = orbD 0 by rfl,show dyConformal=orbD 1 by rfl]
            field_simp [un,vn];ring
      _=0:=by rw [H,zero_div]
  have eV:LV+C+2*twistEnergy S T p+S.Λ*Real.exp (2*S.a p)=0:=by
    have H:=scalar_V S T hp
    calc _=conformalEqV S.μ S.Λ S.U S.V S.a T.Y p/S.V p:=by
            simp only [conformalEqV, conformalLaplacian, conformalDot, twistEnergy, LV, C]
            simp only [show dxConformal = orbD 0 by rfl,show dyConformal=orbD 1 by rfl]
            field_simp [un,vn];ring
      _=0:=by rw [H,zero_div]
  have eA:conformalLaplacian S.μ S.a p-C-twistEnergy S T p=0:=by
    have H:=scalar_A S T hp
    calc _=conformalEqA S.μ S.U S.V S.a T.Y p:=by
            simp only [conformalEqA, conformalDot, twistEnergy, C]
            simp only [show dxConformal = orbD 0 by rfl,show dyConformal=orbD 1 by rfl]
            field_simp [un,vn]
      _=0:=H
  have Rj(j:OrbitSlot)(q:OrbitPlane):
      orbD j (regularRhoLog S) q=orbD j l q+orbD j a q:=
    orbD_add (regularLogU_smooth S) (regularLogV_smooth S) q j
  have Rjj(j:OrbitSlot):orbD j (orbD j (regularRhoLog S)) p=
      orbD j (orbD j l) p+orbD j (orbD j a) p:=by
    rw [funext (Rj j)]
    exact orbD_add (orbD_smooth (regularLogU_smooth S) j) (orbD_smooth (regularLogV_smooth S) j) p j
  dsimp only [LU,LV,C] at eU eV eA
  rw [huu0,huu1,hu0,hu1,hv0,hv1] at eU
  rw [hvv0,hvv1,hu0,hu1,hv0,hv1] at eV
  rw [hu0,hu1,hv0,hv1] at eA
  simp only [regularRadiusResidual,regularAxialResidual,regularAreaResidual,conformalLaplacian,conformalDot] at *
  change _ ∧ _ ∧ _
  simp only [show dxConformal = orbD 0 by rfl,show dyConformal=orbD 1 by rfl] at *
  rw [Rjj 0,Rjj 1,Rj 0,Rj 1]
  dsimp [l,a] at *
  constructor
  · linear_combination eU+eV
  constructor
  · linear_combination eV
  · linear_combination eV+eA

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
