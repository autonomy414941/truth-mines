/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCarlemanPairing
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogShiftWeight
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicScalarDivergence

/-!
# Exact logarithmic-weight conjugation and normalized wave splitting

The radial-column normalization produces a skew derivative and a
tangential divergence operator. Their conjugation is an equality of
actual compact-test endomorphisms, not a comparison of symbols.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

lemma cylRadialFunction_D {f : ℝ → ℝ} {b : ℝ} {z : E}
    (hf : HasDerivAt f b (z 1)) (i : I) :
    D i (fun y => f (y 1)) z = if i = 1 then b else 0 := by
  unfold D Coordinate.partialAlong
  change (fderiv ℝ (f∘(ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ)) z) (e i)=_
  rw [(hf.hasFDerivAt.comp z
    (ContinuousLinearMap.proj (1:I) : E →L[ℝ] ℝ).hasFDerivAt).fderiv]
  by_cases hi : i = 1
  · subst i
    simp [e]
  · simp [e,hi,Ne.symm hi]

lemma cylRadialFunction_direction {X:E→E} {f : ℝ→ℝ} {b : ℝ} {z:E}
    (hx:X z 1=1) (hf:HasDerivAt f b (z 1)) :
    cylDirection X (fun y=>f (y 1)) z=b := by
  unfold cylDirection
  simp_rw [cylRadialFunction_D hf]
  simp [hx,mul_ite]

lemma cylRadialFunction_flux {J:MetricField} {f : ℝ→ℝ} {b : ℝ} {z:E}
    (hj:∀ i:I,J z i 1=0) (hf:HasDerivAt f b (z 1)) :
    cylFlux J (fun y=>f (y 1)) z=0 := by
  funext i
  unfold cylFlux
  simp_rw [cylRadialFunction_D hf]
  simp [mul_ite,hj]

lemma cylLogPhase_coeff {P α β ε:ℝ} (hε:0<ε) :
    CylCoeff P (fun z:E=>subsonicLogPhase α β ε (z 1)) := by
  have h : ContDiff ℝ ∞ (fun z:E=>Real.exp (z 1)) :=
    (ContinuousLinearMap.proj (1:I) : E→L[ℝ]ℝ).contDiff.exp
  have hd : ContDiff ℝ ∞ (fun z:E=>1+ε*Real.exp (z 1)) :=
    contDiff_const.add (contDiff_const.mul h)
  refine ⟨?_,fun v y=>rfl⟩
  exact (contDiff_const.mul h).add
    (contDiff_const.mul (hd.log (fun z=>(subsonicLog_den_pos (t:=z 1) hε.le).ne')))

lemma cylLogSlope_coeff {P α β ε:ℝ} (hε:0≤ε) :
    CylCoeff P (fun z:E=>subsonicLogSlope α β ε (z 1)) := by
  have h : ContDiff ℝ ∞ (fun z:E=>Real.exp (z 1)) :=
    (ContinuousLinearMap.proj (1:I) : E→L[ℝ]ℝ).contDiff.exp
  have hd : ContDiff ℝ ∞ (fun z:E=>1+ε*Real.exp (z 1)) :=
    contDiff_const.add (contDiff_const.mul h)
  refine ⟨?_,fun v y=>rfl⟩
  exact (contDiff_const.mul h).add
    ((contDiff_const.mul h).div hd (fun z=>(subsonicLog_den_pos (t:=z 1) hε).ne'))

lemma cylLogAmplitude_coeff {P α β ε:ℝ} (hε:0<ε) (sgn:ℝ) :
    CylCoeff P (fun z:E=>Real.exp (sgn*subsonicLogPhase α β ε (z 1))) := by
  refine ⟨(contDiff_const.mul (cylLogPhase_coeff (P:=P) (α:=α) (β:=β) hε).smooth).exp,
    fun v y=>rfl⟩

/-- Exact operator conjugation by the regularized logarithmic phase. -/
theorem cylLogCarleman_conjugation {P α β ε:ℝ} (hε:0<ε)
    (μ:E→ℝ) (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    (X:E→E) (hX:∀ i,CylCoeff P (fun z=>X z i)) (hx:∀ z,X z 1=1)
    (J:MetricField) (hJ:∀ i j,CylCoeff P (fun z=>J z i j))
    (hs:∀ z,(J z).IsSymm) (hj:∀ z i,J z i 1=0)
    (u:CylTestFn P) :
    let a := fun z:E=>subsonicLogSlope α β ε (z 1)
    let ha := cylLogSlope_coeff (P:=P) (α:=α) (β:=β) hε.le
    let Dm := cylSkewEnd μ hμ hpos X hX
    let H := cylDivergenceEnd μ hμ hpos J hJ
    let A0 := cylMultiplicationEnd a ha
    let A1 := cylMultiplicationEnd (cylDirection X a) (ha.direction hX)
    let M := cylMultiplicationEnd (fun z=>Real.exp ((-1)*subsonicLogPhase α β ε (z 1)))
      (cylLogAmplitude_coeff (P:=P) (α:=α) (β:=β) hε (-1))
    (Dm^2+H) (M u) = M ((show Module.End ℝ (CylTestFn P) from Dm^2+H+A0^2-2*A0*Dm-A1) u) := by
  intro a ha Dm H A0 A1 M
  let m:E→ℝ:=fun z=>Real.exp ((-1)*subsonicLogPhase α β ε (z 1))
  have hm : CylCoeff P m := cylLogAmplitude_coeff hε (-1)
  have hphase (z:E):cylDirection X m z= -a z*m z := by
    have hd:=((subsonicLogPhase_hasDerivAt α β ε (z 1) hε).const_mul (-1)).exp
    rw [cylRadialFunction_direction (hx z) hd]
    change m z*((-1)*a z)=_
    ring
  have hH : H*M=M*H := by
    apply cylDivergenceEnd_mul μ hμ hpos J hJ hs m hm
    intro z
    exact cylRadialFunction_flux (hj z)
      (((subsonicLogPhase_hasDerivAt α β ε (z 1) hε).const_mul (-1)).exp)
  ext z
  have hsq := cylSkewSquare_conjugation isOpen_univ hμ.smooth.contDiffOn
    (fun z _=>hpos z) (fun i=>(hX i).smooth.contDiffOn) hm.smooth.contDiffOn
    ha.smooth.contDiffOn (cylTestFn_property u).smooth.contDiffOn
    (fun y _=>hphase y) (mem_univ z)
  have hH' : H (M u) z = m z*H u z := by
    exact congrArg (fun L:Module.End ℝ (CylTestFn P)=>L u z) hH
  simp only [pow_two,two_mul,Module.End.mul_apply,LinearMap.add_apply,LinearMap.sub_apply]
  change cylSkewDerivative μ X (cylSkewDerivative μ X (fun y=>m y*u y)) z+
    H (M u) z=m z*(cylSkewDerivative μ X (cylSkewDerivative μ X u) z+
      H u z+a z*(a z*u z)-
      (a z*cylSkewDerivative μ X u z+a z*cylSkewDerivative μ X u z)-
      cylDirection X a z*u z)
  rw [hsq,hH']
  ring

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
