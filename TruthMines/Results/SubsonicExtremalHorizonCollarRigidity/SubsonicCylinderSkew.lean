/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCylinderGreen
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicWaveCompletion

/-!
# The skew and symmetric differential identities on compact periodic tests

All coefficients in the logarithmic cylinder are smooth and periodic.
The support condition is imposed only on the test; differentiation
and multiplication by coefficients preserve that support. The exact
radial half-divergence correction is consequently skew for the real
weighted integral, and the tangential divergence operator is
symmetric when its actual principal matrix is symmetric.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

lemma CylCoeff.log {P:ℝ} {f:E→ℝ} (hf:CylCoeff P f) (hpos:∀ z,0<f z) :
    CylCoeff P (fun z=>Real.log (f z)) :=
  ⟨hf.smooth.log (fun z=>(hpos z).ne'),fun v y=>by rw [hf.periodic]⟩

lemma CylCoeff.sum {P:ℝ} {ι:Type*} (s:Finset ι) {f:ι→E→ℝ}
    (hf:∀ i∈s,CylCoeff P (f i)) :
    CylCoeff P (fun z=>∑ i∈s,f i z) :=
  ⟨ContDiff.sum fun i hi=>(hf i hi).smooth,fun v y=>
    Finset.sum_congr rfl fun i hi=>(hf i hi).periodic v y⟩

lemma CylTest.mul_coeff {P:ℝ} {f g:E→ℝ} (hf:CylTest P f) (hg:CylCoeff P g) :
    CylTest P (fun z=>f z*g z) := hf.mul_smooth hg.smooth hg.periodic

lemma CylTest.coeff_mul {P:ℝ} {f g:E→ℝ} (hf:CylTest P f) (hg:CylCoeff P g) :
    CylTest P (fun z=>g z*f z) := by
  convert hf.mul_coeff hg using 1
  funext z;ring

lemma CylCoeff.direction {P:ℝ} {X:E→E} (hX:∀ i,CylCoeff P (fun z=>X z i))
    {f:E→ℝ} (hf:CylCoeff P f) :
    CylCoeff P (cylDirection X f) :=
  CylCoeff.sum univ fun i _=>(hX i).mul (hf.coordinateDerivative i)

lemma CylTest.direction {P:ℝ} {X:E→E} (hX:∀ i,CylCoeff P (fun z=>X z i))
    {f:E→ℝ} (hf:CylTest P f) :
    CylTest P (cylDirection X f) :=
  CylTest.sum univ fun i _=>(hf.coordinateDerivative i).coeff_mul (hX i)

lemma CylCoeff.div {P:ℝ} {μ:E→ℝ} (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    {X:E→E} (hX:∀ i,CylCoeff P (fun z=>X z i)) :
    CylCoeff P (cylDiv μ X) :=
  (CylCoeff.sum univ fun i _=>(hX i).coordinateDerivative i).add ((hμ.log hpos).direction hX)

lemma CylTest.div {P:ℝ} {μ:E→ℝ} (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    {X:E→E} (hX:∀ i,CylTest P (fun z=>X z i)) :
    CylTest P (cylDiv μ X) :=
  (CylTest.sum univ fun i _=>(hX i).coordinateDerivative i).add
    (CylTest.sum univ fun i _=>(hX i).mul_coeff ((hμ.log hpos).coordinateDerivative i))

lemma CylTest.divOp {P:ℝ} {μ:E→ℝ} (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    {J:MetricField} (hJ:∀ i j,CylCoeff P (fun z=>J z i j))
    {f:E→ℝ} (hf:CylTest P f) :
    CylTest P (cylDivergenceOperator μ J f) :=
  CylTest.div hμ hpos (fun i=>CylTest.sum univ fun j _=>(hf.coordinateDerivative j).coeff_mul (hJ i j))

lemma CylCoeff.halfDiv {P:ℝ} {μ:E→ℝ} (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    {X:E→E} (hX:∀ i,CylCoeff P (fun z=>X z i)) :
    CylCoeff P (cylHalfDiv μ X) :=
  (show CylCoeff P (fun _=>(1/2:ℝ)) from ⟨contDiff_const,fun _ _=>rfl⟩).mul (hμ.div hpos hX)

lemma CylTest.skew {P:ℝ} {μ:E→ℝ} (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    {X:E→E} (hX:∀ i,CylCoeff P (fun z=>X z i)) {f:E→ℝ} (hf:CylTest P f) :
    CylTest P (cylSkewDerivative μ X f) :=
  (hf.direction hX).add (hf.coeff_mul (hμ.halfDiv hpos hX))

def cylPair (P:ℝ) (μ f g:E→ℝ) : ℝ :=
  cylIntegral P (fun z=>μ z*f z*g z)

lemma cylPair_symm (P:ℝ) (μ f g:E→ℝ) :
    cylPair P μ f g=cylPair P μ g f := by
  unfold cylPair
  congr 1
  funext z;ring

/-- The literal skew derivative is skew for the actual density
weighted integral. -/
theorem cylSkewDerivative_pair {P:ℝ} (hP:0<P)
    {μ:E→ℝ} (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    {X:E→E} (hX:∀ i,CylCoeff P (fun z=>X z i)) {f g:E→ℝ}
    (hf:CylTest P f) (hg:CylTest P g) :
    cylPair P μ (cylSkewDerivative μ X f) g+
      cylPair P μ f (cylSkewDerivative μ X g)=0 := by
  let q:=cylHalfDiv μ X
  have hY (i:I) : CylTest P (fun z=>(f z • X z) i) :=
    hf.mul_coeff (hX i)
  have h:=cylWeighted_divergence_pair hP hμ hpos hY hg
  have hdiv (z:E):cylDiv μ (fun y=>f y • X y) z=
      f z*cylDiv μ X z+cylDirection X f z :=
    cylDiv_smul isOpen_univ (fun i=>(hX i).smooth.contDiffOn) hf.smooth.contDiffOn (mem_univ z)
  have hdir (z:E):cylDirection (fun y=>f y • X y) g z=f z*cylDirection X g z := by
    unfold cylDirection
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _=>by ring
  have he : (fun z=>μ z*cylDiv μ (fun y=>f y • X y) z*g z)=
      (fun z=>μ z*cylSkewDerivative μ X f z*g z+μ z*f z*q z*g z) := by
    funext z
    rw [hdiv]
    unfold cylSkewDerivative q cylHalfDiv
    ring
  have he' : (fun z=>μ z*cylDirection (fun y=>f y • X y) g z)=
      (fun z=>μ z*f z*cylDirection X g z) := by funext z; rw [hdir];ring
  have h1:CylTest P (fun z=>μ z*cylSkewDerivative μ X f z*g z) :=
    ((hf.skew hμ hpos hX).coeff_mul hμ).mul_coeff hg.coeff
  have h2:CylTest P (fun z=>μ z*f z*q z*g z) :=
    ((hf.coeff_mul hμ).mul_coeff (hμ.halfDiv hpos hX)).mul_coeff hg.coeff
  have h3:CylTest P (fun z=>μ z*f z*cylDirection X g z) :=
    (hf.coeff_mul hμ).mul_coeff (hg.direction hX).coeff
  rw [he,he',cylIntegral_add h1 h2] at h
  have h4 : (fun z=>μ z*f z*cylSkewDerivative μ X g z)=
      (fun z=>μ z*f z*q z*g z+μ z*f z*cylDirection X g z) := by
    funext z
    unfold cylSkewDerivative q
    ring
  unfold cylPair
  rw [h4,cylIntegral_add h2 h3]
  linarith

/-- Symmetry of the actual tangential divergence operator, with its
real principal form, follows from Green in both orders. -/
theorem cylDivergenceOperator_pair {P:ℝ} (hP:0<P)
    {μ:E→ℝ} (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    {J:MetricField} (hJ:∀ i j,CylCoeff P (fun z=>J z i j))
    (hs:∀ z,(J z).IsSymm) {f g:E→ℝ} (hf:CylTest P f) (hg:CylTest P g) :
    cylPair P μ (cylDivergenceOperator μ J f) g=
      cylPair P μ f (cylDivergenceOperator μ J g) := by
  have h1:=cylDivergenceOperator_green hP hμ hpos hJ hf hg
  have h2:=cylDivergenceOperator_green hP hμ hpos hJ hg hf
  have he : (fun z=>μ z*∑ i:I,∑ j:I,J z i j*D j f z*D i g z)=
      (fun z=>μ z*∑ i:I,∑ j:I,J z i j*D j g z*D i f z) := by
    funext z
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by
      rw [show J z j i=J z i j from congrFun (congrFun (hs z) i) j]
      ring
  rw [he] at h1
  rw [cylPair_symm P μ f (cylDivergenceOperator μ J g)]
  unfold cylPair
  linarith

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
