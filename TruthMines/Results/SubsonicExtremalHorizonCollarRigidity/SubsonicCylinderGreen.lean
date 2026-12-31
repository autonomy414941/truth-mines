/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCylinderIntegration
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicDivergenceCommutator

/-!
# Weighted Green identities on a true periodic cylinder

The measure is the product cylinder measure. The density correction
in a divergence is exactly the derivative of the density itself;
all boundary terms cancel on actual compact spatial tests. The two
formal adjoint identities therefore hold at the level of finite real
integrals and require no unbounded-operator adjoint domain.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

lemma CylCoeff.mul {P:ℝ} {f g:E→ℝ} (hf:CylCoeff P f) (hg:CylCoeff P g) :
    CylCoeff P (fun z=>f z*g z) :=
  ⟨hf.smooth.mul hg.smooth,fun v y=>by rw [hf.periodic,hg.periodic]⟩

lemma CylCoeff.add {P:ℝ} {f g:E→ℝ} (hf:CylCoeff P f) (hg:CylCoeff P g) :
    CylCoeff P (fun z=>f z+g z) :=
  ⟨hf.smooth.add hg.smooth,fun v y=>by rw [hf.periodic,hg.periodic]⟩

lemma CylTest.add {P:ℝ} {f g:E→ℝ} (hf:CylTest P f) (hg:CylTest P g) :
    CylTest P (fun z=>f z+g z) := by
  obtain ⟨K,hK,hKz⟩:=hf.compactSpatial
  obtain ⟨L,hL,hLz⟩:=hg.compactSpatial
  refine ⟨hf.smooth.add hg.smooth,fun v y=>by rw [hf.periodic,hg.periodic],
    ⟨K∪L,hK.union hL,?_⟩⟩
  intro z hz
  rw [hKz _ (fun hk=>hz (Or.inl hk)),hLz _ (fun hl=>hz (Or.inr hl)),add_zero]

lemma CylTest.const_mul {P:ℝ} {f:E→ℝ} (hf:CylTest P f) (a:ℝ) :
    CylTest P (fun z=>a*f z) := by
  obtain ⟨K,hK,hKz⟩:=hf.compactSpatial
  exact ⟨contDiff_const.mul hf.smooth,fun v y=>by rw [hf.periodic],
    ⟨K,hK,fun z hz=>by rw [hKz _ hz,mul_zero]⟩⟩

lemma CylTest.zero (P:ℝ) : CylTest P (fun _=>0) :=
  ⟨contDiff_const,fun _ _=>rfl,⟨∅,isCompact_empty,fun _ _=>rfl⟩⟩

lemma CylTest.sum {P:ℝ} {ι:Type*} (s:Finset ι) {f:ι→E→ℝ}
    (hf:∀ i∈s,CylTest P (f i)) : CylTest P (fun z=>∑ i∈s,f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using CylTest.zero P
  | @insert a s ha ih=>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self _ _)).add (ih fun i hi=>hf i (mem_insert_of_mem hi))

lemma cylIntegral_add {P:ℝ} {f g:E→ℝ}
    (hf:CylTest P f) (hg:CylTest P g) :
    cylIntegral P (fun z=>f z+g z)=cylIntegral P f+cylIntegral P g :=
  integral_add hf.integrable hg.integrable

lemma cylIntegral_sum {P:ℝ} {ι:Type*} (s:Finset ι) {f:ι→E→ℝ}
    (hf:∀ i∈s,CylTest P (f i)) :
    cylIntegral P (fun z=>∑ i∈s,f i z)=∑ i∈s,cylIntegral P (f i) := by
  unfold cylIntegral
  exact integral_finset_sum s (fun i hi=>(hf i hi).integrable)

lemma cylIntegral_const_mul (P:ℝ) (a:ℝ) (f:E→ℝ) :
    cylIntegral P (fun z=>a*f z)=a*cylIntegral P f := by
  unfold cylIntegral
  rw [integral_const_mul]

lemma cylIntegral_D_mul_pair {P:ℝ} (hP:0<P) {f g:E→ℝ}
    (hf:CylTest P f) (hg:CylTest P g) (i:I) :
    cylIntegral P (fun z=>D i f z*g z) + cylIntegral P (fun z=>f z*D i g z)=0 := by
  have h: (fun z=>D i (fun y=>f y*g y) z)=
      (fun z=>D i f z*g z+f z*D i g z) := by
    funext z
    exact Coordinate.partialAlong_mul e
      (hf.smooth.differentiable (by simp)).differentiableAt
      (hg.smooth.differentiable (by simp)).differentiableAt i
  have he:=cylIntegral_D_zero hP (hf.mul_smooth hg.smooth hg.periodic) i
  change cylIntegral P (fun z=>D i (fun y=>f y*g y) z)=0 at he
  rw [h,cylIntegral_add ((hf.coordinateDerivative i).mul_smooth hg.smooth hg.periodic)
    (hf.mul_smooth (hg.coordinateDerivative i).smooth (hg.coordinateDerivative i).periodic)] at he
  exact he

/-- Actual weighted divergence paired against a compact periodic test. -/
theorem cylWeighted_divergence_pair {P:ℝ} (hP:0<P)
    {μ:E→ℝ} (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    {Y:E→E} (hY:∀ i,CylTest P (fun z=>Y z i))
    {u:E→ℝ} (hu:CylTest P u) :
    cylIntegral P (fun z=>μ z*cylDiv μ Y z*u z) +
      cylIntegral P (fun z=>μ z*cylDirection Y u z)=0 := by
  have hw (i:I) : CylTest P (fun z=>μ z*Y z i) := by
    convert (hY i).mul_smooth hμ.smooth hμ.periodic using 1
    funext z
    ring
  have he : (fun z=>μ z*cylDiv μ Y z*u z)=
      (fun z=>∑ i:I,D i (fun y=>μ y*Y y i) z*u z) := by
    funext z
    rw [cylDiv_eq isOpen_univ hμ.smooth.contDiffOn (fun _ _=>hpos _)
      (fun i=>(hY i).smooth.contDiffOn) (mem_univ z)]
    rw [←mul_assoc,mul_inv_cancel₀ (hpos z).ne',one_mul,Finset.sum_mul]
  have he' : (fun z=>μ z*cylDirection Y u z)=
      (fun z=>∑ i:I,(μ z*Y z i)*D i u z) := by
    funext z
    unfold cylDirection
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _=>by ring
  rw [he,he',cylIntegral_sum univ (fun i _=>(hw i).coordinateDerivative i |>.mul_smooth hu.smooth hu.periodic),
    cylIntegral_sum univ (fun i _=>(hw i).mul_smooth (hu.coordinateDerivative i).smooth (hu.coordinateDerivative i).periodic)]
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _=>cylIntegral_D_mul_pair hP (hw i) hu i

/-- The corrected divergence-form second-order operator has its
literal Green identity, including the true mixed principal matrix. -/
theorem cylDivergenceOperator_green {P:ℝ} (hP:0<P)
    {μ:E→ℝ} (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    {J:MetricField} (hJ:∀ i j,CylCoeff P (fun z=>J z i j))
    {u v:E→ℝ} (hu:CylTest P u) (hv:CylTest P v) :
    cylIntegral P (fun z=>μ z*cylDivergenceOperator μ J u z*v z)+
      cylIntegral P (fun z=>μ z*∑ i:I,∑ j:I,J z i j*D j u z*D i v z)=0 := by
  have hY (i:I) : CylTest P (fun z=>cylFlux J u z i) := by
    unfold cylFlux
    apply CylTest.sum univ
    intro j _
    convert (hu.coordinateDerivative j).mul_smooth (hJ i j).smooth (hJ i j).periodic using 1
    funext z
    ring
  have h:=cylWeighted_divergence_pair hP hμ hpos hY hv
  have he : (fun z=>μ z*cylDirection (cylFlux J u) v z)=
      (fun z=>μ z*∑ i:I,∑ j:I,J z i j*D j u z*D i v z) := by
    funext z
    unfold cylDirection cylFlux
    simp_rw [Finset.sum_mul]
  rw [he] at h
  exact h

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
