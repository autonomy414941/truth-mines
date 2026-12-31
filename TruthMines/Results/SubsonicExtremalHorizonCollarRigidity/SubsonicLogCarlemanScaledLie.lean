/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCompactCoefficientTube
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanConjugation

/-!
# Literal scaled Lie principal and divergence

The diagonal coefficient change is not a coordinate change to a
commuting basis. Its structural bracket is retained in the Lie
principal. The affine, nonsingular coefficient fields carry that
formula and their genuine generator jets through radius zero.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

def cylScaleVector (X:E→E) (z:E) : E :=
  fun i=>NormalChart4.logBasisScale z i*X z i

def cylScaleMatrix (J:MetricField) (z:E) : Matrix I I ℝ :=
  fun i j=>NormalChart4.logBasisScale z i*J z i j*NormalChart4.logBasisScale z j

def cylScaledPartial (i:I) (f:E→ℝ) (z:E) : ℝ :=
  NormalChart4.logBasisScale z i*D i f z

def cylStructure (k i:I) : ℝ := if k=1 ∧ i=0 then 1 else 0

lemma cylScale_smooth (i:I) : ContDiff ℝ ∞ (fun z:E=>NormalChart4.logBasisScale z i) := by
  by_cases hi:i=0
  · simp only [NormalChart4.logBasisScale,hi,ite_true]
    exact (ContinuousLinearMap.proj (1:I) : E→L[ℝ]ℝ).contDiff.exp
  · simp [NormalChart4.logBasisScale,hi]

lemma cylScale_D (z:E) (k i:I) :
    D k (fun y=>NormalChart4.logBasisScale y i) z=
      cylStructure k i*NormalChart4.logBasisScale z i := by
  by_cases hi:i=0
  · subst i
    simp only [NormalChart4.logBasisScale,ite_true,cylStructure,and_true]
    rw [cylRadialFunction_D (Real.hasDerivAt_exp (z 1))]
    by_cases h:k=1 <;> simp [h]
  · simp [NormalChart4.logBasisScale,hi,cylStructure,D,Coordinate.partialAlong_const]

lemma cylScaledPartial_basis (i:I) (f:E→ℝ) (z:E) :
    cylDirection (fun y=>NormalChart4.logBasisScale y i • e i) f z=
      cylScaledPartial i f z := by
  unfold cylDirection cylScaledPartial
  simp only [Pi.smul_apply,smul_eq_mul,e,Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj,Ne.symm hj]
  · simp

def cylScaledLie (X:E→E) (J:MetricField) (z:E) : Matrix I I ℝ :=
  fun i j=>
    (∑ k:I,X z k*(cylScaledPartial k (fun y=>J y i j) z+
      (cylStructure k i+cylStructure k j)*J z i j)) -
      ∑ k:I,((cylScaledPartial k (fun y=>X y i) z+
          cylStructure k i*X z i)*J z k j+
        J z i k*(cylScaledPartial k (fun y=>X y j) z+
          cylStructure k j*X z j))

/-- The exact Lie derivative in the scaled frame, including the
nonzero radial-generator structural coefficient. -/
theorem cylScaledLie_eq {U:Set E} (ho:IsOpen U)
    {X:E→E} {J:MetricField}
    (hX:∀ i,ContDiffOn ℝ ∞ (fun y=>X y i) U)
    (hJ:∀ i j,ContDiffOn ℝ ∞ (fun y=>J y i j) U)
    {z:E} (hz:z∈U) :
    cylPrincipalLie (cylScaleVector X) (cylScaleMatrix J) z =
      cylScaleMatrix (cylScaledLie X J) z := by
  let s:=NormalChart4.logBasisScale
  have hs (i:I):DifferentiableAt ℝ (fun y=>s y i) z:=
    ((cylScale_smooth i).differentiable (by simp)).differentiableAt
  have hd (k i j:I):D k (fun y=>cylScaleMatrix J y i j) z=
      s z i*s z j*(D k (fun y=>J y i j) z+(cylStructure k i+cylStructure k j)*J z i j) := by
    unfold cylScaleMatrix
    change D k (fun y=>s y i*J y i j*s y j) z=_
    have hf:=((hJ i j).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    unfold D
    rw [Coordinate.partialAlong_mul e ((hs i).mul hf) (hs j),
      Coordinate.partialAlong_mul e (hs i) hf]
    change (D k (fun y=>s y i) z*J z i j+s z i*D k (fun y=>J y i j) z)*s z j+
      s z i*J z i j*D k (fun y=>s y j) z=_
    rw [cylScale_D,cylScale_D]
    ring
  have hx (k i:I):D k (fun y=>cylScaleVector X y i) z=
      s z i*(D k (fun y=>X y i) z+cylStructure k i*X z i) := by
    change D k (fun y=>s y i*X y i) z=_
    unfold D
    rw [Coordinate.partialAlong_mul e (hs i)
      (((hX i).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp))]
    change D k (fun y=>s y i) z*X z i+s z i*D k (fun y=>X y i) z=_
    rw [cylScale_D]
    ring
  have hc (k i:I):s z k*cylStructure k i=cylStructure k i := by
    by_cases h:k=1 ∧ i=0
    · obtain ⟨rfl,rfl⟩:=h
      simp [s,NormalChart4.logBasisScale,cylStructure,show (1:I)≠0 by decide]
    · simp [cylStructure,h]
  ext i j
  unfold cylPrincipalLie cylDirection
  simp_rw [hd,hx]
  simp only [cylScaleVector,cylScaleMatrix,cylScaledLie,cylScaledPartial,mul_sub,
    sub_mul,Finset.sum_mul,Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl (fun k _=>by
    have hki:=hc k i
    have hkj:=hc k j
    change NormalChart4.logBasisScale z k*cylStructure k i=cylStructure k i at hki
    change NormalChart4.logBasisScale z k*cylStructure k j=cylStructure k j at hkj
    -- The only nontrivial structure coefficient has k=1.
    by_cases hk:k=1
    · subst k
      simp only [NormalChart4.logBasisScale,show (1:I)≠0 by decide,ite_false,one_mul,mul_one] at *
      ring
    · simp [cylStructure,hk]
      ring)

namespace NormalChart4

variable {S:HorizonShell4} (c:NormalChart4 S)

def regularScaledLie (Γ:E4→ℝ) (X:E→E) (J:MetricField) (z:E) : Matrix I I ℝ :=
  fun i j=>
    (∑ k:I,X z k*(c.regularScaledDerivative Γ k (fun y=>J y i j) z+
      (cylStructure k i+cylStructure k j)*J z i j)) -
      ∑ k:I,((c.regularScaledDerivative Γ k (fun y=>X y i) z+
          cylStructure k i*X z i)*J z k j+
        J z i k*(c.regularScaledDerivative Γ k (fun y=>X y j) z+
          cylStructure k j*X z j))

theorem regularScaledLie_flat {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {X:E→E} {J:MetricField}
    (hX:∀ i,AllGeneratorFlat (radialCylinder U R) (fun y=>X y i))
    (hJ:∀ i j,AllGeneratorFlat (radialCylinder U R) (fun y=>J y i j)) (i j:I) :
    AllGeneratorFlat (radialCylinder U R) (fun z=>c.regularScaledLie Γ X J z i j) := by
  have ho:=radialCylinder_open hU R
  unfold regularScaledLie
  apply AllGeneratorFlat.sub ho
  · apply AllGeneratorFlat.sum ho univ
    intro a _
    exact (hX a).mul ho ((c.regularScaledDerivative_flat hg hU hsub (hJ i j) a).add ho
      ((AllGeneratorFlat.const ho _).mul ho (hJ i j)))
  · apply AllGeneratorFlat.sum ho univ
    intro a _
    exact (((c.regularScaledDerivative_flat hg hU hsub (hX i) a).add ho
      ((AllGeneratorFlat.const ho _).mul ho (hX i))).mul ho (hJ a j)).add ho
        ((hJ i a).mul ho ((c.regularScaledDerivative_flat hg hU hsub (hX j) a).add ho
          ((AllGeneratorFlat.const ho _).mul ho (hX j))))

/-- The literal scaled Lie principal on the logarithmic cylinder
is obtained from the smooth affine coefficients. -/
theorem regularScaledLie_log_comp {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1)
    {X:E→E} {J:MetricField}
    (hX:∀ i,AllGeneratorFlat (radialCylinder U R) (fun y=>X y i))
    (hJ:∀ i j,AllGeneratorFlat (radialCylinder U R) (fun y=>J y i j))
    {z:E} (hz:z∈c.chartLogDomain Γ U R) :
    cylScaledLie (X∘c.chartAffineFromLog Γ sgn) (J∘c.chartAffineFromLog Γ sgn) z=
      c.regularScaledLie Γ X J (c.chartAffineFromLog Γ sgn z) := by
  have hder {f:E→ℝ} (hf:AllGeneratorFlat (radialCylinder U R) f) (i:I) :
      cylScaledPartial i (f∘c.chartAffineFromLog Γ sgn) z=
      c.regularScaledDerivative Γ i f (c.chartAffineFromLog Γ sgn z) := by
    rw [←cylScaledPartial_basis]
    exact c.regularScaledDerivative_log_comp hg hR hU hsub htrans hs hf hz i
  ext i j
  unfold cylScaledLie regularScaledLie
  simp only [Function.comp_apply]
  have hJ' (a:I):
      cylScaledPartial a (fun y=>J (c.chartAffineFromLog Γ sgn y) i j) z=
        c.regularScaledDerivative Γ a (fun y=>J y i j) (c.chartAffineFromLog Γ sgn z):=
    hder (hJ i j) a
  have hX' (a b:I):
      cylScaledPartial a (fun y=>X (c.chartAffineFromLog Γ sgn y) b) z=
        c.regularScaledDerivative Γ a (fun y=>X y b) (c.chartAffineFromLog Γ sgn z):=
    hder (hX b) a
  simp_rw [hJ',hX']

end NormalChart4

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
