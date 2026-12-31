/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicIntegratedCarleman
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanConjugation

/-!
# Uniform regularized logarithmic conjugation for the finite system

The phase and its first three slope derivatives are the explicit
regularized exponential weight. The exact finite component
helical defect is absorbed only after summation.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

lemma cylPrincipalLie_radial_column_zero {X:E→E} {J:MetricField}
    (hX:∀ z,X z 1=1) (hJ:∀ z i,J z i 1=0) (z:E) (i:I) :
    cylPrincipalLie X J z i 1=0 := by
  have hJ' (j:I):(fun y=>J y j 1)=(fun _ :E=>(0:ℝ)):=funext fun y=>hJ y j
  have hX':(fun y=>X y 1)=(fun _ :E=>(1:ℝ)):=funext hX
  unfold cylPrincipalLie cylDirection
  simp [hJ',hX',hJ,D,Coordinate.partialAlong_const]

/-- The finite sum of the true signed helical errors is nonpositive
whenever the actual squared norm obeys the subsonic drift bound. -/
lemma cylTwistDefect_sum_nonpos {ι:Type*} [Fintype ι]
    {μ a:E→ℝ} {Q:MetricField} {K:E→E} {δ η:ℝ} {us:ι→E→ℝ} {z:E}
    (hμ:0≤μ z) (ha:0≤a z)
    (hT:(∑ i:ι,(cylDirection K (us i) z)^2)≤
      (1-δ/2)*(∑ i:ι,cylQuadratic Q (us i) z)+
        η*(∑ i:ι,((Real.exp(z 1)*D 0 (us i) z)^2+(a z)^2*(us i z)^2))) :
    ∑ i:ι,cylTwistDefect μ a Q K δ η (us i) z≤0 := by
  unfold cylTwistDefect
  rw [←Finset.mul_sum,←Finset.mul_sum]
  apply mul_nonpos_of_nonneg_of_nonpos hμ
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  exact sub_nonpos.mpr hT

/-- The exact logarithmic-phase specialization of the integrated
coercivity, with the genuine zero-mean and finite-system inputs.
The right side is the conjugation of the skew-square plus the
tangential divergence form, not a principal-symbol estimate. -/
theorem cylLogCarleman_system {ι:Type*} [Fintype ι]
    {P α β ε δ η C:ℝ} (hP:0<P) (hα:0≤α) (hβ:0<β) (hε:0<ε)
    (hδ:0<δ) (hη:0<η) (hηδ:η≤δ/8) (hη8:η≤1/8) (hC:0≤C)
    (hβP:4*β^2*P^2≤1/2)
    (μ:E→ℝ) (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    (hstat:∀ v:ℝ,∀ y:E4,μ (embed4 v y)=μ (embed4 0 y))
    (X:E→E) (hX:∀ i,CylCoeff P (fun z=>X z i)) (hx:∀ z,X z 1=1)
    (J Q:MetricField) (hJ:∀ i j,CylCoeff P (fun z=>J z i j))
    (hQ:∀ i j,CylCoeff P (fun z=>Q z i j)) (hs:∀ z,(J z).IsSymm)
    (hj:∀ z i,J z i 1=0)
    (K:E→E) (hK:∀ i,CylCoeff P (fun z=>K z i))
    (us:ι→CylTestFn P) (hmean:∀ u:ι,∀ y:E4,∫ v in (0:ℝ)..P,us u (embed4 v y)=0)
    (hbound:∀ u:ι,∀ z:E,us u z≠0 ∨ (∃ i:I,D i (us u) z≠0) →
      1≤subsonicLogSlope α β ε (z 1) ∧
      (2+2*C+η⁻¹)/η≤subsonicLogSlope α β ε (z 1) ∧
      |cylDivergenceOperator μ J (cylHalfDiv μ X) z|≤C ∧
      0≤cylQuadratic Q (us u) z ∧
      2*cylQuadratic J (us u) z-2*cylQuadratic (cylPrincipalLie X J) (us u) z≥
        2*((Real.exp(z 1)*D 0 (us u) z)^2+cylQuadratic Q (us u) z-(cylDirection K (us u) z)^2)-
          η*((Real.exp(z 1)*D 0 (us u) z)^2+cylQuadratic Q (us u) z))
    (hTwist:∀ z:E,(∑ i:ι,(cylDirection K (us i) z)^2)≤
      (1-δ/2)*(∑ i:ι,cylQuadratic Q (us i) z)+
        η*(∑ i:ι,((Real.exp(z 1)*D 0 (us i) z)^2+
          (subsonicLogSlope α β ε (z 1))^2*(us i z)^2))) :
    let a:=fun z:E=>subsonicLogSlope α β ε (z 1)
    let f:=fun z:E=>subsonicLogPhase α β ε (z 1)
    let w:=fun (i:ι) (z:E)=>Real.exp (-f z)*us i z
    let Dm:=cylSkewDerivative μ X
    min (δ/2) (1/2)*(∑ i:ι,cylIntegral P (fun z=>μ z*(
      a z*(Dm (us i) z)^2+a z*(Real.exp (z 1)*D 0 (us i) z)^2+
      a z*cylQuadratic Q (us i) z+(a z)^3*(us i z)^2)))≤
      ∑ i:ι,cylIntegral P (fun z=>μ z*(Real.exp (f z)*
        (Dm (Dm (w i)) z+cylDivergenceOperator μ J (w i) z))^2) := by
  intro a f w Dm
  let ha:=cylLogSlope_coeff (P:=P) (α:=α) (β:=β) hε.le
  have hap(z:E):0<a z:=(subsonicLogSlope_bounds (t:=z 1) hα hβ hε.le).1
  have ha1:(cylDirection X a)=(fun z=>subsonicLogSlope1 α β ε (z 1)) :=
    funext fun z=>cylRadialFunction_direction (hx z) (subsonicLogSlope_hasDerivAt α β ε (z 1) hε.le)
  have ha2:(cylDirection X (cylDirection X a))=(fun z=>subsonicLogSlope2 α β ε (z 1)) := by
    rw [ha1]
    exact funext fun z=>cylRadialFunction_direction (hx z) (subsonicLogSlope1_hasDerivAt α β ε (z 1) hε.le)
  have ha3:(cylDirection X (cylDirection X (cylDirection X a)))=
      (fun z=>subsonicLogSlope3 α β ε (z 1)) := by
    rw [ha2]
    exact funext fun z=>cylRadialFunction_direction (hx z) (subsonicLogSlope2_hasDerivAt α β ε (z 1) hε.le)
  have hflux(z:E):cylFlux J a z=0:=cylRadialFunction_flux (hj z)
    (subsonicLogSlope_hasDerivAt α β ε (z 1) hε.le)
  have hflux1(z:E):cylFlux J (cylDirection X a) z=0:=by
    rw [ha1]
    exact cylRadialFunction_flux (hj z) (subsonicLogSlope1_hasDerivAt α β ε (z 1) hε.le)
  have hfluxL(z:E):cylFlux (cylPrincipalLie X J) a z=0 :=
    cylRadialFunction_flux (cylPrincipalLie_radial_column_zero hx hj z)
      (subsonicLogSlope_hasDerivAt α β ε (z 1) hε.le)
  have hstat' (v:ℝ) (y:E4):
      μ (embed4 v y)*a (embed4 v y)*Real.exp((embed4 v y) 1)^2=
        μ (embed4 0 y)*a (embed4 0 y)*Real.exp((embed4 0 y) 1)^2 := by
    rw [hstat]
    rfl
  have h:=cylCarleman_coercive_system hP μ hμ hpos X hX J Q hJ hQ hs K hK a ha hap
    hflux hflux1 hfluxL hδ hη hηδ hη8 hC hβP hstat' us hmean
    (fun i z hz=>by
      obtain ⟨h1,h2,h3,h4,h5⟩:=hbound i z hz
      obtain ⟨_,ha1p,ha1le,_,ha3le,_,hdef⟩:=
        subsonicLogSlope_bounds (t:=z 1) hα hβ hε.le
      rw [ha1,ha3]
      exact ⟨h1,h2,ha1p,ha1le,ha3le,h3,hdef,h4,h5⟩)
    (fun z=>cylTwistDefect_sum_nonpos (hpos z).le (hap z).le (hTwist z))
  refine h.trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  unfold cylWeightedPair cylPair
  congr 1
  funext z
  have hc:=cylLogCarleman_conjugation (α:=α) (β:=β) hε μ hμ hpos X hX hx J hJ hs hj (us i)
  dsimp only at hc
  have hc':=(congrArg (fun u:CylTestFn P=>u z) hc)
  -- The product of the two exponential conjugating factors is one.
  change _ = μ z*(Real.exp (f z)*(Dm (Dm (w i)) z+cylDivergenceOperator μ J (w i) z))^2
  have hExp:Real.exp (f z)*Real.exp ((-1)*f z)=1 := by rw [←Real.exp_add];simp
  -- Use the pointwise conjugation equality on the actual compact test.
  change (Dm (Dm (fun y=>Real.exp ((-1)*f y)*us i y)) z+
      cylDivergenceOperator μ J (fun y=>Real.exp ((-1)*f y)*us i y) z)=_ at hc'
  simp only [neg_one_mul] at hc'
  dsimp only [w]
  rw [hc']
  rw [←mul_assoc,←Real.exp_add]
  simp

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
