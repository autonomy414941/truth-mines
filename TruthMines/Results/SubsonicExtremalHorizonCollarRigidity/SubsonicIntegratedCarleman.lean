/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCarlemanDensity

/-!
# Coercivity on actual compact tests of the generator cylinder

The integrated shifted-square lower bound is converted to an integral
of its literal pointwise density. Combining the quantitative
pointwise comparison with the exact zero-mean inequality controls
the true weighted energy, uniformly in the regularized logarithmic
weight.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def shiftedWeightDensity (μ a a1 a3 d u q qlie pot:E→ℝ) (z:E) : ℝ :=
  μ z*(4*a1 z*(d z)^2+2*a z*(d z)^2+2*d z*(a1 z*u z)-
    a3 z*(u z)^2+4*(a z)^2*a1 z*(u z)^2-
    2*a z*qlie z-2*a z*pot z*(u z)^2+2*a z*q z-
    2*(a z)^3*(u z)^2-(a z)^2*(u z)^2)

/-- The ten terms of the integrated shifted-square identity are
integrable on the same test domain. -/
lemma shiftedWeightDensity_integral {P:ℝ}
    {μ a a1 a3 d u q qlie pot:E→ℝ}
    (hμ:CylCoeff P μ) (ha:CylCoeff P a) (ha1:CylCoeff P a1)
    (ha3:CylCoeff P a3) (hp:CylCoeff P pot)
    (hd:CylTest P d) (hu:CylTest P u) (hq:CylTest P q) (hql:CylTest P qlie) :
    cylIntegral P (shiftedWeightDensity μ a a1 a3 d u q qlie pot)=
      4*cylMass P μ a1 d+2*cylMass P μ a d+
      2*cylPair P μ d (fun z=>a1 z*u z)-
      cylMass P μ a3 u+
      4*cylMass P μ (fun z=>a z^2*a1 z) u-
      2*cylIntegral P (fun z=>μ z*a z*qlie z)-
      2*cylMass P μ (fun z=>a z*pot z) u+
      2*cylIntegral P (fun z=>μ z*a z*q z)-
      2*cylMass P μ (fun z=>a z^3) u-
      cylMass P μ (fun z=>a z^2) u := by
  let F:Fin 10→E→ℝ:= ![
    fun z=>4*(μ z*a1 z*(d z)^2),
    fun z=>2*(μ z*a z*(d z)^2),
    fun z=>2*(μ z*d z*(a1 z*u z)),
    fun z=> -1*(μ z*a3 z*(u z)^2),
    fun z=>4*(μ z*(a z^2*a1 z)*(u z)^2),
    fun z=> -2*(μ z*a z*qlie z),
    fun z=> -2*(μ z*(a z*pot z)*(u z)^2),
    fun z=>2*(μ z*a z*q z),
    fun z=> -2*(μ z*a z^3*(u z)^2),
    fun z=> -1*(μ z*a z^2*(u z)^2)]
  have hF(i:Fin 10):CylTest P (F i) := by
    fin_cases i
    · exact (hd.square.coeff_mul (hμ.mul ha1)).const_mul 4
    · exact (hd.square.coeff_mul (hμ.mul ha)).const_mul 2
    · exact ((hd.coeff_mul hμ).mul_coeff (ha1.mul hu.coeff)).const_mul 2
    · exact (hu.square.coeff_mul (hμ.mul ha3)).const_mul (-1)
    · exact (hu.square.coeff_mul (hμ.mul ((ha.pow_nat 2).mul ha1))).const_mul 4
    · exact (hql.coeff_mul (hμ.mul ha)).const_mul (-2)
    · exact (hu.square.coeff_mul (hμ.mul (ha.mul hp))).const_mul (-2)
    · exact (hq.coeff_mul (hμ.mul ha)).const_mul 2
    · exact (hu.square.coeff_mul (hμ.mul (ha.pow_nat 3))).const_mul (-2)
    · exact (hu.square.coeff_mul (hμ.mul (ha.pow_nat 2))).const_mul (-1)
  have he:shiftedWeightDensity μ a a1 a3 d u q qlie pot=(fun z=>∑ i:Fin 10,F i z) := by
    funext z
    simp only [F,shiftedWeightDensity,Fin.sum_univ_succ,Finset.sum_empty,
      Matrix.cons_val_zero,Matrix.cons_val_succ]
    ring
  rw [he,cylIntegral_sum univ (fun i _=>hF i)]
  simp only [F,Fin.sum_univ_succ,Finset.sum_empty,Matrix.cons_val_zero,
    Matrix.cons_val_succ,cylIntegral_const_mul,cylMass,cylPair]
  ring

/-- The lower estimate as a single integral of the actual
differential expression. -/
theorem cylCarleman_density_lower {P:ℝ} (hP:0<P)
    (μ:E→ℝ) (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    (X:E→E) (hX:∀ i,CylCoeff P (fun z=>X z i))
    (J:MetricField) (hJ:∀ i j,CylCoeff P (fun z=>J z i j)) (hs:∀ z,(J z).IsSymm)
    (a:E→ℝ) (ha:CylCoeff P a)
    (hflux:∀ z,cylFlux J a z=0)
    (hflux1:∀ z,cylFlux J (cylDirection X a) z=0)
    (hfluxL:∀ z,cylFlux (cylPrincipalLie X J) a z=0)
    (u:CylTestFn P) :
    let B:=cylWeightedPair μ hμ
    let Dm:=cylSkewEnd μ hμ hpos X hX
    let H:=cylDivergenceEnd μ hμ hpos J hJ
    let a1:=cylDirection X a
    let a3:=cylDirection X (cylDirection X a1)
    let A0:=cylMultiplicationEnd a ha
    let A1:=cylMultiplicationEnd a1 (ha.direction hX)
    let S:=Dm^2+H+A0^2
    let T:= -2*A0*Dm-A1
    cylIntegral P (shiftedWeightDensity μ a a1 a3 (Dm u) u
      (cylQuadratic J u) (cylQuadratic (cylPrincipalLie X J) u)
      (cylDivergenceOperator μ J (cylHalfDiv μ X))) ≤ B ((S+T) u) ((S+T) u) := by
  intro B Dm H a1 a3 A0 A1 S T
  have hu:=cylTestFn_property u
  have hq:=hμ.halfDiv hpos hX
  have hp:CylCoeff P (cylDivergenceOperator μ J (cylHalfDiv μ X)) :=
    hμ.div hpos (fun i=>CylCoeff.sum univ fun j _=>(hJ i j).mul (hq.coordinateDerivative j))
  rw [shiftedWeightDensity_integral hμ ha (ha.direction hX)
    (((ha.direction hX).direction hX).direction hX) hp
    (cylTestFn_property (Dm u)) hu (hu.quadratic hJ)
    (hu.quadratic (CylCoeff.principalLie hX hJ))]
  exact cylCarleman_shifted_lower hP μ hμ hpos X hX J hJ hs a ha hflux hflux1 hfluxL u

lemma shiftedWeightDensity_test {P:ℝ}
    {μ a a1 a3 d u q qlie pot:E→ℝ}
    (hμ:CylCoeff P μ) (ha:CylCoeff P a) (ha1:CylCoeff P a1)
    (ha3:CylCoeff P a3) (hp:CylCoeff P pot)
    (hd:CylTest P d) (hu:CylTest P u) (hq:CylTest P q) (hql:CylTest P qlie) :
    CylTest P (shiftedWeightDensity μ a a1 a3 d u q qlie pot) := by
  have h1: CylTest P (fun z=>4*a1 z*(d z)^2) := by
    simpa only [mul_assoc] using (hd.square.coeff_mul ha1).const_mul 4
  have h2: CylTest P (fun z=>2*a z*(d z)^2) := by
    simpa only [mul_assoc] using (hd.square.coeff_mul ha).const_mul 2
  have h3: CylTest P (fun z=>2*d z*(a1 z*u z)) := by
    simpa only [mul_assoc] using (hd.mul_coeff (ha1.mul hu.coeff)).const_mul 2
  have h4:=hu.square.coeff_mul ha3
  have h5:CylTest P (fun z=>4*a z^2*a1 z*u z^2) := by
    simpa only [mul_assoc] using (hu.square.coeff_mul ((ha.pow_nat 2).mul ha1)).const_mul 4
  have h6:CylTest P (fun z=>2*a z*qlie z) := by
    simpa only [mul_assoc] using (hql.coeff_mul ha).const_mul 2
  have h7:CylTest P (fun z=>2*a z*pot z*u z^2) := by
    simpa only [mul_assoc] using (hu.square.coeff_mul (ha.mul hp)).const_mul 2
  have h8:CylTest P (fun z=>2*a z*q z) := by
    simpa only [mul_assoc] using (hq.coeff_mul ha).const_mul 2
  have h9:CylTest P (fun z=>2*a z^3*u z^2) := by
    simpa only [mul_assoc] using (hu.square.coeff_mul (ha.pow_nat 3)).const_mul 2
  have h10:=hu.square.coeff_mul (ha.pow_nat 2)
  exact (((((((((h1.add h2).add h3).sub h4).add h5).sub h6).sub h7).add h8).sub h9).sub h10).coeff_mul hμ

/-- The exact signed defect of the drift-square bound. It is
linear under summation of componentwise quadratic densities. -/
def cylTwistDefect (μ a:E→ℝ) (Q:MetricField) (K:E→E) (δ η:ℝ) (u:E→ℝ) (z:E) : ℝ :=
  μ z*(2*a z*((cylDirection K u z)^2-
    ((1-δ/2)*cylQuadratic Q u z+η*((Real.exp (z 1)*D 0 u z)^2+(a z)^2*(u z)^2))))

lemma cylTwistDefect_test {P δ η:ℝ} {μ a:E→ℝ} {Q:MetricField} {K:E→E} {u:E→ℝ}
    (hμ:CylCoeff P μ) (ha:CylCoeff P a) (hQ:∀ i j,CylCoeff P (fun z=>Q z i j))
    (hK:∀ i,CylCoeff P (fun z=>K z i)) (hu:CylTest P u) :
    CylTest P (cylTwistDefect μ a Q K δ η u) := by
  have hx:CylCoeff P (fun z:E=>Real.exp (z 1)) :=
    ⟨(ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff.exp,fun _ _=>rfl⟩
  have hK2:=(hu.direction hK).square
  have hQ2:=(hu.quadratic hQ).const_mul (1-δ/2)
  have hV2:=((hu.coordinateDerivative 0).coeff_mul hx).square
  have hU2:=hu.square.coeff_mul (ha.pow_nat 2)
  have hT:=((hK2.sub (hQ2.add ((hV2.add hU2).const_mul η))).coeff_mul
    ((show CylCoeff P (fun _ :E=>(2:ℝ)) from ⟨contDiff_const,fun _ _=>rfl⟩).mul ha)).coeff_mul hμ
  exact hT

/-- The actual local wave coercivity with subsonic angular control.

Only points where the test or its first derivatives are nonzero need
to satisfy the quantitative tube bounds. The tangential Lie form
is the full coefficient commutator. The factor exp(t) is the actual scaled generator. The
zero-mean Poincaré estimate uses a stationary measure and slope.
A signed helical defect remains explicit so mixed tensor
components may be summed before absorption. -/
theorem cylCarleman_coercive_defect {P:ℝ} (hP:0<P)
    (μ:E→ℝ) (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    (X:E→E) (hX:∀ i,CylCoeff P (fun z=>X z i))
    (J Q:MetricField) (hJ:∀ i j,CylCoeff P (fun z=>J z i j))
    (hQ:∀ i j,CylCoeff P (fun z=>Q z i j)) (hs:∀ z,(J z).IsSymm)
    (K:E→E) (hK:∀ i,CylCoeff P (fun z=>K z i))
    (a:E→ℝ) (ha:CylCoeff P a) (hap:∀ z,0<a z)
    (hflux:∀ z,cylFlux J a z=0)
    (hflux1:∀ z,cylFlux J (cylDirection X a) z=0)
    (hfluxL:∀ z,cylFlux (cylPrincipalLie X J) a z=0)
    {δ η C β:ℝ} (hδ:0<δ) (hη:0<η) (hηδ:η≤δ/8) (hη8:η≤1/8)
    (hC:0≤C) (hβ:4*β^2*P^2≤1/2)
    (hstat:∀ v:ℝ,∀ y:E4,
      μ (embed4 v y)*a (embed4 v y)*Real.exp((embed4 v y) 1)^2=
      μ (embed4 0 y)*a (embed4 0 y)*Real.exp((embed4 0 y) 1)^2)
    (u:CylTestFn P) (hmean:∀ y:E4,∫ v in (0:ℝ)..P,u (embed4 v y)=0)
    (hbound:∀ z:E,u z≠0 ∨ (∃ i:I,D i u z≠0) →
      1≤a z ∧ (2+2*C+η⁻¹)/η≤a z ∧
      0≤cylDirection X a z ∧ cylDirection X a z≤a z ∧
      |cylDirection X (cylDirection X (cylDirection X a)) z|≤a z ∧
      |cylDivergenceOperator μ J (cylHalfDiv μ X) z|≤C ∧
      a z-cylDirection X a z≤β*Real.exp(z 1) ∧
      0≤cylQuadratic Q u z ∧
      2*cylQuadratic J u z-2*cylQuadratic (cylPrincipalLie X J) u z≥
        2*((Real.exp(z 1)*D 0 u z)^2+cylQuadratic Q u z-(cylDirection K u z)^2)-
          η*((Real.exp(z 1)*D 0 u z)^2+cylQuadratic Q u z)) :
    let B:=cylWeightedPair μ hμ
    let Dm:=cylSkewEnd μ hμ hpos X hX
    let H:=cylDivergenceEnd μ hμ hpos J hJ
    let a1:=cylDirection X a
    let A0:=cylMultiplicationEnd a ha
    let A1:=cylMultiplicationEnd a1 (ha.direction hX)
    let S:=Dm^2+H+A0^2
    let T:= -2*A0*Dm-A1
    min (δ/2) (1/2) * cylIntegral P (fun z=>μ z*(
      a z*(Dm u z)^2+a z*(Real.exp(z 1)*D 0 u z)^2+
      a z*cylQuadratic Q u z+(a z)^3*(u z)^2)) ≤
      B ((S+T) u) ((S+T) u)+
        cylIntegral P (cylTwistDefect μ a Q K δ η u) := by
  intro B Dm H a1 A0 A1 S T
  let a3:=cylDirection X (cylDirection X a1)
  let pot:=cylDivergenceOperator μ J (cylHalfDiv μ X)
  let x:E→ℝ:=fun z=>Real.exp(z 1)
  let V:E→ℝ:=fun z=>x z*D 0 u z
  let G:=cylQuadratic Q u
  let W:=shiftedWeightDensity μ a a1 a3 (Dm u) u
    (cylQuadratic J u) (cylQuadratic (cylPrincipalLie X J) u) pot
  let M:E→ℝ:=fun z=>μ z*(a z*(Dm u z)^2+a z*(V z)^2+a z*G z+a z^3*(u z)^2)
  let F:E→ℝ:=fun z=>μ z*a z*(x z)^2*(u z)^2
  let T0:E→ℝ:=fun z=>μ z*a z*(V z)^2
  let c:=min (δ/2) (1/2)
  have hu:=cylTestFn_property u
  have hd:=cylTestFn_property (Dm u)
  have hx:CylCoeff P x:=⟨(ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff.exp,
    fun v y=>by rfl⟩
  have hV:CylTest P V:=(hu.coordinateDerivative 0).coeff_mul hx
  have hG:CylTest P G:=hu.quadratic hQ
  have hq:=hμ.halfDiv hpos hX
  have hp:CylCoeff P pot:=
    hμ.div hpos (fun i=>CylCoeff.sum univ fun j _=>(hJ i j).mul (hq.coordinateDerivative j))
  have hW:CylTest P W:=shiftedWeightDensity_test hμ ha (ha.direction hX)
    (((ha.direction hX).direction hX).direction hX) hp hd hu (hu.quadratic hJ)
    (hu.quadratic (CylCoeff.principalLie hX hJ))
  have hM:CylTest P M:=(((hd.square.coeff_mul ha).add (hV.square.coeff_mul ha)).add
    (hG.coeff_mul ha)).add (hu.square.coeff_mul (ha.pow_nat 3)) |>.coeff_mul hμ
  have hF:CylTest P F:=hu.square.coeff_mul ((hμ.mul ha).mul (hx.pow_nat 2))
  have hT0:CylTest P T0:=hV.square.coeff_mul (hμ.mul ha)
  let defect:=cylTwistDefect μ a Q K δ η u
  have hdefect:=cylTwistDefect_test hμ ha hQ hK hu
  have hpoint (z:E):c*M z≤W z+4*β^2*F z-(1/2)*T0 z+defect z := by
    by_cases hz:u z≠0 ∨ (∃ i:I,D i u z≠0)
    · obtain ⟨haL,haL',h1,h1a,h3,hpot,hdef,hg,hprincipal⟩:=hbound z hz
      have h:=subsonic_shifted_density_lower_defect hδ hη hηδ hη8 hC haL haL'
        h1 h1a h3 hpot hdef hg hprincipal
      have hh:=mul_le_mul_of_nonneg_left h (hpos z).le
      dsimp only [M,W,F,T0,shiftedWeightDensity,c,V,x,G,a1,a3,pot,defect,cylTwistDefect]
      nlinarith only [hh]
    · push_neg at hz
      have hd0:Dm u z=0 := by
        change cylSkewDerivative μ X u z=0
        simp [cylSkewDerivative,cylDirection,hz.1,hz.2]
      simp [M,W,F,T0,shiftedWeightDensity,V,G,cylQuadratic,defect,cylTwistDefect,cylDirection,hz.1,hz.2,hd0]
  have hi:=cylIntegral_mono (hM.const_mul c)
    (((hW.add (hF.const_mul (4*β^2))).sub (hT0.const_mul (1/2))).add hdefect) hpoint
  rw [cylIntegral_add ((hW.add (hF.const_mul (4*β^2))).sub (hT0.const_mul (1/2))) hdefect,
    cylIntegral_const_mul,cylIntegral_sub (hW.add (hF.const_mul (4*β^2)))
    (hT0.const_mul (1/2)),cylIntegral_add hW (hF.const_mul (4*β^2)),
    cylIntegral_const_mul,cylIntegral_const_mul] at hi
  have hPI:=cylWeighted_generator_poincare hP ((hμ.mul ha).mul (hx.pow_nat 2))
    (fun z=>by dsimp [x];positivity) hstat hu hmean
  have hPI':cylIntegral P F≤P^2*cylIntegral P T0 := by
    convert hPI using 2
    funext z
    dsimp only [T0,V,x]
    ring
  have hT0p:0≤cylIntegral P T0:=cylIntegral_nonneg P (fun z=>by
    dsimp only [T0];positivity)
  have hdefabs:4*β^2*cylIntegral P F≤(1/2)*cylIntegral P T0 := by
    have h1:=mul_le_mul_of_nonneg_left hPI' (show 0≤4*β^2 by positivity)
    have h2:=mul_le_mul_of_nonneg_right hβ hT0p
    linarith only [show 4*β^2*cylIntegral P F≤(4*β^2*P^2)*cylIntegral P T0 by
      nlinarith only [h1],h2]
  have hL:=cylCarleman_density_lower hP μ hμ hpos X hX J hJ hs a ha hflux hflux1 hfluxL u
  change cylIntegral P W≤B ((S+T) u) ((S+T) u) at hL
  change c*cylIntegral P M≤_
  linarith only [hi,hdefabs,hL]

/-- The actual local wave coercivity with subsonic angular control.

Only points where the test or its first derivatives are nonzero need
to satisfy the quantitative tube bounds. The tangential Lie form
is the full coefficient commutator. The factor exp(t) is the actual
scaled generator, and its Poincaré estimate uses a stationary
measure and slope rather than any assumed estimate for the test. -/
theorem cylCarleman_coercive {P:ℝ} (hP:0<P)
    (μ:E→ℝ) (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    (X:E→E) (hX:∀ i,CylCoeff P (fun z=>X z i))
    (J Q:MetricField) (hJ:∀ i j,CylCoeff P (fun z=>J z i j))
    (hQ:∀ i j,CylCoeff P (fun z=>Q z i j)) (hs:∀ z,(J z).IsSymm)
    (K:E→E) (hK:∀ i,CylCoeff P (fun z=>K z i))
    (a:E→ℝ) (ha:CylCoeff P a) (hap:∀ z,0<a z)
    (hflux:∀ z,cylFlux J a z=0)
    (hflux1:∀ z,cylFlux J (cylDirection X a) z=0)
    (hfluxL:∀ z,cylFlux (cylPrincipalLie X J) a z=0)
    {δ η C β:ℝ} (hδ:0<δ) (hη:0<η) (hηδ:η≤δ/8) (hη8:η≤1/8)
    (hC:0≤C) (hβ:4*β^2*P^2≤1/2)
    (hstat:∀ v:ℝ,∀ y:E4,
      μ (embed4 v y)*a (embed4 v y)*Real.exp((embed4 v y) 1)^2=
      μ (embed4 0 y)*a (embed4 0 y)*Real.exp((embed4 0 y) 1)^2)
    (u:CylTestFn P) (hmean:∀ y:E4,∫ v in (0:ℝ)..P,u (embed4 v y)=0)
    (hbound:∀ z:E,u z≠0 ∨ (∃ i:I,D i u z≠0) →
      1≤a z ∧ (2+2*C+η⁻¹)/η≤a z ∧
      0≤cylDirection X a z ∧ cylDirection X a z≤a z ∧
      |cylDirection X (cylDirection X (cylDirection X a)) z|≤a z ∧
      |cylDivergenceOperator μ J (cylHalfDiv μ X) z|≤C ∧
      a z-cylDirection X a z≤β*Real.exp(z 1) ∧
      0≤cylQuadratic Q u z ∧
      2*cylQuadratic J u z-2*cylQuadratic (cylPrincipalLie X J) u z≥
        2*((Real.exp(z 1)*D 0 u z)^2+cylQuadratic Q u z-(cylDirection K u z)^2)-
          η*((Real.exp(z 1)*D 0 u z)^2+cylQuadratic Q u z) ∧
      (cylDirection K u z)^2≤(1-δ/2)*cylQuadratic Q u z+
        η*((Real.exp(z 1)*D 0 u z)^2+(a z)^2*(u z)^2)) :
    let B:=cylWeightedPair μ hμ
    let Dm:=cylSkewEnd μ hμ hpos X hX
    let H:=cylDivergenceEnd μ hμ hpos J hJ
    let a1:=cylDirection X a
    let A0:=cylMultiplicationEnd a ha
    let A1:=cylMultiplicationEnd a1 (ha.direction hX)
    let S:=Dm^2+H+A0^2
    let T:= -2*A0*Dm-A1
    min (δ/2) (1/2) * cylIntegral P (fun z=>μ z*(
      a z*(Dm u z)^2+a z*(Real.exp(z 1)*D 0 u z)^2+
      a z*cylQuadratic Q u z+(a z)^3*(u z)^2)) ≤
      B ((S+T) u) ((S+T) u) := by
  intro B Dm H a1 A0 A1 S T
  have h:=cylCarleman_coercive_defect hP μ hμ hpos X hX J Q hJ hQ hs K hK a ha hap
    hflux hflux1 hfluxL hδ hη hηδ hη8 hC hβ hstat u hmean
    (fun z hz=>by
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,_⟩:=hbound z hz
      exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩)
  have hn (z:E):cylTwistDefect μ a Q K δ η u z≤0 := by
    by_cases hz:u z≠0 ∨ (∃ i:I,D i u z≠0)
    · obtain ⟨_,_,_,_,_,_,_,_,_,ht⟩:=hbound z hz
      exact mul_nonpos_of_nonneg_of_nonpos (hpos z).le
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht))
    · push_neg at hz
      simp [cylTwistDefect,cylQuadratic,cylDirection,hz.1,hz.2]
  have hn':cylIntegral P (cylTwistDefect μ a Q K δ η u)≤0 :=
    integral_nonpos (fun z=>hn (embed4 z.1 z.2))
  exact h.trans (add_le_of_nonpos_right hn')

/-- Coercivity of the true finite tensor system. The helical
term is controlled only after the full component sum. -/
theorem cylCarleman_coercive_system {ι:Type*} [Fintype ι] {P:ℝ} (hP:0<P)
    (μ:E→ℝ) (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    (X:E→E) (hX:∀ i,CylCoeff P (fun z=>X z i))
    (J Q:MetricField) (hJ:∀ i j,CylCoeff P (fun z=>J z i j))
    (hQ:∀ i j,CylCoeff P (fun z=>Q z i j)) (hs:∀ z,(J z).IsSymm)
    (K:E→E) (hK:∀ i,CylCoeff P (fun z=>K z i))
    (a:E→ℝ) (ha:CylCoeff P a) (hap:∀ z,0<a z)
    (hflux:∀ z,cylFlux J a z=0)
    (hflux1:∀ z,cylFlux J (cylDirection X a) z=0)
    (hfluxL:∀ z,cylFlux (cylPrincipalLie X J) a z=0)
    {δ η C β:ℝ} (hδ:0<δ) (hη:0<η) (hηδ:η≤δ/8) (hη8:η≤1/8)
    (hC:0≤C) (hβ:4*β^2*P^2≤1/2)
    (hstat:∀ v:ℝ,∀ y:E4,
      μ (embed4 v y)*a (embed4 v y)*Real.exp((embed4 v y) 1)^2=
      μ (embed4 0 y)*a (embed4 0 y)*Real.exp((embed4 0 y) 1)^2)
    (us:ι→CylTestFn P) (hmean:∀ u:ι,∀ y:E4,∫ v in (0:ℝ)..P,us u (embed4 v y)=0)
    (hbound:∀ u:ι,∀ z:E,us u z≠0 ∨ (∃ i:I,D i (us u) z≠0) →
      1≤a z ∧ (2+2*C+η⁻¹)/η≤a z ∧
      0≤cylDirection X a z ∧ cylDirection X a z≤a z ∧
      |cylDirection X (cylDirection X (cylDirection X a)) z|≤a z ∧
      |cylDivergenceOperator μ J (cylHalfDiv μ X) z|≤C ∧
      a z-cylDirection X a z≤β*Real.exp(z 1) ∧
      0≤cylQuadratic Q (us u) z ∧
      2*cylQuadratic J (us u) z-2*cylQuadratic (cylPrincipalLie X J) (us u) z≥
        2*((Real.exp(z 1)*D 0 (us u) z)^2+cylQuadratic Q (us u) z-(cylDirection K (us u) z)^2)-
          η*((Real.exp(z 1)*D 0 (us u) z)^2+cylQuadratic Q (us u) z))
    (hTwist:∀ z:E,∑ i:ι,cylTwistDefect μ a Q K δ η (us i) z≤0) :
    let B:=cylWeightedPair μ hμ
    let Dm:=cylSkewEnd μ hμ hpos X hX
    let H:=cylDivergenceEnd μ hμ hpos J hJ
    let a1:=cylDirection X a
    let A0:=cylMultiplicationEnd a ha
    let A1:=cylMultiplicationEnd a1 (ha.direction hX)
    let S:=Dm^2+H+A0^2
    let T:= -2*A0*Dm-A1
    min (δ/2) (1/2) * (∑ u:ι,cylIntegral P (fun z=>μ z*(
      a z*(Dm (us u) z)^2+a z*(Real.exp(z 1)*D 0 (us u) z)^2+
      a z*cylQuadratic Q (us u) z+(a z)^3*(us u z)^2))) ≤
      ∑ u:ι,B ((S+T) (us u)) ((S+T) (us u)) := by
  classical
  intro B Dm H a1 A0 A1 S T
  let F:ι→E→ℝ:=fun i=>cylTwistDefect μ a Q K δ η (us i)
  have hF(i:ι):CylTest P (F i):=cylTwistDefect_test hμ ha hQ hK (cylTestFn_property (us i))
  have hf: ∑ i:ι,cylIntegral P (F i) ≤ 0 := by
    rw [←cylIntegral_sum univ (fun i _=>hF i)]
    exact integral_nonpos (fun z=>hTwist (embed4 z.1 z.2))
  have hh:=Finset.sum_le_sum (s:=univ) (fun i _=>
    cylCarleman_coercive_defect hP μ hμ hpos X hX J Q hJ hQ hs K hK a ha hap
      hflux hflux1 hfluxL hδ hη hηδ hη8 hC hβ hstat (us i) (hmean i) (hbound i))
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at hh
  exact hh.trans (add_le_of_nonpos_right hf)

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
