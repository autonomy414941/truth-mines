/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicWeightedPairing

/-!
# The exact integrated logarithmic Carleman identity

The radial commutator and the square completion are paired against
the actual real cylindrical integration. The tangential tensor is
not presumed positive: its full signed principal and full Lie
commutator occur in the exact formula, with the half-divergence
potential. The last two squares are genuinely nonnegative.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

/-- A weighted principal-form pairing, including all mixed terms. -/
def cylPrincipalEnergy (P:ℝ) (μ a:E→ℝ) (J:MetricField) (u:E→ℝ) : ℝ :=
  cylIntegral P (fun z=>μ z*a z*∑ i:I,∑ j:I,J z i j*D j u z*D i u z)

def cylMass (P:ℝ) (μ a u:E→ℝ) : ℝ :=
  cylIntegral P (fun z=>μ z*a z*(u z)^2)

lemma cylPair_mul_mass (P:ℝ) (μ a u:E→ℝ) :
    cylPair P μ (fun z=>a z*u z) u=cylMass P μ a u := by
  unfold cylPair cylMass
  congr 1
  funext z;ring

lemma cylPair_mul_left_transfer (P:ℝ) (μ a f g:E→ℝ) :
    cylPair P μ (fun z=>a z*f z) g=cylPair P μ f (fun z=>a z*g z) := by
  unfold cylPair
  congr 1;funext z;ring

lemma cylPair_divergence_multiplier {P:ℝ} (hP:0<P)
    {μ:E→ℝ} (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    {J:MetricField} (hJ:∀ i j,CylCoeff P (fun z=>J z i j))
    (hJs:∀ z,(J z).IsSymm)
    {a:E→ℝ} (ha:CylCoeff P a)
    (hflux:∀ z,cylFlux J a z=0) {u:E→ℝ} (hu:CylTest P u) :
    cylPair P μ (cylDivergenceOperator μ J u) (fun z=>a z*u z)=
      -cylPrincipalEnergy P μ a J u := by
  have h:=cylDivergenceOperator_green hP hμ hpos hJ hu (hu.coeff_mul ha)
  have he:(fun z=>μ z*∑ i:I,∑ j:I,J z i j*D j u z*D i (fun y=>a y*u y) z)=
      (fun z=>μ z*a z*∑ i:I,∑ j:I,J z i j*D j u z*D i u z) := by
    funext z
    have hD (i:I):D i (fun y=>a y*u y) z=D i a z*u z+a z*D i u z :=
      TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong_mul e
        (ha.smooth.differentiable (by simp)).differentiableAt
        (hu.smooth.differentiable (by simp)).differentiableAt i
    have hcross:(∑ i:I,∑ j:I,J z i j*D j u z*D i a z*u z)=0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      have hRearr:(∑ i:I,J z i j*D j u z*D i a z*u z)=
          (cylFlux J a z j)*D j u z*u z := by
        unfold cylFlux
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _=>by
          rw [show J z i j=J z j i from congrFun (congrFun (hJs z) j) i]
          ring
      rw [hRearr,hflux,Pi.zero_apply,zero_mul,zero_mul]
    rw [show (∑ i:I,∑ j:I,J z i j*D j u z*D i (fun y=>a y*u y) z)=
        (∑ i:I,∑ j:I,J z i j*D j u z*D i a z*u z)+
        a z*(∑ i:I,∑ j:I,J z i j*D j u z*D i u z) by
          simp_rw [hD,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring,
        hcross,zero_add]
    ring
  rw [he] at h
  change cylPair P μ (cylDivergenceOperator μ J u) (fun z=>a z*u z)=-cylPrincipalEnergy P μ a J u
  unfold cylPair cylPrincipalEnergy
  linarith only [h]

lemma CylCoeff.sub {P:ℝ} {f g:E→ℝ} (hf:CylCoeff P f) (hg:CylCoeff P g) :
    CylCoeff P (fun z=>f z-g z) :=
  ⟨hf.smooth.sub hg.smooth,fun v y=>by rw [hf.periodic,hg.periodic]⟩

lemma CylCoeff.principalLie {P:ℝ} {X:E→E} {J:MetricField}
    (hX:∀ i,CylCoeff P (fun z=>X z i)) (hJ:∀ i j,CylCoeff P (fun z=>J z i j)) (i j:I) :
    CylCoeff P (fun z=>cylPrincipalLie X J z i j) :=
  ((hJ i j).direction hX).sub (CylCoeff.sum univ fun k _=>
    (((hX i).coordinateDerivative k).mul (hJ k j)).add
      ((hJ i k).mul ((hX j).coordinateDerivative k)))

lemma cylPrincipalLie_symm {X:E→E} {J:MetricField} (hs:∀ z,(J z).IsSymm) (z:E) :
    (cylPrincipalLie X J z).IsSymm := by
  have he (i j:I): (fun y=>J y i j)=(fun y=>J y j i) := funext fun y=>
    congrFun (congrFun (hs y) j) i
  ext i j
  change cylDirection X (fun y=>J y j i) z-
    ∑ k:I,(D k (fun y=>X y j) z*J z k i+J z j k*D k (fun y=>X y i) z)=_
  unfold cylPrincipalLie
  rw [he j i]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [congrFun (he k i) z,congrFun (he j k) z]
  ring

lemma cylPrincipalLie_flux_radial_zero {X:E→E} {J:MetricField}
    (hX:∀ z,X z 1=1) (hJ:∀ z i,J z i 1=0 ∧ J z 1 i=0) (z:E) (i:I) :
    cylPrincipalLie X J z i 1=0 ∧ cylPrincipalLie X J z 1 i=0 := by
  have hXc:(fun y=>X y 1)=(fun _ :E=>(1:ℝ)):=funext hX
  have hJc (i:I):(fun y=>J y i 1)=(fun _ :E=>(0:ℝ)):=funext fun y=>(hJ y i).1
  have hJc' (i:I):(fun y=>J y 1 i)=(fun _ :E=>(0:ℝ)):=funext fun y=>(hJ y i).2
  constructor <;> change cylDirection X _ z-∑ k:I,(_*J z k _+J z _ k*_) =0
  · rw [hJc i]
    unfold cylDirection
    simp [hXc,(hJ z _).1,D,TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong_const]
  · rw [hJc' i]
    unfold cylDirection
    simp [hXc,(hJ z _).2,D,TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong_const]

/-- Pair the complete Lie-principal commutator, using the actual
weighted Green identity. The radial multiplier has no tangential
flux even for the perturbed operator. -/
theorem cylPair_skew_commutator {P:ℝ} (hP:0<P)
    {μ:E→ℝ} (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    {X:E→E} (hX:∀ i,CylCoeff P (fun z=>X z i))
    {J:MetricField} (hJ:∀ i j,CylCoeff P (fun z=>J z i j))
    (hJs:∀ z,(J z).IsSymm)
    {a:E→ℝ} (ha:CylCoeff P a) (haFlux:∀ z,cylFlux (cylPrincipalLie X J) a z=0)
    {u:E→ℝ} (hu:CylTest P u) :
    cylPair P μ (fun z=>a z*(cylSkewDerivative μ X (cylDivergenceOperator μ J u) z-
      cylDivergenceOperator μ J (cylSkewDerivative μ X u) z)) u=
      -cylPrincipalEnergy P μ a (cylPrincipalLie X J) u-
      cylMass P μ (fun z=>a z*cylDivergenceOperator μ J (cylHalfDiv μ X) z) u := by
  let L:=cylPrincipalLie X J
  let q:=cylHalfDiv μ X
  have hLie:=cylPair_divergence_multiplier hP hμ hpos (CylCoeff.principalLie hX hJ)
    (cylPrincipalLie_symm hJs) ha haFlux hu
  have he (z:E):cylSkewDerivative μ X (cylDivergenceOperator μ J u) z-
        cylDivergenceOperator μ J (cylSkewDerivative μ X u) z=
        cylDivergenceOperator μ L u z-u z*cylDivergenceOperator μ J q z :=
    cylSkewDerivative_commutator isOpen_univ hμ.smooth.contDiffOn (fun _ _=>hpos _)
      (fun i=>(hX i).smooth.contDiffOn) (fun i j=>(hJ i j).smooth.contDiffOn)
      (fun _ _=>hJs _) hu.smooth.contDiffOn (mem_univ z)
  have hq:=hμ.halfDiv hpos hX
  have hHq:CylCoeff P (cylDivergenceOperator μ J q) :=
    hμ.div hpos (fun i=>CylCoeff.sum univ fun j _=>(hJ i j).mul (hq.coordinateDerivative j))
  have h1:= (hu.divOp hμ hpos (CylCoeff.principalLie hX hJ)).coeff_mul ha
  have h2:= (hu.coeff_mul (ha.mul hHq))
  have hneg : (fun z=>a z*(cylSkewDerivative μ X (cylDivergenceOperator μ J u) z-
        cylDivergenceOperator μ J (cylSkewDerivative μ X u) z))=
        (fun z=>a z*cylDivergenceOperator μ L u z+(-1:ℝ)*(a z*cylDivergenceOperator μ J q z*u z)) := by
    funext z
    rw [he]
    ring
  rw [hneg,cylPair_add_left hμ h1 (h2.const_mul (-1)) hu,
    cylPair_const_mul_left,cylPair_mul_left_transfer,cylPair_mul_mass,hLie]
  ring

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
