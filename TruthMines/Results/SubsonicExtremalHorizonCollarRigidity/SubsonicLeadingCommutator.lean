/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicWaveCompletion
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicKillingDensity

/-!
# Principal tensor of the leading logarithmic wave commutator

The Lie derivative of a genuine vector outer product is the sum
of the two actual bracket terms. Applied to the tangential tensor
Γγ⁻¹−(K−V)⊗(K−V), this gives the precise signed cross term of the
subsonic Carleman identity. The coordinate radial-generator
bracket is established directly in the logarithmic cylinder.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

def cylMixedOuter (Y Z:E→E) (x:E) : Matrix I I ℝ :=
  fun i j=>Y x i*Z x j

lemma cylPrincipalLie_outer {U:Set E} (hU:IsOpen U) {X Y Z:E→E}
    (hY:∀ i,ContDiffOn ℝ ∞ (fun x=>Y x i) U)
    (hZ:∀ i,ContDiffOn ℝ ∞ (fun x=>Z x i) U)
    {x:E} (hx:x∈U) :
    cylPrincipalLie X (cylMixedOuter Y Z) x =
      cylMixedOuter (cylBracket X Y) Z x+cylMixedOuter Y (cylBracket X Z) x := by
  ext i j
  change cylDirection X (fun y=>Y y i*Z y j) x-
    ∑ k:I,(D k (fun y=>X y i) x*(Y x k*Z x j)+(Y x i*Z x k)*D k (fun y=>X y j) x)=
      (cylDirection X (fun y=>Y y i) x-cylDirection Y (fun y=>X y i) x)*Z x j+
      Y x i*(cylDirection X (fun y=>Z y j) x-cylDirection Z (fun y=>X y j) x)
  rw [cylDirection_mul hU (hY i) (hZ j) hx]
  have he:(∑ k:I,(D k (fun y=>X y i) x*(Y x k*Z x j)+(Y x i*Z x k)*D k (fun y=>X y j) x))=
      cylDirection Y (fun y=>X y i) x*Z x j+Y x i*cylDirection Z (fun y=>X y j) x := by
    unfold cylDirection
    rw [Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun k _=>by ring
  rw [he]
  ring

lemma cylPrincipalLie_sub {U:Set E} (hU:IsOpen U) {X:E→E} {J K:MetricField}
    (hJ:∀ i j,ContDiffOn ℝ ∞ (fun y=>J y i j) U)
    (hK:∀ i j,ContDiffOn ℝ ∞ (fun y=>K y i j) U)
    {x:E} (hx:x∈U) :
    cylPrincipalLie X (fun y=>J y-K y) x =
      cylPrincipalLie X J x-cylPrincipalLie X K x := by
  ext i j
  unfold cylPrincipalLie
  change cylDirection X (fun y=>J y i j-K y i j) x-
    ∑ k:I,(D k (fun y=>X y i) x*(J x k j-K x k j)+(J x i k-K x i k)*D k (fun y=>X y j) x)=
      (cylDirection X (fun y=>J y i j) x-∑ k:I,(D k (fun y=>X y i) x*J x k j+J x i k*D k (fun y=>X y j) x))-
      (cylDirection X (fun y=>K y i j) x-∑ k:I,(D k (fun y=>X y i) x*K x k j+K x i k*D k (fun y=>X y j) x))
  rw [cylDirection_sub hU (hJ i j) (hK i j) hx]
  simp only [mul_sub,sub_mul,sub_add_eq_add_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

/-- Coordinate fields R=∂_t and V=exp(t)∂_v on the signed
logarithmic cylinder (the negative side uses reversed v). -/
def cylRadialVector (_:E) : E := e 1
def cylScaledGenerator (z:E) : E := Real.exp (z 1) • e 0

lemma cylBracket_radial_generator (z:E) :
    cylBracket cylRadialVector cylScaledGenerator z=cylScaledGenerator z := by
  have hpartial (i j:I) :
      D i (fun y=>cylScaledGenerator y j) z =
        Real.exp (z 1)*e i 1*e 0 j := by
    unfold cylScaledGenerator D Coordinate.partialAlong
    change fderiv ℝ (fun y:E=>Real.exp (y 1)*e 0 j) z (e i)=_
    have h:HasFDerivAt (fun y:E=>Real.exp (y 1))
        (Real.exp (z 1) • (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ)) z :=
      (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).hasFDerivAt.exp
    rw [(h.mul_const (e 0 j)).fderiv]
    simp [ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  funext i
  change (∑ j:I,e 1 j*D j (fun y=>cylScaledGenerator y i) z)-
    (∑ j:I,cylScaledGenerator z j*D j (fun _ :E=>e 1 i) z)=cylScaledGenerator z i
  have hzero : (∑ j:I,cylScaledGenerator z j*D j (fun _ :E=>e 1 i) z)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [show D j (fun _ :E=>e 1 i) z=0 from Coordinate.partialAlong_const e j _ z,mul_zero]
  rw [hzero,sub_zero]
  simp only [hpartial,e,Pi.single_apply]
  rw [Finset.sum_eq_single 1]
  · simp [cylScaledGenerator,e,Pi.single_apply,eq_comm]
  · intro j _ hj; simp [hj,Ne.symm hj]
  · simp

/-- The leading tangential principal is the literal difference of
the angular principal and the outer product of the drift. -/
theorem cylLeadingPrincipal_commutator {U:Set E} (hU:IsOpen U)
    {X B V:E→E} {J:MetricField}
    (hB:∀ i,ContDiffOn ℝ ∞ (fun y=>B y i) U)
    (hJ:∀ i j,ContDiffOn ℝ ∞ (fun y=>J y i j) U)
    {x:E} (hx:x∈U)
    (hJinv:cylPrincipalLie X J x=0)
    (hbracket:cylBracket X B x= -V x) :
    cylPrincipalLie X (fun y=>J y-cylOuter B y) x=
      cylMixedOuter V B x+cylMixedOuter B V x := by
  have hBs : ∀ i j:I,ContDiffOn ℝ ∞ (fun y=>cylOuter B y i j) U := fun i j=>(hB i).mul (hB j)
  rw [cylPrincipalLie_sub hU hJ hBs hx,hJinv]
  change 0-cylPrincipalLie X (cylMixedOuter B B) x=_
  rw [cylPrincipalLie_outer hU hB hB hx]
  ext i j
  simp [cylMixedOuter,hbracket,neg_mul,mul_neg]
  ring

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
