/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanSystem
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanPointwise

/-!
# Integrated absorption with the explicit signed helical defect

The lower-order normalized-wave correction is absorbed into the
coercive scaled energy; the helical defect is retained on the right.
This elementary integration step is independent of the physical
coefficient construction.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

def cylLogFullEnergy (μ a:E→ℝ) (u:E→ℝ) (z:E):ℝ :=
  μ z*a z*((∑ i:I,(cylScaledPartial i u z)^2)+(a z)^2*(u z)^2)

def cylLogSkewEnergy (μ a:E→ℝ) (X:E→E) (Q:MetricField) (u:E→ℝ) (z:E):ℝ :=
  μ z*(a z*(cylSkewDerivative μ X u z)^2+
    a z*(Real.exp (z 1)*D 0 u z)^2+a z*cylQuadratic Q u z+(a z)^3*(u z)^2)

lemma cylLogBasisScale_coeff (P:ℝ) (i:I) : CylCoeff P (fun z=>logBasisScale z i) := by
  by_cases hi:i=0
  · subst i
    exact ⟨(ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff.exp,fun _ _=>rfl⟩
  · simp only [logBasisScale,hi,ite_false]
    exact ⟨contDiff_const,fun _ _=>rfl⟩

lemma cylLogFullEnergy_test {P:ℝ} {μ a u:E→ℝ}
    (hμ:CylCoeff P μ) (ha:CylCoeff P a) (hu:CylTest P u) :
    CylTest P (cylLogFullEnergy μ a u) := by
  have h1:CylTest P (fun z=>∑ i:I,(cylScaledPartial i u z)^2) :=
    CylTest.sum univ fun i _=>((hu.coordinateDerivative i).coeff_mul (cylLogBasisScale_coeff P i)).square
  exact (h1.add (hu.square.coeff_mul (ha.pow_nat 2))).coeff_mul (hμ.mul ha)

lemma cylLogSkewEnergy_test {P:ℝ} {μ a u:E→ℝ} {X:E→E} {Q:MetricField}
    (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z) (ha:CylCoeff P a)
    (hX:∀ i,CylCoeff P (fun z=>X z i)) (hQ:∀ i j,CylCoeff P (fun z=>Q z i j))
    (hu:CylTest P u) : CylTest P (cylLogSkewEnergy μ a X Q u) := by
  have hV:CylCoeff P (fun z:E=>Real.exp (z 1)) :=
    ⟨(ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff.exp,fun _ _=>rfl⟩
  exact (((((hu.skew hμ hpos hX).square.coeff_mul ha).add
      (((hu.coordinateDerivative 0).coeff_mul hV).square.coeff_mul ha)).add
      ((hu.quadratic hQ).coeff_mul ha)).add
      (hu.square.coeff_mul (ha.pow_nat 3))).coeff_mul hμ

/-- Arithmetic of absorption under the actual cylinder integral.
No positivity of the signed defect is used. -/
theorem cylLog_integral_absorb {ι:Type*} [Fintype ι] {P m B:ℝ}
    (hm:0<m) (hB:0<B)
    {Efull Ebase Wphys Wskew Defect:ι→E→ℝ}
    (hEfull:∀i,CylTest P (Efull i)) (hEbase:∀i,CylTest P (Ebase i))
    (hWphys:∀i,CylTest P (Wphys i)) (hWskew:∀i,CylTest P (Wskew i))
    (hcoer:m*(∑ i:ι,cylIntegral P (Ebase i))≤
      (∑ i:ι,cylIntegral P (Wskew i))+∑ i:ι,cylIntegral P (Defect i))
    (hE:∀i z,Efull i z≤B*Ebase i z)
    (hR:∀i z,Wskew i z≤2*Wphys i z+(m/(2*B))*Efull i z) :
    (m/(2*B))*(∑ i:ι,cylIntegral P (Efull i))≤
      2*(∑ i:ι,cylIntegral P (Wphys i))+∑ i:ι,cylIntegral P (Defect i) := by
  have h1(i:ι):cylIntegral P (Efull i)≤B*cylIntegral P (Ebase i):=by
    rw [←cylIntegral_const_mul]
    exact cylIntegral_mono (hEfull i) ((hEbase i).const_mul B) (hE i)
  have h2(i:ι):cylIntegral P (Wskew i)≤2*cylIntegral P (Wphys i)+(m/(2*B))*cylIntegral P (Efull i):=by
    rw [←cylIntegral_const_mul,←cylIntegral_const_mul,←cylIntegral_add ((hWphys i).const_mul 2) ((hEfull i).const_mul (m/(2*B)))]
    exact cylIntegral_mono (hWskew i) (((hWphys i).const_mul 2).add ((hEfull i).const_mul (m/(2*B)))) (hR i)
  have h11:=Finset.sum_le_sum (s:=univ) (fun i _=>h1 i)
  have h22:=Finset.sum_le_sum (s:=univ) (fun i _=>h2 i)
  rw [←Finset.mul_sum] at h11
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at h22
  have hmul:=mul_le_mul_of_nonneg_left h11 (div_nonneg hm.le hB.le)
  have hh:m/B*B=m:=by field_simp
  rw [←mul_assoc,hh] at hmul
  have he:m/B=2*(m/(2*B)):=by field_simp
  rw [he] at hmul
  linarith only [hmul,h22,hcoer]

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
