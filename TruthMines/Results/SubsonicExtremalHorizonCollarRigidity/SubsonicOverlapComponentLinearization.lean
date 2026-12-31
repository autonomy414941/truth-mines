/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicOverlapCurvatureVariation
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicOverlapLinearBounds

/-!
# Finite linear coordinate transformation of all base variations

The two differentiated matrix identities and the mixed curvature
pullback have explicit finite coefficient matrices. Their only
entries are those of the true angular chart Jacobian and its
inverse, including the usual finite product over curvature
slots. This packages all base variations into a single genuine
linear relation, not a norm comparison hypothesis.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

abbrev BaseVariationIndex := (I×I) ⊕ ((I×I×I) ⊕ (I×(Fin 3→I)))

def baseVariationIndex : BaseVariationIndex→SubsonicVariationIndex
  | .inl (i,j)=>.invBasis i j
  | .inr (.inl (a,i,j))=>.conn a i j
  | .inr (.inr (i,j))=>.curv i j

def baseDerivativeIndex (a:I):BaseVariationIndex→SubsonicVariationIndex
  | .inl (i,j)=>.invBasisD a i j
  | .inr (.inl (b,i,j))=>.connD a b i j
  | .inr (.inr (i,j))=>.curvD a i j

def baseOverlapCoeff (J:Matrix I I ℝ):BaseVariationIndex→BaseVariationIndex→ℝ
  | .inl (i,j), .inl (a,b)=>J⁻¹ i a*J b j
  | .inr (.inl (l,i,j)), .inr (.inl (m,a,b))=>J m l*J⁻¹ i a*J b j
  | .inr (.inr (i,j)), .inr (.inr (a,b))=>J⁻¹ i a*lowerWeight (fun u v=>J u v) j b
  | _,_=>0

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c d:NormalChart4 S} {g:MetricField}
    (P:PreparedRadialFrame c g) (Q:PreparedRadialFrame d g)

def baseVariation (Γ:E4→ℝ) (i:BaseVariationIndex) (z:E):ℝ :=
  P.variation Γ z (baseVariationIndex i)

lemma baseVariation_smooth {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (i:BaseVariationIndex):
    ContDiffOn ℝ ∞ (P.baseVariation Γ i) P.V :=
  P.variation_smoothOn hg hΩ (baseVariationIndex i)

lemma baseVariation_abs_le (Γ:E4→ℝ) (i:BaseVariationIndex) (z:E):
    |P.baseVariation Γ i z|≤P.variationWeight Γ z:=P.variation_abs_le Γ z (baseVariationIndex i)

lemma baseVariation_direction {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {z:E} (hz:z∈P.V) (a:I) (i:BaseVariationIndex):
    cylDirection (fun y=>c.chartScaledFrame Γ y a) (P.baseVariation Γ i) z=
      P.variation Γ z (baseDerivativeIndex a i) :=by
  rcases i with ⟨i,j⟩|s
  · exact (c.regularScaledDerivative_eq P.open_U
      ((P.invBasis_flat hg hΩ i j).D P.W_open 0) hz.1 hz.2 a).symm
  rcases s with ⟨b,i,j⟩|⟨i,j⟩
  · exact (c.regularScaledDerivative_eq P.open_U
      ((P.conn_flat hg hΩ b i j).D P.W_open 0) hz.1 hz.2 a).symm
  · exact (c.regularScaledDerivative_eq P.open_U
      ((P.curv_flat hg hΩ i j).D P.W_open 0) hz.1 hz.2 a).symm

theorem baseOverlap_linear_relation {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (s:ℝ)
    {U:Set E} (hU:IsOpen U) (hUP:U⊆P.V)
    (hm:MapsTo (c.helicalChartMap d Ω s) U Q.V)
    (hov:U⊆c.helicalOverlap d Ω s)
    (hframe:∀ z∈U,c.helicalJacobian d Ω s z*P.boost Γ z=
      Q.boost Γ (c.helicalChartMap d Ω s z)*c.helicalJacobian d Ω s z)
    {z:E} (hz:z∈U) (i:BaseVariationIndex):
    P.baseVariation Γ i z=∑ j:BaseVariationIndex,
      baseOverlapCoeff (c.helicalJacobian d Ω s z) i j*
        Q.baseVariation Γ j (c.helicalChartMap d Ω s z):=by
  let J:=c.helicalJacobian d Ω s z
  let w:=c.helicalChartMap d Ω s z
  have hd:J.det≠0:=c.helicalJacobian_det_ne_zero d hg.toGaussianNullVacuumData4 s (hov hz)
  have ⟨hL,hA⟩:=P.generatorOverlap_inverse_connection Q hg hΩ s hU hUP hm hov hframe hz
  have hL':matrixPartial 0 (P.invBasis Γ) z=
      J⁻¹*matrixPartial 0 (Q.invBasis Γ) w*J:=by
    have h:=congrArg (fun A:Matrix I I ℝ=>J⁻¹*A) hL
    change J⁻¹*(J*matrixPartial 0 (P.invBasis Γ) z)=
      J⁻¹*(matrixPartial 0 (Q.invBasis Γ) w*J) at h
    rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mul,
      ←Matrix.mul_assoc] at h
    exact h
  have hA'(l:I):matrixPartial 0 (P.conn Γ l) z=
      J⁻¹*(∑ m:I,J m l • matrixPartial 0 (Q.conn Γ m) w)*J:=by
    have h:=congrArg (fun A:Matrix I I ℝ=>J⁻¹*A) (hA l)
    change J⁻¹*(J*matrixPartial 0 (P.conn Γ l) z)=
      J⁻¹*((∑ m:I,J m l • matrixPartial 0 (Q.conn Γ m) w)*J) at h
    rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mul,
      ←Matrix.mul_assoc] at h
    exact h
  have hT:=P.generatorOverlap_curvature Q hg hΩ s hU hUP hm hov hframe hz
  rcases i with ⟨i,j⟩|r
  · have he:=congrFun (congrFun hL' i) j
    change P.baseVariation Γ (.inl (i,j)) z=(J⁻¹*matrixPartial 0 (Q.invBasis Γ) w*J) i j at he
    rw [he]
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,baseOverlapCoeff,zero_mul,
      Finset.sum_const_zero,add_zero,Matrix.mul_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>by
      change J⁻¹ i a*D 0 (fun y=>Q.invBasis Γ y a b) w*J b j=_
      unfold baseVariation baseVariationIndex variation
      ring
  rcases r with ⟨l,i,j⟩|⟨i,j⟩
  · have he:=congrFun (congrFun (hA' l) i) j
    change P.baseVariation Γ (.inr (.inl (l,i,j))) z=
      (J⁻¹*(∑ m:I,J m l • matrixPartial 0 (Q.conn Γ m) w)*J) i j at he
    rw [he]
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,baseOverlapCoeff,zero_mul,
      Finset.sum_const_zero,zero_add,add_zero,Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _=∑ m:I,∑ a:I,∑ b:I,
        J⁻¹ i a*(J m l*matrixPartial 0 (Q.conn Γ m) w a b)*J b j:=by
        exact Finset.sum_congr rfl fun m _=>Finset.sum_comm
      _=_:=by
        exact Finset.sum_congr rfl fun m _=>Finset.sum_congr rfl fun a _=>
          Finset.sum_congr rfl fun b _=>by
            unfold baseVariation baseVariationIndex variation matrixPartial
            ring
  · have he:=congrFun (congrFun hT i) j
    change P.baseVariation Γ (.inr (.inr (i,j))) z=
      frameTensor J (fun a b=>Q.generatorCurvature Γ a b w) i j at he
    rw [he]
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,baseOverlapCoeff,zero_mul,
      Finset.sum_const_zero,zero_add]
    unfold frameTensor mixedPull vectorPush lowerPull
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>by
      unfold baseVariation baseVariationIndex variation generatorCurvature
      ring

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
