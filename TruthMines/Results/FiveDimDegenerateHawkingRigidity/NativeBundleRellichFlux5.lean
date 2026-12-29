/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBundleFlux5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MetricCorrectedMultiplier5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

def nativeBundleMetricFlux4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Vec4→ι→ι→ℝ) (z : ι→Vec4→E) (i : ι) (x : Vec4) : E :=
  ∑ j,M x i j • z j x

def nativeBundleQuadratic4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Vec4→ι→ι→ℝ) (z : ι→Vec4→E) (x : Vec4) : ℝ :=
  ∑ i,⟪nativeBundleMetricFlux4 M z i x,z i x⟫_ℝ

lemma nativeBundleQuadratic_expand4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Vec4→ι→ι→ℝ) (z : ι→Vec4→E) (x : Vec4) :
    nativeBundleQuadratic4 M z x=∑ i,∑ j,M x i j*⟪z i x,z j x⟫_ℝ := by
  unfold nativeBundleQuadratic4 nativeBundleMetricFlux4
  simp only [sum_inner,real_inner_smul_left]
  exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by rw [real_inner_comm]

lemma nativeBundleQuadratic_directional4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Vec4→ι→ι→ℝ} {z : ι→Vec4→E}
    (W : Vec4→Vec4) (K : Vec4→E→L[ℝ]E) {x : Vec4}
    (hM : ∀ i j,DifferentiableAt ℝ (fun y=>M y i j) x)
    (hz : ∀ i,DifferentiableAt ℝ (z i) x)
    (hS : ∀ i j,M x i j=M x j i)
    (hK : ∀ (p q : E),⟪K x p,q⟫_ℝ+⟪p,K x q⟫_ℝ=0) :
    fderiv ℝ (nativeBundleQuadratic4 M z) x (W x)=
      (∑ i,∑ j,fderiv ℝ (fun y=>M y i j) x (W x)*⟪z i x,z j x⟫_ℝ)+
        2*∑ i,⟪nativeBundleMetricFlux4 M z i x,nativeBundleDirectional4 W K (z i) x⟫_ℝ := by
  have he : nativeBundleQuadratic4 M z=fun y=>∑ i,∑ j,M y i j*⟪z i y,z j y⟫_ℝ :=
    funext fun y=>nativeBundleQuadratic_expand4 M z y
  rw [he,fderiv_fun_sum (A:=fun i y=>∑ j,M y i j*⟪z i y,z j y⟫_ℝ)
    (fun i _=>DifferentiableAt.fun_sum fun j _=>(hM i j).fun_mul ((hz i).inner ℝ (hz j))),_root_.sum_apply]
  have hd (i : ι) :
      fderiv ℝ (fun y=>∑ j,M y i j*⟪z i y,z j y⟫_ℝ) x (W x)=
        ∑ j,(fderiv ℝ (fun y=>M y i j) x (W x)*⟪z i x,z j x⟫_ℝ+
          M x i j*(⟪nativeBundleDirectional4 W K (z i) x,z j x⟫_ℝ+
            ⟪z i x,nativeBundleDirectional4 W K (z j) x⟫_ℝ)) := by
    rw [fderiv_fun_sum (A:=fun j y=>M y i j*⟪z i y,z j y⟫_ℝ)
      (fun j _=>(hM i j).fun_mul ((hz i).inner ℝ (hz j))),_root_.sum_apply]
    refine Finset.sum_congr rfl fun j _=>?_
    rw [fderiv_fun_mul (hM i j) ((hz i).inner ℝ (hz j))]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    rw [nativeBundleDirectional_inner4 W K (hz i) (hz j) hK]
    ring
  simp only [hd]
  exact metric_quadratic_directional_rule (M x) (fun i j=>fderiv ℝ (fun y=>M y i j) x (W x))
    (fun i=>z i x) (fun i=>nativeBundleDirectional4 W K (z i) x) hS

lemma nativeBundleDirectional_sub_const4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Vec4→Vec4) (A : Vec4→E→L[ℝ]E) {u w : Vec4→E} {x : Vec4}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) (b : ℝ) :
    nativeBundleDirectional4 V A (fun y=>w y-b • u y) x=
      nativeBundleDirectional4 V A w x-b • nativeBundleDirectional4 V A u x := by
  unfold nativeBundleDirectional4
  have hb : HasFDerivAt (fun y=>b • u y) _ x := (hasFDerivAt_const b x).smul hu.hasFDerivAt
  rw [fderiv_fun_sub hw hb.differentiableAt,hb.fderiv]
  simp only [_root_.sub_apply,_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,
    _root_.zero_apply,zero_smul,add_zero,map_sub,map_smul,smul_add]
  abel

/-- The second flux in the Rellich identity is the actual divergence
of the energy times the actual multiplier vector field. The bundle
connection action must be skew for the positive fibre metric. -/
lemma nativeBundleRellich_energy_flux4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ q : Vec4→ℝ} {M : Vec4→ι→ι→ℝ} {z : ι→Vec4→E}
    {u : Vec4→E} {W : Vec4→Vec4} (K : Vec4→E→L[ℝ]E) {x : Vec4}
    (hμ : DifferentiableAt ℝ μ x) (hq : DifferentiableAt ℝ q x)
    (hM : ∀ i j,DifferentiableAt ℝ (fun y=>M y i j) x)
    (hz : ∀ i,DifferentiableAt ℝ (z i) x)
    (hS : ∀ i j,M x i j=M x j i)
    (hK : ∀ (p r : E),⟪K x p,r⟫_ℝ+⟪p,K x r⟫_ℝ=0)
    (hu : DifferentiableAt ℝ u x) (hW : DifferentiableAt ℝ W x) (hμ0 : μ x≠0) :
    nativeDivergence4 (fun y=>μ y • ((q y*⟪u y,u y⟫_ℝ-nativeBundleQuadratic4 M z y) • W y)) x=
      μ x*(nativeWeightedVectorDivergence4 μ W x*(q x*⟪u x,u x⟫_ℝ-nativeBundleQuadratic4 M z x)+
        fderiv ℝ q x (W x)*⟪u x,u x⟫_ℝ+2*q x*⟪u x,nativeBundleDirectional4 W K u x⟫_ℝ-
        ((∑ i,∑ j,fderiv ℝ (fun y=>M y i j) x (W x)*⟪z i x,z j x⟫_ℝ)+
          2*∑ i,⟪nativeBundleMetricFlux4 M z i x,nativeBundleDirectional4 W K (z i) x⟫_ℝ)) := by
  let f:=fun y=>q y*⟪u y,u y⟫_ℝ-nativeBundleQuadratic4 M z y
  have hQ : DifferentiableAt ℝ (nativeBundleQuadratic4 M z) x := by
    have he : nativeBundleQuadratic4 M z=fun y=>∑ i,∑ j,M y i j*⟪z i y,z j y⟫_ℝ :=
      funext fun y=>nativeBundleQuadratic_expand4 M z y
    rw [he]
    exact DifferentiableAt.fun_sum fun i _=>DifferentiableAt.fun_sum fun j _=>(hM i j).fun_mul ((hz i).inner ℝ (hz j))
  have hf : DifferentiableAt ℝ f x := (hq.fun_mul (hu.inner ℝ hu)).sub hQ
  have he : (fun y=>μ y • (f y • W y))=fun y=>f y • (μ y • W y) := by
    funext y
    rw [smul_smul,smul_smul,mul_comm]
  change nativeDivergence4 (fun y=>μ y • (f y • W y)) x=_
  rw [he,nativeDivergence_density_mul4 (Z:=fun y=>μ y • W y) hf
    (fun j=>(proj4CLM j).differentiableAt.comp x (hμ.smul hW)),map_smul,smul_eq_mul]
  have hd : fderiv ℝ f x (W x)=
      fderiv ℝ q x (W x)*⟪u x,u x⟫_ℝ+2*q x*⟪u x,nativeBundleDirectional4 W K u x⟫_ℝ-
        ((∑ i,∑ j,fderiv ℝ (fun y=>M y i j) x (W x)*⟪z i x,z j x⟫_ℝ)+
          2*∑ i,⟪nativeBundleMetricFlux4 M z i x,nativeBundleDirectional4 W K (z i) x⟫_ℝ) := by
    unfold f
    rw [fderiv_fun_sub (hq.fun_mul (hu.inner ℝ hu)) hQ,fderiv_fun_mul hq (hu.inner ℝ hu),
      _root_.sub_apply,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul,
      nativeBundleDirectional_inner4 W K hu hu hK,
      nativeBundleQuadratic_directional4 W K hM hz hS hK]
    rw [real_inner_comm (nativeBundleDirectional4 W K u x) (u x)]
    ring
  rw [hd]
  unfold nativeWeightedVectorDivergence4 f
  field_simp [hμ0]
  ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
