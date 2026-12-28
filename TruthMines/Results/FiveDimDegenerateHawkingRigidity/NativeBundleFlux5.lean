/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeEulerTransport5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MetricCorrectedMultiplier5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- A directional operator in the fixed positive ambient tensor
fibre, with a vector-field part and a skew endomorphism part.
The latter is essential for the time reduction of a rotating
stationary boost. -/
def nativeBundleDirectional4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Vec4→Vec4) (A : Vec4→E→L[ℝ]E) (f : Vec4→E) (x : Vec4) : E :=
  fderiv ℝ f x (X x)+A x (f x)

def nativeWeightedVectorDivergence4 (μ : Vec4→ℝ) (X : Vec4→Vec4) (x : Vec4) : ℝ :=
  nativeDivergence4 (fun z=>μ z • X z) x / μ x

def nativeBundleDivergence4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Vec4→ℝ) (X : ι→Vec4→Vec4) (A : ι→Vec4→E→L[ℝ]E)
    (F : ι→Vec4→E) (x : Vec4) : E :=
  ∑ i,(nativeBundleDirectional4 (X i) (A i) (F i) x +
    nativeWeightedVectorDivergence4 μ (X i) x • F i x)

lemma nativeBundleDirectional_inner4 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Vec4→Vec4) (A : Vec4→E→L[ℝ]E) {u v : Vec4→E} {x : Vec4}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hA : ∀ p q : E,⟪A x p,q⟫_ℝ+⟪p,A x q⟫_ℝ=0) :
    fderiv ℝ (fun z=>⟪u z,v z⟫_ℝ) x (X x)=
      ⟪nativeBundleDirectional4 X A u x,v x⟫_ℝ+
      ⟪u x,nativeBundleDirectional4 X A v x⟫_ℝ := by
  rw [(hu.hasFDerivAt.inner ℝ hv.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply,fderivInnerCLM_apply]
  unfold nativeBundleDirectional4
  rw [inner_add_left,inner_add_right]
  linarith only [hA (u x) (v x)]

lemma nativeBundleDirectional_smul4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Vec4→Vec4) (A : Vec4→E→L[ℝ]E) {f : Vec4→ℝ} {v : Vec4→E} {x : Vec4}
    (hf : DifferentiableAt ℝ f x) (hv : DifferentiableAt ℝ v x) :
    nativeBundleDirectional4 X A (fun z=>f z • v z) x=
      fderiv ℝ f x (X x) • v x+f x • nativeBundleDirectional4 X A v x := by
  unfold nativeBundleDirectional4
  rw [fderiv_fun_smul hf hv]
  simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,map_smul,smul_add]
  abel

lemma nativeDivergence_sum4 {ι : Type*} [Fintype ι]
    {F : ι→Vec4→Vec4} {x : Vec4} (hF : ∀ i j,DifferentiableAt ℝ (fun z=>F i z j) x) :
    nativeDivergence4 (fun z=>∑ i,F i z) x=∑ i,nativeDivergence4 (F i) x := by
  unfold nativeDivergence4
  simp_rw [piLp_sum_apply,fderiv_fun_sum (fun i _=>hF i _),_root_.sum_apply]
  exact Finset.sum_comm

lemma nativeWeightedVectorDivergence_product4
    {μ p : Vec4→ℝ} {X : Vec4→Vec4} {x : Vec4}
    (hμ : DifferentiableAt ℝ μ x) (hp : DifferentiableAt ℝ p x)
    (hX : DifferentiableAt ℝ X x) (hn : μ x≠0) :
    nativeWeightedVectorDivergence4 μ (fun z=>p z • X z) x=
      fderiv ℝ p x (X x)+p x*nativeWeightedVectorDivergence4 μ X x := by
  unfold nativeWeightedVectorDivergence4
  have he : (fun z=>μ z • (p z • X z))=fun z=>p z • (μ z • X z) := by
    funext z
    rw [smul_smul,smul_smul,mul_comm]
  rw [he,nativeDivergence_density_mul4 (Z:=fun z=>μ z • X z) hp (fun i=>(proj4CLM i).differentiableAt.comp x (hμ.smul hX)),
    map_smul,smul_eq_mul]
  field_simp [hn]

/-- Genuine local weighted Green product rule. The spin endomorphism
cancels in the real fibre metric; the only integration boundary
is the divergence of an ordinary ambient vector field. -/
theorem nativeBundleDivergence_inner4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Vec4→ℝ) (X : ι→Vec4→Vec4) (A : ι→Vec4→E→L[ℝ]E)
    (F : ι→Vec4→E) (v : Vec4→E) {x : Vec4}
    (hμ : DifferentiableAt ℝ μ x) (hX : ∀ i,DifferentiableAt ℝ (X i) x)
    (hF : ∀ i,DifferentiableAt ℝ (F i) x) (hv : DifferentiableAt ℝ v x)
    (hn : μ x≠0) (hA : ∀ i (p q : E),⟪A i x p,q⟫_ℝ+⟪p,A i x q⟫_ℝ=0) :
    nativeDivergence4 (fun z=>μ z • ∑ i,⟪F i z,v z⟫_ℝ • X i z) x=
      μ x*(⟪nativeBundleDivergence4 μ X A F x,v x⟫_ℝ+
        ∑ i,⟪F i x,nativeBundleDirectional4 (X i) (A i) v x⟫_ℝ) := by
  let p:=fun i z=>⟪F i z,v z⟫_ℝ
  have hp (i : ι) : DifferentiableAt ℝ (p i) x := (hF i).inner ℝ hv
  have he : (fun z=>μ z • ∑ i,p i z • X i z)=(fun z=>∑ i,p i z • (μ z • X i z)) := by
    funext z
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _=>by rw [smul_smul,smul_smul,mul_comm]
  change nativeDivergence4 (fun z=>μ z • ∑ i,p i z • X i z) x=_
  rw [he,nativeDivergence_sum4 (F:=fun i z=>p i z • (μ z • X i z)) (fun i j=>(proj4CLM j).differentiableAt.comp x ((hp i).smul (hμ.smul (hX i))))]
  have h (i : ι) : nativeDivergence4 (fun z=>p i z • (μ z • X i z)) x=
      μ x*(⟪nativeBundleDirectional4 (X i) (A i) (F i) x,v x⟫_ℝ+
        nativeWeightedVectorDivergence4 μ (X i) x*p i x+
        ⟪F i x,nativeBundleDirectional4 (X i) (A i) v x⟫_ℝ) := by
    rw [nativeDivergence_density_mul4 (Z:=fun z=>μ z • X i z) (hp i) (fun j=>(proj4CLM j).differentiableAt.comp x (hμ.smul (hX i))),
      map_smul,smul_eq_mul,nativeBundleDirectional_inner4 (X i) (A i) (hF i) hv (hA i)]
    unfold nativeWeightedVectorDivergence4
    field_simp [hn]
    <;> ring
  simp_rw [h]
  unfold nativeBundleDivergence4
  simp only [sum_inner,inner_add_left,real_inner_smul_left,Finset.sum_add_distrib,←Finset.mul_sum,p]
  ring

/-- Compactly supported flux can be integrated over the full signed
shell without a coordinate-axis boundary. This form is directly
usable in the pointwise Rellich identity for the actual tensor
operator. -/
theorem nativeBundleDivergence_integrated_inner4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : CompactT2HorizonShell3) (X : ι→Vec4→Vec4) (A : ι→Vec4→E→L[ℝ]E)
    (F : ι→Vec4→E) (v : Vec4→E)
    (hX : ∀ i,ContDiffOn ℝ 1 (X i) (nativeSignedShell4 S))
    (hF : ∀ i,ContDiffOn ℝ 1 (F i) (nativeSignedShell4 S))
    (hv : ContDiffOn ℝ 1 v (nativeSignedShell4 S))
    (hc : HasCompactSupport v) (hs : tsupport v⊆nativeSignedShell4 S)
    (hA : ∀ x∈nativeSignedShell4 S,∀ i (p q : E),⟪A i x p,q⟫_ℝ+⟪p,A i x q⟫_ℝ=0)
    (hOff : ∀ x∉tsupport v,∀ i,nativeBundleDirectional4 (X i) (A i) v x=0) :
    (∫ x,nativeLogDensity4 S x*(⟪nativeBundleDivergence4 (nativeLogDensity4 S) X A F x,v x⟫_ℝ+
      ∑ i,⟪F i x,nativeBundleDirectional4 (X i) (A i) v x⟫_ℝ))=0 := by
  let U:=nativeSignedShell4 S
  let μ:=nativeLogDensity4 S
  let G:=fun z=>∑ i,⟪F i z,v z⟫_ℝ • X i z
  have hG : ContDiffOn ℝ 1 G U := ContDiffOn.sum fun i _=>((hF i).inner ℝ hv).smul (hX i)
  have hGs : tsupport G⊆tsupport v := nativeTsupport_of_zero_off4 fun x hx=>by
    simp [G,image_eq_zero_of_notMem_tsupport hx]
  have hGc : HasCompactSupport G := nativeCompactSupport_of_tsupport4 hc hGs
  have hz := nativeLogDensity_integrated_flux4 S G hG hGc (hGs.trans hs)
  have he (x : Vec4) : nativeDivergence4 (fun z=>μ z • G z) x=
      μ x*(⟪nativeBundleDivergence4 μ X A F x,v x⟫_ℝ+
        ∑ i,⟪F i x,nativeBundleDirectional4 (X i) (A i) v x⟫_ℝ) := by
    by_cases hx : x∈U
    · have hu := (nativeSignedShell_open4 S).mem_nhds hx
      exact nativeBundleDivergence_inner4 μ X A F v
        (((nativeLogDensity_smooth4 S).contDiffAt hu).differentiableAt (by simp))
        (fun i=>((hX i).contDiffAt hu).differentiableAt (by simp))
        (fun i=>((hF i).contDiffAt hu).differentiableAt (by simp))
        ((hv.contDiffAt hu).differentiableAt (by simp))
        (nativeLogDensity_pos4 S hx).ne' (hA x hx)
    · have hn : x∉tsupport v := fun h=>hx (hs h)
      have h0 (i : Fin 4) : x∉tsupport (fun z=>(μ z • G z) i) := by
        intro h
        exact hn ((nativeTsupport_of_zero_off4 (f:=v) (g:=fun z=>(μ z • G z) i)
          fun z hz=>by have he:=image_eq_zero_of_notMem_tsupport (fun hp=>hz (hGs hp)); rw [he,smul_zero]; rfl) h)
      unfold nativeDivergence4
      simp only [fderiv_of_notMem_tsupport ℝ (h0 _),_root_.zero_apply,Finset.sum_const_zero,
        image_eq_zero_of_notMem_tsupport hn,inner_zero_right,hOff x hn,add_zero,mul_zero]
  change (∫ x,nativeDivergence4 (fun z=>μ z • G z) x)=0 at hz
  simpa only [he] using hz

lemma nativeBundleDirectional_zero_off4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Vec4→Vec4) (A : Vec4→E→L[ℝ]E) {f : Vec4→E} {x : Vec4} (hx : x∉tsupport f) :
    nativeBundleDirectional4 X A f x=0 := by
  unfold nativeBundleDirectional4
  rw [fderiv_of_notMem_tsupport ℝ hx,_root_.zero_apply,image_eq_zero_of_notMem_tsupport hx,map_zero,add_zero]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

