/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBundleRellichIdentity5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

def nativeBundleMultiplierBase4 {ι : Type*} [Fintype ι]
    (V : ι→Vec4→Vec4) (c : ι→Vec4→ℝ) (x : Vec4) : Vec4 :=
  ∑ i,c i x • V i x

def nativeBundleMultiplierSpin4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ι→Vec4→E→L[ℝ]E) (c : ι→Vec4→ℝ) (x : Vec4) : E→L[ℝ]E :=
  ∑ i,c i x • A i x

lemma nativeBundleMultiplier_directional4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : ι→Vec4→Vec4) (A : ι→Vec4→E→L[ℝ]E) (c : ι→Vec4→ℝ)
    (u : Vec4→E) (x : Vec4) :
    nativeBundleDirectional4 (nativeBundleMultiplierBase4 V c) (nativeBundleMultiplierSpin4 A c) u x=
      ∑ i,c i x • nativeBundleDirectional4 (V i) (A i) u x := by
  unfold nativeBundleDirectional4 nativeBundleMultiplierBase4 nativeBundleMultiplierSpin4
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_add,Finset.sum_add_distrib]

lemma nativeBundleMultiplier_skew4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : ι→Vec4→E→L[ℝ]E) (c : ι→Vec4→ℝ) (x : Vec4)
    (hA : ∀ i (u v : E),⟪A i x u,v⟫_ℝ+⟪u,A i x v⟫_ℝ=0) (u v : E) :
    ⟪nativeBundleMultiplierSpin4 A c x u,v⟫_ℝ+
      ⟪u,nativeBundleMultiplierSpin4 A c x v⟫_ℝ=0 := by
  unfold nativeBundleMultiplierSpin4
  simp only [_root_.sum_apply,_root_.smul_apply,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,←Finset.sum_add_distrib,←mul_add,hA,mul_zero,Finset.sum_const_zero]

lemma nativeBundleDivergence_smul4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Vec4→ℝ) (V : ι→Vec4→Vec4) (A : ι→Vec4→E→L[ℝ]E)
    {F : ι→Vec4→E} {p : Vec4→ℝ} {x : Vec4}
    (hp : DifferentiableAt ℝ p x) (hF : ∀ i,DifferentiableAt ℝ (F i) x) :
    nativeBundleDivergence4 μ V A (fun i y=>p y • F i y) x=
      p x • nativeBundleDivergence4 μ V A F x+
      ∑ i,fderiv ℝ p x (V i x) • F i x := by
  unfold nativeBundleDivergence4
  rw [Finset.smul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [nativeBundleDirectional_smul4 (V i) (A i) hp (hF i),smul_add,smul_smul,smul_smul,mul_comm (p x)]
  abel

lemma nativeBundleDivergence_add4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Vec4→ℝ) (V : ι→Vec4→Vec4) (A : ι→Vec4→E→L[ℝ]E)
    {F G : ι→Vec4→E} {x : Vec4}
    (hF : ∀ i,DifferentiableAt ℝ (F i) x) (hG : ∀ i,DifferentiableAt ℝ (G i) x) :
    nativeBundleDivergence4 μ V A (fun i y=>F i y+G i y) x=
      nativeBundleDivergence4 μ V A F x+nativeBundleDivergence4 μ V A G x := by
  unfold nativeBundleDivergence4
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _=>?_
  unfold nativeBundleDirectional4
  rw [fderiv_fun_add (hF i) (hG i),_root_.add_apply,map_add,smul_add]
  abel

lemma nativeBundleDivergence_congr_nhds4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Vec4→ℝ) (V : ι→Vec4→Vec4) (A : ι→Vec4→E→L[ℝ]E)
    {F G : ι→Vec4→E} {x : Vec4} (h : ∀ i,F i=ᶠ[𝓝 x] G i) :
    nativeBundleDivergence4 μ V A F x=nativeBundleDivergence4 μ V A G x := by
  unfold nativeBundleDivergence4 nativeBundleDirectional4
  refine Finset.sum_congr rfl fun i _=>?_
  rw [(h i).fderiv_eq,(h i).eq_of_nhds]

lemma nativeBundleMultiplier_divergence4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Vec4→ℝ} {V : ι→Vec4→Vec4} (A : ι→Vec4→E→L[ℝ]E)
    {c : ι→Vec4→ℝ} {u : Vec4→E} {x : Vec4}
    (hμ : DifferentiableAt ℝ μ x) (hV : ∀ i,DifferentiableAt ℝ (V i) x)
    (hc : ∀ i,DifferentiableAt ℝ (c i) x) (hu : DifferentiableAt ℝ u x) (hμ0 : μ x≠0) :
    nativeBundleDivergence4 μ V A (fun i y=>c i y • u y) x=
      nativeBundleDirectional4 (nativeBundleMultiplierBase4 V c) (nativeBundleMultiplierSpin4 A c) u x+
        nativeWeightedVectorDivergence4 μ (nativeBundleMultiplierBase4 V c) x • u x := by
  have hdiv : nativeWeightedVectorDivergence4 μ (nativeBundleMultiplierBase4 V c) x=
      ∑ i,(fderiv ℝ (c i) x (V i x)+c i x*nativeWeightedVectorDivergence4 μ (V i) x) := by
    change nativeDivergence4 (fun y=>μ y • ∑ i,c i y • V i y) x/μ x=_
    simp_rw [Finset.smul_sum]
    rw [nativeDivergence_sum4 (F:=fun i y=>μ y • (c i y • V i y))
      (fun i j=>(proj4CLM j).differentiableAt.comp x (hμ.smul ((hc i).smul (hV i)))),Finset.sum_div]
    exact Finset.sum_congr rfl fun i _=>nativeWeightedVectorDivergence_product4 hμ (hc i) (hV i) hμ0
  rw [nativeBundleMultiplier_directional4,hdiv,Finset.sum_smul,←Finset.sum_add_distrib]
  unfold nativeBundleDivergence4
  refine Finset.sum_congr rfl fun i _=>?_
  rw [nativeBundleDirectional_smul4 (V i) (A i) (hc i) hu,add_smul,smul_smul,mul_comm (nativeWeightedVectorDivergence4 μ (V i) x)]
  abel

/-- Exact conjugation of the actual divergence-form bundle
wave by a scalar radial weight. The multiplier is the inverse
metric applied to the logarithmic radial covector. -/
theorem nativeBundleWave_conjugation4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Vec4} (hU : IsOpen U)
    {μ p lam : Vec4→ℝ} {M : Vec4→ι→ι→ℝ}
    {V : ι→Vec4→Vec4} {A : ι→Vec4→E→L[ℝ]E} {n : ι→Vec4→ℝ}
    {u : Vec4→E} {x : Vec4} (hx : x∈U)
    (hμ : DifferentiableAt ℝ μ x) (hlam : DifferentiableAt ℝ lam x)
    (hM : ∀ i j,DifferentiableAt ℝ (fun z=>M z i j) x) (hn : ∀ i,DifferentiableAt ℝ (n i) x)
    (hV : ∀ i,DifferentiableAt ℝ (V i) x)
    (hS : ∀ i j,M x i j=M x j i)
    (hu : ∀ z∈U,DifferentiableAt ℝ u z)
    (hz : ∀ i,DifferentiableAt ℝ (nativeBundleDirectional4 (V i) (A i) u) x)
    (hgrad : ∀ z∈U,∀ i,fderiv ℝ p z (V i z)=p z*lam z*n i z)
    (hpDiff : ∀ z∈U,DifferentiableAt ℝ p z)
    (hμ0 : μ x≠0) (r : ℝ)
    (hRate : ∀ i,fderiv ℝ lam x (V i x)=r*n i x) :
    let c:=fun i z=>∑ j,M z i j*n j z
    let H:=∑ i,c i x*n i x
    let W:=nativeBundleMultiplierBase4 V c
    let K:=nativeBundleMultiplierSpin4 A c
    let F:=nativeBundleMetricFlux4 M (fun i=>nativeBundleDirectional4 (V i) (A i) u)
    let Fp:=nativeBundleMetricFlux4 M (fun i=>nativeBundleDirectional4 (V i) (A i) (fun z=>p z • u z))
    nativeBundleDivergence4 μ V A Fp x=
      p x • (nativeBundleDivergence4 μ V A F x+
        (2*lam x) • nativeBundleDirectional4 W K u x+
        (lam x^2*H+r*H+lam x*nativeWeightedVectorDivergence4 μ W x) • u x) := by
  intro c H W K F Fp
  have hc (i : ι) : DifferentiableAt ℝ (c i) x :=
    DifferentiableAt.fun_sum fun j _=>(hM i j).fun_mul (hn j)
  have hF (i : ι) : DifferentiableAt ℝ (F i) x :=
    DifferentiableAt.fun_sum fun j _=>(hM i j).smul (hz j)
  let C:=fun i z=>c i z • u z
  have hC (i : ι) : DifferentiableAt ℝ (C i) x:=(hc i).smul (hu x hx)
  have he (i : ι) : Fp i=ᶠ[𝓝 x] fun z=>p z • (F i z+lam z • C i z) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    unfold Fp F nativeBundleMetricFlux4
    simp only [nativeBundleDirectional_smul4 _ _ (hpDiff z hz) (hu z hz),hgrad z hz,
      smul_add,Finset.sum_add_distrib,Finset.smul_sum,smul_smul,C,c,Finset.sum_smul]
    conv_lhs=>rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _=>by congr 1; ring
    · exact Finset.sum_congr rfl fun j _=>by congr 1; ring
  have h1 : (∑ i,n i x • F i x)=nativeBundleDirectional4 W K u x := by
    rw [nativeBundleMultiplier_directional4]
    unfold F nativeBundleMetricFlux4 c
    simp only [Finset.smul_sum,Finset.sum_smul,smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by rw [hS]; congr 1; ring
  have h2 : (∑ i,n i x • C i x)=H • u x := by
    unfold C H
    simp only [smul_smul,Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _=>by congr 1; ring
  have h3 :
      (∑ i,fderiv ℝ p x (V i x) • (F i x+lam x • C i x))=
      (p x*lam x) • nativeBundleDirectional4 W K u x+(p x*lam x^2*H) • u x := by
    have he (i : ι) :
      fderiv ℝ p x (V i x) • (F i x+lam x • C i x)=
        (p x*lam x) • (n i x • F i x)+(p x*lam x^2) • (n i x • C i x) := by
      rw [hgrad x hx]
      module
    simp only [he,Finset.sum_add_distrib,←Finset.smul_sum]
    rw [h1,h2,smul_smul]
  have h4 : (∑ i,fderiv ℝ lam x (V i x) • C i x)=(r*H) • u x := by
    have hh (i : ι) : fderiv ℝ lam x (V i x) • C i x=r • (n i x • C i x) := by
      rw [hRate]
      module
    simp only [hh,←Finset.smul_sum]
    rw [h2,smul_smul]
  have hLC (i : ι) : DifferentiableAt ℝ (fun z=>lam z • C i z) x:=hlam.smul (hC i)
  have hFC (i : ι) : DifferentiableAt ℝ (fun z=>F i z+lam z • C i z) x:=(hF i).add (hLC i)
  rw [nativeBundleDivergence_congr_nhds4 μ V A he,nativeBundleDivergence_smul4 μ V A (hpDiff x hx) hFC,
    nativeBundleDivergence_add4 μ V A hF hLC,nativeBundleDivergence_smul4 μ V A hlam hC,
    nativeBundleMultiplier_divergence4 A hμ hV hc (hu x hx) hμ0,h3,h4]
  module

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
