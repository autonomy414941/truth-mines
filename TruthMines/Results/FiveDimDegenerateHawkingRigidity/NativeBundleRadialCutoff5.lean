/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBundleConjugation5

@[expose] public noncomputable section

open Filter Finset Function Set
open scoped ContDiff BigOperators Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- Exact product with a radial cutoff, including the twice
differentiated transition terms. The cutoff may vanish, so this
identity does not divide by its value or introduce a false hypothesis
on the inner and outer transition bands. -/
theorem nativeBundleWave_radialCutoff4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Vec4} (hU : IsOpen U)
    {μ χ dχ : Vec4→ℝ} {M : Vec4→ι→ι→ℝ}
    {V : ι→Vec4→Vec4} {A : ι→Vec4→E→L[ℝ]E} {n : ι→Vec4→ℝ}
    {u : Vec4→E} {x : Vec4} (hx : x∈U)
    (hμ : DifferentiableAt ℝ μ x) (hdχ : DifferentiableAt ℝ dχ x)
    (hM : ∀ i j,DifferentiableAt ℝ (fun z=>M z i j) x) (hn : ∀ i,DifferentiableAt ℝ (n i) x)
    (hV : ∀ i,DifferentiableAt ℝ (V i) x) (hS : ∀ i j,M x i j=M x j i)
    (hu : ∀ z∈U,DifferentiableAt ℝ u z)
    (hz : ∀ i,DifferentiableAt ℝ (nativeBundleDirectional4 (V i) (A i) u) x)
    (hχ : ∀ z∈U,DifferentiableAt ℝ χ z)
    (hgrad : ∀ z∈U,∀ i,fderiv ℝ χ z (V i z)=dχ z*n i z)
    (hμ0 : μ x≠0) (ddχ : ℝ) (hRate : ∀ i,fderiv ℝ dχ x (V i x)=ddχ*n i x) :
    let c:=fun i z=>∑ j,M z i j*n j z
    let H:=∑ i,c i x*n i x
    let W:=nativeBundleMultiplierBase4 V c
    let K:=nativeBundleMultiplierSpin4 A c
    let F:=nativeBundleMetricFlux4 M (fun i=>nativeBundleDirectional4 (V i) (A i) u)
    let Fχ:=nativeBundleMetricFlux4 M (fun i=>nativeBundleDirectional4 (V i) (A i) (fun z=>χ z • u z))
    nativeBundleDivergence4 μ V A Fχ x=
      χ x • nativeBundleDivergence4 μ V A F x+
      (2*dχ x) • nativeBundleDirectional4 W K u x+
      (ddχ*H+dχ x*nativeWeightedVectorDivergence4 μ W x) • u x := by
  intro c H W K F Fχ
  let C:=fun i z=>c i z • u z
  have hc (i : ι) : DifferentiableAt ℝ (c i) x :=
    DifferentiableAt.fun_sum fun j _=>(hM i j).fun_mul (hn j)
  have hF (i : ι) : DifferentiableAt ℝ (F i) x :=
    DifferentiableAt.fun_sum fun j _=>(hM i j).smul (hz j)
  have hC (i : ι) : DifferentiableAt ℝ (C i) x:=(hc i).smul (hu x hx)
  have hFχ (i : ι) : Fχ i=ᶠ[𝓝 x] fun y=>χ y • F i y+dχ y • C i y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    unfold Fχ F nativeBundleMetricFlux4 C c
    simp only [nativeBundleDirectional_smul4 _ _ (hχ y hy) (hu y hy),hgrad y hy,smul_add,
      Finset.sum_add_distrib,Finset.smul_sum,smul_smul,Finset.sum_smul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _=>by congr 1; ring
    · exact Finset.sum_congr rfl fun j _=>by congr 1; ring
  have h₁ : (∑ i,n i x • F i x)=nativeBundleDirectional4 W K u x := by
    rw [nativeBundleMultiplier_directional4]
    unfold F nativeBundleMetricFlux4 c
    simp only [Finset.smul_sum,Finset.sum_smul,smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by rw [hS]; congr 1; ring
  have h₂ : (∑ i,n i x • C i x)=H • u x := by
    unfold C H
    simp only [smul_smul,Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _=>by congr 1; ring
  have hs₁ : (∑ i,fderiv ℝ χ x (V i x) • F i x)=dχ x • nativeBundleDirectional4 W K u x := by
    simp only [hgrad x hx,mul_smul,←Finset.smul_sum]
    rw [h₁]
  have hs₂ : (∑ i,fderiv ℝ dχ x (V i x) • C i x)=(ddχ*H) • u x := by
    simp only [hRate,mul_smul,←Finset.smul_sum]
    rw [h₂,smul_smul]
  have hχF (i : ι) : DifferentiableAt ℝ (fun y=>χ y • F i y) x := (hχ x hx).smul (hF i)
  have hdχC (i : ι) : DifferentiableAt ℝ (fun y=>dχ y • C i y) x := hdχ.smul (hC i)
  rw [nativeBundleDivergence_congr_nhds4 μ V A hFχ,
    nativeBundleDivergence_add4 μ V A hχF hdχC,
    nativeBundleDivergence_smul4 μ V A (hχ x hx) hF,
    nativeBundleDivergence_smul4 μ V A hdχ hC,hs₁,hs₂,
    show nativeBundleDivergence4 μ V A C x=_ from nativeBundleMultiplier_divergence4 A hμ hV hc (hu x hx) hμ0]
  simp only [smul_add,smul_smul,add_smul,two_mul]
  abel

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

