/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostMetricSmooth5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeStationaryDivergence5

@[expose] public noncomputable section

open Finset Filter Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- Smoothness plus flatness of the first actual generator-time
derivative. This class is closed under the coefficient algebra. -/
structure NativeTimeJetFlat5 (S : CompactT2HorizonShell3) (f : Vec5→ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f S.collarDomain5
  flat : AmbientFlat5 S.collarDomain5 S.horizonSet5 (pderiv5 0 f)

namespace NativeTimeJetFlat5
variable {S : CompactT2HorizonShell3} {f g : Vec5→ℝ}

lemma stationary (hf : ContDiffOn ℝ ∞ f S.collarDomain5)
    (he : ∀ t : ℝ,∀ z∈S.collarDomain5,f (z+t • basisVec5 0)=f z) :
    NativeTimeJetFlat5 S f := by
  refine ⟨hf,?_⟩
  have hz : AmbientFlat5 S.collarDomain5 S.horizonSet5 (fun _=>0) :=
    ⟨contDiffOn_const,fun x _ L=>iterPderiv5_const L x⟩
  exact hz.congr_on S.isOpen_collarDomain5 (fun _ h=>h.1) fun x hx=>(pderiv5_stationary_zero5 hf he hx).symm

lemma const (S : CompactT2HorizonShell3) (c : ℝ) : NativeTimeJetFlat5 S (fun _=>c) :=
  stationary contDiffOn_const fun _ _ _=>rfl

lemma add (hf : NativeTimeJetFlat5 S f) (hg : NativeTimeJetFlat5 S g) :
    NativeTimeJetFlat5 S (fun z=>f z+g z) := by
  refine ⟨hf.smooth.add hg.smooth,?_⟩
  apply (hf.flat.add S.isOpen_collarDomain5 (fun _ h=>h.1) hg.flat).congr_on S.isOpen_collarDomain5
    (fun _ h=>h.1)
  intro x hx
  exact (pderiv5_add (((hf.smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp)))
    (((hg.smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp))) 0).symm

lemma mul (hf : NativeTimeJetFlat5 S f) (hg : NativeTimeJetFlat5 S g) :
    NativeTimeJetFlat5 S (fun z=>f z*g z) := by
  refine ⟨hf.smooth.mul hg.smooth,?_⟩
  have h₁ := hf.flat.mul_right S.isOpen_collarDomain5 (fun _ h=>h.1) hg.smooth
  have h₂ := hg.flat.mul_left S.isOpen_collarDomain5 (fun _ h=>h.1) hf.smooth
  apply (h₁.add S.isOpen_collarDomain5 (fun _ h=>h.1) h₂).congr_on S.isOpen_collarDomain5
    (fun _ h=>h.1)
  intro x hx
  exact (pderiv5_mul (((hf.smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp)))
    (((hg.smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp))) 0).symm

lemma sum {ι : Type*} {F : ι→Vec5→ℝ} (s : Finset ι)
    (hF : ∀ i∈s,NativeTimeJetFlat5 S (F i)) :
    NativeTimeJetFlat5 S (fun z=>∑ i∈s,F i z) := by
  refine ⟨ContDiffOn.sum fun i hi=>(hF i hi).smooth,?_⟩
  apply (AmbientFlat5.sum S.isOpen_collarDomain5 (fun _ h=>h.1) s (fun i hi=>(hF i hi).flat)).congr_on
    S.isOpen_collarDomain5 (fun _ h=>h.1)
  intro x hx
  exact (pderiv5_sum s (fun i hi=>(((hF i hi).smooth.contDiffAt
    (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp))) 0).symm

end NativeTimeJetFlat5

lemma nativeBoostNormal_smooth5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (w : Vec5) :
    ContDiffOn ℝ ∞ (fun z=>boostNormalCoeff5 S g z w) S.collarDomain5 := by
  have hT : ContDiffOn ℝ ∞ (fun z=>boostTangent4 S z w) S.collarDomain5 := by
    unfold boostTangent4
    simp_rw [←tangentProj4CLM_apply]
    exact ((tangentProj4CLM_smooth S).comp contDiff_proj4.contDiffOn fun _ hx=>hx).clm_apply contDiffOn_const
  have hΓ:=contDiffOn_collingFactor5 D
  have hν := S.contDiffOn_gradR4.comp contDiff_proj4.contDiffOn (show MapsTo proj4 S.collarDomain5 S.U_shell from fun _ h=>h)
  have hdΓ := ((contDiffOn_collingFactor4 D).fderiv_of_isOpen S.isOpen_shell (by simp)).comp
    contDiff_proj4.contDiffOn (show MapsTo proj4 S.collarDomain5 S.U_shell from fun _ h=>h)
  exact (hΓ.mul (hν.inner ℝ contDiffOn_const)).add (hdΓ.clm_apply hT)

lemma nativeBoostTangentCoord_timeFlat5 (S : CompactT2HorizonShell3) (w : Vec5) (i : Fin 5) :
    NativeTimeJetFlat5 S (fun z=>(embed4_5 0 (boostTangent4 S z w)) i) := by
  have hT : ContDiffOn ℝ ∞ (fun z=>boostTangent4 S z w) S.collarDomain5 := by
    unfold boostTangent4
    simp_rw [←tangentProj4CLM_apply]
    exact ((tangentProj4CLM_smooth S).comp contDiff_proj4.contDiffOn fun _ hx=>hx).clm_apply contDiffOn_const
  apply NativeTimeJetFlat5.stationary
    ((proj5CLM i).contDiff.comp_contDiffOn (embedSection_smooth.comp_contDiffOn hT))
  intro t z _
  unfold boostTangent4
  simp only [Function.comp_apply,proj4_time_translation]

/-- The actual extended boost metric retains every vanishing
generator-time jet, despite dividing by powers of the horizon
defining function in its original construction. -/
theorem nativeBoostMetricExtension_timeFlat5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (i j : Fin 5) :
    NativeTimeJetFlat5 S (fun x=>nativeBoostMetricExtension5 S g A B x i j) := by
  obtain ⟨hA',hB'⟩ := native_boost_quotient_time_flat5 D hAs hBs hA hB
  have hAf : NativeTimeJetFlat5 S A := ⟨hAs,hA'⟩
  have hBf (i : Fin 4) : NativeTimeJetFlat5 S (B i) := ⟨hBs i,hB' i⟩
  have hgf (i j : Fin 5) : NativeTimeJetFlat5 S (fun z=>g z i j) :=
    ⟨D.vacuum.smooth i j,nativeMetric_time_flat5 D.toFiveDimJetHorizonCollarData i j⟩
  have hN (w : Vec5) : NativeTimeJetFlat5 S (fun z=>boostNormalCoeff5 S g z w) := by
    apply NativeTimeJetFlat5.stationary (nativeBoostNormal_smooth5 D w)
    intro t z _
    unfold boostNormalCoeff5 collingFactor5 boostTangent4
    rw [proj4_time_translation]
  have hM (w : Vec5) : NativeTimeJetFlat5 S (fun z=>boostMixedCoeff5 B z w) :=
    NativeTimeJetFlat5.sum univ fun a _=>(NativeTimeJetFlat5.const S (proj4 w a)).mul (hBf a)
  have hγ (u v : Vec5) : NativeTimeJetFlat5 S (fun z=>bilinForm5 (g z)
      (embed4_5 0 (boostTangent4 S z u)) (embed4_5 0 (boostTangent4 S z v))) :=
    NativeTimeJetFlat5.sum univ fun a _=>NativeTimeJetFlat5.sum univ fun b _=>
      ((hgf a b).mul (nativeBoostTangentCoord_timeFlat5 S u a)).mul (nativeBoostTangentCoord_timeFlat5 S v b)
  unfold nativeBoostMetricExtension5 boostMetricExtensionPair5
  exact ((((NativeTimeJetFlat5.const S _).mul hAf).add
    ((NativeTimeJetFlat5.const S _).mul ((hM (basisVec5 j)).add (hN (basisVec5 j))))).add
    ((NativeTimeJetFlat5.const S _).mul ((hM (basisVec5 i)).add (hN (basisVec5 i))))).add
    (hγ (basisVec5 i) (basisVec5 j))

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
