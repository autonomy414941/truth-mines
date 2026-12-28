/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMultiplierDecomposition5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeSliceFamily_compact_bound4 {ι : Type*} [Fintype ι]
    (S : CompactT2HorizonShell3) {f : ι→Vec4→ℝ} (hf : ∀ i,ContinuousOn (f i) S.U_shell) :
    ∃ C≥1,∀ X∈S.U_shell,|S.r_fn X|<S.r₀/2→∀ i,|f i X|≤C := by
  choose C hC hb using fun i=>nativeZeroTime_slice_compact_bound4 S (hf i)
  have hs:0≤∑ i,C i:=Finset.sum_nonneg fun i _=>hC i
  refine ⟨1+∑ i,C i,by linarith,fun X hx hr i=>?_⟩
  exact (hb i X hx hr).trans ((Finset.single_le_sum (fun k _=>hC k) (Finset.mem_univ i)).trans (by linarith))

lemma nativeSliceRadialDerivative_small4 (S : CompactT2HorizonShell3) {f : Vec4→ℝ}
    (hf : ContDiffOn ℝ ∞ f S.U_shell) :
    ∃ C≥0,∀ X∈S.U_shell,|S.r_fn X|<S.r₀/2→
      |fderiv ℝ f X (nativeEulerRadial4 S X)|≤C*|S.r_fn X| := by
  obtain ⟨C,hC,hb⟩:=nativeZeroTime_slice_compact_bound4 S
    (((hf.fderiv_of_isOpen S.isOpen_shell (by simp)).clm_apply S.contDiffOn_gradR4).continuousOn)
  refine ⟨C,hC,fun X hx hr=>?_⟩
  rw [nativeEulerRadial4,map_smul,smul_eq_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hb X hx hr) (abs_nonneg _)

lemma nativeSliceSpatialDerivative_bound4 {ι : Type*} [Fintype ι]
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {f : ι→Vec4→ℝ} (hf : ∀ i,ContDiffOn ℝ ∞ (f i) S.U_shell) :
    ∃ C≥1,∀ X∈S.U_shell,|S.r_fn X|<S.r₀/2→∀ i (j : Fin 4),
      |fderiv ℝ (f i) X (nativeReferenceSpatialDirection4 S g (basisVec4 j) X)|≤C := by
  obtain ⟨C,hC,hb⟩:=nativeSliceFamily_compact_bound4 S
    (f:=fun p : ι×Fin 4=>fun X=>fderiv ℝ (f p.1) X (nativeReferenceSpatialDirection4 S g (basisVec4 p.2) X))
    (fun p=>(((hf p.1).fderiv_of_isOpen S.isOpen_shell (by simp)).clm_apply (nativeReferenceSpatialDirection_smooth4 D _)).continuousOn)
  exact ⟨C,hC,fun X hx hr i j=>hb X hx hr (i,j)⟩

theorem nativeMultiplierMetric_derivative4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {H : Sym2Field5} (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5)
    {X : Vec4} (hx : X∈nativeSignedShell4 S) (i j : Fin 5) :
    let ρ:=calR4 S g X
    let C:=collingPosConst5 S g
    let c:=nativeMultiplierCoefficient4 S H
    let E:=nativeMultiplierCoefficientError4 S g H
    let W:=nativeBundleMultiplierBase4 (nativeReferenceBase4 S g Ω₁ Ω₂) c
    let M:=H (embed4_5 0 X)
    let a:=-collingCalibratedTorusTwist5 S g 0 0
    let b:=-collingCalibratedTorusTwist5 S g 0 1
    let J:=nativeRotationGenerator5 Ω₁ Ω₂
    let K:=nativeRotationGenerator5 a b
    let L:=nativeLieContravariantMatrix5 (nativeTorusVector5 Ω₁ Ω₂) H (embed4_5 0 X)
    let Lk:=nativeLieContravariantMatrix5 (nativeTorusVector5 a b) H (embed4_5 0 X)
    fderiv ℝ (fun y=>H (embed4_5 0 y) i j) X (W X)=
      -(c 0 X*ρ⁻¹)*((J*M-M*J) i j)-C⁻¹*((K*M-M*K) i j)+
      (fderiv ℝ (fun y=>H (embed4_5 0 y) i j) X (nativeEulerRadial4 S X)-
       (c 0 X*ρ⁻¹)*L i j-C⁻¹*Lk i j+
       ∑ l : Fin 4,E l.succ X*fderiv ℝ (fun y=>H (embed4_5 0 y) i j) X
          (nativeReferenceSpatialDirection4 S g (basisVec4 l) X)) := by
  intro ρ C c E W M a b J K L Lk
  rw [show W X=nativeEulerRadial4 S X+c 0 X • nativeReferenceBase4 S g Ω₁ Ω₂ 0 X-
      C⁻¹ • calibratedDrift4 S g X+∑ l : Fin 4,E l.succ X • nativeReferenceBase4 S g Ω₁ Ω₂ l.succ X
      from nativeMultiplierBase_decompose4 D H hx.1]
  simp only [map_add,map_sub,map_smul,map_sum,smul_eq_mul,nativeReferenceBase_zero4,nativeReferenceBase_succ4]
  rw [nativeSlicePrincipal_torus_derivative5 hH Ω₁ Ω₂ hx.1]
  have ht := nativeSlicePrincipal_torus_derivative5 hH a b hx.1 i j
  change fderiv ℝ (fun y=>H (embed4_5 0 y) i j) X (calibratedDrift4 S g X)=(K*M-M*K) i j+Lk i j at ht
  rw [ht]
  ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

