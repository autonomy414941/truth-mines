/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingMetricPair5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingRotationCLM5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

def ambientBCLM (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) : Grad4 :=
  ∑ i : Fin 4,ambientBcoeff S g q i • proj4CLM i

def ambientTangentB (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) : Grad4 :=
  (ambientBCLM S g q).comp (tangentProj4CLM S q)

lemma ambientBCLM_pair (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.U_shell) (v : Vec4) : ambientBCLM S g q v=ambientRescaledTwistPair S g q v := by
  rw [ambientBcoeff_pair D.vacuum hq]
  simp only [ambientBCLM,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma ambientTangentB_smooth (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ambientTangentB S g) S.U_shell := by
  have hB : ContDiffOn ℝ (⊤ : ℕ∞) (ambientBCLM S g) S.U_shell :=
    ContDiffOn.sum fun i _ => (ambientBcoeff_smooth D.vacuum i).smul contDiffOn_const
  exact hB.clm_comp (tangentProj4CLM_smooth S)

lemma ambientTangentB_pair (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.U_shell) {v : Vec4}
    (hv : @inner ℝ Vec4 _ (S.gradR4 q) v=0) :
    ambientTangentB S g q v=ambientRescaledTwistPair S g q v := by
  unfold ambientTangentB
  rw [ContinuousLinearMap.comp_apply,tangentProj4CLM_fixed S hv,ambientBCLM_pair D hq]

lemma ambientTangentB_belt (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) (i : Fin 3) :
    ambientTangentB S g (sectionChartPoint S x) (sectionChartTangent S x i)=rescaledTwist S g x i := by
  rw [ambientTangentB_pair D (sectionChartPoint_mem S hx).1 (sectionChartTangent_orth S hx i),
    ambientRescaledTwist_eq_belt D hx i]

lemma tangentCovector_ext_belt (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) {A B : Grad4}
    (hA : A (S.gradR4 (sectionChartPoint S x))=0) (hB : B (S.gradR4 (sectionChartPoint S x))=0)
    (h : ∀ i : Fin 3,A (sectionChartTangent S x i)=B (sectionChartTangent S x i)) : A=B := by
  have he (i : Fin 4) : A (chart4Col S (embedBelt3_4CLM x) i)=B (chart4Col S (embedBelt3_4CLM x) i) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [chart4Col_zero S hx,hA,hB]
    · rw [chart4Col_tangent S hx,h]
  ext v
  obtain ⟨c,hc⟩ := chart4Col_section_span D hx v
  rw [hc,map_sum,map_sum]
  simp_rw [map_smul,he]

theorem ambientRescaledTwist_torus_invariant (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) {q : Vec4} (hq : q∈S.crossSectionSet3)
    (a b : ℝ) {v : Vec4} (hv : @inner ℝ Vec4 _ (S.gradR4 q) v=0) :
    ambientRescaledTwistPair S g (rotT2_4 a b q) (rotT2_4 a b v)=ambientRescaledTwistPair S g q v := by
  let F := fun q => (ambientTangentB S g (rotT2_4 a b q)).comp (rotationCLM a b)
  have hR : ContDiff ℝ (⊤ : ℕ∞) (rotT2_4 a b) := by
    rw [←funext (rotationCLM_apply a b)]
    exact (rotationCLM a b).contDiff
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) F S.U_shell :=
    ((ambientTangentB_smooth D).comp hR.contDiffOn
      (fun _ h => S.rot_invariant_shell a b h)).clm_comp contDiffOn_const
  have hnorm (q : Vec4) (hq : q∈S.U_shell) : ambientTangentB S g q (S.gradR4 q)=0 := by
    unfold ambientTangentB
    rw [ContinuousLinearMap.comp_apply,tangentProj4CLM_normal S hq,map_zero]
  have he : ∀ x∈beltDomain3, F (sectionChartPoint S x)=ambientTangentB S g (sectionChartPoint S x) := by
    intro x hx
    have hq := sectionChartPoint_mem S hx
    apply tangentCovector_ext_belt D hx
    · unfold F
      rw [ContinuousLinearMap.comp_apply,rotationCLM_apply,←S.gradR4_rotT2_4 _ _ hq.1,
        hnorm _ (S.rot_invariant_shell a b hq.1)]
    · exact hnorm _ hq.1
    · intro i
      unfold F
      rw [ContinuousLinearMap.comp_apply,rotationCLM_apply,sectionChartPoint_rot,sectionChartTangent_rot S hx,
        ambientTangentB_belt D (shiftBelt_mem hx a b),ambientTangentB_belt D hx]
      exact rescaledTwist_angularInvariant D hΩ₁ hIrr i x hx a b
  have h := DFunLike.congr_fun (eqOn_section_of_belt hf.continuousOn (ambientTangentB_smooth D).continuousOn he q hq) v
  have hv' : @inner ℝ Vec4 _ (S.gradR4 (rotT2_4 a b q)) (rotT2_4 a b v)=0 := by
    rw [S.gradR4_rotT2_4 a b hq.1,rotT2_4_inner]; exact hv
  change ambientTangentB S g (rotT2_4 a b q) (rotationCLM a b v)=ambientTangentB S g q v at h
  rw [rotationCLM_apply,ambientTangentB_pair D (S.rot_invariant_shell a b hq.1) hv',
    ambientTangentB_pair D hq.1 hv] at h
  exact h

def ambientTangentGamma (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) : Hess4 :=
  pullHess (tangentProj4CLM S q) (hessOfEntries (spatialG4 g q))

lemma ambientTangentGamma_smooth (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ambientTangentGamma S g) S.U_shell :=
  pullHess_smooth (tangentProj4CLM_smooth S) (hessOfEntries_smooth (spatialG4_smooth D.vacuum))

lemma ambientTangentGamma_pair {q : Vec4} {u v : Vec4}
    (hu : @inner ℝ Vec4 _ (S.gradR4 q) u=0) (hv : @inner ℝ Vec4 _ (S.gradR4 q) v=0) :
    ambientTangentGamma S g q u v=bilinForm5 (g (embed4_5 0 q)) (embed4_5 0 u) (embed4_5 0 v) := by
  unfold ambientTangentGamma
  rw [pullHess_apply,tangentProj4CLM_fixed S hu,tangentProj4CLM_fixed S hv,hessOfEntries_eval,spatialG4_pair_eq]

lemma ambientTangentGamma_belt {x : Vec3} (hx : x∈beltDomain3) (i j : Fin 3) :
    ambientTangentGamma S g (sectionChartPoint S x) (sectionChartTangent S x i) (sectionChartTangent S x j)=
      S.sectionChartMetric3 g x i j := by
  rw [ambientTangentGamma_pair (sectionChartTangent_orth S hx i) (sectionChartTangent_orth S hx j)]
  have hv (c : Fin 3) : sectionChartTangent S x c=
      (WithLp.equiv 2 (Fin 4→ℝ)).symm fun k => pderiv3 c (fun w => S.chart (w 0) (w 1) (w 2) k) x := by
    ext k; exact sectionChartTangent_coord S hx c k
  rw [hv i,hv j]
  rfl

theorem old_sectionMetric_torus_invariant (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) {q : Vec4} (hq : q∈S.crossSectionSet3)
    (a b : ℝ) {u v : Vec4} (hu : @inner ℝ Vec4 _ (S.gradR4 q) u=0)
    (hv : @inner ℝ Vec4 _ (S.gradR4 q) v=0) :
    bilinForm5 (g (embed4_5 0 (rotT2_4 a b q))) (embed4_5 0 (rotT2_4 a b u)) (embed4_5 0 (rotT2_4 a b v))=
    bilinForm5 (g (embed4_5 0 q)) (embed4_5 0 u) (embed4_5 0 v) := by
  let F := fun q => pullHess (rotationCLM a b) (ambientTangentGamma S g (rotT2_4 a b q))
  have hR : ContDiff ℝ (⊤ : ℕ∞) (rotT2_4 a b) := by
    rw [←funext (rotationCLM_apply a b)]
    exact (rotationCLM a b).contDiff
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) F S.U_shell :=
    pullHess_smooth contDiffOn_const ((ambientTangentGamma_smooth D).comp hR.contDiffOn
      (fun _ h => S.rot_invariant_shell a b h))
  have hnorm1 (q : Vec4) (hq : q∈S.U_shell) : ambientTangentGamma S g q (S.gradR4 q)=0 := by
    ext v
    unfold ambientTangentGamma
    rw [pullHess_apply,tangentProj4CLM_normal S hq,map_zero]
    rfl
  have hnorm2 (q : Vec4) (hq : q∈S.U_shell) (v : Vec4) : ambientTangentGamma S g q v (S.gradR4 q)=0 := by
    unfold ambientTangentGamma
    rw [pullHess_apply,tangentProj4CLM_normal S hq,map_zero]
  have he : ∀ x∈beltDomain3, F (sectionChartPoint S x)=ambientTangentGamma S g (sectionChartPoint S x) := by
    intro x hx
    have hq := sectionChartPoint_mem S hx
    apply tangentHess_ext_belt D hx
    · ext v
      unfold F
      rw [pullHess_apply,rotationCLM_apply,←S.gradR4_rotT2_4 _ _ hq.1,hnorm1 _ (S.rot_invariant_shell a b hq.1)]
      rfl
    · intro v
      unfold F
      rw [pullHess_apply,rotationCLM_apply (a:=a) (b:=b) (v:=S.gradR4 (sectionChartPoint S x)),
        ←S.gradR4_rotT2_4 _ _ hq.1,hnorm2 _ (S.rot_invariant_shell a b hq.1)]
    · exact hnorm1 _ hq.1
    · exact hnorm2 _ hq.1
    · intro i j
      unfold F
      simp only [pullHess_apply,rotationCLM_apply]
      rw [sectionChartPoint_rot,sectionChartTangent_rot S hx,sectionChartTangent_rot S hx,
        ambientTangentGamma_belt (shiftBelt_mem hx a b),ambientTangentGamma_belt hx]
      exact sectionMetric_angularInvariant D hΩ₁ hIrr i j x hx a b
  have h := DFunLike.congr_fun (DFunLike.congr_fun
    (eqOn_section_of_belt hf.continuousOn (ambientTangentGamma_smooth D).continuousOn he q hq) u) v
  have hu' : @inner ℝ Vec4 _ (S.gradR4 (rotT2_4 a b q)) (rotT2_4 a b u)=0 := by
    rw [S.gradR4_rotT2_4 a b hq.1,rotT2_4_inner]; exact hu
  have hv' : @inner ℝ Vec4 _ (S.gradR4 (rotT2_4 a b q)) (rotT2_4 a b v)=0 := by
    rw [S.gradR4_rotT2_4 a b hq.1,rotT2_4_inner]; exact hv
  change ambientTangentGamma S g (rotT2_4 a b q) (rotationCLM a b u) (rotationCLM a b v)=ambientTangentGamma S g q u v at h
  rw [rotationCLM_apply,rotationCLM_apply,ambientTangentGamma_pair hu' hv',ambientTangentGamma_pair hu hv] at h
  exact h

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
