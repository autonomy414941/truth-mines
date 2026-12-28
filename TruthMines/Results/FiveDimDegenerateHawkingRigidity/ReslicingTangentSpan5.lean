/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingHessianLinear5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingSectionRotation5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma chart4Jac_section_det_ne_zero {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) :
    (chart4Jac S (embedBelt3_4CLM x)).det≠0 := by
  have hh := chart4PullbackMetric_atSection S g hx
  have h := congr_arg Matrix.det hh
  unfold chart4PullbackMetric at h
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,blockDiag13Mat4_det] at h
  intro hz
  rw [hz,zero_mul,zero_mul] at h
  exact sectionChartMetric3_det_ne_zero D hx h.symm

lemma chart4Col_section_span {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) (v : Vec4) :
    ∃ c : Fin 4→ℝ, v=∑ a : Fin 4,c a • chart4Col S (embedBelt3_4CLM x) a := by
  let J := chart4Jac S (embedBelt3_4CLM x)
  let c := J⁻¹.mulVec fun i => v i
  refine ⟨c,?_⟩
  have hh : J.mulVec c=(fun i => v i) := by
    unfold c
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (chart4Jac_section_det_ne_zero D hx)),Matrix.one_mulVec]
  ext i
  have he := congr_fun hh i
  change (∑ a : Fin 4, J i a*c a)=v i at he
  rw [←he]
  simp [Fin.sum_univ_four,chart4Col_coord S (embedBelt3_4_mem S hx)]
  ring

lemma tangentHess_ext_belt {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) {H K : Hess4}
    (hH₁ : H (S.gradR4 (sectionChartPoint S x))=0)
    (hH₂ : ∀ v, H v (S.gradR4 (sectionChartPoint S x))=0)
    (hK₁ : K (S.gradR4 (sectionChartPoint S x))=0)
    (hK₂ : ∀ v, K v (S.gradR4 (sectionChartPoint S x))=0)
    (he : ∀ a b : Fin 3, H (sectionChartTangent S x a) (sectionChartTangent S x b)=
      K (sectionChartTangent S x a) (sectionChartTangent S x b)) :
    H=K := by
  have hh (i j : Fin 4) : H (chart4Col S (embedBelt3_4CLM x) i) (chart4Col S (embedBelt3_4CLM x) j)=
      K (chart4Col S (embedBelt3_4CLM x) i) (chart4Col S (embedBelt3_4CLM x) j) := by
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · rw [chart4Col_zero S hx,hH₁,hK₁]
    · rw [chart4Col_zero S hx,hH₁,hK₁]
    · rw [chart4Col_zero S hx,hH₂,hK₂]
    · rw [chart4Col_tangent S hx,chart4Col_tangent S hx,he]
  ext u v
  change H u v=K u v
  obtain ⟨c,hc⟩ := chart4Col_section_span D hx u
  obtain ⟨d,hd⟩ := chart4Col_section_span D hx v
  rw [hc,hd]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  simp_rw [hh]

lemma section_belt_dense (S : CompactT2HorizonShell3) :
    S.crossSectionSet3⊆closure (sectionChartPoint S '' beltDomain3) := by
  intro q hq
  obtain ⟨y,hy,θ₁,_,θ₂,_,heq⟩ := S.chart_surj_section q hq.1 hq.2
  let p : ℝ→Vec4 := fun t => S.chart ((1-t)*y) θ₁ θ₂
  have hp : Continuous p := S.cont_chart.comp
    (((continuous_const.sub continuous_id).mul continuous_const).prodMk (continuous_const.prodMk continuous_const))
  have h0 : p 0=q := by simpa [p] using heq
  have hevt : ∀ᶠ t in 𝓝[>] (0:ℝ), p t∈sectionChartPoint S '' beltDomain3 := by
    have hs : Ioo (0:ℝ) 1∈𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hs] with t ht
    have hpos : 0<1-t := by linarith [ht.2]
    have hlt : 1-t<1 := by linarith [ht.1]
    have hyy : (1-t)*y∈Ioo (-1:ℝ) 1 := by
      constructor
      · have h := mul_le_mul_of_nonneg_left hy.1 hpos.le
        linarith
      · have h := mul_le_mul_of_nonneg_left hy.2 hpos.le
        linarith
    exact ⟨mkVec3 ((1-t)*y) θ₁ θ₂,by simpa [beltDomain3,mkVec3] using hyy,by simp [sectionChartPoint,mkVec3,p]⟩
  have ht : Tendsto p (𝓝[>] (0:ℝ)) (𝓝 q) := h0 ▸ hp.continuousAt.continuousWithinAt
  exact mem_closure_of_tendsto ht hevt

lemma eqOn_section_of_belt {E : Type*} [TopologicalSpace E] [T2Space E]
    {S : CompactT2HorizonShell3} {F H : Vec4→E}
    (hf : ContinuousOn F S.U_shell) (hh : ContinuousOn H S.U_shell)
    (he : ∀ x∈beltDomain3, F (sectionChartPoint S x)=H (sectionChartPoint S x)) :
    ∀ q∈S.crossSectionSet3, F q=H q := by
  have hsub : sectionChartPoint S '' beltDomain3⊆S.crossSectionSet3 := by
    rintro _ ⟨x,hx,rfl⟩
    exact sectionChartPoint_mem S hx
  have hEq : EqOn F H (sectionChartPoint S '' beltDomain3) := by
    rintro _ ⟨x,hx,rfl⟩
    exact he x hx
  exact hEq.of_subset_closure (hf.mono (fun _ hq => hq.1)) (hh.mono (fun _ hq => hq.1)) hsub (section_belt_dense S)

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
