/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingChart4Geometry5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma ambientSectionMetric_pair (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (q u v : Vec4) :
    (∑ i : Fin 4, ∑ j : Fin 4, u i * ambientSectionMetric S g q i j * v j) =
        (@inner ℝ Vec4 _ (S.gradR4 q) u) * (@inner ℝ Vec4 _ (S.gradR4 q) v) +
        bilinForm5 (g (embed4_5 0 q))
          (embed4_5 0 (S.tangentProj4 q u)) (embed4_5 0 (S.tangentProj4 q v)) := by
  have hP_lin : ∀ w : Vec4,
      ∑ k : Fin 4, w k • embed4_5 0 (S.tangentProj4 q (basisVec4 k)) =
        embed4_5 0 (S.tangentProj4 q w) := by
    intro w
    have hw_sum : w = ∑ k : Fin 4, w k • basisVec4 k := vec4_eq_sum_basis w
    have hP_w : S.tangentProj4 q w = ∑ k : Fin 4, w k • S.tangentProj4 q (basisVec4 k) := by
      conv_lhs => rw [hw_sum]
      unfold CompactT2HorizonShell3.tangentProj4
      rw [inner_sum]
      simp only [inner_smul_right, Finset.sum_smul, smul_sub, Finset.sum_sub_distrib, mul_smul]
    rw [hP_w]
    ext μ; fin_cases μ <;> simp [embed4_5, mkVec5, Fin.sum_univ_four]
  have hcoord : ∀ (w : Vec4) (μ : Fin 5),
      embed4_5 0 (S.tangentProj4 q w) μ =
        ∑ k : Fin 4, w k * embed4_5 0 (S.tangentProj4 q (basisVec4 k)) μ := by
    intro w μ
    rw [← hP_lin w]
    simp [Fin.sum_univ_four]
  unfold ambientSectionMetric CompactT2HorizonShell3.sectionGramMat4 bilinForm5
  rw [proj4_embed4_5]
  simp_rw [hcoord u, hcoord v]
  simp only [Fin.sum_univ_four, Fin.sum_univ_five, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  ring

lemma sectionChartTangent_orth (S : CompactT2HorizonShell3) {x : Vec3} (hx : x∈beltDomain3) (a : Fin 3) :
    @inner ℝ Vec4 _ (S.gradR4 (sectionChartPoint S x)) (sectionChartTangent S x a)=0 := by
  have heq : sectionChartTangent S x a =
      (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
        pderiv3 a (fun w => S.chart (w 0) (w 1) (w 2) i) x := by
    ext i
    exact sectionChartTangent_coord S hx a i
  rw [heq]
  have hx' : mkVec3 (x 0) (x 1) (x 2)=x := by
    ext i; fin_cases i <;> simp [mkVec3]
  simpa only [hx',sectionChartPoint] using chart_pderiv3_orth_gradR4 S hx (x 1) (x 2) a

lemma chart4PullbackMetric_atSection (S : CompactT2HorizonShell3) (g : Sym2Field5)
    {x : Vec3} (hx : x∈beltDomain3) :
    chart4PullbackMetric S g (embedBelt3_4CLM x)=blockDiag13Mat4 (S.sectionChartMetric3 g x) := by
  let q := sectionChartPoint S x
  let z := embedBelt3_4CLM x
  let V := chart4Col S z
  have hq := sectionChartPoint_mem S hx
  have hm := embedBelt3_4_mem S hx
  have hp0 : S.tangentProj4 q (S.gradR4 q)=0 := by
    unfold CompactT2HorizonShell3.tangentProj4
    rw [S.inner_gradR4_self hq.1,one_smul,sub_self]
  have hpa (a : Fin 3) : S.tangentProj4 q (sectionChartTangent S x a)=sectionChartTangent S x a := by
    unfold CompactT2HorizonShell3.tangentProj4
    rw [sectionChartTangent_orth S hx a,zero_smul,sub_zero]
  have he0 : embed4_5 0 (0 : Vec4)=0 := by ext i; fin_cases i <;> simp [embed4_5,mkVec5]
  have h0 : V 0=S.gradR4 q := chart4Col_zero S hx
  have ha (a : Fin 3) : V a.succ=sectionChartTangent S x a := chart4Col_tangent S hx a
  have hcol (j i : Fin 4) : chart4Jac S z i j=V j i := (chart4Col_coord S hm j i).symm
  refine Matrix.ext fun i j => ?_
  change chart4PullbackMetric S g z i j=_
  unfold chart4PullbackMetric
  rw [Coordinate.pullback_entry,collarBeltChart4_section]
  simp_rw [hcol]
  have heq : (∑ k : Fin 4, ∑ l : Fin 4, ambientSectionMetric S g q k l * V i k * V j l)=
      ∑ k : Fin 4, ∑ l : Fin 4, V i k * ambientSectionMetric S g q k l * V j l := by
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  change (∑ k : Fin 4, ∑ l : Fin 4, ambientSectionMetric S g q k l * V i k * V j l)=_
  rw [heq,ambientSectionMetric_pair]
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · rw [h0,hp0,he0,S.inner_gradR4_self hq.1]
    simp [blockDiag13Mat4,bilinForm5]
  · rw [h0,ha,hp0,he0,sectionChartTangent_orth S hx b]
    simp [blockDiag13Mat4,bilinForm5]
  · rw [h0,ha,hp0,he0,sectionChartTangent_orth S hx a]
    simp [blockDiag13Mat4,bilinForm5]
  · rw [ha,ha,hpa,hpa,sectionChartTangent_orth S hx a]
    have hv (c : Fin 3) : sectionChartTangent S x c=
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun k =>
          pderiv3 c (fun w => S.chart (w 0) (w 1) (w 2) k) x := by
      ext k; exact sectionChartTangent_coord S hx c k
    rw [hv a,hv b]
    simp [blockDiag13Mat4,CompactT2HorizonShell3.sectionChartMetric3,q,sectionChartPoint]

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
