/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingTimePrimitiveOperator5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingHorizonOperator5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingRotatedJ5

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def timePrimitive4 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (Ω₁ Ω₂ t : ℝ) (q : Vec4) : ℝ :=
  t*(∫ s in (0:ℝ)..1, radialConstantA S g (rotT2_4 (s*t*Ω₁) (s*t*Ω₂) q))

lemma timePrimitive4_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) (Ω₁ Ω₂ t : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (timePrimitive4 S g Ω₁ Ω₂ t) S.U_shell := by
  have hθ (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec4×ℝ => p.2*t*a) :=
    (contDiff_snd.mul contDiff_const).mul contDiff_const
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec4×ℝ => (p.2*t*Ω₁,p.2*t*Ω₂,p.1)) :=
    (hθ Ω₁).prodMk ((hθ Ω₂).prodMk contDiff_fst)
  have hrot : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec4×ℝ => rotT2_4 (p.2*t*Ω₁) (p.2*t*Ω₂) p.1) := by
    change ContDiff ℝ (⊤ : ℕ∞) ((fun p : ℝ×ℝ×Vec4 => rotT2_4 p.1 p.2.1 p.2.2) ∘
      (fun p : Vec4×ℝ => (p.2*t*Ω₁,p.2*t*Ω₂,p.1)))
    exact contDiff_rotT2_4.comp hφ
  have hF : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Vec4×ℝ => radialConstantA S g (rotT2_4 (p.2*t*Ω₁) (p.2*t*Ω₂) p.1)) (S.U_shell×ˢ univ) :=
    (radialConstantA_smooth hg).comp hrot.contDiffOn (fun p hp => S.rot_invariant_shell _ _ hp.1)
  unfold timePrimitive4
  exact contDiffOn_const.mul (contDiffOn_intervalIntegral_finiteDim S.isOpen_shell zero_le_one (ε_s:=1) zero_lt_one
    (hF.mono (Set.prod_mono subset_rfl (Set.subset_univ _))))

lemma radialConstantA_retract (S : CompactT2HorizonShell3) (g : Sym2Field5)
    {q : Vec4} (hq : q∈S.U_shell) :
    radialConstantA S g (retractSection S q)=radialConstantA S g q := by
  unfold radialConstantA
  rw [retractSection_eq_self S (retractSection_mem S hq)]

lemma timePrimitive4_retract (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (Ω₁ Ω₂ t : ℝ) {q : Vec4} (hq : q∈S.U_shell) :
    timePrimitive4 S g Ω₁ Ω₂ t (retractSection S q)=timePrimitive4 S g Ω₁ Ω₂ t q := by
  unfold timePrimitive4
  apply congr_arg (fun z : ℝ => t*z)
  apply intervalIntegral.integral_congr
  intro s _
  change radialConstantA S g (rotT2_4 (s*t*Ω₁) (s*t*Ω₂) (retractSection S q))=radialConstantA S g (rotT2_4 (s*t*Ω₁) (s*t*Ω₂) q)
  rw [←retractSection_rot S hq,radialConstantA_retract S g (S.rot_invariant_shell _ _ hq)]

lemma radialConstantA_belt {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) :
    radialConstantA S g (sectionChartPoint S x)=normalizedBeltA S g x := by
  unfold radialConstantA
  rw [retractSection_eq_self S (sectionChartPoint_mem S hx)]
  unfold ambientNormalizedA normalizedBeltA sectionChartPoint
  rw [ambientNormalizedF_eq_belt D hx]

lemma timePrimitive4_belt {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) (t : ℝ) :
    timePrimitive4 S g Ω₁ Ω₂ t (sectionChartPoint S x)=
      beltTimePrimitive (normalizedBeltA S g) Ω₁ Ω₂ t x := by
  unfold timePrimitive4 beltTimePrimitive
  apply congr_arg (fun z : ℝ => t*z)
  apply intervalIntegral.integral_congr
  intro s _
  change radialConstantA S g (rotT2_4 (s*t*Ω₁) (s*t*Ω₂) (sectionChartPoint S x))=normalizedBeltA S g (shiftBelt x (s*t*Ω₁) (s*t*Ω₂))
  rw [sectionChartPoint_rot,radialConstantA_belt D (shiftBelt_mem hx _ _)]

lemma beltP_congr {S : CompactT2HorizonShell3} {g : Sym2Field5} {f h : Vec3→ℝ}
    (he : EqOn f h beltDomain3) {x : Vec3} (hx : x∈beltDomain3) (a b : Fin 3) :
    beltP S g f x a b=beltP S g h x a b := by
  have hd (i : Fin 3) : EqOn (pderiv3 i f) (pderiv3 i h) beltDomain3 := by
    intro y hy
    apply pderiv3_congr_at _ i
    filter_upwards [isOpen_beltDomain3.mem_nhds hy] with z hz
    exact he hz
  have hdd : pderiv3 a (pderiv3 b f) x=pderiv3 a (pderiv3 b h) x := by
    apply pderiv3_congr_at _ a
    filter_upwards [isOpen_beltDomain3.mem_nhds hx] with y hy
    exact hd b hy
  unfold beltP covHess covDerivCovec3
  rw [hdd]
  simp_rw [hd _ hx]

lemma tangentHorizonP_normal_left (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (f : Vec4→ℝ) {q : Vec4} (hq : q∈S.U_shell) :
    horizonP S g f q (S.gradR4 q)=0 := by
  ext v
  change horizonP S g f q (S.gradR4 q) v=0
  unfold horizonP
  rw [pullHess_apply,tangentProj4CLM_normal S hq,map_zero]
  rfl

lemma tangentHorizonP_normal_right (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (f : Vec4→ℝ) {q : Vec4} (hq : q∈S.U_shell) (v : Vec4) :
    horizonP S g f q v (S.gradR4 q)=0 := by
  unfold horizonP
  rw [pullHess_apply,tangentProj4CLM_normal S hq,map_zero]

lemma timePrimitive4_source_belt {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) (t : ℝ)
    {x : Vec3} (hx : x∈beltDomain3) :
    horizonP S g (timePrimitive4 S g Ω₁ Ω₂ t) (sectionChartPoint S x)=
      rotatedJTensor S g (t*Ω₁) (t*Ω₂) (sectionChartPoint S x)-
        ambientJTensor S g (sectionChartPoint S x) := by
  let f := timePrimitive4 S g Ω₁ Ω₂ t
  let q := sectionChartPoint S x
  have hq := sectionChartPoint_mem S hx
  have hJ0 : ambientJTensor S g q (S.gradR4 q)=0 := by
    rw [←rotatedJTensor_zero S g q]
    exact rotatedJTensor_normal_left S g hq.1 0 0
  have hJ1 (v : Vec4) : ambientJTensor S g q v (S.gradR4 q)=0 := by
    rw [←rotatedJTensor_zero S g q]
    exact rotatedJTensor_normal_right S g hq.1 0 0 v
  apply tangentHess_ext_belt D hx
  · exact tangentHorizonP_normal_left S g f hq.1
  · exact tangentHorizonP_normal_right S g f hq.1
  · rw [_root_.sub_apply,rotatedJTensor_normal_left S g hq.1,hJ0,sub_zero]
  · intro v
    change (rotatedJTensor S g (t*Ω₁) (t*Ω₂) q-ambientJTensor S g q) v (S.gradR4 q)=0
    simp only [_root_.sub_apply,hJ1,sub_zero]
    exact rotatedJTensor_normal_right S g hq.1 _ _ v
  · intro a b
    have he : EqOn (f ∘ sectionChartPoint S) (beltTimePrimitive (normalizedBeltA S g) Ω₁ Ω₂ t) beltDomain3 :=
      fun y hy => timePrimitive4_belt D hy t
    have hp : horizonP S g f q (sectionChartTangent S x a) (sectionChartTangent S x b)=
        beltP S g (f ∘ sectionChartPoint S) x a b :=
      horizonP_belt D (timePrimitive4_smooth D.vacuum Ω₁ Ω₂ t) (fun _ h => timePrimitive4_retract S g Ω₁ Ω₂ t h) hx a b
    rw [hp,beltP_congr he hx,beltP_timePrimitive D hΩ₁ hIrr (normalizedBeltA_smooth D) hx t]
    have hsrc : beltTimePrimitive (fun y => beltP S g (normalizedBeltA S g) y a b) Ω₁ Ω₂ t x=
        beltTimePrimitive (beltLie Ω₁ Ω₂ (fun y => rescaledTransverseJ S g y a b)) Ω₁ Ω₂ t x := by
      apply beltTimePrimitive_congr
      intro s _
      exact (vacuum_rescaled_transverse_equation D hΩ₁ hIrr (shiftBelt_mem hx _ _) a b).symm
    rw [hsrc,beltTimePrimitive_ftc (rescaledTransverseJ_smooth D a b) Ω₁ Ω₂ t hx]
    simp only [_root_.sub_apply]
    rw [rotatedJTensor_belt D hx,ambientJTensor_belt D hx]

lemma timePrimitive4_source {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) (t : ℝ) :
    ∀ q∈S.crossSectionSet3, horizonP S g (timePrimitive4 S g Ω₁ Ω₂ t) q=
      rotatedJTensor S g (t*Ω₁) (t*Ω₂) q-ambientJTensor S g q := by
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (timePrimitive4 S g Ω₁ Ω₂ t) S.U_shell :=
    timePrimitive4_smooth D.vacuum Ω₁ Ω₂ t
  have h1 : ContinuousOn (horizonP S g (timePrimitive4 S g Ω₁ Ω₂ t)) S.crossSectionSet3 :=
    (horizonP_smooth D.vacuum hs).continuousOn.mono (fun _ hq => section_mem_regular D hq)
  have h2c : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (Vec4×ℝ)×ℝ => rotatedJTensor S g p.1.2 p.2 p.1.1)
      ((S.U_shell×ˢ univ)×ˢ univ) := rotatedJTensor_joint_smooth D.vacuum
  have h2m : MapsTo (fun q : Vec4 => ((q,t*Ω₁),t*Ω₂)) S.U_shell ((S.U_shell×ˢ univ)×ˢ univ) :=
    fun _ hp => ⟨⟨hp,mem_univ _⟩,mem_univ _⟩
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (rotatedJTensor S g (t*Ω₁) (t*Ω₂)) S.U_shell := by
    change ContDiffOn ℝ (⊤ : ℕ∞) ((fun p : (Vec4×ℝ)×ℝ => rotatedJTensor S g p.1.2 p.2 p.1.1) ∘
      (fun q : Vec4 => ((q,t*Ω₁),t*Ω₂))) S.U_shell
    exact h2c.comp ((contDiffOn_id.prodMk contDiffOn_const).prodMk contDiffOn_const) h2m
  have h3 := ambientJTensor_smooth D.vacuum
  have he : EqOn (horizonP S g (timePrimitive4 S g Ω₁ Ω₂ t))
      (fun q => rotatedJTensor S g (t*Ω₁) (t*Ω₂) q-ambientJTensor S g q)
      (sectionChartPoint S '' beltDomain3) := by
    rintro _ ⟨x,hx,rfl⟩
    exact timePrimitive4_source_belt D hΩ₁ hIrr t hx
  exact he.of_subset_closure h1 ((h2.sub h3).continuousOn.mono (fun _ hq => hq.1))
    (by rintro _ ⟨x,hx,rfl⟩; exact sectionChartPoint_mem S hx) (section_belt_dense S)

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
