/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingAmbientFields5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def rotationCLM (a b : ℝ) : Vec4→L[ℝ] Vec4 :=
  ∑ i : Fin 4,(proj4CLM i).smulRight (rotT2_4 a b (basisVec4 i))

lemma rotationCLM_apply (a b : ℝ) (v : Vec4) : rotationCLM a b v=rotT2_4 a b v := by
  conv_rhs => rw [vec4_eq_sum_basis v]
  simp [rotationCLM,Fin.sum_univ_four,rotT2_4_linear_add,rotT2_4_linear_smul,proj4CLM]

lemma rotationCLM_smooth :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×ℝ => rotationCLM p.1 p.2) := by
  rw [contDiff_clm_apply_iff]
  intro v
  simp only [rotationCLM_apply]
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×ℝ => fun i : Fin 4 => rotT2_4 p.1 p.2 v i) := by
    apply contDiff_pi.mpr
    intro i
    have hc₁ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×ℝ => Real.cos p.1) := Real.contDiff_cos.comp contDiff_fst
    have hs₁ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×ℝ => Real.sin p.1) := Real.contDiff_sin.comp contDiff_fst
    have hc₂ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×ℝ => Real.cos p.2) := Real.contDiff_cos.comp contDiff_snd
    have hs₂ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×ℝ => Real.sin p.2) := Real.contDiff_sin.comp contDiff_snd
    fin_cases i
    · exact (hc₁.mul contDiff_const).sub (hs₁.mul contDiff_const)
    · exact (hs₁.mul contDiff_const).add (hc₁.mul contDiff_const)
    · exact (hc₂.mul contDiff_const).sub (hs₂.mul contDiff_const)
    · exact (hs₂.mul contDiff_const).add (hc₂.mul contDiff_const)
  exact e.symm.contDiff.comp hpi

lemma sectionChartPoint_rot (S : CompactT2HorizonShell3) (x : Vec3) (a b : ℝ) :
    rotT2_4 a b (sectionChartPoint S x)=sectionChartPoint S (shiftBelt x a b) := by
  unfold sectionChartPoint
  rw [shiftBelt_eq,S.chart_equivariant]
  simp [mkVec3]

lemma sectionChartTangent_rot (S : CompactT2HorizonShell3) {x : Vec3} (hx : x∈beltDomain3)
    (a b : ℝ) (i : Fin 3) :
    rotT2_4 a b (sectionChartTangent S x i)=sectionChartTangent S (shiftBelt x a b) i := by
  have h (z : Vec3) (hz : z∈beltDomain3) :
      sectionChartTangent S z i=(WithLp.equiv 2 (Fin 4→ℝ)).symm fun j =>
        pderiv3 i (fun w => S.chart (w 0) (w 1) (w 2) j) z := by
    ext j
    exact sectionChartTangent_coord S hz i j
  rw [h x hx,h _ (shiftBelt_mem hx a b)]
  have hx' : mkVec3 (x 0) (x 1) (x 2)=x := by ext j; fin_cases j <;> simp [mkVec3]
  rw [shiftBelt_eq]
  simpa only [hx'] using pderiv3_chart_rotT2_4 S hx (x 1) (x 2) a b i

def rotatedJTensor (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (a b : ℝ) (q : Vec4) : Hess4 :=
  pullHess (rotationCLM a b) (ambientJTensor S g (rotT2_4 a b q))

lemma rotatedJTensor_joint_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (Vec4×ℝ)×ℝ => rotatedJTensor S g p.1.2 p.2 p.1.1)
      ((S.U_shell×ˢ univ)×ˢ univ) := by
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Vec4×ℝ)×ℝ => (p.1.2,p.2)) :=
    (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  have hR : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Vec4×ℝ)×ℝ => rotationCLM p.1.2 p.2) := by
    change ContDiff ℝ (⊤ : ℕ∞) ((fun p : ℝ×ℝ => rotationCLM p.1 p.2) ∘
      (fun p : (Vec4×ℝ)×ℝ => (p.1.2,p.2)))
    exact rotationCLM_smooth.comp hp
  have hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (Vec4×ℝ)×ℝ => ambientJTensor S g (rotT2_4 p.1.2 p.2 p.1.1))
      ((S.U_shell×ˢ univ)×ˢ univ) :=
    (ambientJTensor_smooth hg).comp boxRotation_smooth.contDiffOn
      (fun p hp => S.rot_invariant_shell p.1.2 p.2 hp.1.1)
  exact pullHess_smooth hR.contDiffOn hJ

lemma rotatedJTensor_belt {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) (a b : ℝ) (i j : Fin 3) :
    rotatedJTensor S g a b (sectionChartPoint S x) (sectionChartTangent S x i) (sectionChartTangent S x j)=
      rescaledTransverseJ S g (shiftBelt x a b) i j := by
  unfold rotatedJTensor
  simp only [pullHess_apply,rotationCLM_apply]
  rw [sectionChartPoint_rot,sectionChartTangent_rot S hx,sectionChartTangent_rot S hx]
  exact ambientJTensor_belt D (shiftBelt_mem hx a b) i j

lemma rotatedJTensor_normal_left (S : CompactT2HorizonShell3) (g : Sym2Field5)
    {q : Vec4} (hq : q∈S.U_shell) (a b : ℝ) :
    rotatedJTensor S g a b q (S.gradR4 q)=0 := by
  ext v
  change rotatedJTensor S g a b q (S.gradR4 q) v=0
  unfold rotatedJTensor ambientJTensor
  simp only [pullHess_apply,_root_.smul_apply,rotationCLM_apply]
  rw [←S.gradR4_rotT2_4 a b hq,tangentProj4CLM_normal S (S.rot_invariant_shell a b hq),map_zero]
  simp

lemma rotatedJTensor_normal_right (S : CompactT2HorizonShell3) (g : Sym2Field5)
    {q : Vec4} (hq : q∈S.U_shell) (a b : ℝ) (v : Vec4) :
    rotatedJTensor S g a b q v (S.gradR4 q)=0 := by
  unfold rotatedJTensor ambientJTensor
  simp only [pullHess_apply,_root_.smul_apply,rotationCLM_apply]
  rw [←S.gradR4_rotT2_4 a b hq,tangentProj4CLM_normal S (S.rot_invariant_shell a b hq),map_zero]
  simp

lemma rotatedJTensor_zero (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) :
    rotatedJTensor S g 0 0 q=ambientJTensor S g q := by
  ext u v
  change rotatedJTensor S g 0 0 q u v=_
  simp [rotatedJTensor,rotationCLM_apply,rotT2_4_zero]

lemma rotatedJTensor_periodic1 (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ) (q : Vec4) :
    rotatedJTensor S g (a+2*Real.pi) b q=rotatedJTensor S g a b q := by
  have h (v : Vec4) : rotT2_4 (a+2*Real.pi) b v=rotT2_4 a b v := by
    ext i; fin_cases i <;> simp [rotT2_4,mkVec4,Real.cos_add,Real.sin_add]
  ext u v
  change rotatedJTensor S g (a+2*Real.pi) b q u v=_
  simp only [rotatedJTensor,pullHess_apply,rotationCLM_apply,h]

lemma rotatedJTensor_periodic2 (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ) (q : Vec4) :
    rotatedJTensor S g a (b+2*Real.pi) q=rotatedJTensor S g a b q := by
  have h (v : Vec4) : rotT2_4 a (b+2*Real.pi) v=rotT2_4 a b v := by
    ext i; fin_cases i <;> simp [rotT2_4,mkVec4,Real.cos_add,Real.sin_add]
  ext u v
  change rotatedJTensor S g a (b+2*Real.pi) q u v=_
  simp only [rotatedJTensor,pullHess_apply,rotationCLM_apply,h]

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
