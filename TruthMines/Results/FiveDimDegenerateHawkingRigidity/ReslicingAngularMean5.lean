/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingSourceClosure5

@[expose] public noncomputable section

open Filter Finset Function MeasureTheory Metric Real Set
open scoped ContDiff Real Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

local instance : NormedAddCommGroup Grad4 := inferInstanceAs (NormedAddCommGroup (Vec4→L[ℝ] ℝ))
local instance : NormedSpace ℝ Grad4 := inferInstanceAs (NormedSpace ℝ (Vec4→L[ℝ] ℝ))
local instance : NormedAddCommGroup Hess4 := inferInstanceAs (NormedAddCommGroup (Vec4→L[ℝ] Vec4→L[ℝ] ℝ))
local instance : NormedSpace ℝ Hess4 := inferInstanceAs (NormedSpace ℝ (Vec4→L[ℝ] Vec4→L[ℝ] ℝ))

def angularMeanHess (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) : Hess4 :=
  hessOfEntries (fun i j => boxAverage fun a b =>
    (rotatedJTensor S g a b q-ambientJTensor S g q) (basisVec4 i) (basisVec4 j))

lemma angularMeanHess_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (angularMeanHess S g) S.U_shell := by
  let U := (S.U_shell×ˢ (univ : Set ℝ))×ˢ (univ : Set ℝ)
  have hq : MapsTo (fun p : (Vec4×ℝ)×ℝ => p.1.1) U S.U_shell := fun _ hp => hp.1.1
  have hj : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (Vec4×ℝ)×ℝ => ambientJTensor S g p.1.1) U := by
    change ContDiffOn ℝ (⊤ : ℕ∞) (ambientJTensor S g ∘ fun p : (Vec4×ℝ)×ℝ => p.1.1) U
    exact (ambientJTensor_smooth hg).comp (contDiffOn_fst.comp contDiffOn_fst (fun _ hp => hp.1)) hq
  have hd := (rotatedJTensor_joint_smooth hg).sub hj
  unfold angularMeanHess
  apply hessOfEntries_smooth
  intro i j
  exact contDiffOn_boxAverage S.isOpen_shell
    ((hd.clm_apply (contDiffOn_const (c:=basisVec4 i))).clm_apply (contDiffOn_const (c:=basisVec4 j)))

lemma angularMeanHess_entry (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) (i j : Fin 4) :
    angularMeanHess S g q (basisVec4 i) (basisVec4 j)=boxAverage (fun a b =>
      (rotatedJTensor S g a b q-ambientJTensor S g q) (basisVec4 i) (basisVec4 j)) := by
  unfold angularMeanHess
  rw [hessOfEntries_eval]
  fin_cases i <;> fin_cases j <;> simp [basisVec4,EuclideanSpace.single]

def sectionSourceMean {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) : SectionSource S := by
  letI : CompactSpace S.crossSectionSet3 := isCompact_iff_compactSpace.mp (compact_crossSection S)
  exact banachBoxMean (sourceProfileMap D)

lemma sectionSourceMean_hess {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (q : S.crossSectionSet3) :
    (sectionSourceMean D q).1=angularMeanHess S g q.1 := by
  let _ : CompactSpace S.crossSectionSet3 := isCompact_iff_compactSpace.mp (compact_crossSection S)
  apply hess_ext
  intro i j
  let L : SectionSource S→L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (basisVec4 j)).comp
      ((ContinuousLinearMap.apply ℝ Grad4 (basisVec4 i)).comp
        ((ContinuousLinearMap.fst ℝ Hess4 ℝ).comp (ContinuousMap.evalCLM ℝ q)))
  have hf := sourceProfileMap_continuous D
  change L (banachBoxMean (sourceProfileMap D))=_
  rw [banachBoxMean_map L hf]
  have hL : Continuous (fun p : ℝ×ℝ => L (sourceProfileMap D p.1 p.2)) := L.continuous.comp hf
  rw [banachBoxMean_real _ hL,angularMeanHess_entry]
  rfl

lemma sectionSourceMean_drift {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (q : S.crossSectionSet3) :
    (sectionSourceMean D q).2=1-radialConstantA S g q.1 := by
  let _ : CompactSpace S.crossSectionSet3 := isCompact_iff_compactSpace.mp (compact_crossSection S)
  let L : SectionSource S→L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ Hess4 ℝ).comp (ContinuousMap.evalCLM ℝ q)
  have hf := sourceProfileMap_continuous D
  change L (banachBoxMean (sourceProfileMap D))=_
  rw [banachBoxMean_map L hf]
  have hL : Continuous (fun p : ℝ×ℝ => L (sourceProfileMap D p.1 p.2)) := L.continuous.comp hf
  rw [banachBoxMean_real _ hL]
  change boxAverage (fun a b => radialConstantA S g (rotT2_4 a b q.1)-radialConstantA S g q.1)=_
  have hrot : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×ℝ => rotT2_4 p.1 p.2 q.1) := by
    simp_rw [←rotationCLM_apply]
    exact rotationCLM_smooth.clm_apply contDiff_const
  have hA : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×ℝ => radialConstantA S g (rotT2_4 p.1 p.2 q.1)) := by
    rw [←contDiffOn_univ]
    exact (radialConstantA_smooth D.vacuum).comp hrot.contDiffOn
      (fun p _ => S.rot_invariant_shell _ _ q.2.1)
  rw [boxAverage_sub_smooth hA (contDiff_const (c:=radialConstantA S g q.1)),boxAverage_const]
  exact congr_arg (fun a : ℝ => a-radialConstantA S g q.1) (radialConstantA_average_eq_one D.vacuum q.2.1)

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
