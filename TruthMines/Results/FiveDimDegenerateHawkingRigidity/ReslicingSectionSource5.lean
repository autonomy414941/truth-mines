/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Convex.Combination
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingBanachAverage5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingSourceLinearity5

@[expose] public noncomputable section

open Filter Finset Function MeasureTheory Metric Real Set
open scoped ContDiff Real Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

local instance : NormedAddCommGroup Grad4 := inferInstanceAs (NormedAddCommGroup (Vec4→L[ℝ] ℝ))
local instance : NormedSpace ℝ Grad4 := inferInstanceAs (NormedSpace ℝ (Vec4→L[ℝ] ℝ))
local instance : NormedAddCommGroup Hess4 := inferInstanceAs (NormedAddCommGroup (Vec4→L[ℝ] Vec4→L[ℝ] ℝ))
local instance : NormedSpace ℝ Hess4 := inferInstanceAs (NormedSpace ℝ (Vec4→L[ℝ] Vec4→L[ℝ] ℝ))

abbrev SectionSource (S : CompactT2HorizonShell3) :=
  C(S.crossSectionSet3,Hess4×ℝ)

def sourceProfile {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (_D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (a b : ℝ)
    (q : Vec4) : Hess4×ℝ :=
  (rotatedJTensor S g a b q-ambientJTensor S g q,
    radialConstantA S g (rotT2_4 a b q)-radialConstantA S g q)

lemma sourceProfile_joint_continuousOn {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    ContinuousOn (fun p : (Vec4×ℝ)×ℝ => sourceProfile D p.1.2 p.2 p.1.1)
      ((S.U_shell×ˢ univ)×ˢ univ) := by
  let U := (S.U_shell×ˢ (univ : Set ℝ))×ˢ (univ : Set ℝ)
  have hq : MapsTo (fun p : (Vec4×ℝ)×ℝ => p.1.1) U S.U_shell := fun p hp => hp.1.1
  have hrot : MapsTo (fun p : (Vec4×ℝ)×ℝ => rotT2_4 p.1.2 p.2 p.1.1) U S.U_shell :=
    fun p hp => S.rot_invariant_shell _ _ hp.1.1
  have hj : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (Vec4×ℝ)×ℝ => ambientJTensor S g p.1.1) U := by
    change ContDiffOn ℝ (⊤ : ℕ∞) (ambientJTensor S g ∘ fun p : (Vec4×ℝ)×ℝ => p.1.1) U
    exact (ambientJTensor_smooth D.vacuum).comp (contDiffOn_fst.comp contDiffOn_fst (fun _ hp => hp.1)) hq
  have hrj := rotatedJTensor_joint_smooth D.vacuum
  have ha : ContinuousOn (fun p : (Vec4×ℝ)×ℝ => radialConstantA S g p.1.1) U :=
    (radialConstantA_smooth D.vacuum).continuousOn.comp (continuousOn_fst.comp continuousOn_fst (fun _ hp => hp.1)) hq
  have hra : ContinuousOn (fun p : (Vec4×ℝ)×ℝ => radialConstantA S g (rotT2_4 p.1.2 p.2 p.1.1)) U :=
    (radialConstantA_smooth D.vacuum).continuousOn.comp boxRotation_smooth.continuous.continuousOn hrot
  exact ((hrj.sub hj).continuousOn).prodMk (hra.sub ha)

def sourceProfileMap {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (a b : ℝ) : SectionSource S where
  toFun := fun q => sourceProfile D a b q
  continuous_toFun := by
    have hc : ContinuousOn (fun p : (Vec4×ℝ)×ℝ => sourceProfile D p.1.2 p.2 p.1.1)
        ((S.U_shell×ˢ univ)×ˢ univ) := sourceProfile_joint_continuousOn D
    have hmap : Continuous (fun q : S.crossSectionSet3 => ((q.1,a),b)) :=
      (continuous_subtype_val.prodMk continuous_const).prodMk continuous_const
    have hm : MapsTo (fun q : S.crossSectionSet3 => ((q.1,a),b)) Set.univ ((S.U_shell×ˢ univ)×ˢ univ) :=
      fun q _ => ⟨⟨q.2.1,mem_univ _⟩,mem_univ _⟩
    rw [←continuousOn_univ]
    change ContinuousOn ((fun p : (Vec4×ℝ)×ℝ => sourceProfile D p.1.2 p.2 p.1.1) ∘
      (fun q : S.crossSectionSet3 => ((q.1,a),b))) univ
    exact hc.comp hmap.continuousOn hm

lemma sourceProfileMap_continuous {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    Continuous (fun p : ℝ×ℝ => sourceProfileMap D p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc : ContinuousOn (fun p : (Vec4×ℝ)×ℝ => sourceProfile D p.1.2 p.2 p.1.1)
      ((S.U_shell×ˢ univ)×ˢ univ) := sourceProfile_joint_continuousOn D
  have hmap : Continuous (fun p : (ℝ×ℝ)×S.crossSectionSet3 =>
      ((p.2.1,p.1.1),p.1.2)) :=
    ((continuous_subtype_val.comp continuous_snd).prodMk (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst)
  have hm : MapsTo (fun p : (ℝ×ℝ)×S.crossSectionSet3 => ((p.2.1,p.1.1),p.1.2))
      Set.univ ((S.U_shell×ˢ univ)×ˢ univ) := fun p _ => ⟨⟨p.2.2.1,mem_univ _⟩,mem_univ _⟩
  rw [←continuousOn_univ]
  change ContinuousOn ((fun p : (Vec4×ℝ)×ℝ => sourceProfile D p.1.2 p.2 p.1.1) ∘
    (fun p : (ℝ×ℝ)×S.crossSectionSet3 => ((p.2.1,p.1.1),p.1.2))) univ
  exact hc.comp hmap.continuousOn hm

lemma sourceProfileMap_periodic1 {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (b : ℝ) :
    Periodic (fun a => sourceProfileMap D a b) (2*Real.pi) := by
  intro a
  apply ContinuousMap.ext
  intro q
  change sourceProfile D (a+2*Real.pi) b q=sourceProfile D a b q
  have h : rotT2_4 (a+2*Real.pi) b q.1=rotT2_4 a b q.1 := by
    ext i; fin_cases i <;> simp [rotT2_4,mkVec4,Real.cos_add,Real.sin_add]
  rw [sourceProfile,sourceProfile,rotatedJTensor_periodic1,h]

lemma sourceProfileMap_periodic2 {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (a : ℝ) :
    Periodic (sourceProfileMap D a) (2*Real.pi) := by
  intro b
  apply ContinuousMap.ext
  intro q
  change sourceProfile D a (b+2*Real.pi) q=sourceProfile D a b q
  have h : rotT2_4 a (b+2*Real.pi) q.1=rotT2_4 a b q.1 := by
    ext i; fin_cases i <;> simp [rotT2_4,mkVec4,Real.cos_add,Real.sin_add]
  rw [sourceProfile,sourceProfile,rotatedJTensor_periodic2,h]

lemma sourceProfile_orbit {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) (t : ℝ)
    {q : Vec4} (hq : q∈S.crossSectionSet3) :
    sourceProfile D (t*Ω₁) (t*Ω₂) q=
      (horizonP S g (timePrimitive4 S g Ω₁ Ω₂ t) q,ambientDrift Ω₁ Ω₂ (timePrimitive4 S g Ω₁ Ω₂ t) q) := by
  unfold sourceProfile
  rw [timePrimitive4_source D hΩ₁ hIrr t q hq,timePrimitive4_drift D t q hq]

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
