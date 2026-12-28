/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingSectionSource5

@[expose] public noncomputable section

open Filter Finset Function MeasureTheory Metric Real Set
open scoped ContDiff Real Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

local instance : NormedAddCommGroup Grad4 := inferInstanceAs (NormedAddCommGroup (Vec4→L[ℝ] ℝ))
local instance : NormedSpace ℝ Grad4 := inferInstanceAs (NormedSpace ℝ (Vec4→L[ℝ] ℝ))
local instance : NormedAddCommGroup Hess4 := inferInstanceAs (NormedAddCommGroup (Vec4→L[ℝ] Vec4→L[ℝ] ℝ))
local instance : NormedSpace ℝ Hess4 := inferInstanceAs (NormedSpace ℝ (Vec4→L[ℝ] Vec4→L[ℝ] ℝ))

def realizableSource (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (Ω₁ Ω₂ : ℝ) (q₀ : Vec4) : Set (SectionSource S) :=
  {c | ∃ f : Vec4→ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f S.U_shell ∧
    (∀ q∈S.U_shell, f (retractSection S q)=f q) ∧ f q₀=0 ∧
      ∀ q : S.crossSectionSet3, c q=(horizonP S g f q.1,ambientDrift Ω₁ Ω₂ f q.1)}

lemma realizableSource_convex (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (Ω₁ Ω₂ : ℝ) (q₀ : Vec4) :
    Convex ℝ (realizableSource S g Ω₁ Ω₂ q₀) := by
  intro c hc d hd a b _ _ _
  obtain ⟨f,hf,hfr,hf0,hfc⟩ := hc
  obtain ⟨h,hh,hhr,hh0,hhd⟩ := hd
  let u := fun x => a*f x+b*h x
  have ha : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => a*f x) S.U_shell := contDiffOn_const.mul hf
  have hb : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => b*h x) S.U_shell := contDiffOn_const.mul hh
  refine ⟨u,ha.add hb,?_,?_,?_⟩
  · intro q hq
    simp [u,hfr q hq,hhr q hq]
  · simp [u,hf0,hh0]
  · intro q
    have hq := q.2.1
    change (a • c+b • d) q=(horizonP S g u q.1,ambientDrift Ω₁ Ω₂ u q.1)
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,hfc q,hhd q,u]
    rw [horizonP_add ha hb hq,horizonP_smul hf a hq,horizonP_smul hh b hq,
      ambientDrift_add ha hb hq,ambientDrift_smul hf a hq,ambientDrift_smul hh b hq]
    rfl

lemma orbitSource_realizable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) (q₀ : Vec4) (t : ℝ) :
    sourceProfileMap D (t*Ω₁) (t*Ω₂)∈realizableSource S g Ω₁ Ω₂ q₀ := by
  let f := timePrimitive4 S g Ω₁ Ω₂ t
  let u := fun q => f q+(-f q₀)
  have hf := timePrimitive4_smooth D.vacuum Ω₁ Ω₂ t
  refine ⟨u,hf.add contDiffOn_const,?_,by simp [u],?_⟩
  · intro q hq
    unfold u f
    rw [timePrimitive4_retract S g Ω₁ Ω₂ t hq]
  · intro q
    have hq := q.2.1
    change sourceProfile D (t*Ω₁) (t*Ω₂) q.1=(horizonP S g u q.1,ambientDrift Ω₁ Ω₂ u q.1)
    rw [sourceProfile_orbit D hΩ₁ hIrr t q.2]
    unfold u
    rw [horizonP_add hf contDiffOn_const hq,horizonP_const,add_zero,
      ambientDrift_add hf contDiffOn_const hq,ambientDrift_const,add_zero]

/-- True Haar mean of the simultaneous Hessian and drift source fields belongs
to the closure of their actual smooth radial-normalized realization space. -/
lemma sourceMean_in_closure {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) (q₀ : Vec4) :
    letI : CompactSpace S.crossSectionSet3 := isCompact_iff_compactSpace.mp (compact_crossSection S)
    banachBoxMean (sourceProfileMap D)∈closure (realizableSource S g Ω₁ Ω₂ q₀) := by
  let _ : CompactSpace S.crossSectionSet3 := isCompact_iff_compactSpace.mp (compact_crossSection S)
  apply denseOrbit_boxMean (realizableSource_convex S g Ω₁ Ω₂ q₀).closure isClosed_closure
    (sourceProfileMap_continuous D) (sourceProfileMap_periodic1 D) (sourceProfileMap_periodic2 D) hΩ₁ hIrr
  exact fun t => subset_closure (orbitSource_realizable D hΩ₁ hIrr q₀ t)

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
