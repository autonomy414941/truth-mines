/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MeridianShearDescent5

@[expose] public noncomputable section

open Filter Finset Function Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- Integrate a smooth coefficient on the closed meridian. A continuous
clamp is used only to define the integral beyond the closed interval;
all derivatives used in the collar are derived on the interval. -/
theorem exists_meridianAnglePrimitive {L : ℝ→ℝ}
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) L (Icc (-1:ℝ) 1)) :
    ∃ χ : ℝ→ℝ,ContDiffOn ℝ (⊤ : ℕ∞) χ (Icc (-1:ℝ) 1) ∧
      ∀ y∈Icc (-1:ℝ) 1,HasDerivAt χ (L y) y := by
  let clamp := fun y : ℝ => max (-1:ℝ) (min 1 y)
  let F := fun y => L (clamp y)
  have hmap : MapsTo clamp univ (Icc (-1:ℝ) 1) := by
    intro y _
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hF : Continuous F := by
    rw [←continuousOn_univ]
    exact hL.continuousOn.comp hclamp.continuousOn hmap
  let χ := fun y : ℝ => ∫ t in (0:ℝ)..y,F t
  have hd (y : ℝ) : HasDerivAt χ (F y) y :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
      hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have hFeq (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) : F y=L y := by simp [F,clamp,min_eq_right hy.2,max_eq_right hy.1]
  have hχ (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) : HasDerivAt χ (L y) y := by
    rw [←hFeq y hy]; exact hd y
  refine ⟨χ,?_,hχ⟩
  rw [contDiffOn_infty]
  intro n
  cases n with
  | zero =>
    change ContDiffOn ℝ 0 χ (Icc (-1:ℝ) 1)
    rw [contDiffOn_zero]
    have hh : Differentiable ℝ χ := fun y=>(hd y).differentiableAt
    exact hh.continuous.continuousOn
  | succ n =>
    change ContDiffOn ℝ ((n : WithTop ℕ∞)+1) χ (Icc (-1:ℝ) 1)
    rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1))]
    refine ⟨fun y hy => (hχ y hy).differentiableAt.differentiableWithinAt,by simp,?_⟩
    refine (hL.of_le (by simp : (n:WithTop ℕ∞)≤(⊤ : ℕ∞))).congr fun y hy => ?_
    exact (hχ y hy).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1)) y hy)

/-- Both actual shear angles exist and have exactly the required
derivative on every principal orbit. -/
theorem exists_meridianShearAngles
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) :
    ∃ χ₁ χ₂ : ℝ→ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) χ₁ (Icc (-1:ℝ) 1) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) χ₂ (Icc (-1:ℝ) 1) ∧
      ∀ y∈Ioo (-1:ℝ) 1,
        HasDerivAt χ₁ (meridianShearBelt S g y 0) y ∧
        HasDerivAt χ₂ (meridianShearBelt S g y 1) y := by
  obtain ⟨L₁,hL₁,h₁⟩ := exists_smooth_meridianShear D 0
  obtain ⟨L₂,hL₂,h₂⟩ := exists_smooth_meridianShear D 1
  obtain ⟨χ₁,hχ₁,hd₁⟩ := exists_meridianAnglePrimitive hL₁
  obtain ⟨χ₂,hχ₂,hd₂⟩ := exists_meridianAnglePrimitive hL₂
  refine ⟨χ₁,χ₂,hχ₁,hχ₂,?_⟩
  intro y hy
  exact ⟨(h₁ y hy) ▸ hd₁ y ⟨hy.1.le,hy.2.le⟩,(h₂ y hy) ▸ hd₂ y ⟨hy.1.le,hy.2.le⟩⟩

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
