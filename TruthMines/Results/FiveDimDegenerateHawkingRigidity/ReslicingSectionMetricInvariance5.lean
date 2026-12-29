/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingInvariantCoefficients5

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma sectionMetric_periodic {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (a b : Fin 3) :
    beltPeriodic (fun x => S.sectionChartMetric3 g x a b) := by
  intro x hx
  have hz := (embedBelt3_5_mem_collarBeltRegSet5 D hx).1.1
  obtain ⟨h1,h2⟩ := embedBelt3_5_shift_period x
  constructor
  · change S.sectionChartMetric3 g (shiftBelt x (2*Real.pi) 0) a b=S.sectionChartMetric3 g x a b
    rw [sectionChartMetric3_eq_collarBeltMetric5 S g (shiftBelt_mem hx _ _) ,
      sectionChartMetric3_eq_collarBeltMetric5 S g hx,h1,collarBeltMetric5_periodShift1 S g hz]
  · change S.sectionChartMetric3 g (shiftBelt x 0 (2*Real.pi)) a b=S.sectionChartMetric3 g x a b
    rw [sectionChartMetric3_eq_collarBeltMetric5 S g (shiftBelt_mem hx _ _) ,
      sectionChartMetric3_eq_collarBeltMetric5 S g hx,h2,collarBeltMetric5_periodShift2 S g hz]

lemma sectionMetric_angularInvariant {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) (a b : Fin 3) :
    beltAngularInvariant (fun x => S.sectionChartMetric3 g x a b) := by
  intro x hx c d
  let f : Vec3→ℝ := fun x => S.sectionChartMetric3 g x a b
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3 := sectionChartMetric3_smooth D a b
  have hp : beltPeriodic f := sectionMetric_periodic D a b
  have hcont := (smooth_shiftBelt_pair hx hf).continuous
  have hper1 (c d : ℝ) : f (shiftBelt x (c+2*Real.pi) d)=f (shiftBelt x c d) := by
    simpa only [shiftBelt_add,add_zero] using (hp (shiftBelt x c d) (shiftBelt_mem hx c d)).1
  have hper2 (c d : ℝ) : f (shiftBelt x c (d+2*Real.pi))=f (shiftBelt x c d) := by
    simpa only [shiftBelt_add,add_zero] using (hp (shiftBelt x c d) (shiftBelt_mem hx c d)).2
  have horb (t : ℝ) : f (shiftBelt x (t*Ω₁) (t*Ω₂))=f (shiftBelt x 0 0) := by
    rw [shiftBelt_eq,shiftBelt_eq]
    have h := congr_fun (congr_fun (sectionMetric_helixInvariant D (show x 0∈Ioo (-1:ℝ) 1 from hx)
      (x 1) (x 2) t) a) b
    simpa [f] using h
  have h := constant_on_torus2_of_orbit_const hΩ₁ hIrr
    (f := fun c d => f (shiftBelt x c d)) hcont hper1 hper2 horb c d
  simpa only [shiftBelt_zero] using h

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
