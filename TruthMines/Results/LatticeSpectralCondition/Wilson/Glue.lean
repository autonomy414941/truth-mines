module

public import TruthMines.Results.LatticeSpectralCondition.Wilson.Mirror
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactHaarProbability
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Splitting Haar samples across the reflection plane
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Wilson

open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory Filter
open scoped Topology

variable (i : Fin 3) {G : Type*} [Group G]

abbrev Triple (G : Type*) := LinkField G × LinkField G × LinkField G

/-- Independent samples on the plane and on each of its two sides. -/
def glue (w : Triple G) : LinkField G := fun e =>
  if 0 < level i e then w.2.1 e else
  if level i e < 0 then mirror i w.2.2 e else w.1 e

theorem glue_lift (g : LinkField G) :
    ∃ a b : Triple G, ∀ w, g * glue i w = glue i (a*w*b) := by
  obtain ⟨a, b, h⟩ := lift_mul i g
  refine ⟨(g,g,a), (1,1,b), fun w => ?_⟩
  funext e
  simp only [glue, Prod.fst_mul, Prod.snd_mul, mul_one, h, Pi.mul_apply, Pi.one_apply]
  split_ifs <;> rfl

theorem glue_mirror (w : Triple G) :
    mirror i (glue i w) = glue i (w.1,w.2.2,w.2.1) := by
  funext e
  rcases lt_trichotomy (level i e) 0 with h|h|h
  · have h' : 0 < level i (edge i e) := by rw [level_edge]; omega
    simp [mirror, glue, h', h, not_lt.mpr h.le]
  · obtain ⟨he, hr⟩ := edge_fixed i h
    simp [mirror, glue, he, hr, h]
  · have he := congrFun (mirror_involutive i w.2.2) e
    have h' : level i (edge i e) < 0 := by rw [level_edge]; omega
    simpa only [mirror, glue, ite_eq_left h, ite_eq_right (not_lt.mpr h'.le), ite_eq_left h']
      using he

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem continuous_glue : Continuous (glue i (G := G)) := by
  apply continuous_pi
  intro e
  unfold glue
  split_ifs
  · exact (continuous_apply e).comp (continuous_fst.comp continuous_snd)
  · exact (continuous_apply e).comp ((continuous_mirror i).comp
      (continuous_snd.comp continuous_snd))
  · exact (continuous_apply e).comp continuous_fst

variable [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure (LinkField G)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- The gluing still has the full Haar law. Left invariance of its image
follows by lifting each left multiplication to the three samples. -/
theorem glue_law : (μ.prod (μ.prod μ)).map (glue i) = μ := by
  let ν := μ.prod (μ.prod μ)
  have hg := (continuous_glue i (G := G)).measurable
  have : Measure.IsMulLeftInvariant ν := by
    constructor
    intro a
    exact ((measurePreserving_mul_left μ a.1).prod
      ((measurePreserving_mul_left μ a.2.1).prod
        (measurePreserving_mul_left μ a.2.2))).map_eq
  have : Measure.IsMulRightInvariant ν :=
    CompactHarmonic.compactProbability_isMulRightInvariant ν
  let ρ := ν.map (glue i)
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2
    inferInstance
  have : ρ.IsMulLeftInvariant := by
    constructor
    intro g
    obtain ⟨a,b,hh⟩ := glue_lift i g
    have he : (g * ·) ∘ glue i = (glue i ∘ (· * b)) ∘ (a * ·) := funext hh
    unfold ρ
    rw [Measure.map_map (measurable_const_mul _) hg, he, ← Measure.map_map
      (hg.comp (measurable_mul_const _)) (measurable_const_mul _),
      Measure.IsMulLeftInvariant.map_mul_left_eq_self, ← Measure.map_map hg (measurable_mul_const _),
      Measure.IsMulRightInvariant.map_mul_right_eq_self]
  have : μ.IsOpenPosMeasure :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ) Set.univ isCompact_univ (by simp)
  have : ρ.IsOpenPosMeasure :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := ρ) Set.univ isCompact_univ (by simp)
  have : μ.IsHaarMeasure := ⟨⟩
  have : ρ.IsHaarMeasure := ⟨⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure ρ μ

end TruthMines.LatticeSpectralCondition.Wilson
