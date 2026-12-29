module

public import TruthMines.Results.LatticeSpectralCondition.FiberBound

/-!
# Passing a common spectral support from local vectors to the completion
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

open MeasureTheory Set
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A closed constraint seen by the projected elements of a dense family
holds on the entire vacuum complement. No uniform bounds on the norms
of the local approximants are required. -/
theorem support_of_projected_dense {ι : Type*}
    (Φ : C(X, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) {d : ι → H} (hd : DenseRange d)
    {K : Set X} (hK : IsClosed K)
    (hb : ∀ i, (vectorMeasure Φ (d i - inner ℂ Ω (d i) • Ω)).support ⊆ K)
    {v : H} (hv : inner ℂ Ω v = 0) : (vectorMeasure Φ v).support ⊆ K := by
  intro p hp
  by_contra h
  obtain ⟨g, hg, hg1, hgI⟩ := exists_continuous_zero_one_of_isClosed hK
    isClosed_singleton (disjoint_singleton_right.mpr h)
  let P : H → H := fun y => y - inner ℂ Ω y • Ω
  have hP : Continuous P := by unfold P; fun_prop
  have hz : inner ℂ (P v) (Φ (realLift g) (P v)) = 0 := by
    refine hd.induction_on (p := fun y => inner ℂ (P y) (Φ (realLift g) (P y)) = 0)
      v (isClosed_eq (hP.inner ((Φ (realLift g)).continuous.comp hP)) continuous_const) ?_
    intro i
    rw [← integral_vectorMeasure]
    apply integral_eq_zero_of_ae
    filter_upwards [Measure.support_mem_ae (μ := vectorMeasure Φ (P (d i)))] with x hx
    change (g x : ℂ) = 0
    exact_mod_cast hg (hb i hx)
  have hpv : P v = v := by simp [P, hv]
  rw [hpv, ← integral_vectorMeasure] at hz
  change (∫ x, (g x : ℂ) ∂vectorMeasure Φ v) = 0 at hz
  have hr : (∫ x, (g x : ℂ) ∂vectorMeasure Φ v) =
      ((∫ x, g x ∂vectorMeasure Φ v : ℝ) : ℂ) := integral_ofReal
  rw [hr, Complex.ofReal_eq_zero] at hz
  have hae := (integral_eq_zero_iff_of_nonneg (f := g) (μ := vectorMeasure Φ v)
    (fun x => (hgI x).1) (g.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).mp hz
  have h0 : g p = 0 := Measure.support_subset_of_isClosed
    (t := {x | g x = 0}) (isClosed_eq g.continuous continuous_const) hae hp
  exact zero_ne_one (h0.symm.trans (hg1 (mem_singleton _)))

end TruthMines.LatticeSpectralCondition
