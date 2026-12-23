module

public import TruthMines.LatticeSpectralCondition.Wilson.Glue
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.Order
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Reflection positivity of the reference law
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Wilson

open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory Filter
open scoped Topology ComplexOrder

variable (i : Fin 3) {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure (LinkField G))

/-- Reflection positivity of a weight relative to a reference law. -/
def PositiveWeight (w : LinkField G → ℝ) : Prop :=
  ∀ F : LinkField G → ℂ, Continuous F → DependsOn F (positive i) →
    0 ≤ ∫ u, (w u : ℂ) * (star (F (mirror i u)) * F u) ∂μ

/-- Reflection positivity of the law itself. -/
def DiagonalRP : Prop :=
  ∀ F : LinkField G → ℂ, Continuous F → DependsOn F (positive i) →
    0 ≤ ∫ u, star (F (mirror i u)) * F u ∂μ

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem restrict_glue {F : LinkField G → ℂ} (hd : DependsOn F (positive i))
    (b u v : LinkField G) : F (glue i (b,u,v)) = F (glue i (b,u,1)) := by
  apply hd
  intro e he
  change 0 ≤ level i e at he
  simp only [glue, ite_eq_right (not_lt.mpr he)]

private theorem compact_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → ℂ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- For a Haar sample the two halves, after reflection, are independent
copies conditional on the boundary. The resulting integral is a mean
of absolute squares. -/
theorem haar_rp : PositiveWeight i μ 1 := by
  intro F hF hd
  simp only [Pi.one_apply, Complex.ofReal_one, one_mul]
  have hG : Continuous (fun u => star (F (mirror i u)) * F u) :=
    (hF.comp (continuous_mirror i)).star.mul hF
  have hg := (continuous_glue i (G := G))
  rw [← glue_law i μ, integral_map hg.aemeasurable hG.aestronglyMeasurable,
    integral_prod _ (compact_integrable
      (show Continuous (fun x : Triple G => star (F (mirror i (glue i x))) * F (glue i x))
       from hG.comp hg))]
  apply integral_nonneg
  intro b
  dsimp only [Pi.zero_apply]
  have hb : Continuous fun p : LinkField G × LinkField G =>
      star (F (mirror i (glue i (b,p)))) * F (glue i (b,p)) :=
    (hG.comp hg).comp (continuous_const.prodMk continuous_id)
  rw [integral_prod _ (compact_integrable hb)]
  simp only [glue_mirror]
  have he (u v : LinkField G) : star (F (glue i (b,v,u))) * F (glue i (b,u,v)) =
      star (F (glue i (b,v,1))) * F (glue i (b,u,1)) := by
    rw [restrict_glue i hd b v u, restrict_glue i hd b u v]
  simp_rw [he, integral_mul_const, integral_const_mul, Complex.star_def, integral_conj]
  exact star_mul_self_nonneg _

end TruthMines.LatticeSpectralCondition.Wilson
