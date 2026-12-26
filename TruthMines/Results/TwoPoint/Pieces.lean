module

public import TruthMines.Results.TwoPoint.Projection
public import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Selecting a countable family of differentiable graph pieces -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Metric
namespace TruthMines.Results.TwoPoint

namespace Projection

variable {E : Set Plane} {μ : Measure Plane} {m r δ K ε : ℝ} {p q : Plane}

/-- A graph restricted to a unit neighborhood of a real parameter. -/
structure Piece where
  m : ℝ
  f : ℝ → ℝ
  c : ℝ
  K : ℝ≥0
  lip : LipschitzWith K f

namespace Piece

def domain (P : Piece) := Ioo (P.c - 1) (P.c + 1) ∩ {t | DifferentiableAt ℝ P.f t}
def point (P : Piece) := graph P.m P.f
def trace (P : Piece) := P.point '' P.domain

theorem measurable_domain (P : Piece) : MeasurableSet P.domain :=
  measurableSet_Ioo.inter (measurableSet_of_differentiableAt ℝ _)

theorem inj (P : Piece) : Function.Injective P.point := graph_inj _ _

@[fun_prop] theorem continuous_point (P : Piece) : Continuous P.point := by
  have hh := P.lip.continuous
  unfold point graph
  fun_prop

theorem measurable_trace (P : Piece) : MeasurableSet P.trace :=
  P.measurable_domain.image_of_measurable_injOn P.continuous_point.measurable P.inj.injOn

theorem diff (P : Piece) {t : ℝ} (ht : t ∈ P.domain) : DifferentiableAt ℝ P.point t := by
  have hh : DifferentiableAt ℝ P.f t := ht.2
  exact hh.prodMk (differentiableAt_id.add (hh.const_mul _))

end Piece

theorem image_null (m : ℝ) (h : length E = 0) : volume (level m '' E) = 0 := by
  have hl : LipschitzWith ⟨1 + |m|,by positivity⟩ (level m) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [Real.dist_eq, chord, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    change _ ≤ (1 + |m|) * max |p.1-q.1| |p.2-q.2|
    rw [add_mul, one_mul]
    exact add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
  have hh := hl.hausdorffMeasure_image_le zero_le_one E
  change μH[1] (level m '' E) ≤ _ * length E at hh
  rw [hausdorffMeasure_real, h, mul_zero] at hh
  exact le_zero_iff.mp hh

theorem pure_of_pieces (h : ∀ P : Piece, length (P.trace ∩ E) = 0) : Pure E := by
  intro m K f hf
  let P := fun i : ℤ => Piece.mk m f i K hf
  have hcov : graph m f ⁻¹' E ⊆ {t | ¬ DifferentiableAt ℝ f t} ∪
      ⋃ i, level m '' ((P i).trace ∩ E) := by
    intro b hb
    by_cases hd : DifferentiableAt ℝ f b
    · have hdom : b ∈ (P ⌊b⌋).domain :=
        ⟨⟨by change (⌊b⌋ : ℝ) - 1 < b; linarith [Int.floor_le b],Int.lt_floor_add_one b⟩,hd⟩
      exact .inr (mem_iUnion.mpr ⟨⌊b⌋, graph m f b, ⟨⟨b,hdom,rfl⟩,hb⟩,level_graph m f b⟩)
    · exact .inl hd
  refine measure_mono_null hcov (measure_union_null (ae_iff.mp hf.ae_differentiableAt) ?_)
  exact measure_iUnion_null fun i => image_null m (h (P i))

theorem select_pieces (he : MeasurableSet E) [SigmaFinite (length.restrict E)] :
    ∃ P : ℕ → Piece, Pure (E \ ⋃ n, (P n).trace) := by
  obtain ⟨D,hD,hc,hd⟩ := Measure.exists_ae_subset_biUnion_countable (length.restrict E)
    (C := range Piece.trace) (by rintro _ ⟨P,rfl⟩; exact P.measurable_trace)
  let P₀ : Piece := ⟨0,fun _ => 0,0,0,LipschitzWith.const _⟩
  obtain ⟨T,ht⟩ := (hc.insert P₀.trace).exists_eq_range (insert_nonempty _ _)
  have ht' (n : ℕ) : ∃ P : Piece, P.trace = T n := by
    have hh : T n ∈ insert P₀.trace D := ht.symm ▸ mem_range_self n
    rcases hh with hh | hh
    · exact ⟨P₀,hh.symm⟩
    · exact hD hh
  choose P hP using ht'
  refine ⟨P,pure_of_pieces fun Q => ?_⟩
  have hz : length.restrict E (Q.trace \ ⋃₀ D) = 0 := by
    have hh : ∀ᵐ p ∂length.restrict E, p ∈ Q.trace → p ∈ ⋃₀ D := hd Q.trace ⟨Q,rfl⟩
    refine measure_mono_null ?_ (ae_iff.mp hh)
    exact fun _ hx h' => hx.2 (h' hx.1)
  rw [Measure.restrict_apply' he] at hz
  have hu : ⋃₀ D ⊆ ⋃ n, (P n).trace := by
    simp_rw [hP, ← sUnion_range, ← ht]
    exact sUnion_mono (subset_insert _ _)
  refine measure_mono_null ?_ hz
  exact fun _ hx => ⟨⟨hx.1,fun h => hx.2.2 (hu h)⟩,hx.2.1⟩

end Projection

end TruthMines.Results.TwoPoint
