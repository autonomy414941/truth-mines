module

public import TruthMines.Results.TwoPoint.PureNull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Sparse case of the Besicovitch projection theorem -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Metric
namespace TruthMines.Results.TwoPoint

namespace Projection

variable {E : Set Plane} {μ : Measure Plane} {m r δ K ε : ℝ} {p q : Plane}

theorem sparse_mono (hs : Sparse E) {A : Set Plane} (ha : A ⊆ E) : Sparse A :=
  fun a b h s hs' t ht u hu => hs a b h s (ha hs') t (ha ht) u (ha hu)

theorem Pure.mono (h : Pure E) {A : Set Plane} (ha : A ⊆ E) : Pure A :=
  fun m K f hf => measure_mono_null (preimage_mono ha) (h m K f hf)

def left (E : Set Plane) (r : ℚ) := {p ∈ E | p.1 < r}

theorem isolated_cover (hs : Sparse E) (m : ℝ) :
    level m '' E ⊆ ⋃ r : ℚ, level m '' {p ∈ left E r | isolated (left E r) p m} := by
  have hh (p q : Plane) (hp : p ∈ E) (hq : q ∈ E)
      (he : level m p = level m q) (hl : p.1 < q.1) :
      ∃ r : ℚ, p ∈ left E r ∧ isolated (left E r) p m := by
    obtain ⟨r,h₁,h₂⟩ := exists_rat_btwn hl
    refine ⟨r,⟨hp,h₁⟩,?_⟩
    rintro z ⟨hz,hz'⟩ he'
    have hne : p ≠ q := fun h => hl.ne (congr_arg Prod.fst h)
    have hne' : q ≠ z := fun h => (hz'.trans h₂).ne (congr_arg Prod.fst h.symm)
    exact (((two_levels hs m p hp q hq z hz he he'.symm).resolve_left hne).resolve_right hne').symm
  rintro _ ⟨p,hp,rfl⟩
  by_cases hi : isolated E p m
  · obtain ⟨r,hr,_⟩ := exists_rat_btwn (show p.1 < p.1+1 by linarith)
    exact mem_iUnion.mpr ⟨r,p,⟨⟨hp,hr⟩,fun q hq => hi q hq.1⟩,rfl⟩
  · unfold isolated at hi
    push Not at hi
    obtain ⟨q,hq,he,hne⟩ := hi
    rcases lt_or_gt_of_ne (show q.1 ≠ p.1 from fun he' => hne (same_first he he')) with h | h
    · obtain ⟨r,hr,hiso⟩ := hh q p hq hp he h
      exact mem_iUnion.mpr ⟨r,q,⟨hr,hiso⟩,he⟩
    · obtain ⟨r,hr,hiso⟩ := hh p q hp hq he.symm h
      exact mem_iUnion.mpr ⟨r,p,⟨hr,hiso⟩,rfl⟩

theorem finite_projection (he : MeasurableSet E) (hs : Sparse E) (hu : Pure E)
    (hf : length E < ∞) : ∀ᵐ m, |m| ≤ 1 → volume (level m '' E) = 0 := by
  have hl (r : ℚ) : MeasurableSet (left E r) :=
    he.inter (measurableSet_lt measurable_fst measurable_const)
  have hsub (r : ℚ) : left E r ⊆ E := fun _ h => h.1
  filter_upwards [ae_all_iff.mpr fun r => ae_isolated_null (hl r) (sparse_mono hs (hsub r))
    (hu.mono (hsub r)) ((measure_mono (hsub r)).trans_lt hf)] with m h
  exact fun hm => measure_mono_null (isolated_cover hs m) (measure_iUnion_null fun r => h r hm)

/-- A sparse Borel set of σ-finite length which is null on Lipschitz graphs
has null projection for almost all slopes in the unit interval. -/
theorem projection (he : MeasurableSet E) (hs : Sparse E) (hu : Pure E)
    {S : Set Plane} (hes : E ⊆ S) [SigmaFinite (length.restrict S)] :
    ∀ᵐ m ∂volume.restrict (Icc (-1:ℝ) 1), volume (level m '' E) = 0 := by
  let μ := length.restrict S
  let A := fun i => spanningSets μ i ∩ E
  have hf (i : ℕ) : length (A i) < ∞ := by
    have hh := measure_spanningSets_lt_top μ i
    unfold μ at hh
    rw [Measure.restrict_apply (measurableSet_spanningSets _ _)] at hh
    exact (measure_mono (inter_subset_inter_right _ hes)).trans_lt hh
  have ha (i : ℕ) : A i ⊆ E := inter_subset_right
  have hh (i : ℕ) := finite_projection ((measurableSet_spanningSets μ i).inter he)
    (sparse_mono hs (ha i)) (hu.mono (ha i)) (hf i)
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hh),ae_restrict_mem measurableSet_Icc] with m h hm
  have heq : ⋃ i, A i = E := by simp [A, ← iUnion_inter, iUnion_spanningSets]
  rw [← heq, image_iUnion]
  exact measure_iUnion_null fun i => h i (abs_le.mpr hm)

end Projection

end TruthMines.Results.TwoPoint
