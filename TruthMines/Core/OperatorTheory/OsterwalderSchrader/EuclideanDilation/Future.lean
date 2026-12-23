module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation.Action

/-!
# The Euclidean future and its physical form

Throughout the closed positive-time subspace, values at negative times
are determined by evaluation at zero. The physical inner product factors
through the latter evaluation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation

open scoped NNReal Topology

open HermitianFlow

namespace Ambient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : ℝ≥0 → H →L[ℂ] H} [Fact (kernel C).PosSemidef]

/-- The closed span of translates at nonnegative times. -/
def future (C : ℝ≥0 → H →L[ℂ] H) [Fact (kernel C).PosSemidef] :
    Submodule ℂ (Ambient C) :=
  (Submodule.span ℂ {v | ∃ (t : ℝ≥0) (x : H), atTime C t x = v}).topologicalClosure

theorem atTime_future (t : ℝ≥0) (x : H) : atTime C t x ∈ future C :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨t, x, rfl⟩)

private theorem extend_future {p : Ambient C → Prop}
    (hc : IsClosed {f | p f}) (h0 : p 0)
    (ha : ∀ f g, p f → p g → p (f + g)) (hs : ∀ (c : ℂ) f, p f → p (c • f))
    (ht : ∀ (t : ℝ≥0) (x : H), p (atTime C t x)) {f : Ambient C}
    (hf : f ∈ future C) : p f := by
  refine closure_minimal (s :=
    (Submodule.span ℂ {v | ∃ (t : ℝ≥0) (x : H), atTime C t x = v} : Set (Ambient C))) ?_ hc hf
  intro g hg
  change p g
  induction hg using Submodule.span_induction with
  | mem g h => obtain ⟨t, x, rfl⟩ := h; exact ht t x
  | zero => exact h0
  | add f g _ _ hf hg => exact ha f g hf hg
  | smul a f _ hf => exact hs a f hf

theorem translate_future (a : ℝ) (ha : 0 ≤ a) {f : Ambient C} (hf : f ∈ future C) :
    translate C a f ∈ future C := by
  refine extend_future (p := fun v => translate C a v ∈ future C)
    ((Submodule.isClosed_topologicalClosure _).preimage (translate C a).continuous)
    (by simp) (fun u v hu hv => by rw [map_add]; exact Submodule.add_mem _ hu hv)
    (fun c v hv => by rw [map_smul]; exact Submodule.smul_mem _ _ hv) ?_ hf
  intro t x
  rw [translate_atTime]
  exact atTime_future (C := C) ⟨a + t, add_nonneg ha t.property⟩ x

private theorem nndist_neg_coe (s t : ℝ≥0) : nndist (-(s : ℝ)) (t : ℝ) = s+t := by
  apply NNReal.eq
  rw [coe_nndist, Real.dist_eq, NNReal.coe_add,
    abs_of_nonpos (show -(s : ℝ) - (t : ℝ) ≤ 0 from
      sub_nonpos.mpr ((neg_nonpos.mpr (NNReal.coe_nonneg s)).trans (NNReal.coe_nonneg t)))]
  ring

theorem past (h : HermitianFlow C) {f : Ambient C} (hf : f ∈ future C) (s : ℝ≥0) :
    f (-(s : ℝ)) = C s (f 0) := by
  refine extend_future (p := fun v => v (-(s : ℝ)) = C s (v 0))
    (isClosed_eq (RKHS.continuous_eval_const (H := Ambient C) (-(s : ℝ)))
      ((C s).continuous.comp (RKHS.continuous_eval_const (H := Ambient C) 0)))
    (by simp) (fun u v hu hv => by simp [hu, hv])
    (fun c v hv => by simp [hv]) ?_ hf
  intro t x
  rw [value, value, nndist_neg_coe, h.add]
  have ht : nndist (0 : ℝ) t = t := by simp
  rw [ht]

theorem reflected (h : HermitianFlow C) {f g : Ambient C} (hf : f ∈ future C)
    (hg : g ∈ future C) :
    inner ℂ (reverse C f) g = inner ℂ (f 0) (g 0) := by
  refine extend_future (p := fun v => inner ℂ (reverse C f) v = inner ℂ (f 0) (v 0))
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (RKHS.continuous_eval_const (H := Ambient C) 0)))
    (by simp) (fun u v hu hv => by simp [inner_add_right, hu, hv])
    (fun c v hv => by simp [inner_smul_right, hv]) ?_ hg
  intro t x
  have ht : nndist (0 : ℝ) t = t := by simp
  rw [value, ht, ← h.symmetric, ← past h hf, ← reverse_value f (t : ℝ)]
  exact RKHS.inner_kerFun _ _ _

end Ambient

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation
