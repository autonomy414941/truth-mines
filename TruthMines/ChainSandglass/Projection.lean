module

public import TruthMines.ChainSandglass.Test

/-!
# Tensorizing the tests

Each fixed opposite message must allow decoding from the
appropriate projection. Injectivity bounds the sum of product
probabilities by one. The two budgets are coupled by their
entrywise product, so the rectangular matrix inequality applies.
-/

@[expose] public section

noncomputable section

namespace TruthMines.ChainSandglass

open Finset Real
open scoped Classical

variable {I : Type*}

abbrev Box (d : I → ℕ) := ∀ i, Letter (d i)

/-- A weaker hypothesis than recovery. The decoder also knows the
opposite input in each direction. -/
def Cancels {L : Type*} [Lattice L] (F G : Finset L) : Prop :=
  (∀ b ∈ G, Set.InjOn (fun a ↦ a ⊔ b) (F : Set L)) ∧
  (∀ a ∈ F, Set.InjOn (fun b ↦ a ⊓ b) (G : Set L))

variable [Fintype I] {d : I → ℕ} {F G : Finset (Box d)}

private theorem budget (e : Box d → Box d) (he : Set.InjOn e (F : Set (Box d)))
    (f : ∀ i, Letter (d i) → ℝ) (hf : ∀ i z, 0 ≤ f i z) (hu : ∀ i, ∑ z, f i z ≤ 1) :
    ∑ a ∈ F, ∏ i, f i (e a i) ≤ 1 := by
  have hh : ∑ w : Box d, ∏ i, f i (w i) ≤ 1 := by
    rw [← Fintype.prod_sum f]
    exact prod_le_one₀ (fun i _ ↦ sum_nonneg fun z _ ↦ hf i z) (fun i _ ↦ hu i)
  exact le_trans (sum_le_sum_of_injOn e he (subset_univ _) (fun _ _ ↦ le_rfl)
    (fun _ _ _ ↦ prod_nonneg fun i _ ↦ hf i _)) hh

theorem tests (h : Cancels F G) (T : ∀ i, Test (d i)) :
    (∑ a ∈ F, ∏ i, (T i).r (a i)) * (∑ b ∈ G, ∏ i, (T i).s (b i)) ≤ 1 := by
  refine TruthMines.Cancellative.Density.rectangle F G
    (fun a ↦ ∏ i, (T i).r (a i)) (fun b ↦ ∏ i, (T i).s (b i))
    (fun a b ↦ ∏ i, (T i).M (b i) ((a ⊔ b) i))
    (fun b a ↦ ∏ i, (T i).N (a i) ((a ⊓ b) i))
    (fun _ ↦ prod_nonneg fun i _ ↦ ((T i).r_bounds _).1)
    (fun _ ↦ prod_nonneg fun i _ ↦ ((T i).s_bounds _).1)
    (fun _ _ ↦ prod_nonneg fun i _ ↦ (T i).m_nn ..)
    (fun _ _ ↦ prod_nonneg fun i _ ↦ (T i).n_nn ..) ?_ ?_ ?_
  · intro b hb
    exact budget _ (h.1 b hb) (fun i ↦ (T i).M (b i)) (fun i ↦ (T i).m_nn _)
      (fun i ↦ (T i).m_sum _)
  · intro a ha
    exact budget _ (h.2 a ha) (fun i ↦ (T i).N (a i)) (fun i ↦ (T i).n_nn _)
      (fun i ↦ (T i).n_sum _)
  intro a _ b _
  rw [← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ (T i).factor _ _


end TruthMines.ChainSandglass
