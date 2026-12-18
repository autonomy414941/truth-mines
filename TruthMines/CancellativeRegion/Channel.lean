module

public import TruthMines.CancellativeRegion.Corner
public import TruthMines.BlackwellFeedback.Separation

/-!
# Application to nonadaptive fixed-length zero-error codes

The input words are determined by their sets of zero coordinates.
With the second word fixed, erasing its zeros from the first set
leaves all the information in the output.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative

open Finset Filter Real
open scoped Classical
open TruthMines.BMC TruthMines.BMC.Feedback
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {A B : Type} [Fintype A] [Fintype B] {n : ℕ}

private def family (u : A → Word Bool n) : Family (Fin n) :=
  univ.image (silent ∘ u)

private theorem from_code {u : A → Word Bool n} {v : B → Word Bool n}
    (h : ∀ b, Function.Injective (fun a ↦ output (v b) (u a))) :
    Decodes (family u) (family v) := by
  intro s hs s' hs' t ht e
  obtain ⟨a,_,rfl⟩ := mem_image.mp hs
  obtain ⟨a',_,rfl⟩ := mem_image.mp hs'
  obtain ⟨b,_,rfl⟩ := mem_image.mp ht
  have he : a = a' := h b (Feedback.cancel e)
  rw [he]

omit [Fintype B] in
private theorem size_code [Nonempty B] {u : A → Word Bool n} {v : B → Word Bool n}
    (h : ∀ b, Function.Injective (fun a ↦ output (v b) (u a))) :
    (family u).card = Fintype.card A := by
  obtain ⟨b⟩ := ‹Nonempty B›
  unfold family
  rw [card_image_of_injective,card_univ]
  intro a a' e
  exact h b (Feedback.cancel (congrArg (fun s ↦ s \ silent (v b)) e))

/-- If the second zero-error rate is 1−d, the first is at most
101d/42. The inequality is homogeneous in the block length. -/
theorem no_feedback_corner [Nonempty A] [Nonempty B]
    {u : A → Word Bool n} {v : B → Word Bool n} (h : NoFeedback u v) :
    42 * log (Fintype.card A) ≤ 101 * (n * log 2 - log (Fintype.card B)) := by
  have hl (b : B) : Function.Injective (fun a ↦ output (v b) (u a)) := by
    intro a a' e
    apply h.2 b
    funext j
    simpa [output,Bool.and_comm] using congrFun e j
  have hu : family u ⊆ (univ : Finset (Fin n)).powerset :=
    fun _ _ ↦ mem_powerset.mpr (subset_univ _)
  have hv : family v ⊆ (univ : Finset (Fin n)).powerset :=
    fun _ _ ↦ mem_powerset.mpr (subset_univ _)
  have hh := corner_bound (from_code hl) (from_code h.1) hu hv
    (univ_nonempty.image _) (univ_nonempty.image _)
  rwa [size_code hl,size_code h.1,card_univ,Fintype.card_fin] at hh


end TruthMines.Cancellative
