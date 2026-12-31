module

public import TruthMines.Results.BinaryMultiplyingChannel.Alphabet

/-!
# Unmarked leftovers

Outside the groups, the left terminal has no heavy symbol. Disclose the
right heavy flag by compression. In the remaining gaps use the ordinary
centrality query.
-/

@[expose] public section

noncomputable section

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

namespace TruthMines.BMC

open scoped Classical

variable {U T D : Type}

def remaining : Light U T D ≃ Subtype (unmarked (heavy : Elbow U T D → Prop)) :=
  branchEquiv Sum.inr Sum.inr_injective (fun _ ↦ by simp [unmarked, heavy]) (by
    rintro (a | b) h <;> simp [unmarked, heavy] at h ⊢)

variable [Fintype U] [Fintype T] [Fintype D] [Nonempty U] [Nonempty T]

private theorem light_bound :
    baseGain (mass U) (mass T) ≤ total (nx : Light U T D → _) ny := by
  let f : Light U T D → Bool := Sum.isLeft
  have hf (w : Light U T D) : f w = wide (ny w) := by cases w <;> rfl
  have hl : Local (ny : Light U T D → _) f := by
    intro w v hw
    rw [hf, hf, hw]
  let e : Gap U T ≃ {w // f w = false} :=
    branchEquiv Sum.inr Sum.inr_injective (fun _ ↦ rfl) (by
      rintro (a | b) h <;> simp [f] at h ⊢)
  refine le_trans ?_ (joint_light.keep_right f hl false)
  refine gap_bound.trans_eq (total_congr e (fun _ _ ↦ Iff.rfl) ?_)
  intro w v
  exact Sum.inr.injEq _ _ |>.symm.to_iff

theorem leftover_bound :
    baseGain (mass U) (mass T) / mass (Light U T D) ≤
      credit (branch (unmarked heavy) (lx : Elbow U T D → _)) (branch (unmarked heavy) ly) := by
  rw [div_le_iff₀ (mass_pos _), mul_comm, ← credit_congr
    (remaining (U := U) (T := T) (D := D))
    (x := nx) (y := ny) (by
      intro i j
      change nx i = nx j ↔ Sum.inr (α := D) (nx i) = .inr (nx j)
      simp) (fun _ _ ↦ Iff.rfl)]
  exact light_bound

end TruthMines.BMC
