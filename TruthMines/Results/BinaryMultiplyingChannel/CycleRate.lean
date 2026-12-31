module

public import TruthMines.Results.BinaryMultiplyingChannel.Pole

/-!
# An AND on the biased cycle

Ask whether both positions avoid the pole. With either observation fixed
in the two active positions, the two opposite outputs occur with the
prescribed multiplicities. Pay for every retained edge.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Pole

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset
open scoped Classical

variable {P R S : Type} (e : S ↪ Stamp P R) (m : Fin 3)

private def switch : ((Bool × Stamp P R) × R) ≃ ((Bool × R) × Stamp P R) where
  toFun z := ((z.1.1, z.2), z.1.2)
  invFun z := ((z.1.1, z.2), z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype P] [Fintype R] [Fintype S] [Nonempty P] [Nonempty R] [Nonempty S]

omit [Nonempty P] in
private theorem left_bound :
    2 * mass R * ent (mass (Stamp P R)) (mass S) ≤ info (ask e m) (left e m) := by
  have hh := info_learn (ask e m) (left e m) (neither e m) (onlyRight e m)
    (fun z ↦ (dest (m, z.1), .inr z)) (neither_inj e m) (right_inj e m)
    (neither_yes e m) (right_no e m) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [mass_prod, show mass Bool = 2 by simp [mass]] at hh
  exact hh

omit [Fintype S] [Nonempty S] in
private theorem right_bound :
    2 * mass (Stamp P R) * ent (mass R) (mass P) ≤ info (ask e m) (right e m) := by
  have hh := info_learn (ask e m) (right e m) (neither e m ∘ switch) (onlyLeft e m)
    (fun z ↦ (dest (m, !z.1), z.2)) ((neither_inj e m).comp switch.injective) (left_inj e m)
    (fun _ ↦ neither_yes e m _) (left_no e m)
    (fun z ↦ neither_right e m (switch z)) (fun _ ↦ rfl)
  rw [mass_prod, show mass Bool = 2 by simp [mass]] at hh
  exact hh

def gain (d p r s : ℝ) : ℝ :=
  price * (2 * r * ent d s + 2 * d * ent r p) - 4 * (r * d + r * s + d * p)

private theorem paid : gain (mass (Stamp P R)) (mass P) (mass R) (mass S) ≤
    total (left e m) (right e m) := by
  have hj : Joint (left e m) (right e m) :=
    (joint_cycle.on_piece flag m).on_piece (keep e m) true
  have hh := hj.paid_only (ask e m) (off m) (off m) (fun _ ↦ rfl) (left_bound e m) (right_bound e m)
  unfold gain
  linarith [size e m]

include e in
private theorem chosen_bound : gain (mass (Stamp P R)) (mass P) (mass R) (mass S) ≤
    total (piece flag m (cx : Cycle (Stamp P R) → _)) (piece flag m cy) := by
  have hl : Local (piece flag m (cy : Cycle (Stamp P R) → _)) (keep e m) := by
    intro w v hw
    change cy w.val = cy v.val at hw
    rw [keep, keep, hw]
  exact (paid e m).trans ((joint_cycle.on_piece flag m).keep_right (keep e m) hl true)

include e in
theorem bound :
    3 * gain (mass (Stamp P R)) (mass P) (mass R) (mass S) ≤
      total (cx : Cycle (Stamp P R) → _) cy := by
  have hl : Local (cx : Cycle (Stamp P R) → _) flag := fun _ _ he ↦ congrArg point he
  refine le_trans ?_ (joint_cycle.free flag hl)
  rw [Fin.sum_univ_three]
  linarith [chosen_bound e 0, chosen_bound e 1, chosen_bound e 2]

end TruthMines.BMC.Pole
