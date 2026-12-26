module

public import TruthMines.Results.SharpBias.Reduce
public import TruthMines.Results.SharpBias.Generic
public import TruthMines.Results.SharpBias.Kernels
public import TruthMines.Results.SharpBias.Indicators

/-! Sharp binomial moments for the rank deficiency of a contraction. -/

@[expose] public section

namespace TruthMines.Results.SharpBias
open Finset
noncomputable section

variable {F I J O : Type} [Field F] [Fintype F] [Fintype I] [DecidableEq I] [Fintype J] [Fintype O]
variable {T : O → I → J → F} {r : ℕ}

private theorem moment_succ (h : GeomAtLeast T r) {k : ℕ} (hk : k+1 ≤ r) :
    ∑ x : I → F, (r - (contraction T x).rank).choose (k+1) ≤
      Fintype.card F ^ (Fintype.card I - (k+1)) * r.choose (k+1) := by
  classical
  obtain ⟨hi,hj⟩ := h.sides
  let e : I ≃ Fin (k+1) ⊕ Fin (Fintype.card I - (k+1)) :=
    Fintype.equivOfCardEq (by simp; omega)
  let f : J ≃ Fin (r-k) ⊕ Fin (Fintype.card J - (r-k)) :=
    Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨E, _, _, _, a, b, ht⟩ := generic_planes h e f (by simp; omega)
  let n := nullity T f b
  choose g hg hz using fiber_coordinates T f b
  have he : ∀ o, pair (liftTensor E T o) (ground E n) (rise f b (coord g)) = 0 := by
    intro o
    funext w
    simpa [pair, ground, rise, coord, Finset.sum_apply, n] using hz w.1 w.2 o
  obtain ⟨B,hB,hd,W,hw,hu,ha⟩ := grid_bound
    (by simp : Fintype.card (Fin (k+1)) ≤ k+1) ht he
    (Fintype.one_lt_card (α := F)) (fresh F) (ground_frob (K := E))
  have hl := fiber_bound g hg (k+1) hw hu (mark_acts ha)
  have heq : Fintype.card (Fin (r-k)) + k + 1 - 1 = r := by simp; omega
  rw [heq, Fintype.card_fin] at hd
  refine le_trans ?_ (hl.trans hd)
  apply sum_le_sum
  intro x hx
  have hh := nullity_bound T f b x
  rw [Fintype.card_fin] at hh
  exact Nat.choose_le_choose _ (by omega)

theorem moment (h : GeomAtLeast T r) {k : ℕ} (hk : k ≤ r) :
    ∑ x : I → F, (r - (contraction T x).rank).choose k ≤
      Fintype.card F ^ (Fintype.card I - k) * r.choose k := by
  classical
  cases k with
  | zero => simp
  | succ k => exact moment_succ h hk

end
end TruthMines.Results.SharpBias
