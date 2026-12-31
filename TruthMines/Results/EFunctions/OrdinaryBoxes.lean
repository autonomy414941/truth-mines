module

public import TruthMines.Results.EFunctions.LiftedValues
public import TruthMines.Core.NumberTheory.Transcendence.Shared.DiscreteLinearForms

/-!
# Discrete boxes for matrices represented by solutions at ordinary points

Only the original series at zero require arithmetic hypotheses. We
enlarge the space using products in the formal dual system at one.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Matrix Module Finset Filter

variable {α ι : Type} [Fintype α] [Fintype ι] {g : Poly} {A : Matrix α α Poly}
    {F : α → Series} {M : Matrix ι ι ℂ} {a : ℂ} {c : ι → ι → α → ℚ}

theorem ordinary_boxes (hg : g.eval 1 ≠ 0) (hs : Solution g A F) (hf : ∀ i, Arithmetic (F i))
    (hi : InverseSystem M F c a) : TruthMines.Core.NumberTheory.Transcendence.Shared.DiscreteBoxes M := by
  classical
  intro b B hb
  obtain ⟨H⟩ := transport_exists hg A
  obtain ⟨D,hD⟩ := H.step hb
  let J := Fin (finrank Poly (H.space D))
  let K := Fin (finrank Poly (H.space (D+1)))
  let e : Enlargement g A J K := H.enlarge D
  have hc : ∑ l : ι × K, b l.1 < B * Fintype.card (ι × J) := by
    simpa [Fintype.sum_prod_type, K, J, ← sum_mul, ← mul_assoc, mul_comm, mul_left_comm, mul_assoc]
      using hD
  obtain ⟨L,hL⟩ := Finite.bddAbove_range (fun j => ‖(e.tgt.init j : ℂ) / a‖)
  obtain ⟨R,hR,W,hW,h⟩ := weighted_boxes hg (e.src.detects hg) (e.compatible hs c b)
    (fun l => e.arithmetic hf (c l.1) l.2) hc (le_max_left 0 L)
  refine ⟨R,hR,W,hW,?_⟩
  filter_upwards [h] with n hn
  intro x hx
  apply hn _ _ (e.accounts hf hi x)
  intro j
  have hk : ‖(e.tgt.init j.2 : ℂ) / a‖ ≤ max 0 L :=
    (hL (Set.mem_range_self _)).trans (le_max_right _ _)
  rw [norm_mul, mul_left_comm]
  exact mul_le_mul hk (hx j.1) (by positivity) (le_max_left _ _)

end TruthMines.EFunctions
