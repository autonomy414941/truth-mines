module

public import TruthMines.Results.BinaryMultiplyingChannel.Labels

/-!
# Combining conditional credit bounds

There are finitely many flags. To accommodate a different auxiliary label
in each branch, the sender can start with the product of all the labels.
The remaining independent labels cannot decrease credit.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage

variable {Ω J X Y : Type} {x : Ω → X} {y : Ω → Y}

private def pieceEquiv (K : Type) (f : Ω → J) (j : J) :
    {z : Ω × K // f z.1 = j} ≃ {w // f w = j} × K where
  toFun z := (⟨z.val.1, z.property⟩, z.val.2)
  invFun z := ⟨(z.1.val, z.2), z.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype Ω] [Nonempty Ω] [Fintype J] [DecidableEq J] [Fintype X] [Fintype Y]

theorem Joint.free_avg (h : Joint x y) (f : Ω → J) (hl : Local x f)
    (r : J → ℝ) (hr : ∀ j, Nonempty {w // f w = j} →
      r j ≤ credit (piece f j x) (piece f j y)) :
    avg (r ∘ f) ≤ credit x y := by
  apply le_of_mul_le_mul_left _ (mass_pos Ω)
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise f (r ∘ f)]
  refine le_trans ?_ (h.free f hl)
  apply sum_le_sum
  intro j _
  have he (w : {w // f w = j}) : f w.val = j := w.property
  simp only [Function.comp_apply, he, sum_const, card_univ, nsmul_eq_mul, total]
  cases isEmpty_or_nonempty {w // f w = j} with
  | inl he => simp [mass]
  | inr hn => exact mul_le_mul_of_nonneg_left (hr _ hn) (mass_pos _).le

theorem Joint.earn_free (h : Joint x y) (f : Ω → J) (hl : Local x f)
    (r : J → ℝ) (hr : ∀ j, Nonempty {w // f w = j} →
      Earn (piece f j x) (piece f j y) (r j)) : Earn x y (avg (r ∘ f)) := by
  have hh (j : J) : ∃ K : Labels, Nonempty {w // f w = j} →
      r j ≤ credit (mark K.type (piece f j x)) (forget K.type (piece f j y)) := by
    by_cases hj : Nonempty {w // f w = j}
    · obtain ⟨K, hK⟩ := hr _ hj
      exact ⟨K, fun _ ↦ hK⟩
    exact ⟨⟨Unit, inferInstance, inferInstance⟩, fun h₀ ↦ (hj h₀).elim⟩
  choose L hL using hh
  let K := (j : J) → (L j).type
  let g : Ω × K → J := fun z ↦ f z.1
  have hg : Local (mark K x) g := fun _ _ he ↦ hl _ _ (congrArg Prod.fst he)
  have he : avg (r ∘ f) = avg (r ∘ g) := by
    rw [avg_prod (r ∘ g)]
    simp [g]
  refine ⟨⟨K, inferInstance, inferInstance⟩, he.trans_le ((h.marked K).free_avg g hg r ?_)⟩
  intro j hj
  let e := pieceEquiv K f j
  have : Nonempty {w // f w = j} := hj.map fun z ↦ (e z).1
  have hm := (h.on_piece f j).more_labels (Equiv.piSplitAt j (fun i ↦ (L i).type))
  refine ((hL _ this).trans hm).trans_eq ?_
  exact credit_congr e.symm (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)

end TruthMines.BMC
