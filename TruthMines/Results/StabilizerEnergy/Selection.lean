module

public import TruthMines.Results.StabilizerEnergy.Blocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
@[expose] public section

set_option autoImplicit false

open Finset TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

namespace TruthMines.Results.StabilizerEnergy
noncomputable section

variable {n m : ℕ}

/-! ## Two commuting regions selected by entropy loss -/

namespace Model
variable (S : Model n m) (P : Law (Bits n)) (g : ℕ) (τ : ℝ)

/-- Potential certificate for the still available indices. The first term
charges each removed index and the second records the entropy left. -/
structure Admissible (I : Finset (Fin m)) (A B : Block n) : Prop where
  across : Across A B
  left : ∀ i ∈ I, Across A (S.block i)
  right : ∀ i ∈ I, Across B (S.block i)
  budget : ((m : ℝ) - I.card) * τ + g * (P.info (fiber A) + P.info (fiber B)) ≤
    2 * g * P.entropy

variable {S P g τ} {I : Finset (Fin m)} {A B : Block n}

theorem Admissible.swap (h : S.Admissible P g τ I A B) :
    S.Admissible P g τ I B A := by
  refine ⟨h.across.swap, h.right, h.left, ?_⟩
  rw [add_comm (P.info (fiber B))]
  exact h.budget

theorem Admissible.step (h : S.Admissible P g τ I A B) (hd : S.Degree g)
    (ht : 0 ≤ τ) {i : Fin m} (hi : i ∈ I)
    (hdrop : τ < P.info (fiber A) - P.info (fiber (A ⊔ S.block i))) :
    S.Admissible P g τ (I \ S.neighbors i) (A ⊔ S.block i) B := by
  refine ⟨h.across.grow (h.right i hi).swap, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨hj, hn⟩ := mem_sdiff.mp hj
    refine (h.left j hj).grow ?_
    by_contra hc
    exact hn (mem_filter.mpr ⟨mem_univ _, Or.inr hc⟩)
  · exact fun j hj => h.right j (mem_sdiff.mp hj).1
  · have hc : (I.card : ℝ) ≤ (I \ S.neighbors i).card + (g : ℝ) := by
      exact_mod_cast (card_sdiff_add_card_inter I (S.neighbors i)).symm.le.trans
        (Nat.add_le_add_left ((card_le_card inter_subset_right).trans (hd i)) _)
    have he := mul_le_mul_of_nonneg_right hc ht
    have hf := mul_le_mul_of_nonneg_left hdrop.le (Nat.cast_nonneg (α := ℝ) g)
    linarith only [h.budget, he, hf]

theorem info_nonneg {α β : Type} [Fintype α] (p : Law α) (f : α → β) : 0 ≤ p.info f := by
  apply p.mean_nonneg
  intro x
  apply neg_nonneg.mpr
  refine Real.log_nonpos (p.cell_nonneg _ _) ?_
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun i _ _ => p.nonneg i)).trans_eq p.total

theorem select_blocks (S : Model n m) (P : Law (Bits n))
    (hd : S.Degree g) (ht : 0 < τ) :
    ∃ (I : Finset (Fin m)) (A B : Block n),
      S.Admissible P g τ I A B ∧
      ((m : ℝ) - I.card) * τ ≤ 2 * g * P.entropy ∧
      (∀ i ∈ I, P.info (fiber A) - P.info (fiber (A ⊔ S.block i)) ≤ τ) ∧
      (∀ i ∈ I, P.info (fiber B) - P.info (fiber (B ⊔ S.block i)) ≤ τ) := by
  let F : Finset (Finset (Fin m)) :=
    univ.filter fun I => ∃ A B, S.Admissible P g τ I A B
  have hu : univ ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _, ⊥, ⊥, across_bot _, fun _ _ => across_bot _,
      fun _ _ => across_bot _, ?_⟩
    simp only [card_univ, Fintype.card_fin, fiber_bot]
    exact le_of_eq (by ring)
  obtain ⟨I, hi, hmin⟩ := exists_min_image F Finset.card ⟨univ, hu⟩
  obtain ⟨_, A, B, h⟩ := mem_filter.mp hi
  have stop {C D : Block n} (hc : S.Admissible P g τ I C D) (i : Fin m) (hi : i ∈ I) :
      P.info (fiber C) - P.info (fiber (C ⊔ S.block i)) ≤ τ := by
    by_contra! hf
    have hm : I \ S.neighbors i ∈ F :=
      mem_filter.mpr ⟨mem_univ _, _, _, hc.step hd ht.le hi hf⟩
    have hlt : I \ S.neighbors i ⊂ I := by
      refine ⟨sdiff_subset, fun he => ?_⟩
      exact (mem_sdiff.mp (he hi)).2 (mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩)
    exact (card_lt_card hlt).not_ge (hmin _ hm)
  refine ⟨I, A, B, h, ?_, stop h, stop h.swap⟩
  exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (info_nonneg _ _) (info_nonneg _ _)))).trans h.budget

end Model

/-- Conditioning by another observation cannot increase the entropy
lost on passing to the coarser partition. -/
theorem conditioned_drop {α β γ η : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype η]
    (p : Law α) (f : α → β) (b : α → γ) (k : α → η)
    (hr : ∀ x y, b x = b y → k x = k y) :
    p.info (Law.join f b) - p.info (Law.join f k) ≤ p.info b - p.info k := by
  have h := p.marginal_gain (Law.join f k) b Prod.snd
  change p.info (Law.join (Law.join f k) b) - p.info (Law.join f k) ≤
    p.info (Law.join k b) - p.info k at h
  have he : p.info (Law.join (Law.join f k) b) = p.info (Law.join f b) := by
    apply p.info_eq
    intro x y
    simp only [Law.join, Prod.mk.injEq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hr x y h.2⟩, h.2⟩⟩
  have hb : p.info (Law.join k b) = p.info b := by
    apply p.info_eq
    intro x y
    simp only [Law.join, Prod.mk.injEq]
    exact ⟨And.right, fun h => ⟨hr x y h, h⟩⟩
  rwa [he, hb] at h

end
end TruthMines.Results.StabilizerEnergy
