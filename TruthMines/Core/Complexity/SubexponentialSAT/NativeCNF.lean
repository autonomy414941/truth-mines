module

public import TruthMines.Core.Complexity.Sparsification.CNF
public import TruthMines.Core.Complexity.SubexponentialSAT.LayoutRate

/-! The preceding set-family and incidence algorithms apply to the actual
canonical CNF language of Cook--Levin. Variables are indexed by their
distinct original names; no assumption on the largest numeric variable
name is needed. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Classical
open Finset CookLevin Sparsification

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev ClauseIndex (G : ClauseFamily (V × Bool)) := ↥G
abbrev LiteralIndex (G : ClauseFamily (V × Bool)) := Σ c : ClauseIndex G, ↥c.1

/-- The exact incidence system of a finite clause family, with each
distinct literal occurrence represented by its actual slot. -/
def familyIncidences (G : ClauseFamily (V × Bool)) :
    ClauseIncidenceSystem V (ClauseIndex G) (LiteralIndex G) where
  variableOf i := i.2.1.1
  clauseOf i := i.1
  positive i := i.2.1.2
  dummy _ := false

omit [DecidableEq V] in
theorem familyIncidences_satisfied (G : ClauseFamily (V × Bool)) (x : V → Bool) :
    satisfied (familyIncidences G) x ↔ Covers G (trueLiterals x) := by
  constructor
  · intro h c hc
    obtain hfalse | ⟨i, hi, he⟩ := h ⟨c, hc⟩
    · contradiction
    · rcases i with ⟨d, l⟩
      change d = ⟨c, hc⟩ at hi
      subst d
      exact ⟨l.1, l.2, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  · intro h e
    obtain ⟨l, hl, hx⟩ := h e.1 e.2
    exact Or.inr ⟨⟨e, ⟨l, hl⟩⟩, rfl, (mem_filter.mp hx).2⟩

omit [Fintype V] in
/-- The exact clause width equals the corresponding incidence fiber. -/
theorem familyIncidences_factor_card (G : ClauseFamily (V × Bool)) (c : ClauseIndex G) :
    (univ.filter fun i : LiteralIndex G => (familyIncidences G).clauseOf i = c).card =
      c.1.card := by
  rw [← Fintype.card_subtype]
  let e : {i : LiteralIndex G // (familyIncidences G).clauseOf i = c} ≃ ↥c.1 :=
    { toFun := fun i => (show i.1.1 = c from i.2) ▸ i.1.2
      invFun := fun l => ⟨⟨c, l⟩, rfl⟩
      left_inv := fun i => by rcases i with ⟨⟨j, l⟩, hj⟩; change j = c at hj; subst j; rfl
      right_inv := fun l => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]

omit [Fintype V] in
/-- If each signed literal appears in at most C clauses, each variable
has at most 2C incidences, even if both signs occur in a clause. -/
theorem familyIncidences_variable_card (G : ClauseFamily (V × Bool)) (C : ℕ)
    (hC : ∀ l : V × Bool, (G.filter fun c => l ∈ c).card ≤ C) (v : V) :
    (univ.filter fun i : LiteralIndex G => (familyIncidences G).variableOf i = v).card ≤ 2 * C := by
  classical
  rw [← Fintype.card_subtype]
  let e : {i : LiteralIndex G // (familyIncidences G).variableOf i = v} ≃
      Σ b : Bool, ↥(G.filter fun c => (v, b) ∈ c) :=
    { toFun := fun i => ⟨i.1.2.1.2, ⟨i.1.1.1, mem_filter.mpr ⟨i.1.1.2, by
        have he : (v, i.1.2.1.2) = i.1.2.1 := Prod.ext (show i.1.2.1.1 = v from i.2).symm rfl
        rw [he]
        exact i.1.2.2⟩⟩⟩
      invFun := fun i => ⟨⟨⟨i.2.1, (mem_filter.mp i.2.2).1⟩,
        ⟨(v, i.1), (mem_filter.mp i.2.2).2⟩⟩, rfl⟩
      left_inv := fun i => by
        rcases i with ⟨⟨c, ⟨⟨x, b⟩, hx⟩⟩, hv⟩
        change x = v at hv
        subst x
        rfl
      right_inv := fun i => by rcases i with ⟨b, c⟩; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_coe]
  exact (sum_le_sum (fun b _ => hC (v, b))).trans_eq (by simp)

theorem familyIncidences_card (G : ClauseFamily (V × Bool)) (C : ℕ)
    (hC : ∀ l : V × Bool, (G.filter fun c => l ∈ c).card ≤ C) :
    Fintype.card (LiteralIndex G) ≤ (2 * C) * Fintype.card V := by
  have h := sum_card_fiberwise_eq_card_filter (univ : Finset (LiteralIndex G))
    (univ : Finset V) (familyIncidences G).variableOf
  simp only [mem_univ, filter_true, card_univ] at h
  rw [← h]
  calc
    _ ≤ ∑ _ : V, 2 * C := sum_le_sum (fun v _ => familyIncidences_variable_card G C hC v)
    _ = _ := by simp [Nat.mul_comm]

end TruthMines.Core.Complexity.SubexponentialSAT

