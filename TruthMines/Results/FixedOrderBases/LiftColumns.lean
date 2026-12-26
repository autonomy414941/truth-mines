module

public import TruthMines.Results.FixedOrderBases.Design
public import TruthMines.Results.FixedOrderBases.Masks
public import TruthMines.Results.CyclicTripleBasis.LiftMatrix

/-! # The matrix at each mark in the lift -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

abbrev Pos (k : ℕ) := Option (Fin k)
abbrev Row (q k : ℕ) := Option (ZMod q × Pos k)

def height (q k : ℕ) := q * (k+1) + 1

variable {V S : Type} {q k : ℕ}

lemma row_card [NeZero q] : Fintype.card (Row q k) = height q k := by
  simp [Row, Pos, Fintype.card_option, Fintype.card_prod, height, ZMod.card]

private theorem general_position (V : Type) [Fintype V] (k : ℕ) :
    ∃ d : V → Fin k → ℤ, Full d := by
  let W : V → Submodule ℚ (Fin k → ℚ) := fun _ => ⊤
  have hw : Room k W := by
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    have hu : s.sup W = ⊤ := top_unique (Finset.le_sup (f := W) hi)
    rw [hu, finrank_top, Module.finrank_pi, Fintype.card_fin]
    exact hs
  obtain ⟨v, _, h⟩ := representatives W hw
  choose D d hd using fun i => clear_vector (v i)
  refine ⟨d, fun f => (free_iff _ _).mpr ?_⟩
  apply det_of_q_independent
  have he : (fun j i => ((columns d f) i j : ℚ)) = (D ∘ f) • (v ∘ f) :=
    funext fun j => hd (f j)
  rw [he]
  exact (h f).units_smul (D ∘ f)

structure Lift (V S : Type) (q k : ℕ) extends Design V S (Pos k) q where
  d : V → Fin k → ℤ
  w : V → ℤ
  free : ∀ (A : Finset V) (f : Pos k ↪ V), (∃ i, f i ∉ A) → Free (atop (mask A w) d) f

theorem Design.extend [Fintype V] (D : Design V S (Pos k) q) :
    ∃ E : Lift V S q k, E.toDesign = D := by
  obtain ⟨d, hd⟩ := general_position V k
  obtain ⟨w, hw⟩ := complete_masks hd
  exact ⟨⟨D, d, w, hw⟩, rfl⟩

namespace Lift

variable [Fintype V] (D : Lift V S q k)

noncomputable def used (r : ZMod q) : Finset V :=
  univ.filter fun v => D.good r ∧ ∃ e i, D.edge r e i = v

lemma used_self {s : ZMod q} (hs : D.good s) (e : S) (i : Pos k) :
    D.edge s e i ∈ D.used s := mem_filter.mpr ⟨mem_univ _, hs, e, i, rfl⟩

noncomputable def coeff (s r : ZMod q) : V → Pos k → ℤ :=
  atop (mask (if r = s then ∅ else D.used r) D.w) D.d

noncomputable def matrix (s : ZMod q) (e : S) (r : ZMod q) :=
  columns (D.coeff s r) (D.edge s e)

lemma nonsingular {s : ZMod q} (hs : D.good s) (e : S) (r : ZMod q) :
    (D.matrix s e r).det ≠ 0 := by
  apply (free_iff _ _).mp
  apply D.free
  by_cases h : r = s
  · exact ⟨none, by simp [h]⟩
  · rw [ite_eq_right h]
    by_contra! htop
    have hi (i) := (mem_filter.mp (htop i)).2
    exact h (D.unique s hs e r (hi none).1 (fun i => by
      obtain ⟨f, j, hj⟩ := (hi i).2
      exact ⟨f, j, hj.symm⟩)).symm

end Lift

end TruthMines.Results.FixedOrderBases
