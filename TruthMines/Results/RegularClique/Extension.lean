module

public import TruthMines.Results.RegularClique.Switch

@[expose] public section

noncomputable section

namespace TruthMines.Results.RegularClique

open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V]

lemma tags {G : SimpleGraph V} {u v : V × Tag}
    (a : (switch G).Adj u v) (same : u.2 = v.2) : u.2 = .inl false := by
  rcases u with ⟨x, i⟩
  rcases v with ⟨y, j⟩
  change i = j at same
  subst j
  rcases i with ((⟨⟩|⟨⟩)|(⟨⟩|⟨⟩))
  · rfl
  all_goals exact False.elim a

lemma drop_switch (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k)
    (bad : ¬(switch G).CliqueFree (k + 2)) : ¬G.CliqueFree k := by
  obtain ⟨f, hf⟩ := along_of_not_free bad
  let P : Fin (k + 2) → Prop := fun i => (f i).2 = .inl false
  have ex : ∃ i, P i := by
    by_contra no
    have inj : Function.Injective (fun i => (f i).2) := by
      intro i j eq
      by_contra ne
      exact no ⟨i, tags (hf i j ne) eq⟩
    have le := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_fin, Tag, Fintype.card_sum, Fintype.card_bool] at le
    omega
  obtain ⟨z, hz⟩ := ex
  change (f z).2 = .inl false at hz
  have alt : ∀ i : {i // ¬P i}, ∃ b, (f i.val).2 = .inr b := by
    intro i
    have ne : z ≠ i.val := fun e => i.property (e ▸ hz : P i.val)
    have a := hf z i.val ne
    change sw G _ _ (f z).2 (f i.val).2 at a
    rw [hz] at a
    rcases e : (f i.val).2 with (⟨⟩|⟨⟩)|b
    · exact (i.property e).elim
    · rw [e] at a
      exact False.elim a
    · exact ⟨b, rfl⟩
  choose τ ht using alt
  have inj : Function.Injective τ := by
    intro i j e
    by_contra ne
    have a := hf i.val j.val (fun eq => ne (Subtype.ext eq))
    exact i.property (tags a (by rw [ht i, ht j, e]))
  have le := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_bool] at le
  refine Along.large (f := fun i : {i // P i} => (f i.val).1)
    ?_ (enough P _ le (by simp))
  intro i j ne
  have a := hf i.val j.val (fun eq => ne (Subtype.ext eq))
  change sw G (f i.val).1 (f j.val).1 (f i.val).2 (f j.val).2 at a
  rw [show (f i.val).2 = .inl false from i.property,
      show (f j.val).2 = .inl false from j.property] at a
  exact a

abbrev planted (G : SimpleGraph V) := block G (⊤ : SimpleGraph Bool) False

lemma plant_oriented (G : SimpleGraph V) :
    ∃ i j, forward (planted G) (.inr i) (.inr j) := by
  have a : (planted G).Adj (.inr false) (.inr true) := (show false ≠ true by decide)
  rcases orient a with h | h
  · exact ⟨false, true, h⟩
  · exact ⟨true, false, h⟩

lemma switch_free (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k) :
    (switch (planted G)).CliqueFree (k + 2) ↔ G.CliqueFree k := by
  apply not_iff_not.mp
  constructor
  · intro bad
    have alone : (⊤ : SimpleGraph Bool).CliqueFree k :=
      too_small _ (by rw [Fintype.card_bool]; omega)
    exact (disjoint_free G _ (by omega) alone).not.mp (drop_switch _ hk bad)
  intro bad
  obtain ⟨f, hf⟩ := along_of_not_free bad
  obtain ⟨i, j, hij⟩ := plant_oriented G
  let g : Fin k ⊕ Bool → (V ⊕ Bool) × Tag :=
    Sum.elim (fun a => (.inl (f a), .inl false)) (fun b =>
      (.inr (if b then j else i), .inr b))
  refine Along.large (f := g) ?_ (by simp)
  rintro (a|a) (b|b) ne
  · exact hf a b (fun e => ne (congrArg _ e))
  · cases b <;> exact fun h => h.2
  · cases a <;> exact fun h => h.2
  · cases a <;> cases b
    · exact (ne rfl).elim
    · exact hij
    · exact hij
    · exact (ne rfl).elim

end TruthMines.Results.RegularClique
