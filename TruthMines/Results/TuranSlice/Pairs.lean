module

public import TruthMines.Results.TuranSlice.Statement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace TruthMines.Results.TuranSlice

open SimpleGraph Finset
open scoped Classical

variable {V I : Type} {S T U : Finset V} {G : SimpleGraph V}

lemma exp_mass (P : V → V → Prop) (S T : Finset V) :
    mass P S T = ∑ u ∈ S, ∑ v ∈ T, if P u v then 1 else 0 := by
  simp only [mass, card_filter]

lemma count_rows (P : V → V → Prop) [D : ∀ x, DecidablePred (P x)] (S T : Finset V) :
    mass P S T = ∑ x ∈ S, (@filter _ (P x) (D x) T).card := by
  apply sum_congr rfl
  intro x _
  exact congrArg Finset.card (Finset.ext fun y => by simp)

lemma mass_congr {P Q : V → V → Prop}
    (h : ∀ u ∈ S, ∀ v ∈ T, P u v ↔ Q u v) : mass P S T = mass Q S T := by
  apply sum_congr rfl
  intro u hu
  exact congrArg Finset.card (filter_congr (h u hu))

lemma mass_symm (P : V → V → Prop) (sym : ∀ u v, P u v → P v u) (S T : Finset V) :
    mass P S T = mass P T S := by
  rw [exp_mass, exp_mass, sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  rw [show P v u ↔ P u v from ⟨sym _ _, sym _ _⟩]

lemma absent_symm (G : SimpleGraph V) (S T : Finset V) :
    absent G S T = absent G T S :=
  mass_symm _ (fun _ _ n a => n a.symm) _ _

lemma mass_union [DecidableEq V] (P : V → V → Prop) (h : Disjoint S T) :
    mass P (S ∪ T) U = mass P S U + mass P T U := by
  exact sum_union h

lemma mass_split [DecidableEq V] (P : V → V → Prop) (sym : ∀ u v, P u v → P v u)
    (h : Disjoint S T) :
    mass P (S ∪ T) (S ∪ T) = mass P S S + 2 * mass P S T + mass P T T := by
  rw [mass_union P h, mass_symm P sym S (S ∪ T), mass_symm P sym T (S ∪ T),
    mass_union P h, mass_union P h, mass_symm P sym T S]
  omega

lemma absent_split [DecidableEq V] (G : SimpleGraph V) (h : Disjoint S T) :
    absent G (S ∪ T) (S ∪ T) =
      absent G S S + 2 * absent G S T + absent G T T :=
  mass_split _ (fun _ _ n a => n a.symm) h

lemma row_split [DecidableEq V] (G : SimpleGraph V) (h : Disjoint S T) (u : V) :
    ((S ∪ T).filter (G.Adj u)).card =
      (S.filter (G.Adj u)).card + (T.filter (G.Adj u)).card := by
  rw [filter_union, card_union_of_disjoint (Disjoint.mono
    (filter_subset _ _) (filter_subset _ _) h)]

lemma opposite (G : SimpleGraph V) (S : Finset V) (u : V) :
    (S.filter (G.Adj u)).card + (S.filter (fun v => ¬G.Adj u v)).card = S.card :=
  card_filter_add_card_filter_not _

lemma split_cost (G : SimpleGraph V) (S T : Finset V) :
    mass G.Adj S T + absent G S T = S.card * T.card := by
  unfold absent mass
  rw [← sum_add_distrib]
  apply sum_const_nat
  intro x _
  convert opposite G T x using 5

lemma good_iff {r : ℕ} [Fintype V] : Good G univ r ↔ G.CliqueFree (r + 1) := by
  constructor
  · intro h s t
    have m := h s (subset_univ _) t.isClique
    have e := t.card_eq
    omega
  · intro h s _ a
    by_contra! k
    apply CliqueFree.mono k h s
    exact ⟨a, rfl⟩

lemma together [DecidableEq V] (a : G.IsClique (S : Set V)) (b : G.IsClique (T : Set V))
    (cross : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y) : G.IsClique (↑(S ∪ T) : Set V) := by
  intro x hx y hy ne
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact a hx hy ne
  · exact cross x hx y hy
  · exact (cross y hy x hx).symm
  · exact b hx hy ne

lemma apart (cross : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y) : Disjoint S T :=
  disjoint_left.mpr fun x hx hy => (cross x hx x hy).ne rfl

end TruthMines.Results.TuranSlice
