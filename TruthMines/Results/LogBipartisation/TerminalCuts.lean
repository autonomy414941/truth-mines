module

public import TruthMines.Results.LogBipartisation.ShortFlow

/-!
# Preserving small terminal cuts on a bounded vertex set
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LogBipartisation

variable {V : Type*}

def inside (B : Arcs V) (W : Finset V) : Arcs V :=
  B.filter fun e => e.1 ∈ W ∧ e.2 ∈ W

def SymmetricArcs (B : Arcs V) : Prop :=
  ∀ ⦃u v⦄, (u,v) ∈ B → (v,u) ∈ B

def relation (B : Arcs V) (u v : V) : Prop := (u,v) ∈ B

variable {B : Arcs V} {D W : Finset V} {r t : ℕ}

@[simp] lemma mem_inside {e : V × V} :
    e ∈ inside B W ↔ e ∈ B ∧ e.1 ∈ W ∧ e.2 ∈ W := mem_filter

lemma SymmetricArcs.inside (hs : SymmetricArcs B) (W : Finset V) :
    SymmetricArcs (LogBipartisation.inside B W) := by
  intro u v e
  obtain ⟨he, hu, hv⟩ := mem_inside.mp e
  exact mem_inside.mpr ⟨hs he, hv, hu⟩

lemma endpoints_inside : endpoints (inside B W) ⊆ W := by
  intro x hx
  rcases mem_union.mp hx with h | h <;> obtain ⟨e, he, rfl⟩ := mem_image.mp h
  · exact (mem_inside.mp he).2.1
  · exact (mem_inside.mp he).2.2

private lemma one_cut [Fintype V] (hs : SymmetricArcs B)
    (hr : ∀ v ∈ endpoints B, Near (relation B) (· ∈ D) r v) (t : ℕ) (P : Finset V) :
    ∃ Z : Finset V, Z.card ≤ 2 * (2 * 4^(r+(t+1)) * t) ∧
      ∀ W : Finset V, Z ⊆ W → ∀ U, Separates (P : Set V) ((D : Set V) \ P) U →
        (exits (inside B W) U).card < t →
        ∃ X, Separates (P : Set V) ((D : Set V) \ P) X ∧
          (exits B X).card ≤ (exits (inside B W) U).card := by
  let S := (P : Set V)
  let T := (D : Set V) \ S
  have hex : ∃ k, ∃ U, Separates S T U ∧ (exits B U).card = k :=
    ⟨_, S, ⟨Set.Subset.rfl, fun _ h => h.2⟩, rfl⟩
  let k := Nat.find hex
  have hm : CutBound B S T (min k t) := fun U hu =>
    (min_le_left _ _).trans (Nat.find_min' hex ⟨U, hu, rfl⟩)
  have hc : ∀ v ∈ endpoints B, Near (relation B) (· ∈ S ∪ T) r v := by
    intro v hv
    refine (hr v hv).of_imp fun x hx => ?_
    by_cases h : x ∈ S
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  obtain ⟨A, hA, ha, hcut⟩ := short_flow hm hs hc
  have small : min k t ≤ t := min_le_right _ _
  refine ⟨endpoints A, (endpoints_card _).trans
    (Nat.mul_le_mul_left _ (ha.trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) small))), ?_⟩
  intro W hw U hu hcost
  have sub : exits A U ⊆ exits (inside B W) U := by
    intro e he
    obtain ⟨he, hr⟩ := mem_exits.mp he
    obtain ⟨hx, hy⟩ := in_endpoints he
    exact mem_exits.mpr ⟨mem_inside.mpr ⟨hA he, hw hx, hw hy⟩, hr⟩
  have h := (hcut U hu).trans (card_le_card sub)
  obtain ⟨X, hX, hX'⟩ := Nat.find_spec hex
  exact ⟨X, hX, hX'.le.trans (show k ≤ _ by omega)⟩

/-- It suffices to realize a cheap separation on the selected vertices.
Its extension has the same terminal labels, with no increase in cost. -/
theorem terminal_cuts [Fintype V] (hs : SymmetricArcs B)
    (hr : ∀ v ∈ endpoints B, Near (relation B) (· ∈ D) r v) (t : ℕ) :
    ∃ W : Finset V, D ⊆ W ∧
      W.card ≤ D.card + 2^D.card * (2 * (2 * 4^(r+(t+1)) * t)) ∧
      ∀ U, (exits (inside B W) U).card < t →
        ∃ X : Set V, (∀ v ∈ D, v ∈ X ↔ v ∈ U) ∧
          (exits B X).card ≤ (exits (inside B W) U).card := by
  choose Z low test using one_cut hs hr t
  let W := D ∪ D.powerset.biUnion Z
  refine ⟨W, subset_union_left, (card_union_le ..).trans (Nat.add_le_add_left ?_ _), ?_⟩
  · refine card_biUnion_le.trans ((sum_le_sum (s := D.powerset)
      (g := fun _ => 2 * (2 * 4^(r+(t+1)) * t)) (fun a _ => low a)).trans ?_)
    simp
  intro U hu
  let P := D.filter (· ∈ U)
  have sub : Z P ⊆ W := fun x hx => mem_union_right _
    (mem_biUnion.mpr ⟨P, mem_powerset.mpr (filter_subset ..), hx⟩)
  have hp : Separates (P : Set V) ((D : Set V) \ P) U := by
    refine ⟨fun _ h => (mem_filter.mp h).2, ?_⟩
    exact fun _ h h' => h.2 (mem_filter.mpr ⟨h.1, h'⟩)
  obtain ⟨X, hx, hc⟩ := test P W sub U hp hu
  refine ⟨X, fun v hv => ⟨fun h => ?_, fun h => hx.1 (mem_filter.mpr ⟨hv, h⟩)⟩, hc⟩
  by_contra hn
  exact hx.2 v ⟨hv, fun h => hn (mem_filter.mp h).2⟩ h

end TruthMines.Results.LogBipartisation
