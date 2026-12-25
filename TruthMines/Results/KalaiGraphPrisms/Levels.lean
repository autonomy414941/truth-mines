module

public import TruthMines.Results.KalaiGraphPrisms.Patterns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Realizing additional tight edge patterns

Assign 1/3 to the low vertices. A nonisolated vertex outside that set gets
2/3 if all its neighbors are low and 1/2 otherwise. The hypothesis on the
low set ensures that every low vertex is covered by a tight edge.
-/

@[expose] public section

namespace TruthMines.Results.KalaiGraphPrisms

variable {V : Type*} {G : SimpleGraph V} {Y L : Set V} {i j : V}

theorem Edge.symm (he : Edge G Y i j) : Edge G Y j i := ⟨he.2.1, he.1, he.2.2.symm⟩

theorem Edge.not_iso (he : Edge G Y i j) : ¬ Iso G Y i := fun hi => hi.2 j he.2.1 he.2.2

namespace Levels

variable (G Y L)

/-- All neighbors in the induced subgraph are low. -/
def Surrounded (i : V) : Prop := ∀ j ∈ Y, G.Adj i j → j ∈ L

def Covered : Prop :=
  ∀ i ∈ L, ∃ j, Edge G Y i j ∧ j ∉ L ∧ Surrounded G Y L j

open Classical in
noncomputable def value (i : V) : ℝ :=
  if i ∈ Y then
    if Iso G Y i then 1
    else if i ∈ L then 1/3
    else if Surrounded G Y L i then 2/3 else 1/2
  else 0

def shape : Shape V :=
  ⟨Y, fun i j => Edge G Y i j ∧ value G Y L i + value G Y L j = 1⟩

variable {G Y L}

theorem low (he : Edge G Y i j) (hi : i ∈ L) : value G Y L i = 1/3 := by
  simp [value, he.1, he.not_iso, hi]

theorem high (he : Edge G Y i j) (hi : i ∉ L) (hs : Surrounded G Y L i) :
    value G Y L i = 2/3 := by
  simp [value, he.1, he.not_iso, hi, hs]

theorem middle (he : Edge G Y i j) (hi : i ∉ L) (hj : j ∉ L) :
    value G Y L i = 1/2 := by
  have hn : ¬ Surrounded G Y L i := fun h => hj (h j he.2.1 he.2.2)
  simp [value, he.1, he.not_iso, hi, hn]

theorem value_lt_half (he : Edge G Y i j) (h : value G Y L i < 1/2) : i ∈ L := by
  by_contra hn
  simp only [value, he.1, he.not_iso, hn, ↓reduceIte] at h
  split_ifs at h <;> norm_num at h

private theorem value_le (he : Edge G Y i j) : value G Y L i ≤ 2/3 := by
  simp only [value, he.1, he.not_iso, ↓reduceIte]
  split_ifs <;> norm_num

theorem feasible (G : SimpleGraph V) (Y L : Set V) :
    value G Y L ∈ fractionalStable G := by
  have bounds (i : V) : 0 ≤ value G Y L i ∧ value G Y L i ≤ 1 := by
    unfold value
    split_ifs <;> norm_num
  refine ⟨bounds, ?_⟩
  intro i j hij
  by_cases hi : i ∈ Y
  · by_cases hj : j ∈ Y
    · have he : Edge G Y i j := ⟨hi, hj, hij⟩
      by_cases hil : i ∈ L
      · rw [low he hil]
        linarith [value_le (L := L) he.symm]
      by_cases hjl : j ∈ L
      · rw [low he.symm hjl]
        linarith [value_le (L := L) he]
      rw [middle he hil hjl, middle he.symm hjl hil]
      norm_num
    have hz : value G Y L j = 0 := by simp [value, hj]
    rw [hz, add_zero]
    exact (bounds i).2
  have hz : value G Y L i = 0 := by simp [value, hi]
  rw [hz, zero_add]
  exact (bounds j).2

theorem tight_low_high (he : Edge G Y i j) (hi : i ∈ L) (hj : j ∉ L)
    (hs : Surrounded G Y L j) : (shape G Y L).tight i j := by
  exact ⟨he, by rw [low he hi, high he.symm hj hs]; norm_num⟩

theorem tight_symm (h : (shape G Y L).tight i j) : (shape G Y L).tight j i :=
  ⟨h.1.symm, by rw [add_comm]; exact h.2⟩

theorem tight_middle (he : Edge G Y i j) (hi : i ∉ L) (hj : j ∉ L) :
    (shape G Y L).tight i j :=
  ⟨he, by rw [middle he hi hj, middle he.symm hj hi]; norm_num⟩

theorem loose_low (he : Edge G Y i j) (hi : i ∈ L) (hj : j ∈ L) :
    ¬ (shape G Y L).tight i j := by
  intro h
  have ht := h.2
  rw [low he hi, low he.symm hj] at ht
  norm_num at ht

theorem valid (hc : Covered G Y L) : (shape G Y L).Valid G := by
  refine ⟨fun _ _ h => h.1, ?_, value G Y L, feasible G Y L, ?_, ?_, ?_⟩
  · intro i hi
    change i ∈ Y at hi
    by_cases h : Iso G Y i
    · exact Or.inl h
    right
    by_cases hil : i ∈ L
    · obtain ⟨j, he, hj, hs⟩ := hc i hil
      exact ⟨j, tight_low_high he hil hj hs⟩
    by_cases hs : Surrounded G Y L i
    · have hn : ∃ j, Edge G Y i j := by
        by_contra hnone
        exact h ⟨hi, fun j hj hij => hnone ⟨j, hi, hj, hij⟩⟩
      obtain ⟨j, he⟩ := hn
      exact ⟨j, tight_symm (tight_low_high he.symm (hs j he.2.1 he.2.2) hil hs)⟩
    unfold Surrounded at hs
    push Not at hs
    obtain ⟨j, hj, hij, hjl⟩ := hs
    exact ⟨j, tight_middle ⟨hi,hj,hij⟩ hil hjl⟩
  · intro i
    change i ∈ Y ↔ _
    by_cases hi : i ∈ Y
    · simp only [value, hi, ↓reduceIte, true_iff]
      split_ifs <;> norm_num
    simp [value, hi]
  · intro i hi
    change Iso G Y i at hi
    simp [value, hi.1, hi]
  · intro i j he
    exact ⟨fun h => h.2, fun h => ⟨he, h⟩⟩

/-- Two tight legs of a triangle and a slack base force both endpoints
of that base to be low. Slack is tested at the prescribed witness. -/
theorem triangle {k : V} (he : Edge G Y i j) (h : ¬ (shape G Y L).tight i j)
    (hi : (shape G Y L).tight i k) (hj : (shape G Y L).tight j k) : i ∈ L ∧ j ∈ L := by
  have hs : value G Y L i + value G Y L j < 1 :=
    ((feasible G Y L).2 he.2.2).lt_of_ne (fun heq => h ⟨he,heq⟩)
  exact ⟨value_lt_half he (by linarith [hi.2,hj.2]),
    value_lt_half he.symm (by linarith [hi.2,hj.2])⟩

end Levels

end TruthMines.Results.KalaiGraphPrisms
