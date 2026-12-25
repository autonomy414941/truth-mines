module

public import TruthMines.Results.OddGirthOrder.Growth

/-!
# A short passage between two groups of vertices

An interval of a run is covered by two small groups and a set W of
exceptional vertices. Passing between the groups in too few steps
forces too many vertices of W to lie in the overlap of two balls.
-/

@[expose] public noncomputable section

open SimpleGraph Finset
open scoped Classical

namespace TruthMines.Results.OddGirthOrder

variable {V : Type*} {G : SimpleGraph V} {m : ℕ} {S : Finset V}
    {g : ℕ → V} {s z : ℕ} {A B W : Finset V}

private def Opposite (A B : Finset V) (x y : V) : Prop :=
  (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)

private lemma closest_pair
    (he : ∃ i j, s ≤ i ∧ i < j ∧ j ≤ z ∧ Opposite A B (g i) (g j))
    (hall : ∀ l, s ≤ l → l ≤ z → g l ∈ A ∨ g l ∈ B ∨ g l ∈ W) :
    ∃ i j, s ≤ i ∧ i < j ∧ j ≤ z ∧ Opposite A B (g i) (g j) ∧
      ∀ l, i < l → l < j → g l ∈ W := by
  have hn : ∃ n, ∃ i j, s ≤ i ∧ i < j ∧ j ≤ z ∧ Opposite A B (g i) (g j) ∧ j-i = n := by
    obtain ⟨i, j, h⟩ := he
    exact ⟨_, i, j, h.1, h.2.1, h.2.2.1, h.2.2.2, rfl⟩
  obtain ⟨i, j, hsi, hij, hjz, hop, hj⟩ := Nat.find_spec hn
  refine ⟨i, j, hsi, hij, hjz, hop, ?_⟩
  intro l hil hlj
  have hp : ¬Opposite A B (g i) (g l) := by
    intro h
    have := Nat.find_min' hn ⟨i, l, hsi, hil, by omega, h, rfl⟩
    omega
  have hq : ¬Opposite A B (g l) (g j) := by
    intro h
    have := Nat.find_min' hn ⟨l, j, by omega, hlj, hjz, h, rfl⟩
    omega
  rcases hall l (by omega) (by omega) with hl | hl | hl
  · rcases hop with ⟨_, hj'⟩ | ⟨hi', _⟩
    · exact (hq (.inl ⟨hl, hj'⟩)).elim
    · exact (hp (.inr ⟨hi', hl⟩)).elim
  · rcases hop with ⟨hi', _⟩ | ⟨_, hj'⟩
    · exact (hp (.inl ⟨hi', hl⟩)).elim
    · exact (hq (.inr ⟨hl, hj'⟩)).elim
  · exact hl

variable {L : Finset V} {r : ℕ}

private lemma passage (hg : Run G S (1000*m) g) (hm : 100 ≤ m) (hr : 120*m ≤ r)
    (hw : W.card + (W ∩ L).card ≤ r + 119*m) (hfew : (W ∩ L).card ≤ 114*m)
    {i j : ℕ} (hij : i < j) (hlen : j ≤ i+1000*m)
    (hd : 2*r ≤ G.dist (g i) (g j) + 10*m)
    (hl : ∀ y, G.dist (g i) y ≤ r+120*m → G.dist (g j) y ≤ r+120*m → y ∈ L)
    (hall : ∀ l, i < l → l < j → g l ∈ W) : False := by
  have hgap := hg.step i j hij.le
  let d := (r+120*m)/2
  have hd' : 2*d ≤ r+120*m ∧ r+120*m ≤ 2*d+1 := by unfold d; omega
  have hits (l : ℕ) (h : i < l) (h' : l < j) (h₁ : l ≤ i+d) (h₂ : j ≤ l+d) :
      g l ∈ W ∩ L := by
    refine mem_inter.mpr ⟨hall _ h h', hl _ ?_ ?_⟩
    · exact (hg.step i l h.le).trans (by omega)
    · rw [dist_comm]
      exact (hg.step l j h'.le).trans (by omega)
  by_cases h : j ≤ i+d
  · have := hg.card_le (a := i+1) (z := j-1) (by omega) (U := W ∩ L)
      (fun l h₁ h₂ ↦ hits l (by omega) (by omega) (by omega) (by omega))
    omega
  · have h₁ := hg.card_le (a := i+1) (z := j-1) (by omega) (U := W)
      (fun l h₁ h₂ ↦ hall l (by omega) (by omega))
    have h₂ := hg.card_le (a := j-d) (z := i+d) (by omega) (U := W ∩ L)
      (fun l h₁ h₂ ↦ hits l (by omega) (by omega) (by omega) (by omega))
    omega

lemma no_window (hg : Run G S (1000*m) g) (hm : 100 ≤ m) (hr : 120*m ≤ r)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, 2*r ≤ G.dist a b + 10*m)
    (hl : ∀ a ∈ A, ∀ b ∈ B, ∀ y, G.dist a y ≤ r+120*m → G.dist b y ≤ r+120*m → y ∈ L)
    (hw : W.card + (W ∩ L).card ≤ r + 119*m) (hfew : (W ∩ L).card ≤ 114*m)
    (hlen : z ≤ s+1000*m)
    (ha : ∃ i, s ≤ i ∧ i ≤ z ∧ g i ∈ A) (hb : ∃ j, s ≤ j ∧ j ≤ z ∧ g j ∈ B)
    (hall : ∀ l, s ≤ l → l ≤ z → g l ∈ A ∨ g l ∈ B ∨ g l ∈ W) : False := by
  have h₀ : ∃ i j, s ≤ i ∧ i < j ∧ j ≤ z ∧ Opposite A B (g i) (g j) := by
    obtain ⟨i, hi, hi', hiA⟩ := ha
    obtain ⟨j, hj, hj', hjB⟩ := hb
    rcases lt_trichotomy i j with h | rfl | h
    · exact ⟨i, j, hi, h, hj', .inl ⟨hiA, hjB⟩⟩
    · have h := hsep _ hiA _ hjB
      rw [dist_self] at h
      omega
    · exact ⟨j, i, hj, h, hi', .inr ⟨hjB, hiA⟩⟩
  obtain ⟨i, j, hsi, hij, hjz, hop, hgap⟩ := closest_pair h₀ hall
  rcases hop with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact passage hg hm hr hw hfew hij (by omega) (hsep _ hi _ hj) (hl _ hi _ hj) hgap
  · have hd := hsep _ hj _ hi
    rw [dist_comm] at hd
    exact passage hg hm hr hw hfew hij (by omega) hd
      (fun y hy hy' ↦ hl _ hj _ hi y hy' hy) hgap

end TruthMines.Results.OddGirthOrder
