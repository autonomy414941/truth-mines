import TruthMines.SphericalPoints.Mesh

/-!
# Intersections with lines

Each cut separates three cases, below the cut, on it, and above it.
Counting both strict and weak inequalities retains singleton boundary
pieces in the partition.
-/

noncomputable section

open Finset

namespace SphericalPoints

def Cuts (d : ℕ) (P : ℝ → Prop) : Prop :=
  ∃ S : Finset ℝ, #S ≤ d ∧ ∀ a b, a < b → P a → P b →
    (∀ z ∈ S, ¬(a ≤ z ∧ z ≤ b)) → ∀ t, a ≤ t → t ≤ b → P t

namespace Cuts

variable {d n : ℕ} {P Q : ℝ → Prop}

lemma mono (h : Cuts d P) (hd : d ≤ n) : Cuts n P := by
  obtain ⟨S,hS,he⟩ := h
  exact ⟨S,hS.trans hd,he⟩

lemma and (hp : Cuts d P) (hq : Cuts n Q) : Cuts (d+n) (fun t => P t ∧ Q t) := by
  obtain ⟨S,hS,hs⟩ := hp
  obtain ⟨T,hT,ht⟩ := hq
  refine ⟨S ∪ T,(card_union_le _ _).trans (Nat.add_le_add hS hT),?_⟩
  intro a b hab ha hb hc t hat htb
  exact ⟨hs a b hab ha.1 hb.1 (fun z hz => hc z (mem_union_left _ hz)) t hat htb,
    ht a b hab ha.2 hb.2 (fun z hz => hc z (mem_union_right _ hz)) t hat htb⟩

def rank (S : Finset ℝ) (t : ℝ) :=
  #(S.filter (· < t)) + #(S.filter (· ≤ t))

lemma rank_le (S : Finset ℝ) (t : ℝ) : rank S t ≤ 2 * #S := by
  rw [two_mul]
  exact Nat.add_le_add (card_filter_le _ _) (card_filter_le _ _)

lemma weak (S : Finset ℝ) {a b : ℝ} (h : a ≤ b) :
    S.filter (· ≤ a) ⊆ S.filter (· ≤ b) :=
  fun _ ht => mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.trans h⟩

lemma strict (S : Finset ℝ) {a b : ℝ} (h : a ≤ b) :
    S.filter (· < a) ⊆ S.filter (· < b) :=
  fun _ ht => mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.trans_le h⟩

lemma rank_mono (S : Finset ℝ) : Monotone (rank S) := by
  intro a b h
  exact Nat.add_le_add (card_le_card (strict S h)) (card_le_card (weak S h))

lemma clear {S : Finset ℝ} {a b : ℝ} (hab : a < b) (he : rank S a = rank S b) :
    ∀ z ∈ S, ¬(a ≤ z ∧ z ≤ b) := by
  rintro z hz ⟨ha,hb⟩
  have hw := card_le_card (weak S hab.le)
  have hs := card_le_card (strict S hab.le)
  unfold rank at he
  rcases ha.eq_or_lt with rfl|ht
  · have hh := card_lt_card (show S.filter (· < a) ⊂ S.filter (· < b) from
      ⟨strict S hab.le,fun h => (lt_irrefl a) (mem_filter.mp
        (h (mem_filter.mpr ⟨hz,hab⟩))).2⟩)
    omega
  · have hh := card_lt_card (show S.filter (· ≤ a) ⊂ S.filter (· ≤ b) from
      ⟨weak S hab.le,fun h => ht.not_ge (mem_filter.mp
        (h (mem_filter.mpr ⟨hz,hb⟩))).2⟩)
    omega

lemma pieces (h : Cuts d P) : ∃ r : ℝ → ℕ, (∀ t, r t ≤ 2*d) ∧
    ∀ i a b, P a → r a = i → P b → r b = i →
      ∀ t, a ≤ t → t ≤ b → P t ∧ r t = i := by
  obtain ⟨S,hS,he⟩ := h
  refine ⟨rank S,fun t => (rank_le S t).trans (Nat.mul_le_mul_left _ hS),?_⟩
  intro i a b ha hra hb hrb t ht hu
  refine ⟨?_,le_antisymm ((rank_mono S hu).trans_eq hrb)
    (hra.ge.trans (rank_mono S ht))⟩
  rcases (ht.trans hu).eq_or_lt with h|h
  · rwa [ht.antisymm (hu.trans_eq h.symm) |>.symm]
  exact he a b h ha hb (clear h (hra.trans hrb.symm)) t ht hu

end Cuts

end SphericalPoints
