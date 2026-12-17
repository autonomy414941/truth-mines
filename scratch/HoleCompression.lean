import TruthMines.CoincidingCyclesReset.ResetBound

namespace TruthMines.CoincidingCyclesReset
open Finset TruthMines.CernyCubicResetBound

private def holePaid (r : ℕ) : ℕ := (r - 1) * (2 * (r - 1) + 3)

private theorem holePaid_mono {a b : ℕ} (h : a ≤ b) :
    holePaid a ≤ holePaid b := by
  unfold holePaid
  have h' : a - 1 ≤ b - 1 := by omega
  exact Nat.mul_le_mul h' (by omega)

private theorem holePaid_succ {a : ℕ} (ha : 1 ≤ a) :
    holePaid (a + 1) = holePaid a + (4 * a + 1) := by
  unfold holePaid
  have h : a = (a - 1) + 1 := by omega
  generalize h' : a - 1 = b at *
  have h'' : a + 1 - 1 = b + 1 := by omega
  rw [h'', h]
  ring

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem resetThreshold_le_of_hole_compression
    (hTwo : 2 ≤ Fintype.card Q) {first : α}
    (hFirst : (A.image Finset.univ [first]).card ≤ Fintype.card Q - 1)
    (hCompress : ∀ S : Finset Q, 2 ≤ S.card →
      ∃ v : List α, v.length ≤ 4 * (Fintype.card Q - S.card) + 1 ∧
         (A.image S v).card ≤ S.card - 1) :
    A.resetThreshold ≤ 2 * (Fintype.card Q)^2 + 3 - 5 * Fintype.card Q := by
  let n := Fintype.card Q
  let r (w : List α) := n - (A.image Finset.univ w).card
  have hPos : ∀ w : List α, 1 ≤ (A.image Finset.univ w).card := by
    have hUniv : 0 < (Finset.univ : Finset Q).card := by simp only [card_univ]; omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hUniv
    intro w
    exact Finset.card_pos.mpr ⟨A.eval q w, A.mem_image.mpr ⟨q, hq, rfl⟩⟩
  have hLoop : ∀ k : ℕ, ∀ w : List α,
      (A.image Finset.univ w).card ≤ k → 1 ≤ r w →
      ∃ wf : List α, (A.image Finset.univ wf).card ≤ 1 ∧
         wf.length + holePaid (r w) ≤ w.length + holePaid (n - 1) := by
    intro k
    induction k with
    | zero =>
      intro w hk _
      exact False.elim (by have := hPos w; omega)
    | succ k ih =>
      intro w hk hr
      by_cases hd : (A.image Finset.univ w).card ≤ 1
      · refine ⟨w, hd, Nat.add_le_add_left (holePaid_mono ?_) _⟩
        dsimp [r]
        have := hPos w
        omega
      · obtain ⟨v, hvL, hvD⟩ := hCompress (A.image Finset.univ w) (by omega)
        rw [← Automaton.image_append] at hvD
        have hGrow : r w + 1 ≤ r (w ++ v) := by
          dsimp [r]
          have hn : (A.image Finset.univ w).card ≤ n := Finset.card_le_univ _
          omega
        have hCharge := holePaid_mono hGrow
        rw [holePaid_succ hr] at hCharge
        obtain ⟨wf, hf, hBudget⟩ := ih (w ++ v) (by omega) (by omega)
        rw [List.length_append] at hBudget
        have hvL' : v.length ≤ 4 * r w + 1 := hvL
        exact ⟨wf, hf, by omega⟩
  obtain ⟨wf, hf, hBudget⟩ := hLoop n [first] (Finset.card_le_univ _) (by
    dsimp [r, n]; omega)
  have hRt := A.resetThreshold_le_of_card_image_le_one hf
  have hPoly : 1 + holePaid (n - 1) = 2 * n ^ 2 + 3 - 5 * n := by
    unfold holePaid
    have hn : 2 ≤ n := hTwo
    set m := n - 2
    have hm : n = m + 2 := by dsimp [m]; omega
    have hSub : n - 1 - 1 = m := by omega
    rw [hSub, hm]
    have h : 1 + m * (2 * m + 3) + 5 * (m + 2) = 2 * (m + 2)^2 + 3 := by ring
    omega
  simp only [List.length_singleton] at hBudget
  have hb : wf.length ≤ 1 + holePaid (n - 1) := by omega
  exact hRt.trans (hb.trans (le_of_eq hPoly))

#print axioms resetThreshold_le_of_hole_compression
end TruthMines.CoincidingCyclesReset

namespace TruthMines.CoincidingCyclesReset
open Finset TruthMines.CernyCubicResetBound
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

def HolePairFill (Γ : Set α) : Prop :=
  ∀ (S : Finset Q) (p q : Q), 2 ≤ S.card → p ≠ q →
    ∃ w : List α, WordIn Γ w ∧ w.length ≤ 4 * (Fintype.card Q - S.card) ∧
      A.eval p w ∈ S ∧ A.eval q w ∈ S

private theorem holeMergeDrop (S : Finset Q) (c : α)
    {p q : Q} (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q)
    (he : A.step p c = A.step q c) :
    (A.image S [c]).card ≤ S.card - 1 := by
  have hsub : A.image S [c] ⊆ A.image (S.erase q) [c] := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := A.mem_image.mp hy
    by_cases hxq : x = q
    · subst x
      exact A.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨hne, hp⟩, by simpa using he⟩
    · exact A.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxq, hx⟩, rfl⟩
  calc
    (A.image S [c]).card ≤ (A.image (S.erase q) [c]).card := Finset.card_le_card hsub
    _ ≤ (S.erase q).card := A.card_image_le _ _
    _ = S.card - 1 := Finset.card_erase_of_mem hq

theorem resetThreshold_le_of_inv_holePairFill
    (Γ : Set α) (hΓ : HasCoincidingCycles A Γ)
    (hSync : A.IsSynchronizing) (hn : 2 ≤ Fintype.card Q)
    (hFill : HolePairFill (invAutomaton A) Γ) :
    A.resetThreshold ≤ 2 * (Fintype.card Q)^2 + 3 - 5 * Fintype.card Q := by
  obtain ⟨c, p, q, hpq, hmerge⟩ := exists_letter_merging_pair A hSync hn
  have hFirst := holeMergeDrop A (Finset.univ : Finset Q) c
    (Finset.mem_univ p) (Finset.mem_univ q) hpq hmerge
  refine resetThreshold_le_of_hole_compression A hn (by simpa only [Finset.card_univ] using hFirst) ?_
  intro S hS
  obtain ⟨w, hw, hwlen, hp, hq⟩ := hFill S p q hS hpq
  have hw' : ∀ b ∈ w, IsSingleCycle A b := fun b hb => hΓ.singleCycle b (hw b hb)
  have hp' : p ∈ A.image S w.reverse :=
    A.mem_image.mpr ⟨(invAutomaton A).eval p w, hp, eval_invAutomaton_reverse hw' p⟩
  have hq' : q ∈ A.image S w.reverse :=
    A.mem_image.mpr ⟨(invAutomaton A).eval q w, hq, eval_invAutomaton_reverse hw' q⟩
  refine ⟨w.reverse ++ [c], ?_, ?_⟩
  · simpa [List.length_append] using Nat.add_le_add_right hwlen 1
  · rw [Automaton.image_append]
    have hDrop := holeMergeDrop A (A.image S w.reverse) c hp' hq' hpq hmerge
    have hLe := A.card_image_le S w.reverse
    omega

#print axioms resetThreshold_le_of_inv_holePairFill
end TruthMines.CoincidingCyclesReset
