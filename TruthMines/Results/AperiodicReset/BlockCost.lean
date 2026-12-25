module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import TruthMines.Results.AperiodicReset.Components
public import TruthMines.Results.AperiodicReset.Linked

/-!
# Paying for a single component after the quotient resets

If a singleton component exists, the distance to one is bounded by the
number of nonsingleton components. Otherwise use a smallest component.
This is a coarse version of the argument of Volkov for strongly connected
automata preserving a chain of partial orders.
-/

@[expose] public section


open Finset TruthMines.Core.Automata

namespace TruthMines.Results.AperiodicReset.Orientation

variable {Q α : Type*} [DecidableEq Q] {A : Automaton Q α} {G : Orientation A}
    {S : Finset Q}

variable [Fintype Q] [DecidableEq G.Blocks] [Fintype G.Blocks]

omit [DecidableEq Q] in
private lemma total (G : Orientation A) [DecidableEq G.Blocks] [Fintype G.Blocks] :
    ∑ b : G.Blocks, #(G.fiber b) = Fintype.card Q := by
  unfold fiber
  rw [sum_card_fiberwise_eq_card_filter]
  simp

omit [DecidableEq Q] in
private lemma singles (hc : A.IsStronglyConnected) (b : G.Blocks)
    (h : ∃ c : G.Blocks, #(G.fiber c) ≤ 1) :
    ∃ w : List α, w.length + Fintype.card G.Blocks ≤ Fintype.card Q ∧
      #(G.fiber (G.factor.eval b w)) ≤ 1 := by
  let T := univ.filter fun c : G.Blocks => 1 < #(G.fiber c)
  have ht : #T + Fintype.card G.Blocks ≤ Fintype.card Q := by
    have hh : ∑ c : G.Blocks, ((if 1 < #(G.fiber c) then 1 else 0 : ℕ)+1) ≤
        ∑ c : G.Blocks, #(G.fiber c) := by
      apply sum_le_sum
      intro c _
      obtain ⟨x,hx⟩ := G.onto c
      have hh := card_pos.mpr (show (G.fiber c).Nonempty from ⟨x,mem_fiber.mpr hx⟩)
      split <;> omega
    rw [sum_add_distrib,sum_boole,total,sum_const,card_univ,smul_eq_mul,mul_one] at hh
    exact hh
  by_cases hb : b ∈ T
  · obtain ⟨c,hc'⟩ := h
    obtain ⟨w,hw⟩ := G.connected hc b c
    obtain ⟨v,hv,x,hx,he⟩ := G.factor.exit_path {b} T (singleton_subset_iff.mpr hb)
      ⟨b,mem_singleton_self _,w,by simp [T,hw,hc']⟩
    rw [mem_singleton.mp hx] at he
    rw [card_singleton] at hv
    exact ⟨v,by omega,by simpa [T] using he⟩
  exact ⟨[],by simp; omega,by simpa [T] using hb⟩

omit [DecidableEq Q] in
private lemma small (b : G.Blocks) (h : ¬∃ c : G.Blocks, #(G.fiber c) ≤ 1) :
    ∃ c : G.Blocks, 2*Fintype.card G.Blocks ≤ Fintype.card Q ∧
      (Fintype.card G.Blocks = 1 ∨ 2*#(G.fiber c) ≤ Fintype.card Q) := by
  have : Nonempty G.Blocks := ⟨b⟩
  obtain ⟨c,_,hc⟩ := exists_min_image univ (fun c => #(G.fiber c)) univ_nonempty
  have hs : ∑ _ : G.Blocks, #(G.fiber c) ≤ ∑ t : G.Blocks, #(G.fiber t) :=
    sum_le_sum hc
  rw [sum_const,card_univ,smul_eq_mul,total] at hs
  have hh : 2 ≤ #(G.fiber c) := by
    by_contra hn
    exact h ⟨c,by omega⟩
  have hp := Fintype.card_pos (α := G.Blocks)
  refine ⟨c,?_,?_⟩
  · nlinarith
  by_cases ht : Fintype.card G.Blocks = 1
  · exact .inl ht
  right
  exact (Nat.mul_le_mul_right _ (show 2 ≤ Fintype.card G.Blocks by omega)).trans hs

omit [Fintype G.Blocks] in
private lemma join (u v : List α) (b : G.Blocks)
    (hv : #(A.image (G.fiber (G.factor.eval b u)) v) ≤ 1) :
    #(A.image (G.fiber b) (u++v)) ≤ 1 := by
  rw [A.image_append]
  apply le_trans _ hv
  apply card_le_card
  apply A.image_subset_image
  intro x hx
  obtain ⟨y,hy,rfl⟩ := A.mem_image.mp hx
  rw [mem_fiber,G.project,mem_fiber.mp hy]

lemma block_cost (hc : A.IsStronglyConnected) (b : G.Blocks) :
    ∃ w : List α, #(A.image (G.fiber b) w) ≤ 1 ∧
      8*w.length + (3*(Fintype.card G.Blocks)^2 + 3*Fintype.card G.Blocks) ≤
        3*(Fintype.card Q)^2 + 3*Fintype.card Q := by
  by_cases h : ∃ c : G.Blocks, #(G.fiber c) ≤ 1
  · obtain ⟨w,hw,he⟩ := singles hc b h
    refine ⟨w++[],join w [] b (by simpa using he),?_⟩
    rw [List.append_nil]
    have ht : Fintype.card G.Blocks ≤ Fintype.card Q := by omega
    have : Nonempty G.Blocks := ⟨b⟩
    have hp := Fintype.card_pos (α := G.Blocks)
    have heq : Fintype.card Q - Fintype.card G.Blocks + Fintype.card G.Blocks =
        Fintype.card Q := by omega
    have hl := Nat.mul_le_mul_left (Fintype.card Q-Fintype.card G.Blocks)
      (show 2 ≤ Fintype.card Q + Fintype.card G.Blocks by omega)
    nlinarith
  obtain ⟨c,hm,hh⟩ := small b h
  obtain ⟨u,hu,he⟩ := G.factor.exists_word_le_pred_card (G.connected hc) b c
  obtain ⟨v,hv,hl,hr⟩ := linked_bound hc (G.linked c)
  refine ⟨u++v,join u v b (by rw [he]; exact hv),?_⟩
  rw [List.length_append]
  rcases hh with hh|hh
  · rw [hh]
    omega
  have hs := Nat.mul_le_mul_right (Fintype.card Q) hh
  have : Nonempty G.Blocks := ⟨b⟩
  have hp := Fintype.card_pos (α := G.Blocks)
  have ht : u.length+1 ≤ Fintype.card G.Blocks := by omega
  have hz : 5*Fintype.card G.Blocks ≤ (Fintype.card G.Blocks)^2 + 8 := by
    have he : 5*(Fintype.card G.Blocks:ℤ) ≤ (Fintype.card G.Blocks:ℤ)^2 + 8 := by
      nlinarith [sq_nonneg (2*(Fintype.card G.Blocks:ℤ)-5)]
    exact_mod_cast he
  nlinarith [Nat.mul_le_mul hm hm]

end TruthMines.Results.AperiodicReset.Orientation
