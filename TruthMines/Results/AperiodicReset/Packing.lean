module

public import TruthMines.Results.AperiodicReset.Powers

/-!
# An independent image at a quadratic discount

The first power opens at least m holes, and every subsequent power
opens at least one more. With h holes at the stopping time, this costs
at most m(h+1-m), hence at most (h+1)²/4.
-/

@[expose] public section


open Finset TruthMines.Core.Automata

namespace TruthMines.Results.AperiodicReset

variable {Q α : Type*} [DecidableEq Q] {A : Automaton Q α} {U X S : Finset Q}

private lemma remove_edges (R : Region A U) (ha : AcyclicLetters A) {m : ℕ}
    (hm : ∀ a, #(moved A U a) ≤ m) (S : Finset Q) :
    ∃ w : List α, Independent A (remain A U S w) ∧
      w.length + m * #(remain A U S w) ≤ m * #S := by
  by_cases hn : Independent A S
  · have hh : Independent A (remain A U S []) := by
      intro x hx a hy
      exact hn x (by simpa using (mem_inter.mp hx).1) a (by simpa using (mem_inter.mp hy).1)
    exact ⟨[],hh,by simpa using Nat.mul_le_mul_left m (remain_card A U S [])⟩
  obtain ⟨w,hw,ht⟩ := occupied_edge R ha hm hn
  obtain ⟨v,hv,hl⟩ := remove_edges R ha hm (remain A U S w)
  refine ⟨w++v,by rw [R.append]; exact hv,?_⟩
  rw [R.append,List.length_append,hw]
  have h := Nat.mul_le_mul_left m (show #(remain A U S w)+1 ≤ #S from ht)
  rw [Nat.mul_add,Nat.mul_one] at h
  omega
termination_by #S

lemma pack (R : Region A U) (ha : AcyclicLetters A) :
    ∃ w : List α, Independent A (remain A U U w) ∧
      4*w.length ≤ (#U - #(remain A U U w)+1)^2 := by
  obtain ⟨m,w,hw,hc,hm⟩ := seed R ha
  obtain ⟨v,hv,hl⟩ := remove_edges R ha hm (remain A U U w)
  refine ⟨w++v,by rw [R.append]; exact hv,?_⟩
  rw [R.append,List.length_append,hw]
  let X := remain A U (remain A U U w) v
  let h := #U - #X
  have he : h + #X = #U := Nat.sub_add_cancel (card_le_card (remain_sub ..))
  have hi : #(remain A U U w) + m ≤ h + #X := he.symm ▸ hc
  change v.length + m * #X ≤ _ at hl
  change 4*(m+v.length) ≤ (h+1)^2
  have hh : 0 ≤ ((h:ℤ)+1-2*m)^2 := sq_nonneg _
  have hx : (v.length:ℤ) + m * (#X:ℤ) ≤ m * (#(remain A U U w):ℤ) := by exact_mod_cast hl
  have ht : (m:ℤ) * ((#(remain A U U w):ℤ)+m) ≤ m*((h:ℤ)+#X) := by
    exact_mod_cast Nat.mul_le_mul_left m hi
  have hf : 4*((m:ℤ)+v.length) ≤ ((h:ℤ)+1)^2 := by linarith
  exact_mod_cast hf

end TruthMines.Results.AperiodicReset
