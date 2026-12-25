module

public import TruthMines.Results.OneSwap.Reach

/-!
# The rank invariant holds under all schedules

A normal step uses induction at the preceding state. When a marked
process returns, instead use induction at the state three swaps back.
In either case all other private states are unchanged.
-/

@[expose] public section

namespace TruthMines.Results.OneSwap

variable {n : ℕ} {c : Config} {i : Name}

theorem values_card (c : Config) (p : Marks) :
    (total values c p).card = (Finset.univ.filter fun i => p i = true).card := by
  unfold total values
  rw [← Finset.sum_filter,Multiset.card_sum]
  simp

theorem initial_inv (input : Input) : Inv (Config.initial input) := by
  intro p k h
  have off : k = false := Bool.eq_false_iff.mpr fun e => (Nat.lt_irrefl 0 (h.1 e)).elim
  subst k
  have hc : (Finset.univ.filter fun i => p i = true).card = 3 :=
    (values_card (Config.initial input) p).symm.trans h.2.1
  have he : (Finset.univ.filter fun i => ¬p i = true).card = 1 := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => p i = true)
    rw [hc,Finset.card_univ,show Fintype.card Name = 4 by decide] at this
    omega
  have live' : total live (Config.initial input) p = 1 ::ₘ 1 ::ₘ ({1} : Ranks) := by
    simp only [total,live,Config.initial,start,Bool.not_false,Bool.and_true]
    rw [← Finset.sum_filter,Finset.sum_const,hc,Multiset.nsmul_singleton]
    rfl
  have plain' : total plain (Config.initial input) p = {1} := by
    calc
      _ = ∑ _i ∈ Finset.univ.filter (fun i => ¬p i = true), ({1} : Ranks) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        cases p i <;> simp [plain,Config.initial,start]
      _ = _ := by
        rw [Finset.sum_const,he,Multiset.nsmul_singleton]
        rfl
  rw [live',plain']
  apply Ranks.Good.three
  simp [Ranks.Three,Ranks.Median,Config.initial,blank]

theorem Reach.invariant (h : Reach n c) : Inv c := by
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    cases h with
    | start => exact initial_inv _
    | @step u d i hd running =>
      apply refocus i
      intro p j k
      by_cases last : j = true ∧ ((d.fire i).pc i).done = true
      · obtain ⟨rfl,done⟩ := last
        obtain ⟨t,e,lt,g,run,rfl⟩ := hd.two_before done
        have others (l : Name) (ne : l ≠ i) :
            (((e.fire i).fire i).fire i).pc l = e.pc l := by simp [ne]
        rw [unchanged others,unchanged others,unchanged others]
        have end_ := e.last i
        exact ((ih t (by omega) g).focus p i).returning run (g.positive i) done
          end_.1 end_.2.1 end_.2.2 k
      have others (l : Name) (ne : l ≠ i) : (d.fire i).pc l = d.pc l :=
        d.fire_other ne
      rw [unchanged others,unchanged others,unchanged others]
      exact ((ih u (by omega) hd).focus p i).ordinary running (hd.positive i)
        (by rw [Config.fire_self]; rfl) rfl j k
        (fun hj => Bool.eq_false_iff.mpr (fun e => last ⟨hj,e⟩))

end TruthMines.Results.OneSwap
