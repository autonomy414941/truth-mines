import TruthMines.WeaklyMonotonic.Absorb
import TruthMines.WeaklyMonotonic.Sink
import TruthMines.WeaklyMonotonic.Example

/-!
# Sharp linear bound for weakly monotonic automata

Every letter may preserve or reverse the common order, allowing
equalities in either direction. No letter is required to be bijective.
For n ≥ 2 the upper bound is 2n−3. For n = 1 subtraction in the
natural numbers gives zero.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.WeaklyMonotonic

/-- The order on the state space witnesses weak monotonicity.
The alphabet can be arbitrary. -/
theorem weakly_monotonic_reset_bound {Q α : Type*} [Fintype Q] [LinearOrder Q]
    (A : Automaton Q α)
    (hm : ∀ a, Monotone (fun x => A.step x a) ∨ Antitone (fun x => A.step x a))
    (hs : A.IsSynchronizing) : A.resetThreshold ≤ 2*Fintype.card Q-3 := by
  obtain ⟨σ,h⟩ := signs_exist hm
  have hn := A.sinkFinset_nonempty_of_isSynchronizing hs
  let : Nonempty Q := ⟨hn.choose⟩
  let l := (univ : Finset Q).min' univ_nonempty
  let r := (univ : Finset Q).max' univ_nonempty
  have hl (x) : l ≤ x := min'_le _ _ (mem_univ x)
  have hr (x) : x ≤ r := le_max' _ _ (mem_univ x)
  by_cases he : l = r
  · have hh := squeeze h hl hr (w := []) he
    exact (A.resetThreshold_le_of_isResetWord hh).trans (by simp)
  obtain ⟨w,hw,hwl,hwr⟩ := absorb hs he
  obtain ⟨v,hv,q,hq⟩ := reset_sink h hs
  have hh : A.IsResetWord (w++v) := by
    apply squeeze h hl hr
    rw [Automaton.eval_append,Automaton.eval_append,hq _ hwl,hq _ hwr]
  have hc := card_le_univ A.sinkFinset
  have hp := card_pos.mpr hn
  apply (A.resetThreshold_le_of_isResetWord hh).trans
  rw [List.length_append]
  omega

/-- Two letters suffice to attain the upper bound at every order n ≥ 2. -/
theorem binary_attainment (n : ℕ) (hn : 2 ≤ n) :
    ∃ A : Automaton (Fin n) Bool,
      (∀ a, Monotone (fun x => A.step x a) ∨ Antitone (fun x => A.step x a)) ∧
      A.IsSynchronizing ∧ A.resetThreshold = 2*n-3 := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  have hs := sharp_sync k
  refine ⟨sharp k,sharp_order k,hs,?_⟩
  have hu := weakly_monotonic_reset_bound _ (sharp_order k) hs
  rw [Fintype.card_fin] at hu
  obtain ⟨w,hw,hr⟩ := (sharp k).exists_resetWord_of_isSynchronizing hs
  have := sharp_lower hr
  omega

end TruthMines.WeaklyMonotonic
