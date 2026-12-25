module

public import TruthMines.Results.WeaklyMonotonic.Statement
import TruthMines.Results.WeaklyMonotonic.Absorb
import TruthMines.Results.WeaklyMonotonic.Sink
import TruthMines.Results.WeaklyMonotonic.Example

/-!
# Sharp linear bound for weakly monotonic automata
-/

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.WeaklyMonotonic

public theorem weakly_monotonic_reset_bound.{u, v} :
    Claim.weakly_monotonic_reset_bound.{u, v} := by
  intro Q α _ _ A hm hs
  obtain ⟨σ, h⟩ := signs_exist hm
  have hn := A.sinkFinset_nonempty_of_isSynchronizing hs
  let : Nonempty Q := ⟨hn.choose⟩
  let l := (univ : Finset Q).min' univ_nonempty
  let r := (univ : Finset Q).max' univ_nonempty
  have hl (x) : l ≤ x := min'_le _ _ (mem_univ x)
  have hr (x) : x ≤ r := le_max' _ _ (mem_univ x)
  by_cases he : l = r
  · have hh := squeeze h hl hr (w := []) he
    exact (A.resetThreshold_le_of_isResetWord hh).trans (by simp)
  obtain ⟨w, hw, hwl, hwr⟩ := absorb hs he
  obtain ⟨v, hv, q, hq⟩ := reset_sink h hs
  have hh : A.IsResetWord (w ++ v) := by
    apply squeeze h hl hr
    rw [Automaton.eval_append, Automaton.eval_append, hq _ hwl, hq _ hwr]
  have hc := card_le_univ A.sinkFinset
  have hp := card_pos.mpr hn
  apply (A.resetThreshold_le_of_isResetWord hh).trans
  rw [List.length_append]
  omega

public theorem binary_attainment : Claim.binary_attainment := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hs := sharp_sync k
  refine ⟨sharp k, sharp_order k, hs, ?_⟩
  have hu := weakly_monotonic_reset_bound (sharp k) (sharp_order k) hs
  rw [Fintype.card_fin] at hu
  obtain ⟨w, hw, hr⟩ := (sharp k).exists_resetWord_of_isSynchronizing hs
  have := sharp_lower hr
  omega

end TruthMines.Results.WeaklyMonotonic
