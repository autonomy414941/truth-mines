module

public import TruthMines.Core.Automata.Basic

/-!
# Backwards-Compatible Re-Exports of Finite Automata and Corank Foundations

The shared complete deterministic finite automaton model (`Automaton`), word evaluation,
subset image and preimage calculus, synchronization and reset threshold (`resetThreshold`),
sink-component reduction (`sinkFinset`, `sinkAutomaton`), and corank hierarchy
(`minCorankLength`, `corankGap`, `maxCorankAtLength`) live in `TruthMines.Core.Automata.Basic`
and are re-exported here in `TruthMines.Results.CernyCubicResetBound` so existing packages resolve
unchanged.
-/

@[expose] public section

namespace TruthMines.Results.CernyCubicResetBound

export TruthMines.Core.Automata (Automaton)

namespace Automaton

export TruthMines.Core.Automata.Automaton (
  eval
  eval_nil
  eval_cons
  eval_append
  eval_singleton
  image
  mem_image
  image_nil
  image_append
  image_subset_image
  card_image_le
  image_univ_append_subset
  preimage
  mem_preimage
  preimage_nil
  preimage_append
  inter_image_univ_subset_image_preimage
  card_inter_image_univ_le_card_preimage
  IsResetWord
  IsSynchronizing
  IsStronglyConnected
  image_nonempty
  isResetWord_iff_card_image_univ_le_one
  resetThreshold
  exists_resetWord_of_isSynchronizing
  resetThreshold_le_of_card_image_le_one
  resetThreshold_le_of_isResetWord
  exists_letter_merging_pair
  exists_letter_two_le_card_preimage_singleton
  exists_word_le_pred_card
  sinkFinset
  mem_sinkFinset
  sinkFinset_nonempty_of_isSynchronizing
  step_mem_sinkFinset
  eval_mem_sinkFinset
  exists_word_to_sinkFinset
  exists_word_absorb_into_sinkFinset
  SinkState
  sinkAutomaton
  sinkAutomaton_eval_val
  sinkAutomaton_isStronglyConnected
  sinkAutomaton_isSynchronizing
  resetThreshold_le_sq_add_sinkAutomaton
  minCorankLength
  corankGap
  minCorankLength_set_nonempty
  exists_word_minCorankLength
  minCorankLength_le_of_card_add_le
  minCorankLength_zero
  minCorankLength_pred_card_eq_resetThreshold
  minCorankLength_mono
  minCorankLength_succ_eq_add_corankGap
  minCorankLength_eq_add_sum_corankGap
  maxCorankAtLength
  maxCorankAtLength_mem_filter
  maxCorankAtLength_lt_card
  minCorankLength_maxCorankAtLength_le
  le_maxCorankAtLength_of_minCorankLength_le
  maxCorankAtLength_mono
  corank_le_maxCorankAtLength
  exists_word_maxCorankAtLength
)

end Automaton

end TruthMines.Results.CernyCubicResetBound
