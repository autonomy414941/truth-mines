module

public import TruthMines.Results.NikodymNeighborhoods.Area

/-!
# Choosing scales against an arbitrary divergent gauge
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods

lemma dyad_mesh {n : ℕ} (hn : 0 < n) : dyad (2*n) ≤ dyad n / n := by
  have H : (n:ℝ) < (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
  rw [two_mul, dyad_add, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (dyad_pos _).le
  simpa [dyad] using one_div_le_one_div_of_le (by positivity) H.le

variable {G : ℝ → ℝ} (hG : Tendsto G (𝓝[>] 0) atTop)
variable {k : ℕ} (s : Stage k)

namespace Stage

structure Suits (G : ℝ → ℝ) (n : ℕ) : Prop extends s.Good n where
  area : s.cost / n ≤ 1 / ((k:ℝ)+1)
  gauge : 2*s.cost ≤ G (dyad (2*n)) / ((k:ℝ)+1)

include hG in
theorem exists_suits : ∃ n, s.Suits G n := by
  have h : Tendsto (fun n : ℕ => dyad (2*n)) atTop (𝓝[>] 0) :=
    dyad_tendsto.comp (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2*n by omega) tendsto_id)
  have ht := tendsto_nhdsWithin_iff.mp h |>.1
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  have ha := s.pos
  have H : ∀ᶠ n in atTop, s.Suits G n := by
    filter_upwards [eventually_gt_atTop 0,ht.eventually_le_const
      (show 0 < s.A/2 by positivity),
      hp.eventually_ge_atTop (5*((k:ℝ)+2)), ht.eventually_le_const
        (show (0:ℝ) < 1 / ((k:ℝ)+1) by positivity),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (s.cost*((k:ℝ)+1)),
      (hG.comp h).eventually_ge_atTop (2*s.cost*((k:ℝ)+1))] with n hn hd hb hf hc hg
    refine ⟨⟨hn,hd,hb,hf,dyad_mesh hn⟩, ?_, ?_⟩
    · exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hc)
    exact (le_div_iff₀ (by positivity)).mpr hg
  exact H.exists

end Stage

def chain : (k : ℕ) → Stage k
  | 0 => Stage.initial
  | k+1 =>
    let s := chain k
    s.advance (s.exists_suits hG).choose_spec.toGood

theorem chain_step (k : ℕ) : ∃ n, ∃ hn : (chain hG k).Suits G n,
    chain hG (k+1) = (chain hG k).advance hn.toGood := by
  exact ⟨_,((chain hG k).exists_suits hG).choose_spec,by rw [chain]⟩

end TruthMines.Results.NikodymNeighborhoods
