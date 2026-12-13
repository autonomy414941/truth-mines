import TruthMines.AbcSpectrum.PrimeSupply

/-!
# Many odd primes between two constant multiples of a parameter
-/

open Filter Finset Real Topology AbcSpectrum

noncomputable section

namespace SquarefulTriples.Gap

lemma scaled {c : ℝ} (hc : 0 < c) : Tendsto (fun X => number (c*X)/(X/log X)) atTop (𝓝 c) := by
  have ht := number_ratio.comp (tendsto_id.const_mul_atTop hc)
  have he := ((tendsto_const_nhds (x := log c)).div_atTop Real.tendsto_log_atTop).add_const 1
  rw [zero_add] at he
  have hh := ht.mul ((tendsto_const_nhds (x := c)).div he one_ne_zero)
  rw [div_one,one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 1, (tendsto_id.const_mul_atTop hc).eventually
    (eventually_gt_atTop 1)] with x hx hcx
  have := log_pos hx
  have he : 0 < x := by linarith
  have hs : 0 < log c + log x := by rw [← log_mul hc.ne' he.ne']; exact log_pos hcx
  change number (c*x)/(c*x/log (c*x))*(c/(log c/log x + 1)) = _
  rw [log_mul hc.ne' he.ne']
  field_simp

def block (X : ℝ) := primes (4*X) \ primes (2*X)

lemma mem_block {p : ℕ} {X : ℝ} (hp : p ∈ block X) :
    p.Prime ∧ p ≠ 2 ∧ 2*X < p ∧ (p:ℝ) ≤ 4*X := by
  obtain ⟨hl,hh⟩ := Finset.mem_sdiff.mp hp
  have hp := And.intro hl hh
  simp only [primes,mem_erase,Nat.mem_primesLE] at hp
  have he := hp.1.2.2.ne_zero
  simp only [Nat.le_floor_iff' he] at hp
  exact ⟨hp.1.2.2,hp.1.1,lt_of_not_ge (fun h => hp.2 ⟨hp.1.1,h,hp.1.2.2⟩),hp.1.2.1⟩

lemma many_primes : ∀ᶠ X in atTop, X/log X ≤ (#(block X) : ℝ) := by
  have h := (scaled (show (0:ℝ) < 4 by norm_num)).sub (scaled (show (0:ℝ) < 2 by norm_num))
  filter_upwards [eventually_gt_atTop 1,h.eventually (lt_mem_nhds (by norm_num : (1:ℝ) < 4-2))]
    with X hx hX
  have : primes (2*X) ⊆ primes (4*X) := by
    intro p hp
    simp only [primes,mem_erase,Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1, hp.2.1.trans (Nat.floor_mono (by linarith)),hp.2.2⟩
  rw [block,card_sdiff_of_subset this,Nat.cast_sub (card_le_card this)]
  change 1 < number (4*X)/(X/log X)-number (2*X)/(X/log X) at hX
  have hl := log_pos hx
  have hh : 0 < X := by linarith
  rw [← sub_div,lt_div_iff₀ (by positivity),one_mul] at hX
  exact hX.le

end SquarefulTriples.Gap
