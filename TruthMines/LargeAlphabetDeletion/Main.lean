module

public import TruthMines.LargeAlphabetDeletion.Uniform

/-!
# Sharp order of the correction to the large-alphabet deletion rate

For every fixed deletion probability strictly between zero and one,
the capacity exceeds the erasure rate minus the mask entropy by Θ(1/q).
See `capacity_bounds` for explicit constants and `capacity_limit` for the
additive asymptote.
-/

@[expose] public section

namespace TruthMines.LargeAlphabetDeletion

noncomputable section

open Finset Real

variable {q n : ℕ} {d : ℝ}

open Filter Topology

lemma rate_le {U : ℝ} (P : Law q (n+1))
    (h : information d P ≤ ((n : ℝ)+1) * U + log ((n : ℝ)+1+1)) :
    information d P / (↑(n+1 : ℕ) : ℝ) ≤
      U + (log 2 + log ((n:ℝ)+1))/((n:ℝ)+1) := by
  have hn : 0 < (n : ℝ)+1 := by positivity
  have hl := log_le_log (by positivity : 0 < (n:ℝ)+1+1)
    (show (n:ℝ)+1+1 ≤ 2*((n:ℝ)+1) by linarith)
  rw [log_mul (by norm_num) hn.ne'] at hl
  rw [Nat.cast_add, Nat.cast_one, div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
  linarith only [h, hl]

lemma rate_bddAbove (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (n : ℕ) :
    BddAbove (Set.range fun P : Law q (n+1) => information d P / (↑(n+1 : ℕ) : ℝ)) := by
  refine ⟨noise d + (1-d)*logZ q d + (log 2 + log ((n:ℝ)+1))/((n:ℝ)+1), ?_⟩
  rintro _ ⟨P, rfl⟩
  apply rate_le
  simpa only [Nat.cast_add, Nat.cast_one] using information_le hq hd hd' P

lemma block_ge (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1) (n : ℕ) :
    benchmark q d + bonus d/q ≤ block q d (n+1) := by
  let P := uniformLaw (show 0 < q by omega) (n+1)
  apply le_trans _ (le_csSup (rate_bddAbove (by omega : 0 < q) hd hd' n)
    (Set.mem_range_self (f := fun P : Law q (n+1) => information d P / (↑(n+1 : ℕ) : ℝ)) P))
  rw [Nat.cast_add, Nat.cast_one, le_div_iff₀ (by positivity), mul_comm]
  exact information_uniform hq hd hd' n

lemma capacity_ge (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1) :
    benchmark q d + bonus d/q ≤ capacity q d := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨n, rfl⟩
  exact block_ge hq hd hd' n

lemma capacity_le_block (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1) (n : ℕ) :
    capacity q d ≤ block q d (n+1) := by
  apply csInf_le _ (Set.mem_range_self n)
  refine ⟨benchmark q d + bonus d/q, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact block_ge hq hd hd' m

lemma capacity_le_of_information (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1) {U : ℝ}
    (h : ∀ (n : ℕ) (P : Law q n), information d P ≤ n * U + log ((n:ℝ)+1)) :
    capacity q d ≤ U := by
  have lim : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have small : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa only [rpow_one] using
      (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have endpt : Tendsto (fun n : ℕ => U + (log 2 + log ((n:ℝ)+1))/((n:ℝ)+1))
      atTop (𝓝 U) := by
    simpa only [Function.comp_def, add_div, add_zero] using
      (tendsto_const_nhds (x := U)).add ((lim.const_div_atTop (log 2)).add (small.comp lim))
  apply ge_of_tendsto endpt
  apply Eventually.of_forall
  intro n
  apply (capacity_le_block hq hd hd' n).trans
  apply csSup_le
  · exact ⟨_, uniformLaw (by omega : 0 < q) (n+1), rfl⟩
  rintro _ ⟨P, rfl⟩
  apply rate_le
  simpa only [Nat.cast_add, Nat.cast_one] using h (n+1) P

theorem capacity_le (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1) :
    capacity q d ≤ noise d + (1-d)*log (q + excess d) :=
  capacity_le_of_information hq hd hd' fun _ P => information_le (by omega) hd hd' P

/-- Two-sided bounds, with the same power of q on both sides. -/
theorem capacity_bounds (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1) :
    2 * (d*(1-d)) * log 2 / q ≤ capacity q d - benchmark q d ∧
    capacity q d - benchmark q d ≤ (1-d) * (exp (priceOne d + priceTwo d) - 1) / q := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have he := add_pos_of_pos_of_nonneg hq' (excess_nonneg hd hd')
  have hl := log_le_sub_one_of_pos (div_pos he hq')
  rw [log_div he.ne' hq'.ne', add_div, div_self hq'.ne'] at hl
  constructor
  · exact le_sub_iff_add_le'.mpr (capacity_ge hq hd hd')
  have hu := capacity_le hq hd hd'
  rw [noise, phi, phi] at hu
  rw [benchmark, ← excess, mul_div_assoc]
  linarith only [hu, mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hd'.le)]

/-- The gap above the benchmark has order exactly 1/q for every fixed d. -/
theorem correction_order (hd : 0 < d) (hd' : d < 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ q : ℕ, 2 ≤ q →
      c / q ≤ capacity q d - benchmark q d ∧ capacity q d - benchmark q d ≤ C / q := by
  refine ⟨bonus d, (1-d)*excess d, bonus_pos hd hd', ?_, fun _ hq => capacity_bounds hq hd hd'⟩
  have h := capacity_bounds (le_refl 2) hd hd'
  exact (div_le_div_iff_of_pos_right (by norm_num : 0 < ((2 : ℕ) : ℝ))).mp (h.1.trans h.2)

/-- The gap to the erasure bound tends to the entropy of one deletion flag. -/
theorem capacity_limit (hd : 0 < d) (hd' : d < 1) :
    Tendsto (fun q : ℕ => (1-d)*log q - capacity q d) atTop
      (𝓝 (-(d*log d + (1-d)*log (1-d)))) := by
  have h (c : ℝ) := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop c
  have lim (c : ℝ) :
      Tendsto (fun q : ℕ => -(d*log d + (1-d)*log (1-d)) - c/q)
        atTop (𝓝 (-(d*log d + (1-d)*log (1-d)))) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := -(d*log d + (1-d)*log (1-d)))).sub (h c)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (lim ((1-d)*(exp (priceOne d + priceTwo d)-1))) (lim (2*(d*(1-d))*log 2))
  · filter_upwards [eventually_ge_atTop 2] with q hq
    have hu := (capacity_bounds hq hd hd').2
    unfold benchmark at hu
    linarith only [hu]
  · filter_upwards [eventually_ge_atTop 2] with q hq
    have hl := (capacity_bounds hq hd hd').1
    unfold benchmark at hl
    linarith only [hl]

end

end TruthMines.LargeAlphabetDeletion
