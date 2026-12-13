import TruthMines.ExceptionalAbc.PrimeMass
import TruthMines.ExceptionalAbc.PrimePowers
import TruthMines.ExceptionalAbc.Scale
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exceptional abc triples with constant approaching four times the square root of e

For each positive `κ < 4 * √(exp 1)` infinitely many distinct positive
integers `c` occur in primitive triples `a + b = c` satisfying

`c > rad(abc) * exp (κ * √(log c) / log (log c))`.

The proof uses integer exponent words with a discrete logistic profile.
The denominator in this bound is outside the square root.
-/

open Filter Finset Real UniqueFactorizationMonoid
noncomputable section

namespace ExceptionalAbc

variable {κ ε X : ℝ}

private lemma prime_card {S : Finset ℕ} (he : ε < 1 / 4) (hx : 2 < X)
    (hp : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ X)
    (hm : (1 - ε) * X < (∑ p ∈ S, (log X - log p)) * log X) :
    1 ≤ (#S : ℝ) ∧ (1 - ε) * X ≤ #S * (log X)^2 ∧ (#S : ℝ) ≤ X := by
  have h₁ : 0 < 1 - ε := by linarith
  have hl : 0 < log X := log_pos (by linarith)
  have hn : (1 - ε) * X < #S * (log X)^2 := by
    refine hm.trans_le ?_
    rw [sq, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hl.le
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun p _ => sub_le_self _ (log_natCast_nonneg p)
  have hpos : (0 : ℝ) < #S := pos_of_mul_pos_left
    ((mul_pos h₁ (by linarith : 0 < X)).trans hn) (sq_nonneg _)
  have hc : #S ≤ ⌊X⌋₊ := by
    have sub : S ⊆ Ioc 0 ⌊X⌋₊ := by
      intro p h
      exact mem_Ioc.mpr ⟨(hp p h).1.pos, Nat.le_floor (hp p h).2.2⟩
    simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card sub
  exact ⟨by exact_mod_cast (show 1 ≤ #S by exact_mod_cast hpos), hn.le,
    (Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith))⟩

/-- Arbitrarily large logarithmic heights, with a bound on the actual
natural-number radical of the product. -/
theorem exceptional_log (hκ : 0 < κ) (hlt : κ < 4 * √(exp 1)) (A : ℝ) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧
      A < log c ∧ 2 ≤ log (log c) ∧
      log (radical (a * b * c) : ℕ) + κ * √(log c) / log (log c) < log c := by
  obtain ⟨ε, hε, he, hc⟩ := choose_slack hκ hlt
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_parameters hε he (max A (exp 2)))
  obtain ⟨X, S, hm, hx, hp, hG⟩ := PrimeMass.exists_primes
    (θ := 1 - ε) (by linarith) (by linarith) M
  obtain ⟨hA, hs, hj, hmargin, hblocks⟩ := hM X hm
  obtain ⟨hcard, hn, hn'⟩ := prime_card he hx hp hG
  have hx' : 0 < X := by linarith
  have hl : 0 < log X := log_pos (by linarith)
  have hsize := hmargin #S hn hn'
  rw [← Fintype.card_coe S] at hsize
  let p : S → ℕ := Subtype.val
  obtain ⟨m, K, x, y, _, hk, hm', hne, hmod, hd, hd'⟩ :=
    congruent_words (value p) hε (by linarith : 1 ≤ X) hs (log_scale ε hx') hblocks
      hsize.1 hsize.2
  obtain ⟨a, b, c, ha, hb, hab, hcop, hlo, hhi, hrad⟩ :=
    triple_of_collision (p := p) (fun i => (hp i i.property).1) Subtype.val_injective
      (fun i => (hp i i.property).2.1) (fun i => (hp i i.property).2.2)
      (by linarith : 1 ≤ X) hne hmod hd hd'
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (hsize.1.trans hk)
  rw [Fintype.card_coe] at hm' hk
  have hheight : max A (exp 2) < log c := by
    have h₁ := mul_le_mul_of_nonneg_right hcard hl.le
    linarith only [h₁, hm', hA, hK, hlo, log_pos (by norm_num : (1 : ℝ) < 2)]
  have he₂ : exp 2 < log c := (le_max_right _ _).trans_lt hheight
  have hH := (exp_pos 2).trans he₂
  have hlog : 2 ≤ log (log c) := by simpa using (log_lt_log (exp_pos _) he₂).le
  have hbound : log c ≤ factor ε * X * K * log X := by
    refine hhi.trans_eq ?_
    unfold factor scale
    ring
  rw [mul_assoc (κ^2)] at hc
  have hgain := compare_saving hκ hε he hc hx' hl hG hn hk hK hj hH hlog hbound
  refine ⟨a, b, c, ha, hb, hab, hcop, (le_max_left _ _).trans_lt hheight, hlog, ?_⟩
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hgain
  change m * log 2 + log (radical (a * b * c) : ℕ) ≤
    log c + log 2 + ∑ i : S, log (i.val : ℝ) at hrad
  rw [sum_coe_sort S (fun z : ℕ => log z)] at hrad
  linarith only [hm', hrad, hgain]

/-- Infinitely many distinct heights attain every constant below `4 √e`. -/
theorem infinitely_many_exceptional (hκ : 0 < κ) (hlt : κ < 4 * √(exp 1)) :
    Set.Infinite {c : ℕ | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧
      (radical (a * b * c) : ℕ) * exp (κ * √(log c) / log (log c)) < (c : ℝ)} := by
  apply Set.infinite_of_not_bddAbove
  rw [not_bddAbove_iff]
  intro R
  obtain ⟨a, b, c, ha, hb, hab, hcop, hR, _, h⟩ := exceptional_log hκ hlt R
  refine ⟨c, ⟨a, b, ha, hb, hab, hcop, ?_⟩, ?_⟩
  · have hr : (0 : ℝ) < (radical (a * b * c) : ℕ) := by exact_mod_cast Nat.radical_pos _
    have hc : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
    have h' := exp_lt_exp.mpr h
    rwa [exp_add, exp_log hr, exp_log hc] at h'
  · exact_mod_cast hR.trans_le (log_le_self (Nat.cast_nonneg c))

/-- A numerical specialization above the previous constant 6.56338. -/
theorem infinitely_many_exceptional_65948 :
    Set.Infinite {c : ℕ | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧
      (radical (a * b * c) : ℕ) * exp (6.5948 * √(log c) / log (log c)) < (c : ℝ)} := by
  apply infinitely_many_exceptional (by norm_num)
  have h : (6.5948 : ℝ) / 4 < √(exp 1) := by
    rw [Real.lt_sqrt (by norm_num)]
    exact lt_trans (by norm_num) exp_one_gt_d9
  linarith

end ExceptionalAbc
