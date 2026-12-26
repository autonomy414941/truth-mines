module

public import TruthMines.Results.AbcCounting.SmallDivisors

/-!
# Choosing the moduli and recovering the exponent

Powers of 2, 3 and 5 suffice. With an extra X^σ in each modulus,
the volume is at most 900 X^(3−a−b−c+3σ). Dividing small common
factors costs at most X^σ in multiplicity, for a total exponent
loss of 4σ.
-/

open Filter Real Finset TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.AbcCounting

@[expose] public noncomputable section

namespace TruthMines.Results.AbcCounting.Moduli

private lemma round_up {p : ℕ} (hp : 1 < p) {Y : ℝ} (hY : 1 ≤ Y) :
    ∃ n : ℕ, (p : ℝ) * Y ≤ ↑(p ^ n) ∧ (↑(p ^ n) : ℝ) ≤ (p : ℝ)^2 * Y := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near (one_le_mul_of_one_le_of_one_le hp'.le hY) hp'
  refine ⟨n + 1, ?_, ?_⟩ <;> rw [Nat.cast_pow]
  · exact h₂.le
  · rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) p)]

private lemma prime_cost {p : ℕ} (hp : 0 < p) (n : ℕ) : ABC.radical (p ^ n) ≤ p := by
  rw [ABC.radical_eq]
  exact (Nat.le_of_dvd (Nat.radical_pos p) UniqueFactorizationMonoid.radical_pow_dvd).trans
    (Nat.radical_le_self_iff.mpr hp.ne')

private def powers (i j k : ℕ) : Moduli where
  a := 2 ^ i
  b := 3 ^ j
  c := 5 ^ k
  ha := by positivity
  hb := by positivity
  hc := by positivity
  ab := Nat.Coprime.pow _ _ (by decide)
  ac := Nat.Coprime.pow _ _ (by decide)
  bc := Nat.Coprime.pow _ _ (by decide)
  ra := prime_cost (by decide) _
  rb := prime_cost (by decide) _
  rc := prime_cost (by decide) _

variable {a b c X σ : ℝ}

lemma choose_moduli (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hσ : 0 < σ) (hX : 1 ≤ X) :
    ∃ M : Moduli, M.Sized a b c σ X ∧ (M.a : ℝ) ≤ 4 * X ^ (1 - a + σ) ∧
      (M.b : ℝ) ≤ 9 * X ^ (1 - b + σ) ∧ (M.c : ℝ) ≤ 25 * X ^ (1 - c + σ) ∧
      (M.volume : ℝ) ≤ 900 * X ^ (3 - (a+b+c) + 3*σ) := by
  have hX' := zero_lt_one.trans_le hX
  obtain ⟨i,hi,hi'⟩ := round_up (by decide : 1 < 2)
    (one_le_rpow hX (by linarith : 0 ≤ 1 - a + σ))
  obtain ⟨j,hj,hj'⟩ := round_up (by decide : 1 < 3)
    (one_le_rpow hX (by linarith : 0 ≤ 1 - b + σ))
  obtain ⟨k,hk,hk'⟩ := round_up (by decide : 1 < 5)
    (one_le_rpow hX (by linarith : 0 ≤ 1 - c + σ))
  simp only [Nat.cast_ofNat] at hi hi' hj hj' hk hk'
  norm_num at hi' hj' hk'
  let M := powers i j k
  have h₁ : (M.a : ℝ) ≤ 4 * X ^ (1 - a + σ) := by simpa [M, powers] using hi'
  have h₂ : (M.b : ℝ) ≤ 9 * X ^ (1 - b + σ) := by simpa [M, powers] using hj'
  have h₃ : (M.c : ℝ) ≤ 25 * X ^ (1 - c + σ) := by simpa [M, powers] using hk'
  refine ⟨M,⟨hi,hj,hk⟩,h₁,h₂,h₃,?_⟩
  rw [volume, Nat.cast_mul, Nat.cast_mul]
  apply (mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h₃
    (by positivity) (by positivity)).trans_eq
  rw [show 3 - (a+b+c) + 3*σ = 1-a+σ + (1-b+σ) + (1-c+σ) by ring,
    rpow_add hX' (1-a+σ + (1-b+σ)), rpow_add hX' (1-a+σ)]
  ring

private lemma small_modulus {r : ℝ} (hr : r < 1) (B : ℝ) :
    ∀ᶠ X : ℝ in atTop, 96 * (B * X ^ r) ≤ X := by
  filter_upwards [power_gap hr (96 * B)] with X h
  rw [rpow_one] at h
  linarith

theorem suitable (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hσ : 0 < σ) (h₁ : σ < a) (h₂ : σ < b) (h₃ : σ < c)
    (h₄ : 3 * σ < a + b + c - 1) :
    ∀ᶠ X : ℝ in atTop, ∃ M : Moduli, M.Sized a b c σ X ∧
      48 * (M.volume : ℝ) ≤ X^2 ∧ 32 * ((M.a : ℝ) + M.b + M.c) ≤ X ∧
      (M.volume : ℝ) ≤ 900 * X ^ (3 - (a+b+c) + 3*σ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    small_modulus (show 1 - a + σ < 1 by linarith) 4,
    small_modulus (show 1 - b + σ < 1 by linarith) 9,
    small_modulus (show 1 - c + σ < 1 by linarith) 25,
    power_gap (show 3 - (a+b+c) + 3*σ < 2 by linarith) (48 * 900)] with X hX he hf hg hh
  obtain ⟨M,hM,hi,hj,hk,hv⟩ := choose_moduli ha hb hc hσ hX
  rw [rpow_two] at hh
  exact ⟨M,hM,by linarith only [hv,hh],by linarith only [hi,hj,hk,he,hf,hg],hv⟩

/-- A lower bound in the whole positive-dimensional range. The input
is a uniform counting upper bound down to arbitrarily small ratios. -/
theorem mazur_lower (h : ∀ δ : ℝ, 0 < δ → SignedBound δ)
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) (hc : 0 < c) (hc' : c ≤ 1)
    (hd : 1 < a + b + c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, X ^ (a+b+c-1-ε) < ((mazur a b c X).ncard : ℝ) := by
  obtain ⟨σ,hσ,hs⟩ := exists_between (show 0 < min a (min b (min c
    (min ((a+b+c-1)/3) (ε/4)))) by simp only [lt_min_iff]; exact ⟨ha,hb,hc,by linarith,by linarith⟩)
  simp only [lt_min_iff] at hs
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs
  have hm := suitable ha' hb' hc' hσ h₁ h₂ h₃ (by linarith)
  have hl := weighted_lower ha' hb' hc' hσ (h _ (by positivity))
  filter_upwards [eventually_gt_atTop (0:ℝ), hm, hl,
    power_gap (show 2 + 4*σ - ε < 2 by linarith) (16 * 900)] with X hX hm' hl' hgap
  obtain ⟨M,hs,hv,ht,hb''⟩ := hm'
  have hu := hl' M hs hv ht
  rw [rpow_two] at hgap
  by_contra! hsmall
  apply hgap.not_ge
  apply hu.trans
  calc
    _ ≤ 16 * (X ^ σ * X ^ (a+b+c-1-ε)) * (900 * X ^ (3-(a+b+c)+3*σ)) := by gcongr
    _ = _ := by
      rw [show 2 + 4*σ - ε = (σ + (a+b+c-1-ε)) + (3-(a+b+c)+3*σ) by ring,
        rpow_add hX (σ + _), rpow_add hX σ]
      ring

end TruthMines.Results.AbcCounting.Moduli
