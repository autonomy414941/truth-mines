module

public import TruthMines.Results.UniformSquarefree.Lower

/-! # Balancing the counting error against the local density -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

lemma balance {c C δ ε X Y : ℝ} (hc : 0 < c) (hC : 0 < C) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hd : 8*δ ≤ ε) (h : X*c ≤ C * X^(3/4 : ℝ) * Y^δ * Y^δ) :
    X ≤ (C/c)^4 * Y^ε := by
  have hp := zero_lt_one.trans_le hX
  have hy := zero_lt_one.trans_le hY
  have he : X ^ (1/4 : ℝ) ≤ C/c * Y^(δ+δ) := by
    apply le_of_mul_le_mul_right _ (mul_pos (rpow_pos_of_pos hp (3/4)) hc)
    calc
      _ = X*c := by
        rw [← mul_assoc,← Real.rpow_add hp, show (1/4 : ℝ) + 3/4 = 1 by norm_num,rpow_one]
      _ ≤ _ := h
      _ = _ := by rw [Real.rpow_add hy]; field_simp
  have hh := pow_le_pow_left₀ (rpow_nonneg hp.le _) he 4
  rw [← Real.rpow_mul_natCast hp.le,show (1/4 : ℝ) * (4 : ℕ) = 1 by norm_num,
    Real.rpow_one,mul_pow,← Real.rpow_mul_natCast hy.le] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY
    (by push_cast; linarith)) (by positivity))

lemma empty_range (d : ℕ) {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (f : ℤ[X]) (H : ℝ), f.natDegree ≤ d →
      (f.map (algebraMap ℤ ℚ)).Separable → Bounded f H → 1 ≤ H → Admissible f k →
      ∀ N : ℕ, 0 < N → count f k N = 0 → (N : ℝ) ≤ B * H^ε := by
  let δ := min (ε/8) (1/4)
  have he' : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨c,hc,hl⟩ := density_lower d hk he'
  obtain ⟨C,hC,hu⟩ := UniformSquarefree.power_free d hk he'
  refine ⟨(C/c)^4,by positivity,?_⟩
  intro f H hd hf hb hH ha N hN hzero
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp := zero_lt_one.trans_le hn
  have ht := zero_lt_one.trans_le hH
  have hs := hu f N (N * H) hd hf
    (fun i => (hb i).trans (le_mul_of_one_le_left ht.le hn)) hN (le_mul_of_one_le_right hp.le hH)
  rw [hzero,Nat.cast_zero,zero_sub,abs_neg,Real.mul_rpow hp.le ht.le] at hs
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hw : 1 / (k : ℝ) + δ ≤ 3/4 := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hk',
      show δ ≤ 1/4 from min_le_right ..]
  apply balance (δ := δ) hc hC hn hH (by linarith [show δ ≤ ε/8 from min_le_left ..])
  calc
    _ ≤ N * (H^δ * density f k) := mul_le_mul_of_nonneg_left (hl f H hd hf hb hH ha) hp.le
    _ = (N * density f k) * H^δ := by ring
    _ ≤ (C * (N : ℝ)^(1/(k : ℝ)) * ((N : ℝ)^δ * H^δ)) * H^δ :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hs) (by positivity)
    _ = C * (N : ℝ)^(1/(k : ℝ)+δ) * H^δ * H^δ := by rw [Real.rpow_add hp]; ring
    _ ≤ _ := by gcongr

end UniformSquarefree
