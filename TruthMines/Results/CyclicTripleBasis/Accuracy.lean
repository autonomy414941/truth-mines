module

public import TruthMines.Results.CyclicTripleBasis.Blocks

/-! # The loss from shortening all digits at a fixed dimension -/

@[expose] public section

namespace TruthMines.Results.CyclicTripleBasis

variable {C R : ℕ}

lemma power_fraction {n : ℕ} {a b ε : ℝ} (hb : 0 < b) (ha : 0 ≤ a)
    (hε : n * (b - a) ≤ ε * b) :
    (1 - ε) * b ^ n ≤ a ^ n := by
  let d := a / b - 1
  have hd : -2 ≤ d := by
    have := div_nonneg ha hb.le
    unfold d
    linarith
  have h : 1 - ε ≤ 1 + n * d := by
    apply le_of_mul_le_mul_right _ hb
    dsimp [d]
    field_simp
    linarith
  have hh := h.trans (one_add_mul_le_pow hd n)
  rw [show 1 + d = a / b by unfold d; ring, div_pow, le_div_iff₀ (by positivity)] at hh
  exact hh

theorem choose_scale (C d L B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, L ≤ R ∧ C + 2 ≤ R ∧ (B : ℝ) ≤ ε * R ∧
      ∀ (s : Scale C R) (q : ℕ), q ≤ s.top ^ d →
        (1 - ε) * q ≤ (((s.N - 1 : ℕ) ^ d : ℕ) : ℝ) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (((d : ℝ) * (C + 2) + B) / ε)
  let R := r + L + C + 2
  have h : (d : ℝ) * (C + 2) + B ≤ ε * R := by
    rw [div_lt_iff₀ hε] at hr
    rw [mul_comm ε]
    exact hr.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show r ≤ R by unfold R; omega))
      hε.le)
  refine ⟨R, by unfold R; omega, by unfold R; omega, by nlinarith, ?_⟩
  intro s q hq
  by_cases hε1 : ε ≤ 1
  · have hb : (0 : ℝ) < s.top := by exact_mod_cast (s.npos.trans_le (Nat.le_add_right _ _))
    apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq) (sub_nonneg.mpr hε1))
    push_cast
    rw [Nat.cast_sub s.npos, Nat.cast_one]
    have hn : (1 : ℝ) ≤ s.N := by exact_mod_cast s.npos
    apply power_fraction hb (by linarith)
    have hk : (1 : ℝ) ≤ s.K := by exact_mod_cast s.kpos
    have h1 : (s.top : ℝ) - (s.N - 1 : ℝ) ≤ (C + 2 : ℝ) * s.K := by
      unfold Scale.top
      push_cast
      linarith
    have h2 : (R : ℝ) * s.K ≤ s.top := by
      exact_mod_cast s.bound.trans (Nat.le_add_right s.N ((C+1)*s.K))
    calc
      _ ≤ (d : ℝ) * ((C + 2 : ℝ) * s.K) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ε * R * s.K := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ ε * s.top := by rw [mul_assoc]; gcongr
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans (by positivity)

end TruthMines.Results.CyclicTripleBasis
