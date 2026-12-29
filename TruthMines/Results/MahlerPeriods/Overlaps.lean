module

public import TruthMines.Results.MahlerPeriods.WordCount
public import TruthMines.Core.Combinatorics.Words.RauzyMarking

/-!
# Short transitions between two words

Short-transition overlap links are re-exported from
`TruthMines.Core.Combinatorics.Words.RauzyMarking`; rational height sizing `Sized`
for radix-`b` approximation tables remains here.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

export TruthMines.Core.Combinatorics.Words (code_add block_shift Links)

namespace Links
export TruthMines.Core.Combinatorics.Words.Links
  (room short first last mk overlap commute_cocycle commute extend)
end Links

variable {b n t : ℕ}

/-- A nonnegative rational written with integers bounded by the value
of a word of length n, including the upper endpoint. -/
def Sized (b n : ℕ) (z : ℚ) : Prop :=
  ∃ p d : ℤ, 0 ≤ p ∧ p ≤ (b : ℤ) ^ n ∧ 0 < d ∧ d ≤ (b : ℤ) ^ n ∧ z = p / (d : ℚ)

theorem Sized.zero (hb : 1 < b) (n : ℕ) : Sized b n 0 :=
  ⟨0, 1, le_rfl, by positivity, zero_lt_one,
    one_le_pow₀ (by exact_mod_cast hb.le), by simp⟩

theorem Sized.code (hb : 1 < b) (x : ℝ) (i : ℕ) (h : t ≤ n) :
    Sized b n (Digits.code b x t i) :=
  ⟨_, 1, (code_bounds hb x t i).1, (code_bounds hb x t i).2.le.trans
    (pow_le_pow_right₀ (by exact_mod_cast hb.le) h), zero_lt_one,
    one_le_pow₀ (by exact_mod_cast hb.le), by simp⟩

theorem Sized.mono (hb : 1 < b) {z : ℚ} (h : Sized b t z) (ht : t ≤ n) : Sized b n z := by
  obtain ⟨p, q, hp, hp', hq, hq', hz⟩ := h
  have he := pow_le_pow_right₀ (show (1 : ℤ) ≤ b by exact_mod_cast hb.le) ht
  exact ⟨p, q, hp, hp'.trans he, hq, hq'.trans he, hz⟩

end TruthMines.MahlerPeriods.Digits
