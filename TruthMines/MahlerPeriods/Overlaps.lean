module

public import TruthMines.MahlerPeriods.WordCount

/-!
# Short transitions between two words

Fix the words at both ends of a transition of length below n.
After removing the shortest possible transition, the leftover words
are prefixes of the terminal word. Any two such prefixes commute by
overlap. Their periodically repeated values are therefore equal.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

variable {b n m i j p s t r : ℕ} {x : ℝ} {d : ℕ → ℤ}

theorem code_add (b : ℕ) (x : ℝ) (i s t : ℕ) :
    code b x (s + t) i = (b : ℤ) ^ t * code b x s i + code b x t (i + s) := by
  simp only [code, add_assoc, pow_add]
  ring

theorem block_shift (h : block d m i = block d m j) (hl : s + t ≤ m) :
    block d t (i + s) = block d t (j + s) := by
  funext k
  simpa only [block, add_assoc] using congrFun h ⟨s + k.val, by omega⟩

/-- All short transitions in R have the same initial and final words. -/
structure Links (d : ℕ → ℤ) (m n : ℕ) (R : ℕ → ℕ → Prop) : Prop where
  room : 2 * n ≤ m
  short : ∀ {i s}, R i s → s < n
  first : ∀ {i s j t}, R i s → R j t → block d m i = block d m j
  last : ∀ {i s j t}, R i s → R j t → block d m (i + s) = block d m (j + t)

namespace Links

variable {R : ℕ → ℕ → Prop}

theorem overlap (h : Links d m n R) (hr : R i r) (hs : R j s) (hrs : r ≤ s)
    (ht : t < n) :
    block d t ((i + r) + (s - r)) = block d t (i + r) := by
  have hm := h.room
  have hs' := h.short hs
  rw [add_assoc, Nat.add_sub_of_le hrs]
  exact (block_shift (h.first hr hs) (by omega)).trans (block_mono (h.last hs hr) (by omega))

theorem commute (h : Links (digit b x) m n R)
    (hr : R i r) (hs : R j s) (ht : R p t) (hrs : r ≤ s) (hrt : r ≤ t) :
    ((b : ℤ) ^ (t - r) - 1) * code b x (s - r) (i + r) =
    ((b : ℤ) ^ (s - r) - 1) * code b x (t - r) (i + r) := by
  have h₁ := code_of_block (h.overlap hr hs hrs
    (show t - r < n by have := h.short ht; omega))
  have h₂ := code_of_block (h.overlap hr ht hrt
    (show s - r < n by have := h.short hs; omega))
  have he := congrArg (fun k => code b x k (i + r)) (Nat.add_comm (s - r) (t - r))
  rw [code_add, code_add, h₁, h₂] at he
  linarith

theorem extend (h : Links (digit b x) m n R)
    (hr : R i r) (hs : R j s) (hrs : r ≤ s) :
    code b x s j =
      (b : ℤ) ^ (s - r) * code b x r i + code b x (s - r) (i + r) := by
  have hm := h.room
  have hs' := h.short hs
  rw [code_of_block (block_mono (h.first hs hr) (show s ≤ m by omega)),
    ← code_add, Nat.add_sub_of_le hrs]

end Links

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
