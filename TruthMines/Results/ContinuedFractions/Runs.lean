module

public import TruthMines.Core.NumberTheory.ContinuedFractions.Continuants
public import TruthMines.Results.ContinuedFractions.TracePeriod

/-!
# Periods at a cut

The short extra prefixes of a family of transitions have lengths
which are periods of a common long word. The shortest positive period
divides all of them. We truncate the run of this period at a length
between p and 4p to obtain a common trace denominator.
-/

@[expose] public section
noncomputable section

namespace TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.ContinuedFractions

open Matrix Core.Combinatorics.Words

variable {d : ℕ → ℤ} {b i n a k p : ℕ}

def Period (d : ℕ → ℤ) (i n k : ℕ) : Prop :=
  ∀ t, t+k < n → d (i+t) = d (i+(t+k))

namespace Period

theorem sub (ha : Period d i n a) (hk : Period d i n k)
    (hak : a ≤ k) (hn : a+k ≤ n) : Period d i n (k-a) := by
  intro t ht
  by_cases h : t+k < n
  · rw [hk t h, ha (t+(k-a)) (by omega), show t+(k-a)+a = t+k by omega]
  · have he := ha (t-a) (by omega)
    rw [Nat.sub_add_cancel (by omega : a ≤ t)] at he
    rw [← he, hk (t-a) (by omega), show t-a+k = t+(k-a) by omega]

theorem dvd (ha : Period d i n a) (hpos : 0 < a)
    (hmin : ∀ l, 0 < l → Period d i n l → a ≤ l)
    (hk : Period d i n k) (hn : a+k ≤ n) : a ∣ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k.eq_zero_or_pos with rfl|hp
    · exact dvd_zero _
    have hl := hmin k hp hk
    have hu := ih (k-a) (by omega) (ha.sub hk hl hn) (by omega)
    simpa [Nat.sub_add_cancel hl] using dvd_add hu (dvd_refl a)

theorem power (ha : Period d i n a) (hk : k*a ≤ n) :
    word d i (k*a) = (word d i a)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm, word_add, pow_succ']
    rw [Nat.succ_mul] at hk
    have he : block d (k*a) (i+a) = block d (k*a) i := by
      funext t
      change d (i+a+t.val) = d (i+t.val)
      rw [show i+a+t.val = i+(t.val+a) by omega]
      exact (ha _ (by omega)).symm
    rw [word_eq he, ih (by omega)]

end Period

/-- A trace period made out of the word at a specified position. -/
structure Run (d : ℕ → ℤ) (i p : ℕ) where
  period : TracePeriod
  length : ℕ
  lower : p ≤ length
  upper : length ≤ 4*p
  full : period.B ^ period.m = word d i length

private theorem makeRun (hd : Alphabet d b) (hi : ℕ) (hp : 2 ≤ p)
    {m : ℕ} (hm : 0 < m) (ha : 0 < a) (hl : p ≤ m*a) (hu : m*a ≤ 4*p)
    (hpow : ∀ l ≤ m, word d hi (l*a) = (word d hi a)^l) :
    ∃ R : Run d hi p, R.period.B = word d hi a ∧ R.period.m = m := by
  refine ⟨⟨⟨word d hi a, m, hm, unit_det .., ?_⟩, m*a, hl, hu,
    (hpow m le_rfl).symm⟩, rfl, rfl⟩
  intro l h
  rw [← hpow m le_rfl, ← hpow l h]
  rcases l.eq_zero_or_pos with rfl|hpos
  · rw [zero_mul, word_zero, show (1 : Mat ℤ).trace = 2 by simp,
      abs_of_pos (by decide : (0 : ℤ) < 2)]
    refine le_trans ?_ ((hd.lower hi _).trans (hd.le_trace ..))
    exact le_self_pow₀ (by decide) (by omega)
  rw [abs_of_nonneg ((hd.nonneg ..).trans (hd.le_trace ..))]
  exact hd.trace_mono hi (Nat.mul_pos hpos ha) (Nat.mul_le_mul_right _ h)

theorem exists_run (hd : Alphabet d b) (i : ℕ) (hp : 2 ≤ p) :
    ∃ R : Run d i p, ∀ k < p, Period d i (4*p) k →
      ∃ h, 2*h ≤ R.period.m ∧ word d i k = R.period.B ^ h := by
  classical
  by_cases he : ∃ a, 0 < a ∧ a ≤ p ∧ Period d i (4*p) a
  · let a := Nat.find he
    obtain ⟨ha, ha', hper⟩ : 0 < a ∧ a ≤ p ∧ Period d i (4*p) a := Nat.find_spec he
    let m := 2 * (p/a + 1)
    have h₁ := Nat.div_add_mod p a
    have h₂ := Nat.mod_lt p ha
    have h₃ : m*a = 2 * (a*(p/a)+a) := by unfold m; ring
    have hu : m*a ≤ 4*p := by omega
    obtain ⟨R, hR, hR'⟩ := makeRun hd i hp (by unfold m; positivity : 0 < m) ha
      (by omega) hu (fun l hl => hper.power ((Nat.mul_le_mul_right _ hl).trans hu))
    refine ⟨R, ?_⟩
    intro k hk hk'
    have hmin (l : ℕ) (hl : 0 < l) (hl' : Period d i (4*p) l) : a ≤ l := by
      by_cases h : l ≤ p
      · exact Nat.find_min' he ⟨hl, h, hl'⟩
      omega
    obtain ⟨t, rfl⟩ := hper.dvd ha hmin hk' (by omega)
    rw [hR, hR', Nat.mul_comm a t]
    refine ⟨t, ?_, hper.power (by rw [Nat.mul_comm]; omega)⟩
    apply le_of_mul_le_mul_right _ ha
    rw [Nat.mul_assoc, Nat.mul_comm t a]
    omega
  · obtain ⟨R, hR, hR'⟩ := makeRun hd i hp (by decide : 0 < 1) (by omega : 0 < p)
      (by omega) (by omega) (by
        intro l hl
        rcases (by omega : l = 0 ∨ l = 1) with rfl|rfl <;> simp)
    refine ⟨R, ?_⟩
    intro k hk hk'
    have h : k = 0 := by
      by_contra! h
      exact he ⟨k, Nat.pos_of_ne_zero h, hk.le, hk'⟩
    exact ⟨0, by omega, by simp [h]⟩

end TruthMines.ContinuedFractions
