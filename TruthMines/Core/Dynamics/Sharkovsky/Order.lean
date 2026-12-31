/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith

/-!
# The Sharkovsky Total Order on Positive Integers

This module defines the canonical Sharkovsky total ordering on `ℕ+`:
```
3 ≼ 5 ≼ 7 ≼ 9 ≼ ⋯ ≼ 2·3 ≼ 2·5 ≼ ⋯ ≼ 2^k·(2m+1) ≼ ⋯ ≼ 2^3 ≼ 2^2 ≼ 2 ≼ 1
```
in which `m ≼ n` means that existence of a periodic orbit of minimal period `m` for a
continuous real map forces existence of a periodic orbit of minimal period `n`.

Every positive integer `n : ℕ+` decomposes uniquely as `n = 2^a * p` with `a = (n : ℕ).factorization 2`
(equivalently `padicValNat 2 n`) and odd part `p = ordCompl[2] (n : ℕ)`.

## Main definitions and results

* `sharkovskyLE` / `sharkovskyLT`: the Sharkovsky non-strict and strict order relations on `ℕ+`.
* `sharkovskyLE_refl`, `sharkovskyLE_trans`, `sharkovskyLE_antisymm`, `sharkovskyLE_total`:
  linear order axioms on `ℕ+`.
* `SharkovskyOrder`: wrapper around `ℕ+` carrying `LinearOrder`, `OrderBot` (`⊥ = 3`),
  and `OrderTop` (`⊤ = 1`).
* `sharkovskyLE_iff_padicValNat`: explicit characterization in terms of `padicValNat 2` and
  `ordCompl[2]`.
* Structural comparison lemmas (`three_sharkovskyLE`, `sharkovskyLE_one`, `sharkovskyLE_two`,
  `sharkovskyLE_pow_two_iff`, `sharkovskyLE_of_odd_le`, `sharkovskyLE_even_of_odd`).

## References

* O. M. Sharkovsky, *Coexistence of cycles of a continuous map of the line into itself*,
  Ukrainian Math. J. 16 (1964), 61–71.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press (1995), §15.3, Theorem 15.3.1.
* K. Burns and B. Hasselblatt, *The Sharkovsky theorem: a natural direct proof*,
  Amer. Math. Monthly 118 (2011), 229–244.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Dynamics.Sharkovsky

section FactorizationHelpers

/-- Every positive integer `n` equals `2 ^ (n.factorization 2) * ordCompl[2] n`. -/
private theorem two_pow_factorization_mul_ordCompl (n : ℕ+) :
    2 ^ ((n : ℕ).factorization 2) * ordCompl[2] (n : ℕ) = (n : ℕ) :=
  Nat.ordProj_mul_ordCompl_eq_self (n : ℕ) 2

/-- The odd part `ordCompl[2] n` of a positive integer `n` is odd. -/
theorem odd_ordCompl_two (n : ℕ+) : Odd (ordCompl[2] (n : ℕ)) := by
  rw [Nat.odd_iff]
  have hndvd : ¬ (2 ∣ ordCompl[2] (n : ℕ)) :=
    Nat.not_dvd_ordCompl Nat.prime_two n.ne_zero
  omega

/-- The odd part `ordCompl[2] n` of a positive integer `n` is positive. -/
theorem ordCompl_two_pos (n : ℕ+) : 0 < ordCompl[2] (n : ℕ) := by
  have ⟨k, hk⟩ := odd_ordCompl_two n
  omega

/-- If the odd part of `n : ℕ+` is not `1`, then it is at least `3`. -/
theorem three_le_ordCompl_two_of_ne_one {n : ℕ+} (h : ordCompl[2] (n : ℕ) ≠ 1) :
    3 ≤ ordCompl[2] (n : ℕ) := by
  have ⟨k, hk⟩ := odd_ordCompl_two n
  omega

/-- `ordCompl[2] n = 1` if and only if `n` is a power of `2`. -/
theorem ordCompl_two_eq_one_iff (n : ℕ+) :
    ordCompl[2] (n : ℕ) = 1 ↔ (n : ℕ) = 2 ^ ((n : ℕ).factorization 2) := by
  constructor
  · intro h
    have hmul := two_pow_factorization_mul_ordCompl n
    rw [h, mul_one] at hmul
    exact hmul.symm
  · intro h
    have hmul := two_pow_factorization_mul_ordCompl n
    have hpos : 0 < 2 ^ ((n : ℕ).factorization 2) := by positivity
    nlinarith

/-- Two positive integers with equal 2-adic valuation and odd part are equal. -/
theorem eq_of_factorization_two_eq_of_ordCompl_eq {m n : ℕ+}
    (hv : (m : ℕ).factorization 2 = (n : ℕ).factorization 2)
    (ho : ordCompl[2] (m : ℕ) = ordCompl[2] (n : ℕ)) : m = n := by
  apply PNat.eq
  have hm := two_pow_factorization_mul_ordCompl m
  have hn := two_pow_factorization_mul_ordCompl n
  rw [← hm, ← hn, ho, hv]

/-- The 2-adic valuation `(n : ℕ).factorization 2` agrees with `padicValNat 2 (n : ℕ)`. -/
private theorem factorization_two_eq_padicValNat (n : ℕ+) :
    (n : ℕ).factorization 2 = padicValNat 2 (n : ℕ) :=
  Nat.factorization_def (n : ℕ) Nat.prime_two

/-- If `n` is odd, its 2-adic valuation is `0` and its odd part is `n`. -/
theorem factorization_two_of_odd {n : ℕ} (h : Odd n) : n.factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by rcases h with ⟨k, hk⟩; omega)

/-- If `n` is odd, `ordCompl[2] n = n`. -/
theorem ordCompl_two_of_odd {n : ℕ} (h : Odd n) : ordCompl[2] n = n := by
  have hv := factorization_two_of_odd h
  change n / 2 ^ (n.factorization 2) = n
  rw [hv, pow_zero, Nat.div_one]

end FactorizationHelpers

/-- The canonical Sharkovsky non-strict order on `ℕ+`:
`3 ≼ 5 ≼ 7 ≼ ⋯ ≼ 2·3 ≼ 2·5 ≼ ⋯ ≼ 2^k·(2m+1) ≼ ⋯ ≼ 2^3 ≼ 2^2 ≼ 2 ≼ 1`.

Writing `m = 2^a * p` and `n = 2^b * q` with `p, q` odd (`a = (m : ℕ).factorization 2`,
`p = ordCompl[2] (m : ℕ)`), `sharkovskyLE m n` holds iff:
- `p = 1` and `q = 1` and `b ≤ a` (powers of `2` in decreasing order); or
- `p ≠ 1` and `q = 1` (every non-power of `2` precedes every power of `2`); or
- `p ≠ 1` and `q ≠ 1` and `(a < b ∨ (a = b ∧ p ≤ q))`. -/
def sharkovskyLE (m n : ℕ+) : Prop :=
  (ordCompl[2] (m : ℕ) = 1 ∧ ordCompl[2] (n : ℕ) = 1 ∧
    (n : ℕ).factorization 2 ≤ (m : ℕ).factorization 2) ∨
  (ordCompl[2] (m : ℕ) ≠ 1 ∧ ordCompl[2] (n : ℕ) = 1) ∨
  (ordCompl[2] (m : ℕ) ≠ 1 ∧ ordCompl[2] (n : ℕ) ≠ 1 ∧
    ((m : ℕ).factorization 2 < (n : ℕ).factorization 2 ∨
      ((m : ℕ).factorization 2 = (n : ℕ).factorization 2 ∧
        ordCompl[2] (m : ℕ) ≤ ordCompl[2] (n : ℕ))))

/-- The canonical Sharkovsky strict order on `ℕ+`. -/
def sharkovskyLT (m n : ℕ+) : Prop :=
  sharkovskyLE m n ∧ ¬ sharkovskyLE n m

/-- Explicit characterization of `sharkovskyLE` using `padicValNat 2` and `ordCompl[2]`. -/
theorem sharkovskyLE_iff_padicValNat (m n : ℕ+) :
    sharkovskyLE m n ↔
      (ordCompl[2] (m : ℕ) = 1 ∧ ordCompl[2] (n : ℕ) = 1 ∧
        padicValNat 2 (n : ℕ) ≤ padicValNat 2 (m : ℕ)) ∨
      (ordCompl[2] (m : ℕ) ≠ 1 ∧ ordCompl[2] (n : ℕ) = 1) ∨
      (ordCompl[2] (m : ℕ) ≠ 1 ∧ ordCompl[2] (n : ℕ) ≠ 1 ∧
        (padicValNat 2 (m : ℕ) < padicValNat 2 (n : ℕ) ∨
          (padicValNat 2 (m : ℕ) = padicValNat 2 (n : ℕ) ∧
            ordCompl[2] (m : ℕ) ≤ ordCompl[2] (n : ℕ)))) := by
  unfold sharkovskyLE
  simp only [factorization_two_eq_padicValNat]

theorem sharkovskyLE_refl (n : ℕ+) : sharkovskyLE n n := by
  unfold sharkovskyLE
  by_cases h : ordCompl[2] (n : ℕ) = 1
  · exact Or.inl ⟨h, h, le_rfl⟩
  · exact Or.inr (Or.inr ⟨h, h, Or.inr ⟨rfl, le_rfl⟩⟩)

theorem sharkovskyLE_trans {l m n : ℕ+}
    (h1 : sharkovskyLE l m) (h2 : sharkovskyLE m n) : sharkovskyLE l n := by
  unfold sharkovskyLE at h1 h2 ⊢
  rcases h1 with ⟨hl1, hm1, hlm⟩ | ⟨hl1, hm1⟩ | ⟨hl1, hm1, hlm⟩ <;>
    rcases h2 with ⟨hm1', hn1, hmn⟩ | ⟨hm1', hn1⟩ | ⟨hm1', hn1, hmn⟩
  · exact Or.inl ⟨hl1, hn1, hmn.trans hlm⟩
  · exact absurd hm1 hm1'
  · exact absurd hm1 hm1'
  · exact Or.inr (Or.inl ⟨hl1, hn1⟩)
  · exact absurd hm1 hm1'
  · exact absurd hm1 hm1'
  · exact absurd hm1' hm1
  · exact Or.inr (Or.inl ⟨hl1, hn1⟩)
  · refine Or.inr (Or.inr ⟨hl1, hn1, ?_⟩)
    rcases hlm with hlt | ⟨heq, hle⟩ <;> rcases hmn with hlt' | ⟨heq', hle'⟩
    · exact Or.inl (hlt.trans hlt')
    · exact Or.inl (heq' ▸ hlt)
    · exact Or.inl (heq ▸ hlt')
    · exact Or.inr ⟨heq.trans heq', hle.trans hle'⟩

theorem sharkovskyLE_antisymm {m n : ℕ+}
    (h1 : sharkovskyLE m n) (h2 : sharkovskyLE n m) : m = n := by
  unfold sharkovskyLE at h1 h2
  apply eq_of_factorization_two_eq_of_ordCompl_eq
  · rcases h1 with ⟨hm1, hn1, hnm⟩ | ⟨hm1, hn1⟩ | ⟨hm1, hn1, hmn⟩ <;>
      rcases h2 with ⟨hn1', hm1', hmn'⟩ | ⟨hn1', hm1'⟩ | ⟨hn1', hm1', hnm'⟩ <;>
      omega
  · rcases h1 with ⟨hm1, hn1, hnm⟩ | ⟨hm1, hn1⟩ | ⟨hm1, hn1, hmn⟩ <;>
      rcases h2 with ⟨hn1', hm1', hmn'⟩ | ⟨hn1', hm1'⟩ | ⟨hn1', hm1', hnm'⟩ <;>
      omega

theorem sharkovskyLE_total (m n : ℕ+) : sharkovskyLE m n ∨ sharkovskyLE n m := by
  unfold sharkovskyLE
  by_cases hm : ordCompl[2] (m : ℕ) = 1 <;> by_cases hn : ordCompl[2] (n : ℕ) = 1
  · rcases le_total ((n : ℕ).factorization 2) ((m : ℕ).factorization 2) with h | h
    · exact Or.inl (Or.inl ⟨hm, hn, h⟩)
    · exact Or.inr (Or.inl ⟨hn, hm, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hn, hm⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨hm, hn⟩))
  · rcases lt_trichotomy ((m : ℕ).factorization 2) ((n : ℕ).factorization 2) with h | h | h
    · exact Or.inl (Or.inr (Or.inr ⟨hm, hn, Or.inl h⟩))
    · rcases le_total (ordCompl[2] (m : ℕ)) (ordCompl[2] (n : ℕ)) with ho | ho
      · exact Or.inl (Or.inr (Or.inr ⟨hm, hn, Or.inr ⟨h, ho⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hn, hm, Or.inr ⟨h.symm, ho⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hn, hm, Or.inl h⟩))

theorem sharkovskyLT_iff_le_and_ne {m n : ℕ+} :
    sharkovskyLT m n ↔ sharkovskyLE m n ∧ m ≠ n := by
  constructor
  · rintro ⟨hle, hnle⟩
    exact ⟨hle, fun h => hnle (h ▸ sharkovskyLE_refl m)⟩
  · rintro ⟨hle, hne⟩
    exact ⟨hle, fun hge => hne (sharkovskyLE_antisymm hle hge)⟩

/-- `3` is the least element of the Sharkovsky order on `ℕ+`. -/
theorem three_sharkovskyLE (n : ℕ+) : sharkovskyLE ⟨3, by omega⟩ n := by
  unfold sharkovskyLE
  have h3v : (3 : ℕ).factorization 2 = 0 := factorization_two_of_odd ⟨1, rfl⟩
  have h3o : ordCompl[2] (3 : ℕ) = 3 := ordCompl_two_of_odd ⟨1, rfl⟩
  change (ordCompl[2] (3 : ℕ) = 1 ∧ _) ∨ (ordCompl[2] (3 : ℕ) ≠ 1 ∧ _) ∨
    (ordCompl[2] (3 : ℕ) ≠ 1 ∧ _ ∧ ((3 : ℕ).factorization 2 < _ ∨
      ((3 : ℕ).factorization 2 = _ ∧ ordCompl[2] (3 : ℕ) ≤ _)))
  rw [h3o, h3v]
  by_cases hq : ordCompl[2] (n : ℕ) = 1
  · exact Or.inr (Or.inl ⟨by omega, hq⟩)
  · refine Or.inr (Or.inr ⟨by omega, hq, ?_⟩)
    rcases Nat.eq_zero_or_pos ((n : ℕ).factorization 2) with hv | hv
    · exact Or.inr ⟨hv.symm, three_le_ordCompl_two_of_ne_one hq⟩
    · exact Or.inl hv

/-- `1` is the greatest element of the Sharkovsky order on `ℕ+`. -/
theorem sharkovskyLE_one (n : ℕ+) : sharkovskyLE n 1 := by
  unfold sharkovskyLE
  have h1v : ((1 : ℕ+) : ℕ).factorization 2 = 0 := by simp
  have h1o : ordCompl[2] ((1 : ℕ+) : ℕ) = 1 := by simp
  rw [h1o, h1v]
  by_cases hp : ordCompl[2] (n : ℕ) = 1
  · exact Or.inl ⟨hp, rfl, Nat.zero_le _⟩
  · exact Or.inr (Or.inl ⟨hp, rfl⟩)

/-- Every `n ≥ 2` precedes `2` in the Sharkovsky order. -/
theorem sharkovskyLE_two {n : ℕ+} (hn : 2 ≤ (n : ℕ)) : sharkovskyLE n ⟨2, by omega⟩ := by
  unfold sharkovskyLE
  have h2v : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
  have h2o : ordCompl[2] (2 : ℕ) = 1 := by
    simpa using (Nat.ordCompl_self_pow (k := 1) Nat.prime_two)
  change (_ ∧ ordCompl[2] (2 : ℕ) = 1 ∧ (2 : ℕ).factorization 2 ≤ _) ∨
    (_ ∧ ordCompl[2] (2 : ℕ) = 1) ∨ _
  rw [h2o, h2v]
  by_cases hp : ordCompl[2] (n : ℕ) = 1
  · refine Or.inl ⟨hp, rfl, ?_⟩
    have hpow := (ordCompl_two_eq_one_iff n).mp hp
    by_contra hlt
    have hv0 : (n : ℕ).factorization 2 = 0 := by omega
    rw [hv0, pow_zero] at hpow
    omega
  · exact Or.inr (Or.inl ⟨hp, rfl⟩)

/-- Powers of `2` are ordered in reverse: `2^a ≼ 2^b ↔ b ≤ a`. -/
theorem sharkovskyLE_pow_two_iff (a b : ℕ) :
    sharkovskyLE ⟨2 ^ a, by positivity⟩ ⟨2 ^ b, by positivity⟩ ↔ b ≤ a := by
  unfold sharkovskyLE
  have hav : (2 ^ a).factorization 2 = a := by
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have hbv : (2 ^ b).factorization 2 = b := by
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have hao : ordCompl[2] (2 ^ a) = 1 := Nat.ordCompl_self_pow Nat.prime_two
  have hbo : ordCompl[2] (2 ^ b) = 1 := Nat.ordCompl_self_pow Nat.prime_two
  change (ordCompl[2] (2 ^ a) = 1 ∧ ordCompl[2] (2 ^ b) = 1 ∧
      (2 ^ b).factorization 2 ≤ (2 ^ a).factorization 2) ∨
    (ordCompl[2] (2 ^ a) ≠ 1 ∧ ordCompl[2] (2 ^ b) = 1) ∨
    (ordCompl[2] (2 ^ a) ≠ 1 ∧ ordCompl[2] (2 ^ b) ≠ 1 ∧ _) ↔ b ≤ a
  rw [hao, hbo, hav, hbv]
  simp

/-- Among odd integers `≥ 3`, the Sharkovsky order agrees with the usual order `≤`. -/
theorem sharkovskyLE_of_odd_le {m n : ℕ+}
    (hm_odd : Odd (m : ℕ)) (hn_odd : Odd (n : ℕ)) (hm3 : 3 ≤ (m : ℕ)) (hmn : m ≤ n) :
    sharkovskyLE m n := by
  unfold sharkovskyLE
  have hmv : (m : ℕ).factorization 2 = 0 := factorization_two_of_odd hm_odd
  have hnv : (n : ℕ).factorization 2 = 0 := factorization_two_of_odd hn_odd
  have hmo : ordCompl[2] (m : ℕ) = (m : ℕ) := ordCompl_two_of_odd hm_odd
  have hno : ordCompl[2] (n : ℕ) = (n : ℕ) := ordCompl_two_of_odd hn_odd
  rw [hmo, hno, hmv, hnv]
  have hmn' : (m : ℕ) ≤ (n : ℕ) := hmn
  exact Or.inr (Or.inr ⟨by omega, by omega, Or.inr ⟨rfl, hmn'⟩⟩)

/-- Every odd integer `m ≥ 3` precedes every even positive integer `n`. -/
theorem sharkovskyLE_even_of_odd {m n : ℕ+}
    (hm_odd : Odd (m : ℕ)) (hm3 : 3 ≤ (m : ℕ)) (hn_even : Even (n : ℕ)) :
    sharkovskyLE m n := by
  unfold sharkovskyLE
  have hmv : (m : ℕ).factorization 2 = 0 := factorization_two_of_odd hm_odd
  have hmo : ordCompl[2] (m : ℕ) = (m : ℕ) := ordCompl_two_of_odd hm_odd
  have hnv : 0 < (n : ℕ).factorization 2 := by
    apply Nat.Prime.factorization_pos_of_dvd Nat.prime_two n.ne_zero
    rcases hn_even with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  rw [hmo, hmv]
  by_cases hq : ordCompl[2] (n : ℕ) = 1
  · exact Or.inr (Or.inl ⟨by omega, hq⟩)
  · exact Or.inr (Or.inr ⟨by omega, hq, Or.inl hnv⟩)

/-- Wrapper around `ℕ+` carrying the canonical Sharkovsky `LinearOrder`, `OrderBot` (`⊥ = 3`),
and `OrderTop` (`⊤ = 1`). -/
@[ext]
structure SharkovskyOrder where
  /-- The underlying positive integer. -/
  val : ℕ+
  deriving DecidableEq

namespace SharkovskyOrder

/-- Embed a positive integer into `SharkovskyOrder`. -/
abbrev ofPNat (n : ℕ+) : SharkovskyOrder := ⟨n⟩

instance : LE SharkovskyOrder where
  le a b := sharkovskyLE a.val b.val

instance : LT SharkovskyOrder where
  lt a b := sharkovskyLT a.val b.val

theorem le_def (a b : SharkovskyOrder) : a ≤ b ↔ sharkovskyLE a.val b.val := Iff.rfl

theorem lt_def (a b : SharkovskyOrder) : a < b ↔ sharkovskyLT a.val b.val := Iff.rfl

noncomputable instance : LinearOrder SharkovskyOrder where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl a := sharkovskyLE_refl a.val
  le_trans _ _ _ := sharkovskyLE_trans
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm a b h1 h2 := SharkovskyOrder.ext (sharkovskyLE_antisymm h1 h2)
  le_total a b := sharkovskyLE_total a.val b.val
  toDecidableLE := Classical.decRel _

instance : OrderBot SharkovskyOrder where
  bot := ⟨⟨3, by omega⟩⟩
  bot_le a := three_sharkovskyLE a.val

instance : OrderTop SharkovskyOrder where
  top := ⟨1⟩
  le_top a := sharkovskyLE_one a.val

@[simp]
theorem bot_val : (⊥ : SharkovskyOrder).val = ⟨3, by omega⟩ := rfl

@[simp]
theorem top_val : (⊤ : SharkovskyOrder).val = 1 := rfl

end SharkovskyOrder

end TruthMines.Core.Dynamics.Sharkovsky
