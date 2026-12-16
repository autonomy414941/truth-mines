import TruthMines.ZarembaFourPowers.PairEngine
import TruthMines.ZarembaHyperbinaryRadical.HyperbinaryFamilies

set_option autoImplicit false

/-!
# Two-Parameter Dyadic Cone Shell Engine at Hensley's Bound `4`

This module proves the general two-parameter backward-invariant cone induction
(`coneHalfPair4_of_shell`) for `2^a · p^b` (`p ∈ {3, 5}`): once `HalfPair4 (2 ^ a * p ^ b)` holds
on the finite shell

`2 ≤ a`, `b ≤ 2 * a + 4`, `20 ≤ a + b < 42`,

the four universal quadratic transitions `μ ∈ {2, 4, p, p / 2}` propagate `HalfPair4 (2 ^ a * p ^ b)`
to **every** lattice point `(a, b)` in the infinite cone `2 ≤ a`, `b ≤ 2 * a + 4`, `20 ≤ a + b`,
together with pure power-of-`2` and power-of-`3` boundary lemmas (`zarembaBounded_two_pow_four`,
`zarembaBounded_three_pow_four`) and one-step derivation helpers for shell assembly.
-/

namespace TruthMines.ZarembaFourPowers

open TruthMines.ZarembaHyperbinaryRadical

private theorem sq_two_pow_mul_pow (p a b : ℕ) :
    (2 ^ a * p ^ b) ^ 2 = 2 ^ (2 * a) * p ^ (2 * b) := by
  have h1 : (2 ^ a * p ^ b) ^ 2 = (2 ^ a) ^ 2 * (p ^ b) ^ 2 := by ring
  rw [h1, ← pow_mul, ← pow_mul, mul_comm a 2, mul_comm b 2]

/-- `μ = 2` cone step: `(a', b') ↦ (2 a' + 1, 2 b')`. -/
theorem HalfPair4.cone_mul_two {p a' b' a b : ℕ}
    (h : HalfPair4 (2 ^ a' * p ^ b'))
    (ha : 2 * a' + 1 = a) (hb : 2 * b' = b) :
    HalfPair4 (2 ^ a * p ^ b) := by
  subst ha; subst hb
  have h1 := h.mul_int 2 (by decide) (by decide)
  have heq : 2 * (2 ^ a' * p ^ b') ^ 2 = 2 ^ (2 * a' + 1) * p ^ (2 * b') := by
    rw [sq_two_pow_mul_pow, pow_add, pow_one]; ring
  rwa [heq] at h1

/-- `μ = 4` cone step: `(a', b') ↦ (2 a' + 2, 2 b')`. -/
theorem HalfPair4.cone_mul_four {p a' b' a b : ℕ}
    (h : HalfPair4 (2 ^ a' * p ^ b'))
    (ha : 2 * a' + 2 = a) (hb : 2 * b' = b) :
    HalfPair4 (2 ^ a * p ^ b) := by
  subst ha; subst hb
  have h1 := h.mul_int 4 (by decide) (by decide)
  have heq : 4 * (2 ^ a' * p ^ b') ^ 2 = 2 ^ (2 * a' + 2) * p ^ (2 * b') := by
    rw [sq_two_pow_mul_pow, pow_add]; ring
  rwa [heq] at h1

/-- `μ = p` (`p ∈ {3, 5}`) cone step: `(a', b') ↦ (2 a', 2 b' + 1)`. -/
theorem HalfPair4.cone_mul_p {p a' b' a b : ℕ}
    (hp2 : 2 ≤ p) (hp5 : p ≤ 5)
    (h : HalfPair4 (2 ^ a' * p ^ b'))
    (ha : 2 * a' = a) (hb : 2 * b' + 1 = b) :
    HalfPair4 (2 ^ a * p ^ b) := by
  subst ha; subst hb
  have h1 := h.mul_int p hp2 hp5
  have heq : p * (2 ^ a' * p ^ b') ^ 2 = 2 ^ (2 * a') * p ^ (2 * b' + 1) := by
    rw [sq_two_pow_mul_pow, pow_add, pow_one]; ring
  rwa [heq] at h1

/-- `μ = p / 2` (`p = 2 m - 1 ∈ {3, 5, 7, 9}`, `2 ≤ m ≤ 5`) cone step:
`(a', b') ↦ (2 a' - 1, 2 b' + 1)` (`a' ≥ 1`). -/
theorem HalfPair4.cone_mul_half_p {p m a' b' a b : ℕ}
    (hm2 : 2 ≤ m) (hm5 : m ≤ 5) (hpm : 2 * m - 1 = p) (ha' : 1 ≤ a')
    (h : HalfPair4 (2 ^ a' * p ^ b'))
    (ha : 2 * a' - 1 = a) (hb : 2 * b' + 1 = b) :
    HalfPair4 (2 ^ a * p ^ b) := by
  subst ha; subst hb
  obtain ⟨k, rfl⟩ : ∃ k, a' = k + 1 := ⟨a' - 1, by omega⟩
  have hk : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hk]
  refine h.mul_half m hm2 hm5 ?_
  rw [hpm, sq_two_pow_mul_pow, show 2 * (k + 1) = (2 * k + 1) + 1 from by omega]
  simp only [pow_add, pow_one]
  ring

/-- `μ = 9 / 2` (`p = 3`, `m = 5`) cone step: `(a', b') ↦ (2 a' - 1, 2 b' + 2)` (`a' ≥ 1`). -/
theorem HalfPair4.cone_mul_nine_halves {a' b' a b : ℕ}
    (ha' : 1 ≤ a')
    (h : HalfPair4 (2 ^ a' * 3 ^ b'))
    (ha : 2 * a' - 1 = a) (hb : 2 * b' + 2 = b) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  subst ha; subst hb
  obtain ⟨k, rfl⟩ : ∃ k, a' = k + 1 := ⟨a' - 1, by omega⟩
  have hk : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hk]
  refine h.mul_half 5 (by decide) (by decide) ?_
  rw [sq_two_pow_mul_pow, show 2 * (k + 1) = (2 * k + 1) + 1 from by omega]
  simp only [pow_add, pow_one]
  ring

/-- **Two-Parameter Cone Dyadic Shell Induction**: if `HalfPair4 (2 ^ a * p ^ b)` (`p ∈ {3, 5}`)
holds on the finite shell `2 ≤ a`, `b ≤ 2 * a + 4`, `20 ≤ a + b < 42`, then it holds for every
`(a, b)` satisfying `2 ≤ a`, `b ≤ 2 * a + 4`, and `20 ≤ a + b`. -/
theorem coneHalfPair4_of_shell {p m : ℕ}
    (hp2 : 2 ≤ p) (hp5 : p ≤ 5) (hm2 : 2 ≤ m) (hm5 : m ≤ 5) (hpm : 2 * m - 1 = p)
    (hshell : ∀ a b : ℕ, 2 ≤ a → b ≤ 2 * a + 4 → 20 ≤ a + b → a + b < 42 →
      HalfPair4 (2 ^ a * p ^ b)) :
    ∀ a b : ℕ, 2 ≤ a → b ≤ 2 * a + 4 → 20 ≤ a + b → HalfPair4 (2 ^ a * p ^ b) := by
  suffices hsum : ∀ s : ℕ, 20 ≤ s →
      ∀ a b : ℕ, a + b = s → 2 ≤ a → b ≤ 2 * a + 4 → HalfPair4 (2 ^ a * p ^ b) by
    intro a b ha hb hs
    exact hsum (a + b) hs a b rfl ha hb
  intro s
  induction s using Nat.strongRecOn with
  | ind n ih =>
    intro hn20 a b hab ha2 hcone
    by_cases hlt : n < 42
    · exact hshell a b ha2 hcone (by omega) (by omega)
    · -- Since `a + b ≥ 42` and `b ≤ 2 * a + 4`, we automatically have `3 * a + 4 ≥ 42`, so `a ≥ 13`.
      have ha13 : 13 ≤ a := by omega
      by_cases hb_even : b % 2 = 0
      · by_cases ha_even : a % 2 = 0
        · -- `b = 2 b'`, `a = 2 a' + 2` (`μ = 4`)
          set a' : ℕ := (a - 2) / 2
          set b' : ℕ := b / 2
          have hprev : HalfPair4 (2 ^ a' * p ^ b') :=
            ih (a' + b') (by omega) (by omega) a' b' rfl (by omega) (by omega)
          exact hprev.cone_mul_four (by omega) (by omega)
        · -- `b = 2 b'`, `a = 2 a' + 1` (`μ = 2`)
          set a' : ℕ := (a - 1) / 2
          set b' : ℕ := b / 2
          have hprev : HalfPair4 (2 ^ a' * p ^ b') :=
            ih (a' + b') (by omega) (by omega) a' b' rfl (by omega) (by omega)
          exact hprev.cone_mul_two (by omega) (by omega)
      · by_cases ha_even : a % 2 = 0
        · -- `b = 2 b' + 1`, `a = 2 a'` (`μ = p`)
          set a' : ℕ := a / 2
          set b' : ℕ := (b - 1) / 2
          have hprev : HalfPair4 (2 ^ a' * p ^ b') :=
            ih (a' + b') (by omega) (by omega) a' b' rfl (by omega) (by omega)
          exact hprev.cone_mul_p hp2 hp5 (by omega) (by omega)
        · -- `b = 2 b' + 1`, `a = 2 a' - 1` (`μ = p / 2`)
          set a' : ℕ := (a + 1) / 2
          set b' : ℕ := (b - 1) / 2
          have hprev : HalfPair4 (2 ^ a' * p ^ b') :=
            ih (a' + b') (by omega) (by omega) a' b' rfl (by omega) (by omega)
          exact hprev.cone_mul_half_p hm2 hm5 hpm (by omega) (by omega) (by omega)

private theorem hyperbinaryAvoids_zero_right : ∀ a : ℕ, HyperbinaryAvoids a 0 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact HyperbinaryAvoids.zero
    | succ m =>
      by_cases hpar : (m + 1) % 2 = 0
      · set k : ℕ := (m + 1) / 2 - 1
        have heq : m + 1 = 2 * k + 2 := by omega
        rw [heq]
        exact HyperbinaryAvoids.bit_zero_d2 (ih k (by omega))
      · set k : ℕ := (m + 1) / 2
        have heq : m + 1 = 2 * k + 1 := by omega
        rw [heq]
        exact HyperbinaryAvoids.bit_zero_d1 (ih k (by omega))

private theorem hyperbinaryAvoids_zero_left : ∀ b : ℕ, HyperbinaryAvoids 0 b := by
  intro b
  induction b using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact HyperbinaryAvoids.zero
    | succ m =>
      by_cases hpar : (m + 1) % 2 = 0
      · set k : ℕ := (m + 1) / 2
        have heq : m + 1 = 2 * k := by omega
        have hk : k ≠ 0 := by omega
        rw [heq]
        simpa using HyperbinaryAvoids.bit_zero_d0 (a := 0) (b := k) (Or.inr hk) (ih k (by omega))
      · set k : ℕ := (m + 1) / 2
        have heq : m + 1 = 2 * k + 1 := by omega
        rw [heq]
        simpa using HyperbinaryAvoids.bit_one (a := 0) (b := k) (ih k (by omega))

/-- Every power `2 ^ a` (`a ≥ 1`) satisfies `ZarembaBounded (2 ^ a) 4` (via Niederreiter's bound `3`). -/
theorem zarembaBounded_two_pow_four {a : ℕ} (ha : 1 ≤ a) : ZarembaBounded (2 ^ a) 4 := by
  have h3 : ZarembaBounded (2 ^ a * 3 ^ 0) 3 :=
    zarembaBounded_two_pow_mul_three_pow_three (Or.inl (by omega)) (hyperbinaryAvoids_zero_right a)
  simpa using h3.mono (by decide : 3 ≤ 4)

/-- Every power `3 ^ b` (`b ≥ 1`) satisfies `ZarembaBounded (3 ^ b) 4` (via Niederreiter's bound `3`). -/
theorem zarembaBounded_three_pow_four {b : ℕ} (hb : 1 ≤ b) : ZarembaBounded (3 ^ b) 4 := by
  have h3 : ZarembaBounded (2 ^ 0 * 3 ^ b) 3 :=
    zarembaBounded_two_pow_mul_three_pow_three (Or.inr (by omega)) (hyperbinaryAvoids_zero_left b)
  simpa using h3.mono (by decide : 3 ≤ 4)

/-- Every power `5 ^ c` (`c ≥ 1`) satisfies `ZarembaBounded (5 ^ c) 4` (Niederreiter's bound `4`). -/
theorem zarembaBounded_five_pow_four {c : ℕ} (hc : 1 ≤ c) : ZarembaBounded (5 ^ c) 4 := by
  have h4 : ZarembaBounded (2 ^ 0 * 5 ^ c) 4 :=
    zarembaBounded_two_pow_mul_five_pow_four (Or.inr (by omega)) (hyperbinaryAvoids_zero_left c)
  simpa using h4

end TruthMines.ZarembaFourPowers
