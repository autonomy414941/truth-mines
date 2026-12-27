module

public import TruthMines.Results.ZarembaFourPowers.PairEngine
public import TruthMines.Results.ZarembaHyperbinaryRadical.HyperbinaryFamilies


set_option autoImplicit false

/-!
# Two-Parameter and Three-Parameter `5`-Smooth Dyadic Cone Shell Engines at Bound `4`

This module proves the backward-invariant dyadic cone induction theorems at Hensley's bound `4`:

* `coneHalfPair4_of_shell`: two-parameter cone induction for `2^a · p^b` (`p = 2 m - 1`,
  `2 ≤ m ≤ 5`, `2 ≤ p ≤ 5`) closing `2 ≤ a`, `b ≤ 2 * a + 4`, `20 ≤ a + b` from the finite shell
  `20 ≤ a + b < 42`;
* `coneHalfPair4_five_smooth_of_shell`: three-parameter `5`-smooth cone induction for
  `2^a · 3^b · 5^c` closing `2 ≤ a`, `b + c ≤ 2 * a + 4`, `b &&& c = 0`, `20 ≤ a + b + c` from the
  finite shell `20 ≤ a + b + c < 42` via the six universal transitions `{2, 4, 3, 3/2, 5, 5/2}`.
-/

@[expose] public section

namespace TruthMines.Results.ZarembaFourPowers

open TruthMines.Results.ZarembaHyperbinaryRadical

private theorem sq_two_pow_mul_pow (p a b : ℕ) :
    (2 ^ a * p ^ b) ^ 2 = 2 ^ (2 * a) * p ^ (2 * b) := by
  have h1 : (2 ^ a * p ^ b) ^ 2 = (2 ^ a) ^ 2 * (p ^ b) ^ 2 := by ring
  rw [h1, ← pow_mul, ← pow_mul, mul_comm a 2, mul_comm b 2]

private theorem sq_five_smooth (a b c : ℕ) :
    (2 ^ a * 3 ^ b * 5 ^ c) ^ 2 = 2 ^ (2 * a) * 3 ^ (2 * b) * 5 ^ (2 * c) := by
  have h1 : (2 ^ a * 3 ^ b * 5 ^ c) ^ 2 = (2 ^ a) ^ 2 * (3 ^ b) ^ 2 * (5 ^ c) ^ 2 := by ring
  rw [h1, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm a 2, mul_comm b 2, mul_comm c 2]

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

/-- `μ = p` (`2 ≤ p ≤ 5`) cone step: `(a', b') ↦ (2 a', 2 b' + 1)`. -/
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

/-- **Two-Parameter Cone Dyadic Shell Induction**: if `HalfPair4 (2 ^ a * p ^ b)` (`2 ≤ p ≤ 5`,
`p = 2 m - 1`, `2 ≤ m ≤ 5`) holds on the finite shell `2 ≤ a`, `b ≤ 2 * a + 4`, `20 ≤ a + b < 42`,
then it holds for every `(a, b)` satisfying `2 ≤ a`, `b ≤ 2 * a + 4`, and `20 ≤ a + b`. -/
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
    · have ha13 : 13 ≤ a := by omega
      by_cases hb_even : b % 2 = 0
      · by_cases ha_even : a % 2 = 0
        · set a' : ℕ := (a - 2) / 2
          set b' : ℕ := b / 2
          have hprev : HalfPair4 (2 ^ a' * p ^ b') :=
            ih (a' + b') (by omega) (by omega) a' b' rfl (by omega) (by omega)
          exact hprev.cone_mul_four (by omega) (by omega)
        · set a' : ℕ := (a - 1) / 2
          set b' : ℕ := b / 2
          have hprev : HalfPair4 (2 ^ a' * p ^ b') :=
            ih (a' + b') (by omega) (by omega) a' b' rfl (by omega) (by omega)
          exact hprev.cone_mul_two (by omega) (by omega)
      · by_cases ha_even : a % 2 = 0
        · set a' : ℕ := a / 2
          set b' : ℕ := (b - 1) / 2
          have hprev : HalfPair4 (2 ^ a' * p ^ b') :=
            ih (a' + b') (by omega) (by omega) a' b' rfl (by omega) (by omega)
          exact hprev.cone_mul_p hp2 hp5 (by omega) (by omega)
        · set a' : ℕ := (a + 1) / 2
          set b' : ℕ := (b - 1) / 2
          have hprev : HalfPair4 (2 ^ a' * p ^ b') :=
            ih (a' + b') (by omega) (by omega) a' b' rfl (by omega) (by omega)
          exact hprev.cone_mul_half_p hm2 hm5 hpm (by omega) (by omega) (by omega)

/-! ### Three-Parameter `5`-Smooth Cone Transitions (`2^a · 3^b · 5^c`, `b &&& c = 0`) -/

/-- `μ = 2` three-parameter `5`-smooth step: `(a', b', c') ↦ (2 a' + 1, 2 b', 2 c')`. -/
theorem HalfPair4.cone235_mul_two {a' b' c' a b c : ℕ}
    (h : HalfPair4 (2 ^ a' * 3 ^ b' * 5 ^ c'))
    (ha : 2 * a' + 1 = a) (hb : 2 * b' = b) (hc : 2 * c' = c) :
    HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  subst ha; subst hb; subst hc
  have h1 := h.mul_int 2 (by decide) (by decide)
  have heq : 2 * (2 ^ a' * 3 ^ b' * 5 ^ c') ^ 2 = 2 ^ (2 * a' + 1) * 3 ^ (2 * b') * 5 ^ (2 * c') := by
    rw [sq_five_smooth, pow_add, pow_one]; ring
  rwa [heq] at h1

/-- `μ = 4` three-parameter `5`-smooth step: `(a', b', c') ↦ (2 a' + 2, 2 b', 2 c')`. -/
theorem HalfPair4.cone235_mul_four {a' b' c' a b c : ℕ}
    (h : HalfPair4 (2 ^ a' * 3 ^ b' * 5 ^ c'))
    (ha : 2 * a' + 2 = a) (hb : 2 * b' = b) (hc : 2 * c' = c) :
    HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  subst ha; subst hb; subst hc
  have h1 := h.mul_int 4 (by decide) (by decide)
  have heq : 4 * (2 ^ a' * 3 ^ b' * 5 ^ c') ^ 2 = 2 ^ (2 * a' + 2) * 3 ^ (2 * b') * 5 ^ (2 * c') := by
    rw [sq_five_smooth, pow_add]; ring
  rwa [heq] at h1

/-- `μ = 3` three-parameter `5`-smooth step: `(a', b', c') ↦ (2 a', 2 b' + 1, 2 c')`. -/
theorem HalfPair4.cone235_mul_three {a' b' c' a b c : ℕ}
    (h : HalfPair4 (2 ^ a' * 3 ^ b' * 5 ^ c'))
    (ha : 2 * a' = a) (hb : 2 * b' + 1 = b) (hc : 2 * c' = c) :
    HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  subst ha; subst hb; subst hc
  have h1 := h.mul_int 3 (by decide) (by decide)
  have heq : 3 * (2 ^ a' * 3 ^ b' * 5 ^ c') ^ 2 = 2 ^ (2 * a') * 3 ^ (2 * b' + 1) * 5 ^ (2 * c') := by
    rw [sq_five_smooth, pow_add, pow_one]; ring
  rwa [heq] at h1

/-- `μ = 3 / 2` three-parameter `5`-smooth step: `(a', b', c') ↦ (2 a' - 1, 2 b' + 1, 2 c')`. -/
theorem HalfPair4.cone235_mul_half_three {a' b' c' a b c : ℕ}
    (ha' : 1 ≤ a')
    (h : HalfPair4 (2 ^ a' * 3 ^ b' * 5 ^ c'))
    (ha : 2 * a' - 1 = a) (hb : 2 * b' + 1 = b) (hc : 2 * c' = c) :
    HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  subst ha; subst hb; subst hc
  obtain ⟨k, rfl⟩ : ∃ k, a' = k + 1 := ⟨a' - 1, by omega⟩
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 from by omega]
  refine h.mul_half 2 (by decide) (by decide) ?_
  rw [sq_five_smooth, show 2 * (k + 1) = (2 * k + 1) + 1 from by omega]
  simp only [pow_add, pow_one]
  ring

/-- `μ = 9 / 2` three-parameter `5`-smooth step: `(a', b', c') ↦ (2 a' - 1, 2 b' + 2, 2 c')`. -/
theorem HalfPair4.cone235_mul_nine_halves {a' b' c' a b c : ℕ}
    (ha' : 1 ≤ a')
    (h : HalfPair4 (2 ^ a' * 3 ^ b' * 5 ^ c'))
    (ha : 2 * a' - 1 = a) (hb : 2 * b' + 2 = b) (hc : 2 * c' = c) :
    HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  subst ha; subst hb; subst hc
  obtain ⟨k, rfl⟩ : ∃ k, a' = k + 1 := ⟨a' - 1, by omega⟩
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 from by omega]
  refine h.mul_half 5 (by decide) (by decide) ?_
  rw [sq_five_smooth, show 2 * (k + 1) = (2 * k + 1) + 1 from by omega]
  simp only [pow_add, pow_one]
  ring

/-- `μ = 5` three-parameter `5`-smooth step: `(a', b', c') ↦ (2 a', 2 b', 2 c' + 1)`. -/
theorem HalfPair4.cone235_mul_five {a' b' c' a b c : ℕ}
    (h : HalfPair4 (2 ^ a' * 3 ^ b' * 5 ^ c'))
    (ha : 2 * a' = a) (hb : 2 * b' = b) (hc : 2 * c' + 1 = c) :
    HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  subst ha; subst hb; subst hc
  have h1 := h.mul_int 5 (by decide) (by decide)
  have heq : 5 * (2 ^ a' * 3 ^ b' * 5 ^ c') ^ 2 = 2 ^ (2 * a') * 3 ^ (2 * b') * 5 ^ (2 * c' + 1) := by
    rw [sq_five_smooth, pow_add, pow_one]; ring
  rwa [heq] at h1

/-- `μ = 5 / 2` three-parameter `5`-smooth step: `(a', b', c') ↦ (2 a' - 1, 2 b', 2 c' + 1)`. -/
theorem HalfPair4.cone235_mul_half_five {a' b' c' a b c : ℕ}
    (ha' : 1 ≤ a')
    (h : HalfPair4 (2 ^ a' * 3 ^ b' * 5 ^ c'))
    (ha : 2 * a' - 1 = a) (hb : 2 * b' = b) (hc : 2 * c' + 1 = c) :
    HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  subst ha; subst hb; subst hc
  obtain ⟨k, rfl⟩ : ∃ k, a' = k + 1 := ⟨a' - 1, by omega⟩
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 from by omega]
  refine h.mul_half 3 (by decide) (by decide) ?_
  rw [sq_five_smooth, show 2 * (k + 1) = (2 * k + 1) + 1 from by omega]
  simp only [pow_add, pow_one]
  ring

private theorem land_div_two_eq_zero {b c : ℕ} (h : b &&& c = 0) : (b / 2) &&& (c / 2) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun x => x.testBit (i + 1)) h
  rw [Nat.testBit_and, Nat.zero_testBit] at hi ⊢
  have hb : (b / 2).testBit i = b.testBit (i + 1) := by
    rw [show b / 2 = b >>> 1 from (Nat.shiftRight_eq_div_pow b 1).symm, Nat.testBit_shiftRight,
      add_comm]
  have hc : (c / 2).testBit i = c.testBit (i + 1) := by
    rw [show c / 2 = c >>> 1 from (Nat.shiftRight_eq_div_pow c 1).symm, Nat.testBit_shiftRight,
      add_comm]
  rw [hb, hc]
  exact hi

private theorem mod_two_zero_or_zero_of_land_eq_zero {b c : ℕ} (h : b &&& c = 0) :
    b % 2 = 0 ∨ c % 2 = 0 := by
  have h0 := congrArg (fun x => x.testBit 0) h
  simp only [Nat.testBit_zero] at h0
  by_cases hb : b % 2 = 0
  · exact Or.inl hb
  · right
    have hb1 : b % 2 = 1 := by omega
    simp [hb1] at h0
    omega

/-- **Three-Parameter `5`-Smooth Cone Dyadic Shell Induction**: if
`HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c)` holds on the finite shell `2 ≤ a`, `b + c ≤ 2 * a + 4`,
`b &&& c = 0`, `20 ≤ a + b + c < 42`, then it holds for every `(a, b, c)` satisfying `2 ≤ a`,
`b + c ≤ 2 * a + 4`, `b &&& c = 0`, and `20 ≤ a + b + c`. -/
theorem coneHalfPair4_five_smooth_of_shell
    (hshell : ∀ a b c : ℕ, 2 ≤ a → b + c ≤ 2 * a + 4 → b &&& c = 0 →
      20 ≤ a + b + c → a + b + c < 42 → HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c)) :
    ∀ a b c : ℕ, 2 ≤ a → b + c ≤ 2 * a + 4 → b &&& c = 0 → 20 ≤ a + b + c →
      HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  suffices hsum : ∀ s : ℕ, 20 ≤ s →
      ∀ a b c : ℕ, a + b + c = s → 2 ≤ a → b + c ≤ 2 * a + 4 → b &&& c = 0 →
        HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) by
    intro a b c ha hcone hdisj hs
    exact hsum (a + b + c) hs a b c rfl ha hcone hdisj
  intro s
  induction s using Nat.strongRecOn with
  | ind n ih =>
    intro hn20 a b c habc ha2 hcone hdisj
    by_cases hlt : n < 42
    · exact hshell a b c ha2 hcone hdisj (by omega) (by omega)
    · have ha13 : 13 ≤ a := by omega
      have hdiv_disj : (b / 2) &&& (c / 2) = 0 := land_div_two_eq_zero hdisj
      by_cases hb_even : b % 2 = 0
      · by_cases hc_even : c % 2 = 0
        · by_cases ha_even : a % 2 = 0
          · set a' : ℕ := (a - 2) / 2
            have hprev : HalfPair4 (2 ^ a' * 3 ^ (b / 2) * 5 ^ (c / 2)) :=
              ih (a' + b / 2 + c / 2) (by omega) (by omega) a' (b / 2) (c / 2)
                rfl (by omega) (by omega) hdiv_disj
            exact hprev.cone235_mul_four (by omega) (by omega) (by omega)
          · set a' : ℕ := (a - 1) / 2
            have hprev : HalfPair4 (2 ^ a' * 3 ^ (b / 2) * 5 ^ (c / 2)) :=
              ih (a' + b / 2 + c / 2) (by omega) (by omega) a' (b / 2) (c / 2)
                rfl (by omega) (by omega) hdiv_disj
            exact hprev.cone235_mul_two (by omega) (by omega) (by omega)
        · -- `b` even, `c` odd
          by_cases ha_even : a % 2 = 0
          · set a' : ℕ := a / 2
            have hprev : HalfPair4 (2 ^ a' * 3 ^ (b / 2) * 5 ^ (c / 2)) :=
              ih (a' + b / 2 + c / 2) (by omega) (by omega) a' (b / 2) (c / 2)
                rfl (by omega) (by omega) hdiv_disj
            exact hprev.cone235_mul_five (by omega) (by omega) (by omega)
          · set a' : ℕ := (a + 1) / 2
            have hprev : HalfPair4 (2 ^ a' * 3 ^ (b / 2) * 5 ^ (c / 2)) :=
              ih (a' + b / 2 + c / 2) (by omega) (by omega) a' (b / 2) (c / 2)
                rfl (by omega) (by omega) hdiv_disj
            exact hprev.cone235_mul_half_five (by omega) (by omega) (by omega) (by omega)
      · -- `b` odd ⇒ `c` even by `b &&& c = 0`
        have hc_even : c % 2 = 0 :=
          (mod_two_zero_or_zero_of_land_eq_zero hdisj).resolve_left hb_even
        by_cases ha_even : a % 2 = 0
        · set a' : ℕ := a / 2
          have hprev : HalfPair4 (2 ^ a' * 3 ^ (b / 2) * 5 ^ (c / 2)) :=
            ih (a' + b / 2 + c / 2) (by omega) (by omega) a' (b / 2) (c / 2)
              rfl (by omega) (by omega) hdiv_disj
          exact hprev.cone235_mul_three (by omega) (by omega) (by omega)
        · set a' : ℕ := (a + 1) / 2
          have hprev : HalfPair4 (2 ^ a' * 3 ^ (b / 2) * 5 ^ (c / 2)) :=
            ih (a' + b / 2 + c / 2) (by omega) (by omega) a' (b / 2) (c / 2)
              rfl (by omega) (by omega) hdiv_disj
          exact hprev.cone235_mul_half_three (by omega) (by omega) (by omega) (by omega)

/-! ### Prime-Power Boundary Specializations (`a = 0` or `b = 0`) -/

private theorem hyperbinaryAvoids_zero_left (b : ℕ) : HyperbinaryAvoids 0 b :=
  hyperbinaryAvoids_of_bit_disjoint 0 b (fun i => by simp)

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

end TruthMines.Results.ZarembaFourPowers
