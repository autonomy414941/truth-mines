import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.GCD
import Mathlib.FieldTheory.Finite.Basic
import TruthMines.SophieGermainPrimes.EulerLagrangeMersenneAndOrderRigidity

/-!
# Sophie Germain's Theorem for Case I of Fermat's Last Theorem

Complete pure-kernel proof of Sophie Germain's 1823 theorem establishing Case I of Fermat's Last
Theorem for every Sophie Germain prime `p`:

1. **Coprime `n`-th Power Extraction (`exists_nat_pow_of_coprime_mul_eq_pow`,
   `exists_int_odd_pow_of_isCoprime_mul_eq_pow`)**:
   If `a, b ∈ ℤ` are coprime (`IsCoprime a b`) and `a * b = c ^ p` for odd `p ≥ 1`, then both `a`
   and `b` are integer `p`-th powers.
2. **Barlow–Abel Alternating Power-Sum Factorization (`odd_pow_add_eq_mul_barlowQuotient`,
   `isCoprime_add_barlowQuotient_of_not_dvd`)**:
   For odd prime `p` and coprime integers `y, z ∈ ℤ` with `¬ (p : ℤ) ∣ (y + z)`,
   `y ^ p + z ^ p = (y + z) * barlowQuotient p y z` with `IsCoprime (y + z) (barlowQuotient p y z)`.
3. **Sophie Germain's General Auxiliary-Prime Theorem
   (`sophie_germain_auxiliary_prime_fermat_first_case`)**:
   If `p` is an odd prime and `q` is a prime such that (i) `u^p + v^p + w^p ≠ 0` in `ZMod q` for
   all `u, v, w ≠ 0` and (ii) `u^p ≠ (p : ZMod q)` for all `u : ZMod q`, then
   `x ^ p + y ^ p + z ^ p = 0` in `ℤ` implies `(p : ℤ) ∣ x ∨ (p : ℤ) ∣ y ∨ (p : ℤ) ∣ z`.
4. **Unconditional Case I of Fermat's Last Theorem for All Sophie Germain Primes
   (`fermat_first_case_of_sophieGermainPrime`)**:
   For **every** Sophie Germain prime `p` (`IsSophieGermainPrime p`, with no lower bound on `p`),
   `x ^ p + y ^ p + z ^ p = 0` in `ℤ` implies `(p : ℤ) ∣ x ∨ (p : ℤ) ∣ y ∨ (p : ℤ) ∣ z`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.SophieGermainPrimes

/-! ## Section 1: Coprime Power Factorization in `ℕ` and `ℤ` -/

/-- If `a, b ∈ ℕ` are coprime and `a * b = c ^ n` (`1 ≤ n`), then `a` is an `n`-th power in `ℕ`. -/
theorem exists_nat_pow_of_coprime_mul_eq_pow {n : ℕ} (hn : 1 ≤ n) :
    ∀ (a b c : ℕ), Nat.Coprime a b → a * b = c ^ n → ∃ u : ℕ, a = u ^ n := by
  intro a
  refine Nat.strong_induction_on a ?_
  intro m ih b c hcop hmul
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨0, (zero_pow (by omega : n ≠ 0)).symm⟩
  by_cases hm1 : m = 1
  · subst hm1
    exact ⟨1, (one_pow n).symm⟩
  · let r : ℕ := Nat.minFac m
    have hr_prime : Nat.Prime r := Nat.minFac_prime hm1
    have hr_dvd_m : r ∣ m := Nat.minFac_dvd m
    have hr_dvd_cn : r ∣ c ^ n := hmul ▸ dvd_mul_of_dvd_left hr_dvd_m b
    have hr_dvd_c : r ∣ c := hr_prime.dvd_of_dvd_pow hr_dvd_cn
    rcases hr_dvd_c with ⟨c', rfl⟩
    have hrn_dvd_prod : r ^ n ∣ m * b := by
      rw [hmul, mul_pow]
      exact dvd_mul_right (r ^ n) (c' ^ n)
    have hcop_rb : Nat.Coprime r b := Nat.Coprime.coprime_dvd_left hr_dvd_m hcop
    have hcop_rnb : Nat.Coprime (r ^ n) b := hcop_rb.pow_left n
    have hrn_dvd_m : r ^ n ∣ m := hcop_rnb.dvd_of_dvd_mul_right hrn_dvd_prod
    rcases hrn_dvd_m with ⟨m', hm_eq⟩
    have hrn_gt1 : 1 < r ^ n := one_lt_pow₀ hr_prime.one_lt (by omega : n ≠ 0)
    have hm'_pos : 0 < m' := by
      by_contra h0
      have : m' = 0 := by omega
      rw [this, mul_zero] at hm_eq
      exact hm0 hm_eq
    have hm'_lt : m' < m := by
      calc m' = 1 * m' := (one_mul m').symm
        _ < r ^ n * m' := (Nat.mul_lt_mul_right hm'_pos).mpr hrn_gt1
        _ = m := hm_eq.symm
    have hmul' : m' * b = c' ^ n := by
      have h1 : r ^ n * (m' * b) = r ^ n * c' ^ n := by
        calc r ^ n * (m' * b) = (r ^ n * m') * b := by ring
          _ = m * b := by rw [← hm_eq]
          _ = (r * c') ^ n := hmul
          _ = r ^ n * c' ^ n := by rw [mul_pow]
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r ^ n) h1
    have hcop' : Nat.Coprime m' b :=
      Nat.Coprime.coprime_dvd_left ⟨r ^ n, by rw [hm_eq, mul_comm]⟩ hcop
    obtain ⟨u', rfl⟩ := ih m' hm'_lt b c' hcop' hmul'
    exact ⟨r * u', by rw [hm_eq, mul_pow]⟩

/-- For odd `n ≥ 1`, if `a, b ∈ ℤ` satisfy `IsCoprime a b` and `a * b = c ^ n`, then `a` is an
`n`-th power in `ℤ`. -/
theorem exists_int_odd_pow_of_isCoprime_mul_eq_pow {n : ℕ} (hn_odd : Odd n)
    {a b c : ℤ} (hcop : IsCoprime a b) (hmul : a * b = c ^ n) :
    ∃ u : ℤ, a = u ^ n := by
  have hn_pos : 1 ≤ n := by
    rcases hn_odd with ⟨k, rfl⟩; omega
  have hcop_nat : Nat.Coprime a.natAbs b.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hcop
  have hmul_nat : a.natAbs * b.natAbs = c.natAbs ^ n := by
    rw [← Int.natAbs_mul, hmul, Int.natAbs_pow]
  obtain ⟨u, hu⟩ := exists_nat_pow_of_coprime_mul_eq_pow hn_pos a.natAbs b.natAbs c.natAbs
    hcop_nat hmul_nat
  rcases Int.natAbs_eq a with ha_pos | ha_neg
  · refine ⟨(u : ℤ), ?_⟩
    rw [ha_pos, hu, Nat.cast_pow]
  · refine ⟨-(u : ℤ), ?_⟩
    rw [hn_odd.neg_pow, ha_neg, hu, Nat.cast_pow]

/-! ## Section 2: Barlow–Abel Alternating Sum Quotient `Φ_p(y, z) = (y^p + z^p) / (y + z)` -/

/-- The alternating homogeneous degree-`(n - 1)` quotient
`∑_{j = 0}^{n - 1} (-1)^j * y^(n - 1 - j) * z^j`. -/
def barlowQuotient (n : ℕ) (y z : ℤ) : ℤ :=
  ∑ j ∈ Finset.range n, (-1 : ℤ) ^ j * y ^ (n - 1 - j) * z ^ j

/-- **Alternating Sum Factorization**: for every odd `n ≥ 1` and `y, z ∈ ℤ`,
`(y + z) * barlowQuotient n y z = y ^ n + z ^ n`. -/
theorem odd_pow_add_eq_mul_barlowQuotient {n : ℕ} (hn_odd : Odd n) (y z : ℤ) :
    (y + z) * barlowQuotient n y z = y ^ n + z ^ n := by
  rcases hn_odd with ⟨m, rfl⟩
  unfold barlowQuotient
  -- Note: `barlowQuotient (2*m+1) y z = ∑ j ∈ range (2*m+1), y^(2*m - j) * (-z)^j`
  have hterm : ∀ j ∈ Finset.range (2 * m + 1),
      (-1 : ℤ) ^ j * y ^ (2 * m + 1 - 1 - j) * z ^ j = y ^ (2 * m - j) * (-z) ^ j := by
    intro j _
    have hsub : 2 * m + 1 - 1 - j = 2 * m - j := by omega
    rw [hsub, neg_eq_neg_one_mul z, mul_pow]
    ring
  rw [Finset.sum_congr rfl hterm]
  -- Telescoping identity: `(y - w) * ∑_{j=0}^{N} y^(N - j) * w^j = y^(N + 1) - w^(N + 1)`
  have htelescope : ∀ (N : ℕ) (w : ℤ),
      (y - w) * (∑ j ∈ Finset.range (N + 1), y ^ (N - j) * w ^ j) =
        y ^ (N + 1) - w ^ (N + 1) := by
    intro N w
    induction N with
    | zero =>
        simp
    | succ N ih =>
        rw [Finset.sum_range_succ' _ (N + 1)]
        simp only [Nat.sub_zero, pow_zero, mul_one]
        have hshift :
            ∑ k ∈ Finset.range (N + 1), y ^ (N + 1 - (k + 1)) * w ^ (k + 1) =
              w * ∑ k ∈ Finset.range (N + 1), y ^ (N - k) * w ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hs : N + 1 - (k + 1) = N - k := by omega
          rw [hs, pow_succ]
          ring
        rw [hshift]
        calc (y - w) * (w * ∑ k ∈ Finset.range (N + 1), y ^ (N - k) * w ^ k + y ^ (N + 1))
            = w * ((y - w) * ∑ k ∈ Finset.range (N + 1), y ^ (N - k) * w ^ k) +
                (y - w) * y ^ (N + 1) := by ring
          _ = w * (y ^ (N + 1) - w ^ (N + 1)) + (y - w) * y ^ (N + 1) := by rw [ih]
          _ = y ^ (N + 1 + 1) - w ^ (N + 1 + 1) := by ring
  have hspec := htelescope (2 * m) (-z)
  have hyw : y - (-z) = y + z := by ring
  have hneg_odd : (-z) ^ (2 * m + 1) = -(z ^ (2 * m + 1)) :=
    (Odd.neg_pow ⟨m, rfl⟩ z)
  rw [hyw, hneg_odd] at hspec
  linarith

/-- Congruential specialization of `barlowQuotient n y z` modulo `y + z`:
`(y + z)` divides `barlowQuotient n y z - n * y ^ (n - 1)`. -/
theorem dvd_barlowQuotient_sub_mul_pow (n : ℕ) (y z : ℤ) :
    (y + z) ∣ (barlowQuotient n y z - (n : ℤ) * y ^ (n - 1)) := by
  unfold barlowQuotient
  have hcard : ((n : ℤ) * y ^ (n - 1)) = ∑ _j ∈ Finset.range n, y ^ (n - 1) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hcard, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j hj => ?_
  have hlt : j < n := Finset.mem_range.mp hj
  have hexp : n - 1 - j + j = n - 1 := by omega
  -- Factor `(-1)^j * y^(n-1-j) * z^j - y^(n-1) = y^(n-1-j) * ((-z)^j - y^j)`
  have hfac : (-1 : ℤ) ^ j * y ^ (n - 1 - j) * z ^ j - y ^ (n - 1) =
      y ^ (n - 1 - j) * ((-z) ^ j - y ^ j) := by
    conv_rhs => rw [mul_sub, ← pow_add, hexp]
    rw [neg_eq_neg_one_mul z, mul_pow]
    ring
  rw [hfac]
  -- And `(y + z) = -((-z) - y)` divides `(-z)^j - y^j` for every `j : ℕ`!
  have hdvd_pow : ∀ k : ℕ, (y + z) ∣ ((-z) ^ k - y ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hdecomp : (-z) ^ (k + 1) - y ^ (k + 1) =
            (-z) * ((-z) ^ k - y ^ k) - (y + z) * y ^ k := by
          rw [pow_succ', pow_succ']
          ring
        rw [hdecomp]
        exact dvd_sub (dvd_mul_of_dvd_right ih (-z)) (dvd_mul_right (y + z) (y ^ k))
  exact dvd_mul_of_dvd_right (hdvd_pow j) _

/-- **Barlow–Abel Coprimality Lemma**:
For any prime `p` and coprime integers `y, z ∈ ℤ` with `¬ (p : ℤ) ∣ (y + z)`,
`IsCoprime (y + z) (barlowQuotient p y z)`. -/
theorem isCoprime_add_barlowQuotient_of_not_dvd {p : ℕ} (hp : Nat.Prime p)
    {y z : ℤ} (hcop : IsCoprime y z) (hnot_p : ¬ ((p : ℤ) ∣ (y + z))) :
    IsCoprime (y + z) (barlowQuotient p y z) := by
  -- First show `IsCoprime (y + z) y`: since `u * y + v * z = 1 = (u - v) * y + v * (y + z)`!
  have hcop_y : IsCoprime (y + z) y := by
    rcases hcop with ⟨u, v, huv⟩
    refine ⟨v, u - v, ?_⟩
    calc v * (y + z) + (u - v) * y = u * y + v * z := by ring
      _ = 1 := huv
  have hcop_ypow : IsCoprime (y + z) (y ^ (p - 1)) := hcop_y.pow_right
  -- Also `IsCoprime (y + z) (p : ℤ)` since `p` is prime and `(p : ℤ) ∤ (y + z)`!
  have hcop_p : IsCoprime (y + z) (p : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hdvd_p : Int.gcd (y + z) (p : ℤ) ∣ p := by
      have h := Int.gcd_dvd_right (y + z) (p : ℤ)
      exact_mod_cast h
    rcases (Nat.dvd_prime hp).mp hdvd_p with h1 | hp_eq
    · exact h1
    · exfalso
      have hdvd_yz : ((Int.gcd (y + z) (p : ℤ) : ℕ) : ℤ) ∣ (y + z) :=
        Int.gcd_dvd_left (y + z) (p : ℤ)
      rw [hp_eq] at hdvd_yz
      exact hnot_p hdvd_yz
  have hcop_prod : IsCoprime (y + z) ((p : ℤ) * y ^ (p - 1)) :=
    hcop_p.mul_right hcop_ypow
  rcases dvd_barlowQuotient_sub_mul_pow p y z with ⟨k, hk⟩
  have hbarlow_eq : barlowQuotient p y z = (p : ℤ) * y ^ (p - 1) + (y + z) * k := by
    linarith
  rw [hbarlow_eq]
  rcases hcop_prod with ⟨u, v, huv⟩
  refine ⟨u - v * k, v, ?_⟩
  calc (u - v * k) * (y + z) + v * ((p : ℤ) * y ^ (p - 1) + (y + z) * k)
      = u * (y + z) + v * ((p : ℤ) * y ^ (p - 1)) := by ring
    _ = 1 := huv

/-! ## Section 3: Sophie Germain's General Auxiliary-Prime Theorem & Safe-Prime Theorem -/

/-- Helper reducing an arbitrary solution `x ^ p + y ^ p + z ^ p = 0` (`p ≥ 1`, `p ∤ x y z`)
to a pairwise-coprime solution `x' ^ p + y' ^ p + z' ^ p = 0` with `p ∤ x' y' z'`. -/
private theorem exists_pairwise_coprime_fermat_solution {p : ℕ} (hp : Nat.Prime p)
    {x y z : ℤ} (hsum : x ^ p + y ^ p + z ^ p = 0)
    (hx : ¬ ((p : ℤ) ∣ x)) (hy : ¬ ((p : ℤ) ∣ y)) (hz : ¬ ((p : ℤ) ∣ z)) :
    ∃ x' y' z' : ℤ,
      x' ^ p + y' ^ p + z' ^ p = 0 ∧
      ¬ ((p : ℤ) ∣ x') ∧ ¬ ((p : ℤ) ∣ y') ∧ ¬ ((p : ℤ) ∣ z') ∧
      IsCoprime x' y' ∧ IsCoprime y' z' ∧ IsCoprime z' x' := by
  let g : ℕ := Int.gcd x (Int.gcd y z)
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    have hx0 : x = 0 := Int.gcd_eq_zero_iff.mp hg0 |>.1
    exact hx ⟨0, by simp [hx0]⟩
  have hg_dvd_x : (g : ℤ) ∣ x := Int.gcd_dvd_left x _
  have hg_dvd_yz : ((Int.gcd y z : ℕ) : ℤ) ∣ y ∧ ((Int.gcd y z : ℕ) : ℤ) ∣ z :=
    ⟨Int.gcd_dvd_left y z, Int.gcd_dvd_right y z⟩
  have hg_dvd_g2 : (g : ℤ) ∣ ((Int.gcd y z : ℕ) : ℤ) := Int.gcd_dvd_right x _
  have hg_dvd_y : (g : ℤ) ∣ y := dvd_trans hg_dvd_g2 hg_dvd_yz.1
  have hg_dvd_z : (g : ℤ) ∣ z := dvd_trans hg_dvd_g2 hg_dvd_yz.2
  rcases hg_dvd_x with ⟨x', hx_eq⟩
  rcases hg_dvd_y with ⟨y', hy_eq⟩
  rcases hg_dvd_z with ⟨z', hz_eq⟩
  have hsum' : x' ^ p + y' ^ p + z' ^ p = 0 := by
    have hgp_ne : ((g : ℤ) ^ p) ≠ 0 := pow_ne_zero p (by exact_mod_cast hg_pos.ne')
    apply mul_left_cancel₀ hgp_ne
    calc (g : ℤ) ^ p * (x' ^ p + y' ^ p + z' ^ p)
        = (g * x') ^ p + (g * y') ^ p + (g * z') ^ p := by ring
      _ = x ^ p + y ^ p + z ^ p := by rw [← hx_eq, ← hy_eq, ← hz_eq]
      _ = 0 := hsum
      _ = (g : ℤ) ^ p * 0 := by ring
  have hx' : ¬ ((p : ℤ) ∣ x') := fun hd => hx (hx_eq ▸ dvd_mul_of_dvd_right hd _)
  have hy' : ¬ ((p : ℤ) ∣ y') := fun hd => hy (hy_eq ▸ dvd_mul_of_dvd_right hd _)
  have hz' : ¬ ((p : ℤ) ∣ z') := fun hd => hz (hz_eq ▸ dvd_mul_of_dvd_right hd _)
  -- Any prime `r` dividing two of `(x', y', z')` divides the third via `x'^p + y'^p + z'^p = 0`,
  -- contradicting `gcd(x', gcd(y', z')) = 1`!
  have htriple_gcd : Int.gcd x' (Int.gcd y' z') = 1 := by
    let d : ℕ := Int.gcd x' (Int.gcd y' z')
    have hd_x : (d : ℤ) ∣ x' := Int.gcd_dvd_left x' _
    have hd_g : (d : ℤ) ∣ ((Int.gcd y' z' : ℕ) : ℤ) := Int.gcd_dvd_right x' _
    have hd_y : (d : ℤ) ∣ y' := dvd_trans hd_g (Int.gcd_dvd_left y' z')
    have hd_z : (d : ℤ) ∣ z' := dvd_trans hd_g (Int.gcd_dvd_right y' z')
    have hgd_x : ((g * d : ℕ) : ℤ) ∣ x := by
      rw [hx_eq, Nat.cast_mul]; exact mul_dvd_mul_left (g : ℤ) hd_x
    have hgd_y : ((g * d : ℕ) : ℤ) ∣ y := by
      rw [hy_eq, Nat.cast_mul]; exact mul_dvd_mul_left (g : ℤ) hd_y
    have hgd_z : ((g * d : ℕ) : ℤ) ∣ z := by
      rw [hz_eq, Nat.cast_mul]; exact mul_dvd_mul_left (g : ℤ) hd_z
    have hgd_yz : ((g * d : ℕ) : ℤ) ∣ ((Int.gcd y z : ℕ) : ℤ) :=
      Int.dvd_coe_gcd hgd_y hgd_z
    have hgd_g : ((g * d : ℕ) : ℤ) ∣ (g : ℤ) := Int.dvd_coe_gcd hgd_x hgd_yz
    have hgd_nat : g * d ∣ g := Int.ofNat_dvd.mp hgd_g
    have hle : g * d ≤ g := Nat.le_of_dvd hg_pos hgd_nat
    have hd_pos : 1 ≤ d := by
      by_contra hd0
      have : d = 0 := by omega
      have hx'0 : x' = 0 := (Int.gcd_eq_zero_iff.mp this).1
      exact hx' ⟨0, by simp [hx'0]⟩
    nlinarith
  have hpair : ∀ {a b c : ℤ}, a ^ p + b ^ p + c ^ p = 0 →
      Int.gcd a (Int.gcd b c) = 1 → IsCoprime a b := by
    intro a b c habc hgcd1
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne1
    let r : ℕ := (Int.gcd a b).minFac
    have hr_prime : Nat.Prime r := Nat.minFac_prime hne1
    have hr_ab : (r : ℤ) ∣ ((Int.gcd a b : ℕ) : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.minFac_dvd _)
    have hr_a : (r : ℤ) ∣ a := dvd_trans hr_ab (Int.gcd_dvd_left a b)
    have hr_b : (r : ℤ) ∣ b := dvd_trans hr_ab (Int.gcd_dvd_right a b)
    have hr_cp : (r : ℤ) ∣ c ^ p := by
      have hc_eq : c ^ p = -(a ^ p + b ^ p) := by linarith
      rw [hc_eq]
      refine dvd_neg.mpr (dvd_add ?_ ?_)
      · exact dvd_pow hr_a hp.ne_zero
      · exact dvd_pow hr_b hp.ne_zero
    have hr_c_nat : r ∣ c.natAbs :=
      hr_prime.dvd_of_dvd_pow (Int.natAbs_pow c p ▸ Int.ofNat_dvd_left.mp hr_cp)
    have hr_c : (r : ℤ) ∣ c := Int.ofNat_dvd_left.mpr hr_c_nat
    have hr_bc : (r : ℤ) ∣ ((Int.gcd b c : ℕ) : ℤ) := Int.dvd_coe_gcd hr_b hr_c
    have hr_abc : (r : ℤ) ∣ ((Int.gcd a (Int.gcd b c) : ℕ) : ℤ) := Int.dvd_coe_gcd hr_a hr_bc
    rw [hgcd1] at hr_abc
    have hr1 : r ∣ 1 := Int.ofNat_dvd.mp hr_abc
    exact hr_prime.ne_one (Nat.dvd_one.mp hr1)
  have hxy : IsCoprime x' y' := hpair hsum' htriple_gcd
  have hgcd_yzx : Int.gcd y' (Int.gcd z' x') = 1 := by
    have hd1 : (Int.gcd y' (Int.gcd z' x') : ℤ) ∣ x' :=
      dvd_trans (Int.gcd_dvd_right y' _) (Int.gcd_dvd_right z' x')
    have hd2 : (Int.gcd y' (Int.gcd z' x') : ℤ) ∣ y' := Int.gcd_dvd_left y' _
    have hd3 : (Int.gcd y' (Int.gcd z' x') : ℤ) ∣ z' :=
      dvd_trans (Int.gcd_dvd_right y' _) (Int.gcd_dvd_left z' x')
    have hd_all : (Int.gcd y' (Int.gcd z' x') : ℤ) ∣ (Int.gcd x' (Int.gcd y' z') : ℤ) :=
      Int.dvd_coe_gcd hd1 (Int.dvd_coe_gcd hd2 hd3)
    rw [htriple_gcd] at hd_all
    exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hd_all)
  have hyz : IsCoprime y' z' := hpair (by linarith : y' ^ p + z' ^ p + x' ^ p = 0) hgcd_yzx
  have hgcd_zxy : Int.gcd z' (Int.gcd x' y') = 1 := by
    have hd1 : (Int.gcd z' (Int.gcd x' y') : ℤ) ∣ x' :=
      dvd_trans (Int.gcd_dvd_right z' _) (Int.gcd_dvd_left x' y')
    have hd2 : (Int.gcd z' (Int.gcd x' y') : ℤ) ∣ y' :=
      dvd_trans (Int.gcd_dvd_right z' _) (Int.gcd_dvd_right x' y')
    have hd3 : (Int.gcd z' (Int.gcd x' y') : ℤ) ∣ z' := Int.gcd_dvd_left z' _
    have hd_all : (Int.gcd z' (Int.gcd x' y') : ℤ) ∣ (Int.gcd x' (Int.gcd y' z') : ℤ) :=
      Int.dvd_coe_gcd hd1 (Int.dvd_coe_gcd hd2 hd3)
    rw [htriple_gcd] at hd_all
    exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hd_all)
  have hzx : IsCoprime z' x' := hpair (by linarith : z' ^ p + x' ^ p + y' ^ p = 0) hgcd_zxy
  exact ⟨x', y', z', hsum', hx', hy', hz', hxy, hyz, hzx⟩

/-- Core contradiction step of Sophie Germain's Theorem when `q ∣ x'` on a pairwise-coprime
Case-I Fermat triple `(x', y', z')`. -/
private theorem sophie_germain_contradiction_at_divisible_coord
    {p q : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) (hq : Nat.Prime q)
    (hno_sum : ∀ u v w : ZMod q, u ≠ 0 → v ≠ 0 → w ≠ 0 → u ^ p + v ^ p + w ^ p ≠ 0)
    (hno_p : ∀ u : ZMod q, u ^ p ≠ (p : ZMod q))
    {x y z : ℤ} (hsum : x ^ p + y ^ p + z ^ p = 0)
    (hx_not_p : ¬ ((p : ℤ) ∣ x)) (hy_not_p : ¬ ((p : ℤ) ∣ y)) (hz_not_p : ¬ ((p : ℤ) ∣ z))
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (hq_x : (x : ZMod q) = 0) :
    False := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have hqx_int : (q : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x q).mp hq_x
  have hqy_ne : (y : ZMod q) ≠ 0 := by
    intro h0
    have hqy_int : (q : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y q).mp h0
    rcases hxy with ⟨u, v, huv⟩
    have hq1 : (q : ℤ) ∣ 1 := by
      have : (q : ℤ) ∣ u * x + v * y :=
        dvd_add (dvd_mul_of_dvd_right hqx_int u) (dvd_mul_of_dvd_right hqy_int v)
      rwa [huv] at this
    exact hq.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd_left.mp hq1))
  have hqz_ne : (z : ZMod q) ≠ 0 := by
    intro h0
    have hqz_int : (q : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z q).mp h0
    rcases hzx with ⟨u, v, huv⟩
    have hq1 : (q : ℤ) ∣ 1 := by
      have : (q : ℤ) ∣ u * z + v * x :=
        dvd_add (dvd_mul_of_dvd_right hqz_int u) (dvd_mul_of_dvd_right hqx_int v)
      rwa [huv] at this
    exact hq.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd_left.mp hq1))
  -- Apply Barlow-Abel factorization to `(y, z)`, `(z, x)`, and `(x, y)`!
  have hfac_yz : (y + z) * barlowQuotient p y z = (-x) ^ p := by
    rw [odd_pow_add_eq_mul_barlowQuotient hp_odd y z, hp_odd.neg_pow]
    linarith
  have hnot_p_yz : ¬ ((p : ℤ) ∣ (y + z)) := by
    intro hd
    have hpxp : (p : ℤ) ∣ (-x) ^ p := hfac_yz ▸ dvd_mul_of_dvd_left hd _
    have hpx_nat : p ∣ (-x).natAbs :=
      hp.dvd_of_dvd_pow (Int.natAbs_pow (-x) p ▸ Int.ofNat_dvd_left.mp hpxp)
    exact hx_not_p (dvd_neg.mp (Int.ofNat_dvd_left.mpr hpx_nat))
  have hcop_yz_bar : IsCoprime (y + z) (barlowQuotient p y z) :=
    isCoprime_add_barlowQuotient_of_not_dvd hp hyz hnot_p_yz
  obtain ⟨a, ha⟩ := exists_int_odd_pow_of_isCoprime_mul_eq_pow hp_odd hcop_yz_bar hfac_yz
  obtain ⟨α, hα⟩ := exists_int_odd_pow_of_isCoprime_mul_eq_pow hp_odd hcop_yz_bar.symm
    (by rw [mul_comm]; exact hfac_yz)

  have hfac_zx : (z + x) * barlowQuotient p z x = (-y) ^ p := by
    rw [odd_pow_add_eq_mul_barlowQuotient hp_odd z x, hp_odd.neg_pow]
    linarith
  have hnot_p_zx : ¬ ((p : ℤ) ∣ (z + x)) := by
    intro hd
    have hpyp : (p : ℤ) ∣ (-y) ^ p := hfac_zx ▸ dvd_mul_of_dvd_left hd _
    have hpy_nat : p ∣ (-y).natAbs :=
      hp.dvd_of_dvd_pow (Int.natAbs_pow (-y) p ▸ Int.ofNat_dvd_left.mp hpyp)
    exact hy_not_p (dvd_neg.mp (Int.ofNat_dvd_left.mpr hpy_nat))
  obtain ⟨b, hb⟩ := exists_int_odd_pow_of_isCoprime_mul_eq_pow hp_odd
    (isCoprime_add_barlowQuotient_of_not_dvd hp hzx hnot_p_zx) hfac_zx

  have hfac_xy : (x + y) * barlowQuotient p x y = (-z) ^ p := by
    rw [odd_pow_add_eq_mul_barlowQuotient hp_odd x y, hp_odd.neg_pow]
    linarith
  have hnot_p_xy : ¬ ((p : ℤ) ∣ (x + y)) := by
    intro hd
    have hpzp : (p : ℤ) ∣ (-z) ^ p := hfac_xy ▸ dvd_mul_of_dvd_left hd _
    have hpz_nat : p ∣ (-z).natAbs :=
      hp.dvd_of_dvd_pow (Int.natAbs_pow (-z) p ▸ Int.ofNat_dvd_left.mp hpzp)
    exact hz_not_p (dvd_neg.mp (Int.ofNat_dvd_left.mpr hpz_nat))
  obtain ⟨c, hc⟩ := exists_int_odd_pow_of_isCoprime_mul_eq_pow hp_odd
    (isCoprime_add_barlowQuotient_of_not_dvd hp hxy hnot_p_xy) hfac_xy

  -- Cast `z + x = b^p`, `x + y = c^p`, `y + z = a^p` into `ZMod q` (where `(x : ZMod q) = 0`)!
  have hz_bp : (z : ZMod q) = (b : ZMod q) ^ p := by
    have hcast := congrArg (Int.cast : ℤ → ZMod q) hb
    simpa [hq_x] using hcast
  have hy_cp : (y : ZMod q) = (c : ZMod q) ^ p := by
    have hcast := congrArg (Int.cast : ℤ → ZMod q) hc
    simpa [hq_x] using hcast
  have hyz_ap : (y : ZMod q) + (z : ZMod q) = (a : ZMod q) ^ p := by
    have hcast := congrArg (Int.cast : ℤ → ZMod q) ha
    simpa using hcast
  have hb_ne : (b : ZMod q) ≠ 0 := by
    intro h0; rw [h0, zero_pow hp.ne_zero] at hz_bp; exact hqz_ne hz_bp
  have hc_ne : (c : ZMod q) ≠ 0 := by
    intro h0; rw [h0, zero_pow hp.ne_zero] at hy_cp; exact hqy_ne hy_cp
  -- Notice `(c : ZMod q)^p + (b : ZMod q)^p + (-a : ZMod q)^p = y + z - a^p = 0`!
  -- By `hno_sum`, `-a` MUST be `0` in `ZMod q`, i.e., `(y : ZMod q) + (z : ZMod q) = 0`!
  have ha_zero : (a : ZMod q) = 0 := by
    by_contra ha_ne
    have hnega_ne : (-a : ZMod q) ≠ 0 := neg_ne_zero.mpr ha_ne
    have hthree : (c : ZMod q) ^ p + (b : ZMod q) ^ p + (-a : ZMod q) ^ p = 0 := by
      rw [← hy_cp, ← hz_bp, hp_odd.neg_pow, hyz_ap]
      ring
    exact hno_sum (c : ZMod q) (b : ZMod q) (-a : ZMod q) hc_ne hb_ne hnega_ne hthree
  have hyz_zero : (y : ZMod q) + (z : ZMod q) = 0 := by
    rw [hyz_ap, ha_zero, zero_pow hp.ne_zero]
  -- By `dvd_barlowQuotient_sub_mul_pow`, in `ZMod q` where `y + z = 0`,
  -- `(barlowQuotient p y z : ZMod q) = (p : ZMod q) * (y : ZMod q) ^ (p - 1)`!
  rcases dvd_barlowQuotient_sub_mul_pow p y z with ⟨k, hk⟩
  have hα_mod : (α : ZMod q) ^ p = (p : ZMod q) * (y : ZMod q) ^ (p - 1) := by
    have hcast := congrArg (Int.cast : ℤ → ZMod q) (hα.symm.trans (by linarith : barlowQuotient p y z = (p : ℤ) * y ^ (p - 1) + (y + z) * k))
    push_cast at hcast
    rw [hyz_zero, zero_mul, add_zero] at hcast
    exact hcast
  -- Multiply both sides by `(y : ZMod q) = (c : ZMod q)^p`:
  -- `(α * c)^p = p * y^p = p * (c^p)^p`, so `(α * c * (c^(p - 1))⁻¹)^p`?
  -- Even simpler: `(y : ZMod q) = (c : ZMod q)^p`, so `y^(p - 1) = (c^(p - 1))^p`!!
  -- Since `c ≠ 0` in the field `ZMod q`, let `u = (α : ZMod q) * ((c : ZMod q) ^ (p - 1))⁻¹`;
  -- then `u ^ p = (p : ZMod q)`!!
  have hcp_ne : ((c : ZMod q) ^ (p - 1)) ≠ 0 := pow_ne_zero (p - 1) hc_ne
  let u : ZMod q := (α : ZMod q) * ((c : ZMod q) ^ (p - 1))⁻¹
  have hu_pow : u ^ p = (p : ZMod q) := by
    dsimp [u]
    rw [mul_pow, inv_pow, hα_mod, hy_cp, ← pow_mul, mul_comm p (p - 1), pow_mul]
    exact mul_inv_cancel_right₀ (pow_ne_zero p hcp_ne) (p : ZMod q)
  exact hno_p u hu_pow

/-- **Sophie Germain's General Auxiliary-Prime Theorem for Case I of Fermat's Last Theorem**:
Let `p` be an odd prime and `q` be an auxiliary prime such that:
1. `u ^ p + v ^ p + w ^ p ≠ 0` for all non-zero `u, v, w ∈ ZMod q`, and
2. `u ^ p ≠ (p : ZMod q)` for all `u ∈ ZMod q`.
Then for all `x, y, z ∈ ℤ` with `x ^ p + y ^ p + z ^ p = 0`, at least one of `x, y, z` is
divisible by `p`. -/
theorem sophie_germain_auxiliary_prime_fermat_first_case
    {p q : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) (hq : Nat.Prime q)
    (hno_sum : ∀ u v w : ZMod q, u ≠ 0 → v ≠ 0 → w ≠ 0 → u ^ p + v ^ p + w ^ p ≠ 0)
    (hno_p : ∀ u : ZMod q, u ^ p ≠ (p : ZMod q))
    (x y z : ℤ) (hsum : x ^ p + y ^ p + z ^ p = 0) :
    (p : ℤ) ∣ x ∨ (p : ℤ) ∣ y ∨ (p : ℤ) ∣ z := by
  by_contra hnone
  have hx : ¬ ((p : ℤ) ∣ x) := fun h => hnone (Or.inl h)
  have hy : ¬ ((p : ℤ) ∣ y) := fun h => hnone (Or.inr (Or.inl h))
  have hz : ¬ ((p : ℤ) ∣ z) := fun h => hnone (Or.inr (Or.inr h))
  obtain ⟨x', y', z', hsum', hx', hy', hz', hxy, hyz, hzx⟩ :=
    exists_pairwise_coprime_fermat_solution hp hsum hx hy hz
  have hsum_mod : (x' : ZMod q) ^ p + (y' : ZMod q) ^ p + (z' : ZMod q) ^ p = 0 := by
    have hc := congrArg (Int.cast : ℤ → ZMod q) hsum'
    simpa using hc
  by_cases hqx : (x' : ZMod q) = 0
  · exact sophie_germain_contradiction_at_divisible_coord hp hp_odd hq hno_sum hno_p
      hsum' hx' hy' hz' hxy hyz hzx hqx
  · by_cases hqy : (y' : ZMod q) = 0
    · exact sophie_germain_contradiction_at_divisible_coord hp hp_odd hq hno_sum hno_p
        (by linarith : y' ^ p + z' ^ p + x' ^ p = 0) hy' hz' hx' hyz hzx hxy hqy
    · by_cases hqz : (z' : ZMod q) = 0
      · exact sophie_germain_contradiction_at_divisible_coord hp hp_odd hq hno_sum hno_p
          (by linarith : z' ^ p + x' ^ p + y' ^ p = 0) hz' hx' hy' hzx hxy hyz hqz
      · exact hno_sum (x' : ZMod q) (y' : ZMod q) (z' : ZMod q) hqx hqy hqz hsum_mod

/-- **Unconditional Case I of Fermat's Last Theorem for Every Sophie Germain Prime**:
If `p` is any Sophie Germain prime (`IsSophieGermainPrime p`, i.e. `p` and `2 * p + 1` are both
prime), then for all integers `x, y, z ∈ ℤ`,
`x ^ p + y ^ p + z ^ p = 0 → (p : ℤ) ∣ x ∨ (p : ℤ) ∣ y ∨ (p : ℤ) ∣ z`. -/
theorem fermat_first_case_of_sophieGermainPrime {p : ℕ} (hsg : IsSophieGermainPrime p)
    (x y z : ℤ) (hsum : x ^ p + y ^ p + z ^ p = 0) :
    (p : ℤ) ∣ x ∨ (p : ℤ) ∣ y ∨ (p : ℤ) ∣ z := by
  rcases hsg with ⟨hp, hsafe⟩
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · -- Case `p = 2`: `x^2 + y^2 + z^2 = 0` in `ℤ` forces `x = 0`, so `2 ∣ x`!
    left
    have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    exact ⟨0, by simp [hx0]⟩
  · -- Case `p ≥ 3` odd: `q = 2 * p + 1 ≥ 7` satisfies both Sophie Germain auxiliary conditions!
    have hp3 : 3 ≤ p := by rcases hp_odd with ⟨k, rfl⟩; have := hp.two_le; omega
    have : Fact (Nat.Prime (2 * p + 1)) := ⟨hsafe⟩
    have hone_ne : (1 : ZMod (2 * p + 1)) ≠ 0 := one_ne_zero
    have hthree_ne : (3 : ZMod (2 * p + 1)) ≠ 0 := by
      intro h0
      have hd := (ZMod.natCast_eq_zero_iff 3 (2 * p + 1)).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hd
      omega
    refine sophie_germain_auxiliary_prime_fermat_first_case hp hp_odd hsafe ?_ ?_ x y z hsum
    · intro u v w hu hv hw
      rcases pow_eq_one_or_neg_one_in_zmod_safePrime hsafe hu with hu1 | hum1 <;>
        rcases pow_eq_one_or_neg_one_in_zmod_safePrime hsafe hv with hv1 | hvm1 <;>
        rcases pow_eq_one_or_neg_one_in_zmod_safePrime hsafe hw with hw1 | hwm1
      · rw [hu1, hv1, hw1]
        have : (1 : ZMod (2 * p + 1)) + 1 + 1 = 3 := by ring
        rw [this]; exact hthree_ne
      · rw [hu1, hv1, hwm1]; ring_nf; exact hone_ne
      · rw [hu1, hvm1, hw1]; ring_nf; exact hone_ne
      · rw [hu1, hvm1, hwm1]; ring_nf; exact neg_ne_zero.mpr hone_ne
      · rw [hum1, hv1, hw1]; ring_nf; exact hone_ne
      · rw [hum1, hv1, hwm1]; ring_nf; exact neg_ne_zero.mpr hone_ne
      · rw [hum1, hvm1, hw1]; ring_nf; exact neg_ne_zero.mpr hone_ne
      · rw [hum1, hvm1, hwm1]
        have : (-1 : ZMod (2 * p + 1)) + -1 + -1 = -3 := by ring
        rw [this]; exact neg_ne_zero.mpr hthree_ne

    · intro u hup
      by_cases hu0 : u = 0
      · rw [hu0, zero_pow hp.ne_zero] at hup
        have hd := (ZMod.natCast_eq_zero_iff p (2 * p + 1)).mp hup.symm
        have := Nat.le_of_dvd hp.pos hd
        omega
      · rcases pow_eq_one_or_neg_one_in_zmod_safePrime hsafe hu0 with hu1 | hum1
        · rw [hu1] at hup
          have hsub : ((p - 1 : ℕ) : ZMod (2 * p + 1)) = 0 := by
            rw [Nat.cast_sub (by omega : 1 ≤ p), ← hup, Nat.cast_one, sub_self]
          have hd := (ZMod.natCast_eq_zero_iff (p - 1) (2 * p + 1)).mp hsub
          have := Nat.le_of_dvd (by omega : 0 < p - 1) hd
          omega
        · rw [hum1] at hup
          have hadd : ((p + 1 : ℕ) : ZMod (2 * p + 1)) = 0 := by
            push_cast; rw [← hup, neg_add_cancel]
          have hd := (ZMod.natCast_eq_zero_iff (p + 1) (2 * p + 1)).mp hadd
          have := Nat.le_of_dvd (by omega : 0 < p + 1) hd
          omega

end TruthMines.SophieGermainPrimes
