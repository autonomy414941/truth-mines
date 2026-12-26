module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Eisenstein Factorization and Third-Cyclotomic Diophantine Exclusions

This module develops a self-contained Euclidean-norm theory of the Eisenstein integer ring
`ℤ[ζ₆]` (`EisensteinInt`, represented in the `{1, ζ₆}` basis with `ζ₆² = ζ₆ - 1` and norm
`N(a + b ζ₆) = a² + a b + b²`) together with congruence properties of the third cyclotomic
polynomial `Φ₃(x) = x² + x + 1`, and proves six Diophantine exclusion theorems governing prime
factorizations of `σ(p²) = Φ₃(p)` for odd perfect numbers:

* `no_double_cyclotomic_odd`: `Φ₃(x) = Φ₃(a) Φ₃(b)` has no solution with `a, b ≥ 3` odd and
  `Φ₃(a), Φ₃(b)` prime.
* `no_three_mul_double_cyclotomic_ge_five`: `Φ₃(x) = 3 Φ₃(a) Φ₃(b)` has no solution with
  `a, b ≥ 5` and `Φ₃(a), Φ₃(b)` prime.
* `no_triple_cyclotomic_odd_primes`: `Φ₃(x) = Φ₃(a) Φ₃(b) Φ₃(c)` has no solution with `x` odd,
  `a, b, c ≥ 3` odd primes, and `Φ₃(a), Φ₃(b), Φ₃(c)` prime (Hansen–Nielsen, *Integers* 22 (2022),
  #A71, Proposition 4.3).
* `no_two_direct_one_scaled_cyclotomic`: `Φ₃(x) = Φ₃(a) Φ₃(b) (Φ₃(3 k + 1) / 3)` has no solution
  with `a, b ≥ 5`, `k ≥ 1`, and `Φ₃(a), Φ₃(b), Φ₃(3 k + 1) / 3` prime.
* `no_three_scaled_cyclotomic`: `Φ₃(x) = ∏_{i=1}^3 (Φ₃(3 kᵢ + 1) / 3)` has no solution with
  `k₁, k₂, k₃ ≥ 2` and each `Φ₃(3 kᵢ + 1) / 3` prime.
* `no_three_mul_two_scaled_cyclotomic`: `Φ₃(x) = 3 (Φ₃(3 k₁ + 1) / 3) (Φ₃(3 k₂ + 1) / 3)` has no
  solution with `k₁, k₂ ≥ 1` and each `Φ₃(3 kᵢ + 1) / 3` prime.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.OddPerfectPrimeMultiplicity

/-! ## Third cyclotomic polynomial on `ℕ` and `ℤ` -/

/-- The third cyclotomic polynomial `Φ₃(x) = x² + x + 1` on `ℕ`. -/
def cyclotomicThreeNat (x : ℕ) : ℕ := x ^ 2 + x + 1

/-- The third cyclotomic polynomial `Φ₃(x) = x² + x + 1` on `ℤ`. -/
def cyclotomicThree (x : ℤ) : ℤ := x ^ 2 + x + 1

theorem cyclotomicThree_natCast (x : ℕ) :
    cyclotomicThree (x : ℤ) = (cyclotomicThreeNat x : ℤ) := by
  unfold cyclotomicThree cyclotomicThreeNat
  push_cast
  ring

theorem cyclotomicThreeNat_pos (x : ℕ) : 0 < cyclotomicThreeNat x := by
  unfold cyclotomicThreeNat
  omega

theorem cyclotomicThreeNat_odd (x : ℕ) : Odd (cyclotomicThreeNat x) := by
  unfold cyclotomicThreeNat
  rcases Nat.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨2 * k ^ 2 + k, ?_⟩
    ring
  · refine ⟨2 * k ^ 2 + 3 * k + 1, ?_⟩
    ring

theorem cyclotomicThreeNat_inj {x y : ℕ}
    (h : cyclotomicThreeNat x = cyclotomicThreeNat y) : x = y := by
  unfold cyclotomicThreeNat at h
  nlinarith

theorem cyclotomicThreeNat_ne_sq {x y : ℕ} (hx : 1 ≤ x) :
    cyclotomicThreeNat x ≠ y ^ 2 := by
  intro h
  unfold cyclotomicThreeNat at h
  have h1 : (2 * x + 1) ^ 2 < (2 * y) ^ 2 := by nlinarith
  have h2 : (2 * y) ^ 2 < (2 * x + 2) ^ 2 := by nlinarith
  have h3 : 2 * x + 1 < 2 * y := by
    by_contra hle; push Not at hle; nlinarith
  have h4 : 2 * y < 2 * x + 2 := by
    by_contra hge; push Not at hge; nlinarith
  omega

theorem three_dvd_cyclotomicThreeNat_iff (x : ℕ) :
    3 ∣ cyclotomicThreeNat x ↔ x % 3 = 1 := by
  unfold cyclotomicThreeNat
  have hmod : (x ^ 2 + x + 1) % 3 = ((x % 3) ^ 2 + (x % 3) + 1) % 3 := by
    have hx : x = 3 * (x / 3) + x % 3 := (Nat.div_add_mod x 3).symm
    conv_lhs => rw [hx]
    have hrew : (3 * (x / 3) + x % 3) ^ 2 + (3 * (x / 3) + x % 3) + 1 =
        3 * (3 * (x / 3) ^ 2 + 2 * (x / 3) * (x % 3) + (x / 3)) +
          ((x % 3) ^ 2 + (x % 3) + 1) := by ring
    rw [hrew, Nat.mul_add_mod]
  rw [Nat.dvd_iff_mod_eq_zero, hmod]
  have hlt : x % 3 < 3 := Nat.mod_lt x (by decide)
  interval_cases (x % 3) <;> decide

theorem nine_not_dvd_cyclotomicThreeNat (x : ℕ) :
    ¬ (9 ∣ cyclotomicThreeNat x) := by
  unfold cyclotomicThreeNat
  have hmod : (x ^ 2 + x + 1) % 9 = ((x % 9) ^ 2 + (x % 9) + 1) % 9 := by
    have hx : x = 9 * (x / 9) + x % 9 := (Nat.div_add_mod x 9).symm
    conv_lhs => rw [hx]
    have hrew : (9 * (x / 9) + x % 9) ^ 2 + (9 * (x / 9) + x % 9) + 1 =
        9 * (9 * (x / 9) ^ 2 + 2 * (x / 9) * (x % 9) + (x / 9)) +
          ((x % 9) ^ 2 + (x % 9) + 1) := by ring
    rw [hrew, Nat.mul_add_mod]
  rw [Nat.dvd_iff_mod_eq_zero, hmod]
  have hlt : x % 9 < 9 := Nat.mod_lt x (by decide)
  interval_cases (x % 9) <;> decide

/-- Every prime divisor `q` of `Φ₃(x) = x² + x + 1` is either `3` or congruent to `1 (mod 3)`. -/
theorem prime_dvd_cyclotomicThreeNat_mod_three {q x : ℕ}
    (hq : Nat.Prime q) (hdvd : q ∣ cyclotomicThreeNat x) :
    q = 3 ∨ q % 3 = 1 := by
  by_cases hq3 : q = 3
  · exact Or.inl hq3
  · right
    have hq_odd : q ≠ 2 := by
      intro hq2
      subst hq2
      rcases cyclotomicThreeNat_odd x with ⟨k, hk⟩
      omega
    have hq_gt : 3 < q := by
      have hge := hq.two_le
      omega
    by_contra hmod
    have hq_mod : q % 3 = 2 := by
      have h0 : q % 3 ≠ 0 := by
        intro h0
        have hd3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
        have hq3' : q = 3 := (hq.dvd_iff_eq (by decide)).mp hd3
        exact hq3 hq3'
      omega
    have hqm1 : q - 1 = 3 * ((q - 1) / 3) + 1 := by omega
    have : Fact q.Prime := ⟨hq⟩
    let u : ZMod q := (x : ZMod q)
    have hzero : u ^ 2 + u + 1 = 0 := by
      have hcast : ((cyclotomicThreeNat x : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff (cyclotomicThreeNat x) q).mpr hdvd
      unfold cyclotomicThreeNat at hcast
      push_cast at hcast
      exact hcast
    have hu_cube : u ^ 3 = 1 := by
      have hsub : u ^ 3 - 1 = (u - 1) * (u ^ 2 + u + 1) := by ring
      rw [hzero, mul_zero] at hsub
      exact sub_eq_zero.mp hsub
    have hu_ne : u ≠ 0 := by
      intro hu0
      rw [hu0] at hzero
      norm_num at hzero
    have hfermat : u ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu_ne
    rw [hqm1, pow_add, pow_mul, hu_cube, one_pow, one_mul, pow_one] at hfermat
    rw [hfermat] at hzero
    have hthree : ((3 : ℕ) : ZMod q) = 0 := by
      have h3eq : ((3 : ℕ) : ZMod q) = (1 : ZMod q) ^ 2 + 1 + 1 := by norm_num
      rw [h3eq]
      exact hzero
    have hqd3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp hthree
    have hle : q ≤ 3 := Nat.le_of_dvd (by decide) hqd3
    omega

/-! ## Self-contained Euclidean arithmetic in the Eisenstein integers `ℤ[ζ₆]` -/

/-- An element `re + im · ζ₆` of the Eisenstein integer ring `ℤ[ζ₆]`, where `ζ₆² = ζ₆ - 1`. -/
@[ext]
structure EisensteinInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace EisensteinInt

def zero : EisensteinInt := ⟨0, 0⟩
def one : EisensteinInt := ⟨1, 0⟩
def ofInt (n : ℤ) : EisensteinInt := ⟨n, 0⟩
def add (z w : EisensteinInt) : EisensteinInt := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : EisensteinInt) : EisensteinInt := ⟨-z.re, -z.im⟩
def sub (z w : EisensteinInt) : EisensteinInt := ⟨z.re - w.re, z.im - w.im⟩

def mul (z w : EisensteinInt) : EisensteinInt :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re + z.im * w.im⟩

/-- Complex conjugation `a + b ζ₆ ↦ (a + b) - b ζ₆` (since `ζ₆⁻¹ = 1 - ζ₆`). -/
def conj (z : EisensteinInt) : EisensteinInt := ⟨z.re + z.im, -z.im⟩

/-- Algebraic norm `N(a + b ζ₆) = a² + a b + b²`. -/
def norm (z : EisensteinInt) : ℤ := z.re ^ 2 + z.re * z.im + z.im ^ 2

/-- Divisibility in `EisensteinInt`. -/
def Dvd (α β : EisensteinInt) : Prop := ∃ γ : EisensteinInt, β = mul α γ

theorem mul_comm (z w : EisensteinInt) : mul z w = mul w z := by
  ext <;> dsimp [mul] <;> ring

theorem mul_assoc (a b c : EisensteinInt) : mul (mul a b) c = mul a (mul b c) := by
  ext <;> dsimp [mul] <;> ring

theorem one_mul (z : EisensteinInt) : mul one z = z := by
  ext <;> dsimp [mul, one] <;> ring

theorem mul_one (z : EisensteinInt) : mul z one = z := by
  ext <;> dsimp [mul, one] <;> ring

theorem mul_add (a b c : EisensteinInt) : mul a (add b c) = add (mul a b) (mul a c) := by
  ext <;> dsimp [mul, add] <;> ring

theorem add_mul (a b c : EisensteinInt) : mul (add a b) c = add (mul a c) (mul b c) := by
  ext <;> dsimp [mul, add] <;> ring

theorem conj_conj (z : EisensteinInt) : conj (conj z) = z := by
  ext <;> dsimp [conj] <;> ring

theorem conj_mul (z w : EisensteinInt) : conj (mul z w) = mul (conj z) (conj w) := by
  ext <;> dsimp [conj, mul] <;> ring

theorem four_mul_norm (z : EisensteinInt) :
    4 * norm z = (2 * z.re + z.im) ^ 2 + 3 * z.im ^ 2 := by
  dsimp [norm]
  ring

theorem norm_nonneg (z : EisensteinInt) : 0 ≤ norm z := by
  have h := four_mul_norm z
  nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]

theorem norm_eq_zero_iff (z : EisensteinInt) : norm z = 0 ↔ z = zero := by
  constructor
  · intro h
    have h4 := four_mul_norm z
    rw [h] at h4
    have him : z.im = 0 := by nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
    have hre : z.re = 0 := by nlinarith [sq_nonneg (2 * z.re + z.im)]
    ext <;> simp [zero, hre, him]
  · rintro rfl
    rfl

theorem norm_conj (z : EisensteinInt) : norm (conj z) = norm z := by
  dsimp [norm, conj]
  ring

theorem norm_mul (z w : EisensteinInt) : norm (mul z w) = norm z * norm w := by
  dsimp [norm, mul]
  ring

theorem mul_conj (z : EisensteinInt) : mul z (conj z) = ofInt (norm z) := by
  ext <;> dsimp [mul, conj, norm, ofInt] <;> ring

theorem ofInt_mul_ofInt (a b : ℤ) : mul (ofInt a) (ofInt b) = ofInt (a * b) := by
  ext <;> dsimp [mul, ofInt] <;> ring

private lemma sq_le_one_cases {t : ℤ} (h : t ^ 2 ≤ 1) : t = 0 ∨ t = 1 ∨ t = -1 := by
  have hlo : -1 ≤ t := by
    by_contra hlt; push Not at hlt; nlinarith
  have hhi : t ≤ 1 := by
    by_contra hgt; push Not at hgt; nlinarith
  omega

theorem norm_eq_one_cases {u : EisensteinInt} (hu : norm u = 1) :
    u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨1, -1⟩ ∨ u = ⟨-1, 1⟩ := by
  have h4 := four_mul_norm u
  rw [hu] at h4
  have him_sq : u.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * u.re + u.im)]
  rcases sq_le_one_cases him_sq with him | him | him
  · rw [him] at h4
    have hsq : u.re ^ 2 = 1 := by nlinarith
    rcases sq_le_one_cases (by linarith : u.re ^ 2 ≤ 1) with hre | hre | hre
    · exfalso; rw [hre] at hsq; norm_num at hsq
    · left; ext <;> simp [hre, him]
    · right; left; ext <;> simp [hre, him]
  · rw [him] at h4
    have hsq : (2 * u.re + 1) ^ 2 = 1 := by nlinarith
    rcases sq_le_one_cases (by linarith : (2 * u.re + 1) ^ 2 ≤ 1) with h2 | h2 | h2
    · exfalso; rw [h2] at hsq; norm_num at hsq
    · right; right; left; ext <;> dsimp <;> omega
    · right; right; right; right; right; ext <;> dsimp <;> omega
  · rw [him] at h4
    have hsq : (2 * u.re - 1) ^ 2 = 1 := by nlinarith
    rcases sq_le_one_cases (by linarith : (2 * u.re - 1) ^ 2 ≤ 1) with h2 | h2 | h2
    · exfalso; rw [h2] at hsq; norm_num at hsq
    · right; right; right; right; left; ext <;> dsimp <;> omega
    · right; right; right; left; ext <;> dsimp <;> omega

/-- **Hansen–Nielsen Lemma 2.1**: Every unit multiple of `x + ζ₆` or its conjugate `(x + 1) - ζ₆`
satisfies `m = ±1`, `n = ±1`, or `m + n = ±1`. -/
theorem linear_coeff_of_unit_mul {u w : EisensteinInt} {x : ℤ}
    (hu : norm u = 1)
    (hw : w = mul u ⟨x, 1⟩ ∨ w = mul u ⟨x + 1, -1⟩) :
    w.re = 1 ∨ w.re = -1 ∨ w.im = 1 ∨ w.im = -1 ∨
      w.re + w.im = 1 ∨ w.re + w.im = -1 := by
  rcases norm_eq_one_cases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hw with rfl | rfl <;>
    dsimp [mul] <;> omega

/-- Nearest-integer quotient `(2 A + d) / (2 d)` producing remainder `|2 r| ≤ d`. -/
private lemma exists_centered_rem (A d : ℤ) (hd : 0 < d) :
    ∃ q : ℤ, -d ≤ 2 * (A - q * d) ∧ 2 * (A - q * d) ≤ d := by
  have hd2 : (0 : ℤ) < 2 * d := by omega
  let q := (2 * A + d) / (2 * d)
  have hdiv : (2 * d) * q + (2 * A + d) % (2 * d) = 2 * A + d :=
    Int.mul_ediv_add_emod (2 * A + d) (2 * d)
  have hrel : 2 * (A - q * d) = (2 * A + d) % (2 * d) - d := by linarith
  have hmod_lt : (2 * A + d) % (2 * d) < 2 * d := Int.emod_lt_of_pos (2 * A + d) hd2
  have hmod_nn : 0 ≤ (2 * A + d) % (2 * d) := Int.emod_nonneg (2 * A + d) (by omega)
  exact ⟨q, by linarith, by linarith⟩

/-- Euclidean division in `ℤ[ζ₆]`: for `β ≠ 0`, every `α` has `α = q β + r` with `norm r < norm β`. -/
theorem exists_div_mod (α β : EisensteinInt) (hβ : β ≠ zero) :
    ∃ q r : EisensteinInt, α = add (mul q β) r ∧ norm r < norm β := by
  have hd_pos : 0 < norm β := by
    have hnn := norm_nonneg β
    have hne : norm β ≠ 0 := fun h0 => hβ ((norm_eq_zero_iff β).mp h0)
    omega
  let d := norm β
  let γ := mul α (conj β)
  rcases exists_centered_rem γ.re d hd_pos with ⟨q₁, h₁_lo, h₁_hi⟩
  rcases exists_centered_rem γ.im d hd_pos with ⟨q₂, h₂_lo, h₂_hi⟩
  let q : EisensteinInt := ⟨q₁, q₂⟩
  let r : EisensteinInt := sub α (mul q β)
  refine ⟨q, r, ?_, ?_⟩
  · ext <;> dsimp [r, add, sub] <;> ring
  · have hrem_conj : mul r (conj β) = ⟨γ.re - q₁ * d, γ.im - q₂ * d⟩ := by
      have h1 : mul (sub α (mul q β)) (conj β) =
          sub (mul α (conj β)) (mul q (mul β (conj β))) := by
        ext <;> dsimp [mul, sub] <;> ring
      rw [h1, mul_conj]
      ext <;> dsimp [γ, q, d, sub, mul, ofInt] <;> ring
    have hnorm_prod : norm (mul r (conj β)) = norm r * d := by
      rw [norm_mul, norm_conj]
    rw [hrem_conj] at hnorm_prod
    set x := 2 * (γ.re - q₁ * d)
    set y := 2 * (γ.im - q₂ * d)
    have hx_sq : x ^ 2 ≤ d ^ 2 := by nlinarith
    have hy_sq : y ^ 2 ≤ d ^ 2 := by nlinarith
    have hxy : x * y ≤ d ^ 2 := by
      have hnonneg : 0 ≤ (d - x) * (d + y) + (d + x) * (d - y) :=
        add_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg (by linarith) (by linarith))
      nlinarith
    have hquad : 4 * norm ⟨γ.re - q₁ * d, γ.im - q₂ * d⟩ = x ^ 2 + x * y + y ^ 2 := by
      dsimp [norm, x, y]
      ring
    have hlt4 : 4 * (norm r * d) < 4 * (d * d) := by
      rw [← hnorm_prod, hquad]
      nlinarith
    nlinarith

/-- Euclid's Lemma for prime-norm elements in `ℤ[ζ₆]`: if `norm π = p` is a prime integer and
`π` divides `α · β`, then `π` divides `α` or `π` divides `β`. -/
theorem prime_norm_dvd_mul {π α β : EisensteinInt} {p : ℕ}
    (hp : Nat.Prime p) (hπ : norm π = (p : ℤ)) (hdvd : Dvd π (mul α β)) :
    Dvd π α ∨ Dvd π β := by
  classical
  by_cases hα : Dvd π α
  · exact Or.inl hα
  · right
    let P : ℕ → Prop := fun k =>
      0 < k ∧ ∃ u v : EisensteinInt, norm (add (mul u π) (mul v α)) = (k : ℤ)
    have hP_ex : ∃ k : ℕ, P k := by
      refine ⟨p, hp.pos, one, zero, ?_⟩
      have hrew : add (mul one π) (mul zero α) = π := by
        ext <;> dsimp [add, mul, one, zero] <;> ring
      rw [hrew, hπ]
    have hmin_ex : ∃ k₀ : ℕ, P k₀ ∧ ∀ m : ℕ, m < k₀ → ¬ P m :=
      ⟨Nat.find hP_ex, Nat.find_spec hP_ex, fun _ hm => Nat.find_min hP_ex hm⟩
    rcases hmin_ex with ⟨k₀, ⟨hk₀_pos, u₀, v₀, hδ_norm⟩, hk₀_min⟩
    let δ : EisensteinInt := add (mul u₀ π) (mul v₀ α)
    have hδ_ne : δ ≠ zero := by
      intro h0
      have hn0 : norm δ = 0 := (norm_eq_zero_iff δ).mpr h0
      change norm δ = (k₀ : ℤ) at hδ_norm
      omega
    have hδ_dvd_lin : ∀ u v : EisensteinInt, Dvd δ (add (mul u π) (mul v α)) := by
      intro u v
      let ξ := add (mul u π) (mul v α)
      rcases exists_div_mod ξ δ hδ_ne with ⟨q, r, hξ, hr_lt⟩
      have hr_comb : r = add (mul (sub u (mul q u₀)) π) (mul (sub v (mul q v₀)) α) := by
        ext
        · have hre := congr_arg EisensteinInt.re hξ
          dsimp [ξ, δ, add, sub, mul] at hre ⊢
          linarith
        · have him := congr_arg EisensteinInt.im hξ
          dsimp [ξ, δ, add, sub, mul] at him ⊢
          linarith
      by_cases hr0 : r = zero
      · refine ⟨q, ?_⟩
        change ξ = mul δ q
        rw [hξ, hr0, mul_comm]
        ext <;> dsimp [add, zero] <;> ring
      · have hr_pos : 0 < norm r := by
          have hnn := norm_nonneg r
          have hne := mt (norm_eq_zero_iff r).mp hr0
          omega
        let kr : ℕ := (norm r).toNat
        have hkr_eq : (kr : ℤ) = norm r := Int.toNat_of_nonneg (le_of_lt hr_pos)
        have hkr_pos : 0 < kr := by omega
        have hkr_lt : kr < k₀ := by
          change norm r < norm δ at hr_lt
          change norm δ = (k₀ : ℤ) at hδ_norm
          omega
        have hP_kr : P kr := ⟨hkr_pos, sub u (mul q u₀), sub v (mul q v₀), by
          rw [← hr_comb, hkr_eq]⟩
        exact False.elim (hk₀_min kr hkr_lt hP_kr)
    have hδ_π : Dvd δ π := by
      have h := hδ_dvd_lin one zero
      have hrew : add (mul one π) (mul zero α) = π := by
        ext <;> dsimp [add, mul, one, zero] <;> ring
      rwa [hrew] at h
    have hδ_α : Dvd δ α := by
      have h := hδ_dvd_lin zero one
      have hrew : add (mul zero π) (mul one α) = α := by
        ext <;> dsimp [add, mul, one, zero] <;> ring
      rwa [hrew] at h
    rcases hδ_π with ⟨η, hπ_eq⟩
    have hp_prod : (p : ℤ) = (k₀ : ℤ) * norm η := by
      have hn := congr_arg norm hπ_eq
      rw [hπ, norm_mul] at hn
      change norm δ = (k₀ : ℤ) at hδ_norm
      rw [hδ_norm] at hn
      exact hn
    have hη_nn : 0 ≤ norm η := norm_nonneg η
    let mη : ℕ := (norm η).toNat
    have hmη : (mη : ℤ) = norm η := Int.toNat_of_nonneg hη_nn
    have hp_nat : p = k₀ * mη := by
      have hcast : (p : ℤ) = ((k₀ * mη : ℕ) : ℤ) := by
        push_cast; rw [hmη]; exact hp_prod
      exact Int.ofNat.inj hcast
    have hk₀_dvd : k₀ ∣ p := ⟨mη, hp_nat⟩
    rcases hp.eq_one_or_self_of_dvd k₀ hk₀_dvd with hk1 | hkp
    · have hδ1 : norm δ = 1 := by
        change norm δ = (k₀ : ℤ) at hδ_norm
        rw [hk1] at hδ_norm
        exact hδ_norm
      rcases hdvd with ⟨γ, hαβ⟩
      refine ⟨mul (conj δ) (add (mul u₀ β) (mul v₀ γ)), ?_⟩
      have hlin : mul δ β = mul π (add (mul u₀ β) (mul v₀ γ)) := by
        have hδ_def : δ = add (mul u₀ π) (mul v₀ α) := rfl
        rw [hδ_def]
        have hstep : mul (add (mul u₀ π) (mul v₀ α)) β =
            add (mul π (mul u₀ β)) (mul v₀ (mul α β)) := by
          ext <;> dsimp [add, mul] <;> ring
        rw [hstep, hαβ, mul_add]
        rw [← mul_assoc π v₀ γ, mul_comm π v₀, mul_assoc v₀ π γ]
      have hmul_c : mul (conj δ) (mul δ β) = β := by
        rw [← mul_assoc (conj δ) δ β, mul_comm (conj δ) δ, mul_conj, hδ1]
        ext <;> dsimp [mul, ofInt] <;> ring
      calc β = mul (conj δ) (mul δ β) := hmul_c.symm
        _ = mul (conj δ) (mul π (add (mul u₀ β) (mul v₀ γ))) := by rw [hlin]
        _ = mul π (mul (conj δ) (add (mul u₀ β) (mul v₀ γ))) := by
          rw [← mul_assoc (conj δ) π _, mul_comm (conj δ) π, mul_assoc π (conj δ) _]
    · have hmη1 : mη = 1 := by
        rw [hkp] at hp_nat
        nlinarith [hp.pos]
      have hη1 : norm η = 1 := by rw [← hmη, hmη1]; rfl
      rcases hδ_α with ⟨θ, hα_eq⟩
      refine False.elim (hα ⟨mul (conj η) θ, ?_⟩)
      have h1 : mul π (mul (conj η) θ) = mul (mul δ (mul η (conj η))) θ := by
        rw [hπ_eq]
        ext <;> dsimp [mul] <;> ring
      rw [h1, mul_conj, hη1]
      have h2 : mul (mul δ (ofInt 1)) θ = mul δ θ := by
        ext <;> dsimp [mul, ofInt] <;> ring
      rw [h2, ← hα_eq]

/-- Single-factor peeling in `ℤ[ζ₆]`: if `norm π = p` is prime and `norm α = p · rest`, then `α`
factors as `φ · β` for `φ ∈ {π, conj π}` with `norm β = rest`. -/
theorem peel_prime_norm_factor {α π : EisensteinInt} {p : ℕ} {rest : ℤ}
    (hp : Nat.Prime p) (hπ : norm π = (p : ℤ)) (hα : norm α = (p : ℤ) * rest) :
    ∃ φ β : EisensteinInt, (φ = π ∨ φ = conj π) ∧ α = mul φ β ∧ norm β = rest := by
  have hdvd_prod : Dvd π (mul α (conj α)) := by
    refine ⟨mul (conj π) (ofInt rest), ?_⟩
    rw [mul_conj, hα]
    have h1 : mul π (mul (conj π) (ofInt rest)) = mul (mul π (conj π)) (ofInt rest) := by
      ext <;> dsimp [mul] <;> ring
    rw [h1, mul_conj, hπ, ofInt_mul_ofInt]
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  rcases prime_norm_dvd_mul hp hπ hdvd_prod with ⟨β, hβ⟩ | ⟨γ, hγ⟩
  · refine ⟨π, β, Or.inl rfl, hβ, ?_⟩
    have hn := congr_arg norm hβ
    rw [hα, norm_mul, hπ] at hn
    nlinarith
  · refine ⟨conj π, conj γ, Or.inr rfl, ?_, ?_⟩
    · have hc := congr_arg conj hγ
      rwa [conj_conj, conj_mul] at hc
    · have hn := congr_arg norm hγ
      rw [norm_conj, hα, norm_mul, hπ, ← norm_conj γ] at hn
      nlinarith

end EisensteinInt

/-! ## General two-factor and three-factor Eisenstein peeling wrappers -/

namespace EisensteinInt

theorem conj_linear_eq_unit_mul_swap (a : ℤ) :
    conj ⟨a, 1⟩ = mul ⟨1, -1⟩ ⟨1, a⟩ := by
  ext <;> dsimp [conj, mul] <;> ring

theorem absorb_unit_left {w u v : EisensteinInt} {x : ℤ}
    (hu : norm u = 1) (hv : norm v = 1)
    (hw : mul u w = mul v ⟨x, 1⟩ ∨ mul u w = mul v ⟨x + 1, -1⟩) :
    ∃ v' : EisensteinInt, norm v' = 1 ∧
      (w = mul v' ⟨x, 1⟩ ∨ w = mul v' ⟨x + 1, -1⟩) := by
  have hcancel : mul (conj u) (mul u w) = w := by
    have h1 : mul (conj u) (mul u w) = mul (mul u (conj u)) w := by
      ext <;> dsimp [mul] <;> ring
    rw [h1, mul_conj, hu]
    ext <;> dsimp [mul, ofInt] <;> ring
  refine ⟨mul (conj u) v, ?_, ?_⟩
  · rw [norm_mul, norm_conj, hu, hv, _root_.mul_one]
  · rcases hw with h | h
    · left
      rw [← hcancel, h, mul_assoc]
    · right
      rw [← hcancel, h, mul_assoc]

/-- Two-factor Eisenstein peeling with last factor fixed to `π₂` by conjugation symmetry. -/
theorem two_factor_unit_reduction {π₁ π₂ : EisensteinInt} {p₁ p₂ : ℕ} {x : ℤ}
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (hπ₁ : norm π₁ = (p₁ : ℤ)) (hπ₂ : norm π₂ = (p₂ : ℤ))
    (hx : x ^ 2 + x + 1 = (p₁ : ℤ) * (p₂ : ℤ)) :
    ∃ φ₁ v : EisensteinInt, (φ₁ = π₁ ∨ φ₁ = conj π₁) ∧ norm v = 1 ∧
      (mul φ₁ π₂ = mul v ⟨x, 1⟩ ∨ mul φ₁ π₂ = mul v ⟨x + 1, -1⟩) := by
  have hnorm_x : norm ⟨x, 1⟩ = (p₁ : ℤ) * (p₂ : ℤ) := by
    dsimp [norm]; linarith
  rcases peel_prime_norm_factor hp₁ hπ₁ hnorm_x with ⟨φ₁, β₁, hφ₁, hα₁, hβ₁⟩
  have hβ₁' : norm β₁ = (p₂ : ℤ) * 1 := by linarith
  rcases peel_prime_norm_factor hp₂ hπ₂ hβ₁' with ⟨φ₂, u, hφ₂, hβ₂, hu⟩
  have hprod : mul u (mul φ₁ φ₂) = ⟨x, 1⟩ := by
    rw [hα₁, hβ₂]
    ext <;> dsimp [mul] <;> ring
  have hmul_cu : mul φ₁ φ₂ = mul (conj u) ⟨x, 1⟩ := by
    have hc := congr_arg (mul (conj u)) hprod
    have h1 : mul (conj u) (mul u (mul φ₁ φ₂)) = mul (mul u (conj u)) (mul φ₁ φ₂) := by
      ext <;> dsimp [mul] <;> ring
    rw [h1, mul_conj, hu] at hc
    have h2 : mul (ofInt 1) (mul φ₁ φ₂) = mul φ₁ φ₂ := by
      ext <;> dsimp [mul, ofInt] <;> ring
    rwa [h2] at hc
  rcases hφ₂ with rfl | rfl
  · refine ⟨φ₁, conj u, hφ₁, ?_, Or.inl hmul_cu⟩
    rw [norm_conj, hu]
  · refine ⟨conj φ₁, u, ?_, hu, Or.inr ?_⟩
    · rcases hφ₁ with rfl | rfl
      · exact Or.inr rfl
      · rw [conj_conj]; exact Or.inl rfl
    · have hc := congr_arg conj hmul_cu
      rw [conj_mul, conj_conj, conj_mul, conj_conj] at hc
      exact hc

/-- Three-factor Eisenstein peeling with third factor fixed to `π₃` by conjugation symmetry. -/
theorem three_factor_unit_reduction {π₁ π₂ π₃ : EisensteinInt} {p₁ p₂ p₃ : ℕ} {x : ℤ}
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hp₃ : Nat.Prime p₃)
    (hπ₁ : norm π₁ = (p₁ : ℤ)) (hπ₂ : norm π₂ = (p₂ : ℤ)) (hπ₃ : norm π₃ = (p₃ : ℤ))
    (hx : x ^ 2 + x + 1 = (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ)) :
    ∃ φ₁ φ₂ v : EisensteinInt,
      (φ₁ = π₁ ∨ φ₁ = conj π₁) ∧ (φ₂ = π₂ ∨ φ₂ = conj π₂) ∧ norm v = 1 ∧
      (mul φ₁ (mul φ₂ π₃) = mul v ⟨x, 1⟩ ∨ mul φ₁ (mul φ₂ π₃) = mul v ⟨x + 1, -1⟩) := by
  have hnorm_x : norm ⟨x, 1⟩ = (p₁ : ℤ) * ((p₂ : ℤ) * (p₃ : ℤ)) := by
    dsimp [norm]; linarith
  rcases peel_prime_norm_factor hp₁ hπ₁ hnorm_x with ⟨φ₁, β₁, hφ₁, hα₁, hβ₁⟩
  rcases peel_prime_norm_factor hp₂ hπ₂ hβ₁ with ⟨φ₂, β₂, hφ₂, hα₂, hβ₂⟩
  have hβ₂' : norm β₂ = (p₃ : ℤ) * 1 := by linarith
  rcases peel_prime_norm_factor hp₃ hπ₃ hβ₂' with ⟨φ₃, u, hφ₃, hα₃, hu⟩
  have hprod : mul u (mul φ₁ (mul φ₂ φ₃)) = ⟨x, 1⟩ := by
    rw [hα₁, hα₂, hα₃]
    ext <;> dsimp [mul] <;> ring
  have hmul_cu : mul φ₁ (mul φ₂ φ₃) = mul (conj u) ⟨x, 1⟩ := by
    have hc := congr_arg (mul (conj u)) hprod
    have h1 : mul (conj u) (mul u (mul φ₁ (mul φ₂ φ₃))) =
        mul (mul u (conj u)) (mul φ₁ (mul φ₂ φ₃)) := by
      ext <;> dsimp [mul] <;> ring
    rw [h1, mul_conj, hu] at hc
    have h2 : mul (ofInt 1) (mul φ₁ (mul φ₂ φ₃)) = mul φ₁ (mul φ₂ φ₃) := by
      ext <;> dsimp [mul, ofInt] <;> ring
    rwa [h2] at hc
  rcases hφ₃ with rfl | rfl
  · refine ⟨φ₁, φ₂, conj u, hφ₁, hφ₂, ?_, Or.inl hmul_cu⟩
    rw [norm_conj, hu]
  · refine ⟨conj φ₁, conj φ₂, u, ?_, ?_, hu, Or.inr ?_⟩
    · rcases hφ₁ with rfl | rfl
      · exact Or.inr rfl
      · rw [conj_conj]; exact Or.inl rfl
    · rcases hφ₂ with rfl | rfl
      · exact Or.inr rfl
      · rw [conj_conj]; exact Or.inl rfl
    · have hc := congr_arg conj hmul_cu
      rw [conj_mul, conj_mul, conj_conj, conj_mul, conj_conj] at hc
      exact hc

/-- Normalizes a direct factor `φ ∈ {⟨a, 1⟩, conj ⟨a, 1⟩}` to `ψ ∈ {⟨a, 1⟩, ⟨1, a⟩}` up to a unit. -/
theorem normalize_direct_factor {φ : EisensteinInt} {a : ℤ}
    (hφ : φ = ⟨a, 1⟩ ∨ φ = conj ⟨a, 1⟩) :
    ∃ u ψ : EisensteinInt, norm u = 1 ∧ (ψ = ⟨a, 1⟩ ∨ ψ = ⟨1, a⟩) ∧ φ = mul u ψ := by
  rcases hφ with rfl | rfl
  · refine ⟨one, ⟨a, 1⟩, rfl, Or.inl rfl, ?_⟩
    rw [one_mul]
  · refine ⟨⟨1, -1⟩, ⟨1, a⟩, rfl, Or.inr rfl, ?_⟩
    exact conj_linear_eq_unit_mul_swap a

end EisensteinInt

/-! ## Six Diophantine exclusion theorems -/

private lemma not_unit_linear_of_abs_ge_two {m n : ℤ}
    (hm : 2 ≤ m ∨ m ≤ -2) (hn : 2 ≤ n ∨ n ≤ -2) (hmn : 2 ≤ m + n ∨ m + n ≤ -2)
    (h : m = 1 ∨ m = -1 ∨ n = 1 ∨ n = -1 ∨ m + n = 1 ∨ m + n = -1) : False := by
  omega

/-- **Exclusion E-A (`no_double_cyclotomic_odd`)**: `Φ₃(x) = Φ₃(a) Φ₃(b)` has no solution with
`a, b ≥ 3` both odd and `Φ₃(a), Φ₃(b)` prime (cf. Hansen–Nielsen Theorem 3.1). -/
theorem no_double_cyclotomic_odd {x a b : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (ha_odd : Odd a) (hb_odd : Odd b)
    (hpa : Nat.Prime (cyclotomicThreeNat a)) (hpb : Nat.Prime (cyclotomicThreeNat b)) :
    cyclotomicThreeNat x ≠ cyclotomicThreeNat a * cyclotomicThreeNat b := by
  intro heq
  have hx_int : (x : ℤ) ^ 2 + (x : ℤ) + 1 =
      (cyclotomicThreeNat a : ℤ) * (cyclotomicThreeNat b : ℤ) := by
    have hcast : ((x ^ 2 + x + 1 : ℕ) : ℤ) =
        ((cyclotomicThreeNat a * cyclotomicThreeNat b : ℕ) : ℤ) := by
      change ((cyclotomicThreeNat x : ℕ) : ℤ) = _
      exact_mod_cast heq
    push_cast at hcast
    exact hcast
  have hna : EisensteinInt.norm ⟨(a : ℤ), 1⟩ = (cyclotomicThreeNat a : ℤ) := by
    dsimp [EisensteinInt.norm, cyclotomicThreeNat]; ring
  have hnb : EisensteinInt.norm ⟨(b : ℤ), 1⟩ = (cyclotomicThreeNat b : ℤ) := by
    dsimp [EisensteinInt.norm, cyclotomicThreeNat]; ring
  rcases EisensteinInt.two_factor_unit_reduction hpa hpb hna hnb hx_int with
    ⟨φ₁, v, hφ₁, hv, hmul⟩
  rcases EisensteinInt.normalize_direct_factor hφ₁ with ⟨u₁, ψ₁, hu₁, hψ₁, rfl⟩
  have hmul' : EisensteinInt.mul u₁ (EisensteinInt.mul ψ₁ ⟨(b : ℤ), 1⟩) =
      EisensteinInt.mul v ⟨(x : ℤ), 1⟩ ∨
      EisensteinInt.mul u₁ (EisensteinInt.mul ψ₁ ⟨(b : ℤ), 1⟩) =
      EisensteinInt.mul v ⟨(x : ℤ) + 1, -1⟩ := by
    rwa [EisensteinInt.mul_assoc] at hmul
  rcases EisensteinInt.absorb_unit_left hu₁ hv hmul' with ⟨v', hv', hw⟩
  have hlin := EisensteinInt.linear_coeff_of_unit_mul hv' hw
  let ua : ℕ := a - 3
  let ub : ℕ := b - 3
  have ha_z : (a : ℤ) = 3 + (ua : ℤ) := by dsimp [ua]; omega
  have hb_z : (b : ℤ) = 3 + (ub : ℤ) := by dsimp [ub]; omega
  rcases hψ₁ with rfl | rfl
  · dsimp [EisensteinInt.mul] at hlin
    have hre : (8 : ℤ) ≤ (a : ℤ) * b - 1 := by
      have hid : (a : ℤ) * b - 1 = 8 + ((3 * ua + 3 * ub + ua * ub : ℕ) : ℤ) := by
        rw [ha_z, hb_z]; push_cast; ring
      omega
    have him : (7 : ℤ) ≤ (a : ℤ) + b + 1 := by rw [ha_z, hb_z]; omega
    exact not_unit_linear_of_abs_ge_two (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) hlin
  · dsimp [EisensteinInt.mul] at hlin
    have him : (13 : ℤ) ≤ 1 * 1 + (a : ℤ) * b + (a : ℤ) * 1 := by
      have hid : 1 * 1 + (a : ℤ) * b + (a : ℤ) * 1 =
          13 + ((4 * ua + 3 * ub + ua * ub : ℕ) : ℤ) := by
        rw [ha_z, hb_z]; push_cast; ring
      omega
    have hsum : (13 : ℤ) ≤ (1 * (b : ℤ) - (a : ℤ) * 1) + (1 * 1 + (a : ℤ) * b + (a : ℤ) * 1) := by
      have hid : (1 * (b : ℤ) - (a : ℤ) * 1) + (1 * 1 + (a : ℤ) * b + (a : ℤ) * 1) =
          13 + ((3 * ua + 4 * ub + ua * ub : ℕ) : ℤ) := by
        rw [ha_z, hb_z]; push_cast; ring
      omega
    have hre_cases : 1 * (b : ℤ) - (a : ℤ) * 1 = 1 ∨ 1 * (b : ℤ) - (a : ℤ) * 1 = -1 := by omega
    rcases ha_odd with ⟨ka, rfl⟩
    rcases hb_odd with ⟨kb, rfl⟩
    push_cast at hre_cases
    omega

/-- **Exclusion E-B (`no_three_mul_double_cyclotomic_ge_five`)**: `Φ₃(x) = 3 Φ₃(a) Φ₃(b)` has no
solution with `a, b ≥ 5` and `Φ₃(a), Φ₃(b)` prime. -/
theorem no_three_mul_double_cyclotomic_ge_five {x a b : ℕ}
    (ha : 5 ≤ a) (hb : 5 ≤ b)
    (hpa : Nat.Prime (cyclotomicThreeNat a)) (hpb : Nat.Prime (cyclotomicThreeNat b)) :
    cyclotomicThreeNat x ≠ 3 * cyclotomicThreeNat a * cyclotomicThreeNat b := by
  intro heq
  have hx_int : (x : ℤ) ^ 2 + (x : ℤ) + 1 =
      (cyclotomicThreeNat a : ℤ) * (cyclotomicThreeNat b : ℤ) * ((3 : ℕ) : ℤ) := by
    have hcast : ((x ^ 2 + x + 1 : ℕ) : ℤ) =
        ((3 * cyclotomicThreeNat a * cyclotomicThreeNat b : ℕ) : ℤ) := by
      change ((cyclotomicThreeNat x : ℕ) : ℤ) = _
      exact_mod_cast heq
    push_cast at hcast ⊢
    linarith
  have hp3 : Nat.Prime 3 := by decide
  have hna : EisensteinInt.norm ⟨(a : ℤ), 1⟩ = (cyclotomicThreeNat a : ℤ) := by
    dsimp [EisensteinInt.norm, cyclotomicThreeNat]; ring
  have hnb : EisensteinInt.norm ⟨(b : ℤ), 1⟩ = (cyclotomicThreeNat b : ℤ) := by
    dsimp [EisensteinInt.norm, cyclotomicThreeNat]; ring
  have hn3 : EisensteinInt.norm ⟨1, 1⟩ = ((3 : ℕ) : ℤ) := rfl
  rcases EisensteinInt.three_factor_unit_reduction hpa hpb hp3 hna hnb hn3 hx_int with
    ⟨φ₁, φ₂, v, hφ₁, hφ₂, hv, hmul⟩
  rcases EisensteinInt.normalize_direct_factor hφ₁ with ⟨u₁, ψ₁, hu₁, hψ₁, rfl⟩
  rcases EisensteinInt.normalize_direct_factor hφ₂ with ⟨u₂, ψ₂, hu₂, hψ₂, rfl⟩
  have hrew : EisensteinInt.mul (EisensteinInt.mul u₁ ψ₁)
      (EisensteinInt.mul (EisensteinInt.mul u₂ ψ₂) ⟨1, 1⟩) =
      EisensteinInt.mul (EisensteinInt.mul u₁ u₂)
        (EisensteinInt.mul ψ₁ (EisensteinInt.mul ψ₂ ⟨1, 1⟩)) := by
    ext <;> dsimp [EisensteinInt.mul] <;> ring
  rw [hrew] at hmul
  have hu12 : EisensteinInt.norm (EisensteinInt.mul u₁ u₂) = 1 := by
    rw [EisensteinInt.norm_mul, hu₁, hu₂, mul_one]
  rcases EisensteinInt.absorb_unit_left hu12 hv hmul with ⟨v', hv', hw⟩
  have hlin := EisensteinInt.linear_coeff_of_unit_mul hv' hw
  let u : ℕ := a - 5
  let vb : ℕ := b - 5
  have ha_z : (a : ℤ) = 5 + (u : ℤ) := by dsimp [u]; omega
  have hb_z : (b : ℤ) = 5 + (vb : ℤ) := by dsimp [vb]; omega
  let w := EisensteinInt.mul ψ₁ (EisensteinInt.mul ψ₂ ⟨1, 1⟩)
  change w.re = 1 ∨ w.re = -1 ∨ w.im = 1 ∨ w.im = -1 ∨ w.re + w.im = 1 ∨ w.re + w.im = -1 at hlin
  rcases hψ₁ with rfl | rfl <;> rcases hψ₂ with rfl | rfl
  · have h1 : w.re = 13 + ((u * vb + 4 * u + 4 * vb : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.mul]; rw [ha_z, hb_z]; ring
    have h2 : w.im = 46 + ((u * vb + 7 * u + 7 * vb : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.mul]; rw [ha_z, hb_z]; ring
    exact not_unit_linear_of_abs_ge_two (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) hlin
  · have h1 : w.re = -(31 + ((u * vb + 4 * u + 7 * vb : ℕ) : ℤ)) := by
      dsimp [w, EisensteinInt.mul]; rw [ha_z, hb_z]; ring
    have h2 : w.im = 62 + ((2 * u * vb + 11 * u + 11 * vb : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.mul]; rw [ha_z, hb_z]; ring
    have h3 : w.re + w.im = 31 + ((u * vb + 7 * u + 4 * vb : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.mul]; rw [ha_z, hb_z]; ring
    exact not_unit_linear_of_abs_ge_two (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) hlin
  · have h1 : w.re = -(31 + ((u * vb + 7 * u + 4 * vb : ℕ) : ℤ)) := by
      dsimp [w, EisensteinInt.mul]; rw [ha_z, hb_z]; ring
    have h2 : w.im = 62 + ((2 * u * vb + 11 * u + 11 * vb : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.mul]; rw [ha_z, hb_z]; ring
    have h3 : w.re + w.im = 31 + ((u * vb + 4 * u + 7 * vb : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.mul]; rw [ha_z, hb_z]; ring
    exact not_unit_linear_of_abs_ge_two (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) hlin
  · have h1 : w.re = -(59 + ((2 * u * vb + 11 * u + 11 * vb : ℕ) : ℤ)) := by
      dsimp [w, EisensteinInt.mul]; rw [ha_z, hb_z]; ring
    have h2 : w.im = 46 + ((u * vb + 7 * u + 7 * vb : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.mul]; rw [ha_z, hb_z]; ring
    have h3 : w.re + w.im = -(13 + ((u * vb + 4 * u + 4 * vb : ℕ) : ℤ)) := by
      dsimp [w, EisensteinInt.mul]; rw [ha_z, hb_z]; ring
    exact not_unit_linear_of_abs_ge_two (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) hlin

/-- **Exclusion E-C (`no_triple_cyclotomic_odd_primes`)**: `Φ₃(x) = Φ₃(a) Φ₃(b) Φ₃(c)` has no
solution when `x` is odd, `a, b, c ≥ 3` are odd primes, and `Φ₃(a), Φ₃(b), Φ₃(c)` are prime
(Hansen–Nielsen, *Integers* 22 (2022), #A71, Proposition 4.3). -/
theorem no_triple_cyclotomic_odd_primes {x a b c : ℕ}
    (hx_odd : Odd x)
    (ha_prime : Nat.Prime a) (hb_prime : Nat.Prime b) (hc_prime : Nat.Prime c)
    (ha3 : 3 ≤ a) (hb3 : 3 ≤ b) (hc3 : 3 ≤ c)
    (hpa : Nat.Prime (cyclotomicThreeNat a))
    (hpb : Nat.Prime (cyclotomicThreeNat b))
    (hpc : Nat.Prime (cyclotomicThreeNat c)) :
    cyclotomicThreeNat x ≠
      cyclotomicThreeNat a * cyclotomicThreeNat b * cyclotomicThreeNat c := by
  intro heq
  have hx_int : (x : ℤ) ^ 2 + (x : ℤ) + 1 =
      (cyclotomicThreeNat a : ℤ) * (cyclotomicThreeNat b : ℤ) * (cyclotomicThreeNat c : ℤ) := by
    have hcast : ((x ^ 2 + x + 1 : ℕ) : ℤ) =
        ((cyclotomicThreeNat a * cyclotomicThreeNat b * cyclotomicThreeNat c : ℕ) : ℤ) := by
      change ((cyclotomicThreeNat x : ℕ) : ℤ) = _
      exact_mod_cast heq
    push_cast at hcast
    exact hcast
  have hna : EisensteinInt.norm ⟨(a : ℤ), 1⟩ = (cyclotomicThreeNat a : ℤ) := by
    dsimp [EisensteinInt.norm, cyclotomicThreeNat]; ring
  have hnb : EisensteinInt.norm ⟨(b : ℤ), 1⟩ = (cyclotomicThreeNat b : ℤ) := by
    dsimp [EisensteinInt.norm, cyclotomicThreeNat]; ring
  have hnc : EisensteinInt.norm ⟨(c : ℤ), 1⟩ = (cyclotomicThreeNat c : ℤ) := by
    dsimp [EisensteinInt.norm, cyclotomicThreeNat]; ring
  rcases EisensteinInt.three_factor_unit_reduction hpa hpb hpc hna hnb hnc hx_int with
    ⟨φ₁, φ₂, v, hφ₁, hφ₂, hv, hmul⟩
  rcases EisensteinInt.normalize_direct_factor hφ₁ with ⟨u₁, ψ₁, hu₁, hψ₁, rfl⟩
  rcases EisensteinInt.normalize_direct_factor hφ₂ with ⟨u₂, ψ₂, hu₂, hψ₂, rfl⟩
  have hrew : EisensteinInt.mul (EisensteinInt.mul u₁ ψ₁)
      (EisensteinInt.mul (EisensteinInt.mul u₂ ψ₂) ⟨(c : ℤ), 1⟩) =
      EisensteinInt.mul (EisensteinInt.mul u₁ u₂)
        (EisensteinInt.mul ψ₁ (EisensteinInt.mul ψ₂ ⟨(c : ℤ), 1⟩)) := by
    ext <;> dsimp [EisensteinInt.mul] <;> ring
  rw [hrew] at hmul
  have hu12 : EisensteinInt.norm (EisensteinInt.mul u₁ u₂) = 1 := by
    rw [EisensteinInt.norm_mul, hu₁, hu₂, mul_one]
  rcases EisensteinInt.absorb_unit_left hu12 hv hmul with ⟨v', hv', hw⟩
  let w := EisensteinInt.mul ψ₁ (EisensteinInt.mul ψ₂ ⟨(c : ℤ), 1⟩)
  have hnorm_w : w.norm = (x : ℤ) ^ 2 + (x : ℤ) + 1 := by
    rcases hw with h | h
    · change w = _ at h
      rw [h, EisensteinInt.norm_mul, hv', one_mul]
      dsimp [EisensteinInt.norm]; ring
    · change w = _ at h
      rw [h, EisensteinInt.norm_mul, hv', one_mul]
      dsimp [EisensteinInt.norm]; ring
  have hlin := EisensteinInt.linear_coeff_of_unit_mul hv' hw
  change w.re = 1 ∨ w.re = -1 ∨ w.im = 1 ∨ w.im = -1 ∨ w.re + w.im = 1 ∨ w.re + w.im = -1 at hlin
  have ha_odd : Odd a := ha_prime.odd_of_ne_two (by omega)
  have hb_odd : Odd b := hb_prime.odd_of_ne_two (by omega)
  have hc_odd : Odd c := hc_prime.odd_of_ne_two (by omega)
  have hasym : ∀ (p q r : ℕ), Nat.Prime p → Nat.Prime q → Nat.Prime r →
      Odd p → Odd q → Odd r → 3 ≤ p → 3 ≤ q → 3 ≤ r →
      ∀ (m n : ℤ),
        m ^ 2 + m * n + n ^ 2 = (x : ℤ) ^ 2 + (x : ℤ) + 1 →
        (m = (p : ℤ) * q - p * r - q * r - r - 1 ∧
          n = (p : ℤ) * q * r + p * r + q * r + p + q + 1) →
        (m = 1 ∨ m = -1 ∨ n = 1 ∨ n = -1 ∨ m + n = 1 ∨ m + n = -1) → False := by
    intro p q r hp hq hr hpo hqo hro hp3' hq3' hr3' m n hnm ⟨hm_def, hn_def⟩ hcases
    let up : ℕ := p - 3
    let uq : ℕ := q - 3
    let ur : ℕ := r - 3
    have hpz : (p : ℤ) = 3 + (up : ℤ) := by dsimp [up]; omega
    have hqz : (q : ℤ) = 3 + (uq : ℤ) := by dsimp [uq]; omega
    have hrz : (r : ℤ) = 3 + (ur : ℤ) := by dsimp [ur]; omega
    have hn_ge : 2 ≤ n := by
      have hid : n = 52 +
          ((up * uq * ur + 3 * up * uq + 4 * up * ur + 4 * uq * ur +
            13 * up + 13 * uq + 15 * ur : ℕ) : ℤ) := by
        rw [hn_def, hpz, hqz, hrz]; push_cast; ring
      omega
    have hmn_ge : 2 ≤ m + n := by
      have hid : m + n = 39 +
          ((up * uq * ur + 4 * up * uq + 3 * up * ur + 3 * uq * ur +
            13 * up + 13 * uq + 8 * ur : ℕ) : ℤ) := by
        rw [hm_def, hn_def, hpz, hqz, hrz]; push_cast; ring
      omega
    have hm_cases : m = 1 ∨ m = -1 := by omega
    rcases hm_cases with hm1 | hmn1
    · rw [hm1] at hnm
      have hfactor : ((x : ℤ) - n) * ((x : ℤ) + n + 1) = 0 := by linarith
      have hx_eq_n : (x : ℤ) = n := by
        rcases mul_eq_zero.mp hfactor with hsub | hadd
        · omega
        · omega
      rcases hx_odd with ⟨kx, hkx⟩
      rcases hpo with ⟨kp, hkp⟩
      rcases hqo with ⟨kq, hkq⟩
      rcases hro with ⟨kr, hkr⟩
      have hn_even : ∃ kn : ℤ, n = 2 * kn := by
        rw [hn_def, hkp, hkq, hkr]
        refine ⟨4 * (kp : ℤ) * kq * kr + 2 * kp * kq + 4 * kp * kr + 4 * kq * kr +
            3 * kp + 3 * kq + 3 * kr + 3, ?_⟩
        push_cast; ring
      rcases hn_even with ⟨kn, hkn⟩
      rw [hkx] at hx_eq_n
      push_cast at hx_eq_n
      omega
    · have hdiv_nat : p * q = r * (p + q + 1) := by
        have hz : ((p * q : ℕ) : ℤ) = ((r * (p + q + 1) : ℕ) : ℤ) := by
          push_cast; linarith [hm_def, hmn1]
        exact Int.ofNat.inj hz
      have hrdvd : r ∣ p * q := ⟨p + q + 1, hdiv_nat⟩
      rcases hr.dvd_mul.mp hrdvd with hrp | hrq
      · have heqp : p = r := (hp.dvd_iff_eq hr.ne_one).mp hrp
        subst heqp
        have : p * q < p * (p + q + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      · have heqq : q = r := (hq.dvd_iff_eq hr.ne_one).mp hrq
        subst heqq
        have : p * q < q * (p + q + 1) := by
          calc p * q = q * p := Nat.mul_comm p q
            _ < q * (p + q + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
  rcases hψ₁ with rfl | rfl <;> rcases hψ₂ with rfl | rfl
  · let ua : ℕ := a - 3
    let ub : ℕ := b - 3
    let uc : ℕ := c - 3
    have haz : (a : ℤ) = 3 + (ua : ℤ) := by dsimp [ua]; omega
    have hbz : (b : ℤ) = 3 + (ub : ℤ) := by dsimp [ub]; omega
    have hcz : (c : ℤ) = 3 + (uc : ℤ) := by dsimp [uc]; omega
    have h1 : w.re = 17 +
        ((ua * ub * uc + 3 * ua * ub + 3 * ua * uc + 3 * ub * uc +
          8 * ua + 8 * ub + 8 * uc : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.mul]; rw [haz, hbz, hcz]; ring
    have h2 : w.im = 36 +
        ((ua * ub + ua * uc + ub * uc + 7 * ua + 7 * ub + 7 * uc : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.mul]; rw [haz, hbz, hcz]; ring
    exact not_unit_linear_of_abs_ge_two (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) hlin
  · refine hasym a c b ha_prime hc_prime hb_prime ha_odd hc_odd hb_odd ha3 hc3 hb3
      w.re w.im (by dsimp [EisensteinInt.norm] at hnorm_w; exact hnorm_w) ?_ hlin
    dsimp [w, EisensteinInt.mul]; constructor <;> ring
  · refine hasym b c a hb_prime hc_prime ha_prime hb_odd hc_odd ha_odd hb3 hc3 ha3
      w.re w.im (by dsimp [EisensteinInt.norm] at hnorm_w; exact hnorm_w) ?_ hlin
    dsimp [w, EisensteinInt.mul]; constructor <;> ring
  · let m' : ℤ := (a : ℤ) * b - a * c - b * c - c - 1
    let n' : ℤ := (a : ℤ) * b * c + a * c + b * c + a + b + 1
    have hrel_re : w.re = -m' - n' := by dsimp [w, m', n', EisensteinInt.mul]; ring
    have hrel_im : w.im = n' := by dsimp [w, n', EisensteinInt.mul]; ring
    have hnm' : m' ^ 2 + m' * n' + n' ^ 2 = (x : ℤ) ^ 2 + (x : ℤ) + 1 := by
      dsimp [EisensteinInt.norm] at hnorm_w
      have hid : (-m' - n') ^ 2 + (-m' - n') * n' + n' ^ 2 = m' ^ 2 + m' * n' + n' ^ 2 := by ring
      rw [hrel_re, hrel_im, hid] at hnorm_w
      exact hnorm_w
    have hlin' : m' = 1 ∨ m' = -1 ∨ n' = 1 ∨ n' = -1 ∨ m' + n' = 1 ∨ m' + n' = -1 := by
      rw [hrel_re, hrel_im] at hlin
      omega
    exact hasym a b c ha_prime hb_prime hc_prime ha_odd hb_odd hc_odd ha3 hb3 hc3
      m' n' hnm' ⟨rfl, rfl⟩ hlin'

/-- **Exclusion E-D (`no_two_direct_one_scaled_cyclotomic`)**:
`Φ₃(x) = Φ₃(a) Φ₃(b) (Φ₃(3 k + 1) / 3)` has no solution with `a, b ≥ 5`, `k ≥ 1`, and
`Φ₃(a), Φ₃(b), Φ₃(3 k + 1) / 3` prime. -/
theorem no_two_direct_one_scaled_cyclotomic {x a b k : ℕ}
    (ha : 5 ≤ a) (hb : 5 ≤ b) (hk : 1 ≤ k)
    (hpa : Nat.Prime (cyclotomicThreeNat a))
    (hpb : Nat.Prime (cyclotomicThreeNat b))
    (hpk : Nat.Prime (3 * k ^ 2 + 3 * k + 1)) :
    cyclotomicThreeNat x ≠
      cyclotomicThreeNat a * cyclotomicThreeNat b * (3 * k ^ 2 + 3 * k + 1) := by
  intro heq
  have hx_int : (x : ℤ) ^ 2 + (x : ℤ) + 1 =
      (cyclotomicThreeNat a : ℤ) * (cyclotomicThreeNat b : ℤ) *
        ((3 * k ^ 2 + 3 * k + 1 : ℕ) : ℤ) := by
    have hcast : ((x ^ 2 + x + 1 : ℕ) : ℤ) =
        ((cyclotomicThreeNat a * cyclotomicThreeNat b * (3 * k ^ 2 + 3 * k + 1) : ℕ) : ℤ) := by
      change ((cyclotomicThreeNat x : ℕ) : ℤ) = _
      exact_mod_cast heq
    push_cast at hcast
    exact hcast
  have hna : EisensteinInt.norm ⟨(a : ℤ), 1⟩ = (cyclotomicThreeNat a : ℤ) := by
    dsimp [EisensteinInt.norm, cyclotomicThreeNat]; ring
  have hnb : EisensteinInt.norm ⟨(b : ℤ), 1⟩ = (cyclotomicThreeNat b : ℤ) := by
    dsimp [EisensteinInt.norm, cyclotomicThreeNat]; ring
  have hnk : EisensteinInt.norm ⟨2 * (k : ℤ) + 1, -(k : ℤ)⟩ =
      ((3 * k ^ 2 + 3 * k + 1 : ℕ) : ℤ) := by
    dsimp [EisensteinInt.norm]; ring
  rcases EisensteinInt.three_factor_unit_reduction hpa hpb hpk hna hnb hnk hx_int with
    ⟨φ₁, φ₂, v, hφ₁, hφ₂, hv, hmul⟩
  rcases EisensteinInt.normalize_direct_factor hφ₁ with ⟨u₁, ψ₁, hu₁, hψ₁, rfl⟩
  rcases EisensteinInt.normalize_direct_factor hφ₂ with ⟨u₂, ψ₂, hu₂, hψ₂, rfl⟩
  have hrew : EisensteinInt.mul (EisensteinInt.mul u₁ ψ₁)
      (EisensteinInt.mul (EisensteinInt.mul u₂ ψ₂) ⟨2 * (k : ℤ) + 1, -(k : ℤ)⟩) =
      EisensteinInt.mul (EisensteinInt.mul u₁ u₂)
        (EisensteinInt.mul ψ₁ (EisensteinInt.mul ψ₂ ⟨2 * (k : ℤ) + 1, -(k : ℤ)⟩)) := by
    ext <;> dsimp [EisensteinInt.mul] <;> ring
  rw [hrew] at hmul
  have hu12 : EisensteinInt.norm (EisensteinInt.mul u₁ u₂) = 1 := by
    rw [EisensteinInt.norm_mul, hu₁, hu₂, mul_one]
  rcases EisensteinInt.absorb_unit_left hu12 hv hmul with ⟨v', hv', hw⟩
  have hlin := EisensteinInt.linear_coeff_of_unit_mul hv' hw
  let u : ℕ := a - 5
  let vb : ℕ := b - 5
  let wk : ℕ := k - 1
  have haz : (a : ℤ) = 5 + (u : ℤ) := by dsimp [u]; omega
  have hbz : (b : ℤ) = 5 + (vb : ℤ) := by dsimp [vb]; omega
  have hkz : (k : ℤ) = 1 + (wk : ℤ) := by dsimp [wk]; omega
  let w := EisensteinInt.mul ψ₁ (EisensteinInt.mul ψ₂ ⟨2 * (k : ℤ) + 1, -(k : ℤ)⟩)
  change w.re = 1 ∨ w.re = -1 ∨ w.im = 1 ∨ w.im = -1 ∨ w.re + w.im = 1 ∨ w.re + w.im = -1 at hlin
  rcases hψ₁ with rfl | rfl <;> rcases hψ₂ with rfl | rfl
  · have h1 : w.re = 83 + ((2 * u * vb * wk + 3 * u * vb + 11 * u * wk + 16 * u +
        11 * vb * wk + 16 * vb + 59 * wk : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.mul]; rw [haz, hbz, hkz]; ring
    have h2 : w.im = -(2 + ((u * vb * wk + u * vb + 4 * u * wk + 3 * u +
        4 * vb * wk + 3 * vb + 13 * wk : ℕ) : ℤ)) := by
      dsimp [w, EisensteinInt.mul]; rw [haz, hbz, hkz]; ring
    have h3 : w.re + w.im = 81 + ((u * vb * wk + 2 * u * vb + 7 * u * wk + 13 * u +
        7 * vb * wk + 13 * vb + 46 * wk : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.mul]; rw [haz, hbz, hkz]; ring
    exact not_unit_linear_of_abs_ge_two (Or.inl (by omega)) (Or.inr (by omega))
      (Or.inl (by omega)) hlin
  · have h1 : w.re = 31 + ((u * vb * wk + u * vb + 7 * u * wk + 8 * u +
        4 * vb * wk + 3 * vb + 31 * wk : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.mul]; rw [haz, hbz, hkz]; ring
    have h2 : w.im = 62 + ((u * vb * wk + 2 * u * vb + 4 * u * wk + 9 * u +
        7 * vb * wk + 13 * vb + 31 * wk : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.mul]; rw [haz, hbz, hkz]; ring
    exact not_unit_linear_of_abs_ge_two (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) hlin
  · have h1 : w.re = 31 + ((u * vb * wk + u * vb + 4 * u * wk + 3 * u +
        7 * vb * wk + 8 * vb + 31 * wk : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.mul]; rw [haz, hbz, hkz]; ring
    have h2 : w.im = 62 + ((u * vb * wk + 2 * u * vb + 7 * u * wk + 13 * u +
        4 * vb * wk + 9 * vb + 31 * wk : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.mul]; rw [haz, hbz, hkz]; ring
    exact not_unit_linear_of_abs_ge_two (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) hlin
  · have h1 : w.re = -(37 + ((u * vb * wk + 2 * u * vb + 4 * u * wk + 9 * u +
        4 * vb * wk + 9 * vb + 13 * wk : ℕ) : ℤ)) := by
      dsimp [w, EisensteinInt.mul]; rw [haz, hbz, hkz]; ring
    have h2 : w.im = 94 + ((2 * u * vb * wk + 3 * u * vb + 11 * u * wk + 17 * u +
        11 * vb * wk + 17 * vb + 59 * wk : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.mul]; rw [haz, hbz, hkz]; ring
    have h3 : w.re + w.im = 57 + ((u * vb * wk + u * vb + 7 * u * wk + 8 * u +
        7 * vb * wk + 8 * vb + 46 * wk : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.mul]; rw [haz, hbz, hkz]; ring
    exact not_unit_linear_of_abs_ge_two (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) hlin

/-- **Exclusion E-E (`no_three_scaled_cyclotomic`)**:
`Φ₃(x) = (3 k₁² + 3 k₁ + 1)(3 k₂² + 3 k₂ + 1)(3 k₃² + 3 k₃ + 1)` has no solution with
`k₁, k₂, k₃ ≥ 2` and each `3 kᵢ² + 3 kᵢ + 1` prime. -/
theorem no_three_scaled_cyclotomic {x k₁ k₂ k₃ : ℕ}
    (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) (hk₃ : 2 ≤ k₃)
    (hp₁ : Nat.Prime (3 * k₁ ^ 2 + 3 * k₁ + 1))
    (hp₂ : Nat.Prime (3 * k₂ ^ 2 + 3 * k₂ + 1))
    (hp₃ : Nat.Prime (3 * k₃ ^ 2 + 3 * k₃ + 1)) :
    cyclotomicThreeNat x ≠
      (3 * k₁ ^ 2 + 3 * k₁ + 1) * (3 * k₂ ^ 2 + 3 * k₂ + 1) * (3 * k₃ ^ 2 + 3 * k₃ + 1) := by
  intro heq
  have hx_int : (x : ℤ) ^ 2 + (x : ℤ) + 1 =
      ((3 * k₁ ^ 2 + 3 * k₁ + 1 : ℕ) : ℤ) *
        ((3 * k₂ ^ 2 + 3 * k₂ + 1 : ℕ) : ℤ) *
        ((3 * k₃ ^ 2 + 3 * k₃ + 1 : ℕ) : ℤ) := by
    have hcast : ((x ^ 2 + x + 1 : ℕ) : ℤ) =
        (((3 * k₁ ^ 2 + 3 * k₁ + 1) * (3 * k₂ ^ 2 + 3 * k₂ + 1) *
          (3 * k₃ ^ 2 + 3 * k₃ + 1) : ℕ) : ℤ) := by
      change ((cyclotomicThreeNat x : ℕ) : ℤ) = _
      exact_mod_cast heq
    push_cast at hcast
    exact hcast
  have hn₁ : EisensteinInt.norm ⟨2 * (k₁ : ℤ) + 1, -(k₁ : ℤ)⟩ =
      ((3 * k₁ ^ 2 + 3 * k₁ + 1 : ℕ) : ℤ) := by dsimp [EisensteinInt.norm]; ring
  have hn₂ : EisensteinInt.norm ⟨2 * (k₂ : ℤ) + 1, -(k₂ : ℤ)⟩ =
      ((3 * k₂ ^ 2 + 3 * k₂ + 1 : ℕ) : ℤ) := by dsimp [EisensteinInt.norm]; ring
  have hn₃ : EisensteinInt.norm ⟨2 * (k₃ : ℤ) + 1, -(k₃ : ℤ)⟩ =
      ((3 * k₃ ^ 2 + 3 * k₃ + 1 : ℕ) : ℤ) := by dsimp [EisensteinInt.norm]; ring
  rcases EisensteinInt.three_factor_unit_reduction hp₁ hp₂ hp₃ hn₁ hn₂ hn₃ hx_int with
    ⟨φ₁, φ₂, v, hφ₁, hφ₂, hv, hmul⟩
  have hlin := EisensteinInt.linear_coeff_of_unit_mul hv hmul
  let u : ℕ := k₁ - 2
  let vb : ℕ := k₂ - 2
  let wk : ℕ := k₃ - 2
  have hk₁z : (k₁ : ℤ) = 2 + (u : ℤ) := by dsimp [u]; omega
  have hk₂z : (k₂ : ℤ) = 2 + (vb : ℤ) := by dsimp [vb]; omega
  have hk₃z : (k₃ : ℤ) = 2 + (wk : ℤ) := by dsimp [wk]; omega
  let w := EisensteinInt.mul φ₁ (EisensteinInt.mul φ₂ ⟨2 * (k₃ : ℤ) + 1, -(k₃ : ℤ)⟩)
  change w.re = 1 ∨ w.re = -1 ∨ w.im = 1 ∨ w.im = -1 ∨ w.re + w.im = 1 ∨ w.re + w.im = -1 at hlin
  rcases hφ₁ with rfl | rfl <;> rcases hφ₂ with rfl | rfl
  · have h1 : w.re = 73 + ((3 * u * vb * wk + 9 * u * vb + 9 * u * wk + 26 * u +
        9 * vb * wk + 26 * vb + 26 * wk : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.conj, EisensteinInt.mul]; rw [hk₁z, hk₂z, hk₃z]; ring
    have h2 : w.im = -(90 + ((6 * u * vb * wk + 15 * u * vb + 15 * u * wk + 37 * u +
        15 * vb * wk + 37 * vb + 37 * wk : ℕ) : ℤ)) := by
      dsimp [w, EisensteinInt.conj, EisensteinInt.mul]; rw [hk₁z, hk₂z, hk₃z]; ring
    have h3 : w.re + w.im = -(17 + ((3 * u * vb * wk + 6 * u * vb + 6 * u * wk + 11 * u +
        6 * vb * wk + 11 * vb + 11 * wk : ℕ) : ℤ)) := by
      dsimp [w, EisensteinInt.conj, EisensteinInt.mul]; rw [hk₁z, hk₂z, hk₃z]; ring
    exact not_unit_linear_of_abs_ge_two (Or.inl (by omega)) (Or.inr (by omega))
      (Or.inr (by omega)) hlin
  · have h1 : w.re = 95 + ((6 * u * vb * wk + 15 * u * vb + 15 * u * wk + 38 * u +
        15 * vb * wk + 37 * vb + 38 * wk : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.conj, EisensteinInt.mul]; rw [hk₁z, hk₂z, hk₃z]; ring
    have h2 : w.im = -(38 + ((3 * u * vb * wk + 6 * u * vb + 9 * u * wk + 19 * u +
        6 * vb * wk + 11 * vb + 19 * wk : ℕ) : ℤ)) := by
      dsimp [w, EisensteinInt.conj, EisensteinInt.mul]; rw [hk₁z, hk₂z, hk₃z]; ring
    have h3 : w.re + w.im = 57 + ((3 * u * vb * wk + 9 * u * vb + 6 * u * wk + 19 * u +
        9 * vb * wk + 26 * vb + 19 * wk : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.conj, EisensteinInt.mul]; rw [hk₁z, hk₂z, hk₃z]; ring
    exact not_unit_linear_of_abs_ge_two (Or.inl (by omega)) (Or.inr (by omega))
      (Or.inl (by omega)) hlin
  · have h1 : w.re = 95 + ((6 * u * vb * wk + 15 * u * vb + 15 * u * wk + 37 * u +
        15 * vb * wk + 38 * vb + 38 * wk : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.conj, EisensteinInt.mul]; rw [hk₁z, hk₂z, hk₃z]; ring
    have h2 : w.im = -(38 + ((3 * u * vb * wk + 6 * u * vb + 6 * u * wk + 11 * u +
        9 * vb * wk + 19 * vb + 19 * wk : ℕ) : ℤ)) := by
      dsimp [w, EisensteinInt.conj, EisensteinInt.mul]; rw [hk₁z, hk₂z, hk₃z]; ring
    have h3 : w.re + w.im = 57 + ((3 * u * vb * wk + 9 * u * vb + 9 * u * wk + 26 * u +
        6 * vb * wk + 19 * vb + 19 * wk : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.conj, EisensteinInt.mul]; rw [hk₁z, hk₂z, hk₃z]; ring
    exact not_unit_linear_of_abs_ge_two (Or.inl (by omega)) (Or.inr (by omega))
      (Or.inl (by omega)) hlin
  · have h1 : w.re = 57 + ((3 * u * vb * wk + 6 * u * vb + 9 * u * wk + 19 * u +
        9 * vb * wk + 19 * vb + 26 * wk : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.conj, EisensteinInt.mul]; rw [hk₁z, hk₂z, hk₃z]; ring
    have h2 : w.im = 38 + ((3 * u * vb * wk + 9 * u * vb + 6 * u * wk + 19 * u +
        6 * vb * wk + 19 * vb + 11 * wk : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.conj, EisensteinInt.mul]; rw [hk₁z, hk₂z, hk₃z]; ring
    exact not_unit_linear_of_abs_ge_two (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) hlin

/-- **Exclusion E-F (`no_three_mul_two_scaled_cyclotomic`)**:
`Φ₃(x) = 3 (3 k₁² + 3 k₁ + 1)(3 k₂² + 3 k₂ + 1)` has no solution with `k₁, k₂ ≥ 1` and each
`3 kᵢ² + 3 kᵢ + 1` prime. -/
theorem no_three_mul_two_scaled_cyclotomic {x k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hp₁ : Nat.Prime (3 * k₁ ^ 2 + 3 * k₁ + 1))
    (hp₂ : Nat.Prime (3 * k₂ ^ 2 + 3 * k₂ + 1)) :
    cyclotomicThreeNat x ≠
      3 * (3 * k₁ ^ 2 + 3 * k₁ + 1) * (3 * k₂ ^ 2 + 3 * k₂ + 1) := by
  intro heq
  have hx_int : (x : ℤ) ^ 2 + (x : ℤ) + 1 =
      ((3 * k₁ ^ 2 + 3 * k₁ + 1 : ℕ) : ℤ) *
        ((3 * k₂ ^ 2 + 3 * k₂ + 1 : ℕ) : ℤ) * ((3 : ℕ) : ℤ) := by
    have hcast : ((x ^ 2 + x + 1 : ℕ) : ℤ) =
        ((3 * (3 * k₁ ^ 2 + 3 * k₁ + 1) * (3 * k₂ ^ 2 + 3 * k₂ + 1) : ℕ) : ℤ) := by
      change ((cyclotomicThreeNat x : ℕ) : ℤ) = _
      exact_mod_cast heq
    push_cast at hcast ⊢
    linarith
  have hp3 : Nat.Prime 3 := by decide
  have hn₁ : EisensteinInt.norm ⟨2 * (k₁ : ℤ) + 1, -(k₁ : ℤ)⟩ =
      ((3 * k₁ ^ 2 + 3 * k₁ + 1 : ℕ) : ℤ) := by dsimp [EisensteinInt.norm]; ring
  have hn₂ : EisensteinInt.norm ⟨2 * (k₂ : ℤ) + 1, -(k₂ : ℤ)⟩ =
      ((3 * k₂ ^ 2 + 3 * k₂ + 1 : ℕ) : ℤ) := by dsimp [EisensteinInt.norm]; ring
  have hn3 : EisensteinInt.norm ⟨1, 1⟩ = ((3 : ℕ) : ℤ) := rfl
  rcases EisensteinInt.three_factor_unit_reduction hp₁ hp₂ hp3 hn₁ hn₂ hn3 hx_int with
    ⟨φ₁, φ₂, v, hφ₁, hφ₂, hv, hmul⟩
  have hlin := EisensteinInt.linear_coeff_of_unit_mul hv hmul
  let u : ℕ := k₁ - 1
  let vb : ℕ := k₂ - 1
  have hk₁z : (k₁ : ℤ) = 1 + (u : ℤ) := by dsimp [u]; omega
  have hk₂z : (k₂ : ℤ) = 1 + (vb : ℤ) := by dsimp [vb]; omega
  let w := EisensteinInt.mul φ₁ (EisensteinInt.mul φ₂ ⟨1, 1⟩)
  change w.re = 1 ∨ w.re = -1 ∨ w.im = 1 ∨ w.im = -1 ∨ w.re + w.im = 1 ∨ w.re + w.im = -1 at hlin
  rcases hφ₁ with rfl | rfl <;> rcases hφ₂ with rfl | rfl
  · have h1 : w.re = 13 + ((6 * u * vb + 9 * u + 9 * vb : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.conj, EisensteinInt.mul]; rw [hk₁z, hk₂z]; ring
    have h2 : w.im = -(2 + ((3 * u * vb + 3 * u + 3 * vb : ℕ) : ℤ)) := by
      dsimp [w, EisensteinInt.conj, EisensteinInt.mul]; rw [hk₁z, hk₂z]; ring
    have h3 : w.re + w.im = 11 + ((3 * u * vb + 6 * u + 6 * vb : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.conj, EisensteinInt.mul]; rw [hk₁z, hk₂z]; ring
    exact not_unit_linear_of_abs_ge_two (Or.inl (by omega)) (Or.inr (by omega))
      (Or.inl (by omega)) hlin
  · have h1 : w.re = 7 + ((3 * u * vb + 6 * u + 3 * vb : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.conj, EisensteinInt.mul]; rw [hk₁z, hk₂z]; ring
    have h2 : w.im = 7 + ((3 * u * vb + 3 * u + 6 * vb : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.conj, EisensteinInt.mul]; rw [hk₁z, hk₂z]; ring
    exact not_unit_linear_of_abs_ge_two (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) hlin
  · have h1 : w.re = 7 + ((3 * u * vb + 3 * u + 6 * vb : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.conj, EisensteinInt.mul]; rw [hk₁z, hk₂z]; ring
    have h2 : w.im = 7 + ((3 * u * vb + 6 * u + 3 * vb : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.conj, EisensteinInt.mul]; rw [hk₁z, hk₂z]; ring
    exact not_unit_linear_of_abs_ge_two (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) hlin
  · have h1 : w.re = -(2 + ((3 * u * vb + 3 * u + 3 * vb : ℕ) : ℤ)) := by
      dsimp [w, EisensteinInt.conj, EisensteinInt.mul]; rw [hk₁z, hk₂z]; ring
    have h2 : w.im = 13 + ((6 * u * vb + 9 * u + 9 * vb : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.conj, EisensteinInt.mul]; rw [hk₁z, hk₂z]; ring
    have h3 : w.re + w.im = 11 + ((3 * u * vb + 6 * u + 6 * vb : ℕ) : ℤ) := by
      dsimp [w, EisensteinInt.conj, EisensteinInt.mul]; rw [hk₁z, hk₂z]; ring
    exact not_unit_linear_of_abs_ge_two (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) hlin

end TruthMines.Results.OddPerfectPrimeMultiplicity
