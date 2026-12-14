module

public import Mathlib.Data.Nat.Factors
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Rough-Integer Liouville Parity Decompositions and Signed Bilinear Detectors

This module formalizes two foundational mechanisms separating parity-breaking twin-prime
and $k$-tuple arguments from classical nonnegative-weight GPY/Maynard–Tao sieves:

1. **Exact $z$-Rough Liouville Parity Identities**:
   On $z$-rough integers $m \ge 2$ (`∀ p, Nat.Prime p → p ∣ m → z ≤ p`), the prime-factor
   multiplicity $\Omega(m)$ satisfies $z^{\Omega(m)} \le m$. Consequently:
   - For $m < z^2$, $m$ is automatically prime (`natPrime_of_isRough_lt_sq`).
   - For $m < z^3$ (one-third roughness), $\Omega(m) \in \{1, 2\}$ and the prime indicator
     equals $\frac{1 - (-1)^{\Omega(m)}}{2}$ with **zero** higher-multiplicity remainder
     (`two_mul_primeIndicator_eq_one_sub_liouville`).
   - Summing over a $k$-tuple $(n + h_1, \dots, n + h_k)$ of simultaneously $z$-rough
     translates $< z^3$ yields
     $$2\left(\sum_{i=1}^k \mathbf{1}_{\mathbb{P}}(n + h_i) - 1\right)
       = (k - 2) - \sum_{i=1}^k \lambda(n + h_i),$$
     exhibiting the exact disappearance of the constant main term $k - 2$ at $k = 2$
     versus strict positivity $k - 2 \ge 1$ for $k \ge 3$, while the pair product satisfies
     $$4\,\mathbf{1}_{\mathbb{P}}(n + h_1)\,\mathbf{1}_{\mathbb{P}}(n + h_2)
       = (1 - \lambda(n + h_1))(1 - \lambda(n + h_2)).$$

2. **Signed-Weight Bilinear Parity-Escape Principle**:
   Unlike $\sum_n \nu(n)(\sum_i \mathbf{1}_{\mathbb{P}}(n + h_i) - 1) > 0$, which requires
   pointwise $\nu(n) \ge 0$ and is therefore subject to Selberg's parity obstruction, the
   product observable $\Lambda(n + h_1)\Lambda(n + h_2)$ vanishes outside prime-power pairs.
   Hence **any arbitrary signed real weight** $\nu : \mathbb{N} \to \mathbb{R}$ whose weighted
   von Mangoldt correlation strictly exceeds the sparse proper-prime-power collision budget
   forces a genuine prime pair `(n + h_1, n + h_2)` (`exists_prime_pair_of_signed_vonMangoldt`).
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators ArithmeticFunction

/-- An integer `m` is `z`-rough if every prime divisor of `m` is at least `z`. -/
def IsRough (z m : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ m → z ≤ p

/-- Total number of prime factors of `m` counted with multiplicity (`Ω(m)`). -/
def bigOmega (m : ℕ) : ℕ :=
  m.primeFactorsList.length

/-- Integer-valued Liouville parity sign `λ(m) = (-1)^{Ω(m)} ∈ {-1, 1}`. -/
def liouvilleSign (m : ℕ) : ℤ :=
  (-1 : ℤ) ^ bigOmega m

/-- Integer-valued prime indicator `1_ℙ(m) ∈ {0, 1}`. -/
def primeIndicator (m : ℕ) : ℤ :=
  if Nat.Prime m then 1 else 0

lemma isRough_of_dvd {z m d : ℕ} (hm : IsRough z m) (hd : d ∣ m) : IsRough z d :=
  fun p hp hpd => hm p hp (dvd_trans hpd hd)

lemma list_pow_length_le_prod : ∀ {z : ℕ} {L : List ℕ}, (∀ p ∈ L, z ≤ p) → z ^ L.length ≤ L.prod
  | _, [], _ => by simp
  | z, a :: L, h => by
      simp only [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (h a List.mem_cons_self)
        (list_pow_length_le_prod (fun p hp => h p (List.mem_cons_of_mem a hp)))

/-- Fundamental `z`-rough multiplicity bound: `z^{Ω(m)} ≤ m` for every nonzero `z`-rough `m`. -/
theorem pow_bigOmega_le_of_isRough {z m : ℕ} (hm0 : m ≠ 0) (hrough : IsRough z m) :
    z ^ bigOmega m ≤ m := by
  unfold bigOmega
  calc
    z ^ m.primeFactorsList.length ≤ m.primeFactorsList.prod :=
      list_pow_length_le_prod fun p hp =>
        hrough p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
    _ = m := Nat.prod_primeFactorsList hm0

/-- Upper cutoff on `Ω(m)` for `z`-rough integers below `z^{r+1}`. -/
theorem bigOmega_le_of_isRough_lt_pow {z m r : ℕ} (hz : 2 ≤ z) (hm0 : m ≠ 0)
    (hrough : IsRough z m) (hlt : m < z ^ (r + 1)) :
    bigOmega m ≤ r := by
  by_contra hgt
  have hge : r + 1 ≤ bigOmega m := by omega
  have hpow : z ^ (r + 1) ≤ z ^ bigOmega m := Nat.pow_le_pow_right (by omega) hge
  have hle : z ^ bigOmega m ≤ m := pow_bigOmega_le_of_isRough hm0 hrough
  omega

lemma bigOmega_pos_of_two_le {m : ℕ} (hm : 2 ≤ m) : 1 ≤ bigOmega m := by
  unfold bigOmega
  by_contra h0
  have hemp : m.primeFactorsList = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
  have hprod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
  rw [hemp, List.prod_nil] at hprod
  omega

lemma natPrime_iff_bigOmega_eq_one {m : ℕ} (hm : 2 ≤ m) :
    Nat.Prime m ↔ bigOmega m = 1 := by
  constructor
  · intro hp
    unfold bigOmega
    rw [Nat.primeFactorsList_prime hp]
    rfl
  · intro h1
    unfold bigOmega at h1
    rcases List.length_eq_one_iff.mp h1 with ⟨p, hp_list⟩
    have hmem : p ∈ m.primeFactorsList := by rw [hp_list]; simp
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hmem
    have hprod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
    rw [hp_list, List.prod_singleton] at hprod
    rwa [← hprod]

/-- Every `z`-rough integer `m ≥ 2` strictly below `z^2` is prime. -/
theorem natPrime_of_isRough_lt_sq {z m : ℕ} (hm : 2 ≤ m)
    (hrough : IsRough z m) (hlt : m < z ^ 2) :
    Nat.Prime m := by
  have hz : 2 ≤ z := by
    rcases z with _ | _ | z
    · simp at hlt
    · simp at hlt; omega
    · omega
  have hpos : 1 ≤ bigOmega m := bigOmega_pos_of_two_le hm
  have hle : bigOmega m ≤ 1 := bigOmega_le_of_isRough_lt_pow hz (by omega) hrough hlt
  exact (natPrime_iff_bigOmega_eq_one hm).mpr (by omega)

/-- **Exact One-Third Roughness Liouville Identity**:
For every `z`-rough integer `m ≥ 2` with `m < z^3`, `2 * 1_ℙ(m) = 1 - λ(m)`. -/
theorem two_mul_primeIndicator_eq_one_sub_liouville {z m : ℕ} (hm : 2 ≤ m)
    (hrough : IsRough z m) (hlt : m < z ^ 3) :
    2 * primeIndicator m = 1 - liouvilleSign m := by
  have hz : 2 ≤ z := by
    rcases z with _ | _ | z
    · simp at hlt
    · simp at hlt; omega
    · omega
  have hpos : 1 ≤ bigOmega m := bigOmega_pos_of_two_le hm
  have hle : bigOmega m ≤ 2 := bigOmega_le_of_isRough_lt_pow hz (by omega) hrough hlt
  unfold primeIndicator liouvilleSign
  simp only [natPrime_iff_bigOmega_eq_one hm]
  have hcases : bigOmega m = 1 ∨ bigOmega m = 2 := by omega
  rcases hcases with h1 | h2
  · simp [h1]
  · simp [h2]

/-- **Exact `k`-Tuple GPY–Liouville Identity on One-Third Rough Translates**:
On simultaneously `z`-rough translates `< z^3`, the linear GPY weight observable
`2 * (∑_{h ∈ H} 1_ℙ(n + h) - 1)` equals `(H.card - 2) - ∑_{h ∈ H} λ(n + h)`, exposing why
the constant main term `k - 2` vanishes at `k = 2` (twin primes) and becomes strictly
positive for `k ≥ 3`. -/
theorem gpy_sum_eq_liouville_sum_on_cubeRough {z n : ℕ} {H : Finset ℕ}
    (hge : ∀ h ∈ H, 2 ≤ n + h)
    (hrough : ∀ h ∈ H, IsRough z (n + h))
    (hlt : ∀ h ∈ H, n + h < z ^ 3) :
    2 * ((∑ h ∈ H, primeIndicator (n + h)) - 1) =
      ((H.card : ℤ) - 2) - ∑ h ∈ H, liouvilleSign (n + h) := by
  have hsum : ∑ h ∈ H, (2 * primeIndicator (n + h)) =
      ∑ h ∈ H, (1 - liouvilleSign (n + h)) := by
    refine Finset.sum_congr rfl (fun h hh => ?_)
    exact two_mul_primeIndicator_eq_one_sub_liouville (hge h hh) (hrough h hh) (hlt h hh)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  linarith

/-- **Exact 2-Point Multiplicative Liouville Correlation for Prime Pairs**:
Whenever `n + h₁, n + h₂ ∈ [2, z^3)` are both `z`-rough,
`4 * 1_ℙ(n + h₁) * 1_ℙ(n + h₂) = 1 - λ(n + h₁) - λ(n + h₂) + λ(n + h₁) * λ(n + h₂)`. -/
theorem four_mul_primeIndicator_pair_eq_liouville_correlation {z n h₁ h₂ : ℕ}
    (h1_ge : 2 ≤ n + h₁) (h2_ge : 2 ≤ n + h₂)
    (h1_rough : IsRough z (n + h₁)) (h2_rough : IsRough z (n + h₂))
    (h1_lt : n + h₁ < z ^ 3) (h2_lt : n + h₂ < z ^ 3) :
    4 * (primeIndicator (n + h₁) * primeIndicator (n + h₂)) =
      1 - liouvilleSign (n + h₁) - liouvilleSign (n + h₂) +
        liouvilleSign (n + h₁) * liouvilleSign (n + h₂) := by
  have e1 := two_mul_primeIndicator_eq_one_sub_liouville h1_ge h1_rough h1_lt
  have e2 := two_mul_primeIndicator_eq_one_sub_liouville h2_ge h2_rough h2_lt
  calc
    4 * (primeIndicator (n + h₁) * primeIndicator (n + h₂))
        = (2 * primeIndicator (n + h₁)) * (2 * primeIndicator (n + h₂)) := by ring
    _ = (1 - liouvilleSign (n + h₁)) * (1 - liouvilleSign (n + h₂)) := by rw [e1, e2]
    _ = 1 - liouvilleSign (n + h₁) - liouvilleSign (n + h₂) +
          liouvilleSign (n + h₁) * liouvilleSign (n + h₂) := by ring

/-- **Signed-Weight Bilinear Parity-Escape Theorem**:
For **any** signed real weight `ν : ℕ → ℝ` (requiring no pointwise positivity `ν n ≥ 0`),
if the magnitude of the shifted von Mangoldt correlation `∑_{n ∈ S} ν(n) Λ(n + h₁) Λ(n + h₂)`
strictly exceeds the proper-prime-power collision sum over `S`, then `S` contains an integer `n`
for which **both** `n + h₁` and `n + h₂` are genuinely prime. -/
theorem exists_prime_pair_of_signed_vonMangoldt
    (S : Finset ℕ) (ν : ℕ → ℝ) (h₁ h₂ : ℕ)
    (hcorr :
      (∑ n ∈ S.filter (fun n => ¬ (Nat.Prime (n + h₁) ∧ Nat.Prime (n + h₂))),
        |ν n| * ArithmeticFunction.vonMangoldt (n + h₁) *
          ArithmeticFunction.vonMangoldt (n + h₂)) <
      |∑ n ∈ S, ν n * ArithmeticFunction.vonMangoldt (n + h₁) *
          ArithmeticFunction.vonMangoldt (n + h₂)|) :
    ∃ n ∈ S, Nat.Prime (n + h₁) ∧ Nat.Prime (n + h₂) := by
  classical
  by_contra hnone
  simp only [not_exists, not_and] at hnone
  have hfilter : S.filter (fun n => ¬ (Nat.Prime (n + h₁) ∧ Nat.Prime (n + h₂))) = S := by
    ext n
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hn hboth
    exact hnone n hn hboth.1 hboth.2
  rw [hfilter] at hcorr
  have hle :
      |∑ n ∈ S, ν n * ArithmeticFunction.vonMangoldt (n + h₁) *
          ArithmeticFunction.vonMangoldt (n + h₂)| ≤
      ∑ n ∈ S, |ν n| * ArithmeticFunction.vonMangoldt (n + h₁) *
          ArithmeticFunction.vonMangoldt (n + h₂) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    have hΛ1 : 0 ≤ ArithmeticFunction.vonMangoldt (n + h₁) := ArithmeticFunction.vonMangoldt_nonneg
    have hΛ2 : 0 ≤ ArithmeticFunction.vonMangoldt (n + h₂) := ArithmeticFunction.vonMangoldt_nonneg
    rw [abs_mul, abs_mul, abs_of_nonneg hΛ1, abs_of_nonneg hΛ2]
  linarith

end TruthMines.TwinPrimeParityBarrier
