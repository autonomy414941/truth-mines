import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Zify

/-!
# Definitions, Complementation, Scaling, and Binary-Basis Semiperfectness

Foundational definitions and structural reductions for abundant, deficient, perfect, semiperfect
(pseudoperfect), weird, primitive abundant, and primitive weird numbers (Benkoski and Erdős 1974;
Amato, Hasler, Melfi, and Parton, *Journal of Number Theory* 201 (2019), 436–459,
`arXiv:1802.07178`):

* Complementation equivalence between `IsSemiperfect n` and subset-sum representability of the
  abundance `Δ(n) = σ(n) - 2n` inside `n.properDivisors`.
* Multiplicative monotonicity `k * σ(m) ≤ σ(m * k)` (strict for `k ≥ 2`), divisor inheritance of
  deficiency, semiperfectness under positive multiples, and the equivalence
  `IsPrimitiveWeird w ↔ IsWeird w ∧ IsPrimitiveAbundant w`.
* Binary-basis reduction for `n = 2^k * B` with `Odd B`: both the sufficient linear-combination
  criterion (`c(d) ≤ 2^(k+1) - 1` on `D ⊆ B.properDivisors`) for semiperfectness and the
  converse extraction of bounded odd-divisor weights from any subset sum of `Δ(2^k * B) < B`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.PrimitiveWeirdPrimePowers

/-! ## Core Arithmetic Invariants and Predicates -/

/-- Sum of positive divisors `σ₁(n)` of a natural number `n`. -/
def divisorSum (n : ℕ) : ℕ :=
  ArithmeticFunction.sigma 1 n

/-- Number of prime factors of `n` counted with multiplicity (`Ω(n)`). -/
def omegaCount (n : ℕ) : ℕ :=
  n.factorization.support.sum n.factorization

/-- Largest prime factor `P⁺(n)` of `n` (`0` when `n ≤ 1`). -/
def maxPrimeFactor (n : ℕ) : ℕ :=
  n.primeFactors.sup id

/-- Abundance excess `Δ(n) = σ(n) - 2n` (truncated at `0` in `ℕ`). -/
def abundance (n : ℕ) : ℕ :=
  divisorSum n - 2 * n

/-- A positive integer `n` is abundant if `2n < σ(n)`. -/
def IsAbundant (n : ℕ) : Prop :=
  1 ≤ n ∧ 2 * n < divisorSum n

/-- A positive integer `n` is perfect if `σ(n) = 2n`. -/
def IsPerfect (n : ℕ) : Prop :=
  1 ≤ n ∧ divisorSum n = 2 * n

/-- A positive integer `n` is deficient if `σ(n) < 2n`. -/
def IsDeficient (n : ℕ) : Prop :=
  1 ≤ n ∧ divisorSum n < 2 * n

/-- A positive integer `n` is semiperfect (pseudoperfect) if it equals the sum of a subset of its
proper positive divisors. -/
def IsSemiperfect (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ S : Finset ℕ, S ⊆ n.properDivisors ∧ ∑ d ∈ S, d = n

/-- A positive integer `n` is weird (Benkoski–Erdős 1974, OEIS `A006037`) if it is abundant and not
semiperfect. -/
def IsWeird (n : ℕ) : Prop :=
  IsAbundant n ∧ ¬ IsSemiperfect n

/-- A positive integer `n` is primitive abundant (Amato–Hasler–Melfi–Parton 2019, Definition 2.1,
OEIS `A071395`) if `n` is abundant and every proper positive divisor of `n` is strictly deficient. -/
def IsPrimitiveAbundant (n : ℕ) : Prop :=
  IsAbundant n ∧ ∀ d ∈ n.properDivisors, IsDeficient d

/-- A positive integer `n` is primitive weird (OEIS `A002975`) if `n` is weird and no proper
positive divisor of `n` is weird. -/
def IsPrimitiveWeird (n : ℕ) : Prop :=
  IsWeird n ∧ ∀ d ∈ n.properDivisors, ¬ IsWeird d

/-! ## Basic Properties of `divisorSum`, `omegaCount`, and `maxPrimeFactor` -/

@[simp]
theorem divisorSum_zero : divisorSum 0 = 0 := by
  simp [divisorSum]

@[simp]
theorem divisorSum_one : divisorSum 1 = 1 := by
  simp [divisorSum]

theorem divisorSum_apply (n : ℕ) : divisorSum n = ∑ d ∈ n.divisors, d :=
  ArithmeticFunction.sigma_one_apply n

theorem divisorSum_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    divisorSum (a * b) = divisorSum a * divisorSum b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab

theorem divisorSum_prime_pow {p k : ℕ} (hp : Nat.Prime p) :
    divisorSum (p ^ k) = ∑ j ∈ Finset.range (k + 1), p ^ j :=
  ArithmeticFunction.sigma_one_apply_prime_pow hp

theorem divisorSum_prime {p : ℕ} (hp : Nat.Prime p) : divisorSum p = p + 1 := by
  have h := divisorSum_prime_pow (k := 1) hp
  simp [Finset.sum_range_succ] at h
  omega

theorem divisorSum_prime_sq {p : ℕ} (hp : Nat.Prime p) :
    divisorSum (p ^ 2) = 1 + p + p ^ 2 := by
  have h := divisorSum_prime_pow (k := 2) hp
  simp [Finset.sum_range_succ] at h
  linarith

theorem divisorSum_prime_cube {p : ℕ} (hp : Nat.Prime p) :
    divisorSum (p ^ 3) = 1 + p + p ^ 2 + p ^ 3 := by
  have h := divisorSum_prime_pow (k := 3) hp
  simp [Finset.sum_range_succ] at h
  linarith

theorem geom_sum_two (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), 2 ^ j = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
    have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    omega

theorem divisorSum_two_pow (k : ℕ) :
    divisorSum (2 ^ k) = 2 ^ (k + 1) - 1 := by
  rw [divisorSum_prime_pow Nat.prime_two, geom_sum_two]

theorem divisorSum_prime_pow_succ {p e : ℕ} (hp : Nat.Prime p) :
    divisorSum (p ^ (e + 1)) = p * divisorSum (p ^ e) + 1 := by
  rw [divisorSum_prime_pow hp, divisorSum_prime_pow hp]
  induction e with
  | zero =>
    simp [Finset.sum_range_succ]
    omega
  | succ m ih =>
    change ∑ j ∈ Finset.range (m + 2), p ^ j = p * ∑ j ∈ Finset.range (m + 1), p ^ j + 1 at ih
    have h1 : ∑ j ∈ Finset.range (m + 3), p ^ j =
        (∑ j ∈ Finset.range (m + 2), p ^ j) + p ^ (m + 2) := Finset.sum_range_succ _ _
    have h2 : ∑ j ∈ Finset.range (m + 2), p ^ j =
        (∑ j ∈ Finset.range (m + 1), p ^ j) + p ^ (m + 1) := Finset.sum_range_succ _ _
    calc
      ∑ j ∈ Finset.range (m + 3), p ^ j
          = (p * ∑ j ∈ Finset.range (m + 1), p ^ j + 1) + p ^ (m + 2) := by rw [h1, ih]
      _ = (p * ∑ j ∈ Finset.range (m + 1), p ^ j + 1) + p * p ^ (m + 1) := by rw [pow_succ']
      _ = p * ((∑ j ∈ Finset.range (m + 1), p ^ j) + p ^ (m + 1)) + 1 := by ring
      _ = p * (∑ j ∈ Finset.range (m + 2), p ^ j) + 1 := by rw [← h2]

theorem divisorSum_prime_pow_mul_pred {p e : ℕ} (hp : Nat.Prime p) :
    divisorSum (p ^ e) * (p - 1) = p ^ (e + 1) - 1 := by
  have hp1 : 1 ≤ p := hp.pos
  induction e with
  | zero =>
    simp
  | succ m ih =>
    rw [divisorSum_prime_pow_succ hp, Nat.add_mul, Nat.mul_assoc, ih, one_mul]
    have hpow : 1 ≤ p ^ (m + 1) := Nat.one_le_pow _ _ hp1
    have hp_le : p ≤ p ^ (m + 1 + 1) := by
      rw [pow_succ']
      exact Nat.le_mul_of_pos_right p hpow
    have hmul : p * (p ^ (m + 1) - 1) = p ^ (m + 1 + 1) - p := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ']
    omega

theorem sum_properDivisors_add_self {n : ℕ} (hn : 1 ≤ n) :
    (∑ d ∈ n.properDivisors, d) + n = divisorSum n := by
  rw [divisorSum_apply, ← Nat.cons_self_properDivisors (by omega : n ≠ 0), Finset.sum_cons]
  omega

theorem divisorSum_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ divisorSum n := by
  have h := sum_properDivisors_add_self hn
  omega

theorem omegaCount_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    omegaCount (a * b) = omegaCount a + omegaCount b := by
  change (a * b).factorization.sum (fun _ e => e) =
    a.factorization.sum (fun _ e => e) + b.factorization.sum (fun _ e => e)
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem omegaCount_prime {p : ℕ} (hp : Nat.Prime p) : omegaCount p = 1 := by
  change p.factorization.sum (fun _ e => e) = 1
  rw [hp.factorization, Finsupp.sum_single_index rfl]

theorem omegaCount_pow (a k : ℕ) : omegaCount (a ^ k) = k * omegaCount a := by
  induction k with
  | zero => simp [omegaCount]
  | succ m ih =>
    by_cases ha : a = 0
    · subst ha
      simp [omegaCount]
    · rw [pow_succ', omegaCount_mul ha (pow_ne_zero m ha), ih]
      ring

theorem maxPrimeFactor_mem_primeFactors {n : ℕ} (hn : 2 ≤ n) :
    maxPrimeFactor n ∈ n.primeFactors := by
  have hne : n.primeFactors.Nonempty := by
    refine ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),
      Nat.minFac_dvd n, by omega⟩⟩
  obtain ⟨p, hp, hmax⟩ := n.primeFactors.exists_max_image id hne
  have hsup : n.primeFactors.sup id = p := by
    apply le_antisymm
    · exact Finset.sup_le fun q hq => hmax q hq
    · exact Finset.le_sup (f := id) hp
  simpa [maxPrimeFactor, hsup] using hp

theorem maxPrimeFactor_prime {n : ℕ} (hn : 2 ≤ n) : Nat.Prime (maxPrimeFactor n) :=
  (Nat.mem_primeFactors.mp (maxPrimeFactor_mem_primeFactors hn)).1

theorem maxPrimeFactor_dvd {n : ℕ} (hn : 2 ≤ n) : maxPrimeFactor n ∣ n :=
  (Nat.mem_primeFactors.mp (maxPrimeFactor_mem_primeFactors hn)).2.1

theorem le_maxPrimeFactor_of_prime_dvd {n p : ℕ} (hn : 1 ≤ n) (hp : Nat.Prime p) (hdvd : p ∣ n) :
    p ≤ maxPrimeFactor n :=
  Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩)

theorem maxPrimeFactor_eq_of_largest {n q : ℕ} (hn : 1 ≤ n) (hq : Nat.Prime q) (hqd : q ∣ n)
    (hmax : ∀ r : ℕ, Nat.Prime r → r ∣ n → r ≤ q) :
    maxPrimeFactor n = q := by
  apply le_antisymm
  · refine Finset.sup_le fun r hr => ?_
    rcases Nat.mem_primeFactors.mp hr with ⟨hrp, hrd, _⟩
    exact hmax r hrp hrd
  · exact le_maxPrimeFactor_of_prime_dvd hn hq hqd

/-! ## Complementation Criterion for Semiperfectness and Weirdness -/

/-- For `1 ≤ n` with `2 * n ≤ σ(n)`, `n` is semiperfect if and only if its abundance
`Δ(n) = σ(n) - 2n` is the sum of a subset of `n.properDivisors`. -/
theorem isSemiperfect_iff_subsetSum_abundance {n : ℕ} (hn : 1 ≤ n) (hab : 2 * n ≤ divisorSum n) :
    IsSemiperfect n ↔
      ∃ T : Finset ℕ, T ⊆ n.properDivisors ∧ ∑ d ∈ T, d = divisorSum n - 2 * n := by
  have htot := sum_properDivisors_add_self hn
  constructor
  · rintro ⟨_, S, hS, hsumS⟩
    refine ⟨n.properDivisors \ S, Finset.sdiff_subset, ?_⟩
    have hsplit := Finset.sum_sdiff hS (f := fun d => d)
    omega
  · rintro ⟨T, hT, hsumT⟩
    refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
    have hsplit := Finset.sum_sdiff hT (f := fun d => d)
    omega

/-- Exact abundance complementation characterization of weird numbers. -/
theorem isWeird_iff_abundance_not_subsetSum (n : ℕ) :
    IsWeird n ↔
      1 ≤ n ∧ 2 * n < divisorSum n ∧
        ∀ T : Finset ℕ, T ⊆ n.properDivisors → ∑ d ∈ T, d ≠ divisorSum n - 2 * n := by
  constructor
  · rintro ⟨⟨hn, hgt⟩, hnot⟩
    refine ⟨hn, hgt, fun T hT hEq => hnot ?_⟩
    exact (isSemiperfect_iff_subsetSum_abundance hn (le_of_lt hgt)).mpr ⟨T, hT, hEq⟩
  · rintro ⟨hn, hgt, hall⟩
    refine ⟨⟨hn, hgt⟩, fun hsp => ?_⟩
    obtain ⟨T, hT, hEq⟩ := (isSemiperfect_iff_subsetSum_abundance hn (le_of_lt hgt)).mp hsp
    exact hall T hT hEq

theorem IsPerfect.isSemiperfect {n : ℕ} (hp : IsPerfect n) : IsSemiperfect n := by
  rcases hp with ⟨hn, heq⟩
  refine ⟨hn, n.properDivisors, Finset.Subset.refl _, ?_⟩
  have htot := sum_properDivisors_add_self hn
  omega

/-! ## Scaling Monotonicity, Multiple Inheritance, and Primitive Weirdness -/

/-- Multiplying `m ≥ 1` by `k ≥ 1` scales `σ` super-linearly: `k * σ(m) ≤ σ(m * k)`. -/
theorem mul_divisorSum_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    k * divisorSum m ≤ divisorSum (m * k) := by
  rw [divisorSum_apply, divisorSum_apply]
  let img : Finset ℕ := m.divisors.image (fun d => d * k)
  have hsub : img ⊆ (m * k).divisors := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right (Nat.dvd_of_mem_divisors hd) k, by positivity⟩
  have hinj : ∀ a ∈ m.divisors, ∀ b ∈ m.divisors, a * k = b * k → a = b :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right (by omega) h
  calc
    k * ∑ d ∈ m.divisors, d
        = ∑ d ∈ m.divisors, d * k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ => mul_comm k d
    _ = ∑ x ∈ img, x := (Finset.sum_image (f := fun x => x) hinj).symm
    _ ≤ ∑ x ∈ (m * k).divisors, x :=
          Finset.sum_le_sum_of_subset hsub

/-- Strictly super-linear scaling of `σ` for proper multiples (`k ≥ 2`): `k * σ(m) < σ(m * k)`. -/
theorem mul_divisorSum_lt {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    k * divisorSum m < divisorSum (m * k) := by
  rw [divisorSum_apply, divisorSum_apply]
  let img : Finset ℕ := m.divisors.image (fun d => d * k)
  have hsub : img ⊆ (m * k).divisors := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right (Nat.dvd_of_mem_divisors hd) k, by positivity⟩
  have h1_mem : 1 ∈ (m * k).divisors :=
    Nat.mem_divisors.mpr ⟨one_dvd _, by positivity⟩
  have h1_not : 1 ∉ img := by
    intro h1
    rcases Finset.mem_image.mp h1 with ⟨d, hd, hdk⟩
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    nlinarith
  have hsub_ins : insert 1 img ⊆ (m * k).divisors :=
    Finset.insert_subset_iff.mpr ⟨h1_mem, hsub⟩
  have hinj : ∀ a ∈ m.divisors, ∀ b ∈ m.divisors, a * k = b * k → a = b :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right (by omega) h
  have hle := Finset.sum_le_sum_of_subset (f := fun x => x) hsub_ins
  rw [Finset.sum_insert h1_not, Finset.sum_image hinj] at hle
  have hmul : k * ∑ d ∈ m.divisors, d = ∑ d ∈ m.divisors, d * k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => mul_comm k d
  omega

theorem IsAbundant.mul_right {m : ℕ} (hm : IsAbundant m) {k : ℕ} (hk : 1 ≤ k) :
    IsAbundant (m * k) := by
  rcases hm with ⟨hm1, hgt⟩
  refine ⟨by nlinarith, ?_⟩
  have hle := mul_divisorSum_le hm1 hk
  nlinarith

theorem IsPerfect.isAbundant_mul_right {m : ℕ} (hm : IsPerfect m) {k : ℕ} (hk : 2 ≤ k) :
    IsAbundant (m * k) := by
  rcases hm with ⟨hm1, heq⟩
  refine ⟨by nlinarith, ?_⟩
  have hlt := mul_divisorSum_lt hm1 hk
  nlinarith

/-- Any positive multiple of a semiperfect number is semiperfect. -/
theorem IsSemiperfect.mul_right {m : ℕ} (hm : IsSemiperfect m) {k : ℕ} (hk : 1 ≤ k) :
    IsSemiperfect (m * k) := by
  rcases hm with ⟨hm1, S, hS, hsum⟩
  refine ⟨by nlinarith, S.image (fun d => d * k), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    rcases Nat.mem_properDivisors.mp (hS hd) with ⟨hdvd, hlt⟩
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right hdvd k, mul_lt_mul_of_pos_right hlt hk⟩
  · have hinj : ∀ a ∈ S, ∀ b ∈ S, a * k = b * k → a = b :=
      fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hk h
    rw [Finset.sum_image hinj, ← Finset.sum_mul, hsum]

theorem IsDeficient.of_dvd {n d : ℕ} (hn : IsDeficient n) (hdvd : d ∣ n) :
    IsDeficient d := by
  rcases hn with ⟨hn1, hlt⟩
  obtain ⟨k, rfl⟩ := hdvd
  have hd1 : 1 ≤ d := by nlinarith
  have hk1 : 1 ≤ k := by nlinarith
  have hle := mul_divisorSum_le hd1 hk1
  refine ⟨hd1, ?_⟩
  nlinarith

theorem isDeficient_of_mem_properDivisors_of_le {n d : ℕ} (hn : 1 ≤ n)
    (hle : divisorSum n ≤ 2 * n) (hd : d ∈ n.properDivisors) :
    IsDeficient d := by
  rcases Nat.mem_properDivisors.mp hd with ⟨⟨k, rfl⟩, hlt⟩
  have hd1 : 1 ≤ d := by nlinarith
  have hk2 : 2 ≤ k := by nlinarith
  have hlt_sig := mul_divisorSum_lt hd1 hk2
  refine ⟨hd1, ?_⟩
  nlinarith

/-- No divisor of a weird number is semiperfect (or perfect). -/
theorem not_isSemiperfect_of_isWeird_of_dvd {w d : ℕ} (hw : IsWeird w) (hdvd : d ∣ w) :
    ¬ IsSemiperfect d := by
  intro hsp
  rcases hdvd with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by
    have hw1 : 1 ≤ d * k := hw.1.1
    nlinarith
  exact hw.2 (hsp.mul_right hk1)

/-- Every divisor of a weird number is either weird or strictly deficient. -/
theorem isWeird_or_isDeficient_of_dvd_isWeird {w d : ℕ} (hw : IsWeird w) (hdvd : d ∣ w) :
    IsWeird d ∨ IsDeficient d := by
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hw.1.1
  have hnot_sp := not_isSemiperfect_of_isWeird_of_dvd hw hdvd
  rcases lt_trichotomy (divisorSum d) (2 * d) with hlt | heq | hgt
  · exact Or.inr ⟨hd1, hlt⟩
  · exfalso
    exact hnot_sp (IsPerfect.isSemiperfect ⟨hd1, heq⟩)
  · exact Or.inl ⟨⟨hd1, hgt⟩, hnot_sp⟩

/-- A weird number is primitive weird if and only if it is primitive abundant. -/
theorem isPrimitiveWeird_iff_isWeird_and_isPrimitiveAbundant (w : ℕ) :
    IsPrimitiveWeird w ↔ IsWeird w ∧ IsPrimitiveAbundant w := by
  constructor
  · rintro ⟨hw, hnow⟩
    refine ⟨hw, hw.1, fun d hd => ?_⟩
    rcases isWeird_or_isDeficient_of_dvd_isWeird hw (Nat.mem_properDivisors.mp hd).1 with hwd | hdef
    · exact False.elim (hnow d hd hwd)
    · exact hdef
  · rintro ⟨hw, _, hdef⟩
    refine ⟨hw, fun d hd hwd => ?_⟩
    have h1 := (hdef d hd).2
    have h2 := hwd.1.2
    omega

/-! ## Binary-Basis Representation for `2^k * B` (`Odd B`) -/

/-- Every integer `c ≤ 2^(k+1) - 1` is the sum of a subset of `{2^j | j < k + 1}`. -/
theorem exists_pow_two_subset_sum :
    ∀ (k c : ℕ), c ≤ 2 ^ (k + 1) - 1 →
      ∃ J : Finset ℕ, J ⊆ Finset.range (k + 1) ∧ ∑ j ∈ J, 2 ^ j = c
  | 0, c, hc => by
    interval_cases c
    · exact ⟨∅, Finset.empty_subset _, by simp⟩
    · exact ⟨{0}, by decide, by simp⟩
  | k + 1, c, hc => by
    by_cases hbig : 2 ^ (k + 1) ≤ c
    · have hc' : c - 2 ^ (k + 1) ≤ 2 ^ (k + 1) - 1 := by
        have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
        omega
      obtain ⟨J, hJ, hsum⟩ := exists_pow_two_subset_sum k (c - 2 ^ (k + 1)) hc'
      have hnot : k + 1 ∉ J := fun hm => by
        have := Finset.mem_range.mp (hJ hm)
        omega
      refine ⟨insert (k + 1) J, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxJ
        · exact Finset.mem_range.mpr (by omega)
        · exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp (hJ hxJ)) (by omega))
      · rw [Finset.sum_insert hnot, hsum]
        omega
    · obtain ⟨J, hJ, hsum⟩ := exists_pow_two_subset_sum k c (by omega)
      refine ⟨J, fun x hx => Finset.mem_range.mpr
        (lt_trans (Finset.mem_range.mp (hJ hx)) (by omega)), hsum⟩

theorem odd_of_dvd_odd {B d : ℕ} (hB : Odd B) (hd : d ∣ B) : Odd d := by
  rcases hd with ⟨m, rfl⟩
  exact (Nat.odd_mul.mp hB).1

/-- Unique `2`-adic factorization of `2^j * d`: if `2^j₁ * d₁ = 2^j₂ * d₂` with `d₁, d₂` odd, then
`j₁ = j₂` and `d₁ = d₂`. -/
theorem two_pow_mul_odd_inj :
    ∀ {j₁ j₂ d₁ d₂ : ℕ}, Odd d₁ → Odd d₂ → 2 ^ j₁ * d₁ = 2 ^ j₂ * d₂ → j₁ = j₂ ∧ d₁ = d₂
  | 0, 0, d₁, d₂, _, _, heq => ⟨rfl, by simpa using heq⟩
  | 0, j₂ + 1, d₁, d₂, hd₁, _, heq => by
    exfalso
    have heven : Even d₁ := by
      rw [even_iff_two_dvd]
      refine ⟨2 ^ j₂ * d₂, ?_⟩
      have h1 : d₁ = 2 ^ (j₂ + 1) * d₂ := by simpa using heq
      rw [h1]; ring
    exact (Nat.not_even_iff_odd.mpr hd₁) heven
  | j₁ + 1, 0, d₁, d₂, _, hd₂, heq => by
    exfalso
    have heven : Even d₂ := by
      rw [even_iff_two_dvd]
      refine ⟨2 ^ j₁ * d₁, ?_⟩
      have h1 : 2 ^ (j₁ + 1) * d₁ = d₂ := by simpa using heq
      rw [← h1]; ring
    exact (Nat.not_even_iff_odd.mpr hd₂) heven
  | j₁ + 1, j₂ + 1, d₁, d₂, hd₁, hd₂, heq => by
    have hhalf : 2 ^ j₁ * d₁ = 2 ^ j₂ * d₂ := by
      have h1 : 2 * (2 ^ j₁ * d₁) = 2 * (2 ^ j₂ * d₂) := by
        calc 2 * (2 ^ j₁ * d₁) = 2 ^ (j₁ + 1) * d₁ := by ring
          _ = 2 ^ (j₂ + 1) * d₂ := heq
          _ = 2 * (2 ^ j₂ * d₂) := by ring
      omega
    obtain ⟨hj, hd⟩ := two_pow_mul_odd_inj hd₁ hd₂ hhalf
    exact ⟨by omega, hd⟩

theorem coprime_two_pow_of_odd (k : ℕ) {B : ℕ} (hB : Odd B) : Nat.Coprime (2 ^ k) B :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr (by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr hB)).pow_left k

theorem divisorSum_two_pow_mul_odd (k : ℕ) {B : ℕ} (hB : Odd B) :
    divisorSum (2 ^ k * B) = (2 ^ (k + 1) - 1) * divisorSum B := by
  rw [divisorSum_mul_of_coprime (coprime_two_pow_of_odd k hB), divisorSum_two_pow]

/-- **Binary-Basis Semiperfectness Criterion for `2^k * B` (`Odd B`)**:
If `D ⊆ B.properDivisors` and weights `c : ℕ → ℕ` with `c d ≤ 2^(k+1) - 1` satisfy
`∑ d ∈ D, c d * d = σ(2^k * B) - 2 * (2^k * B)` (with `2 * (2^k * B) ≤ σ(2^k * B)`), then
`2^k * B` is semiperfect. -/
theorem isSemiperfect_two_pow_mul_of_linear_comb {k B : ℕ} (hB : Odd B)
    (hab : 2 * (2 ^ k * B) ≤ divisorSum (2 ^ k * B))
    (D : Finset ℕ) (hD : D ⊆ B.properDivisors) (c : ℕ → ℕ)
    (hc : ∀ d ∈ D, c d ≤ 2 ^ (k + 1) - 1)
    (hsum : ∑ d ∈ D, c d * d = divisorSum (2 ^ k * B) - 2 * (2 ^ k * B)) :
    IsSemiperfect (2 ^ k * B) := by
  classical
  have hB1 : 1 ≤ B := hB.pos
  have hn1 : 1 ≤ 2 ^ k * B := Nat.mul_pos (Nat.one_le_pow k 2 (by decide)) hB1
  rw [isSemiperfect_iff_subsetSum_abundance hn1 hab]
  let J : ℕ → Finset ℕ := fun d =>
    if hd : d ∈ D then (exists_pow_two_subset_sum k (c d) (hc d hd)).choose else ∅
  have hJ_sub : ∀ d ∈ D, J d ⊆ Finset.range (k + 1) := fun d hd => by
    simp only [J, hd, ↓reduceDIte]
    exact (exists_pow_two_subset_sum k (c d) (hc d hd)).choose_spec.1
  have hJ_sum : ∀ d ∈ D, ∑ j ∈ J d, 2 ^ j = c d := fun d hd => by
    simp only [J, hd, ↓reduceDIte]
    exact (exists_pow_two_subset_sum k (c d) (hc d hd)).choose_spec.2
  let piece : ℕ → Finset ℕ := fun d => (J d).image (fun j => 2 ^ j * d)
  refine ⟨D.biUnion piece, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨d, hdD, hxP⟩
    rcases Finset.mem_image.mp hxP with ⟨j, hjJ, rfl⟩
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hJ_sub d hdD hjJ))
    rcases Nat.mem_properDivisors.mp (hD hdD) with ⟨hd_dvd, hd_lt⟩
    refine Nat.mem_properDivisors.mpr ⟨mul_dvd_mul (pow_dvd_pow 2 hj_le) hd_dvd, ?_⟩
    have hpow_le : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hj_le
    have hpow_pos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
    calc
      2 ^ j * d < 2 ^ j * B := mul_lt_mul_of_pos_left hd_lt hpow_pos
      _ ≤ 2 ^ k * B := Nat.mul_le_mul_right B hpow_le
  · have hdisj : (D : Set ℕ).PairwiseDisjoint piece := by
      intro d₁ hd₁ d₂ hd₂ hne
      change Disjoint (piece d₁) (piece d₂)
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨j₂, _, heq⟩
      have hod₁ : Odd d₁ := odd_of_dvd_odd hB (Nat.mem_properDivisors.mp (hD hd₁)).1
      have hod₂ : Odd d₂ := odd_of_dvd_odd hB (Nat.mem_properDivisors.mp (hD hd₂)).1
      exact hne (two_pow_mul_odd_inj hod₁ hod₂ heq.symm).2
    rw [Finset.sum_biUnion hdisj]
    calc
      ∑ d ∈ D, ∑ x ∈ piece d, x
          = ∑ d ∈ D, c d * d := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd_pos : 1 ≤ d :=
              Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp (hD hd)).1 hB1
            have hinj : ∀ a ∈ J d, ∀ b ∈ J d, 2 ^ a * d = 2 ^ b * d → a = b := by
              intro a _ b _ hEq
              have hod : Odd d := odd_of_dvd_odd hB (Nat.mem_properDivisors.mp (hD hd)).1
              exact (two_pow_mul_odd_inj hod hod hEq).1
            rw [Finset.sum_image hinj, ← Finset.sum_mul, hJ_sum d hd]
      _ = divisorSum (2 ^ k * B) - 2 * (2 ^ k * B) := hsum

/-- Any divisor of a coprime product `A * B` factors as `u * v` with `u ∣ A` and `v ∣ B`. -/
theorem exists_mul_dvd_of_coprime_dvd_mul {A B x : ℕ} (hcop : Nat.Coprime A B) (hx : x ∣ A * B) :
    ∃ u v : ℕ, u ∣ A ∧ v ∣ B ∧ x = u * v := by
  refine ⟨x.gcd A, x.gcd B, Nat.gcd_dvd_right x A, Nat.gcd_dvd_right x B, ?_⟩
  rw [← hcop.gcd_mul x, Nat.gcd_eq_left hx]

/-- Every divisor of `2^k * B` (`Odd B`) has the form `2^j * d` with `j ≤ k` and `d ∣ B`. -/
theorem eq_two_pow_mul_odd_of_dvd {k B x : ℕ} (hB : Odd B) (hx : x ∣ 2 ^ k * B) :
    ∃ j d : ℕ, j ≤ k ∧ d ∣ B ∧ x = 2 ^ j * d := by
  obtain ⟨u, d, hu, hd, rfl⟩ := exists_mul_dvd_of_coprime_dvd_mul (coprime_two_pow_of_odd k hB) hx
  obtain ⟨j, hj_le, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  exact ⟨j, d, hj_le, hd, rfl⟩

/-- **Converse Binary-Basis Extraction for `Δ(2^k * B) < B` (`Odd B`)**:
If `2^k * B` is semiperfect with `2 * (2^k * B) ≤ σ(2^k * B)` and `Δ = σ(2^k * B) - 2 * (2^k * B) < B`,
then `Δ` is a `ℕ`-linear combination of `{d ∈ B.properDivisors | d ≤ Δ}` with coefficients at most
`2^(k+1) - 1`. -/
theorem exists_linear_comb_of_isSemiperfect_two_pow_mul {k B : ℕ} (hB : Odd B)
    (hab : 2 * (2 ^ k * B) ≤ divisorSum (2 ^ k * B))
    (hΔ_lt : divisorSum (2 ^ k * B) - 2 * (2 ^ k * B) < B)
    (hsp : IsSemiperfect (2 ^ k * B)) :
    let Δ := divisorSum (2 ^ k * B) - 2 * (2 ^ k * B)
    let D := B.properDivisors.filter (fun d => d ≤ Δ)
    ∃ c : ℕ → ℕ, (∀ d ∈ D, c d ≤ 2 ^ (k + 1) - 1) ∧ ∑ d ∈ D, c d * d = Δ := by
  classical
  dsimp only
  set Δ := divisorSum (2 ^ k * B) - 2 * (2 ^ k * B)
  set D := B.properDivisors.filter (fun d => d ≤ Δ)
  have hB1 : 1 ≤ B := hB.pos
  have hn1 : 1 ≤ 2 ^ k * B := Nat.mul_pos (Nat.one_le_pow k 2 (by decide)) hB1
  obtain ⟨T, hT, hsumT⟩ := (isSemiperfect_iff_subsetSum_abundance hn1 hab).mp hsp
  let J : ℕ → Finset ℕ := fun d => (Finset.range (k + 1)).filter (fun j => 2 ^ j * d ∈ T)
  let c : ℕ → ℕ := fun d => ∑ j ∈ J d, 2 ^ j
  refine ⟨c, ?_, ?_⟩
  · intro d _
    calc
      c d = ∑ j ∈ J d, 2 ^ j := rfl
      _ ≤ ∑ j ∈ Finset.range (k + 1), 2 ^ j :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 2 ^ (k + 1) - 1 := geom_sum_two k
  · -- Partition `T` as `D.biUnion (fun d => (J d).image (fun j => 2 ^ j * d))`.
    let piece : ℕ → Finset ℕ := fun d => (J d).image (fun j => 2 ^ j * d)
    have hTeq : T = D.biUnion piece := by
      ext x
      simp only [Finset.mem_biUnion, piece, J, Finset.mem_image, Finset.mem_filter,
        Finset.mem_range]
      constructor
      · intro hxT
        have hx_le : x ≤ Δ := by
          dsimp only [Δ]
          rw [← hsumT]
          exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hxT
        have hx_dvd : x ∣ 2 ^ k * B := (Nat.mem_properDivisors.mp (hT hxT)).1
        obtain ⟨j, d, hj_le, hd_dvd, rfl⟩ := eq_two_pow_mul_odd_of_dvd hB hx_dvd
        have hpow_pos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
        have hd_le : d ≤ Δ := le_trans (Nat.le_mul_of_pos_left d hpow_pos) hx_le
        have hd_lt : d < B := lt_of_le_of_lt hd_le hΔ_lt
        refine ⟨d, Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩, hd_le⟩,
          j, ⟨Nat.lt_succ_of_le hj_le, hxT⟩, rfl⟩
      · rintro ⟨d, _, j, ⟨_, hxT⟩, rfl⟩
        exact hxT
    have hdisj : (D : Set ℕ).PairwiseDisjoint piece := by
      intro d₁ hd₁ d₂ hd₂ hne
      change Disjoint (piece d₁) (piece d₂)
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨j₂, _, heq⟩
      have hod₁ : Odd d₁ :=
        odd_of_dvd_odd hB (Nat.mem_properDivisors.mp (Finset.mem_filter.mp hd₁).1).1
      have hod₂ : Odd d₂ :=
        odd_of_dvd_odd hB (Nat.mem_properDivisors.mp (Finset.mem_filter.mp hd₂).1).1
      exact hne (two_pow_mul_odd_inj hod₁ hod₂ heq.symm).2
    dsimp only [Δ]
    rw [← hsumT, hTeq, Finset.sum_biUnion hdisj]
    symm
    refine Finset.sum_congr rfl fun d hd => ?_
    have hinj : ∀ a ∈ J d, ∀ b ∈ J d, 2 ^ a * d = 2 ^ b * d → a = b := by
      intro a _ b _ hEq
      have hod : Odd d :=
        odd_of_dvd_odd hB (Nat.mem_properDivisors.mp (Finset.mem_filter.mp hd).1).1
      exact (two_pow_mul_odd_inj hod hod hEq).1
    rw [Finset.sum_image hinj, ← Finset.sum_mul]

/-! ## Classical Two-Prime Non-Weirdness (Benkoski–Erdős 1974) -/

/-- Every prime power `p^a` (`p` prime) is strictly deficient. -/
theorem isDeficient_prime_pow {p a : ℕ} (hp : Nat.Prime p) : IsDeficient (p ^ a) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpow : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
  refine ⟨hpow, ?_⟩
  have hid := divisorSum_prime_pow_mul_pred (e := a) hp
  have h1 : p ^ (a + 1) = p * p ^ a := by ring
  set p1 : ℕ := p - 1
  have hp_eq : p = p1 + 1 := by omega
  have hp1_pos : 1 ≤ p1 := by omega
  change divisorSum (p ^ a) * p1 = p ^ (a + 1) - 1 at hid
  rw [h1] at hid
  have hppa : 1 ≤ p * p ^ a := Nat.mul_pos hp.pos hpow
  have hlt1 : divisorSum (p ^ a) * p1 < p * p ^ a := by omega
  have h2p : p ≤ 2 * p1 := by omega
  have hle2 : p * p ^ a ≤ (2 * p ^ a) * p1 := by
    calc p * p ^ a ≤ (2 * p1) * p ^ a := Nat.mul_le_mul_right (p ^ a) h2p
      _ = (2 * p ^ a) * p1 := by ring
  exact (Nat.mul_lt_mul_right (by omega : 0 < p1)).mp (lt_of_lt_of_le hlt1 hle2)

/-- Every product of two odd prime powers `p^a * q^b` (`3 ≤ p < q`) is strictly deficient. -/
theorem isDeficient_mul_odd_prime_pows {p q a b : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp3 : 3 ≤ p) (hpq : p < q) :
    IsDeficient (p ^ a * q ^ b) := by
  have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
    ((hp.coprime_iff_not_dvd.mpr fun h => by
      have := hq.eq_one_or_self_of_dvd p h; omega).pow_left a).pow_right b
  have hpa : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
  have hqb : 1 ≤ q ^ b := Nat.one_le_pow b q hq.pos
  refine ⟨Nat.mul_pos hpa hqb, ?_⟩
  rw [divisorSum_mul_of_coprime hcop]
  have hid1 := divisorSum_prime_pow_mul_pred (e := a) hp
  have hid2 := divisorSum_prime_pow_mul_pred (e := b) hq
  have hq5 : 5 ≤ q := by
    by_cases hq4 : q = 4
    · subst hq4; exact False.elim ((by decide : ¬ Nat.Prime 4) hq)
    · omega
  have h1 : p ^ (a + 1) = p * p ^ a := by ring
  have h2 : q ^ (b + 1) = q * q ^ b := by ring
  -- `σ(p^a)*(p-1) < p * p^a` and `σ(q^b)*(q-1) < q * q^b`, while `p * q < 2 * (p - 1) * (q - 1)` for `p ≥ 3, q ≥ 5`!
  have hpq_ineq : p * q ≤ 2 * (p - 1) * (q - 1) := by
    have : (p - 2) * (q - 2) ≥ 1 * 3 := Nat.mul_le_mul (by omega) (by omega)
    zify [show 2 ≤ p by omega, show 2 ≤ q by omega, show 1 ≤ p by omega, show 1 ≤ q by omega] at this ⊢
    nlinarith
  have hprod : (divisorSum (p ^ a) * (p - 1)) * (divisorSum (q ^ b) * (q - 1)) <
      (p * p ^ a) * (q * q ^ b) := by
    rw [hid1, hid2, h1, h2]
    have hp_pos : 1 ≤ p * p ^ a := by nlinarith
    have hq_pos : 1 ≤ q * q ^ b := by nlinarith
    exact Nat.mul_lt_mul'' (by omega) (by omega)
  have hrhs : (p * p ^ a) * (q * q ^ b) ≤ 2 * (p - 1) * (q - 1) * (p ^ a * q ^ b) := by
    calc (p * p ^ a) * (q * q ^ b)
        = (p * q) * (p ^ a * q ^ b) := by ring
      _ ≤ (2 * (p - 1) * (q - 1)) * (p ^ a * q ^ b) :=
          Nat.mul_le_mul_right _ hpq_ineq
  have hpos_den : 0 < (p - 1) * (q - 1) := by nlinarith
  have hlt_scaled : divisorSum (p ^ a) * divisorSum (q ^ b) * ((p - 1) * (q - 1)) <
      2 * (p ^ a * q ^ b) * ((p - 1) * (q - 1)) := by
    calc divisorSum (p ^ a) * divisorSum (q ^ b) * ((p - 1) * (q - 1))
        = (divisorSum (p ^ a) * (p - 1)) * (divisorSum (q ^ b) * (q - 1)) := by ring
      _ < (p * p ^ a) * (q * q ^ b) := hprod
      _ ≤ 2 * (p - 1) * (q - 1) * (p ^ a * q ^ b) := hrhs
      _ = 2 * (p ^ a * q ^ b) * ((p - 1) * (q - 1)) := by ring
  exact (Nat.mul_lt_mul_right hpos_den).mp hlt_scaled

/-- No product `2^a * q^b` (`q` odd prime) is ever weird: for `q ≤ 2^(a+1) - 1`, `2^a * q` is
perfect or semiperfect (hence `2^a * q^b` is semiperfect for `b ≥ 1`), while for `q > 2^(a+1) - 1`,
`q ≥ 2^(a+1) + 1` makes `2^a * q^b` strictly deficient for all `b`. -/
theorem not_isWeird_two_pow_mul_odd_prime_pow {a b q : ℕ} (hq : Nat.Prime q) (hq_odd : Odd q) :
    ¬ IsWeird (2 ^ a * q ^ b) := by
  by_cases ha0 : a = 0
  · subst ha0
    intro hw
    have hdef := (isDeficient_prime_pow (a := b) hq).2
    have hgt := hw.1.2
    rw [pow_zero, one_mul] at hgt
    omega
  by_cases hb0 : b = 0
  · subst hb0
    intro hw
    have hdef := (isDeficient_prime_pow (a := a) Nat.prime_two).2
    have hgt := hw.1.2
    rw [pow_zero, mul_one] at hgt
    omega
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
  set S : ℕ := 2 ^ (a + 1) - 1
  have hS_add : S + 1 = 2 * 2 ^ a := by
    have h1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow (a + 1) 2 (by decide)
    have h2 : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
    omega
  by_cases hq_le : q ≤ S
  · intro hw
    have hsp_base : IsSemiperfect (2 ^ a * q) := by
      have hab : 2 * (2 ^ a * q) ≤ divisorSum (2 ^ a * q) := by
        rw [divisorSum_two_pow_mul_odd a hq_odd, divisorSum_prime hq]
        change 2 * (2 ^ a * q) ≤ S * (q + 1)
        have h2q : 2 * (2 ^ a * q) = (S + 1) * q := by rw [hS_add]; ring
        rw [h2q]
        nlinarith
      have h1_prop : 1 ∈ q.properDivisors :=
        Nat.mem_properDivisors.mpr ⟨one_dvd q, hq.one_lt⟩
      refine isSemiperfect_two_pow_mul_of_linear_comb hq_odd hab {1}
        (Finset.singleton_subset_iff.mpr h1_prop)
        (fun _ => S - q) ?_ ?_
      · intro d _
        change S - q ≤ S
        omega
      · rw [Finset.sum_singleton, mul_one, divisorSum_two_pow_mul_odd a hq_odd, divisorSum_prime hq]
        change S - q = S * (q + 1) - 2 * (2 ^ a * q)
        have h2q : 2 * (2 ^ a * q) = (S + 1) * q := by rw [hS_add]; ring
        rw [h2q]
        have hge : (S + 1) * q ≤ S * (q + 1) := by nlinarith
        zify [hq_le, hge]
        ring
    have hdvd : (2 ^ a * q) ∣ (2 ^ a * q ^ b) := by
      refine ⟨q ^ (b - 1), ?_⟩
      calc 2 ^ a * q ^ b = 2 ^ a * (q * q ^ (b - 1)) := by
            rw [← pow_succ', show b - 1 + 1 = b by omega]
        _ = (2 ^ a * q) * q ^ (b - 1) := by ring
    exact not_isSemiperfect_of_isWeird_of_dvd hw hdvd hsp_base
  · intro hw
    have hq_ge : 2 ^ (a + 1) + 1 ≤ q := by
      rcases hq_odd with ⟨m, rfl⟩
      have hpow_even : Even (2 ^ (a + 1)) := by
        rw [even_iff_two_dvd]
        exact dvd_pow_self 2 (by omega)
      rcases hpow_even with ⟨t, ht⟩
      omega
    have hsig : divisorSum (2 ^ a * q ^ b) < 2 * (2 ^ a * q ^ b) := by
      rw [divisorSum_two_pow_mul_odd a hq_odd.pow]
      change S * divisorSum (q ^ b) < 2 * (2 ^ a * q ^ b)
      have hid := divisorSum_prime_pow_mul_pred (e := b) hq
      set q1 : ℕ := q - 1
      have hq_eq : q = q1 + 1 := by have := hq.two_le; omega
      have hq1_pos : 1 ≤ q1 := by have := hq.two_le; omega
      change divisorSum (q ^ b) * q1 = q ^ (b + 1) - 1 at hid
      have hqb_pos : 1 ≤ q ^ b := Nat.one_le_pow b q hq.pos
      have h1 : q ^ (b + 1) = q * q ^ b := by ring
      have key : S * q ≤ (S + 1) * q1 := by
        have hSq : S + 2 ≤ q := by omega
        rw [hq_eq] at hSq ⊢
        nlinarith
      have hS_pos : 1 ≤ S := by
        have : 2 ≤ 2 ^ (a + 1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul_left 2 (Nat.one_le_pow a 2 (by decide))
        omega
      have hscaled : (S * divisorSum (q ^ b)) * q1 < (2 * (2 ^ a * q ^ b)) * q1 := by
        calc (S * divisorSum (q ^ b)) * q1
            = S * (divisorSum (q ^ b) * q1) := by ring
          _ = S * (q * q ^ b - 1) := by rw [hid, h1]
          _ < S * (q * q ^ b) := by
              refine Nat.mul_lt_mul_of_pos_left ?_ hS_pos
              have : 1 ≤ q * q ^ b := by nlinarith
              omega
          _ = (S * q) * q ^ b := by ring
          _ ≤ ((S + 1) * q1) * q ^ b := Nat.mul_le_mul_right _ key
          _ = (2 * (2 ^ a * q ^ b)) * q1 := by rw [hS_add]; ring
      exact (Nat.mul_lt_mul_right (by omega : 0 < q1)).mp hscaled
    have hgt := hw.1.2
    omega

end TruthMines.PrimitiveWeirdPrimePowers
