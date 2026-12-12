import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sophie Germain Primes, Safe Primes, and Cunningham Chains

Core definitions, infinitude equivalences, closed-form Cunningham recurrences, and local residue
obstructions for Sophie Germain primes (`p` prime with `2 * p + 1` prime), safe primes, and
Cunningham chains of the first and second kinds.
-/

set_option autoImplicit false

namespace TruthMines.SophieGermainPrimes

/-- A natural number `p` is a **Sophie Germain prime** if both `p` and `2 * p + 1` are prime. -/
def IsSophieGermainPrime (p : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime (2 * p + 1)

/-- A natural number `q` is a **safe prime** if `q = 2 * p + 1` for a Sophie Germain prime `p`. -/
def IsSafePrime (q : ℕ) : Prop :=
  ∃ p : ℕ, IsSophieGermainPrime p ∧ q = 2 * p + 1

/-- **Sophie Germain Prime Infinitude Conjecture**:
there are infinitely many primes `p` such that `2 * p + 1` is also prime. -/
def SophieGermainPrimeInfinitudeConjecture : Prop :=
  {p : ℕ | IsSophieGermainPrime p}.Infinite

/-- Closed-form `j`-th term `2^j * (p + 1) - 1` of the first-kind Cunningham orbit starting at `p`. -/
def cunninghamFirstTerm (j p : ℕ) : ℕ :=
  2 ^ j * (p + 1) - 1

/-- Closed-form `j`-th term `2^j * (p - 1) + 1` of the second-kind Cunningham orbit starting at `p`. -/
def cunninghamSecondTerm (j p : ℕ) : ℕ :=
  2 ^ j * (p - 1) + 1

/-- A prime `p` initiates a **Cunningham chain of the first kind** of length `len` if every
iterate `cunninghamFirstTerm j p` for `0 ≤ j < len` is prime. -/
def IsCunninghamChainFirstKind (len p : ℕ) : Prop :=
  ∀ j < len, Nat.Prime (cunninghamFirstTerm j p)

/-- A prime `p` initiates a **Cunningham chain of the second kind** of length `len` if every
iterate `cunninghamSecondTerm j p` for `0 ≤ j < len` is prime. -/
def IsCunninghamChainSecondKind (len p : ℕ) : Prop :=
  ∀ j < len, Nat.Prime (cunninghamSecondTerm j p)

@[simp]
theorem cunninghamFirstTerm_zero (p : ℕ) : cunninghamFirstTerm 0 p = p := by
  simp [cunninghamFirstTerm]

theorem cunninghamFirstTerm_one (p : ℕ) : cunninghamFirstTerm 1 p = 2 * p + 1 := by
  unfold cunninghamFirstTerm
  omega

theorem one_le_two_pow_mul_succ (j p : ℕ) : 1 ≤ 2 ^ j * (p + 1) := by
  have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
  have hp : 1 ≤ p + 1 := by omega
  exact Nat.mul_le_mul hpow hp

theorem cunninghamFirstTerm_add_one (j p : ℕ) :
    cunninghamFirstTerm j p + 1 = 2 ^ j * (p + 1) :=
  Nat.sub_add_cancel (one_le_two_pow_mul_succ j p)

theorem cunninghamFirstTerm_succ (j p : ℕ) :
    cunninghamFirstTerm (j + 1) p = 2 * cunninghamFirstTerm j p + 1 := by
  have hcur := cunninghamFirstTerm_add_one j p
  have hnext := cunninghamFirstTerm_add_one (j + 1) p
  have hpow : 2 ^ (j + 1) * (p + 1) = 2 * (2 ^ j * (p + 1)) := by
    rw [pow_succ']
    ring
  omega

theorem cunninghamFirstTerm_strictMono_left (p : ℕ) :
    StrictMono (fun j => cunninghamFirstTerm j p) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  rw [cunninghamFirstTerm_succ]
  omega

@[simp]
theorem cunninghamSecondTerm_zero {p : ℕ} (hp : 1 ≤ p) : cunninghamSecondTerm 0 p = p := by
  unfold cunninghamSecondTerm
  omega

theorem cunninghamSecondTerm_succ (j p : ℕ) :
    cunninghamSecondTerm (j + 1) p = 2 * cunninghamSecondTerm j p - 1 := by
  unfold cunninghamSecondTerm
  have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
  have hstep : 2 ^ (j + 1) * (p - 1) = 2 * (2 ^ j * (p - 1)) := by
    rw [pow_succ']
    ring
  omega

/-- A Sophie Germain prime is equivalently a Cunningham chain of the first kind of length two. -/
theorem isSophieGermainPrime_iff_cunninghamFirst_2 (p : ℕ) :
    IsSophieGermainPrime p ↔ IsCunninghamChainFirstKind 2 p := by
  constructor
  · rintro ⟨hp, hsafe⟩ j hj
    have hjCases : j = 0 ∨ j = 1 := by omega
    rcases hjCases with rfl | rfl
    · simpa using hp
    · simpa [cunninghamFirstTerm_one] using hsafe
  · intro hchain
    exact ⟨by simpa using hchain 0 (by omega),
           by simpa [cunninghamFirstTerm_one] using hchain 1 (by omega)⟩

/-- Infinitude of Sophie Germain primes is equivalent to unboundedness. -/
theorem sophieGermainPrimeInfinitude_iff_unbounded :
    SophieGermainPrimeInfinitudeConjecture ↔ ∀ N : ℕ, ∃ p ≥ N, IsSophieGermainPrime p := by
  rw [SophieGermainPrimeInfinitudeConjecture]
  constructor
  · intro hinf N
    by_contra hnot
    apply hinf
    refine (Finset.range N).finite_toSet.subset (fun p hp => ?_)
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hnot ⟨p, Nat.le_of_not_lt hge, hp⟩
  · intro hunb hfin
    have hbound : ∀ s : Finset ℕ, ∃ B : ℕ, ∀ x ∈ s, x < B := fun s =>
      Finset.induction_on s ⟨0, by simp⟩ fun a s _ ⟨B, hB⟩ =>
        ⟨max (a + 1) B, fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · omega
          · have := hB x hx; omega⟩
    obtain ⟨B, hB⟩ := hbound hfin.toFinset
    obtain ⟨p, hge, hp⟩ := hunb B
    have hlt : p < B := hB p (hfin.mem_toFinset.mpr hp)
    omega

/-- Infinitude of Sophie Germain primes is equivalent to infinitude of safe primes. -/
theorem sophieGermainPrimeInfinitude_iff_safePrimeInfinitude :
    SophieGermainPrimeInfinitudeConjecture ↔ {q : ℕ | IsSafePrime q}.Infinite := by
  have himg : {q : ℕ | IsSafePrime q} = (fun p : ℕ => 2 * p + 1) '' {p : ℕ | IsSophieGermainPrime p} := by
    ext q
    simp only [Set.mem_ofPred_eq, IsSafePrime, Set.mem_image]
    constructor <;> rintro ⟨p, hp, heq⟩ <;> exact ⟨p, hp, heq.symm⟩
  rw [himg, SophieGermainPrimeInfinitudeConjecture]
  have hinj : Function.Injective (fun p : ℕ => 2 * p + 1) :=
    fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega
  exact (Set.infinite_image_iff hinj.injOn).symm

/-! ## Local Congruence Laws for Sophie Germain and Safe Primes -/

/-- Small witness: `2`, `3`, `5`, `11`, `23`, and `29` are Sophie Germain primes. -/
theorem small_sophieGermainPrimes :
    IsSophieGermainPrime 2 ∧ IsSophieGermainPrime 3 ∧ IsSophieGermainPrime 5 ∧
    IsSophieGermainPrime 11 ∧ IsSophieGermainPrime 23 ∧ IsSophieGermainPrime 29 := by
  unfold IsSophieGermainPrime
  decide

/-- Every Sophie Germain prime `p > 3` satisfies `p % 6 = 5` (in particular `p ≡ 2 (mod 3)`). -/
theorem mod_6_eq_5_of_sophieGermainPrime_gt_3 {p : ℕ}
    (hsg : IsSophieGermainPrime p) (hgt : 3 < p) :
    p % 6 = 5 := by
  rcases hsg with ⟨hp, hsafe⟩
  have hnot_even : p % 2 ≠ 0 := by
    intro hev
    rcases hp.eq_two_or_odd with rfl | hodd <;> omega
  have hnot_div_three : p % 3 ≠ 0 := by
    intro h3
    have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h3
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hEq <;> omega
  have hnot_one_mod_three : p % 3 ≠ 1 := by
    intro h1
    have hdvd : 3 ∣ 2 * p + 1 := ⟨(2 * p + 1) / 3, by omega⟩
    rcases (Nat.dvd_prime hsafe).mp hdvd with hA | hB <;> omega
  omega

/-- Every safe prime `q = 2 * p + 1` associated to `p > 3` satisfies `q % 12 = 11`. -/
theorem safePrime_mod_12_eq_11_of_gt_3 {p : ℕ}
    (hsg : IsSophieGermainPrime p) (hgt : 3 < p) :
    (2 * p + 1) % 12 = 11 := by
  have hm6 := mod_6_eq_5_of_sophieGermainPrime_gt_3 hsg hgt
  omega

/-- Every Sophie Germain prime `p > 5` lies in `{11, 23, 29}` modulo `30`. -/
theorem mod_30_of_sophieGermainPrime_gt_5 {p : ℕ}
    (hsg : IsSophieGermainPrime p) (hgt : 5 < p) :
    p % 30 = 11 ∨ p % 30 = 23 ∨ p % 30 = 29 := by
  have hm6 := mod_6_eq_5_of_sophieGermainPrime_gt_3 hsg (by omega)
  rcases hsg with ⟨hp, hsafe⟩
  have hnot_zero_mod_five : p % 5 ≠ 0 := by
    intro h0
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) with h1 | h5 <;> omega
  have hnot_two_mod_five : p % 5 ≠ 2 := by
    intro h2
    have hdvd : 5 ∣ 2 * p + 1 := ⟨(2 * p + 1) / 5, by omega⟩
    rcases (Nat.dvd_prime hsafe).mp hdvd with h1 | h5 <;> omega
  omega

end TruthMines.SophieGermainPrimes
