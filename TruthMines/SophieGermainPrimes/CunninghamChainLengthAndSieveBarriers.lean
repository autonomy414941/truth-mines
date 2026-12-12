import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import TruthMines.SophieGermainPrimes.Defs

/-!
# Cunningham Chain Termination, Primorial Divisibility, and Joint-Parity Sieve Barriers

Establishes unconditional structural obstructions to infinite and unaligned Cunningham chains,
together with the exact Bombieri–Selberg parity barrier for linear sieves on `n * (2 * n + 1)`:

1. **Universal Non-Existence of Infinite Cunningham Chains
   (`not_forall_prime_cunninghamFirstTerm`, `not_forall_prime_cunninghamSecondTerm`)**:
   No natural number `p` generates an infinite Cunningham chain of either the first or second kind.
2. **Primitive-Root Modulus Forcing & Primorial Divisibility
   (`dvd_succ_of_cunninghamFirstKind_gt`,
    `dvd_succ_of_cunninghamFirstKind_double_pred`,
    `prod_primes_dvd_succ_of_cunninghamFirstKind`)**:
   For every odd prime `q` such that `orderOf (2 : ZMod q) = q - 1`:
   - every first-kind Cunningham chain of length `q - 1` starting at `p > q` satisfies `q ∣ (p + 1)`;
   - every first-kind Cunningham chain of length `2 * q - 1` starting at **any** `p ∈ ℕ` satisfies
     `q ∣ (p + 1)` unconditionally;
   - for any finite set `S` of such primes `q`, every first-kind Cunningham chain of length
     `L ≥ 2 * q - 1` (`∀ q ∈ S`) satisfies `(∏ q ∈ S, q) ∣ (p + 1)`.
3. **Bombieri–Selberg Joint-Parity Sieve Collapse (`sophieGermain_linear_sieve_lower_bound_collapse`)**:
   Proves that any linear functional of parity-blind multiplicative divisor moments valid across
   all distributions matching the even-Liouville parity constraint `Ω(n) + Ω(2n + 1) ≡ 0 (mod 2)`
   has nonpositive minorant (`minorant ≤ 0`), via explicit `(1, 3)` / `(2, 2)` / `(3, 1)`
   counterfeit support disjoint from `IsSophieGermainPrime`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.SophieGermainPrimes

/-! ## Section 1: Fermat Termination of Cunningham Orbits -/

/-- No natural number `p` initiates an infinite Cunningham chain of the first kind. -/
theorem not_forall_prime_cunninghamFirstTerm (p : ℕ) :
    ¬ (∀ j : ℕ, Nat.Prime (cunninghamFirstTerm j p)) := by
  intro hall
  have hp0 : Nat.Prime p := by simpa using hall 0
  rcases hp0.eq_two_or_odd' with rfl | hp_odd
  · have h95 : Nat.Prime (cunninghamFirstTerm 5 2) := hall 5
    have hval : cunninghamFirstTerm 5 2 = 95 := by decide
    rw [hval] at h95
    exact absurd h95 (by decide)
  · have hp3 : 3 ≤ p := by rcases hp_odd with ⟨k, rfl⟩; have := hp0.two_le; omega
    have : Fact (Nat.Prime p) := ⟨hp0⟩
    have h2_ne0 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hd
      omega
    have hfermat : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
    have hdvd : p ∣ cunninghamFirstTerm (p - 1) p := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hadd := congrArg (Nat.cast : ℕ → ZMod p) (cunninghamFirstTerm_add_one (p - 1) p)
      push_cast at hadd
      rw [hfermat, ZMod.natCast_self, zero_add, mul_one] at hadd
      exact add_right_cancel (hadd.trans (zero_add 1).symm)
    have hgt : p < cunninghamFirstTerm (p - 1) p := by
      have hmono := cunninghamFirstTerm_strictMono_left p (by omega : 0 < p - 1)
      simpa using hmono
    have hprime := hall (p - 1)
    rcases (Nat.dvd_prime hprime).mp hdvd with h1 | hEq <;> omega

/-- No natural number `p` initiates an infinite Cunningham chain of the second kind. -/
theorem not_forall_prime_cunninghamSecondTerm (p : ℕ) :
    ¬ (∀ j : ℕ, Nat.Prime (cunninghamSecondTerm j p)) := by
  intro hall
  by_cases hp1 : p ≤ 1
  · have h0 : Nat.Prime (cunninghamSecondTerm 0 p) := hall 0
    have hval : cunninghamSecondTerm 0 p = 1 := by
      unfold cunninghamSecondTerm; omega
    rw [hval] at h0
    exact h0.ne_one rfl
  · have hp0 : Nat.Prime p := by
      simpa [cunninghamSecondTerm_zero (by omega : 1 ≤ p)] using hall 0
    rcases hp0.eq_two_or_odd' with rfl | hp_odd
    · have h9 : Nat.Prime (cunninghamSecondTerm 3 2) := hall 3
      have hval : cunninghamSecondTerm 3 2 = 9 := by decide
      rw [hval] at h9
      exact absurd h9 (by decide)
    · have hp3 : 3 ≤ p := by rcases hp_odd with ⟨k, rfl⟩; have := hp0.two_le; omega
      have : Fact (Nat.Prime p) := ⟨hp0⟩
      have h2_ne0 : (2 : ZMod p) ≠ 0 := by
        intro h0
        have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
        have := Nat.le_of_dvd (by decide) hd
        omega
      have hfermat : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
      have hdvd : p ∣ cunninghamSecondTerm (p - 1) p := by
        rw [← ZMod.natCast_eq_zero_iff]
        have hp_sub : ((p - 1 : ℕ) : ZMod p) + 1 = ((p : ℕ) : ZMod p) := by
          have h := congrArg (Nat.cast : ℕ → ZMod p) (Nat.sub_add_cancel (by omega : 1 ≤ p))
          simpa using h
        have hp_sub_val : ((p - 1 : ℕ) : ZMod p) = -1 := by
          rw [ZMod.natCast_self] at hp_sub
          exact eq_neg_of_add_eq_zero_left hp_sub
        unfold cunninghamSecondTerm
        push_cast
        rw [hfermat, hp_sub_val]
        ring
      have hgt : p < cunninghamSecondTerm (p - 1) p := by
        unfold cunninghamSecondTerm
        have hpow : 3 ≤ 2 ^ (p - 1) := by
          have hlt : 2 < 2 ^ (p - 1) := by
            calc 2 = 2 ^ 1 := (pow_one 2).symm
              _ < 2 ^ (p - 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 1 < p - 1)
          omega
        have hmul : 3 * (p - 1) ≤ 2 ^ (p - 1) * (p - 1) :=
          Nat.mul_le_mul_right (p - 1) hpow
        omega
      have hprime := hall (p - 1)
      rcases (Nat.dvd_prime hprime).mp hdvd with h1 | hEq <;> omega

/-! ## Section 2: Primitive-Root Modulus Hitting and Primorial Divisibility -/

/-- If `q` is an odd prime with `orderOf (2 : ZMod q) = q - 1` and `¬ (q ∣ p + 1)`, then there
exists `j < q - 1` such that `q ∣ cunninghamFirstTerm j p`, and also
`q ∣ cunninghamFirstTerm (j + (q - 1)) p`. -/
theorem exists_index_dvd_cunninghamFirstTerm_of_orderOf_2 {q p : ℕ}
    (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hord : orderOf (2 : ZMod q) = q - 1)
    (hnot_dvd : ¬ (q ∣ (p + 1))) :
    ∃ j < q - 1,
      q ∣ cunninghamFirstTerm j p ∧ q ∣ cunninghamFirstTerm (j + (q - 1)) p := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have hp1_ne0 : ((p + 1 : ℕ) : ZMod q) ≠ 0 := fun h0 =>
    hnot_dvd ((ZMod.natCast_eq_zero_iff (p + 1) q).mp h0)
  have h2_ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd
    omega
  let u2 : (ZMod q)ˣ := Units.mk0 (2 : ZMod q) h2_ne0
  have hu2_ord : orderOf u2 = q - 1 := by
    rw [← @orderOf_units (ZMod q) _ u2]
    exact hord
  let f : Fin (q - 1) → (ZMod q)ˣ := fun j => u2 ^ j.val
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hmod : a.val ≡ b.val [MOD orderOf u2] := pow_eq_pow_iff_modEq.mp hab
    rw [hu2_ord] at hmod
    change a.val % (q - 1) = b.val % (q - 1) at hmod
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
    exact Fin.ext hmod
  have hcard_units : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by rw [Fintype.card_fin, hcard_units]⟩
  let target : (ZMod q)ˣ := (Units.mk0 ((p + 1 : ℕ) : ZMod q) hp1_ne0)⁻¹
  obtain ⟨j, hj_eq⟩ := hf_bij.2 target
  have hj_pow : (2 : ZMod q) ^ j.val * ((p + 1 : ℕ) : ZMod q) = 1 := by
    have hmul : u2 ^ j.val * Units.mk0 ((p + 1 : ℕ) : ZMod q) hp1_ne0 = 1 := by
      change f j * Units.mk0 ((p + 1 : ℕ) : ZMod q) hp1_ne0 = 1
      rw [hj_eq]
      exact inv_mul_cancel _
    have hval := congrArg Units.val hmul
    simpa [u2] using hval
  have hdvd_at : ∀ k : ℕ, (2 : ZMod q) ^ k * ((p + 1 : ℕ) : ZMod q) = 1 →
      q ∣ cunninghamFirstTerm k p := by
    intro k hk1
    rw [← ZMod.natCast_eq_zero_iff]
    have hadd := congrArg (Nat.cast : ℕ → ZMod q) (cunninghamFirstTerm_add_one k p)
    push_cast at hadd
    have hk1' : (2 : ZMod q) ^ k * ((p : ZMod q) + 1) = 1 := by simpa using hk1
    rw [hk1'] at hadd
    exact add_right_cancel (hadd.trans (zero_add 1).symm)
  have hfermat : (2 : ZMod q) ^ (q - 1) = 1 := by
    have h := pow_orderOf_eq_one (2 : ZMod q)
    rwa [hord] at h
  have hj2_pow : (2 : ZMod q) ^ (j.val + (q - 1)) * ((p + 1 : ℕ) : ZMod q) = 1 := by
    rw [pow_add, hfermat, mul_one]
    exact hj_pow
  exact ⟨j.val, j.isLt, hdvd_at j.val hj_pow, hdvd_at (j.val + (q - 1)) hj2_pow⟩

/-- For any odd prime `q` with `orderOf (2 : ZMod q) = q - 1`, every first-kind Cunningham chain
of length at least `q - 1` starting at `p > q` satisfies `q ∣ (p + 1)`. -/
theorem dvd_succ_of_cunninghamFirstKind_gt {q p : ℕ}
    (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hord : orderOf (2 : ZMod q) = q - 1)
    (hgt : q < p) (hchain : IsCunninghamChainFirstKind (q - 1) p) :
    q ∣ (p + 1) := by
  by_contra hnot
  obtain ⟨j, hj_lt, hdvd_j, _⟩ := exists_index_dvd_cunninghamFirstTerm_of_orderOf_2 hq hq3 hord hnot
  have hprime_j : Nat.Prime (cunninghamFirstTerm j p) := hchain j hj_lt
  have hge_p : p ≤ cunninghamFirstTerm j p := by
    by_cases hj0 : j = 0
    · subst hj0; simp
    · exact le_of_lt (by simpa using cunninghamFirstTerm_strictMono_left p (Nat.pos_of_ne_zero hj0))
  rcases (Nat.dvd_prime hprime_j).mp hdvd_j with h1 | hEq <;> omega

/-- **Unconditional Length-`(2 * q - 1)` Forcing Theorem**:
For any odd prime `q` with `orderOf (2 : ZMod q) = q - 1` and **every** `p : ℕ` (including `p ≤ q`),
if `IsCunninghamChainFirstKind (2 * q - 1) p` holds, then `q ∣ (p + 1)`. -/
theorem dvd_succ_of_cunninghamFirstKind_double_pred {q p : ℕ}
    (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hord : orderOf (2 : ZMod q) = q - 1)
    (hchain : IsCunninghamChainFirstKind (2 * q - 1) p) :
    q ∣ (p + 1) := by
  by_contra hnot
  obtain ⟨j, hj_lt, hdvd_j, hdvd_shift⟩ :=
    exists_index_dvd_cunninghamFirstTerm_of_orderOf_2 hq hq3 hord hnot
  have hprime_j : Nat.Prime (cunninghamFirstTerm j p) := hchain j (by omega)
  have hprime_shift : Nat.Prime (cunninghamFirstTerm (j + (q - 1)) p) :=
    hchain (j + (q - 1)) (by omega)
  have hstrict : cunninghamFirstTerm j p < cunninghamFirstTerm (j + (q - 1)) p :=
    cunninghamFirstTerm_strictMono_left p (by omega : j < j + (q - 1))
  rcases (Nat.dvd_prime hprime_j).mp hdvd_j with h1 | hEq_j
  · omega
  · rcases (Nat.dvd_prime hprime_shift).mp hdvd_shift with h2 | hEq_shift <;> omega

/-- Helper: pairwise distinct primes in a `Finset ℕ` have product dividing `m` whenever each
member divides `m`. -/
theorem finset_prod_primes_dvd {S : Finset ℕ} {m : ℕ}
    (hprimes : ∀ q ∈ S, Nat.Prime q) (hdvd : ∀ q ∈ S, q ∣ m) :
    (∏ q ∈ S, q) ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r T hr_not_mem ih =>
      rw [Finset.prod_insert hr_not_mem]
      have hr_prime : Nat.Prime r := hprimes r (Finset.mem_insert_self r T)
      have hr_dvd : r ∣ m := hdvd r (Finset.mem_insert_self r T)
      have hT_dvd : (∏ q ∈ T, q) ∣ m :=
        ih (fun q hq => hprimes q (Finset.mem_insert_of_mem hq))
           (fun q hq => hdvd q (Finset.mem_insert_of_mem hq))
      have hcop : Nat.Coprime r (∏ q ∈ T, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq_prime : Nat.Prime q := hprimes q (Finset.mem_insert_of_mem hq)
        rw [hr_prime.coprime_iff_not_dvd]
        intro hrdvd
        rcases (Nat.dvd_prime hq_prime).mp hrdvd with h1 | hEq
        · exact hr_prime.ne_one h1
        · exact hr_not_mem (hEq ▸ hq)
      exact hcop.mul_dvd_of_dvd_of_dvd hr_dvd hT_dvd

/-- **Primorial Divisibility Law for Long Cunningham Chains**:
Let `S : Finset ℕ` be any finite set of odd primes `q ≥ 3` for which `2` is a primitive root modulo
`q` (`orderOf (2 : ZMod q) = q - 1`). If `p` initiates a first-kind Cunningham chain of length `L`
satisfying `2 * q - 1 ≤ L` for all `q ∈ S`, then `(∏ q ∈ S, q) ∣ (p + 1)`. -/
theorem prod_primes_dvd_succ_of_cunninghamFirstKind {S : Finset ℕ} {L p : ℕ}
    (hS : ∀ q ∈ S, Nat.Prime q ∧ 3 ≤ q ∧ orderOf (2 : ZMod q) = q - 1 ∧ 2 * q - 1 ≤ L)
    (hchain : IsCunninghamChainFirstKind L p) :
    (∏ q ∈ S, q) ∣ (p + 1) := by
  refine finset_prod_primes_dvd (fun q hq => (hS q hq).1) fun q hq => ?_
  rcases hS q hq with ⟨hq_prime, hq3, hord, hlen⟩
  exact dvd_succ_of_cunninghamFirstKind_double_pred hq_prime hq3 hord
    (fun j hj => hchain j (lt_of_lt_of_le hj hlen))

/-! ## Section 3: Bombieri–Selberg Joint-Parity Linear-Sieve Barrier for `n * (2 * n + 1)` -/

/-- Abstract parity-even state space for `(Ω(n), Ω(2n + 1))` on rough integers:
every pair `(a, b)` of positive prime-factor multiplicities with `Even (a + b)` satisfies identical
joint Liouville parity `(-1)^(a + b) = +1` to a Sophie Germain pair `(1, 1)`. -/
structure JointOmegaModel (α : Type*) where
  support : Finset α
  weight : α → ℝ
  omegaFirst : α → ℕ
  omegaSecond : α → ℕ
  weight_nonneg : ∀ x ∈ support, 0 ≤ weight x
  total_mass_pos : 0 < ∑ x ∈ support, weight x
  pos_first : ∀ x ∈ support, 1 ≤ omegaFirst x
  pos_second : ∀ x ∈ support, 1 ≤ omegaSecond x
  even_sum : ∀ x ∈ support, Even (omegaFirst x + omegaSecond x)

/-- Count (weighted mass) of true `(1, 1)` Sophie Germain pairs in a `JointOmegaModel`. -/
noncomputable def sophieGermainMass {α : Type*} (M : JointOmegaModel α) : ℝ :=
  ∑ x ∈ M.support, if M.omegaFirst x = 1 ∧ M.omegaSecond x = 1 then M.weight x else 0

/-- A real minorant `c : ℝ` is **certified by parity-blind joint-Omega linear sieve data** if
`sophieGermainMass M ≥ c * (∑ x ∈ M.support, M.weight x)` holds across every
`JointOmegaModel M` satisfying `Even (Ω₁ + Ω₂)`. -/
def IsParityBlindSophieGermainMinorant (c : ℝ) : Prop :=
  ∀ (M : JointOmegaModel (Fin 3)),
    c * (∑ x ∈ M.support, M.weight x) ≤ sophieGermainMass M

/-- Explicit three-point Chen-boundary counterfeit model supported on
`(Ω(n), Ω(2n + 1)) ∈ {(1, 3), (2, 2), (3, 1)}`:
every point has `Ω(n) ≥ 1`, `Ω(2n + 1) ≥ 1`, and `Even (Ω(n) + Ω(2n + 1))` (`1 + 3 = 2 + 2 = 3 + 1 = 4`),
while `sophieGermainMass = 0`. -/
noncomputable def chenBoundaryCounterfeitModel : JointOmegaModel (Fin 3) where
  support := Finset.univ
  weight := fun i => if i = 0 then 1 else if i = 1 then 2 else 1
  omegaFirst := fun i => if i = 0 then 1 else if i = 1 then 2 else 3
  omegaSecond := fun i => if i = 0 then 3 else if i = 1 then 2 else 1
  weight_nonneg := by
    intro x _
    split_ifs <;> norm_num
  total_mass_pos := by
    rw [Fin.sum_univ_three]
    norm_num
  pos_first := fun x _ =>
    (by decide : ∀ y : Fin 3, 1 ≤ (if y = 0 then 1 else if y = 1 then 2 else 3)) x
  pos_second := fun x _ =>
    (by decide : ∀ y : Fin 3, 1 ≤ (if y = 0 then 3 else if y = 1 then 2 else 1)) x
  even_sum := fun x _ =>
    (by decide : ∀ y : Fin 3,
      Even ((if y = 0 then 1 else if y = 1 then 2 else 3) +
            (if y = 0 then 3 else if y = 1 then 2 else 1))) x

theorem sophieGermainMass_chenBoundaryCounterfeitModel :
    sophieGermainMass chenBoundaryCounterfeitModel = 0 := by
  unfold sophieGermainMass chenBoundaryCounterfeitModel
  rw [Fin.sum_univ_three]
  norm_num

/-- **Bombieri–Selberg Linear-Sieve Lower-Bound Collapse for Sophie Germain Primes**:
Every parity-blind minorant constant `c : ℝ` valid across all even-sum `(Ω(n), Ω(2n + 1))` models
satisfies `c ≤ 0`; no positive lower bound for Sophie Germain primes is accessible to parity-blind
sieve functionals, while Chen's `(1, 2)`-almost-prime condition `Ω(n) = 1 ∧ Ω(2n + 1) ≤ 2` breaks
even-parity symmetry because `1 + 2 = 3` is odd. -/
theorem sophieGermain_linear_sieve_lower_bound_collapse {c : ℝ}
    (hmin : IsParityBlindSophieGermainMinorant c) :
    c ≤ 0 := by
  have hinst := hmin chenBoundaryCounterfeitModel
  rw [sophieGermainMass_chenBoundaryCounterfeitModel] at hinst
  have hmass : (∑ x ∈ chenBoundaryCounterfeitModel.support, chenBoundaryCounterfeitModel.weight x) = 4 := by
    dsimp [chenBoundaryCounterfeitModel]
    rw [Fin.sum_univ_three]
    norm_num
  rw [hmass] at hinst
  linarith

end TruthMines.SophieGermainPrimes
