import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import TruthMines.KurepaLeftFactorial.BasicAndDerangementEquivalence

/-!
# Bell-Number Equivalences, Touchard's Congruence, Sun–Zagier Recurrence, and Literature Obstructions

Beyond factorials and derangements, the modern analytic and algebraic study of Kurepa's left
factorial conjecture revolves around Mathlib's standard **Bell numbers** `Nat.bell n` (counting set
partitions of an `n`-element set):

* **Touchard's congruence (1933)**: for every prime `p` and every `n : ℕ`,
  `B_{p + n} ≡ B_n + B_{n + 1} (mod p)` (with base case `B_p ≡ 2 (mod p)`), realizing `(B_n mod p)`
  as a linear recurrence sequence over `𝔽_p` with Artin–Schreier characteristic polynomial
  `X^p - X - 1`.
* **Sun–Zagier congruence (2011)** (Zhi-Wei Sun and Don Zagier, *On a curious property of Bell
  numbers*, Bull. Austral. Math. Soc. **84** (2011), 153–158, `arXiv:1008.1573`, Theorem 1):
  for every prime `p` and every `m : ℕ` not divisible by `p`,
  `∑_{k = 1}^{p - 1} B_k / (-m)^k ≡ (-1)^{m - 1} D_{m - 1} (mod p)`,
  uniformly independent of `p` when `1 ≤ m < p`.
* **Five-way Kurepa–Derangement–Bell equivalence**: evaluating Sun–Zagier at `m = p - 1` (where
  `-m ≡ 1 (mod p)`) together with Touchard's `B_p ≡ 2 (mod p)` and the universal Horner–Derangement
  congruence yields, for every odd prime `p`:
  `(!p : ZMod p) = (D_{p - 1} : ZMod p) = ∑_{k = 0}^{p - 1} (B_k : ZMod p) = (B_{p - 1} : ZMod p) - 1`.
  Consequently, Kurepa's conjecture holds if and only if `∑_{k = 0}^{p - 1} B_k ≢ 0 (mod p)` for all
  odd primes `p`, and if and only if `B_{p - 1} ≢ 1 (mod p)` for all odd primes `p`.

* **Machine-checked obstructions to major approaches in the literature**:
  1. **Artin–Schreier zero-trace fiber obstruction to Barsky–Benzaghou's linear-recurrence method**:
     Barsky and Benzaghou (*Nombres de Bell et somme de factorielles*, J. Théor. Nombres Bordeaux
     **16** (2004), 1–17) attempted to prove Kurepa's conjecture from Touchard's Artin–Schreier
     recurrence `s(n + p) = s(n) + s(n + 1)` over `𝔽_p`, before withdrawing their Théorème 3 in an
     *Erratum* (J. Théor. Nombres Bordeaux **23** (2011), 527) after Bencherif and Oesterlé
     uncovered an irreparable gap. We prove `barsky_benzaghou_artin_schreier_fiber_obstruction`: for
     **every** prime `p ≥ 5`, there exists a sequence `s : ℕ → ZMod p` satisfying Touchard's
     Artin–Schreier recurrence `∀ n, s(n + p) = s(n) + s(n + 1)` globally, matching the entire Bell
     prefix `s(k) = B_k` for all `0 ≤ k ≤ p - 4` (including `s(0) = 1, s(1) = 1`), AND satisfying
     the prime-order Pascal boundary identity `s(p) = ∑_{k = 0}^{p - 1} C(p - 1, k) s(k) = 2`,
     **yet simultaneously vanishing on both Kurepa–Bell functionals** (`s(p - 1) = 1` and
     `∑_{k = 0}^{p - 1} s(k) = 0`). Hence no argument depending only on the Artin–Schreier
     recurrence, a prefix of length `≤ p - 3`, and the prime-degree binomial relation can ever
     establish Kurepa's conjecture.
  2. **Fixed-modulus periodic sieve obstruction (`fixed_modulus_periodic_sieve_obstruction`)**:
     For every fixed auxiliary modulus `M ≥ 1` and every odd prime `p ≥ max M 5` coprime to `M`,
     `!p % M = !M % M` is independent of `p`, and there exist infinitely many integers `X` divisible
     by `p` that simultaneously satisfy `X % M = !p % M` and the exact `2`-adic constraint
     `X % 4 = 2 = !p % 4`. Thus no congruence sieve modulo any bounded modulus `M` can rule out
     `p ∣ !p`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.KurepaLeftFactorial

/-! ## Section 1: Forward Bell Recurrence and Cauchy–Lagrange Proof of `B_p ≡ 2 (mod p)` -/

private theorem sum_range_reflect_fun {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), f (n - i) = ∑ k ∈ Finset.range (n + 1), f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ' (fun i => f (n + 1 - i)) (n + 1)]
    have hshift :
        ∑ i ∈ Finset.range (n + 1), f (n + 1 - (i + 1)) =
          ∑ i ∈ Finset.range (n + 1), f (n - i) :=
      Finset.sum_congr rfl fun i _ => congrArg f (Nat.succ_sub_succ_eq_sub n i)
    rw [hshift, ih, Nat.sub_zero, ← Finset.sum_range_succ]

/-- Forward binomial recurrence for Mathlib's `Nat.bell`:
`B_{n + 1} = ∑_{k = 0}^n C(n, k) B_k`. -/
theorem bell_succ_eq_sum_range (n : ℕ) :
    Nat.bell (n + 1) = ∑ k ∈ Finset.range (n + 1), n.choose k * Nat.bell k := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
  have h1 :
      ∑ i ∈ Finset.range (n + 1), n.choose i * Nat.bell (n - i) =
        ∑ i ∈ Finset.range (n + 1), n.choose (n - (n - i)) * Nat.bell (n - i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ n := by
      have := Finset.mem_range.1 hi
      omega
    rw [Nat.sub_sub_self hle]
  rw [h1, sum_range_reflect_fun (fun k => n.choose (n - k) * Nat.bell k) n]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := by
    have := Finset.mem_range.1 hk
    omega
  rw [Nat.choose_symm hle]

private def singlePartition {p : ℕ} (hp : 0 < p) : p.Partition where
  parts := Multiset.replicate 1 p
  parts_pos hi := by
    rw [Multiset.mem_replicate] at hi
    omega
  parts_sum := by simp

private def onesPartition (p : ℕ) : p.Partition where
  parts := Multiset.replicate p 1
  parts_pos hi := by
    rw [Multiset.mem_replicate] at hi
    omega
  parts_sum := by simp

private theorem singlePartition_ne_onesPartition {p : ℕ} (hp : Nat.Prime p) :
    singlePartition hp.pos ≠ onesPartition p := by
  intro heq
  have hcard := congrArg (fun π : p.Partition => π.parts.card) heq
  simp only [singlePartition, onesPartition, Multiset.card_replicate] at hcard
  have hp2 := hp.two_le
  omega

private theorem multiset_prod_factorial_zmod_ne_zero {p : ℕ} (hp : Nat.Prime p) :
    ∀ m : Multiset ℕ, (∀ a ∈ m, a < p) →
      (((m.map Nat.factorial).prod : ℕ) : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro m
  induction m using Multiset.induction_on with
  | empty =>
    intro _
    simp
  | cons a m ih =>
    intro hlt
    have ha : a < p := hlt a (Multiset.mem_cons_self a m)
    have hm : ∀ b ∈ m, b < p := fun b hb => hlt b (Multiset.mem_cons_of_mem hb)
    have ha_ne : ((Nat.factorial a : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hle := (hp.dvd_factorial).1 hdvd
      omega
    rw [Multiset.map_cons, Multiset.prod_cons, Nat.cast_mul]
    exact mul_ne_zero ha_ne (ih hm)

private theorem finset_prod_factorial_zmod_ne_zero {p : ℕ} (hp : Nat.Prime p) (f : ℕ → ℕ) :
    ∀ s : Finset ℕ, (∀ j ∈ s, f j < p) →
      (((∏ j ∈ s, Nat.factorial (f j)) : ℕ) : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert j s hj ih =>
    intro hlt
    have hj_lt : f j < p := hlt j (Finset.mem_insert_self j s)
    have hs_lt : ∀ x ∈ s, f x < p := fun x hx => hlt x (Finset.mem_insert_of_mem hx)
    have hj_ne : ((Nat.factorial (f j) : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hle := (hp.dvd_factorial).1 hdvd
      omega
    rw [Finset.prod_insert hj, Nat.cast_mul]
    exact mul_ne_zero hj_ne (ih hs_lt)

private theorem partition_bell_zmod_eq_zero_of_ne_extremes {p : ℕ} (hp : Nat.Prime p)
    (π : p.Partition) (h1 : π ≠ singlePartition hp.pos) (h2 : π ≠ onesPartition p) :
    (π.parts.bell : ZMod p) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpart_lt : ∀ a ∈ π.parts, a < p := by
    intro a ha
    by_contra hge
    have hle_a : p ≤ a := by omega
    have hcons := (Multiset.cons_erase ha).symm
    have hsum : a + (π.parts.erase a).sum = p := by
      have hs := congrArg Multiset.sum hcons
      rw [π.parts_sum, Multiset.sum_cons] at hs
      exact hs.symm
    have ha_eq : a = p := by omega
    have herase_sum : (π.parts.erase a).sum = 0 := by omega
    have herase_zero : π.parts.erase a = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro b hb
      have hb_pos : 0 < b := π.parts_pos (Multiset.mem_of_mem_erase hb)
      have hb_le : b ≤ (π.parts.erase a).sum := Multiset.le_sum_of_mem hb
      omega
    apply h1
    apply Nat.Partition.ext
    rw [hcons, herase_zero, ha_eq]
    rfl
  have hcount_lt : ∀ j ∈ π.parts.toFinset.erase 0, π.parts.count j < p := by
    intro j hj
    by_contra hge
    have hle_c : p ≤ π.parts.count j := by omega
    have hj_mem : j ∈ π.parts := Multiset.mem_toFinset.1 (Finset.mem_erase.1 hj).2
    have hj_pos : 1 ≤ j := π.parts_pos hj_mem
    have hrep_le : Multiset.replicate p j ≤ π.parts :=
      Multiset.le_count_iff_replicate_le.1 hle_c
    rcases Multiset.le_iff_exists_add.1 hrep_le with ⟨r, hr⟩
    have hsum : p * j + r.sum = p := by
      have hs := congrArg Multiset.sum hr
      rw [π.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs
      exact hs.symm
    have hp2 : 2 ≤ p := hp.two_le
    have hj_le1 : j ≤ 1 := by
      by_contra hgt
      have h2j : 2 ≤ j := by omega
      have hmul : p * 2 ≤ p * j := Nat.mul_le_mul_left p h2j
      omega
    have hj_eq : j = 1 := by omega
    rw [hj_eq, mul_one] at hsum
    have hr_sum : r.sum = 0 := by omega
    have hr_zero : r = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro b hb
      have hb_in : b ∈ π.parts := by
        rw [hr]
        exact Multiset.mem_add.2 (Or.inr hb)
      have hb_pos : 0 < b := π.parts_pos hb_in
      have hb_le : b ≤ r.sum := Multiset.le_sum_of_mem hb
      omega
    apply h2
    apply Nat.Partition.ext
    rw [hr, hr_zero, hj_eq, add_zero]
    rfl
  have hmul_nat := Multiset.bell_mul_eq π.parts
  rw [π.parts_sum] at hmul_nat
  have hmul_zmod := congrArg (Nat.cast : ℕ → ZMod p) hmul_nat
  have hp_fact_zero : ((Nat.factorial p : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_factorial hp.pos le_rfl)
  rw [hp_fact_zero, Nat.cast_mul, Nat.cast_mul] at hmul_zmod
  have hA := multiset_prod_factorial_zmod_ne_zero hp π.parts hpart_lt
  have hB := finset_prod_factorial_zmod_ne_zero hp (fun j => π.parts.count j)
    (π.parts.toFinset.erase 0) hcount_lt
  rcases mul_eq_zero.1 hmul_zmod with hAB | hB0
  · rcases mul_eq_zero.1 hAB with hbell0 | hA0
    · exact hbell0
    · exact absurd hA0 hA
  · exact absurd hB0 hB

/-- **Touchard's Prime Bell Congruence (`B_p ≡ 2 (mod p)`)**:
For every prime `p`, `(Nat.bell p : ZMod p) = 2`. -/
theorem bell_prime_zmod {p : ℕ} (hp : Nat.Prime p) :
    (Nat.bell p : ZMod p) = 2 := by
  rw [Nat.bell_eq_sum_partition p, Nat.cast_sum]
  let π₁ : p.Partition := singlePartition hp.pos
  let π₂ : p.Partition := onesPartition p
  have h12 : π₁ ≠ π₂ := singlePartition_ne_onesPartition hp
  rw [← Finset.add_sum_erase Finset.univ (fun π : p.Partition => (π.parts.bell : ZMod p))
    (Finset.mem_univ π₁)]
  have hπ₂_mem : π₂ ∈ Finset.univ.erase π₁ :=
    Finset.mem_erase.2 ⟨h12.symm, Finset.mem_univ π₂⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase π₁)
    (fun π : p.Partition => (π.parts.bell : ZMod p)) hπ₂_mem]
  have hrest :
      ∑ π ∈ (Finset.univ.erase π₁).erase π₂, (π.parts.bell : ZMod p) = 0 := by
    refine Finset.sum_eq_zero fun π hπ => ?_
    have hne2 : π ≠ π₂ := (Finset.mem_erase.1 hπ).1
    have hne1 : π ≠ π₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hπ).2).1
    exact partition_bell_zmod_eq_zero_of_ne_extremes hp π hne1 hne2
  have hval1 : π₁.parts.bell = 1 := Nat.uniformBell_one_left p
  have hval2 : π₂.parts.bell = 1 := Nat.uniformBell_one_right p
  rw [hrest, add_zero, hval1, hval2]
  norm_num

/-! ## Section 2: General Touchard Congruence `B_{p + n} ≡ B_n + B_{n + 1} (mod p)` -/

private theorem choose_prime_add_lt_zmod {p : ℕ} (hp : Nat.Prime p) :
    ∀ m j : ℕ, j < p → (((p + m).choose j : ℕ) : ZMod p) = (m.choose j : ZMod p) := by
  intro m
  induction m with
  | zero =>
    intro j hj
    rw [Nat.add_zero]
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simp
    · have hdvd : p ∣ p.choose j := hp.dvd_choose_self (by omega) hj
      rw [(ZMod.natCast_eq_zero_iff _ _).2 hdvd, Nat.choose_eq_zero_of_lt hj_pos, Nat.cast_zero]
  | succ m ih =>
    intro j hj
    rcases j with _ | j
    · simp
    · rw [← Nat.add_assoc, Nat.choose_succ_succ (p + m) j, Nat.choose_succ_succ m j,
        Nat.cast_add, Nat.cast_add, ih j (by omega), ih (j + 1) hj]

private theorem choose_prime_add_ge_zmod {p : ℕ} (hp : Nat.Prime p) :
    ∀ m i : ℕ,
      (((p + m).choose (p + i) : ℕ) : ZMod p) =
        (m.choose (p + i) : ZMod p) + (m.choose i : ZMod p) := by
  intro m
  induction m with
  | zero =>
    intro i
    rw [Nat.add_zero]
    rcases i with _ | i
    · rw [Nat.add_zero, Nat.choose_self, Nat.choose_eq_zero_of_lt hp.pos, Nat.choose_zero_right]
      simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : p < p + (i + 1)),
        Nat.choose_eq_zero_of_lt (by omega : 0 < p + (i + 1)),
        Nat.choose_eq_zero_of_lt (by omega : 0 < i + 1)]
      simp
  | succ m ih =>
    intro i
    rcases i with _ | i
    · have hp1 : (p - 1) + 1 = p := by
        have := hp.pos
        omega
      have hlhs_nat : (p + (m + 1)).choose (p + 0) =
          (p + m).choose (p - 1) + (p + m).choose p := by
        have h1 : p + (m + 1) = (p + m) + 1 := by omega
        rw [h1, Nat.add_zero]
        conv_lhs => rw [← hp1]
        simpa [Nat.succ_eq_add_one, hp1] using Nat.choose_succ_succ (p + m) (p - 1)
      have hrhs_nat : (m + 1).choose (p + 0) = m.choose (p - 1) + m.choose p := by
        rw [Nat.add_zero]
        conv_lhs => rw [← hp1]
        simpa [Nat.succ_eq_add_one, hp1] using Nat.choose_succ_succ m (p - 1)
      have ih0 := ih 0
      rw [Nat.add_zero] at ih0
      rw [hlhs_nat, hrhs_nat, Nat.choose_zero_right, Nat.cast_add, Nat.cast_add, Nat.cast_one,
        choose_prime_add_lt_zmod hp m (p - 1) (by have := hp.pos; omega), ih0,
        Nat.choose_zero_right, Nat.cast_one]
      ring
    · have hlhs_nat : (p + (m + 1)).choose (p + (i + 1)) =
          (p + m).choose (p + i) + (p + m).choose (p + (i + 1)) := by
        have h1 : p + (m + 1) = (p + m) + 1 := by omega
        have h2 : p + (i + 1) = (p + i) + 1 := by omega
        rw [h1, h2]
        simpa [Nat.succ_eq_add_one, ← h2] using Nat.choose_succ_succ (p + m) (p + i)
      have hrhs_nat : (m + 1).choose (p + (i + 1)) =
          m.choose (p + i) + m.choose (p + (i + 1)) := by
        have h2 : p + (i + 1) = (p + i) + 1 := by omega
        rw [h2]
        simpa [Nat.succ_eq_add_one, ← h2] using Nat.choose_succ_succ m (p + i)
      have hi_nat : (m + 1).choose (i + 1) = m.choose i + m.choose (i + 1) := by
        simpa [Nat.succ_eq_add_one] using Nat.choose_succ_succ m i
      rw [hlhs_nat, hrhs_nat, hi_nat]
      push_cast
      rw [ih i, ih (i + 1)]
      ring

private theorem bell_add_two_eq (m : ℕ) :
    Nat.bell (m + 2) =
      Nat.bell (m + 1) + ∑ i ∈ Finset.range (m + 1), m.choose i * Nat.bell (i + 1) := by
  rw [bell_succ_eq_sum_range (m + 1), Finset.sum_range_succ' _ (m + 1)]
  simp only [Nat.choose_zero_right, Nat.bell_zero, mul_one]
  have hsplit :
      ∑ i ∈ Finset.range (m + 1), (m + 1).choose (i + 1) * Nat.bell (i + 1) =
        (∑ i ∈ Finset.range (m + 1), m.choose i * Nat.bell (i + 1)) +
          ∑ i ∈ Finset.range (m + 1), m.choose (i + 1) * Nat.bell (i + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.choose_succ_succ m i, add_mul]
  rw [hsplit]
  have hbm1 :
      Nat.bell (m + 1) = 1 + ∑ i ∈ Finset.range (m + 1), m.choose (i + 1) * Nat.bell (i + 1) := by
    rw [bell_succ_eq_sum_range m, Finset.sum_range_succ' _ m]
    simp only [Nat.choose_zero_right, Nat.bell_zero, mul_one]
    rw [Finset.sum_range_succ (fun i => m.choose (i + 1) * Nat.bell (i + 1)) m,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), zero_mul, add_zero, add_comm]
  omega

/-- **Touchard's Congruence (1933)**:
For every prime `p` and every `n : ℕ`,
`(Nat.bell (p + n) : ZMod p) = (Nat.bell n : ZMod p) + (Nat.bell (n + 1) : ZMod p)`. -/
theorem touchard_bell_congruence {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    (Nat.bell (p + n) : ZMod p) = (Nat.bell n : ZMod p) + (Nat.bell (n + 1) : ZMod p) := by
  refine Nat.strong_induction_on n ?_
  intro m ih
  rcases m with _ | m
  · rw [Nat.add_zero, bell_prime_zmod hp, Nat.bell_zero, Nat.bell_one]
    norm_num
  · have hsucc : p + (m + 1) = (p + m) + 1 := by omega
    rw [hsucc, bell_succ_eq_sum_range (p + m), Nat.cast_sum]
    have hrange : (p + m) + 1 = p + (m + 1) := by omega
    rw [hrange, Finset.sum_range_add]
    have hfirst :
        ∑ j ∈ Finset.range p, (((p + m).choose j : ℕ) : ZMod p) * (Nat.bell j : ZMod p) =
          ∑ j ∈ Finset.range p, (m.choose j : ZMod p) * (Nat.bell j : ZMod p) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [choose_prime_add_lt_zmod hp m j (Finset.mem_range.1 hj)]
    have hfirst_raw :
        ∑ x ∈ Finset.range p, (((p + m).choose x * Nat.bell x : ℕ) : ZMod p) =
          ∑ j ∈ Finset.range p, (m.choose j : ZMod p) * (Nat.bell j : ZMod p) := by
      simpa only [Nat.cast_mul] using hfirst
    have hsecond_raw :
        ∑ i ∈ Finset.range (m + 1),
            (((p + m).choose (p + i) * Nat.bell (p + i) : ℕ) : ZMod p) =
          (∑ i ∈ Finset.range (m + 1), (m.choose (p + i) : ZMod p) * (Nat.bell (p + i) : ZMod p)) +
            ∑ i ∈ Finset.range (m + 1), (m.choose i : ZMod p) * (Nat.bell (p + i) : ZMod p) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_mul, choose_prime_add_ge_zmod hp m i, add_mul]
    rw [hfirst_raw, hsecond_raw, ← add_assoc]
    have hrecombine :
        (∑ j ∈ Finset.range p, (m.choose j : ZMod p) * (Nat.bell j : ZMod p)) +
          (∑ i ∈ Finset.range (m + 1), (m.choose (p + i) : ZMod p) * (Nat.bell (p + i) : ZMod p)) =
            (Nat.bell (m + 1) : ZMod p) := by
      have htot :
          (∑ j ∈ Finset.range p, (m.choose j : ZMod p) * (Nat.bell j : ZMod p)) +
            (∑ i ∈ Finset.range (m + 1),
              (m.choose (p + i) : ZMod p) * (Nat.bell (p + i) : ZMod p)) =
            ∑ j ∈ Finset.range (p + (m + 1)), (m.choose j : ZMod p) * (Nat.bell j : ZMod p) :=
        (Finset.sum_range_add (fun j => (m.choose j : ZMod p) * (Nat.bell j : ZMod p)) p (m + 1)).symm
      rw [htot]
      have hsplit2 : p + (m + 1) = (m + 1) + p := by omega
      rw [hsplit2, Finset.sum_range_add]
      have htail_zero :
          ∑ i ∈ Finset.range p,
              (m.choose ((m + 1) + i) : ZMod p) * (Nat.bell ((m + 1) + i) : ZMod p) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Nat.choose_eq_zero_of_lt (by omega : m < (m + 1) + i), Nat.cast_zero, zero_mul]
      rw [htail_zero, add_zero, bell_succ_eq_sum_range m, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_mul]
    rw [hrecombine]
    have huse_ih :
        ∑ i ∈ Finset.range (m + 1), (m.choose i : ZMod p) * (Nat.bell (p + i) : ZMod p) =
          (Nat.bell (m + 1) : ZMod p) +
            ∑ i ∈ Finset.range (m + 1), (m.choose i : ZMod p) * (Nat.bell (i + 1) : ZMod p) := by
      have hstep :
          ∑ i ∈ Finset.range (m + 1), (m.choose i : ZMod p) * (Nat.bell (p + i) : ZMod p) =
            (∑ i ∈ Finset.range (m + 1), (m.choose i : ZMod p) * (Nat.bell i : ZMod p)) +
              ∑ i ∈ Finset.range (m + 1), (m.choose i : ZMod p) * (Nat.bell (i + 1) : ZMod p) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hlt : i < m + 1 := Finset.mem_range.1 hi
        rw [ih i hlt, mul_add]
      rw [hstep, bell_succ_eq_sum_range m, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_mul]
    rw [huse_ih]
    have hbm2 := congrArg (Nat.cast : ℕ → ZMod p) (bell_add_two_eq m)
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at hbm2
    exact congrArg ((Nat.bell (m + 1) : ZMod p) + ·) hbm2.symm

/-! ## Section 3: Sun–Zagier Theorem 1 and Five-Way Kurepa–Derangement–Bell Equivalence -/

/-- For every prime `p` and `k < p`, `C(p - 1, k) ≡ (-1)^k (mod p)`. -/
theorem choose_pred_prime_zmod {p : ℕ} (hp : Nat.Prime p) :
    ∀ k : ℕ, k < p → (((p - 1).choose k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hp1 : (p - 1) + 1 = p := by
      have := hp.pos
      omega
    have hpas : p.choose (k + 1) = (p - 1).choose k + (p - 1).choose (k + 1) := by
      simpa [Nat.succ_eq_add_one, hp1] using Nat.choose_succ_succ (p - 1) k
    have hdvd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (by omega) hk
    have hz : ((p.choose (k + 1) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    have hsum : (((p - 1).choose k : ℕ) : ZMod p) + (((p - 1).choose (k + 1) : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, ← hpas, hz]
    have hneg : (((p - 1).choose (k + 1) : ℕ) : ZMod p) = -(((p - 1).choose k : ℕ) : ZMod p) :=
      eq_neg_of_add_eq_zero_right hsum
    rw [hneg, ih (by omega), pow_succ]
    ring

/-- **Alternating Bell Sum Congruence**:
For every prime `p`, `∑_{k = 0}^{p - 1} (-1)^k B_k ≡ 2 (mod p)`. -/
theorem alternating_bell_sum_zmod {p : ℕ} (hp : Nat.Prime p) :
    ∑ k ∈ Finset.range p, (-1 : ZMod p) ^ k * (Nat.bell k : ZMod p) = 2 := by
  have hp1 : (p - 1) + 1 = p := by
    have := hp.pos
    omega
  have hb := congrArg (Nat.cast : ℕ → ZMod p) (bell_succ_eq_sum_range (p - 1))
  rw [hp1, bell_prime_zmod hp, Nat.cast_sum] at hb
  rw [hb]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.cast_mul, choose_pred_prime_zmod hp k (Finset.mem_range.1 hk)]

private theorem triangular_double_sum_swap {R : Type*} [AddCommMonoid R] (g : ℕ → ℕ → R) (N : ℕ) :
    ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), g n k =
      ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k), g (k + j) k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (g N) N, ← add_assoc,
      ← Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun k => ∑ j ∈ Finset.range (N + 1 - k), g (k + j) k) N]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hlt : k < N := Finset.mem_range.1 hk
      have hsub : N + 1 - k = (N - k) + 1 := by omega
      have hadd : k + (N - k) = N := by omega
      rw [hsub, Finset.sum_range_succ, hadd]
    · have h1 : N + 1 - N = 1 := by omega
      rw [h1, Finset.sum_range_one, Nat.add_zero]

private theorem choose_add_zmod_eq_signed_choose {p : ℕ} (hp : Nat.Prime p) :
    ∀ d k j : ℕ, k + d + 1 = p → j ≤ d →
      (((k + j).choose k : ℕ) : ZMod p) = (-1 : ZMod p) ^ j * (d.choose j : ZMod p) := by
  intro d
  induction d with
  | zero =>
    intro k j _ hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp
  | succ d ih =>
    intro k j hkd hj
    rcases j with _ | r
    · simp
    · have hsymm : (k + (r + 1)).choose k = (k + (r + 1)).choose (r + 1) := by
        have h := Nat.choose_symm (Nat.le_add_right k (r + 1))
        rw [Nat.add_sub_cancel_left] at h
        exact h.symm
      rw [hsymm]
      have hpas : ((k + 1) + (r + 1)).choose (r + 1) =
          ((k + 1) + r).choose r + (k + (r + 1)).choose (r + 1) := by
        have hEq : (k + 1) + (r + 1) = (k + r + 1) + 1 := by omega
        have hEq2 : (k + 1) + r = k + r + 1 := by omega
        have hEq3 : k + (r + 1) = k + r + 1 := by omega
        rw [hEq, hEq2, hEq3]
        exact Nat.choose_succ_succ (k + r + 1) r
      have hsub :
          (((k + (r + 1)).choose (r + 1) : ℕ) : ZMod p) =
            ((((k + 1) + (r + 1)).choose (r + 1) : ℕ) : ZMod p) -
              ((((k + 1) + r).choose r : ℕ) : ZMod p) := by
        have hcast := congrArg (Nat.cast : ℕ → ZMod p) hpas
        rw [Nat.cast_add] at hcast
        exact eq_sub_of_add_eq' hcast.symm
      rw [hsub]
      have hr_le : r ≤ d := by omega
      have hsecond : ((((k + 1) + r).choose r : ℕ) : ZMod p) =
          (-1 : ZMod p) ^ r * (d.choose r : ZMod p) := by
        have hsymm2 : ((k + 1) + r).choose (k + 1) = ((k + 1) + r).choose r := by
          have h := Nat.choose_symm (Nat.le_add_right (k + 1) r)
          rw [Nat.add_sub_cancel_left] at h
          exact h.symm
        rw [← hsymm2]
        exact ih (k + 1) r (by omega) hr_le
      have hfirst : ((((k + 1) + (r + 1)).choose (r + 1) : ℕ) : ZMod p) =
          (-1 : ZMod p) ^ (r + 1) * (d.choose (r + 1) : ZMod p) := by
        by_cases hr1 : r + 1 ≤ d
        · have hsymm3 : ((k + 1) + (r + 1)).choose (k + 1) = ((k + 1) + (r + 1)).choose (r + 1) := by
            have h := Nat.choose_symm (Nat.le_add_right (k + 1) (r + 1))
            rw [Nat.add_sub_cancel_left] at h
            exact h.symm
          rw [← hsymm3]
          exact ih (k + 1) (r + 1) (by omega) hr1
        · have hrd : r = d := by omega
          subst hrd
          have hsum_p : (k + 1) + (r + 1) = p := by omega
          rw [hsum_p]
          have hdvd : p ∣ p.choose (r + 1) := hp.dvd_choose_self (by omega) (by omega)
          rw [(ZMod.natCast_eq_zero_iff _ _).2 hdvd,
            Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r), Nat.cast_zero, mul_zero]
      rw [hfirst, hsecond, Nat.choose_succ_succ d r, Nat.cast_add, pow_succ]
      ring

private theorem truncated_negative_binomial_zmod {p : ℕ} (hp : Nat.Prime p)
    {k : ℕ} (hk : k + 1 < p) (u : ZMod p) :
    ∑ j ∈ Finset.range (p - 1 - k), (((k + j).choose k : ℕ) : ZMod p) * u ^ j =
      (1 - u) ^ (p - 1 - k) - (-u) ^ (p - 1 - k) := by
  let d : ℕ := p - 1 - k
  have hkd : k + d + 1 = p := by omega
  have hbinom : (1 - u) ^ d = ∑ j ∈ Finset.range (d + 1), (-u) ^ j * (1 : ZMod p) ^ (d - j) * (d.choose j : ZMod p) := by
    have hEq : (1 : ZMod p) - u = -u + 1 := by ring
    rw [hEq]
    exact add_pow (-u) (1 : ZMod p) d
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
    mul_one] at hbinom
  have hmatch :
      ∑ j ∈ Finset.range d, (((k + j).choose k : ℕ) : ZMod p) * u ^ j =
        ∑ j ∈ Finset.range d, (-u) ^ j * (1 : ZMod p) ^ (d - j) * (d.choose j : ZMod p) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ d := by
      have := Finset.mem_range.1 hj
      omega
    rw [choose_add_zmod_eq_signed_choose hp d k j hkd hj_le, one_pow, mul_one]
    have hpow : (-u) ^ j = (-1 : ZMod p) ^ j * u ^ j := by
      rw [← mul_pow]
      congr 1
      ring
    rw [hpow]
    ring
  change ∑ j ∈ Finset.range d, (((k + j).choose k : ℕ) : ZMod p) * u ^ j =
    (1 - u) ^ d - (-u) ^ d
  rw [hmatch, hbinom]
  ring

/-- Polynomial generating-function form of Sun–Zagier's Bell sum:
`S_p(u) = ∑_{k = 1}^{p - 1} B_k u^k` in `ZMod p`. -/
def bellGeneratingSum (p : ℕ) (u : ZMod p) : ZMod p :=
  ∑ n ∈ Finset.range (p - 1), (Nat.bell (n + 1) : ZMod p) * u ^ (n + 1)

private theorem neg_one_pow_pred_prime_sub {p : ℕ} (hp : Nat.Prime p) {k : ℕ} (hk : k ≤ p - 1) :
    (-1 : ZMod p) ^ (p - 1 - k) = (-1 : ZMod p) ^ k := by
  by_cases hp2 : p = 2
  · subst hp2
    have h1 : (-1 : ZMod 2) = 1 := rfl
    rw [h1, one_pow, one_pow]
  · have hp_odd : Odd p := hp.odd_of_ne_two hp2
    rcases hp_odd with ⟨r, hr⟩
    have heven : Even (p - 1) := ⟨r, by omega⟩
    have hadd : (p - 1 - k) + k = p - 1 := by omega
    have hprod : (-1 : ZMod p) ^ (p - 1 - k) * (-1 : ZMod p) ^ k = 1 := by
      rw [← pow_add, hadd, heven.neg_one_pow]
    have hsq : (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (-1 : ZMod p) ^ (p - 1 - k)
          = ((-1 : ZMod p) ^ (p - 1 - k) * (-1 : ZMod p) ^ k) * (-1 : ZMod p) ^ k := by
            rw [mul_assoc, hsq, mul_one]
      _ = (-1 : ZMod p) ^ k := by rw [hprod, one_mul]

private theorem bellGeneratingSum_neg_one {p : ℕ} (hp : Nat.Prime p) :
    bellGeneratingSum p (-1) = 1 := by
  have halt := alternating_bell_sum_zmod hp
  have hp1 : (p - 1) + 1 = p := by
    have := hp.pos
    omega
  have hrp : Finset.range p = Finset.range ((p - 1) + 1) := congrArg Finset.range hp1.symm
  rw [hrp, Finset.sum_range_succ' _ (p - 1)] at halt
  simp only [pow_zero, Nat.bell_zero, Nat.cast_one, mul_one] at halt
  have hgen :
      bellGeneratingSum p (-1) =
        ∑ k ∈ Finset.range (p - 1), (-1 : ZMod p) ^ (k + 1) * (Nat.bell (k + 1) : ZMod p) := by
    unfold bellGeneratingSum
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hgen]
  calc
    ∑ k ∈ Finset.range (p - 1), (-1 : ZMod p) ^ (k + 1) * (Nat.bell (k + 1) : ZMod p)
        = (∑ k ∈ Finset.range (p - 1), (-1 : ZMod p) ^ (k + 1) * (Nat.bell (k + 1) : ZMod p) + 1) - 1 := by
          ring
    _ = (2 : ZMod p) - 1 := congrArg (fun x : ZMod p => x - 1) halt
    _ = 1 := by ring

private theorem bellGeneratingSum_shift_master {p : ℕ} (hp : Nat.Prime p)
    {u : ZMod p} (hu0 : u ≠ 0) :
    ∑ n ∈ Finset.range (p - 1), (Nat.bell (n + 1) : ZMod p) * u ^ n =
      (∑ k ∈ Finset.range (p - 1), (Nat.bell k : ZMod p) * u ^ k * (1 - u) ^ (p - 1 - k)) +
        ((Nat.bell (p - 1) : ZMod p) - 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 :
      ∑ n ∈ Finset.range (p - 1), (Nat.bell (n + 1) : ZMod p) * u ^ n =
        ∑ n ∈ Finset.range (p - 1),
          ∑ k ∈ Finset.range (n + 1),
            ((n.choose k : ZMod p) * (Nat.bell k : ZMod p)) * u ^ n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [bell_succ_eq_sum_range n, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_mul]
  rw [h1, triangular_double_sum_swap
    (fun n k => ((n.choose k : ZMod p) * (Nat.bell k : ZMod p)) * u ^ n) (p - 1)]
  have h2 :
      ∑ k ∈ Finset.range (p - 1),
          ∑ j ∈ Finset.range (p - 1 - k),
            (((k + j).choose k : ZMod p) * (Nat.bell k : ZMod p)) * u ^ (k + j) =
        ∑ k ∈ Finset.range (p - 1),
          (Nat.bell k : ZMod p) * u ^ k *
            ((1 - u) ^ (p - 1 - k) - (-u) ^ (p - 1 - k)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k + 1 < p := by
      have := Finset.mem_range.1 hk
      have := hp.pos
      omega
    rw [← truncated_negative_binomial_zmod hp hk_lt u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  rw [h2]
  have h3 :
      ∑ k ∈ Finset.range (p - 1),
          (Nat.bell k : ZMod p) * u ^ k * ((1 - u) ^ (p - 1 - k) - (-u) ^ (p - 1 - k)) =
        (∑ k ∈ Finset.range (p - 1), (Nat.bell k : ZMod p) * u ^ k * (1 - u) ^ (p - 1 - k)) -
          ∑ k ∈ Finset.range (p - 1), (-1 : ZMod p) ^ k * (Nat.bell k : ZMod p) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ p - 1 := by
      have := Finset.mem_range.1 hk
      omega
    have hupow : u ^ k * (-u) ^ (p - 1 - k) = (-1 : ZMod p) ^ k := by
      have hneg : (-u) ^ (p - 1 - k) = (-1 : ZMod p) ^ (p - 1 - k) * u ^ (p - 1 - k) := by
        rw [← mul_pow]
        congr 1
        ring
      rw [hneg]
      calc
        u ^ k * ((-1 : ZMod p) ^ (p - 1 - k) * u ^ (p - 1 - k))
            = (-1 : ZMod p) ^ (p - 1 - k) * (u ^ k * u ^ (p - 1 - k)) := by ring
        _ = (-1 : ZMod p) ^ (p - 1 - k) * u ^ (p - 1) := by
              rw [← pow_add]
              have hadd : k + (p - 1 - k) = p - 1 := by omega
              rw [hadd]
        _ = (-1 : ZMod p) ^ (p - 1 - k) := by
              rw [ZMod.pow_card_sub_one_eq_one hu0, mul_one]
        _ = (-1 : ZMod p) ^ k := neg_one_pow_pred_prime_sub hp hk_le
    calc
      (Nat.bell k : ZMod p) * u ^ k * ((1 - u) ^ (p - 1 - k) - (-u) ^ (p - 1 - k))
          = (Nat.bell k : ZMod p) * u ^ k * (1 - u) ^ (p - 1 - k) -
              (Nat.bell k : ZMod p) * (u ^ k * (-u) ^ (p - 1 - k)) := by ring
      _ = (Nat.bell k : ZMod p) * u ^ k * (1 - u) ^ (p - 1 - k) -
            (-1 : ZMod p) ^ k * (Nat.bell k : ZMod p) := by
            rw [hupow]
            ring
  rw [h3]
  have halt := alternating_bell_sum_zmod hp
  have hp1 : (p - 1) + 1 = p := by
    have := hp.pos
    omega
  have hrp : Finset.range p = Finset.range ((p - 1) + 1) := congrArg Finset.range hp1.symm
  rw [hrp, Finset.sum_range_succ] at halt
  have hlast : (-1 : ZMod p) ^ (p - 1) = 1 := by
    have h0 := (neg_one_pow_pred_prime_sub hp (k := p - 1) le_rfl).symm
    rwa [Nat.sub_self, pow_zero] at h0
  rw [hlast, one_mul] at halt
  have hsub_alt :
      ∑ k ∈ Finset.range (p - 1), (-1 : ZMod p) ^ k * (Nat.bell k : ZMod p) =
        2 - (Nat.bell (p - 1) : ZMod p) :=
    eq_sub_of_add_eq halt
  rw [hsub_alt]
  ring

/-- **Bell Sum Congruence (`∑_{k = 0}^{p - 1} B_k ≡ B_{p - 1} - 1 (mod p)`)**:
Evaluating the generating-function master identity at `u = 1` kills `(1 - u)^{p - 1 - k}` for all
`0 ≤ k ≤ p - 2`, proving `∑_{k = 0}^{p - 1} B_k ≡ B_{p - 1} - 1 (mod p)` for every prime `p`. -/
theorem sum_bell_range_prime_zmod {p : ℕ} (hp : Nat.Prime p) :
    ∑ k ∈ Finset.range p, (Nat.bell k : ZMod p) = (Nat.bell (p - 1) : ZMod p) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hmaster := bellGeneratingSum_shift_master hp (one_ne_zero : (1 : ZMod p) ≠ 0)
  have hzero :
      ∑ k ∈ Finset.range (p - 1),
          (Nat.bell k : ZMod p) * (1 : ZMod p) ^ k * (1 - (1 : ZMod p)) ^ (p - 1 - k) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hpos : p - 1 - k ≠ 0 := by
      have := Finset.mem_range.1 hk
      omega
    rw [sub_self, zero_pow hpos, mul_zero]
  rw [hzero, zero_add] at hmaster
  have hp1 : (p - 1) + 1 = p := by
    have := hp.pos
    omega
  have hrp : Finset.range p = Finset.range ((p - 1) + 1) := congrArg Finset.range hp1.symm
  rw [hrp, Finset.sum_range_succ' _ (p - 1)]
  simp only [Nat.bell_zero, Nat.cast_one, one_pow, mul_one] at hmaster ⊢
  have hadd1 := congrArg (fun x : ZMod p => x + 1) hmaster
  calc
    (∑ k ∈ Finset.range (p - 1), (Nat.bell (k + 1) : ZMod p)) + 1
        = ((Nat.bell (p - 1) : ZMod p) - 2) + 1 := hadd1
    _ = (Nat.bell (p - 1) : ZMod p) - 1 := by ring

private theorem bellGeneratingSum_functional_eq {p : ℕ} (hp : Nat.Prime p)
    {u : ZMod p} (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    u⁻¹ * bellGeneratingSum p u = bellGeneratingSum p (u * (1 - u)⁻¹) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h1u : (1 : ZMod p) - u ≠ 0 := sub_ne_zero.2 hu1.symm
  have hv0 : u * (1 - u)⁻¹ ≠ 0 := mul_ne_zero hu0 (inv_ne_zero h1u)
  have hmaster := bellGeneratingSum_shift_master hp hu0
  have hlhs :
      ∑ n ∈ Finset.range (p - 1), (Nat.bell (n + 1) : ZMod p) * u ^ n =
        u⁻¹ * bellGeneratingSum p u := by
    unfold bellGeneratingSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [pow_succ']
    calc
      (Nat.bell (n + 1) : ZMod p) * u ^ n
          = (u⁻¹ * u) * ((Nat.bell (n + 1) : ZMod p) * u ^ n) := by
            rw [inv_mul_cancel₀ hu0, one_mul]
      _ = u⁻¹ * ((Nat.bell (n + 1) : ZMod p) * (u * u ^ n)) := by ring
  have hfirst :
      ∑ k ∈ Finset.range (p - 1), (Nat.bell k : ZMod p) * u ^ k * (1 - u) ^ (p - 1 - k) =
        1 + bellGeneratingSum p (u * (1 - u)⁻¹) - (Nat.bell (p - 1) : ZMod p) := by
    have hterm :
        ∑ k ∈ Finset.range (p - 1), (Nat.bell k : ZMod p) * u ^ k * (1 - u) ^ (p - 1 - k) =
          ∑ k ∈ Finset.range (p - 1), (Nat.bell k : ZMod p) * (u * (1 - u)⁻¹) ^ k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ p - 1 := by
        have := Finset.mem_range.1 hk
        omega
      have hpow1u : (1 - u) ^ (p - 1 - k) = ((1 - u)⁻¹) ^ k := by
        have hmul : (1 - u) ^ (p - 1 - k) * (1 - u) ^ k = 1 := by
          rw [← pow_add, Nat.sub_add_cancel hk_le]
          exact ZMod.pow_card_sub_one_eq_one h1u
        have hinvk : (1 - u) ^ k * ((1 - u)⁻¹) ^ k = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ h1u, one_pow]
        calc
          (1 - u) ^ (p - 1 - k)
              = ((1 - u) ^ (p - 1 - k) * (1 - u) ^ k) * ((1 - u)⁻¹) ^ k := by
                rw [mul_assoc, hinvk, mul_one]
          _ = ((1 - u)⁻¹) ^ k := by rw [hmul, one_mul]
      rw [hpow1u, mul_pow]
      ring
    rw [hterm]
    by_cases hp2 : p = 2
    · subst hp2
      exfalso
      fin_cases u
      · exact hu0 rfl
      · exact hu1 rfl
    · have hp1 : (p - 1) + 1 = p := by
        have := hp.two_le
        omega
      have hrp : Finset.range p = Finset.range ((p - 1) + 1) := congrArg Finset.range hp1.symm
      have hfull :
          ∑ k ∈ Finset.range p, (Nat.bell k : ZMod p) * (u * (1 - u)⁻¹) ^ k =
            (∑ k ∈ Finset.range (p - 1), (Nat.bell k : ZMod p) * (u * (1 - u)⁻¹) ^ k) +
              (Nat.bell (p - 1) : ZMod p) := by
        rw [hrp, Finset.sum_range_succ, ZMod.pow_card_sub_one_eq_one hv0, mul_one]
      have hfull' :
          ∑ k ∈ Finset.range p, (Nat.bell k : ZMod p) * (u * (1 - u)⁻¹) ^ k =
            1 + bellGeneratingSum p (u * (1 - u)⁻¹) := by
        rw [hrp, Finset.sum_range_succ' _ (p - 1)]
        simp only [Nat.bell_zero, Nat.cast_one, pow_zero, mul_one, bellGeneratingSum]
        ring
      have heq :
          (∑ k ∈ Finset.range (p - 1), (Nat.bell k : ZMod p) * (u * (1 - u)⁻¹) ^ k) +
              (Nat.bell (p - 1) : ZMod p) =
            1 + bellGeneratingSum p (u * (1 - u)⁻¹) := by
        rw [← hfull, hfull']
      exact eq_sub_of_add_eq heq
  rw [hlhs, hfirst] at hmaster
  rw [hmaster]
  ring

/-- **Sun–Zagier Theorem 1 (`arXiv:1008.1573`, 2011)**:
For every prime `p` and every `m` with `1 ≤ m < p`,
`∑_{k = 1}^{p - 1} B_k / (-m)^k ≡ (-1)^{m - 1} D_{m - 1} (mod p)`. -/
theorem sun_zagier_bell_derangement_congruence {p : ℕ} (hp : Nat.Prime p) :
    ∀ m : ℕ, 1 ≤ m → m < p →
      bellGeneratingSum p ((-(m : ZMod p))⁻¹) =
        (-1 : ZMod p) ^ (m - 1) * (numDerangements (m - 1) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  intro m hm_ge
  induction m, hm_ge using Nat.le_induction with
  | base =>
    intro _
    simpa using bellGeneratingSum_neg_one hp
  | succ m hm1 ih =>
    intro hmp
    have hm_lt : m < p := by omega
    have hm_ne0 : (m : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hnegm_ne0 : -(m : ZMod p) ≠ 0 := neg_ne_zero.2 hm_ne0
    let u : ZMod p := (-(m : ZMod p))⁻¹
    have hu0 : u ≠ 0 := inv_ne_zero hnegm_ne0
    have hu1 : u ≠ 1 := by
      intro h1
      have hinv : -(m : ZMod p) = 1 := by
        have := congrArg Inv.inv h1
        simpa [u] using this
      have hadd : ((m + 1 : ℕ) : ZMod p) = 0 := by
        push_cast
        calc
          (m : ZMod p) + 1 = -(-(m : ZMod p)) + 1 := by ring
          _ = -1 + 1 := by rw [hinv]
          _ = 0 := by ring
      have hdvd : p ∣ m + 1 := (ZMod.natCast_eq_zero_iff _ _).1 hadd
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hfe := bellGeneratingSum_functional_eq hp hu0 hu1
    have hu_inv : u⁻¹ = -(m : ZMod p) := inv_inv (-(m : ZMod p))
    have h1u_eq : u * (1 - u)⁻¹ = (-((m + 1 : ℕ) : ZMod p))⁻¹ := by
      have hm1_ne0 : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      have hnegm1_ne0 : -((m + 1 : ℕ) : ZMod p) ≠ 0 := neg_ne_zero.2 hm1_ne0
      have hrel : (1 : ZMod p) - u = (-((m + 1 : ℕ) : ZMod p)) * u := by
        dsimp [u]
        push_cast
        calc
          (1 : ZMod p) - (-(m : ZMod p))⁻¹
              = ((-(m : ZMod p)) + -1) * (-(m : ZMod p))⁻¹ := by
                rw [add_mul, mul_inv_cancel₀ hnegm_ne0]
                ring
          _ = -((m : ZMod p) + 1) * (-(m : ZMod p))⁻¹ := by ring
      have h1u_ne : (1 : ZMod p) - u ≠ 0 := sub_ne_zero.2 hu1.symm
      apply mul_left_cancel₀ hnegm1_ne0
      calc
        (-((m + 1 : ℕ) : ZMod p)) * (u * (1 - u)⁻¹)
            = ((-((m + 1 : ℕ) : ZMod p)) * u) * (1 - u)⁻¹ := by ring
        _ = (1 - u) * (1 - u)⁻¹ := by rw [← hrel]
        _ = 1 := mul_inv_cancel₀ h1u_ne
        _ = (-((m + 1 : ℕ) : ZMod p)) * (-((m + 1 : ℕ) : ZMod p))⁻¹ :=
              (mul_inv_cancel₀ hnegm1_ne0).symm
    rw [hu_inv, h1u_eq, ih hm_lt] at hfe
    have hsolve :
        bellGeneratingSum p (-((m + 1 : ℕ) : ZMod p))⁻¹ =
          1 - (m : ZMod p) * ((-1 : ZMod p) ^ (m - 1) * (numDerangements (m - 1) : ZMod p)) := by
      have := eq_add_of_sub_eq hfe.symm
      rw [this]
      ring
    rw [hsolve]
    let k : ℕ := m - 1
    have hkm : k + 1 = m := by omega
    have hsub1 : m + 1 - 1 = k + 1 := by omega
    have hder := congrArg (Int.cast : ℤ → ZMod p) (numDerangements_succ k)
    simp only [Int.cast_natCast, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_pow,
      Int.cast_neg, Int.cast_one] at hder
    have hpow_sq : (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    change (1 : ZMod p) - (m : ZMod p) * ((-1 : ZMod p) ^ k * (numDerangements k : ZMod p)) =
      (-1 : ZMod p) ^ (m + 1 - 1) * (numDerangements (m + 1 - 1) : ZMod p)
    rw [hsub1, ← hkm, hder, pow_succ]
    push_cast
    calc
      (1 : ZMod p) -
            ((k : ZMod p) + 1) *
              ((-1 : ZMod p) ^ k * (numDerangements k : ZMod p))
          = (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k -
              ((k : ZMod p) + 1) *
                ((-1 : ZMod p) ^ k * (numDerangements k : ZMod p)) := by
            rw [hpow_sq]
      _ = ((-1 : ZMod p) ^ k * (-1 : ZMod p)) *
            (((k : ZMod p) + 1) * (numDerangements k : ZMod p) -
              (-1 : ZMod p) ^ k) := by
            ring

/-- **Five-Way Kurepa–Derangement–Bell Congruence Chain**:
For every odd prime `p`:
1. `(!p : ZMod p) = (numDerangements (p - 1) : ZMod p)`;
2. `(numDerangements (p - 1) : ZMod p) = ∑_{k = 0}^{p - 1} (Nat.bell k : ZMod p)`;
3. `∑_{k = 0}^{p - 1} (Nat.bell k : ZMod p) = (Nat.bell (p - 1) : ZMod p) - 1`. -/
theorem kurepa_derangement_bell_congruence_chain {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    (leftFactorial p : ZMod p) = (numDerangements (p - 1) : ZMod p) ∧
    (numDerangements (p - 1) : ZMod p) = ∑ k ∈ Finset.range p, (Nat.bell k : ZMod p) ∧
    ∑ k ∈ Finset.range p, (Nat.bell k : ZMod p) = (Nat.bell (p - 1) : ZMod p) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have h1 : (leftFactorial p : ZMod p) = (numDerangements (p - 1) : ZMod p) :=
    leftFactorial_zmod_eq_numDerangements_of_odd hp_odd
  have h3 : ∑ k ∈ Finset.range p, (Nat.bell k : ZMod p) = (Nat.bell (p - 1) : ZMod p) - 1 :=
    sum_bell_range_prime_zmod hp
  have hsz := sun_zagier_bell_derangement_congruence hp (p - 1) (by omega) (by omega)
  have hneg_p1 : -((p - 1 : ℕ) : ZMod p) = 1 := by
    have hp_eq : (p - 1) + 1 = p := by omega
    have h0 : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
      have hc := congrArg (Nat.cast : ℕ → ZMod p) hp_eq
      simpa using hc
    have hneg : ((p - 1 : ℕ) : ZMod p) = -1 := eq_neg_of_add_eq_zero_left h0
    rw [hneg, neg_neg]
  rw [hneg_p1, inv_one] at hsz
  have hgen1 :
      bellGeneratingSum p 1 = (∑ k ∈ Finset.range p, (Nat.bell k : ZMod p)) - 1 := by
    have hp_eq : (p - 1) + 1 = p := by omega
    have hrp : Finset.range p = Finset.range ((p - 1) + 1) := congrArg Finset.range hp_eq.symm
    rw [hrp, Finset.sum_range_succ' _ (p - 1)]
    simp only [Nat.bell_zero, Nat.cast_one, bellGeneratingSum, one_pow, mul_one]
    ring
  rcases hp_odd with ⟨r, hr⟩
  have hodd_p2 : Odd (p - 1 - 1) := ⟨r - 1, by omega⟩
  rw [hgen1, hodd_p2.neg_one_pow, neg_one_mul] at hsz
  have hder_p2 := congrArg (Int.cast : ℤ → ZMod p) (numDerangements_succ (p - 2))
  have hp2_add : p - 2 + 1 = p - 1 := by omega
  have hp2_sub : p - 1 - 1 = p - 2 := by omega
  rw [hp2_add] at hder_p2
  simp only [Int.cast_natCast, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_pow,
    Int.cast_neg, Int.cast_one] at hder_p2
  have hodd_p2' : Odd (p - 2) := by simpa [hp2_sub] using hodd_p2
  have hp1_cast : (((p - 2 : ℕ) : ZMod p) + 1) = -1 := by
    have hcast : (((p - 2 : ℕ) : ZMod p) + 1) = ((p - 1 : ℕ) : ZMod p) := by
      have hc := congrArg (Nat.cast : ℕ → ZMod p) hp2_add
      simpa only [Nat.cast_add, Nat.cast_one] using hc
    rw [hcast]
    calc
      ((p - 1 : ℕ) : ZMod p) = -(-((p - 1 : ℕ) : ZMod p)) := by ring
      _ = -1 := by rw [hneg_p1]
  rw [hp1_cast, hodd_p2'.neg_one_pow] at hder_p2
  rw [hp2_sub] at hsz
  have h2 : (numDerangements (p - 1) : ZMod p) = ∑ k ∈ Finset.range p, (Nat.bell k : ZMod p) := by
    have hsum_eq : (∑ k ∈ Finset.range p, (Nat.bell k : ZMod p)) =
        -(numDerangements (p - 2) : ZMod p) + 1 := eq_add_of_sub_eq hsz
    rw [hder_p2, hsum_eq]
    ring
  exact ⟨h1, h2, h3⟩

/-- **Kurepa's Conjecture (Bell Sum Formulation)**:
`∑_{k = 0}^{p - 1} B_k ≢ 0 (mod p)` for every odd prime `p`. -/
def KurepaBellSumConjecture : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 ≤ p → ¬ (p ∣ ∑ k ∈ Finset.range p, Nat.bell k)

/-- **Kurepa's Conjecture (`B_{p - 1} ≢ 1 (mod p)` Formulation)**:
`(Nat.bell (p - 1) : ZMod p) ≠ 1` for every odd prime `p`. -/
def KurepaBellPredConjecture : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 ≤ p → (Nat.bell (p - 1) : ZMod p) ≠ 1

/-- Unconditional five-way equivalence across all classical, combinatorial, and Bell formulations
of Kurepa's conjecture. -/
theorem kurepa_five_way_equivalence :
    (KurepaGcdConjecture ↔ KurepaNonDivisibilityConjecture) ∧
    (KurepaNonDivisibilityConjecture ↔ KurepaOddPrimeConjecture) ∧
    (KurepaOddPrimeConjecture ↔ KurepaDerangementConjecture) ∧
    (KurepaDerangementConjecture ↔ KurepaBellSumConjecture) ∧
    (KurepaBellSumConjecture ↔ KurepaBellPredConjecture) := by
  refine ⟨kurepa_gcd_iff_odd_prime.trans kurepa_non_divisibility_iff_odd_prime.symm,
    kurepa_non_divisibility_iff_odd_prime,
    kurepa_odd_prime_iff_derangement, ?_, ?_⟩
  · constructor
    · intro h p hp hp3 hdvd
      rcases kurepa_derangement_bell_congruence_chain hp hp3 with ⟨_, h2, _⟩
      have hz : ((∑ k ∈ Finset.range p, Nat.bell k : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 hdvd
      rw [Nat.cast_sum] at hz
      rw [← h2] at hz
      exact h p hp hp3 ((ZMod.natCast_eq_zero_iff _ _).1 hz)
    · intro h p hp hp3 hdvd
      rcases kurepa_derangement_bell_congruence_chain hp hp3 with ⟨_, h2, _⟩
      have hz : ((numDerangements (p - 1) : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 hdvd
      rw [h2, ← Nat.cast_sum] at hz
      exact h p hp hp3 ((ZMod.natCast_eq_zero_iff _ _).1 hz)
  · constructor
    · intro h p hp hp3 hbp1
      rcases kurepa_derangement_bell_congruence_chain hp hp3 with ⟨_, _, h3⟩
      rw [hbp1, sub_self, ← Nat.cast_sum] at h3
      exact h p hp hp3 ((ZMod.natCast_eq_zero_iff _ _).1 h3)
    · intro h p hp hp3 hdvd
      rcases kurepa_derangement_bell_congruence_chain hp hp3 with ⟨_, _, h3⟩
      have hz : ((∑ k ∈ Finset.range p, Nat.bell k : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 hdvd
      rw [Nat.cast_sum, h3] at hz
      exact h p hp hp3 (sub_eq_zero.1 hz)

/-! ## Section 4: Machine-Checked Obstructions to Artin–Schreier and Periodic-Sieve Methods -/

/-- Unique global extension of an initial `p`-tuple `v : ℕ → ZMod p` (`p ≥ 2`) to a solution of
Touchard's Artin–Schreier linear recurrence `s(n + p) = s(n) + s(n + 1)`. -/
def touchardExtend (p : ℕ) (hp : 2 ≤ p) (v : ℕ → ZMod p) (n : ℕ) : ZMod p :=
  if n < p then v n
  else touchardExtend p hp v (n - p) + touchardExtend p hp v (n - p + 1)
termination_by n
decreasing_by
  · omega
  · omega

theorem touchardExtend_lt {p : ℕ} (hp : 2 ≤ p) (v : ℕ → ZMod p) {k : ℕ} (hk : k < p) :
    touchardExtend p hp v k = v k := by
  rw [touchardExtend]
  split_ifs
  rfl

theorem touchardExtend_add_self {p : ℕ} (hp : 2 ≤ p) (v : ℕ → ZMod p) (n : ℕ) :
    touchardExtend p hp v (n + p) =
      touchardExtend p hp v n + touchardExtend p hp v (n + 1) := by
  conv_lhs => rw [touchardExtend]
  split_ifs with hlt
  · omega
  · rw [Nat.add_sub_cancel]

/-- **Artin–Schreier Zero-Trace Fiber Obstruction (Barsky–Benzaghou 2004 / 2011 Erratum)**:
For every prime `p ≥ 5`, there exists a global Artin–Schreier Touchard sequence `s : ℕ → ZMod p`
satisfying:
1. `∀ n : ℕ, s (n + p) = s n + s (n + 1)` (full Touchard / Artin–Schreier `X^p - X - 1` recurrence);
2. `∀ k ≤ p - 4, s k = (Nat.bell k : ZMod p)` (exact Bell prefix of length `p - 3`, including
   `s 0 = 1` and `s 1 = 1`);
3. `s p = 2` and `∑_{k = 0}^{p - 1} C(p - 1, k) s k = s p` (exact prime-degree Pascal boundary
   relation);
4. **yet `s (p - 1) = 1` and `∑_{k = 0}^{p - 1} s k = 0`** (simultaneous vanishing of both
   Kurepa–Bell quantities). -/
theorem barsky_benzaghou_artin_schreier_fiber_obstruction {p : ℕ} (hp : Nat.Prime p)
    (hp5 : 5 ≤ p) :
    ∃ s : ℕ → ZMod p,
      (∀ n : ℕ, s (n + p) = s n + s (n + 1)) ∧
      (∀ k : ℕ, k ≤ p - 4 → s k = (Nat.bell k : ZMod p)) ∧
      s 0 = 1 ∧ s 1 = 1 ∧ s p = 2 ∧
      (∑ k ∈ Finset.range p, (((p - 1).choose k : ℕ) : ZMod p) * s k = s p) ∧
      s (p - 1) = 1 ∧
      ∑ k ∈ Finset.range p, s k = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  let Δ : ZMod p := 1 - (Nat.bell (p - 1) : ZMod p)
  let δ : ZMod p := (2 : ZMod p)⁻¹ * Δ
  let v : ℕ → ZMod p := fun k =>
    if k = p - 3 then (Nat.bell (p - 3) : ZMod p) - δ
    else if k = p - 2 then (Nat.bell (p - 2) : ZMod p) + δ
    else if k = p - 1 then 1
    else (Nat.bell k : ZMod p)
  have hp2 : 2 ≤ p := by omega
  let s : ℕ → ZMod p := touchardExtend p hp2 v
  have hs_lt : ∀ k : ℕ, k < p → s k = v k := fun _ hk => touchardExtend_lt hp2 v hk
  have hs_pref : ∀ k : ℕ, k < p - 3 → s k = (Nat.bell k : ZMod p) := by
    intro k hk
    rw [hs_lt k (by omega)]
    dsimp only [v]
    split_ifs <;> first | rfl | omega
  have hs0 : s 0 = 1 := by
    rw [hs_pref 0 (by omega)]
    simp
  have hs1 : s 1 = 1 := by
    rw [hs_pref 1 (by omega)]
    simp
  have hsp : s p = 2 := by
    have h0 : s p = s 0 + s 1 := by
      simpa [s] using touchardExtend_add_self hp2 v 0
    rw [h0, hs0, hs1]
    norm_num
  have hs3 : s (p - 3) = (Nat.bell (p - 3) : ZMod p) - δ := by
    rw [hs_lt (p - 3) (by omega)]
    dsimp only [v]
    split_ifs <;> first | rfl | omega
  have hs2 : s (p - 2) = (Nat.bell (p - 2) : ZMod p) + δ := by
    rw [hs_lt (p - 2) (by omega)]
    dsimp only [v]
    split_ifs <;> first | rfl | omega
  have hs_pred : s (p - 1) = 1 := by
    rw [hs_lt (p - 1) (by omega)]
    dsimp only [v]
    split_ifs <;> first | rfl | omega
  have hp_split1 : p = (p - 3) + 3 := by omega
  have hrp3 : Finset.range p = Finset.range ((p - 3) + 3) := congrArg Finset.range hp_split1
  refine ⟨s, touchardExtend_add_self hp2 v, ?_, hs0, hs1, hsp, ?_, hs_pred, ?_⟩
  · intro k hk
    exact hs_pref k (by omega)
  · rw [hsp]
    have hdiff :
        ∑ k ∈ Finset.range p,
            (((p - 1).choose k : ℕ) : ZMod p) * s k =
          ∑ k ∈ Finset.range p, (-1 : ZMod p) ^ k * s k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [choose_pred_prime_zmod hp k (Finset.mem_range.1 hk)]
    rw [hdiff, hrp3, Finset.sum_range_add]
    have hpref :
        ∑ k ∈ Finset.range (p - 3), (-1 : ZMod p) ^ k * s k =
          ∑ k ∈ Finset.range (p - 3), (-1 : ZMod p) ^ k * (Nat.bell k : ZMod p) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hs_pref k (Finset.mem_range.1 hk)]
    rw [hpref]
    have h3terms :
        ∑ i ∈ Finset.range 3, (-1 : ZMod p) ^ (p - 3 + i) * s (p - 3 + i) =
          (-1 : ZMod p) ^ (p - 3) * s (p - 3) +
            (-1 : ZMod p) ^ (p - 2) * s (p - 2) +
              (-1 : ZMod p) ^ (p - 1) * s (p - 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have ha : p - 3 + 0 = p - 3 := by omega
      have hb : p - 3 + 1 = p - 2 := by omega
      have hc : p - 3 + 2 = p - 1 := by omega
      rw [ha, hb, hc]
    rw [h3terms]
    have halt := alternating_bell_sum_zmod hp
    rw [hrp3, Finset.sum_range_add] at halt
    have h3bell :
        ∑ i ∈ Finset.range 3,
            (-1 : ZMod p) ^ (p - 3 + i) * (Nat.bell (p - 3 + i) : ZMod p) =
          (-1 : ZMod p) ^ (p - 3) * (Nat.bell (p - 3) : ZMod p) +
            (-1 : ZMod p) ^ (p - 2) * (Nat.bell (p - 2) : ZMod p) +
              (-1 : ZMod p) ^ (p - 1) * (Nat.bell (p - 1) : ZMod p) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have ha : p - 3 + 0 = p - 3 := by omega
      have hb : p - 3 + 1 = p - 2 := by omega
      have hc : p - 3 + 2 = p - 1 := by omega
      rw [ha, hb, hc]
    rw [h3bell] at halt
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    rcases hp_odd with ⟨r, hr⟩
    have hev3 : Even (p - 3) := ⟨r - 1, by omega⟩
    have hodd2 : Odd (p - 2) := ⟨r - 1, by omega⟩
    have hev1 : Even (p - 1) := ⟨r, by omega⟩
    rw [hev3.neg_one_pow, hodd2.neg_one_pow, hev1.neg_one_pow] at halt ⊢
    rw [hs3, hs2, hs_pred]
    have h2δ : (2 : ZMod p) * δ = 1 - (Nat.bell (p - 1) : ZMod p) := by
      dsimp [δ, Δ]
      rw [← mul_assoc, mul_inv_cancel₀ h2_ne0, one_mul]
    calc
      ∑ k ∈ Finset.range (p - 3), (-1 : ZMod p) ^ k * (Nat.bell k : ZMod p) +
          (1 * ((Nat.bell (p - 3) : ZMod p) - δ) +
            -1 * ((Nat.bell (p - 2) : ZMod p) + δ) + 1 * 1)
          = (∑ k ∈ Finset.range (p - 3), (-1 : ZMod p) ^ k * (Nat.bell k : ZMod p) +
              (1 * (Nat.bell (p - 3) : ZMod p) +
                -1 * (Nat.bell (p - 2) : ZMod p) +
                  1 * (Nat.bell (p - 1) : ZMod p))) +
              ((1 - (Nat.bell (p - 1) : ZMod p)) - (2 : ZMod p) * δ) := by ring
      _ = 2 + 0 := by rw [halt, h2δ, sub_self]
      _ = 2 := by ring
  · rw [hrp3, Finset.sum_range_add]
    have hpref :
        ∑ k ∈ Finset.range (p - 3), s k =
          ∑ k ∈ Finset.range (p - 3), (Nat.bell k : ZMod p) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hs_pref k (Finset.mem_range.1 hk)]
    rw [hpref, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have ha : p - 3 + 0 = p - 3 := by omega
    have hb : p - 3 + 1 = p - 2 := by omega
    have hc : p - 3 + 2 = p - 1 := by omega
    rw [ha, hb, hc, hs3, hs2, hs_pred]
    have hsum_bell := sum_bell_range_prime_zmod hp
    rw [hrp3, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, ha, hb, hc] at hsum_bell
    have hpref_val :
        ∑ k ∈ Finset.range (p - 3), (Nat.bell k : ZMod p) +
          ((Nat.bell (p - 3) : ZMod p) + (Nat.bell (p - 2) : ZMod p)) = -1 := by
      have h1 :
          (∑ k ∈ Finset.range (p - 3), (Nat.bell k : ZMod p) +
              ((Nat.bell (p - 3) : ZMod p) + (Nat.bell (p - 2) : ZMod p))) +
            (Nat.bell (p - 1) : ZMod p) =
          (Nat.bell (p - 1) : ZMod p) - 1 := by
        simpa [add_assoc] using hsum_bell
      exact add_right_cancel (by
        calc
          (∑ k ∈ Finset.range (p - 3), (Nat.bell k : ZMod p) +
              ((Nat.bell (p - 3) : ZMod p) + (Nat.bell (p - 2) : ZMod p))) +
              (Nat.bell (p - 1) : ZMod p)
              = (Nat.bell (p - 1) : ZMod p) - 1 := h1
          _ = (-1 : ZMod p) + (Nat.bell (p - 1) : ZMod p) := by ring)
    calc
      ∑ k ∈ Finset.range (p - 3), (Nat.bell k : ZMod p) +
          (((Nat.bell (p - 3) : ZMod p) - δ) + ((Nat.bell (p - 2) : ZMod p) + δ) + 1)
          = (∑ k ∈ Finset.range (p - 3), (Nat.bell k : ZMod p) +
              ((Nat.bell (p - 3) : ZMod p) + (Nat.bell (p - 2) : ZMod p))) + 1 := by ring
      _ = -1 + 1 := by rw [hpref_val]
      _ = 0 := by ring

/-- **Fixed-Modulus Periodic Congruence Sieve Obstruction**:
For every fixed auxiliary modulus `M ≥ 1` and every prime `p ≥ max M 5`, `!p ≡ !M (mod M)` stabilizes
independently of `p`, and whenever `Nat.Coprime M p` (in particular for every prime `p > M`), there
exist arbitrarily large multiples `X` of `p` matching `!p` modulo `M` (`X % M = !p % M` — and when
`4 ∣ M`, automatically matching the exact `2`-adic valuation `X % 4 = 2 = !p % 4`). Hence no
congruence sieve modulo any bounded modulus `M` can rule out `p ∣ !p`. -/
theorem fixed_modulus_periodic_sieve_obstruction {M p : ℕ} (hM : 1 ≤ M) (hMp : M ≤ p)
    (hp5 : 5 ≤ p) (hcop : Nat.Coprime M p) (B : ℕ) :
    (leftFactorial p : ZMod M) = (leftFactorial M : ZMod M) ∧
    leftFactorial p % 4 = 2 ∧
    ∃ X : ℕ, B < X ∧ p ∣ X ∧ (X : ZMod M) = (leftFactorial p : ZMod M) := by
  refine ⟨leftFactorial_zmod_eq_of_le hM hMp, leftFactorial_mod_four_eq_two (by omega), ?_⟩
  let cr := Nat.chineseRemainder hcop (leftFactorial p) 0
  let X : ℕ := cr.val + (B + 1) * (M * p)
  refine ⟨X, ?_, ?_, ?_⟩
  · dsimp [X]
    have hmp_pos : 1 ≤ M * p := Nat.mul_pos (by omega) (by omega)
    have hmul_le : (B + 1) * 1 ≤ (B + 1) * (M * p) := Nat.mul_le_mul_left (B + 1) hmp_pos
    omega
  · have hp_cr : p ∣ cr.val := by
      have hmod : cr.val % p = 0 := by
        simpa [Nat.ModEq] using cr.property.2
      exact Nat.dvd_of_mod_eq_zero hmod
    exact dvd_add hp_cr ⟨(B + 1) * M, by ring⟩
  · have hm_cr : cr.val % M = leftFactorial p % M := cr.property.1
    have hX_mod : X % M = leftFactorial p % M := by
      dsimp [X]
      have hmul : (B + 1) * (M * p) = ((B + 1) * p) * M := by ring
      rw [hmul, Nat.add_mul_mod_self_right, hm_cr]
    have hdiff : (X : ZMod M) = ((X % M : ℕ) : ZMod M) := by
      conv_lhs => rw [← Nat.div_add_mod X M]
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    have hdiff2 : (leftFactorial p : ZMod M) = ((leftFactorial p % M : ℕ) : ZMod M) := by
      conv_lhs => rw [← Nat.div_add_mod (leftFactorial p) M]
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    rw [hdiff, hdiff2, hX_mod]

end TruthMines.KurepaLeftFactorial
