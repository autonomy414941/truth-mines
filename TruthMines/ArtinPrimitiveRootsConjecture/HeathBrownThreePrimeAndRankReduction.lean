import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TruthMines.ArtinPrimitiveRootsConjecture.KummerSplittingAndOrderObstruction

/-!
# Multiplicative Rank, Two-Generator LCM, and Safe-Prime Primitive Root Reductions

Pure-kernel structural theorems on multiplicative generation in `(ZMod p)ˣ` underlying
Gupta–Murty / Heath-Brown collective primitive root arguments and Sophie Germain / Fermat
prime-factorizations of `p - 1`:
1. Exact generator-power criterion (`orderOf (g ^ k) = p - 1 ↔ Nat.Coprime k (p - 1)`) and
   exact totient count `#{x : (ZMod p)ˣ | orderOf x = p - 1} = Nat.totient (p - 1)`.
2. Exact two-generator LCM theorem in `(ZMod p)ˣ`:
   for any `u, v : (ZMod p)ˣ`, there exists `w ∈ Subgroup.closure {u, v}` with
   `orderOf w = Nat.lcm (orderOf u) (orderOf v)`. Consequently, `Nat.lcm (orderOf u) (orderOf v) = p - 1`
   guarantees a primitive root in `Subgroup.closure {u, v}`.
3. Exact subgroup-generation order bound: if `u, v : (ZMod p)ˣ` satisfy
   `Nat.lcm (orderOf u) (orderOf v) = p - 1` and `orderOf u ∣ (p - 1) / q` for a prime `q ∣ p - 1`,
   then `q ∣ orderOf v` and `q ≤ orderOf v`.
4. Exact Fermat-prime (`p - 1 = 2 ^ k`) and safe-prime (`p = 2 * q + 1`, `q` odd prime)
   primitive-root criteria.
-/

namespace TruthMines.ArtinPrimitiveRootsConjecture

/-- If `g` is a primitive root modulo a prime `p`, then `g ^ k` is a primitive root modulo `p`
if and only if `Nat.Coprime k (p - 1)`. -/
theorem pow_isPrimitiveRoot_iff_coprime {p : ℕ} (hp : p.Prime) {g : (ZMod p)ˣ}
    (hg : orderOf g = p - 1) (k : ℕ) :
    orderOf (g ^ k) = p - 1 ↔ Nat.Coprime k (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  rw [orderOf_pow, hg]
  constructor
  · intro hdiv
    have hpos : 0 < Nat.gcd (p - 1) k := Nat.gcd_pos_of_pos_left _ (by omega)
    by_contra hncop
    have hne1 : Nat.gcd (p - 1) k ≠ 1 := by
      intro h1
      exact hncop (Nat.coprime_comm.mp h1)
    have hgt1 : 1 < Nat.gcd (p - 1) k := by omega
    have hlt : (p - 1) / Nat.gcd (p - 1) k < p - 1 := Nat.div_lt_self (by omega) hgt1
    omega
  · intro hcop
    rw [Nat.coprime_comm.mp hcop, Nat.div_one]

/-- Exact count of primitive roots in `(ZMod p)ˣ` equals `Nat.totient (p - 1)`. -/
theorem card_primitiveRoots_units_eq_totient {p : ℕ} [NeZero p] (hp : p.Prime) :
    (Finset.univ.filter fun x : (ZMod p)ˣ => orderOf x = p - 1).card = Nat.totient (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  have hbij : (Finset.univ.filter fun x : (ZMod p)ˣ => orderOf x = p - 1) =
      (Finset.range (p - 1) |>.filter fun k => Nat.Coprime k (p - 1)).image (fun k => g ^ k) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      have hx_mem : x ∈ Subgroup.zpowers g := hg x
      rw [Subgroup.mem_zpowers_iff] at hx_mem
      rcases hx_mem with ⟨k, rfl⟩
      let r : ℕ := (k % ((p - 1 : ℕ) : ℤ)).toNat
      have hr_lt : r < p - 1 := by
        have hmod_nonneg : 0 ≤ k % ((p - 1 : ℕ) : ℤ) := Int.emod_nonneg _ (by omega)
        have hmod_lt : k % ((p - 1 : ℕ) : ℤ) < ((p - 1 : ℕ) : ℤ) := Int.emod_lt_of_pos _ (by omega)
        omega
      have hr_pow : g ^ k = g ^ r := by
        have hdiv : ((p - 1 : ℕ) : ℤ) ∣ k - (r : ℤ) := by
          have hmod_nonneg : 0 ≤ k % ((p - 1 : ℕ) : ℤ) := Int.emod_nonneg _ (by omega)
          have hr_eq : (r : ℤ) = k % ((p - 1 : ℕ) : ℤ) := Int.toNat_of_nonneg hmod_nonneg
          refine ⟨k / ((p - 1 : ℕ) : ℤ), ?_⟩
          have heq := Int.mul_ediv_add_emod k ((p - 1 : ℕ) : ℤ)
          rw [← hr_eq] at heq
          linarith
        rcases hdiv with ⟨t, ht⟩
        have hk_eq : k = (r : ℤ) + ((p - 1 : ℕ) : ℤ) * t := by linarith
        rw [hk_eq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, ← hord_g,
          pow_orderOf_eq_one, one_zpow, mul_one]
      rw [hr_pow] at hx ⊢
      refine ⟨r, ⟨hr_lt, (pow_isPrimitiveRoot_iff_coprime hp hord_g r).mp hx⟩, rfl⟩
    · rintro ⟨r, ⟨_, hcop⟩, rfl⟩
      exact (pow_isPrimitiveRoot_iff_coprime hp hord_g r).mpr hcop
  rw [hbij, Finset.card_image_of_injOn]
  · simp only [Nat.totient_eq_card_coprime, Nat.coprime_comm]
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred] at ha hb
    have hpow_eq : g ^ (a : ℤ) = g ^ (b : ℤ) := by simpa [zpow_natCast] using hab
    have hdvd : (orderOf g : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
      rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, hpow_eq, mul_inv_cancel]
    rw [hord_g] at hdvd
    rcases hdvd with ⟨t, ht⟩
    have ha_lt : (a : ℤ) < ((p - 1 : ℕ) : ℤ) := by exact_mod_cast ha.1
    have hb_lt : (b : ℤ) < ((p - 1 : ℕ) : ℤ) := by exact_mod_cast hb.1
    have ht0 : t = 0 := by nlinarith
    subst ht0
    omega

/-- In `(ZMod p)ˣ`, any two elements `u, v` have a product of powers inside
`Subgroup.closure {u, v}` whose order is `Nat.lcm (orderOf u) (orderOf v)`. -/
theorem exists_mem_closure_orderOf_eq_lcm {p : ℕ} (u v : (ZMod p)ˣ) :
    ∃ w ∈ Subgroup.closure ({u, v} : Set (ZMod p)ˣ),
      orderOf w = Nat.lcm (orderOf u) (orderOf v) := by
  obtain ⟨w, hw_mem, hw_ord⟩ := Commute.exists_orderOf_eq_lcm (G := (ZMod p)ˣ) (Commute.all u v)
  refine ⟨w, ?_, hw_ord⟩
  exact Submonoid.closure_le.mpr (fun _ hx => Subgroup.subset_closure hx) hw_mem

/-- If `Nat.lcm (orderOf u) (orderOf v) = p - 1` for `u, v : (ZMod p)ˣ`, then `Subgroup.closure {u, v}`
contains a primitive root modulo `p`. -/
theorem closure_contains_primitiveRoot_of_lcm_eq {p : ℕ} (_hp : p.Prime) (u v : (ZMod p)ˣ)
    (hlcm : Nat.lcm (orderOf u) (orderOf v) = p - 1) :
    ∃ w ∈ Subgroup.closure ({u, v} : Set (ZMod p)ˣ), orderOf w = p - 1 := by
  obtain ⟨w, hw_mem, hw_ord⟩ := exists_mem_closure_orderOf_eq_lcm u v
  exact ⟨w, hw_mem, hw_ord.trans hlcm⟩

/-- Two-generator index-lower-bound: if `u, v : (ZMod p)ˣ` satisfy `Nat.lcm (orderOf u) (orderOf v) = p - 1`
and `orderOf u ∣ (p - 1) / q` for a prime `q ∣ p - 1`, then `q ∣ orderOf v` and hence `q ≤ orderOf v`. -/
theorem prime_dvd_orderOf_of_lcm_eq_and_dvd_div {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq_dvd : q ∣ p - 1) {u v : (ZMod p)ˣ}
    (hlcm : Nat.lcm (orderOf u) (orderOf v) = p - 1)
    (hu : orderOf u ∣ (p - 1) / q) :
    q ∣ orderOf v ∧ q ≤ orderOf v := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  let k : ℕ := Nat.factorization (p - 1) q
  have hk1 : 1 ≤ k := hq.factorization_pos_of_dvd (by omega) hq_dvd
  have hqk : q ^ k ∣ p - 1 := Nat.ordProj_dvd (p - 1) q
  have hqk_not_u : ¬ q ^ k ∣ orderOf u := by
    intro hdiv
    have h1 : q ^ k ∣ (p - 1) / q := dvd_trans hdiv hu
    have h2 : q * q ^ k ∣ q * ((p - 1) / q) := mul_dvd_mul_left q h1
    rw [Nat.mul_div_cancel' hq_dvd, show q * q ^ k = q ^ (k + 1) by ring] at h2
    have hpow_le : k + 1 ≤ k := (Nat.Prime.pow_dvd_iff_le_factorization hq (by omega)).mp h2
    omega
  have hqk_dvd_lcm : q ^ k ∣ Nat.lcm (orderOf u) (orderOf v) := by
    rw [hlcm]
    exact hqk
  have hqk_v : q ^ k ∣ orderOf v := by
    have hpp := (Nat.Prime.pow_dvd_iff_le_factorization hq (by omega)).mp hqk_dvd_lcm
    have hfac_lcm : (Nat.lcm (orderOf u) (orderOf v)).factorization q =
        max ((orderOf u).factorization q) ((orderOf v).factorization q) :=
      Nat.factorization_lcm (Nat.ne_zero_of_lt (orderOf_pos u)) (Nat.ne_zero_of_lt (orderOf_pos v)) ▸ rfl
    have hu_lt : (orderOf u).factorization q < k := by
      by_contra hge
      push Not at hge
      exact hqk_not_u ((Nat.Prime.pow_dvd_iff_le_factorization hq (Nat.ne_zero_of_lt (orderOf_pos u))).mpr hge)
    have hv_ge : k ≤ (orderOf v).factorization q := by
      rw [hfac_lcm] at hpp
      omega
    exact (Nat.Prime.pow_dvd_iff_le_factorization hq (Nat.ne_zero_of_lt (orderOf_pos v))).mpr hv_ge
  have hq_v : q ∣ orderOf v := dvd_trans (dvd_pow_self q (by omega)) hqk_v
  exact ⟨hq_v, Nat.le_of_dvd (orderOf_pos v) hq_v⟩

/-- Fermat-prime primitive-root criterion: if `p` is prime and `p - 1 = 2 ^ k` (`k ≥ 1`), then
`a : ℤ` is a primitive root modulo `p` if and only if `(a : ZMod p) ≠ 0` and
`(a : ZMod p) ^ ((p - 1) / 2) ≠ 1` (i.e., `a` is a quadratic non-residue mod `p`). -/
theorem fermat_prime_primitiveRoot_iff {a : ℤ} {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hpm1 : p - 1 = 2 ^ k) :
    p ∈ primitiveRootPrimes a ↔ (a : ZMod p) ≠ 0 ∧ (a : ZMod p) ^ ((p - 1) / 2) ≠ 1 := by
  rw [primitiveRootPrimes, Set.mem_ofPred]
  refine ⟨fun ⟨_, hord⟩ => ?_, fun ⟨ha0, hquad⟩ => ⟨hp, ?_⟩⟩
  · exact ⟨zmod_ne_zero_of_orderOf_eq_sub_one hp hord,
      ((orderOf_zmod_eq_sub_one_iff_forall_prime_dvd hp).mp hord).2 2 Nat.prime_two
        (by rw [hpm1]; exact dvd_pow_self 2 (by omega))⟩
  · rw [orderOf_zmod_eq_sub_one_iff_forall_prime_dvd hp]
    refine ⟨ha0, fun q hq hqdvd => ?_⟩
    rw [hpm1] at hqdvd
    have hq2 : q = 2 := by
      have := hq.dvd_of_dvd_pow hqdvd
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this
    subst hq2
    exact hquad

/-- Safe-prime primitive-root criterion: if `p = 2 * q + 1` with `p` prime and `q` an odd prime,
then `a : ℤ` is a primitive root modulo `p` if and only if `(a : ZMod p) ≠ 0`,
`(a : ZMod p) ≠ -1`, and `(a : ZMod p) ^ q ≠ 1`. -/
theorem safe_prime_primitiveRoot_iff {a : ℤ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (_hq_odd : q ≠ 2) (hpq : p = 2 * q + 1) :
    p ∈ primitiveRootPrimes a ↔
      (a : ZMod p) ≠ 0 ∧ (a : ZMod p) ≠ -1 ∧ (a : ZMod p) ^ q ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpm1 : p - 1 = 2 * q := by omega
  rw [primitiveRootPrimes, Set.mem_ofPred, orderOf_zmod_eq_sub_one_iff_forall_prime_dvd hp]
  constructor
  · rintro ⟨_, ha0, hno⟩
    refine ⟨ha0, ?_, ?_⟩
    · intro hneg
      have hq_pow : (a : ZMod p) ^ ((p - 1) / q) = 1 := by
        have hdivq : (p - 1) / q = 2 := by
          rw [hpm1, mul_comm, Nat.mul_div_cancel_left _ hq.pos]
        rw [hdivq, hneg]
        norm_num
      exact hno q hq (by rw [hpm1]; exact dvd_mul_left q 2) hq_pow
    · have hdiv2 : (p - 1) / 2 = q := by omega
      simpa [hdiv2] using hno 2 Nat.prime_two (by rw [hpm1]; exact dvd_mul_right 2 q)
  · rintro ⟨ha0, hne_neg, hqpow⟩
    refine ⟨hp, ha0, fun r hr hrdvd => ?_⟩
    rw [hpm1] at hrdvd
    rcases hr.dvd_mul.mp hrdvd with hr2 | hrq
    · have hr_eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2
      rw [hr_eq]
      have hdiv2 : (p - 1) / 2 = q := by omega
      rwa [hdiv2]
    · have hr_eq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
      rw [hr_eq]
      have hdivq : (p - 1) / q = 2 := by
        rw [hpm1, mul_comm, Nat.mul_div_cancel_left _ hq.pos]
      rw [hdivq]
      intro hsq
      have hfac : ((a : ZMod p) - 1) * ((a : ZMod p) + 1) = 0 := by
        linear_combination hsq
      rcases mul_eq_zero.mp hfac with h1 | hneg
      · have ha1 : (a : ZMod p) = 1 := sub_eq_zero.mp h1
        apply hqpow
        rw [ha1, one_pow]
      · exact hne_neg (eq_neg_of_add_eq_zero_left hneg)

end TruthMines.ArtinPrimitiveRootsConjecture
