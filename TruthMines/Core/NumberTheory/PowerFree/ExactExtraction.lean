module

public import TruthMines.Core.NumberTheory.PowerFree.ExactExtractionDefs
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Extracting the full power from a polynomial value

We sieve on the quotient after removing a prescribed power. In particular
the primes dividing the prescribed factor are still included in the sieve.
-/

@[expose] public section

open Filter Polynomial Real Finset
open scoped Classical Topology

noncomputable section

namespace TruthMines.Core.NumberTheory.PowerFree

lemma free_ne_zero {k a : ℕ} (h : Free k a) : a ≠ 0 := by
  rintro rfl
  exact h ⟨2,Nat.prime_two⟩ (dvd_zero _)

lemma exact_mul {k y b : ℕ} (hy : 0 < y) : Exact k y (y^k*b) ↔ Free k b := by
  simp only [Exact, mul_pow, Nat.mul_dvd_mul_iff_left (pow_pos hy k), dvd_mul_right, true_and]
  exact ⟨And.right, fun h => ⟨mul_ne_zero (pow_pos hy _).ne' (free_ne_zero h), h⟩⟩

lemma exact_signed {k y : ℕ} (hy : 0 < y) {a : ℤ} :
    Exact k y a.natAbs ↔ ∃ d : ℤ, Free k d.natAbs ∧ a = d * (y : ℤ)^k := by
  constructor
  · intro h
    have hd : (y : ℤ)^k ∣ a := by rw [← Nat.cast_pow, Int.natCast_dvd]; exact h.2.1
    obtain ⟨d,rfl⟩ := hd
    refine ⟨d, ?_, mul_comm ..⟩
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
    exact (exact_mul hy).mp h
  · rintro ⟨d,h,rfl⟩
    rw [mul_comm, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact (exact_mul hy).mpr h

lemma exists_exact {a k : ℕ} (ha : a ≠ 0) (hk : k ≠ 0) :
    ∃ y : ℕ, 0 < y ∧ Exact k y a := by
  let s := (Icc 1 a).filter (fun y => y^k ∣ a)
  have hs : 1 ∈ s := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.one_le_iff_ne_zero.mpr ha⟩,
    by simp⟩
  obtain ⟨y,hy,hm⟩ := s.exists_max_image id ⟨1,hs⟩
  obtain ⟨hy,hd⟩ := mem_filter.mp hy
  have hp : 0 < y := (mem_Icc.mp hy).1
  refine ⟨y,hp,ha,hd,?_⟩
  intro p h
  have hlt : y < y*p.val := by simpa using Nat.mul_lt_mul_of_pos_left p.property.one_lt hp
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) ((dvd_pow_self _ hk).trans h)
  exact hlt.not_ge (hm _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.le.trans_lt hlt, hle⟩, h⟩))

private lemma modulus_dvd_iff (s : Finset Nat.Primes) (k b : ℕ) :
    modulus s ^ k ∣ b ↔ ∀ p ∈ s, p.val^k ∣ b := by
  rw [modulus, ← Finset.prod_pow]
  refine ⟨fun h p hp => (Finset.dvd_prod_of_mem _ hp).trans h, ?_⟩
  intro h
  refine Finset.prod_dvd_of_isRelPrime ?_ h
  intro p _ q _ hpq
  exact Nat.coprime_iff_isRelPrime.mp
    (((Nat.coprime_primes p.property q.property).mpr
      (fun he => hpq (Subtype.ext he))).pow k k)

private lemma sieve_value {k b : ℕ} (hk : k ≠ 0) (hb : b ≠ 0) :
    HasSum (fun s : Finset Nat.Primes =>
      if modulus s ^ k ∣ b then (-1 : ℝ)^#s else 0) (if Free k b then 1 else 0) := by
  let pool : Finset Nat.Primes := b.primeFactors.subtype Nat.Prime
  let t := pool.filter (fun p => p.val^k ∣ b)
  have ht (p : Nat.Primes) : p ∈ t ↔ p.val^k ∣ b := by
    have hi : p ∈ pool ↔ p.val ∈ b.primeFactors := Finset.mem_subtype
    rw [mem_filter, hi, Nat.mem_primeFactors]
    exact ⟨And.right, fun h => ⟨⟨p.property, (dvd_pow_self _ hk).trans h, hb⟩, h⟩⟩
  have hm (s : Finset Nat.Primes) : s ∈ t.powerset ↔ modulus s ^ k ∣ b := by
    simp only [mem_powerset, subset_iff, ht, modulus_dvd_iff]
  have hf : t = ∅ ↔ Free k b := by simp only [eq_empty_iff_forall_notMem, ht, Free]
  convert hasSum_sum_of_ne_finset_zero (s := t.powerset)
    (L := SummationFilter.unconditional _) (f := fun s : Finset Nat.Primes =>
    if modulus s ^ k ∣ b then (-1 : ℝ)^#s else 0)
    (fun s hs => ite_eq_right (mt (hm s).mpr hs)) using 1
  rw [sum_congr rfl (fun s hs => ite_eq_left ((hm s).mp hs))]
  simp only [← hf]
  have hi := prod_one_add (f := fun _ : Nat.Primes => (-1 : ℝ)) t
  simp [prod_const] at hi
  rw [← hi]
  split
  · rename_i h; rw [h]; simp
  · exact (zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr ‹_›))).symm

private lemma sieve_hit (F : ℤ[X]) {k y : ℕ} (hk : k ≠ 0) (hy : 0 < y) (i : ℕ) :
    HasSum (fun s : Finset Nat.Primes => (-1 : ℝ)^#s * hit F k (y*modulus s) i)
      (if Exact k y (value F i) then 1 else 0) := by
  by_cases ha : value F i = 0
  · simp [hit, Exact, ha]
  by_cases hd : y^k ∣ value F i
  · obtain ⟨b,hb⟩ := hd
    have hne : b ≠ 0 := by intro h; apply ha; rw [hb,h,mul_zero]
    simp only [hit, ha, ne_eq, not_false_eq_true, true_and]
    simp only [hb, exact_mul hy, mul_pow,
      Nat.mul_dvd_mul_iff_left (pow_pos hy k), mul_ite, mul_one, mul_zero]
    exact sieve_value hk hne
  · have hs (s : Finset Nat.Primes) : ¬(y*modulus s)^k ∣ value F i :=
      fun h => hd ((pow_dvd_pow_of_dvd (dvd_mul_right ..) k).trans h)
    simp [hit, Exact, hd, hs]

lemma sieve_actual (F : ℤ[X]) {k y : ℕ} (hk : k ≠ 0) (hy : 0 < y) (N : ℕ) :
    HasSum (fun s : Finset Nat.Primes => (-1 : ℝ)^#s * actual F k N (y*modulus s))
      (extracted F k N y : ℝ) := by
  simpa only [actual, mul_sum, sum_boole, extracted] using
    hasSum_sum (s := range N) (fun i _ => sieve_hit F hk hy i)

lemma index_injective {y : ℕ} (hy : 0 < y) :
    Function.Injective (fun s => y * modulus s) :=
  fun _ _ he => modulus_injective (Nat.eq_of_mul_eq_mul_left hy he)

lemma sieve_mass {F : ℤ[X]} {k y : ℕ} (hs : Summable (frequency F k)) (hy : 0 < y) :
    HasSum (fun s : Finset Nat.Primes => (-1 : ℝ)^#s * frequency F k (y*modulus s))
      (mass F k y) := by
  apply Summable.hasSum
  apply Summable.of_abs
  simpa only [Function.comp_def, abs_mul, abs_neg_one_pow, one_mul] using
    (hs.comp_injective (index_injective hy)).abs

/-! ## Maximal square factor -/

variable {y v a : ℕ}

/-- Every square dividing the integer value has its root dividing the exact square factor. -/
lemma square_divides (hy : 0 < y) (ha : Exact 2 y a) (hv : v^2 ∣ a) : v ∣ y := by
  obtain ⟨b,rfl⟩ := ha.2.1
  have hb := ha.1
  have hb' : b ≠ 0 := right_ne_zero_of_mul hb
  have hv' : v ≠ 0 := by
    rintro rfl
    simp only [zero_pow (by decide : 2 ≠ 0),zero_dvd_iff] at hv
    exact hb hv
  have hf : Squarefree b := (free_two b).mp ((exact_mul hy).mp ha)
  apply (Nat.factorization_le_iff_dvd hv' hy.ne').mp
  intro l
  have h := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hv') hb).mpr hv l
  have hh := hf.natFactorization_le_one l
  rw [Nat.factorization_mul (by positivity) hb',Nat.factorization_pow,Nat.factorization_pow] at h
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at h
  omega

lemma exact_unique (hy : 0 < y) (hv : 0 < v) (ha : Exact 2 y a) (hb : Exact 2 v a) : y = v :=
  Nat.dvd_antisymm (square_divides hv hb ha.2.1) (square_divides hy ha hb.2.1)

end TruthMines.Core.NumberTheory.PowerFree
