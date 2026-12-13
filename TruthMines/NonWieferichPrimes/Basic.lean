import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import TruthMines.RamanujanTauPrimeValuesAndAbcBounds.SharpAbcLayerExponentsAndTheorem1Upgrade

/-!
# Wieferich and Non-Wieferich Primes: Elementary Core and Silverman's Criterion

This module establishes the foundational definitions and unconditional lemmas for Wieferich and
non-Wieferich primes in any base `a ≥ 2`:

1. `IsWieferichPrime a p`: `p` is prime and `a ^ (p - 1) ≡ 1 [MOD p ^ 2]`.
2. Concrete pure-kernel verifications: `1093` and `3511` are base-2 Wieferich primes, while
   `3`, `5`, and `7` are non-Wieferich in base `2`.
3. `uPart m`: the unitary squarefree part `∏_{p ∣ m, p² ∤ m} p` of `m`, with the unconditional
   radical bound `natRadical m ^ 2 ≤ uPart m * m`.
4. **Silverman's Valuation Criterion (1988)**: if `2 ≤ a`, `1 ≤ n`, `p` is prime, `p ∣ a ^ n - 1`,
   and `¬ p ^ 2 ∣ a ^ n - 1`, then `¬ IsWieferichPrime a p`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.NonWieferichPrimes

open TruthMines.RamanujanTauPrimeValuesAndAbcBounds

/-- A prime `p` is a **Wieferich prime** in base `a` if `a ^ (p - 1) ≡ 1 [MOD p ^ 2]`. -/
def IsWieferichPrime (a p : ℕ) : Prop :=
  p.Prime ∧ a ^ (p - 1) ≡ 1 [MOD p ^ 2]

/-- Base-2 Wieferich prime `p = 1093` (Meissner, 1913). -/
theorem wieferich_two_1093 : IsWieferichPrime 2 1093 := by
  refine ⟨by norm_num, ?_⟩
  have h1 : 2 ^ 21 ≡ 902503 [MOD 1093 ^ 2] := by norm_num [Nat.ModEq]
  have h2 : 902503 ^ 13 ≡ 371057 [MOD 1093 ^ 2] := by norm_num [Nat.ModEq]
  have h3 : 371057 ^ 4 ≡ 1 [MOD 1093 ^ 2] := by norm_num [Nat.ModEq]
  rw [show (1093 - 1 : ℕ) = (21 * 13) * 4 by norm_num, pow_mul, pow_mul]
  exact (((h1.pow 13).trans h2).pow 4).trans h3

/-- Base-2 Wieferich prime `p = 3511` (Beeger, 1922). -/
theorem wieferich_two_3511 : IsWieferichPrime 2 3511 := by
  refine ⟨by norm_num, ?_⟩
  have h1 : 2 ^ 15 ≡ 32768 [MOD 3511 ^ 2] := by norm_num [Nat.ModEq]
  have h2 : 32768 ^ 13 ≡ 1131557 [MOD 3511 ^ 2] := by norm_num [Nat.ModEq]
  have h3 : 1131557 ^ 18 ≡ 1 [MOD 3511 ^ 2] := by norm_num [Nat.ModEq]
  rw [show (3511 - 1 : ℕ) = (15 * 13) * 18 by norm_num, pow_mul, pow_mul]
  exact (((h1.pow 13).trans h2).pow 18).trans h3

/-- `3` is a non-Wieferich prime in base `2`. -/
theorem not_wieferich_two_3 : ¬ IsWieferichPrime 2 3 := by
  intro ⟨_, h⟩
  have : 2 ^ 2 % 9 = 1 % 9 := h
  omega

/-- `5` is a non-Wieferich prime in base `2`. -/
theorem not_wieferich_two_5 : ¬ IsWieferichPrime 2 5 := by
  intro ⟨_, h⟩
  have : 2 ^ 4 % 25 = 1 % 25 := h
  omega

/-- `7` is a non-Wieferich prime in base `2`. -/
theorem not_wieferich_two_7 : ¬ IsWieferichPrime 2 7 := by
  intro ⟨_, h⟩
  have : 2 ^ 6 % 49 = 1 % 49 := h
  omega

/-- Any prime dividing `a` (`a ≥ 1`) is non-Wieferich in base `a`. -/
lemma not_wieferich_of_dvd {a p : ℕ} (hp : p.Prime) (hdvd : p ∣ a) :
    ¬ IsWieferichPrime a p := by
  intro ⟨_, hmod⟩
  have hp1 : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hpdvd_pow : p ∣ a ^ (p - 1) := dvd_trans hdvd (dvd_pow_self a (by omega))
  have hmodp : a ^ (p - 1) ≡ 1 [MOD p] := hmod.of_dvd (dvd_pow_self p (by omega))
  have h0 : a ^ (p - 1) ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpdvd_pow
  have h01 : 0 ≡ 1 [MOD p] := h0.symm.trans hmodp
  have hdvd1 : p ∣ 1 := Nat.modEq_zero_iff_dvd.mp h01.symm
  exact hp.not_dvd_one hdvd1

/-- Binomial congruence `(1 + p * k) ^ m ≡ 1 + m * (p * k) [MOD p ^ 2]`. -/
private lemma one_add_mul_pow_mod_sq (p k m : ℕ) :
    (1 + p * k) ^ m ≡ 1 + m * (p * k) [MOD p ^ 2] := by
  induction m with
  | zero => simp [Nat.ModEq]
  | succ m ih =>
    rw [pow_succ]
    have hmul : (1 + p * k) ^ m * (1 + p * k) ≡ (1 + m * (p * k)) * (1 + p * k) [MOD p ^ 2] :=
      ih.mul_right (1 + p * k)
    refine hmul.trans ?_
    have hexp : (1 + m * (p * k)) * (1 + p * k) =
        (1 + (m + 1) * (p * k)) + p ^ 2 * (m * k ^ 2) := by ring
    rw [hexp, Nat.ModEq, Nat.add_mul_mod_self_left]

/-- **Silverman's Valuation Criterion (1988)**: If `2 ≤ a`, `1 ≤ n`, `p` is prime, `p ∣ a ^ n - 1`,
and `¬ p ^ 2 ∣ a ^ n - 1`, then `p` is **not** a Wieferich prime in base `a`. -/
theorem not_wieferich_of_dvd_not_sq_dvd {a n p : ℕ} (ha : 2 ≤ a) (_hn : 1 ≤ n)
    (hp : p.Prime) (hdvd : p ∣ a ^ n - 1) (hnsq : ¬ p ^ 2 ∣ a ^ n - 1) :
    ¬ IsWieferichPrime a p := by
  intro ⟨_, hwie⟩
  have h1_le_an : 1 ≤ a ^ n := Nat.one_le_pow n a (by omega)
  have han_modp : a ^ n ≡ 1 [MOD p] :=
    ((Nat.modEq_iff_dvd' h1_le_an).mpr hdvd).symm
  have hap_modp : a ^ (p - 1) ≡ 1 [MOD p] :=
    hwie.of_dvd (dvd_pow_self p (by omega))
  -- Work in `ZMod p` using `orderOf` to descend from `n` and `p - 1` to `g = gcd n (p - 1)`
  let : Fact p.Prime := ⟨hp⟩
  have haz_n : (a : ZMod p) ^ n = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
    exact han_modp
  have haz_p : (a : ZMod p) ^ (p - 1) = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
    exact hap_modp
  have hord_dvd_n : orderOf (a : ZMod p) ∣ n := orderOf_dvd_of_pow_eq_one haz_n
  have hord_dvd_p : orderOf (a : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one haz_p
  set g := Nat.gcd n (p - 1)
  have hord_dvd_g : orderOf (a : ZMod p) ∣ g := Nat.dvd_gcd hord_dvd_n hord_dvd_p
  have haz_g : (a : ZMod p) ^ g = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_g
  have hag_modp : a ^ g ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa [Nat.cast_pow, Nat.cast_one] using haz_g
  have h1_le_ag : 1 ≤ a ^ g := Nat.one_le_pow g a (by omega)
  have hp_dvd_ag : p ∣ a ^ g - 1 := (Nat.modEq_iff_dvd' h1_le_ag).mp hag_modp.symm
  rcases hp_dvd_ag with ⟨k, hk⟩
  have hag_eq : a ^ g = 1 + p * k := by omega
  -- Lift `a ^ (p - 1) ≡ 1 [MOD p^2]` down to `a ^ g ≡ 1 [MOD p^2]`
  have hg_dvd_p1 : g ∣ p - 1 := Nat.gcd_dvd_right n (p - 1)
  set m := (p - 1) / g
  have hgm : g * m = p - 1 := Nat.mul_div_cancel' hg_dvd_p1
  have hm_pos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · have : p - 1 = 0 := by rw [← hgm, hm0, mul_zero]
      have := hp.two_le
      omega
    · exact hm_pos
  have hm_lt_p : m < p := by
    have hm_le : m ≤ p - 1 := Nat.div_le_self (p - 1) g
    have := hp.two_le
    omega
  have hpow_m : a ^ (p - 1) = (1 + p * k) ^ m := by
    rw [← hgm, pow_mul, hag_eq]
  have hmod_sq : a ^ (p - 1) ≡ 1 + m * (p * k) [MOD p ^ 2] := by
    rw [hpow_m]
    exact one_add_mul_pow_mod_sq p k m
  have h1_mod_sq : 1 + m * (p * k) ≡ 1 [MOD p ^ 2] := hmod_sq.symm.trans hwie
  have hpsq_dvd_mpk : p ^ 2 ∣ m * (p * k) := by
    have hdvd : p ^ 2 ∣ (1 + m * (p * k)) - 1 :=
      (Nat.modEq_iff_dvd' (by omega)).mp h1_mod_sq.symm
    simpa using hdvd
  have hp_dvd_mk : p ∣ m * k := by
    rcases hpsq_dvd_mpk with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hmul : p * (p * t) = p * (m * k) := by
      calc p * (p * t) = p ^ 2 * t := by ring
        _ = m * (p * k) := ht.symm
        _ = p * (m * k) := by ring
    exact Nat.mul_left_cancel hp.pos hmul.symm
  have hp_ndvd_m : ¬ p ∣ m := Nat.not_dvd_of_pos_of_lt hm_pos hm_lt_p
  have hp_dvd_k : p ∣ k := (hp.dvd_mul.mp hp_dvd_mk).resolve_left hp_ndvd_m
  rcases hp_dvd_k with ⟨r, hr⟩
  have hag_mod_sq : a ^ g ≡ 1 [MOD p ^ 2] := by
    refine ((Nat.modEq_iff_dvd' h1_le_ag).mpr ⟨r, ?_⟩).symm
    have : a ^ g - 1 = p * k := by omega
    rw [this, hr]
    ring
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_left n (p - 1)
  have han_mod_sq : a ^ n ≡ 1 [MOD p ^ 2] := by
    rw [← Nat.mul_div_cancel' hg_dvd_n, pow_mul]
    simpa using hag_mod_sq.pow (n / g)
  exact hnsq ((Nat.modEq_iff_dvd' h1_le_an).mp han_mod_sq.symm)

/-! ## Unitary squarefree part `uPart` and unconditional radical bound -/

/-- The unitary squarefree part `uPart m = ∏_{p ∣ m, p² ∤ m} p` of `m : ℕ`. -/
def uPart (m : ℕ) : ℕ :=
  ∏ p ∈ (natPrimeDivisors m).filter (fun p ↦ ¬ p ^ 2 ∣ m), p

lemma uPart_pos (m : ℕ) : 0 < uPart m := by
  unfold uPart
  refine Finset.prod_pos fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  unfold natPrimeDivisors at hp
  exact (Finset.mem_filter.mp hp.1).2.1.pos

private lemma prod_primes_pow_dvd {m : ℕ} {s : Finset ℕ} {f : ℕ → ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ p ^ f p ∣ m) : (∏ p ∈ s, p ^ f p) ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha_info := hs a (Finset.mem_insert_self a t)
    have ht_dvd := ih (fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))
    have hcop : (a ^ f a).Coprime (∏ p ∈ t, p ^ f p) := by
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      have hp_info := hs p (Finset.mem_insert_of_mem hp)
      have hne : a ≠ p := fun heq ↦ ha (heq ▸ hp)
      exact ((Nat.coprime_primes ha_info.1 hp_info.1).mpr hne).pow (f a) (f p)
    exact hcop.mul_dvd_of_dvd_of_dvd ha_info.2 ht_dvd

lemma uPart_dvd_self (m : ℕ) : uPart m ∣ m := by
  unfold uPart
  have h := prod_primes_pow_dvd (m := m)
    (s := (natPrimeDivisors m).filter (fun p ↦ ¬ p ^ 2 ∣ m))
    (f := fun _ ↦ 1) (by
      intro p hp
      rw [Finset.mem_filter] at hp
      unfold natPrimeDivisors at hp
      have h2 := (Finset.mem_filter.mp hp.1).2
      simpa using h2)
  simpa using h

lemma uPart_le_self {m : ℕ} (hm : 1 ≤ m) : uPart m ≤ m :=
  Nat.le_of_dvd (by omega) (uPart_dvd_self m)

/-- Unconditional radical bound: `rad(m) ^ 2 ≤ uPart(m) * m` for all `m ≥ 1`. -/
theorem natRadical_sq_le_uPart_mul {m : ℕ} (hm : 1 ≤ m) :
    natRadical m ^ 2 ≤ uPart m * m := by
  set U := (natPrimeDivisors m).filter (fun p ↦ ¬ p ^ 2 ∣ m)
  set V := (natPrimeDivisors m).filter (fun p ↦ p ^ 2 ∣ m)
  have hdisj : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro p hpU hpV
    rw [Finset.mem_filter] at hpU hpV
    exact hpU.2 hpV.2
  have hunion : natPrimeDivisors m = U ∪ V := by
    ext p
    simp only [U, V, Finset.mem_union, Finset.mem_filter]
    tauto
  have hrad : natRadical m = uPart m * ∏ p ∈ V, p := by
    change ∏ p ∈ natPrimeDivisors m, p = (∏ p ∈ U, p) * ∏ p ∈ V, p
    rw [hunion, Finset.prod_union hdisj]
  have hdvd_U : uPart m ∣ m := uPart_dvd_self m
  have hdvd_V : (∏ p ∈ V, p ^ 2) ∣ m := by
    refine prod_primes_pow_dvd ?_
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [mem_natPrimeDivisors_iff hm] at hp
    exact ⟨hp.1.1, hp.2⟩
  have hcop_UV : (uPart m).Coprime (∏ p ∈ V, p ^ 2) := by
    unfold uPart
    refine Nat.Coprime.prod_left fun p hpU ↦ Nat.Coprime.prod_right fun q hpV ↦ ?_
    have hp_prime : p.Prime := by
      rw [Finset.mem_filter, mem_natPrimeDivisors_iff hm] at hpU
      exact hpU.1.1
    have hq_prime : q.Prime := by
      rw [Finset.mem_filter, mem_natPrimeDivisors_iff hm] at hpV
      exact hpV.1.1
    have hne : p ≠ q := fun heq ↦ (Finset.disjoint_left.mp hdisj hpU (heq ▸ hpV))
    exact ((Nat.coprime_primes hp_prime hq_prime).mpr hne).pow_right 2
  have hmul_dvd : uPart m * (∏ p ∈ V, p ^ 2) ∣ m :=
    hcop_UV.mul_dvd_of_dvd_of_dvd hdvd_U hdvd_V
  have hmul_le : uPart m * (∏ p ∈ V, p ^ 2) ≤ m :=
    Nat.le_of_dvd (by omega) hmul_dvd
  have hV_sq : (∏ p ∈ V, p) ^ 2 = ∏ p ∈ V, p ^ 2 := by
    rw [Finset.prod_pow]
  calc
    natRadical m ^ 2 = (uPart m * ∏ p ∈ V, p) ^ 2 := by rw [hrad]
    _ = uPart m * (uPart m * (∏ p ∈ V, p) ^ 2) := by ring
    _ = uPart m * (uPart m * ∏ p ∈ V, p ^ 2) := by rw [hV_sq]
    _ ≤ uPart m * m := Nat.mul_le_mul_left (uPart m) hmul_le

end TruthMines.NonWieferichPrimes
