import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.ModEq
import TruthMines.WieferichNumbersAndAbcBounds.SuperFermatAndQuarticExclusions

/-!
# Quantitative Effective Non-Wieferich Prime Distribution from Alpöge's `AbcInequalityRationals.lean` and Zsigmondy / Witt / Local-Sieve Barriers

Bridges the prime-distribution problem `wieferich-and-non-wieferich-primes` directly to Statement 4
(`AbcInequalityRationals.lean`) of Alpöge's 7 December 2026 Lean 4 archive, going beyond
Silverman's qualitative 1988 implication (`abc → ≫_a log x` non-Wieferich primes `≤ x`) in two
complementary directions:

1. **Explicit Effective Lower Bound from Alpöge's `AbcInequalityRationals`
   (`alpogeAbc_linearCore_pow_lower_bound`, `alpogeAbc_injective_nonWieferich_prime_at_prime_exp`,
   `alpogeAbc_effective_nonWieferich_prime_count`)**:
   - Decomposing every `M ≥ 1` into `linearCore M * powerfulCore M = M`, every odd prime factor
     `p ∣ linearCore (a^m - 1)` is unconditionally a non-Wieferich prime in base `a`.
   - Instantiating Alpöge's `AlpogeRationalAbcStatement` across all precision levels `n : ℕ`
     (`ε = 1 / (n + 1)`, `K_n = alpogeTower 3 (12 * n + 90)`) yields the pure-integer power bound
     `(a^m)^n ≤ K_n^(2 * n + 2) * a^(2 * n + 4) * (linearCore (a^m - 1))^(n + 2)` for all `a ≥ 2`,
     `m ≥ 1` (reaching exponent `n / (n + 2) → 1` as `n → ∞`, and `1/3` at `n = 1`).
   - Consequently, for every `n ≥ 1` and every prime `q > alpogeWieferichThreshold n`,
     there exists an odd non-Wieferich prime `p_q < a^q` in base `a` with exact multiplicative order
     `orderOf (a mod p_q) = q` (so `q ∣ (p_q - 1)` and `q ↦ p_q` is strictly injective across primes),
     giving an explicit effective lower bound on `{p ≤ a^Q : IsNonWieferichPrime a p}` with zero
     unspecified constants.
2. **Methodological Obstructions Without `abc`
   (`primitive_divisor_valuation_eq_wieferich_valuation`, `fermatQuotient_mul_identity`,
   `wittFermatDefect_symmetry_and_wieferich_iff`,
   `crt_local_base_sieve_indistinguishability`)**:
   - **Zsigmondy / Cyclotomic Valuation Blindness**: for every odd prime `p ∤ a` with multiplicative
     order `d = orderOf (a mod p)`, `padicValNat p (a^d - 1) = padicValNat p (a^(p - 1) - 1)`, so a
     Zsigmondy primitive prime divisor enters `powerfulCore (a^d - 1)` rather than
     `linearCore (a^d - 1)` **if and only if** `p` is a Wieferich prime in base `a`.
   - **Eisenstein Fermat-Quotient Derivation Law and Big-Witt Fermat-Defect Carry (`2612.00921v1`)**:
     `q_p(a b) = q_p(a) + q_p(b) + p q_p(a) q_p(b)` (so `q_p(a b) ≡ q_p(a) + q_p(b) (mod p)`), and
     the integral Witt defect polynomial `L_p(x) = ((1 + x)^p - 1 - x^p) / p` satisfies
     `L_p(-1 - x) = L_p(x)` and `p ∣ L_p(1) ↔ IsWieferichPrime 2 p`.
   - **CRT Finite-Modulus Base-Sieve Barrier**: for any base `a ≥ 2` and any disjoint finite sets of
     odd primes `S, T`, infinitely many bases `a'` preserve exact Wieferich/non-Wieferich status on
     `S` while making **every** prime in `T` simultaneously Wieferich (`a'^(q - 1) ≡ 1 (mod q^2)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.WieferichNumbersAndAbcBounds

/-! ## Exact statement definitions matching Alpöge's `AbcInequalityRationals.lean` -/

/-- Squarefree radical `rad(m) = ∏_{p ∣ m} p` matching `AbcInequalityRationals.AbcStatement.naturalRadical`. -/
def naturalRadical (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p

/-- Rational `abc` inequality at `(ε, K)` matching `AbcInequalityRationals.AbcStatement.NaturalInequalityAt`. -/
def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

/-- Iterated base-`2` exponential tower matching `AbcInequalityRationals.AbcStatement.tower`. -/
def alpogeTower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ alpogeTower h x

theorem alpogeTower_succ (h x : ℕ) : alpogeTower (h + 1) x = 2 ^ alpogeTower h x := rfl

/-- Exact `Statement` of Alpöge's `AbcInequalityRationals.lean` (Statement 4 of the 41 files). -/
def AlpogeRationalAbcStatement : Prop :=
  ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (alpogeTower 3 (12 * n + 90) : ℕ)

/-- Explicit prime-exponent threshold `(2 * n + 2) * alpogeTower 2 (12 * n + 90) + 4 * n + 8`
derived from arbitrary precision level `n ≥ 1` of `AlpogeRationalAbcStatement`
(at `n = 1`, `4 * 2^(2^102) + 12`). -/
def alpogeWieferichThreshold (n : ℕ) : ℕ :=
  (2 * n + 2) * alpogeTower 2 (12 * n + 90) + 4 * n + 8

/-! ## Linear-powerful core decomposition and unconditional non-Wieferich divisor theorem -/

/-- The **linear-valuation core** `u(m) = ∏_{p ∣ m, v_p(m) = 1} p` of `m`. -/
def linearCore (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => padicValNat p m = 1), p

/-- The **powerful core** `v(m) = ∏_{p ∣ m, v_p(m) ≥ 2} p^{v_p(m)}` of `m`. -/
def powerfulCore (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => 2 ≤ padicValNat p m), p ^ padicValNat p m

private lemma prod_primeFactors_pow_eq_self {m : ℕ} (hm : 1 ≤ m) :
    ∏ p ∈ m.primeFactors, p ^ padicValNat p m = m :=
  prod_primeFactors_pow_padicValNat hm

theorem linearCore_mul_powerfulCore_eq {m : ℕ} (hm : 1 ≤ m) :
    linearCore m * powerfulCore m = m := by
  unfold linearCore powerfulCore
  have hpart := Finset.prod_filter_mul_prod_filter_not
    m.primeFactors (fun p => padicValNat p m = 1) (fun p => p ^ padicValNat p m)
  have h1 : ∏ p ∈ m.primeFactors.filter (fun p => padicValNat p m = 1), p ^ padicValNat p m =
      ∏ p ∈ m.primeFactors.filter (fun p => padicValNat p m = 1), p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2, pow_one]
  have h2_set : m.primeFactors.filter (fun p => ¬ padicValNat p m = 1) =
      m.primeFactors.filter (fun p => 2 ≤ padicValNat p m) := by
    ext p
    simp only [Finset.mem_filter]
    refine and_congr_right fun hp_mem => ?_
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have hge1 : 1 ≤ padicValNat p m := by
      have hp1 : p ^ 1 ∣ m := by simpa using Nat.dvd_of_mem_primeFactors hp_mem
      exact (padicValNat_dvd_iff_le (p := p) (a := m) (by omega) (n := 1)).mp hp1
    omega
  rw [← h1, ← h2_set, hpart, prod_primeFactors_pow_eq_self hm]

theorem linearCore_pos (m : ℕ) : 1 ≤ linearCore m := by
  unfold linearCore
  exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)

private lemma prod_primes_squarefree {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty]
    exact fun _ hx => isUnit_of_dvd_one (dvd_of_mul_right_dvd hx)
  | cons p t hpt ih =>
    have hp : Nat.Prime p := hs p (Finset.mem_cons_self p t)
    have ht : ∀ q ∈ t, Nat.Prime q := fun q hq => hs q (Finset.mem_cons_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ t, q) := by
      refine Nat.Coprime.prod_right fun q hqt => ?_
      exact (Nat.coprime_primes hp (ht q hqt)).mpr (fun h => hpt (h ▸ hqt))
    rw [Finset.prod_cons]
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih ht⟩

theorem squarefree_linearCore (m : ℕ) : Squarefree (linearCore m) :=
  prod_primes_squarefree fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

private lemma prime_mem_of_dvd_prod_primes {p : ℕ} {s : Finset ℕ} (hp : Nat.Prime p)
    (hs : ∀ q ∈ s, Nat.Prime q) (hdvd : p ∣ ∏ q ∈ s, q) : p ∈ s := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact False.elim (hp.not_dvd_one hdvd)
  | cons q t hqt ih =>
    rw [Finset.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpq | hpt
    · have hq : Nat.Prime q := hs q (Finset.mem_cons_self q t)
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
      exact heq ▸ Finset.mem_cons_self q t
    · exact Finset.mem_cons_of_mem (ih (fun r hr => hs r (Finset.mem_cons_of_mem hr)) hpt)

/-- **Zsigmondy / Cyclotomic Valuation Identity**: for every base `a ≥ 2` and odd prime `p` coprime
to `a`, setting `d = orderOf (a mod p)`,
`padicValNat p (a^d - 1) = padicValNat p (a^(p - 1) - 1)`, and moreover for every `m ≥ 1` with
`p ∣ (a^m - 1)` and `¬ p ∣ m`, `padicValNat p (a^m - 1) = padicValNat p (a^(p - 1) - 1)`. -/
theorem primitive_divisor_valuation_eq_wieferich_valuation {a p : ℕ} (ha : 2 ≤ a)
    (hp : Nat.Prime p) (hodd : Odd p) (hcop : Nat.Coprime a p) :
    let u : (ZMod p)ˣ := ZMod.unitOfCoprime a hcop
    padicValNat p (a ^ orderOf u - 1) = padicValNat p (a ^ (p - 1) - 1) ∧
    (IsWieferichPrime a p ↔ 2 ≤ padicValNat p (a ^ orderOf u - 1)) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hp3 : 3 ≤ p := prime_ge_three_of_odd hp hodd
  intro u
  set d := orderOf u
  have hd_pos : 1 ≤ d := orderOf_pos u
  have hu_val : (u : ZMod p) = (a : ZMod p) := ZMod.coe_unitOfCoprime a hcop
  have hu_p1 : u ^ (p - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hu_val, Units.val_one]
    have ha0 : (a : ZMod p) ≠ 0 := by
      rw [← hu_val]
      exact Units.ne_zero u
    exact ZMod.pow_card_sub_one_eq_one ha0
  have hd_p1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_p1
  rcases hd_p1 with ⟨l, hl⟩
  have hl_pos : 1 ≤ l := by
    by_contra h0
    have hl0 : l = 0 := by omega
    rw [hl0, mul_zero] at hl
    omega
  have hl_lt_p : l < p := by
    have hdl : 1 * l ≤ d * l := Nat.mul_le_mul_right l hd_pos
    omega
  have hnot_pl : ¬ p ∣ l := Nat.not_dvd_of_pos_of_lt hl_pos hl_lt_p
  have hp_ad : p ∣ a ^ d - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hle : 1 ≤ a ^ d := Nat.one_le_pow _ _ (by omega)
    have hud : (a : ZMod p) ^ d = 1 := by
      rw [← hu_val, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one, hud, sub_self]
  have had_ge : 2 ≤ a ^ d := by
    calc 2 ≤ a ^ 1 := by simp [ha]
      _ ≤ a ^ d := Nat.pow_le_pow_right (by omega) hd_pos
  have hap_ge : 2 ≤ a ^ (p - 1) := by
    calc 2 ≤ a ^ 1 := by simp [ha]
      _ ≤ a ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hval_eq : padicValNat p (a ^ (p - 1) - 1) = padicValNat p (a ^ d - 1) := by
    rw [hl, pow_mul, padicValNat_pow_sub_one_odd hp hodd had_ge hp_ad hl_pos,
      padicValNat.eq_zero_of_not_dvd hnot_pl, add_zero]
  refine ⟨hval_eq.symm, ?_⟩
  unfold IsWieferichPrime
  have hdvd_iff : p ^ 2 ∣ a ^ (p - 1) - 1 ↔ 2 ≤ padicValNat p (a ^ d - 1) := by
    rw [padicValNat_dvd_iff_le (p := p) (a := a ^ (p - 1) - 1) (by omega) (n := 2), hval_eq]
  exact ⟨fun h => hdvd_iff.mp h.2.2.2, fun h => ⟨hp, hodd, hcop, hdvd_iff.mpr h⟩⟩

/-- **Every Odd Prime Factor of `linearCore (a^m - 1)` Is Unconditionally Non-Wieferich**:
if `p` is an odd prime dividing `linearCore (a^m - 1)` (`a ≥ 2`, `m ≥ 1`), then `p` is a
non-Wieferich prime in base `a`. -/
theorem isNonWieferichPrime_of_dvd_linearCore {a m p : ℕ} (ha : 2 ≤ a) (hm : 1 ≤ m)
    (hp : Nat.Prime p) (hodd : Odd p) (hdvd : p ∣ linearCore (a ^ m - 1)) :
    IsNonWieferichPrime a p := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hmem : p ∈ (a ^ m - 1).primeFactors.filter (fun q => padicValNat q (a ^ m - 1) = 1) :=
    prime_mem_of_dvd_prod_primes hp
      (fun _ hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hdvd
  obtain ⟨hp_pf, hvp_eq1⟩ := Finset.mem_filter.mp hmem
  have hp_am1 : p ∣ a ^ m - 1 := Nat.dvd_of_mem_primeFactors hp_pf
  have hcop_ap : Nat.Coprime a p := by
    refine Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr ?_)
    intro hpa
    have hpam : p ∣ a ^ m := dvd_pow hpa (by omega)
    have hge1 : 1 ≤ a ^ m := Nat.one_le_pow _ _ (by omega)
    have hp1 : p ∣ 1 := by
      have heq : a ^ m = (a ^ m - 1) + 1 := by omega
      rw [heq] at hpam
      exact (Nat.dvd_add_right hp_am1).mp hpam
    exact hp.not_dvd_one hp1
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime a hcop_ap
  obtain ⟨hval_ord, hiff_w⟩ := primitive_divisor_valuation_eq_wieferich_valuation ha hp hodd hcop_ap
  refine ⟨hp, hodd, hcop_ap, ?_⟩
  intro hp2_p1
  have hge2 : 2 ≤ padicValNat p (a ^ orderOf u - 1) :=
    hiff_w.mp ⟨hp, hodd, hcop_ap, hp2_p1⟩
  have hu_m : u ^ m = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
    have hle : 1 ≤ a ^ m := Nat.one_le_pow _ _ (by omega)
    have h0 : ((a ^ m - 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hp_am1
    rwa [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
  have hd_m : orderOf u ∣ m := orderOf_dvd_of_pow_eq_one hu_m
  rcases hd_m with ⟨k, hk⟩
  have had_ge : 2 ≤ a ^ orderOf u := by
    calc 2 ≤ a ^ 1 := by simp [ha]
      _ ≤ a ^ orderOf u := Nat.pow_le_pow_right (by omega) (orderOf_pos u)
  have hp2_ad : p ^ 2 ∣ a ^ orderOf u - 1 :=
    (padicValNat_dvd_iff_le (by omega)).mpr hge2
  have had_am : a ^ orderOf u - 1 ∣ a ^ m - 1 := by
    rw [hk, pow_mul, ← geom_sum_mul_sub_one (a ^ orderOf u) k (by omega)]
    exact dvd_mul_left _ _
  have ham_ge : 2 ≤ a ^ m := by
    calc 2 ≤ a ^ 1 := by simp [ha]
      _ ≤ a ^ m := Nat.pow_le_pow_right (by omega) hm
  have hge2_am : 2 ≤ padicValNat p (a ^ m - 1) :=
    (padicValNat_dvd_iff_le (by omega)).mp (dvd_trans hp2_ad had_am)
  omega

/-! ## Quantitative Effective Non-Wieferich Prime Distribution from Alpöge's `AbcInequalityRationals` -/

theorem naturalRadical_le_self {m : ℕ} (hm : 1 ≤ m) : naturalRadical m ≤ m := by
  unfold naturalRadical
  conv_rhs => rw [← prod_primeFactors_pow_eq_self hm]
  refine Finset.prod_le_prod fun p hp_mem => ?_
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hge1 : 1 ≤ padicValNat p m := by
    have hp1 : p ^ 1 ∣ m := by simpa using Nat.dvd_of_mem_primeFactors hp_mem
    exact (padicValNat_dvd_iff_le (p := p) (a := m) (by omega) (n := 1)).mp hp1
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ padicValNat p m := Nat.pow_le_pow_right hp.pos hge1

theorem naturalRadical_sq_le_linearCore_sq_mul_powerfulCore {m : ℕ} (hm : 1 ≤ m) :
    (naturalRadical m) ^ 2 ≤ (linearCore m) ^ 2 * powerfulCore m := by
  unfold naturalRadical linearCore powerfulCore
  have hpart := Finset.prod_filter_mul_prod_filter_not
    m.primeFactors (fun p => padicValNat p m = 1) id
  have h2_set : m.primeFactors.filter (fun p => ¬ padicValNat p m = 1) =
      m.primeFactors.filter (fun p => 2 ≤ padicValNat p m) := by
    ext p
    simp only [Finset.mem_filter]
    refine and_congr_right fun hp_mem => ?_
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have hge1 : 1 ≤ padicValNat p m := by
      have hp1 : p ^ 1 ∣ m := by simpa using Nat.dvd_of_mem_primeFactors hp_mem
      exact (padicValNat_dvd_iff_le (p := p) (a := m) (by omega) (n := 1)).mp hp1
    omega
  have hrad_split : ∏ p ∈ m.primeFactors, p =
      (∏ p ∈ m.primeFactors.filter (fun p => padicValNat p m = 1), p) *
      (∏ p ∈ m.primeFactors.filter (fun p => 2 ≤ padicValNat p m), p) := by
    rw [← h2_set]
    simpa using hpart.symm
  rw [hrad_split, mul_pow]
  refine Nat.mul_le_mul_left _ ?_
  rw [← Finset.prod_pow]
  refine Finset.prod_le_prod fun p hp_f => ?_
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp_f).1
  exact Nat.pow_le_pow_right hp.pos (Finset.mem_filter.mp hp_f).2

theorem naturalRadical_pow_pred_mul_pow_sq_le {a m : ℕ} (ha : 2 ≤ a) (hm : 1 ≤ m) :
    (naturalRadical ((a ^ m - 1) * 1 * a ^ m)) ^ 2 ≤
      a ^ 2 * linearCore (a ^ m - 1) * a ^ m := by
  rw [mul_one]
  set M := a ^ m - 1
  have ham_ge2 : 2 ≤ a ^ m := by
    calc 2 ≤ a ^ 1 := by simp [ha]
      _ ≤ a ^ m := Nat.pow_le_pow_right (by omega) hm
  have hM_pos : 1 ≤ M := by omega
  have hcop : Nat.Coprime M (a ^ m) := by
    have heq : a ^ m = M + 1 := by omega
    rw [heq]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right M)
  have hpf_union : (M * a ^ m).primeFactors = M.primeFactors ∪ (a ^ m).primeFactors :=
    Nat.Coprime.primeFactors_mul hcop
  have hdisj : Disjoint M.primeFactors (a ^ m).primeFactors := hcop.disjoint_primeFactors
  have hpf_pow : (a ^ m).primeFactors = a.primeFactors :=
    Nat.primeFactors_pow a (by omega)
  have hrad_mul : naturalRadical (M * a ^ m) = naturalRadical M * naturalRadical a := by
    unfold naturalRadical
    rw [hpf_union, Finset.prod_union hdisj, hpf_pow]
  have hrad_a : naturalRadical a ≤ a := naturalRadical_le_self (by omega)
  have hrad_M : (naturalRadical M) ^ 2 ≤ (linearCore M) ^ 2 * powerfulCore M :=
    naturalRadical_sq_le_linearCore_sq_mul_powerfulCore hM_pos
  have hcore_eq : linearCore M * powerfulCore M = M := linearCore_mul_powerfulCore_eq hM_pos
  have hM_le : M ≤ a ^ m := by omega
  calc (naturalRadical (M * a ^ m)) ^ 2
      = (naturalRadical M) ^ 2 * (naturalRadical a) ^ 2 := by rw [hrad_mul, mul_pow]
    _ ≤ ((linearCore M) ^ 2 * powerfulCore M) * a ^ 2 :=
        Nat.mul_le_mul hrad_M (Nat.pow_le_pow_left hrad_a 2)
    _ = a ^ 2 * linearCore M * (linearCore M * powerfulCore M) := by ring
    _ = a ^ 2 * linearCore M * M := by rw [hcore_eq]
    _ ≤ a ^ 2 * linearCore M * a ^ m := Nat.mul_le_mul_left _ hM_le

/-- **Pure-Integer Power Lower Bound on `linearCore (a^m - 1)` Across All Precision Levels `n`
of Alpöge's `AbcInequalityRationals`**: assuming `AlpogeRationalAbcStatement`, for every precision
level `n : ℕ`, base `a ≥ 2`, and `m ≥ 1`,
`(a^m)^n ≤ (alpogeTower 3 (12 * n + 90))^(2 * n + 2) * a^(2 * n + 4) * (linearCore (a^m - 1))^(n + 2)`
(giving exponent `n / (n + 2) → 1` as `n → ∞`, and at `n = 1` the cube bound
`a^m ≤ (alpogeTower 3 102)^4 * a^6 * (linearCore (a^m - 1))^3`). -/
theorem alpogeAbc_linearCore_pow_lower_bound (hAbc : AlpogeRationalAbcStatement)
    (n : ℕ) {a m : ℕ} (ha : 2 ≤ a) (hm : 1 ≤ m) :
    (a ^ m) ^ n ≤
      (alpogeTower 3 (12 * n + 90)) ^ (2 * n + 2) * a ^ (2 * n + 4) *
        (linearCore (a ^ m - 1)) ^ (n + 2) := by
  have ham_ge2 : 2 ≤ a ^ m := by
    calc 2 ≤ a ^ 1 := by simp [ha]
      _ ≤ a ^ m := Nat.pow_le_pow_right (by omega) hm
  set M := a ^ m - 1
  set R := naturalRadical (M * 1 * a ^ m)
  set K := alpogeTower 3 (12 * n + 90)
  have h1 : ((a ^ m : ℕ) : ℝ) ≤ (K : ℝ) * (R : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) :=
    hAbc n M 1 (a ^ m) (by omega) (by norm_num) (Nat.coprime_one_right M) (by omega)
  have hpow_real : (((a ^ m : ℕ) : ℝ)) ^ (n + 1) ≤
      ((K : ℝ) * (R : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))) ^ (n + 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h1 (n + 1)
  have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hexp_mul : (1 + 1 / ((n : ℝ) + 1)) * (((n + 1 : ℕ) : ℝ)) = ((n + 2 : ℕ) : ℝ) := by
    push_cast
    rw [add_mul, one_mul, div_mul_cancel₀ 1 hn1_ne]
    ring
  have hrpow_cancel :
      ((R : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))) ^ (n + 1) = ((R ^ (n + 2) : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast ((R : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))) (n + 1),
      ← Real.rpow_mul (Nat.cast_nonneg R), hexp_mul, Real.rpow_natCast]
    push_cast
    rfl
  rw [mul_pow, hrpow_cancel] at hpow_real
  have hpow_nat : (a ^ m) ^ (n + 1) ≤ K ^ (n + 1) * R ^ (n + 2) := by
    exact_mod_cast hpow_real
  have hsq_nat : ((a ^ m) ^ (n + 1)) ^ 2 ≤ (K ^ (n + 1) * R ^ (n + 2)) ^ 2 :=
    Nat.pow_le_pow_left hpow_nat 2
  have hR2_le : R ^ 2 ≤ a ^ 2 * linearCore M * a ^ m :=
    naturalRadical_pow_pred_mul_pow_sq_le ha hm
  have hR_pow_le : (R ^ (n + 2)) ^ 2 ≤ (a ^ 2 * linearCore M * a ^ m) ^ (n + 2) := by
    have hswap : (R ^ (n + 2)) ^ 2 = (R ^ 2) ^ (n + 2) := by
      rw [← pow_mul, mul_comm (n + 2) 2, pow_mul]
    rw [hswap]
    exact Nat.pow_le_pow_left hR2_le (n + 2)
  have hlhs_eq : (a ^ m) ^ n * (a ^ m) ^ (n + 2) = ((a ^ m) ^ (n + 1)) ^ 2 := by
    have hexp_eq : n + (n + 2) = (n + 1) * 2 := by omega
    rw [← pow_add, hexp_eq, pow_mul (a ^ m) (n + 1) 2]
  have hK_eq : (K ^ (n + 1)) ^ 2 = K ^ (2 * n + 2) := by
    have hexp_eq : (n + 1) * 2 = 2 * n + 2 := by omega
    rw [← pow_mul, hexp_eq]
  have ha_eq : (a ^ 2) ^ (n + 2) = a ^ (2 * n + 4) := by
    have hexp_eq : 2 * (n + 2) = 2 * n + 4 := by omega
    rw [← pow_mul, hexp_eq]
  have hchain : (a ^ m) ^ n * (a ^ m) ^ (n + 2) ≤
      (K ^ (2 * n + 2) * a ^ (2 * n + 4) * (linearCore M) ^ (n + 2)) * (a ^ m) ^ (n + 2) := by
    calc (a ^ m) ^ n * (a ^ m) ^ (n + 2)
        = ((a ^ m) ^ (n + 1)) ^ 2 := hlhs_eq
      _ ≤ (K ^ (n + 1) * R ^ (n + 2)) ^ 2 := hsq_nat
      _ = K ^ (2 * n + 2) * (R ^ (n + 2)) ^ 2 := by rw [mul_pow, hK_eq]
      _ ≤ K ^ (2 * n + 2) * (a ^ 2 * linearCore M * a ^ m) ^ (n + 2) :=
          Nat.mul_le_mul_left _ hR_pow_le
      _ = (K ^ (2 * n + 2) * a ^ (2 * n + 4) * (linearCore M) ^ (n + 2)) * (a ^ m) ^ (n + 2) := by
          rw [mul_pow, mul_pow, ha_eq]
          ring
  exact Nat.le_of_mul_le_mul_right hchain (pow_pos (by omega : 0 < a ^ m) (n + 2))

/-- **Injective Prime-Exponent Non-Wieferich Family from Alpöge's `AbcInequalityRationals`**:
assuming `AlpogeRationalAbcStatement`, for every precision level `n ≥ 1`, base `a ≥ 2`, and prime
`q > alpogeWieferichThreshold n`, there exists an odd non-Wieferich prime `p` in base `a` such that
`p ∣ linearCore (a^q - 1)`, `p < a^q`, `q ∣ (p - 1)`, and `orderOf (a mod p) = q`. -/
theorem alpogeAbc_injective_nonWieferich_prime_at_prime_exp
    (hAbc : AlpogeRationalAbcStatement) {n a q : ℕ} (hn : 1 ≤ n) (ha : 2 ≤ a) (hq : Nat.Prime q)
    (hq_gt : alpogeWieferichThreshold n < q) :
    ∃ p : ℕ, IsNonWieferichPrime a p ∧ p ∣ linearCore (a ^ q - 1) ∧
      p < a ^ q ∧ q ∣ p - 1 ∧
      ∀ hcop : Nat.Coprime a p, orderOf (ZMod.unitOfCoprime a hcop) = q := by
  have hpow := alpogeAbc_linearCore_pow_lower_bound hAbc n ha hq.one_le
  rw [alpogeTower_succ 2 (12 * n + 90)] at hpow
  unfold alpogeWieferichThreshold at hq_gt
  set T2 := alpogeTower 2 (12 * n + 90)
  set U := linearCore (a ^ q - 1)
  have hK_pow : (2 ^ T2) ^ (2 * n + 2) ≤ a ^ ((2 * n + 2) * T2) := by
    rw [← pow_mul, mul_comm T2 (2 * n + 2)]
    exact Nat.pow_le_pow_left ha _
  have h2a_lt : 2 * (a - 1) < a ^ 2 := by
    have hge : 2 * a ≤ a * a := Nat.mul_le_mul_right a ha
    rw [sq]
    omega
  have h2a_pow_lt : (2 * (a - 1)) ^ (n + 2) < a ^ (2 * n + 4) := by
    calc (2 * (a - 1)) ^ (n + 2)
        < (a ^ 2) ^ (n + 2) := Nat.pow_lt_pow_left h2a_lt (by omega)
      _ = a ^ (2 * n + 4) := by
          have hexp_eq : 2 * (n + 2) = 2 * n + 4 := by omega
          rw [← pow_mul, hexp_eq]
  have hrhs_lt :
      (2 ^ T2) ^ (2 * n + 2) * a ^ (2 * n + 4) * (2 * (a - 1)) ^ (n + 2) < (a ^ q) ^ n := by
    have hpos_lhs : 0 < (2 ^ T2) ^ (2 * n + 2) * a ^ (2 * n + 4) :=
      Nat.mul_pos (pow_pos (pow_pos (by norm_num) _) _) (pow_pos (by omega) _)
    calc (2 ^ T2) ^ (2 * n + 2) * a ^ (2 * n + 4) * (2 * (a - 1)) ^ (n + 2)
        < (2 ^ T2) ^ (2 * n + 2) * a ^ (2 * n + 4) * a ^ (2 * n + 4) :=
          Nat.mul_lt_mul_of_pos_left h2a_pow_lt hpos_lhs
      _ ≤ a ^ ((2 * n + 2) * T2) * a ^ (2 * n + 4) * a ^ (2 * n + 4) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK_pow)
      _ = a ^ ((2 * n + 2) * T2 + 4 * n + 8) := by
          have hexp_eq : (2 * n + 2) * T2 + (2 * n + 4) + (2 * n + 4) =
              (2 * n + 2) * T2 + 4 * n + 8 := by omega
          rw [← pow_add, ← pow_add, hexp_eq]
      _ < a ^ q := Nat.pow_lt_pow_right (by omega) hq_gt
      _ ≤ a ^ (q * n) := Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right q hn)
      _ = (a ^ q) ^ n := pow_mul a q n
  have hU_pow_gt : (2 * (a - 1)) ^ (n + 2) < U ^ (n + 2) := by
    by_contra hle
    push Not at hle
    have hle_mul : (2 ^ T2) ^ (2 * n + 2) * a ^ (2 * n + 4) * U ^ (n + 2) ≤
        (2 ^ T2) ^ (2 * n + 2) * a ^ (2 * n + 4) * (2 * (a - 1)) ^ (n + 2) :=
      Nat.mul_le_mul_left _ hle
    omega
  have hU_gt : 2 * (a - 1) < U := by
    by_contra hle
    push Not at hle
    have hle_pow : U ^ (n + 2) ≤ (2 * (a - 1)) ^ (n + 2) := Nat.pow_le_pow_left hle (n + 2)
    omega
  have hexists_p : ∃ p ∈ U.primeFactors, ¬ p ∣ 2 * (a - 1) := by
    by_contra hall
    push Not at hall
    have hsub : U.primeFactors ⊆ (2 * (a - 1)).primeFactors := by
      intro p hp_mem
      rw [Nat.mem_primeFactors]
      exact ⟨Nat.prime_of_mem_primeFactors hp_mem, hall p hp_mem, by omega⟩
    have hU_eq_rad : U = naturalRadical U := by
      unfold naturalRadical
      have hsq : Squarefree U := squarefree_linearCore (a ^ q - 1)
      have hU_pos : 1 ≤ U := linearCore_pos (a ^ q - 1)
      conv_lhs => rw [← prod_primeFactors_pow_padicValNat hU_pos]
      refine Finset.prod_congr rfl fun p hp_mem => ?_
      have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
      have : Fact (Nat.Prime p) := ⟨hp⟩
      have hge1 : 1 ≤ padicValNat p U := by
        have hp1 : p ^ 1 ∣ U := by simpa using Nat.dvd_of_mem_primeFactors hp_mem
        exact (padicValNat_dvd_iff_le (p := p) (a := U) (by omega) (n := 1)).mp hp1
      have hnot2 : ¬ 2 ≤ padicValNat p U := by
        intro h2
        have hp2 : p * p ∣ U := by
          simpa [sq] using (padicValNat_dvd_iff_le (p := p) (a := U) (by omega) (n := 2)).mpr h2
        exact hp.not_isUnit (hsq p hp2)
      have heq1 : padicValNat p U = 1 := by omega
      rw [heq1, pow_one]
    have hrad_le : naturalRadical U ≤ naturalRadical (2 * (a - 1)) := by
      unfold naturalRadical
      have hpos_rad : 0 < ∏ p ∈ (2 * (a - 1)).primeFactors, p :=
        Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
      refine Nat.le_of_dvd hpos_rad ?_
      apply Finset.prod_dvd_prod_of_subset
      exact hsub
    have hle_2a : U ≤ 2 * (a - 1) := by
      rw [hU_eq_rad]
      exact le_trans hrad_le (naturalRadical_le_self (by omega))
    omega
  obtain ⟨p, hp_mem, hnot_dvd_2a⟩ := hexists_p
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have hpU : p ∣ U := Nat.dvd_of_mem_primeFactors hp_mem
  have hp_ne2 : p ≠ 2 := by
    intro h2
    subst h2
    exact hnot_dvd_2a (dvd_mul_right 2 (a - 1))
  have hodd_p : Odd p := hp.odd_of_ne_two hp_ne2
  have hnot_pa1 : ¬ p ∣ a - 1 := fun h => hnot_dvd_2a (dvd_mul_of_dvd_right h 2)
  have hnwp : IsNonWieferichPrime a p :=
    isNonWieferichPrime_of_dvd_linearCore ha hq.one_le hp hodd_p hpU
  have haq_pos : 1 ≤ a ^ q - 1 := by
    have h2 : 2 ≤ a ^ q := by
      calc 2 ≤ a ^ 1 := by simp [ha]
        _ ≤ a ^ q := Nat.pow_le_pow_right (by omega) hq.one_le
    omega
  have hp_aq : p ∣ a ^ q - 1 := by
    have hU_dvd : U ∣ a ^ q - 1 :=
      ⟨powerfulCore (a ^ q - 1), (linearCore_mul_powerfulCore_eq haq_pos).symm⟩
    exact dvd_trans hpU hU_dvd
  have hp_lt_aq : p < a ^ q := by
    have hle : p ≤ a ^ q - 1 := Nat.le_of_dvd haq_pos hp_aq
    omega
  have hord_all : ∀ hcop : Nat.Coprime a p, orderOf (ZMod.unitOfCoprime a hcop) = q := by
    intro hcop
    have : Fact (Nat.Prime p) := ⟨hp⟩
    let u : (ZMod p)ˣ := ZMod.unitOfCoprime a hcop
    have hu_q : u ^ q = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
      have hle : 1 ≤ a ^ q := Nat.one_le_pow _ _ (by omega)
      have h0 : ((a ^ q - 1 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hp_aq
      rwa [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
    have hd_q : orderOf u ∣ q := orderOf_dvd_of_pow_eq_one hu_q
    rcases hq.eq_one_or_self_of_dvd (orderOf u) hd_q with h1 | hself
    · have hu1 : u = 1 := by
        calc u = u ^ 1 := (pow_one u).symm
          _ = u ^ orderOf u := by rw [h1]
          _ = 1 := pow_orderOf_eq_one u
      have ha1 : (a : ZMod p) = 1 := by
        rw [← ZMod.coe_unitOfCoprime a hcop]
        exact congrArg Units.val hu1
      have hp_div : p ∣ a - 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega : 1 ≤ a), ha1, Nat.cast_one,
          sub_self]
      exact False.elim (hnot_pa1 hp_div)
    · exact hself
  have hq_dvd_p1 : q ∣ p - 1 := by
    have : Fact (Nat.Prime p) := ⟨hp⟩
    let u : (ZMod p)ˣ := ZMod.unitOfCoprime a hnwp.2.2.1
    rw [← hord_all hnwp.2.2.1]
    have hu_p1 : u ^ (p - 1) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
      have ha0 : (a : ZMod p) ≠ 0 := by
        rw [← ZMod.coe_unitOfCoprime a hnwp.2.2.1]
        exact Units.ne_zero u
      exact ZMod.pow_card_sub_one_eq_one ha0
    exact orderOf_dvd_of_pow_eq_one hu_p1
  exact ⟨p, hnwp, hpU, hp_lt_aq, hq_dvd_p1, hord_all⟩

noncomputable instance instDecidablePredIsNonWieferichPrime (a : ℕ) :
    DecidablePred (IsNonWieferichPrime a) :=
  Classical.decPred _

/-- **Explicit Effective Counting Lower Bound on Non-Wieferich Primes Below `a^Q`**:
under `AlpogeRationalAbcStatement`, for every precision level `n ≥ 1`, base `a ≥ 2`, and `Q : ℕ`,
the number of odd non-Wieferich primes `p ≤ a^Q` in base `a` is at least the number of primes `q`
in `(alpogeWieferichThreshold n, Q]`. -/
theorem alpogeAbc_effective_nonWieferich_prime_count (hAbc : AlpogeRationalAbcStatement)
    {n a : ℕ} (hn : 1 ≤ n) (ha : 2 ≤ a) (Q : ℕ) :
    ((Finset.Ioc (alpogeWieferichThreshold n) Q).filter Nat.Prime).card ≤
      ((Finset.range (a ^ Q + 1)).filter (IsNonWieferichPrime a)).card := by
  set Pset := (Finset.Ioc (alpogeWieferichThreshold n) Q).filter Nat.Prime
  set Wset := (Finset.range (a ^ Q + 1)).filter (IsNonWieferichPrime a)
  have hex : ∀ q ∈ Pset, ∃ p ∈ Wset, ∀ hcop : Nat.Coprime a p,
      orderOf (ZMod.unitOfCoprime a hcop) = q := by
    intro q hqP
    obtain ⟨hq_ioc, hq_prime⟩ := Finset.mem_filter.mp hqP
    obtain ⟨hq_gt, hq_le⟩ := Finset.mem_Ioc.mp hq_ioc
    obtain ⟨p, hnwp, _, hp_lt, _, hord⟩ :=
      alpogeAbc_injective_nonWieferich_prime_at_prime_exp hAbc hn ha hq_prime hq_gt
    have hp_le_Q : p < a ^ Q + 1 := by
      have haq_le : a ^ q ≤ a ^ Q := Nat.pow_le_pow_right (by omega) hq_le
      omega
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_le_Q, hnwp⟩, hord⟩
  have hex2 : ∀ q : ℕ, ∃ p : ℕ,
      (q ∈ Pset → p ∈ Wset ∧ ∀ hcop : Nat.Coprime a p,
        orderOf (ZMod.unitOfCoprime a hcop) = q) := by
    intro q
    by_cases hq : q ∈ Pset
    · obtain ⟨p, hpW, hord⟩ := hex q hq
      exact ⟨p, fun _ => ⟨hpW, hord⟩⟩
    · exact ⟨0, fun h => False.elim (hq h)⟩
  let f : ℕ → ℕ := fun q => Classical.choose (hex2 q)
  refine Finset.card_le_card_of_injOn f (fun q hq => ?_) (fun q₁ hq₁ q₂ hq₂ hfeq => ?_)
  · exact Finset.mem_coe.mpr ((Classical.choose_spec (hex2 q) (Finset.mem_coe.mp hq)).1)
  · have h₁ := Classical.choose_spec (hex2 q₁) (Finset.mem_coe.mp hq₁)
    have h₂ := Classical.choose_spec (hex2 q₂) (Finset.mem_coe.mp hq₂)
    have heq_ord : ∀ (hc1 : Nat.Coprime a (f q₁)) (hc2 : Nat.Coprime a (f q₂)),
        orderOf (ZMod.unitOfCoprime a hc1) = orderOf (ZMod.unitOfCoprime a hc2) := by
      rw [hfeq]
      intro _ _
      rfl
    have hcop₁ : Nat.Coprime a (f q₁) := (Finset.mem_filter.mp h₁.1).2.2.2.1
    have hcop₂ : Nat.Coprime a (f q₂) := hfeq ▸ hcop₁
    have hord₁ : orderOf (ZMod.unitOfCoprime a hcop₁) = q₁ := h₁.2 hcop₁
    have hord₂ : orderOf (ZMod.unitOfCoprime a hcop₂) = q₂ := h₂.2 hcop₂
    have hsame := heq_ord hcop₁ hcop₂
    omega

/-! ## Eisenstein Fermat-Quotient Derivation, Big-Witt Fermat Defect, and CRT Sieve Barrier -/

/-- The natural-number Fermat quotient `q_p(a) = (a^(p - 1) - 1) / p`. -/
def fermatQuotient (p a : ℕ) : ℕ :=
  (a ^ (p - 1) - 1) / p

/-- **Exact Non-Truncated Eisenstein Fermat-Quotient Product Identity**:
for every prime `p` and `a, b ≥ 1` coprime to `p`,
`fermatQuotient p (a * b) = fermatQuotient p a + fermatQuotient p b + p * fermatQuotient p a * fermatQuotient p b`,
and hence `fermatQuotient p (a * b) ≡ fermatQuotient p a + fermatQuotient p b (mod p)`. -/
theorem fermatQuotient_mul_identity {p a b : ℕ} (hp : Nat.Prime p)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcopa : Nat.Coprime a p) (hcopb : Nat.Coprime b p) :
    fermatQuotient p (a * b) =
      fermatQuotient p a + fermatQuotient p b +
        p * (fermatQuotient p a * fermatQuotient p b) ∧
    fermatQuotient p (a * b) % p = (fermatQuotient p a + fermatQuotient p b) % p := by
  have hdvd_a : p ∣ a ^ (p - 1) - 1 := prime_dvd_pow_pred_sub_one hp ha hcopa
  have hdvd_b : p ∣ b ^ (p - 1) - 1 := prime_dvd_pow_pred_sub_one hp hb hcopb
  set qa := fermatQuotient p a
  set qb := fermatQuotient p b
  have ha_eq : a ^ (p - 1) = 1 + p * qa := by
    have hdiv : p * qa = a ^ (p - 1) - 1 := Nat.mul_div_cancel' hdvd_a
    have hge : 1 ≤ a ^ (p - 1) := Nat.one_le_pow _ _ ha
    omega
  have hb_eq : b ^ (p - 1) = 1 + p * qb := by
    have hdiv : p * qb = b ^ (p - 1) - 1 := Nat.mul_div_cancel' hdvd_b
    have hge : 1 ≤ b ^ (p - 1) := Nat.one_le_pow _ _ hb
    omega
  have hab_eq : (a * b) ^ (p - 1) - 1 = p * (qa + qb + p * (qa * qb)) := by
    rw [mul_pow, ha_eq, hb_eq]
    have hexpand : (1 + p * qa) * (1 + p * qb) = 1 + p * (qa + qb + p * (qa * qb)) := by ring
    rw [hexpand]
    omega
  have hmain : fermatQuotient p (a * b) = qa + qb + p * (qa * qb) := by
    unfold fermatQuotient
    rw [hab_eq, Nat.mul_div_right _ hp.pos]
  refine ⟨hmain, ?_⟩
  rw [hmain, Nat.add_mul_mod_self_left]

/-- The integral **Big-Witt Fermat-defect polynomial** `L_p(x) = ((1 + x)^p - 1 - x^p) / p`
(`2612.00921v1`). -/
def wittFermatDefect (p : ℕ) (x : ℤ) : ℤ :=
  ((1 + x) ^ p - 1 - x ^ p) / (p : ℤ)

theorem prime_dvd_binomial_defect_int {p : ℕ} (hp : Nat.Prime p) (x : ℤ) :
    (p : ℤ) ∣ ((1 + x) ^ p - 1 - x ^ p) := by
  have hge2 : 2 ≤ p := hp.two_le
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
  have hexp : (1 + x) ^ (m + 2) =
      1 + x ^ (m + 2) + ∑ j ∈ Finset.range (m + 1), ((m + 2).choose (j + 1) : ℤ) * x ^ (j + 1) := by
    rw [add_comm 1 x, add_pow]
    have hsimp : ∀ k ∈ Finset.range (m + 3),
        x ^ k * (1 : ℤ) ^ (m + 2 - k) * ((m + 2).choose k : ℤ) =
          ((m + 2).choose k : ℤ) * x ^ k := by
      intro k _
      simp [mul_comm]
    rw [Finset.sum_congr rfl hsimp, Finset.sum_range_succ, Finset.sum_range_succ']
    simp [Nat.choose_self]
    ring
  have hsub : (1 + x) ^ (m + 2) - 1 - x ^ (m + 2) =
      ∑ j ∈ Finset.range (m + 1), ((m + 2).choose (j + 1) : ℤ) * x ^ (j + 1) := by
    rw [hexp]
    ring
  rw [hsub]
  refine Finset.dvd_sum fun j hj => ?_
  have hj_lt : j < m + 1 := Finset.mem_range.mp hj
  have hch : (m + 2) ∣ (m + 2).choose (j + 1) := Nat.Prime.dvd_choose_self hp (by omega) (by omega)
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hch) _

/-- **Witt Fermat-Defect Symmetry and Base-`2` Wieferich Criterion (`2612.00921v1`)**:
for every odd prime `p`, `wittFermatDefect p (-1 - x) = wittFermatDefect p x`, and
`(p : ℤ) ∣ wittFermatDefect p 1 ↔ IsWieferichPrime 2 p`. -/
theorem wittFermatDefect_symmetry_and_wieferich_iff {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p) :
    (∀ x : ℤ, wittFermatDefect p (-1 - x) = wittFermatDefect p x) ∧
    ((p : ℤ) ∣ wittFermatDefect p 1 ↔ IsWieferichPrime 2 p) := by
  have hp3 : 3 ≤ p := prime_ge_three_of_odd hp hodd
  have hp_int_ne : (p : ℤ) ≠ 0 := by positivity
  constructor
  · intro x
    have h1 := Int.ediv_mul_cancel (prime_dvd_binomial_defect_int hp (-1 - x))
    have h2 := Int.ediv_mul_cancel (prime_dvd_binomial_defect_int hp x)
    have hnum : (1 + (-1 - x)) ^ p - 1 - (-1 - x) ^ p = (1 + x) ^ p - 1 - x ^ p := by
      have hx1 : 1 + (-1 - x) = -x := by ring
      have hx2 : -1 - x = -(1 + x) := by ring
      rw [hx1, hx2, Odd.neg_pow hodd, Odd.neg_pow hodd]
      ring
    apply mul_right_cancel₀ hp_int_ne
    unfold wittFermatDefect
    rw [h1, h2, hnum]
  · have hmul := Int.ediv_mul_cancel (prime_dvd_binomial_defect_int hp 1)
    have hnum1 : ((1 + (1 : ℤ)) ^ p - 1 - (1 : ℤ) ^ p) = 2 * ((2 ^ (p - 1) - 1 : ℕ) : ℤ) := by
      have hge1 : 1 ≤ (2 : ℕ) ^ (p - 1) := Nat.one_le_pow _ _ (by norm_num)
      rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one]
      have hp_eq : p = (p - 1) + 1 := by omega
      conv_lhs => rw [show (1 : ℤ) + 1 = 2 by norm_num, hp_eq, pow_succ']
      ring
    have hdvd_sq : (p : ℤ) ∣ wittFermatDefect p 1 ↔ (p ^ 2 : ℕ) ∣ 2 ^ (p - 1) - 1 := by
      constructor
      · rintro ⟨k, hk⟩
        have heq : 2 * ((2 ^ (p - 1) - 1 : ℕ) : ℤ) = ((p ^ 2 : ℕ) : ℤ) * k := by
          rw [← hnum1, ← hmul]
          unfold wittFermatDefect at hk
          rw [hk]
          push_cast
          ring
        have hdvd_2 : (p ^ 2 : ℕ) ∣ 2 * (2 ^ (p - 1) - 1) := by
          rw [← Int.natCast_dvd_natCast]
          exact ⟨k, by simpa using heq⟩
        have hcop_p2 : Nat.Coprime (p ^ 2) 2 :=
          ((Nat.coprime_primes hp Nat.prime_two).mpr (by omega)).pow_left 2
        exact hcop_p2.dvd_of_dvd_mul_left hdvd_2
      · rintro ⟨k, hk⟩
        have heq : wittFermatDefect p 1 * (p : ℤ) = ((2 * k : ℕ) : ℤ) * (p : ℤ) * (p : ℤ) := by
          unfold wittFermatDefect
          rw [hmul, hnum1, hk]
          push_cast
          ring
        have hcancel : wittFermatDefect p 1 = ((2 * k : ℕ) : ℤ) * (p : ℤ) :=
          mul_right_cancel₀ hp_int_ne (by simpa [mul_assoc] using heq)
        exact ⟨((2 * k : ℕ) : ℤ), by rw [hcancel, mul_comm]⟩
    rw [hdvd_sq]
    have hcop2 : Nat.Coprime 2 p :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hodd with ⟨k, hk⟩; omega)
    exact ⟨fun h => ⟨hp, hodd, hcop2, h⟩, fun h => h.2.2.2⟩

private lemma dvd_sub_one_iff_mod_eq_one {M X : ℕ} (hM : 2 ≤ M) (hX : 1 ≤ X) :
    M ∣ X - 1 ↔ X % M = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    have hX_eq : X = M * k + 1 := by omega
    rw [hX_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < M)]
  · intro hmod
    have hdiv := Nat.div_add_mod X M
    rw [hmod] at hdiv
    exact ⟨X / M, by omega⟩

/-- **CRT Finite-Modulus Base-Sieve Barrier**: for every base `a ≥ 2`, bound `B`, and disjoint
finite sets `S, T` of odd primes, there exists `a' > B` preserving Wieferich/non-Wieferich status
at every prime in `S` coprime to `a` while making **every** prime in `T` simultaneously Wieferich
in base `a'`. Thus no local congruence sieve on the base `a` over finitely many moduli can obstruct
arbitrarily large sets of primes from becoming Wieferich. -/
theorem crt_local_base_sieve_indistinguishability {a : ℕ} (ha : 2 ≤ a) (B : ℕ)
    {S T : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p ∧ Odd p)
    (hT : ∀ q ∈ T, Nat.Prime q ∧ Odd q) (hdisj : Disjoint S T) :
    ∃ a' : ℕ, B < a' ∧ 2 ≤ a' ∧
      (∀ p ∈ S, Nat.Coprime a p → (IsWieferichPrime a' p ↔ IsWieferichPrime a p)) ∧
      (∀ q ∈ T, IsWieferichPrime a' q) := by
  set M_S := ∏ p ∈ S, p ^ 2
  set M_T := ∏ q ∈ T, q ^ 2
  have hMS_pos : 1 ≤ M_S := Finset.prod_pos fun p hp => pow_pos (hS p hp).1.pos 2
  have hMT_pos : 1 ≤ M_T := Finset.prod_pos fun q hq => pow_pos (hT q hq).1.pos 2
  have hcop_ST : Nat.Coprime M_S M_T := by
    refine Nat.Coprime.prod_left fun p hpS => Nat.Coprime.prod_right fun q hqT => ?_
    have hne : p ≠ q := fun h => Finset.disjoint_left.mp hdisj hpS (h ▸ hqT)
    exact ((Nat.coprime_primes (hS p hpS).1 (hT q hqT).1).mpr hne).pow 2 2
  let cr := Nat.chineseRemainder hcop_ST a 1
  set a' := cr.val + (B + 2) * (M_S * M_T)
  have hprod_pos : 1 ≤ M_S * M_T := Nat.mul_pos hMS_pos hMT_pos
  have hmul_ge : B + 2 ≤ (B + 2) * (M_S * M_T) := Nat.le_mul_of_pos_right (B + 2) hprod_pos
  have ha'_gt : B < a' := by dsimp [a']; omega
  have ha'_ge2 : 2 ≤ a' := by dsimp [a']; omega
  have ha'_mod_S : a' ≡ a [MOD M_S] := by
    have hstep : a' % M_S = cr.val % M_S := by
      dsimp [a']
      have hmul : (B + 2) * (M_S * M_T) = M_S * ((B + 2) * M_T) := by ring
      rw [hmul, Nat.add_mul_mod_self_left]
    exact Eq.trans hstep cr.prop.1
  have ha'_mod_T : a' ≡ 1 [MOD M_T] := by
    have hstep : a' % M_T = cr.val % M_T := by
      dsimp [a']
      have hmul : (B + 2) * (M_S * M_T) = M_T * ((B + 2) * M_S) := by ring
      rw [hmul, Nat.add_mul_mod_self_left]
    exact Eq.trans hstep cr.prop.2
  refine ⟨a', ha'_gt, ha'_ge2, ?_, ?_⟩
  · intro p hpS hcop_ap
    obtain ⟨hp, hodd_p⟩ := hS p hpS
    have hp3 : 3 ≤ p := prime_ge_three_of_odd hp hodd_p
    have hp2_ge : 2 ≤ p ^ 2 := by nlinarith
    have hp2_dvd_MS : p ^ 2 ∣ M_S := Finset.dvd_prod_of_mem _ hpS
    have hmod_p2 : a' ≡ a [MOD p ^ 2] := ha'_mod_S.of_dvd hp2_dvd_MS
    have hmod_p : a' ≡ a [MOD p] :=
      hmod_p2.of_dvd (dvd_pow_self p (by norm_num))
    have hcop_a'p : Nat.Coprime a' p := by
      refine Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr ?_)
      rw [Nat.dvd_iff_mod_eq_zero, hmod_p]
      rw [← Nat.dvd_iff_mod_eq_zero]
      exact hp.coprime_iff_not_dvd.mp hcop_ap.symm
    have hpow_mod : a' ^ (p - 1) ≡ a ^ (p - 1) [MOD p ^ 2] := hmod_p2.pow (p - 1)
    unfold IsWieferichPrime
    rw [dvd_sub_one_iff_mod_eq_one hp2_ge (Nat.one_le_pow _ _ (by omega)),
      dvd_sub_one_iff_mod_eq_one hp2_ge (Nat.one_le_pow _ _ (by omega)), hpow_mod]
    exact ⟨fun h => ⟨hp, hodd_p, hcop_ap, h.2.2.2⟩,
      fun h => ⟨hp, hodd_p, hcop_a'p, h.2.2.2⟩⟩
  · intro q hqT
    obtain ⟨hq, hodd_q⟩ := hT q hqT
    have hq3 : 3 ≤ q := prime_ge_three_of_odd hq hodd_q
    have hq2_ge : 2 ≤ q ^ 2 := by nlinarith
    have hq2_dvd_MT : q ^ 2 ∣ M_T := Finset.dvd_prod_of_mem _ hqT
    have hmod_q2 : a' ≡ 1 [MOD q ^ 2] := ha'_mod_T.of_dvd hq2_dvd_MT
    have hmod_q : a' ≡ 1 [MOD q] := hmod_q2.of_dvd (dvd_pow_self q (by norm_num))
    have hcop_a'q : Nat.Coprime a' q := by
      refine Nat.coprime_comm.mp (hq.coprime_iff_not_dvd.mpr ?_)
      rw [Nat.dvd_iff_mod_eq_zero, hmod_q, Nat.mod_eq_of_lt (by omega : 1 < q)]
      omega
    have hpow_mod : a' ^ (q - 1) ≡ 1 ^ (q - 1) [MOD q ^ 2] := hmod_q2.pow (q - 1)
    refine ⟨hq, hodd_q, hcop_a'q, ?_⟩
    rw [dvd_sub_one_iff_mod_eq_one hq2_ge (Nat.one_le_pow _ _ (by omega)),
      show (a' ^ (q - 1)) % (q ^ 2) = (1 ^ (q - 1)) % (q ^ 2) from hpow_mod]
    simp [Nat.mod_eq_of_lt (by omega : 1 < q ^ 2)]

end TruthMines.WieferichNumbersAndAbcBounds
