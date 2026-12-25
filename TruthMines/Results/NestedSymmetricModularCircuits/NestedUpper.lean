module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import TruthMines.Results.NestedSymmetricModularCircuits.Defs
public import TruthMines.Results.NestedSymmetricModularCircuits.BinomialPeriod

/-!
# Depth-`2h` Nested Block-Symmetric `MOD_m`-Circuit Upper Bounds

Self-contained construction of subexponential-size depth-`2h` `TreeAut ks`-symmetric
`MOD_m`-circuits (satisfying Pago's source-fidelity condition `ModCircuit.HasNoConstantSources`,
so every source node of the DAG is a variable input gate) computing `boolAnd` and `boolOr`
whenever `m` has `r = m.primeFactors.card ≥ 2` distinct prime divisors (formalizing
Theorem 5.1 / Theorem 5.5 of Pago, *ICALP 2026*, via explicit closed-form `ℤ[p, q]`-expressions
of Idziak, Kawałek, and Krzaczkowski, *LICS 2022*):

* Internal depth-2 `Sym_k`-symmetric `MOD_m`-gadgets `baseSymCircuit` without constant source
  gates computing `boolAnd` and `boolOr` on `Fin k` in size `≤ (2 * m * k + 2) ^ ((m + 2) * B + 5)`
  whenever `k < B ^ m.primeFactors.card`.
* `depth_two_h_nested_symmetric_mod_upper` & `depth_two_h_nested_symmetric_mod_or_upper`:
  recursive block composition along `ks` (`ks ≠ []`) yields `TreeAut ks`-symmetric circuits
  `ModCircuit (TreeLeaf ks) m` of depth `≤ 2 * ks.length` without constant source gates
  computing `boolAnd` and `boolOr`, each of total size
  `≤ ks.length * ks.prod * (2 * m * K + 2) ^ ((m + 2) * B + 5)`.
-/

@[expose] public section

namespace TruthMines.Results.NestedSymmetricModularCircuits

/-! ### Block 1: Alternating binomial divisibility indicator modulo prime powers -/

private theorem binomialModPeriod_prime_pow_sub_one {q ν : ℕ} (hq : q.Prime) (hν : 1 ≤ ν) :
    binomialModPeriod q (q ^ ν - 1) = q ^ ν := by
  unfold binomialModPeriod
  rw [hq.primeFactors, Finset.prod_singleton]
  have hpow_ge2 : 2 ≤ q ^ ν := by
    calc
      2 ≤ q ^ 1 := by simpa using hq.two_le
      _ ≤ q ^ ν := Nat.pow_le_pow_right hq.pos hν
  have hmax : max 1 (q ^ ν - 1) = q ^ ν - 1 := max_eq_right (by omega)
  rw [hmax]
  have hlog : Nat.log q (q ^ ν - 1) = ν - 1 := by
    apply le_antisymm
    · apply Nat.lt_succ_iff.mp
      have hsucc : (ν - 1).succ = ν := by omega
      rw [hsucc]
      exact (Nat.log_lt_iff_lt_pow hq.one_lt (by omega)).mpr (by omega)
    · apply Nat.le_log_of_pow_le hq.one_lt
      have hle : q ^ (ν - 1) < q ^ ν := Nat.pow_lt_pow_right hq.one_lt (by omega)
      omega
  rw [hlog, ← pow_succ']
  congr 1
  omega

private theorem choose_prime_pow_sub_one_mod {q ν : ℕ} (hq : q.Prime) (hν : 1 ≤ ν) (w : ℕ) :
    (w.choose (q ^ ν - 1) : ZMod q) = if q ^ ν ∣ (w + 1) then 1 else 0 := by
  have hper : ∀ a : ℕ, ((a + q ^ ν).choose (q ^ ν - 1) : ZMod q) = (a.choose (q ^ ν - 1) : ZMod q) := by
    intro a
    have h := choose_add_binomialModPeriod hq.pos (le_refl (q ^ ν - 1)) a
    rwa [binomialModPeriod_prime_pow_sub_one hq hν] at h
  have hmod : ∀ t r : ℕ, ((r + q ^ ν * t).choose (q ^ ν - 1) : ZMod q) =
      (r.choose (q ^ ν - 1) : ZMod q) := by
    intro t r
    induction t with
    | zero => simp
    | succ t ih =>
      have : r + q ^ ν * (t + 1) = (r + q ^ ν * t) + q ^ ν := by ring
      rw [this, hper, ih]
  have hw_eq : w = w % (q ^ ν) + (q ^ ν) * (w / (q ^ ν)) := (Nat.mod_add_div w (q ^ ν)).symm
  conv_lhs => rw [hw_eq]
  rw [hmod (w / (q ^ ν)) (w % (q ^ ν))]
  have hpow_pos : 0 < q ^ ν := Nat.pow_pos hq.pos
  have hrem_lt : w % (q ^ ν) < q ^ ν := Nat.mod_lt w hpow_pos
  have hdvd_iff : (q ^ ν ∣ (w + 1)) ↔ w % (q ^ ν) = q ^ ν - 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro h0
      by_contra hne
      have hlt : w % (q ^ ν) + 1 < q ^ ν := by omega
      have hmod1 : (w + 1) % (q ^ ν) = w % (q ^ ν) + 1 := by
        have h1 : w + 1 = (w % (q ^ ν) + 1) + q ^ ν * (w / (q ^ ν)) := by linarith [hw_eq]
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      rw [h0] at hmod1
      exact Nat.succ_ne_zero _ hmod1.symm
    · intro heq
      conv_lhs => rw [hw_eq]
      have : w % (q ^ ν) + q ^ ν * (w / (q ^ ν)) + 1 = q ^ ν * (w / (q ^ ν) + 1) := by
        rw [heq]
        have h1 : q ^ ν - 1 + 1 = q ^ ν := by omega
        linarith
      rw [this, Nat.mul_mod_right]
  by_cases hr : w % (q ^ ν) = q ^ ν - 1
  · have hdvd : q ^ ν ∣ (w + 1) := hdvd_iff.mpr hr
    simp [hr, hdvd]
  · have hndvd : ¬ (q ^ ν ∣ (w + 1)) := fun h => hr (hdvd_iff.mp h)
    have hlt : w % (q ^ ν) < q ^ ν - 1 := by omega
    simp [Nat.choose_eq_zero_of_lt hlt, hndvd]

private theorem neg_one_pow_prime_pow_sub_one {q ν : ℕ} (hq : q.Prime) :
    (-1 : ZMod q) ^ (q ^ ν - 1) = 1 := by
  rcases hq.eq_two_or_odd with rfl | hodd
  · have hneg : (-1 : ZMod 2) = 1 := by decide
    rw [hneg, one_pow]
  · have hpow_odd : (q ^ ν) % 2 = 1 := by
      induction ν with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Nat.mul_mod, ih, hodd]
    have hpow_pos : 1 ≤ q ^ ν := Nat.one_le_pow ν q hq.pos
    have hdiv : q ^ ν - 1 = 2 * ((q ^ ν - 1) / 2) := by omega
    rw [hdiv, pow_mul]
    simp

private theorem alt_sum_choose_succ (R : Type*) [CommRing R] (n w : ℕ) :
    (∑ j ∈ Finset.range n, (-1 : R) ^ j * ((w + 1).choose (j + 1) : R)) =
      if n = 0 then 0 else 1 - (-1 : R) ^ n * (w.choose n : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases n with _ | n
    · simp [Nat.choose_one_right]
      ring
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hpas : (w + 1).choose (n + 1 + 1) = w.choose (n + 1) + w.choose (n + 1 + 1) :=
        Nat.choose_succ_succ w (n + 1)
      rw [hpas, Nat.cast_add, pow_succ]
      ring

private theorem alt_binomial_mod_prime_pow {q ν : ℕ} (hq : q.Prime) (hν : 1 ≤ ν) (z : ℕ) :
    (∑ j ∈ Finset.range (q ^ ν - 1), (-1 : ZMod q) ^ j * (z.choose (j + 1) : ZMod q)) =
      if q ^ ν ∣ z then 0 else 1 := by
  rcases z with _ | w
  · simp
  · have hpow_ge2 : 2 ≤ q ^ ν := by
      calc
        2 ≤ q ^ 1 := by simpa using hq.two_le
        _ ≤ q ^ ν := Nat.pow_le_pow_right hq.pos hν
    have hne : q ^ ν - 1 ≠ 0 := by omega
    rw [alt_sum_choose_succ (ZMod q) (q ^ ν - 1) w]
    simp only [hne, ↓reduceIte, neg_one_pow_prime_pow_sub_one hq, one_mul,
      choose_prime_pow_sub_one_mod hq hν w]
    by_cases hd : q ^ ν ∣ (w + 1) <;> simp [hd]

/-! ### Block 2: Closed-form `ℤ[p, q]`-expressions and Chinese Remainder lifting -/

private def suppVec (k : ℕ) (I : Finset (Fin k)) (p : ℕ) [NeZero p] : Finset (Fin k → ZMod p) :=
  Finset.univ.filter fun β => ∀ v ∉ I, β v = 0

private theorem card_suppVec (k : ℕ) (I : Finset (Fin k)) (p : ℕ) [NeZero p] :
    (suppVec k I p).card = p ^ I.card := by
  have hpi : Fintype.card (I → ZMod p) = p ^ I.card := by
    rw [Fintype.card_fun, ZMod.card p, Fintype.card_coe]
  rw [← hpi, ← Finset.card_univ]
  refine Finset.card_bij (fun β _ (v : I) => β v.1) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro β₁ hβ₁ β₂ hβ₂ heq
    ext v
    by_cases hv : v ∈ I
    · exact congrFun heq ⟨v, hv⟩
    · rw [(Finset.mem_filter.mp hβ₁).2 v hv, (Finset.mem_filter.mp hβ₂).2 v hv]
  · intro f _
    refine ⟨fun v => if hv : v ∈ I then f ⟨v, hv⟩ else 0, ?_, ?_⟩
    · rw [suppVec, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun v hv => by simp [hv]⟩
    · ext ⟨v, hv⟩
      simp [hv]

private theorem zp_zq_subset_all_false {k p q : ℕ}
    [hpF : Fact p.Prime] [hqF : Fact q.Prime] (hpq : p ≠ q)
    (I : Finset (Fin k)) (x : Fin k → Bool) :
    (((p : ZMod q) ^ I.card)⁻¹) *
      (∑ β ∈ suppVec k I p,
        ((if (∑ v : Fin k, β v * boolToZMod p (x v)) = 0 then (1 : ZMod q) else 0) -
         (if (∑ v : Fin k, β v * boolToZMod p (x v)) = 1 then (1 : ZMod q) else 0))) =
      if (∀ v ∈ I, x v = false) then 1 else 0 := by
  have hp : p.Prime := hpF.out
  have hq : q.Prime := hqF.out
  by_cases hall : ∀ v ∈ I, x v = false
  · rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
    have hzero_sum : ∀ β ∈ suppVec k I p, (∑ v : Fin k, β v * boolToZMod p (x v)) = 0 := by
      intro β hβ
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : v ∈ I
      · simp [boolToZMod, hall v hv]
      · simp [(Finset.mem_filter.mp hβ).2 v hv]
    have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
    have dinner :
        (∑ β ∈ suppVec k I p,
          ((if (∑ v : Fin k, β v * boolToZMod p (x v)) = 0 then (1 : ZMod q) else 0) -
           (if (∑ v : Fin k, β v * boolToZMod p (x v)) = 1 then (1 : ZMod q) else 0))) =
        ∑ _β ∈ suppVec k I p, (1 : ZMod q) := by
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [hzero_sum β hβ]
      simp [h01]
    rw [dinner, Finset.sum_const, card_suppVec, nsmul_eq_mul, mul_one, Nat.cast_pow]
    have hp_ne0 : (p : ZMod q) ≠ 0 := by
      intro h0
      have hdvd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h0
      exact hpq ((hp.dvd_iff_eq hq.ne_one).mp hdvd)
    exact inv_mul_cancel₀ (pow_ne_zero I.card hp_ne0)
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
    obtain ⟨v₀, hv₀I, hxv₀⟩ : ∃ v₀ ∈ I, x v₀ = true := by
      by_contra hno
      apply hall
      intro v hv
      cases hxv : x v
      · rfl
      · exact False.elim (hno ⟨v, hv, hxv⟩)
    rw [Finset.sum_sub_distrib]
    suffices heq :
        (∑ β ∈ suppVec k I p,
          if (∑ v : Fin k, β v * boolToZMod p (x v)) = 0 then (1 : ZMod q) else 0) =
        (∑ β ∈ suppVec k I p,
          if (∑ v : Fin k, β v * boolToZMod p (x v)) = 1 then (1 : ZMod q) else 0) by
      rw [heq, sub_self, mul_zero]
    let shift (δ : ZMod p) (β : Fin k → ZMod p) : Fin k → ZMod p :=
      Function.update β v₀ (β v₀ + δ)
    have hshift_mem : ∀ (δ : ZMod p) {β}, β ∈ suppVec k I p → shift δ β ∈ suppVec k I p := by
      intro δ β hβ
      rw [suppVec, Finset.mem_filter] at hβ ⊢
      refine ⟨Finset.mem_univ _, fun v hv => ?_⟩
      have hne : v ≠ v₀ := fun h => hv (h ▸ hv₀I)
      simp [shift, Function.update_of_ne hne, hβ.2 v hv]
    have hshift_sum : ∀ (δ : ZMod p) (β : Fin k → ZMod p),
        (∑ v : Fin k, shift δ β v * boolToZMod p (x v)) =
          (∑ v : Fin k, β v * boolToZMod p (x v)) + δ := by
      intro δ β
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
      conv_rhs =>
        rw [← Finset.add_sum_erase Finset.univ (fun v => β v * boolToZMod p (x v))
          (Finset.mem_univ v₀)]
      have herase :
          (∑ v ∈ Finset.univ.erase v₀, shift δ β v * boolToZMod p (x v)) =
          ∑ v ∈ Finset.univ.erase v₀, β v * boolToZMod p (x v) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
        simp [shift, Function.update_of_ne hne]
      rw [herase]
      have hv0_term : shift δ β v₀ * boolToZMod p (x v₀) = β v₀ * boolToZMod p (x v₀) + δ := by
        simp [shift, boolToZMod, hxv₀]
      rw [hv0_term]
      ring
    refine Finset.sum_bij (fun β _ => shift 1 β) ?_ ?_ ?_ ?_
    · intro β hβ; exact hshift_mem 1 hβ
    · intro β₁ _ β₂ _ heq
      ext v
      by_cases hv : v = v₀
      · subst hv
        have := congrFun heq v
        simpa [shift] using this
      · have := congrFun heq v
        simpa [shift, Function.update_of_ne hv] using this
    · intro β' hβ'
      refine ⟨shift (-1) β', hshift_mem (-1) hβ', ?_⟩
      ext v
      by_cases hv : v = v₀
      · subst hv; simp [shift]
      · simp [shift, Function.update_of_ne hv]
    · intro β _
      rw [hshift_sum 1 β]
      have hiff : ((∑ v : Fin k, β v * boolToZMod p (x v)) = 0) ↔
          ((∑ v : Fin k, β v * boolToZMod p (x v)) + 1 = 1) := by
        constructor
        · intro h; rw [h, zero_add]
        · intro h; exact add_right_cancel (h.trans (zero_add 1).symm)
      by_cases h0 : (∑ v : Fin k, β v * boolToZMod p (x v)) = 0
      · simp [h0]
      · have h1 : (∑ v : Fin k, β v * boolToZMod p (x v)) + 1 ≠ 1 := fun h => h0 (hiff.mpr h)
        simp [h0, h1]

private theorem sum_powersetCard_all_false {k q d : ℕ} (x : Fin k → Bool) :
    (∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard d,
      if (∀ v ∈ I, x v = false) then (1 : ZMod q) else 0) =
    (((Finset.univ.filter fun v : Fin k => x v = false).card).choose d : ZMod q) := by
  let Z : Finset (Fin k) := Finset.univ.filter fun v => x v = false
  have hsub_iff : ∀ I : Finset (Fin k), (∀ v ∈ I, x v = false) ↔ I ⊆ Z := by
    intro I
    simp [Z, Finset.subset_iff]
  simp only [hsub_iff]
  rw [← Finset.sum_filter]
  have hflt :
      ((Finset.univ : Finset (Fin k)).powersetCard d).filter (fun I => I ⊆ Z) =
        Z.powersetCard d := by
    ext I
    simp [Finset.mem_powersetCard, and_comm]
  rw [hflt, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]

private theorem sum_mul_div_val_eq {ι : Type*} {m q : ℕ} [NeZero q]
    (hqm : q ∣ m) (S : Finset ι) (f : ι → ZMod q) :
    (∑ i ∈ S, (((m / q) * (f i).val : ℕ) : ZMod m)) =
      (((m / q) * (∑ i ∈ S, f i).val : ℕ) : ZMod m) := by
  let N : ℕ := ∑ i ∈ S, (f i).val
  have hN_cast : (N : ZMod q) = ∑ i ∈ S, f i := by
    dsimp [N]
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ZMod.natCast_zmod_val (f i)
  have hval_mod : (∑ i ∈ S, f i).val = N % q := by
    rw [← hN_cast, ZMod.val_natCast]
  have hmq : (m / q) * q = m := Nat.div_mul_cancel hqm
  have hdiv : (m / q) * N = m * (N / q) + (m / q) * (N % q) := by
    conv_lhs => rw [← Nat.div_add_mod N q]
    calc
      (m / q) * (q * (N / q) + N % q) = ((m / q) * q) * (N / q) + (m / q) * (N % q) := by ring
      _ = m * (N / q) + (m / q) * (N % q) := by rw [hmq]
  have hL : (∑ i ∈ S, (((m / q) * (f i).val : ℕ) : ZMod m)) = (((m / q) * N : ℕ) : ZMod m) := by
    dsimp [N]
    rw [Finset.mul_sum, Nat.cast_sum]
  rw [hL, hval_mod, hdiv, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

private theorem crt_prime_sum_eq_zero_iff {m : ℕ} (hm : 2 ≤ m)
    (a : (q : ℕ) → ZMod q) :
    (∑ q ∈ m.primeFactors, (((m / q) * (a q).val : ℕ) : ZMod m)) = 0 ↔
      ∀ q ∈ m.primeFactors, a q = 0 := by
  constructor
  · intro hsum q₀ hq₀
    have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
    have : NeZero q₀ := ⟨hq₀_prime.ne_zero⟩
    set e₀ := m.factorization q₀
    have he₀_pos : 1 ≤ e₀ :=
      hq₀_prime.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq₀)
    have hpow_dvd_m : q₀ ^ e₀ ∣ m := Nat.ordProj_dvd m q₀
    set c₀ := m / q₀ ^ e₀
    have hcop_compl : Nat.Coprime q₀ c₀ := Nat.coprime_ordCompl hq₀_prime (by omega)
    have hm_split : m = q₀ ^ e₀ * c₀ := (Nat.mul_div_cancel' hpow_dvd_m).symm
    have htot_dvd : m ∣ ∑ q ∈ m.primeFactors, (m / q) * (a q).val := by
      rw [← Nat.cast_sum] at hsum
      exact (ZMod.natCast_eq_zero_iff _ _).mp hsum
    have hqe_dvd_tot : q₀ ^ e₀ ∣ ∑ q ∈ m.primeFactors, (m / q) * (a q).val :=
      dvd_trans hpow_dvd_m htot_dvd
    rw [← Finset.add_sum_erase m.primeFactors _ hq₀] at hqe_dvd_tot
    have hrest_dvd : q₀ ^ e₀ ∣ ∑ q ∈ m.primeFactors.erase q₀, (m / q) * (a q).val := by
      refine Finset.dvd_sum fun q hq => ?_
      rcases Finset.mem_erase.mp hq with ⟨hq_ne, hq_mem⟩
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hq_dvd_m : q ∣ m := Nat.dvd_of_mem_primeFactors hq_mem
      have hcop : Nat.Coprime q (q₀ ^ e₀) :=
        ((hq_prime.coprime_iff_not_dvd).mpr fun h =>
          hq_ne ((hq₀_prime.dvd_iff_eq hq_prime.ne_one).mp h).symm).pow_right e₀
      have hmul_dvd : q * q₀ ^ e₀ ∣ m := hcop.mul_dvd_of_dvd_of_dvd hq_dvd_m hpow_dvd_m
      obtain ⟨t, ht⟩ := hmul_dvd
      have hdiv_eq : m / q = q₀ ^ e₀ * t := by
        have h1 : m = q * (q₀ ^ e₀ * t) := by rw [ht]; ring
        rw [h1, Nat.mul_div_cancel_left _ hq_prime.pos]
      rw [hdiv_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_right (q₀ ^ e₀) t) _
    have hterm_dvd : q₀ ^ e₀ ∣ (m / q₀) * (a q₀).val :=
      (Nat.dvd_add_iff_left hrest_dvd).mpr hqe_dvd_tot
    have hm_div_q₀ : m / q₀ = q₀ ^ (e₀ - 1) * c₀ := by
      have hpow_eq : q₀ ^ e₀ = q₀ * q₀ ^ (e₀ - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel he₀_pos, pow_succ']
      have h1 : m = q₀ * (q₀ ^ (e₀ - 1) * c₀) := by
        calc
          m = q₀ ^ e₀ * c₀ := hm_split
          _ = (q₀ * q₀ ^ (e₀ - 1)) * c₀ := by rw [hpow_eq]
          _ = q₀ * (q₀ ^ (e₀ - 1) * c₀) := by ring
      rw [h1, Nat.mul_div_cancel_left _ hq₀_prime.pos]
    have hpow_eq' : q₀ ^ e₀ = q₀ ^ (e₀ - 1) * q₀ := by
      conv_lhs => rw [← Nat.sub_add_cancel he₀_pos, pow_succ]
    have hterm_dvd' : q₀ ^ (e₀ - 1) * q₀ ∣ q₀ ^ (e₀ - 1) * (c₀ * (a q₀).val) := by
      calc
        q₀ ^ (e₀ - 1) * q₀ = q₀ ^ e₀ := hpow_eq'.symm
        _ ∣ (m / q₀) * (a q₀).val := hterm_dvd
        _ = q₀ ^ (e₀ - 1) * (c₀ * (a q₀).val) := by rw [hm_div_q₀, mul_assoc]
    have hq₀_dvd_prod : q₀ ∣ c₀ * (a q₀).val :=
      (mul_dvd_mul_iff_left (Nat.ne_of_gt (Nat.pow_pos hq₀_prime.pos))).mp hterm_dvd'
    have hq₀_dvd_val : q₀ ∣ (a q₀).val := hcop_compl.dvd_of_dvd_mul_left hq₀_dvd_prod
    have hlt : (a q₀).val < q₀ := (a q₀).val_lt
    have hval0 : (a q₀).val = 0 := Nat.eq_zero_of_dvd_of_lt hq₀_dvd_val hlt
    exact (ZMod.val_eq_zero (a q₀)).mp hval0
  · intro hall
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [hall q hq]
    simp

/-! ### Block 3: Explicit depth-2 `Sym_k`-symmetric `MOD_m`-circuits for `boolAnd` and `boolOr` -/

private theorem six_le_of_two_le_primeFactors {m : ℕ} (hr : 2 ≤ m.primeFactors.card) :
    6 ≤ m := by
  have hm_ne0 : m ≠ 0 := by
    intro h0
    rw [h0] at hr
    simp at hr
  have hne1 : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let p₁ := m.primeFactors.min' hne1
  have hp₁_mem : p₁ ∈ m.primeFactors := Finset.min'_mem _ hne1
  have herase_card : 1 ≤ (m.primeFactors.erase p₁).card := by
    rw [Finset.card_erase_of_mem hp₁_mem]
    omega
  have hne2 : (m.primeFactors.erase p₁).Nonempty := Finset.card_pos.mp herase_card
  let p₂ := (m.primeFactors.erase p₁).min' hne2
  have hp₂_erase : p₂ ∈ m.primeFactors.erase p₁ := Finset.min'_mem _ hne2
  rcases Finset.mem_erase.mp hp₂_erase with ⟨hp₂_ne, hp₂_mem⟩
  have hp₁_le : p₁ ≤ p₂ := Finset.min'_le _ p₂ hp₂_mem
  have hp₁_prime : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁_mem
  have hp₂_prime : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂_mem
  have hp₁_ge2 : 2 ≤ p₁ := hp₁_prime.two_le
  have hp₂_ge3 : 3 ≤ p₂ := by omega
  have hcop : Nat.Coprime p₁ p₂ :=
    (hp₁_prime.coprime_iff_not_dvd).mpr fun h =>
      hp₂_ne ((hp₂_prime.dvd_iff_eq hp₁_prime.ne_one).mp h)
  have hdvd : p₁ * p₂ ∣ m :=
    hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp₁_mem)
      (Nat.dvd_of_mem_primeFactors hp₂_mem)
  have hle : p₁ * p₂ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm_ne0) hdvd
  nlinarith

private def otherPrime (m : ℕ) (hr : 2 ≤ m.primeFactors.card)
    (q : { q : ℕ // q ∈ m.primeFactors }) : ℕ :=
  (m.primeFactors.erase q.1).min' (Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem q.2]; omega))

private theorem otherPrime_mem_erase (m : ℕ) (hr : 2 ≤ m.primeFactors.card)
    (q : { q : ℕ // q ∈ m.primeFactors }) :
    otherPrime m hr q ∈ m.primeFactors.erase q.1 :=
  Finset.min'_mem _ _

private theorem otherPrime_mem (m : ℕ) (hr : 2 ≤ m.primeFactors.card)
    (q : { q : ℕ // q ∈ m.primeFactors }) :
    otherPrime m hr q ∈ m.primeFactors :=
  (Finset.mem_erase.mp (otherPrime_mem_erase m hr q)).2

private theorem otherPrime_ne (m : ℕ) (hr : 2 ≤ m.primeFactors.card)
    (q : { q : ℕ // q ∈ m.primeFactors }) :
    otherPrime m hr q ≠ q.1 :=
  (Finset.mem_erase.mp (otherPrime_mem_erase m hr q)).1

private theorem otherPrime_prime (m : ℕ) (hr : 2 ≤ m.primeFactors.card)
    (q : { q : ℕ // q ∈ m.primeFactors }) :
    (otherPrime m hr q).Prime :=
  Nat.prime_of_mem_primeFactors (otherPrime_mem m hr q)

private instance instNeZeroOtherPrime (m : ℕ) (hr : 2 ≤ m.primeFactors.card)
    (q : { q : ℕ // q ∈ m.primeFactors }) : NeZero (otherPrime m hr q) :=
  ⟨(otherPrime_prime m hr q).ne_zero⟩

private def expNu (B q : ℕ) : ℕ := Nat.log q B + 1

private theorem lt_pow_expNu {q B : ℕ} (hq : q.Prime) : B < q ^ expNu B q :=
  Nat.lt_pow_succ_log_self hq.one_lt B

private theorem pow_expNu_le {q B : ℕ} (_hq : q.Prime) (hB : 1 ≤ B) :
    q ^ expNu B q ≤ q * B := by
  unfold expNu
  rw [pow_succ']
  exact Nat.mul_le_mul_left q (Nat.pow_log_le_self q (by omega))

private local instance instDecidableEqFunFin {α β : Type*} [Fintype α] [DecidableEq β] :
    DecidableEq (α → β) :=
  Fintype.decidablePiFintype

private theorem coprime_prod_right {x : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, Nat.Coprime x (f i)) : Nat.Coprime x (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a t)).mul_right
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem prod_prime_pow_dvd_of_forall_dvd {S : Finset ℕ} {f : ℕ → ℕ} {z : ℕ}
    (hS : ∀ q ∈ S, q.Prime) (hdvd : ∀ q ∈ S, q ^ f q ∣ z) :
    (∏ q ∈ S, q ^ f q) ∣ z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a s)
    have hcop_prod : Nat.Coprime (a ^ f a) (∏ q ∈ s, q ^ f q) := by
      refine coprime_prod_right s (fun q => q ^ f q) fun q hq => ?_
      have hq_prime : q.Prime := hS q (Finset.mem_insert_of_mem hq)
      have hne : a ≠ q := fun h => ha (h ▸ hq)
      exact ((ha_prime.coprime_iff_not_dvd).mpr fun h =>
        hne ((hq_prime.dvd_iff_eq ha_prime.ne_one).mp h).symm).pow (f a) (f q)
    exact hcop_prod.mul_dvd_of_dvd_of_dvd
      (hdvd a (Finset.mem_insert_self a s))
      (ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
        (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))

private def nonZeroMod (m : ℕ) (x : ZMod m) : ℕ :=
  if x.val = 0 then m else x.val

private theorem nonZeroMod_pos {m : ℕ} (hm : 0 < m) (x : ZMod m) :
    0 < nonZeroMod m x := by
  unfold nonZeroMod
  by_cases h0 : x.val = 0
  · simp [h0, hm]
  · simp [h0, Nat.pos_of_ne_zero h0]

private theorem nonZeroMod_le {m : ℕ} [NeZero m] (x : ZMod m) :
    nonZeroMod m x ≤ m := by
  unfold nonZeroMod
  by_cases h0 : x.val = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    exact le_of_lt x.val_lt

@[simp]
private theorem cast_nonZeroMod {m : ℕ} [NeZero m] (x : ZMod m) :
    (nonZeroMod m x : ZMod m) = x := by
  unfold nonZeroMod
  by_cases h0 : x.val = 0
  · simp only [h0, ↓reduceIte, ZMod.natCast_self]
    exact ((ZMod.val_eq_zero x).mp h0).symm
  · simp only [h0, ↓reduceIte, ZMod.natCast_zmod_val]

private def L1ForPrime (m : ℕ) (hr : 2 ≤ m.primeFactors.card) (k B : ℕ)
    (q : { q : ℕ // q ∈ m.primeFactors }) :
    Finset (Finset (Fin k) × (Fin k → ZMod (otherPrime m hr q)) × Bool) :=
  (Finset.Ico 1 (q.1 ^ expNu B q.1)).biUnion fun d =>
    ((Finset.univ : Finset (Fin k)).powersetCard d).biUnion fun I =>
      (suppVec k I (otherPrime m hr q)).biUnion fun β =>
        ({false, true} : Finset Bool).image fun c => (I, β, c)

private theorem mem_L1ForPrime_iff {m : ℕ} (hr : 2 ≤ m.primeFactors.card) {k B : ℕ}
    {q : { q : ℕ // q ∈ m.primeFactors }}
    {t : Finset (Fin k) × (Fin k → ZMod (otherPrime m hr q)) × Bool} :
    t ∈ L1ForPrime m hr k B q ↔
      1 ≤ t.1.card ∧ t.1.card < q.1 ^ expNu B q.1 ∧
        ∀ v ∉ t.1, t.2.1 v = 0 := by
  rcases t with ⟨I, β, c⟩
  simp only [L1ForPrime, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, suppVec, Finset.mem_filter, Finset.mem_univ,
    Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨d, ⟨hd1, hd2⟩, I', hI', β', hβ', c', _, rfl, rfl, rfl⟩
    exact ⟨hI' ▸ hd1, hI' ▸ hd2, hβ'⟩
  · rintro ⟨hd1, hd2, hβ⟩
    refine ⟨I.card, ⟨hd1, hd2⟩, I, rfl, β, hβ, c, ?_, rfl, rfl, rfl⟩
    cases c <;> simp

private abbrev L1Gate (m : ℕ) (hr : 2 ≤ m.primeFactors.card) (k B : ℕ) : Type :=
  Σ q : { q : ℕ // q ∈ m.primeFactors }, { t // t ∈ L1ForPrime m hr k B q }

private noncomputable def l1RootCoeffRaw (m : ℕ) (hr : 2 ≤ m.primeFactors.card)
    (q : { q : ℕ // q ∈ m.primeFactors }) (d : ℕ) (c : Bool) : ZMod q.1 :=
  letI : Fact q.1.Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
  (-1 : ZMod q.1) ^ (d - 1) *
    (((otherPrime m hr q : ZMod q.1) ^ d)⁻¹) *
    (if c then (-1 : ZMod q.1) else 1)

private noncomputable def l1RootCoeff (m : ℕ) (hr : 2 ≤ m.primeFactors.card) {k B : ℕ}
    (g : L1Gate m hr k B) : ZMod g.1.1 :=
  l1RootCoeffRaw m hr g.1 g.2.1.1.card g.2.1.2.2

private noncomputable def l1Accept (m : ℕ) (hr : 2 ≤ m.primeFactors.card) {k : ℕ}
    (isOr : Bool) (q : { q : ℕ // q ∈ m.primeFactors })
    (I : Finset (Fin k)) (β : Fin k → ZMod (otherPrime m hr q)) (c : Bool) : Finset (ZMod m) :=
  haveI : NeZero m := ⟨by have := six_le_of_two_le_primeFactors hr; omega⟩
  let p := otherPrime m hr q
  have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors (otherPrime_mem m hr q)
  let target : ZMod p :=
    if isOr then
      (∑ v ∈ I, β v) - (if c then 1 else 0)
    else
      if c then 1 else 0
  Finset.univ.filter fun z : ZMod m => ZMod.castHom hdvd (ZMod p) z = target

@[reducible] private noncomputable def baseSymCircuit (m : ℕ) (hr : 2 ≤ m.primeFactors.card)
    (k B : ℕ) (isOr : Bool) : ModCircuit (Fin k) m where
  Gate := Fin k ⊕ L1Gate m hr k B ⊕ Unit
  instDecidableEqGate := Classical.decEq _
  inputGate :=
    { toFun := Sum.inl
      inj' := fun _ _ h => Sum.inl.inj h }
  root := Sum.inr (Sum.inr ())
  wire h g :=
    match h, g with
    | Sum.inl v, Sum.inr (Sum.inl l) =>
      if v ∈ l.2.1.1 then
        nonZeroMod m (((l.2.1.2.1 v).val : ℕ) : ZMod m)
      else 0
    | Sum.inr (Sum.inl l), Sum.inr (Sum.inr ()) =>
      nonZeroMod m (((m / l.1.1) * (l1RootCoeff m hr l).val : ℕ) : ZMod m)
    | _, _ => 0
  accept g :=
    haveI : NeZero m := ⟨by have := six_le_of_two_le_primeFactors hr; omega⟩
    match g with
    | Sum.inl _ => ∅
    | Sum.inr (Sum.inl l) => l1Accept m hr isOr l.1 l.2.1.1 l.2.1.2.1 l.2.1.2.2
    | Sum.inr (Sum.inr ()) =>
      if isOr then Finset.univ.erase 0 else {0}
  input_no_in _ h := by
    cases h with
    | inl _ => rfl
    | inr r => cases r <;> rfl
  level g :=
    match g with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr ()) => 2
  wire_lt_level h g hw := by
    cases h with
    | inl v =>
      cases g with
      | inl _ => simp at hw
      | inr r =>
        cases r with
        | inl _ => dsimp; omega
        | inr _ => simp at hw
    | inr r =>
      cases r with
      | inl l =>
        cases g with
        | inl _ => simp at hw
        | inr r2 =>
          cases r2 with
          | inl _ => simp at hw
          | inr u => cases u; dsimp; omega
      | inr _ =>
        cases g with
        | inl _ => simp at hw
        | inr r2 => cases r2 <;> simp at hw

private theorem baseSymCircuit_depth_le (m : ℕ) (hr : 2 ≤ m.primeFactors.card)
    (k B : ℕ) (isOr : Bool) :
    (baseSymCircuit m hr k B isOr).depth ≤ 2 := by
  let C := baseSymCircuit m hr k B isOr
  have hle : ∀ g : C.Gate, C.gateDepth g ≤ C.level g := by
    intro g
    induction hn : C.level g using Nat.strong_induction_on generalizing g with
    | _ n ih =>
      rw [ModCircuit.gateDepth]
      apply Finset.sup_le
      rintro ⟨h, hh⟩ _
      have hw : 0 < C.wire h g := (Finset.mem_filter.mp hh).2
      have hlt : C.level h < n := by rw [← hn]; exact C.wire_lt_level h g hw
      have hih := ih (C.level h) hlt h rfl
      dsimp only
      omega
  exact hle C.root

private theorem baseSymCircuit_hasNoConstantSources (m : ℕ) (hr : 2 ≤ m.primeFactors.card)
    (k B : ℕ) (hk : 1 ≤ k) (isOr : Bool) :
    (baseSymCircuit m hr k B isOr).HasNoConstantSources := by
  have hm_pos : 0 < m := by have := six_le_of_two_le_primeFactors hr; omega
  intro g hg
  cases g with
  | inl v => exact False.elim (hg v rfl)
  | inr r =>
    cases r with
    | inl l =>
      have h1 : 1 ≤ l.2.1.1.card := (mem_L1ForPrime_iff hr).mp l.2.2 |>.1
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one h1)
      refine ⟨Sum.inl v₀, ?_⟩
      dsimp [baseSymCircuit]
      rw [ite_eq_left_iff.mpr (fun h => absurd hv₀ h)]
      exact nonZeroMod_pos hm_pos _
    | inr u =>
      cases u
      have hne_pf : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
      let q₀ : { q : ℕ // q ∈ m.primeFactors } := ⟨m.primeFactors.min' hne_pf, Finset.min'_mem _ hne_pf⟩
      have hq₀_prime : q₀.1.Prime := Nat.prime_of_mem_primeFactors q₀.2
      let v₀ : Fin k := ⟨0, hk⟩
      let I₀ : Finset (Fin k) := {v₀}
      let β₀ : Fin k → ZMod (otherPrime m hr q₀) := fun _ => 0
      have hmem₀ : (I₀, β₀, false) ∈ L1ForPrime m hr k B q₀ := by
        rw [mem_L1ForPrime_iff hr]
        refine ⟨by simp [I₀], ?_, fun _ _ => rfl⟩
        simp only [I₀, Finset.card_singleton]
        calc
          1 < 2 := Nat.one_lt_two
          _ ≤ q₀.1 ^ 1 := by simpa using hq₀_prime.two_le
          _ ≤ q₀.1 ^ expNu B q₀.1 := Nat.pow_le_pow_right hq₀_prime.pos (by simp [expNu])
      let l₀ : L1Gate m hr k B := ⟨q₀, ⟨(I₀, β₀, false), hmem₀⟩⟩
      refine ⟨Sum.inr (Sum.inl l₀), ?_⟩
      dsimp [baseSymCircuit]
      exact nonZeroMod_pos hm_pos _

private theorem l1Accept_image (m : ℕ) (hr : 2 ≤ m.primeFactors.card) {k : ℕ}
    (isOr : Bool) (q : { q : ℕ // q ∈ m.primeFactors })
    (I : Finset (Fin k)) (β : Fin k → ZMod (otherPrime m hr q)) (c : Bool)
    (π : Equiv.Perm (Fin k)) :
    l1Accept m hr isOr q (I.image π) (fun w => β (π.symm w)) c =
      l1Accept m hr isOr q I β c := by
  have hsum_img : (∑ w ∈ I.image π, β (π.symm w)) = ∑ v ∈ I, β v := by
    rw [Finset.sum_image (fun _ _ _ _ h => π.injective h)]
    exact Finset.sum_congr rfl fun v _ => by rw [π.symm_apply_apply]
  unfold l1Accept
  dsimp only
  rw [hsum_img]

private theorem actL1_mem (m : ℕ) (hr : 2 ≤ m.primeFactors.card) {k B : ℕ}
    (τ : Equiv.Perm (Fin k)) (l : L1Gate m hr k B) :
    (l.2.1.1.image τ, fun v => l.2.1.2.1 (τ.symm v), l.2.1.2.2) ∈
      L1ForPrime m hr k B l.1 := by
  have hl := (mem_L1ForPrime_iff hr).mp l.2.2
  rw [mem_L1ForPrime_iff hr]
  have hcard : (l.2.1.1.image τ).card = l.2.1.1.card :=
    Finset.card_image_of_injective _ τ.injective
  refine ⟨hcard ▸ hl.1, hcard ▸ hl.2.1, ?_⟩
  intro w hw
  apply hl.2.2 (τ.symm w)
  intro hmem
  apply hw
  rw [Finset.mem_image]
  exact ⟨τ.symm w, hmem, τ.apply_symm_apply w⟩

private def actL1 (m : ℕ) (hr : 2 ≤ m.primeFactors.card) {k B : ℕ}
    (τ : Equiv.Perm (Fin k)) (l : L1Gate m hr k B) : L1Gate m hr k B :=
  ⟨l.1, ⟨(l.2.1.1.image τ, fun v => l.2.1.2.1 (τ.symm v), l.2.1.2.2), actL1_mem m hr τ l⟩⟩

private theorem baseSymCircuit_isSymmetric (m : ℕ) (hr : 2 ≤ m.primeFactors.card)
    (k B : ℕ) (isOr : Bool) :
    (baseSymCircuit m hr k B isOr).IsSymmetric ⊤ := by
  intro π _
  let permL1 : Equiv.Perm (L1Gate m hr k B) :=
    { toFun := actL1 m hr π
      invFun := actL1 m hr π.symm
      left_inv := fun ⟨q, ⟨⟨I, β, c⟩, ht⟩⟩ => by
        dsimp only [actL1]
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply Subtype.ext
        apply Prod.ext
        · ext v; simp
        · apply Prod.ext
          · ext v; simp
          · rfl
      right_inv := fun ⟨q, ⟨⟨I, β, c⟩, ht⟩⟩ => by
        dsimp only [actL1]
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply Subtype.ext
        apply Prod.ext
        · ext v; simp
        · apply Prod.ext
          · ext v; simp
          · rfl }
  let σ : Equiv.Perm ((baseSymCircuit m hr k B isOr).Gate) :=
    { toFun := fun g =>
        match g with
        | Sum.inl v => Sum.inl (π v)
        | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl (permL1 l))
        | Sum.inr (Sum.inr u) => Sum.inr (Sum.inr u)
      invFun := fun g =>
        match g with
        | Sum.inl v => Sum.inl (π.symm v)
        | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl (permL1.symm l))
        | Sum.inr (Sum.inr u) => Sum.inr (Sum.inr u)
      left_inv := fun g => by
        cases g with
        | inl v => exact congrArg Sum.inl (π.symm_apply_apply v)
        | inr r =>
          cases r with
          | inl l => exact congrArg (fun x => Sum.inr (Sum.inl x)) (permL1.symm_apply_apply l)
          | inr _ => rfl
      right_inv := fun g => by
        cases g with
        | inl v => exact congrArg Sum.inl (π.apply_symm_apply v)
        | inr r =>
          cases r with
          | inl l => exact congrArg (fun x => Sum.inr (Sum.inl x)) (permL1.apply_symm_apply l)
          | inr _ => rfl }
  refine ⟨σ, ?_⟩
  refine
    { map_input := fun _ => rfl
      map_root := rfl
      map_accept := fun g hg => ?_
      map_wire := fun h g => ?_ }
  · cases g with
    | inl v => exact False.elim (hg v rfl)
    | inr r =>
      cases r with
      | inl l =>
        rcases l with ⟨q, ⟨⟨I, β, c⟩, ht⟩⟩
        change l1Accept m hr isOr q (I.image π) (fun w => β (π.symm w)) c =
          l1Accept m hr isOr q I β c
        exact l1Accept_image m hr isOr q I β c π
      | inr u =>
        cases u
        rfl
  · cases h with
    | inl v =>
      cases g with
      | inl _ => rfl
      | inr r =>
        cases r with
        | inl l =>
          rcases l with ⟨q, ⟨⟨I, β, c⟩, ht⟩⟩
          change (if π v ∈ I.image π then
              nonZeroMod m (((β (π.symm (π v))).val : ℕ) : ZMod m) else 0) =
            (if v ∈ I then nonZeroMod m (((β v).val : ℕ) : ZMod m) else 0)
          have hmem_iff : (π v ∈ I.image π) ↔ (v ∈ I) := by
            simp [π.injective.eq_iff]
          by_cases hv : v ∈ I
          · have hpv : π v ∈ I.image π := hmem_iff.mpr hv
            simp only [hv, hpv, ↓reduceIte, π.symm_apply_apply]
          · have hpv : π v ∉ I.image π := fun h => hv (hmem_iff.mp h)
            simp only [hv, hpv, ↓reduceIte]
        | inr _ => rfl
    | inr r =>
      cases r with
      | inl l =>
        cases g with
        | inl _ => rfl
        | inr r2 =>
          cases r2 with
          | inl _ => rfl
          | inr u =>
            cases u
            rcases l with ⟨q, ⟨⟨I, β, c⟩, ht⟩⟩
            change nonZeroMod m (((m / q.1) * (l1RootCoeffRaw m hr q (I.image π).card c).val : ℕ) : ZMod m) =
              nonZeroMod m (((m / q.1) * (l1RootCoeffRaw m hr q I.card c).val : ℕ) : ZMod m)
            have hcard : (I.image π).card = I.card :=
              Finset.card_image_of_injective _ π.injective
            rw [hcard]
      | inr u =>
        cases u
        cases g with
        | inl _ => rfl
        | inr r2 => cases r2 <;> rfl

private theorem decide_congr {P Q : Prop} {instP : Decidable P} {instQ : Decidable Q}
    (h : P ↔ Q) : @decide P instP = @decide Q instQ := by
  cases instP with
  | isFalse hp =>
    cases instQ with
    | isFalse _ => rfl
    | isTrue hq => exact False.elim (hp (h.mpr hq))
  | isTrue hp =>
    cases instQ with
    | isFalse hq => exact False.elim (hq (h.mp hp))
    | isTrue _ => rfl

private theorem baseSymCircuit_evalGate_L1 (m : ℕ) (hr : 2 ≤ m.primeFactors.card)
    (k B : ℕ) (isOr : Bool) (l : L1Gate m hr k B) (x : Fin k → Bool) :
    (baseSymCircuit m hr k B isOr).evalGate (Sum.inr (Sum.inl l)) x =
      let y : Fin k → Bool := if isOr then fun v => !(x v) else x
      decide ((∑ v : Fin k, l.2.1.2.1 v * boolToZMod (otherPrime m hr l.1) (y v)) =
        if l.2.1.2.2 then 1 else 0) := by
  have : NeZero m := ⟨by have := six_le_of_two_le_primeFactors hr; omega⟩
  let C := baseSymCircuit m hr k B isOr
  rcases l with ⟨q, ⟨⟨I, β, c⟩, ht⟩⟩
  have hint : ∀ v : Fin k, C.inputGate v ≠ Sum.inr (Sum.inl ⟨q, ⟨(I, β, c), ht⟩⟩) := by
    intro v h; cases h
  rw [C.evalGate_internal hint x]
  have hβ_out : ∀ v ∉ I, β v = 0 := ((mem_L1ForPrime_iff hr).mp ht).2.2
  let p := otherPrime m hr q
  have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors (otherPrime_mem m hr q)
  let hom := ZMod.castHom hdvd (ZMod p)
  have hsum_in :
      (∑ h : C.Gate, (C.wire h (Sum.inr (Sum.inl ⟨q, ⟨(I, β, c), ht⟩⟩)) : ZMod m) *
        (if C.evalGate h x then (1 : ZMod m) else 0)) =
      ∑ v : Fin k, (if v ∈ I then (((β v).val : ℕ) : ZMod m) else 0) *
        (if x v then (1 : ZMod m) else 0) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hR1 :
        (∑ l' : L1Gate m hr k B,
          (C.wire (Sum.inr (Sum.inl l')) (Sum.inr (Sum.inl ⟨q, ⟨(I, β, c), ht⟩⟩)) : ZMod m) *
            (if C.evalGate (Sum.inr (Sum.inl l')) x then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun _ _ => by dsimp [C, baseSymCircuit]; simp
    have hR2 :
        (∑ u : Unit,
          (C.wire (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inl ⟨q, ⟨(I, β, c), ht⟩⟩)) : ZMod m) *
            (if C.evalGate (Sum.inr (Sum.inr u)) x then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun u _ => by cases u; dsimp [C, baseSymCircuit]; simp
    rw [hR1, hR2, add_zero, add_zero]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hev : C.evalGate (Sum.inl v) x = x v := C.evalGate_inputGate v x
    rw [hev]
    dsimp [C, baseSymCircuit]
    by_cases hv : v ∈ I
    · simp [hv]
    · simp [hv]
  have hhom_sum :
      hom (∑ v : Fin k, (if v ∈ I then (((β v).val : ℕ) : ZMod m) else 0) *
        (if x v then (1 : ZMod m) else 0)) =
      ∑ v : Fin k, β v * boolToZMod p (x v) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul]
    congr 1
    · by_cases hv : v ∈ I
      · simp [hv, hom]
      · simp [hv, hβ_out v hv]
    · cases x v <;> simp [boolToZMod]
  rw [hsum_in]
  let S := ∑ v : Fin k, (if v ∈ I then (((β v).val : ℕ) : ZMod m) else 0) *
    (if x v then (1 : ZMod m) else 0)
  let tgt : ZMod p := if isOr then (∑ v ∈ I, β v) - (if c then 1 else 0) else if c then 1 else 0
  have hmem_acc : (S ∈ C.accept (Sum.inr (Sum.inl ⟨q, ⟨(I, β, c), ht⟩⟩))) ↔ hom S = tgt := by
    change (S ∈ Finset.univ.filter (fun z : ZMod m => hom z = tgt)) ↔ hom S = tgt
    simp
  cases isOr
  · apply decide_congr
    rw [hmem_acc, hhom_sum]
    rfl
  · simp only [↓reduceIte]
    apply decide_congr
    rw [hmem_acc, hhom_sum]
    dsimp only [tgt]
    simp only [↓reduceIte]
    have hnot_sum :
        (∑ v : Fin k, β v * boolToZMod p (!(x v))) =
          (∑ v ∈ I, β v) - (∑ v : Fin k, β v * boolToZMod p (x v)) := by
      have h1 : (∑ v ∈ I, β v) = ∑ v : Fin k, β v := by
        refine Finset.sum_subset (Finset.subset_univ I) fun v _ hv => hβ_out v hv
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      cases x v <;> simp [boolToZMod]
    rw [hnot_sum]
    constructor
    · intro h; rw [h]; ring
    · intro h; rw [← h]; ring

private theorem baseSymCircuit_computes (m : ℕ) (hr : 2 ≤ m.primeFactors.card)
    (k B : ℕ) (hkB : k < B ^ m.primeFactors.card) (isOr : Bool) :
    (baseSymCircuit m hr k B isOr).Computes (if isOr then boolOr else boolAnd) := by
  have hm6 : 6 ≤ m := six_le_of_two_le_primeFactors hr
  have : NeZero m := ⟨by omega⟩
  intro x
  let C := baseSymCircuit m hr k B isOr
  let y : Fin k → Bool := if isOr then fun v => !(x v) else x
  unfold ModCircuit.eval
  have hroot_int : ∀ v : Fin k, C.inputGate v ≠ C.root := by
    intro v h; cases h
  rw [C.evalGate_internal hroot_int x]
  -- Evaluate root sum in `ZMod m`
  have hroot_sum :
      (∑ h : C.Gate, (C.wire h C.root : ZMod m) * (if C.evalGate h x then (1 : ZMod m) else 0)) =
      ∑ q ∈ m.primeFactors.attach,
        (((m / q.1) *
          (if q.1 ^ expNu B q.1 ∣ (Finset.univ.filter fun v : Fin k => y v = false).card
           then (0 : ZMod q.1) else 1).val : ℕ) : ZMod m) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hL0 :
        (∑ v : Fin k, (C.wire (Sum.inl v) C.root : ZMod m) *
          (if C.evalGate (Sum.inl v) x then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun _ _ => by dsimp [C, baseSymCircuit]; simp
    have hR0 :
        (∑ u : Unit, (C.wire (Sum.inr (Sum.inr u)) C.root : ZMod m) *
          (if C.evalGate (Sum.inr (Sum.inr u)) x then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun u _ => by cases u; dsimp [C, baseSymCircuit]; simp
    rw [hL0, hR0, zero_add, add_zero, Fintype.sum_sigma]
    change (∑ q ∈ m.primeFactors.attach,
      ∑ t : { t // t ∈ L1ForPrime m hr k B q },
        (C.wire (Sum.inr (Sum.inl ⟨q, t⟩)) C.root : ZMod m) *
          (if C.evalGate (Sum.inr (Sum.inl ⟨q, t⟩)) x then 1 else 0)) = _
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq_prime : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
    have : Fact q.1.Prime := ⟨hq_prime⟩
    have : Fact (otherPrime m hr q).Prime := ⟨otherPrime_prime m hr q⟩
    have hqm : q.1 ∣ m := Nat.dvd_of_mem_primeFactors q.2
    have hterm_eq : ∀ t : { t // t ∈ L1ForPrime m hr k B q },
        (C.wire (Sum.inr (Sum.inl ⟨q, t⟩)) C.root : ZMod m) *
          (if C.evalGate (Sum.inr (Sum.inl ⟨q, t⟩)) x then 1 else 0) =
        (((m / q.1) *
          (if C.evalGate (Sum.inr (Sum.inl ⟨q, t⟩)) x then l1RootCoeff m hr ⟨q, t⟩ else 0).val : ℕ) : ZMod m) := by
      intro t
      have hw : (C.wire (Sum.inr (Sum.inl ⟨q, t⟩)) C.root : ZMod m) =
          (((m / q.1) * (l1RootCoeff m hr ⟨q, t⟩).val : ℕ) : ZMod m) := by
        dsimp [C, baseSymCircuit]
        exact cast_nonZeroMod _
      rw [hw]
      cases C.evalGate (Sum.inr (Sum.inl ⟨q, t⟩)) x <;> simp
    simp only [hterm_eq]
    rw [sum_mul_div_val_eq hqm]
    congr 3
    -- Evaluate `∑ t ∈ L1ForPrime q, ...` in `ZMod q.1`
    have hattach :
        (∑ t : { t // t ∈ L1ForPrime m hr k B q },
          if C.evalGate (Sum.inr (Sum.inl ⟨q, t⟩)) x then l1RootCoeff m hr ⟨q, t⟩ else 0) =
        ∑ raw ∈ L1ForPrime m hr k B q,
          if decide ((∑ v : Fin k, raw.2.1 v * boolToZMod (otherPrime m hr q) (y v)) =
              if raw.2.2 then 1 else 0) then
            (-1 : ZMod q.1) ^ (raw.1.card - 1) *
              (((otherPrime m hr q : ZMod q.1) ^ raw.1.card)⁻¹) *
              (if raw.2.2 then (-1 : ZMod q.1) else 1)
          else 0 := by
      rw [← Finset.sum_attach (L1ForPrime m hr k B q)]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hev := baseSymCircuit_evalGate_L1 m hr k B isOr ⟨q, t⟩ x
      change C.evalGate (Sum.inr (Sum.inl ⟨q, t⟩)) x =
        decide ((∑ v : Fin k, t.1.2.1 v * boolToZMod (otherPrime m hr q) (y v)) =
          if t.1.2.2 then 1 else 0) at hev
      rw [hev]
      rfl
    rw [hattach]
    unfold L1ForPrime
    rw [Finset.sum_biUnion]
    · have hpow_eq :
          (∑ d ∈ Finset.Ico 1 (q.1 ^ expNu B q.1),
            ∑ raw ∈ ((Finset.univ : Finset (Fin k)).powersetCard d).biUnion (fun I =>
              (suppVec k I (otherPrime m hr q)).biUnion (fun β =>
                ({false, true} : Finset Bool).image (fun c => (I, β, c)))),
              if decide ((∑ v : Fin k, raw.2.1 v * boolToZMod (otherPrime m hr q) (y v)) =
                  if raw.2.2 then 1 else 0) then
                (-1 : ZMod q.1) ^ (raw.1.card - 1) *
                  (((otherPrime m hr q : ZMod q.1) ^ raw.1.card)⁻¹) *
                  (if raw.2.2 then (-1 : ZMod q.1) else 1)
              else 0) =
          ∑ j ∈ Finset.range (q.1 ^ expNu B q.1 - 1),
            (-1 : ZMod q.1) ^ j *
              (((Finset.univ.filter fun v : Fin k => y v = false).card).choose (j + 1) : ZMod q.1) := by
        refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
        · intro d hd
          rw [Finset.mem_Ico] at hd
          rw [Finset.mem_range]
          omega
        · intro d₁ hd₁ d₂ hd₂ h
          rw [Finset.mem_Ico] at hd₁ hd₂
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro d hd
          rw [Finset.mem_Ico] at hd
          have hd_sub : d - 1 + 1 = d := by omega
          rw [hd_sub, Finset.sum_biUnion]
          · trans (-1 : ZMod q.1) ^ (d - 1) *
              ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard d,
                if (∀ v ∈ I, y v = false) then (1 : ZMod q.1) else 0
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun I hI => ?_
              have hId : I.card = d := (Finset.mem_powersetCard.mp hI).2
              rw [Finset.sum_biUnion]
              · rw [← zp_zq_subset_all_false (otherPrime_ne m hr q) I y, hId]
                rw [← mul_assoc, Finset.mul_sum]
                refine Finset.sum_congr rfl fun β _ => ?_
                rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)]
                rw [Finset.sum_pair Bool.false_ne_true]
                simp only [hId, decide_eq_true_eq]
                by_cases h0 : (∑ v : Fin k, β v * boolToZMod (otherPrime m hr q) (y v)) = 0 <;>
                by_cases h1 : (∑ v : Fin k, β v * boolToZMod (otherPrime m hr q) (y v)) = 1 <;>
                simp [h0, h1]
              · intro β₁ _ β₂ _ hne
                simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
                rintro _ ⟨c₁, _, rfl⟩ ⟨c₂, _, heq⟩
                exact hne ((Prod.mk.inj (Prod.mk.inj heq).2).1).symm
            · rw [sum_powersetCard_all_false]
          · intro I₁ _ I₂ _ hne
            simp only [Function.onFun, Finset.disjoint_left, Finset.mem_biUnion, Finset.mem_image]
            rintro _ ⟨β₁, _, c₁, _, rfl⟩ ⟨β₂, _, c₂, _, heq⟩
            exact hne ((Prod.mk.inj heq).1).symm
      rw [hpow_eq, alt_binomial_mod_prime_pow hq_prime (by simp [expNu])]
    · intro d₁ _ d₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_biUnion,
        Finset.mem_powersetCard, Finset.mem_image]
      rintro _ ⟨I₁, ⟨_, hI₁⟩, β₁, _, c₁, _, rfl⟩ ⟨I₂, ⟨_, hI₂⟩, β₂, _, c₂, _, heq⟩
      have hIeq : I₁ = I₂ := ((Prod.mk.inj heq).1).symm
      exact hne (hI₁.symm.trans (hIeq ▸ hI₂))
  rw [hroot_sum]
  let a (q : ℕ) : ZMod q :=
    if q ^ expNu B q ∣ (Finset.univ.filter fun v : Fin k => y v = false).card
    then (0 : ZMod q) else 1
  have hattach_root :
      (∑ q ∈ m.primeFactors.attach,
        (((m / q.1) *
          (if q.1 ^ expNu B q.1 ∣ (Finset.univ.filter fun v : Fin k => y v = false).card
           then (0 : ZMod q.1) else 1).val : ℕ) : ZMod m)) =
      ∑ q ∈ m.primeFactors, (((m / q) * (a q).val : ℕ) : ZMod m) :=
    Finset.sum_attach m.primeFactors (fun q => (((m / q) * (a q).val : ℕ) : ZMod m))
  rw [hattach_root]
  -- Show `(∑ q ∈ m.primeFactors, ...) = 0 ↔ ∀ v : Fin k, y v = true`
  have hzero_iff :
      (∑ q ∈ m.primeFactors, (((m / q) * (a q).val : ℕ) : ZMod m)) = 0 ↔
        (∀ v : Fin k, y v = true) := by
    rw [crt_prime_sum_eq_zero_iff (by omega)]
    set z := (Finset.univ.filter fun v : Fin k => y v = false).card
    have ha_zero_iff : (∀ q ∈ m.primeFactors, a q = 0) ↔
        (∀ q ∈ m.primeFactors, q ^ expNu B q ∣ z) := by
      constructor
      · intro hall q hq
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
        have : Fact q.Prime := ⟨hq_prime⟩
        have h0 := hall q hq
        dsimp only [a] at h0
        by_contra hndvd
        rw [ite_eq_right_iff.mpr (fun h => absurd h hndvd)] at h0
        exact one_ne_zero h0
      · intro hall q hq
        dsimp only [a]
        exact ite_eq_left_iff.mpr (fun h => absurd (hall q hq) h)
    rw [ha_zero_iff]
    constructor
    · intro hall_dvd
      have hprod_dvd : (∏ q ∈ m.primeFactors, q ^ expNu B q) ∣ z :=
        prod_prime_pow_dvd_of_forall_dvd (fun q hq => Nat.prime_of_mem_primeFactors hq) hall_dvd
      have hB_le_prod : B ^ m.primeFactors.card ≤ ∏ q ∈ m.primeFactors, q ^ expNu B q := by
        calc
          B ^ m.primeFactors.card = ∏ _q ∈ m.primeFactors, B := by simp
          _ ≤ ∏ q ∈ m.primeFactors, q ^ expNu B q :=
            Finset.prod_le_prod fun q hq =>
              le_of_lt (lt_pow_expNu (Nat.prime_of_mem_primeFactors hq))
      have hz_le_k : z ≤ k := by
        calc
          z ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
          _ = k := by simp
      have hz_lt : z < ∏ q ∈ m.primeFactors, q ^ expNu B q :=
        lt_of_le_of_lt hz_le_k (lt_of_lt_of_le hkB hB_le_prod)
      have hz0 : z = 0 := Nat.eq_zero_of_dvd_of_lt hprod_dvd hz_lt
      have hemp : (Finset.univ.filter fun v : Fin k => y v = false) = ∅ :=
        Finset.card_eq_zero.mp hz0
      intro v
      cases hyv : y v
      · have : v ∈ (Finset.univ.filter fun v : Fin k => y v = false) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hyv⟩
        rw [hemp] at this
        cases this
      · rfl
    · intro hall_true
      have hz0 : z = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ hyv
        rw [hall_true v] at hyv
        cases hyv
      rw [hz0]
      exact fun _ _ => dvd_zero _
  let S_root := ∑ q ∈ m.primeFactors, (((m / q) * (a q).val : ℕ) : ZMod m)
  cases isOr
  · dsimp only [y] at hzero_iff
    simp only [Bool.false_eq_true, ↓reduceIte] at hzero_iff ⊢
    unfold boolAnd
    have hacc : (S_root ∈ C.accept C.root) ↔ S_root = 0 := by
      change (S_root ∈ ({0} : Finset (ZMod m))) ↔ S_root = 0
      simp
    exact decide_congr (hacc.trans hzero_iff)
  · dsimp only [y] at hzero_iff
    simp only [↓reduceIte] at hzero_iff ⊢
    unfold boolOr
    have hacc : (S_root ∈ C.accept C.root) ↔ S_root ≠ 0 := by
      change (S_root ∈ (Finset.univ.erase (0 : ZMod m))) ↔ S_root ≠ 0
      simp
    have hor_iff : (∃ v : Fin k, x v = true) ↔ ¬ (∀ v : Fin k, (!x v) = true) := by
      constructor
      · rintro ⟨v, hv⟩ hall
        have := hall v
        simp [hv] at this
      · intro hnot
        by_contra hno
        apply hnot
        intro v
        cases hxv : x v
        · rfl
        · exact False.elim (hno ⟨v, hxv⟩)
    exact decide_congr (hacc.trans ((not_congr hzero_iff).trans hor_iff.symm))

private theorem choose_le_pow (k d : ℕ) : k.choose d ≤ k ^ d := by
  induction k generalizing d with
  | zero =>
    cases d <;> simp
  | succ k ih =>
    cases d with
    | zero => simp
    | succ d =>
      rw [Nat.choose_succ_succ]
      calc
        k.choose d + k.choose (d + 1) ≤ k ^ d + k ^ (d + 1) :=
          Nat.add_le_add (ih d) (ih (d + 1))
        _ = (k + 1) * k ^ d := by rw [pow_succ']; ring
        _ ≤ (k + 1) * (k + 1) ^ d :=
          Nat.mul_le_mul_left (k + 1) (Nat.pow_le_pow_left (Nat.le_succ k) d)
        _ = (k + 1) ^ (d + 1) := by rw [pow_succ']

private theorem self_le_pow_of_two_le {X : ℕ} (hX : 2 ≤ X) (B : ℕ) : B ≤ X ^ B := by
  induction B with
  | zero => simp
  | succ B ih =>
    rcases B with _ | B
    · simp; omega
    · calc
        B + 1 + 1 ≤ 2 * (B + 1) := by omega
        _ ≤ X * X ^ (B + 1) := Nat.mul_le_mul hX ih
        _ = X ^ (B + 1 + 1) := by rw [← pow_succ']

private theorem card_L1Gate_le (m : ℕ) (hr : 2 ≤ m.primeFactors.card)
    (k B : ℕ) (hk : 1 ≤ k) (hB : 1 ≤ B) :
    Fintype.card (L1Gate m hr k B) ≤ 2 * m ^ 2 * B * (m * k) ^ (m * B) := by
  have hm6 : 6 ≤ m := six_le_of_two_le_primeFactors hr
  rw [Fintype.card_sigma]
  have hper_q : ∀ q : { q : ℕ // q ∈ m.primeFactors },
      (L1ForPrime m hr k B q).card ≤ (m * B) * (2 * (m * k) ^ (m * B)) := by
    intro q
    have hq_prime : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
    have hq_le_m : q.1 ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors q.2)
    have hp_le_m : otherPrime m hr q ≤ m :=
      Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors (otherPrime_mem m hr q))
    have hpow_le_mB : q.1 ^ expNu B q.1 ≤ m * B :=
      le_trans (pow_expNu_le hq_prime hB) (Nat.mul_le_mul_right B hq_le_m)
    unfold L1ForPrime
    calc
      ((Finset.Ico 1 (q.1 ^ expNu B q.1)).biUnion _).card ≤
          ∑ d ∈ Finset.Ico 1 (q.1 ^ expNu B q.1),
            (((Finset.univ : Finset (Fin k)).powersetCard d).biUnion fun I =>
              (suppVec k I (otherPrime m hr q)).biUnion fun β =>
                ({false, true} : Finset Bool).image fun c => (I, β, c)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ Finset.Ico 1 (q.1 ^ expNu B q.1), (2 * (m * k) ^ (m * B)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_lt : d < q.1 ^ expNu B q.1 := (Finset.mem_Ico.mp hd).2
        have hd_le_mB : d ≤ m * B := le_trans (le_of_lt hd_lt) hpow_le_mB
        calc
          (((Finset.univ : Finset (Fin k)).powersetCard d).biUnion _).card ≤
              ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard d,
                ((suppVec k I (otherPrime m hr q)).biUnion fun β =>
                  ({false, true} : Finset Bool).image fun c => (I, β, c)).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _I ∈ (Finset.univ : Finset (Fin k)).powersetCard d, (2 * m ^ d) := by
            refine Finset.sum_le_sum fun I hI => ?_
            have hId : I.card = d := (Finset.mem_powersetCard.mp hI).2
            calc
              ((suppVec k I (otherPrime m hr q)).biUnion _).card ≤
                  ∑ β ∈ suppVec k I (otherPrime m hr q),
                    (({false, true} : Finset Bool).image fun c => (I, β, c)).card :=
                Finset.card_biUnion_le
              _ ≤ ∑ _β ∈ suppVec k I (otherPrime m hr q), 2 := by
                refine Finset.sum_le_sum fun β _ => ?_
                exact le_trans Finset.card_image_le (by decide)
              _ = (otherPrime m hr q) ^ d * 2 := by
                rw [Finset.sum_const, card_suppVec, hId, smul_eq_mul]
              _ ≤ 2 * m ^ d := by
                rw [mul_comm]
                exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hp_le_m d)
          _ = k.choose d * (2 * m ^ d) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
          _ ≤ k ^ d * (2 * m ^ d) := Nat.mul_le_mul_right _ (choose_le_pow k d)
          _ = 2 * (m * k) ^ d := by rw [mul_pow]; ring
          _ ≤ 2 * (m * k) ^ (m * B) :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (Nat.mul_pos (by omega) hk) hd_le_mB)
      _ = (Finset.Ico 1 (q.1 ^ expNu B q.1)).card * (2 * (m * k) ^ (m * B)) := by
        rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (m * B) * (2 * (m * k) ^ (m * B)) := by
        refine Nat.mul_le_mul_right _ ?_
        rw [Nat.card_Ico]
        omega
  have hpf_le_m : m.primeFactors.card ≤ m := by
    have hsub : m.primeFactors ⊆ Finset.Ico 1 (m + 1) := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hle := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
      exact Finset.mem_Ico.mpr ⟨hqp.pos, by omega⟩
    calc
      m.primeFactors.card ≤ (Finset.Ico 1 (m + 1)).card := Finset.card_le_card hsub
      _ = m := by rw [Nat.card_Ico]; omega
  calc
    (∑ q : { q : ℕ // q ∈ m.primeFactors }, Fintype.card { t // t ∈ L1ForPrime m hr k B q }) =
        ∑ q : { q : ℕ // q ∈ m.primeFactors }, (L1ForPrime m hr k B q).card := by
      refine Finset.sum_congr rfl fun q _ => Fintype.card_coe _
    _ ≤ ∑ _q : { q : ℕ // q ∈ m.primeFactors }, ((m * B) * (2 * (m * k) ^ (m * B))) :=
      Finset.sum_le_sum fun q _ => hper_q q
    _ = m.primeFactors.card * ((m * B) * (2 * (m * k) ^ (m * B))) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    _ ≤ m * ((m * B) * (2 * (m * k) ^ (m * B))) :=
      Nat.mul_le_mul_right _ hpf_le_m
    _ = 2 * m ^ 2 * B * (m * k) ^ (m * B) := by ring

private theorem baseSymCircuit_size_le (m : ℕ) (hr : 2 ≤ m.primeFactors.card)
    (k B : ℕ) (hk : 1 ≤ k) (hB : 1 ≤ B) (isOr : Bool) :
    (baseSymCircuit m hr k B isOr).size ≤ (2 * m * k + 2) ^ ((m + 2) * B + 5) := by
  have hm6 : 6 ≤ m := six_le_of_two_le_primeFactors hr
  have : NeZero m := ⟨by omega⟩
  let C := baseSymCircuit m hr k B isOr
  set L := Fintype.card (L1Gate m hr k B)
  have hgates : C.numGates = k + (L + 1) := by
    unfold ModCircuit.numGates
    change Fintype.card (Fin k ⊕ L1Gate m hr k B ⊕ Unit) = k + (L + 1)
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  have hwires : C.numWires ≤ L * (k * m + m) := by
    unfold ModCircuit.numWires
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hL_in :
        (∑ v : Fin k, ∑ g : C.Gate, C.wire (Sum.inl v) g) ≤ k * (L * m) := by
      calc
        (∑ v : Fin k, ∑ g : C.Gate, C.wire (Sum.inl v) g) ≤
            ∑ _v : Fin k, (L * m) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          have h0a : (∑ u : Fin k, C.wire (Sum.inl v) (Sum.inl u)) = 0 :=
            Finset.sum_eq_zero fun _ _ => rfl
          have h0b : (∑ u : Unit, C.wire (Sum.inl v) (Sum.inr (Sum.inr u))) = 0 :=
            Finset.sum_eq_zero fun u _ => by cases u; rfl
          rw [h0a, h0b, zero_add, add_zero]
          calc
            (∑ l : L1Gate m hr k B, C.wire (Sum.inl v) (Sum.inr (Sum.inl l))) ≤
                ∑ _l : L1Gate m hr k B, m := by
              refine Finset.sum_le_sum fun l _ => ?_
              dsimp [C, baseSymCircuit]
              by_cases hv : v ∈ l.2.1.1
              · simp only [hv, ↓reduceIte]; exact nonZeroMod_le _
              · simp [hv]
            _ = L * m := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = k * (L * m) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hM_in :
        (∑ l : L1Gate m hr k B, ∑ g : C.Gate, C.wire (Sum.inr (Sum.inl l)) g) ≤ L * m := by
      calc
        (∑ l : L1Gate m hr k B, ∑ g : C.Gate, C.wire (Sum.inr (Sum.inl l)) g) ≤
            ∑ _l : L1Gate m hr k B, m := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          have h0a : (∑ u : Fin k, C.wire (Sum.inr (Sum.inl l)) (Sum.inl u)) = 0 :=
            Finset.sum_eq_zero fun _ _ => rfl
          have h0b : (∑ l' : L1Gate m hr k B,
              C.wire (Sum.inr (Sum.inl l)) (Sum.inr (Sum.inl l'))) = 0 :=
            Finset.sum_eq_zero fun _ _ => rfl
          rw [h0a, h0b, zero_add, zero_add, Fintype.sum_unique]
          dsimp [C, baseSymCircuit]
          exact nonZeroMod_le _
        _ = L * m := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hR_in :
        (∑ u : Unit, ∑ g : C.Gate, C.wire (Sum.inr (Sum.inr u)) g) = 0 := by
      rw [Fintype.sum_unique]
      refine Finset.sum_eq_zero fun g _ => ?_
      cases g with
      | inl _ => rfl
      | inr r => cases r <;> rfl
    rw [hR_in, add_zero]
    linarith
  set X := 2 * m * k + 2 with hX_def
  have hX_ge2 : 2 ≤ X := by omega
  have hL_le : L ≤ 2 * m ^ 2 * B * (m * k) ^ (m * B) := card_L1Gate_le m hr k B hk hB
  have h2m_le : 2 * m ≤ X := by nlinarith [hX_def]
  have hm_le : m ≤ X := by nlinarith [hX_def]
  have hB_le : B ≤ X ^ B := self_le_pow_of_two_le hX_ge2 B
  have hmk_le : (m * k) ^ (m * B) ≤ X ^ (m * B) :=
    Nat.pow_le_pow_left (by nlinarith [hX_def]) (m * B)
  have hfactor_le : k * m + m + 1 ≤ X := by nlinarith [hX_def]
  have hL_pow : L ≤ X ^ ((m + 1) * B + 2) := by
    calc
      L ≤ (2 * m) * m * B * (m * k) ^ (m * B) := by
        linarith [show 2 * m ^ 2 * B = (2 * m) * m * B by ring]
      _ ≤ (X * X) * X ^ B * X ^ (m * B) := by
        refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2m_le hm_le) hB_le) hmk_le
      _ = X ^ ((m + 1) * B + 2) := by
        have hexp : (m + 1) * B + 2 = 2 + B + m * B := by ring
        rw [hexp, pow_add, pow_add]
        ring
  have h1_le_pow : 1 ≤ X ^ ((m + 1) * B + 3) := Nat.one_le_pow _ X (by omega)
  calc
    C.size = C.numGates + C.numWires := rfl
    _ ≤ (k + (L + 1)) + L * (k * m + m) := Nat.add_le_add (le_of_eq hgates) hwires
    _ = (k + 1) + L * (k * m + m + 1) := by ring
    _ ≤ X + X ^ ((m + 1) * B + 2) * X :=
      Nat.add_le_add (by nlinarith [hX_def]) (Nat.mul_le_mul hL_pow hfactor_le)
    _ = X * 1 + X ^ ((m + 1) * B + 3) := by rw [← pow_succ, mul_one]
    _ ≤ X * X ^ ((m + 1) * B + 3) + X ^ ((m + 1) * B + 3) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left X h1_le_pow) _
    _ = (X + 1) * X ^ ((m + 1) * B + 3) := by ring
    _ ≤ (X * X) * X ^ ((m + 1) * B + 3) := by
      refine Nat.mul_le_mul_right _ ?_
      nlinarith [hX_def]
    _ = X ^ ((m + 1) * B + 5) := by
      have hexp : (m + 1) * B + 5 = 2 + ((m + 1) * B + 3) := by ring
      rw [hexp, pow_add]
      ring
    _ ≤ X ^ ((m + 2) * B + 5) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)

/-! ### Block 4: Recursive block composition and depth-`2h` nested symmetric upper bounds -/

@[reducible] private def reindexModCircuit {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {m : ℕ} (e : α ≃ β) (C : ModCircuit β m) : ModCircuit α m where
  Gate := C.Gate
  instFintypeGate := C.instFintypeGate
  instDecidableEqGate := C.instDecidableEqGate
  inputGate := e.toEmbedding.trans C.inputGate
  root := C.root
  wire := C.wire
  accept := C.accept
  input_no_in i h := C.input_no_in (e i) h
  level := C.level
  wire_lt_level := C.wire_lt_level

private theorem reindexModCircuit_depth_eq {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {m : ℕ} (e : α ≃ β) (C : ModCircuit β m) :
    (reindexModCircuit e C).depth = C.depth := by
  suffices hgd : ∀ g : C.Gate, (reindexModCircuit e C).gateDepth g = C.gateDepth g from
    hgd C.root
  intro g
  induction hn : C.level g using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    conv_lhs => rw [ModCircuit.gateDepth]
    conv_rhs => rw [ModCircuit.gateDepth]
    refine Finset.sup_congr rfl fun h _ => ?_
    have hw : 0 < C.wire h.1 g := (Finset.mem_filter.mp h.2).2
    have hlt : C.level h.1 < n := by rw [← hn]; exact C.wire_lt_level h.1 g hw
    rw [ih (C.level h.1) hlt h.1 rfl]

private theorem reindexModCircuit_hasNoConstantSources {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {m : ℕ} (e : α ≃ β) {C : ModCircuit β m} (hC : C.HasNoConstantSources) :
    (reindexModCircuit e C).HasNoConstantSources := by
  intro g hg
  refine hC g fun j hj => ?_
  exact hg (e.symm j) (by change C.inputGate (e (e.symm j)) = g; rwa [e.apply_symm_apply])

private theorem reindexModCircuit_isSymmetric_of_top {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {m : ℕ} (e : α ≃ β) {C : ModCircuit β m} (hsym : C.IsSymmetric ⊤)
    (Γ : Subgroup (Equiv.Perm α)) :
    (reindexModCircuit e C).IsSymmetric Γ := by
  intro π _
  let π' : Equiv.Perm β := e.symm.trans (π.trans e)
  obtain ⟨σ, hσ⟩ := hsym π' trivial
  refine ⟨σ, ?_⟩
  refine
    { map_input := fun i => by
        change σ (C.inputGate (e i)) = C.inputGate (e (π i))
        rw [hσ.map_input (e i)]
        simp [π']
      map_root := hσ.map_root
      map_accept := fun g hg =>
        hσ.map_accept g fun j hj =>
          hg (e.symm j) (by change C.inputGate (e (e.symm j)) = g; rwa [e.apply_symm_apply])
      map_wire := hσ.map_wire }

private theorem reindexModCircuit_eval {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {m : ℕ} (e : α ≃ β) (C : ModCircuit β m) (x : α → Bool) :
    (reindexModCircuit e C).eval x = C.eval (fun j => x (e.symm j)) := by
  suffices hev : ∀ g : C.Gate,
      (reindexModCircuit e C).evalGate g x = C.evalGate g (fun j => x (e.symm j)) from
    hev C.root
  intro g
  induction hn : C.level g using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    by_cases hx : ∃ i : α, (reindexModCircuit e C).inputGate i = g
    · obtain ⟨i, rfl⟩ := hx
      rw [(reindexModCircuit e C).evalGate_inputGate i x]
      change x i = C.evalGate (C.inputGate (e i)) (fun j => x (e.symm j))
      rw [C.evalGate_inputGate, e.symm_apply_apply]
    · have hx_all : ∀ i : α, (reindexModCircuit e C).inputGate i ≠ g := fun i hi => hx ⟨i, hi⟩
      have hy_all : ∀ j : β, C.inputGate j ≠ g := fun j hj =>
        hx_all (e.symm j) (by change C.inputGate (e (e.symm j)) = g; rwa [e.apply_symm_apply])
      rw [(reindexModCircuit e C).evalGate_internal hx_all x, C.evalGate_internal hy_all]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      change (C.wire h g : ZMod m) * _ = _
      by_cases hw0 : C.wire h g = 0
      · simp [hw0]
      · have hlt : C.level h < n := by
          rw [← hn]; exact C.wire_lt_level h g (Nat.pos_of_ne_zero hw0)
        rw [ih (C.level h) hlt h rfl]

@[reducible] private noncomputable def compBlock {α : Type} [Fintype α] [DecidableEq α]
    {k₁ m : ℕ} (C_top : ModCircuit α m) (htop_root : ∀ u : α, C_top.inputGate u ≠ C_top.root)
    (C_bot : ModCircuit (Fin k₁) m) : ModCircuit (α × Fin k₁) m where
  Gate := { g : C_top.Gate // ∀ u : α, C_top.inputGate u ≠ g } ⊕ (α × C_bot.Gate)
  instDecidableEqGate := Classical.decEq _
  inputGate :=
    { toFun := fun p => Sum.inr (p.1, C_bot.inputGate p.2)
      inj' := by
        rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
        have h' := Prod.mk.inj (Sum.inr.inj h)
        exact Prod.ext h'.1 (C_bot.inputGate.injective h'.2) }
  root := Sum.inl ⟨C_top.root, htop_root⟩
  wire h g :=
    match h, g with
    | Sum.inl h₁, Sum.inl g₁ => C_top.wire h₁.1 g₁.1
    | Sum.inr (u, h_bot), Sum.inl g₁ =>
      if h_bot = C_bot.root then C_top.wire (C_top.inputGate u) g₁.1 else 0
    | Sum.inr (u₁, h_bot), Sum.inr (u₂, g_bot) =>
      if u₁ = u₂ then C_bot.wire h_bot g_bot else 0
    | Sum.inl _, Sum.inr _ => 0
  accept g :=
    match g with
    | Sum.inl g₁ => C_top.accept g₁.1
    | Sum.inr (_, g_bot) => C_bot.accept g_bot
  input_no_in p h := by
    rcases p with ⟨u, v⟩
    cases h with
    | inl _ => rfl
    | inr q =>
      rcases q with ⟨u', h_bot⟩
      change (if u' = u then C_bot.wire h_bot (C_bot.inputGate v) else 0) = 0
      rw [C_bot.input_no_in v h_bot, ite_self]
  level g :=
    let L_bot := (Finset.univ : Finset C_bot.Gate).sup C_bot.level + 1
    match g with
    | Sum.inr (_, g_bot) => C_bot.level g_bot
    | Sum.inl g₁ => L_bot + C_top.level g₁.1
  wire_lt_level h g hw := by
    cases h with
    | inl h₁ =>
      cases g with
      | inl g₁ =>
        dsimp at hw ⊢
        have := C_top.wire_lt_level h₁.1 g₁.1 hw
        omega
      | inr _ => simp at hw
    | inr p =>
      rcases p with ⟨u₁, h_bot⟩
      cases g with
      | inl g₁ =>
        dsimp
        have hle : C_bot.level h_bot ≤ (Finset.univ : Finset C_bot.Gate).sup C_bot.level :=
          Finset.le_sup (Finset.mem_univ h_bot)
        omega
      | inr q =>
        rcases q with ⟨u₂, g_bot⟩
        dsimp at hw ⊢
        by_cases hu : u₁ = u₂
        · simp only [hu, ↓reduceIte] at hw
          exact C_bot.wire_lt_level h_bot g_bot hw
        · simp [hu] at hw

private theorem compBlock_depth_le {α : Type} [Fintype α] [DecidableEq α]
    {k₁ m : ℕ} (C_top : ModCircuit α m) (htop_root : ∀ u : α, C_top.inputGate u ≠ C_top.root)
    (C_bot : ModCircuit (Fin k₁) m) :
    (compBlock C_top htop_root C_bot).depth ≤ C_bot.depth + C_top.depth := by
  let C := compBlock C_top htop_root C_bot
  have hbot_gd : ∀ (u : α) (g_bot : C_bot.Gate),
      C.gateDepth (Sum.inr (u, g_bot)) ≤ C_bot.gateDepth g_bot := by
    intro u g_bot
    induction hn : C_bot.level g_bot using Nat.strong_induction_on generalizing g_bot with
    | _ n ih =>
      conv_lhs => rw [ModCircuit.gateDepth]
      apply Finset.sup_le
      rintro ⟨h, hh⟩ _
      have hw : 0 < C.wire h (Sum.inr (u, g_bot)) := (Finset.mem_filter.mp hh).2
      cases h with
      | inl _ => exact False.elim (Nat.not_lt_zero 0 hw)
      | inr q =>
        rcases q with ⟨u', h_bot⟩
        dsimp [C, compBlock] at hw
        by_cases hu : u' = u
        · subst hu
          simp only [↓reduceIte] at hw
          have hlt : C_bot.level h_bot < n := by
            rw [← hn]; exact C_bot.wire_lt_level h_bot g_bot hw
          have hih := ih (C_bot.level h_bot) hlt h_bot rfl
          exact le_trans (Nat.add_le_add_right hih 1) (C_bot.gateDepth_add_one_le hw)
        · simp [hu] at hw
  have htop_gd : ∀ g₁ : { g : C_top.Gate // ∀ u : α, C_top.inputGate u ≠ g },
      C.gateDepth (Sum.inl g₁) ≤ C_bot.depth + C_top.gateDepth g₁.1 := by
    intro g₁
    induction hn : C_top.level g₁.1 using Nat.strong_induction_on generalizing g₁ with
    | _ n ih =>
      conv_lhs => rw [ModCircuit.gateDepth]
      apply Finset.sup_le
      rintro ⟨h, hh⟩ _
      have hw : 0 < C.wire h (Sum.inl g₁) := (Finset.mem_filter.mp hh).2
      cases h with
      | inl h₁ =>
        dsimp [C, compBlock] at hw
        have hlt : C_top.level h₁.1 < n := by
          rw [← hn]; exact C_top.wire_lt_level h₁.1 g₁.1 hw
        have hih := ih (C_top.level h₁.1) hlt h₁ rfl
        have hstep := C_top.gateDepth_add_one_le hw
        dsimp only
        omega
      | inr q =>
        rcases q with ⟨u, h_bot⟩
        dsimp [C, compBlock] at hw
        by_cases hr : h_bot = C_bot.root
        · subst hr
          simp only [↓reduceIte] at hw
          have h1 : 1 ≤ C_top.gateDepth g₁.1 := by
            have := C_top.gateDepth_add_one_le hw
            omega
          have h2 : C.gateDepth (Sum.inr (u, C_bot.root)) ≤ C_bot.depth :=
            hbot_gd u C_bot.root
          dsimp only
          omega
        · simp [hr] at hw
  exact htop_gd ⟨C_top.root, htop_root⟩

private theorem compBlock_hasNoConstantSources {α : Type} [Fintype α] [DecidableEq α]
    {k₁ m : ℕ} {C_top : ModCircuit α m} (htop_root : ∀ u : α, C_top.inputGate u ≠ C_top.root)
    {C_bot : ModCircuit (Fin k₁) m}
    (htop_ncs : C_top.HasNoConstantSources) (hbot_ncs : C_bot.HasNoConstantSources) :
    (compBlock C_top htop_root C_bot).HasNoConstantSources := by
  intro g hg
  cases g with
  | inl g₁ =>
    obtain ⟨h_top, hw⟩ := htop_ncs g₁.1 g₁.2
    by_cases hin : ∃ u : α, C_top.inputGate u = h_top
    · obtain ⟨u, rfl⟩ := hin
      refine ⟨Sum.inr (u, C_bot.root), ?_⟩
      simpa [compBlock] using hw
    · refine ⟨Sum.inl ⟨h_top, fun u hu => hin ⟨u, hu⟩⟩, ?_⟩
      simpa [compBlock] using hw
  | inr q =>
    rcases q with ⟨u, g_bot⟩
    have hg_bot : ∀ v : Fin k₁, C_bot.inputGate v ≠ g_bot :=
      fun v hv => hg (u, v) (congrArg (fun x => Sum.inr (u, x)) hv)
    obtain ⟨h_bot, hw⟩ := hbot_ncs g_bot hg_bot
    refine ⟨Sum.inr (u, h_bot), ?_⟩
    simpa [compBlock] using hw

private theorem compBlock_isSymmetric {k₁ m : ℕ} {ks' : List ℕ}
    {C_top : ModCircuit (TreeLeaf ks') m}
    (htop_root : ∀ u : TreeLeaf ks', C_top.inputGate u ≠ C_top.root)
    {C_bot : ModCircuit (Fin k₁) m}
    (htop_sym : C_top.IsSymmetric (TreeAut ks'))
    (hbot_sym : C_bot.IsSymmetric ⊤) :
    (compBlock C_top htop_root C_bot).IsSymmetric (TreeAut (k₁ :: ks')) := by
  rintro π ⟨ρ, hρ, τ, rfl⟩
  obtain ⟨σ_top, hσ_top⟩ := htop_sym ρ hρ
  choose σ_bot hσ_bot using fun u : TreeLeaf ks' => hbot_sym (τ u) trivial
  let permTop : Equiv.Perm { g : C_top.Gate // ∀ u, C_top.inputGate u ≠ g } :=
    { toFun := fun ⟨g, hg⟩ => ⟨σ_top g, (hσ_top.not_input_iff g).mpr hg⟩
      invFun := fun ⟨g, hg⟩ => ⟨σ_top.symm g, by
        intro u hu
        have : C_top.inputGate (ρ u) = g := by
          rw [← hσ_top.map_input u, hu, σ_top.apply_symm_apply]
        exact hg (ρ u) this⟩
      left_inv := fun ⟨g, _⟩ => Subtype.ext (σ_top.symm_apply_apply g)
      right_inv := fun ⟨g, _⟩ => Subtype.ext (σ_top.apply_symm_apply g) }
  let permBot : Equiv.Perm (TreeLeaf ks' × C_bot.Gate) :=
    wreathPerm ρ σ_bot
  let σ : Equiv.Perm ((compBlock C_top htop_root C_bot).Gate) :=
    { toFun := fun g =>
        match g with
        | Sum.inl g₁ => Sum.inl (permTop g₁)
        | Sum.inr q => Sum.inr (permBot q)
      invFun := fun g =>
        match g with
        | Sum.inl g₁ => Sum.inl (permTop.symm g₁)
        | Sum.inr q => Sum.inr (permBot.symm q)
      left_inv := fun g => by
        cases g with
        | inl g₁ => exact congrArg Sum.inl (permTop.symm_apply_apply g₁)
        | inr q => exact congrArg Sum.inr (permBot.symm_apply_apply q)
      right_inv := fun g => by
        cases g with
        | inl g₁ => exact congrArg Sum.inl (permTop.apply_symm_apply g₁)
        | inr q => exact congrArg Sum.inr (permBot.apply_symm_apply q) }
  refine ⟨σ, ?_⟩
  refine
    { map_input := fun ⟨u, v⟩ => by
        change Sum.inr (ρ u, σ_bot u (C_bot.inputGate v)) =
          Sum.inr (ρ u, C_bot.inputGate (τ u v))
        rw [(hσ_bot u).map_input v]
      map_root := by
        change Sum.inl (permTop ⟨C_top.root, htop_root⟩) = Sum.inl ⟨C_top.root, htop_root⟩
        exact congrArg Sum.inl (Subtype.ext hσ_top.map_root)
      map_accept := fun g hg => ?_
      map_wire := fun h g => ?_ }
  · cases g with
    | inl g₁ =>
      change C_top.accept (σ_top g₁.1) = C_top.accept g₁.1
      exact hσ_top.map_accept g₁.1 g₁.2
    | inr q =>
      rcases q with ⟨u, g_bot⟩
      have hg_bot : ∀ v : Fin k₁, C_bot.inputGate v ≠ g_bot :=
        fun v hv => hg (u, v) (congrArg (fun x => Sum.inr (u, x)) hv)
      change C_bot.accept (σ_bot u g_bot) = C_bot.accept g_bot
      exact (hσ_bot u).map_accept g_bot hg_bot
  · cases h with
    | inl h₁ =>
      cases g with
      | inl g₁ =>
        change C_top.wire (σ_top h₁.1) (σ_top g₁.1) = C_top.wire h₁.1 g₁.1
        exact hσ_top.map_wire h₁.1 g₁.1
      | inr _ => rfl
    | inr p =>
      rcases p with ⟨u₁, h_bot⟩
      cases g with
      | inl g₁ =>
        change (if σ_bot u₁ h_bot = C_bot.root then C_top.wire (C_top.inputGate (ρ u₁)) (σ_top g₁.1) else 0) =
          (if h_bot = C_bot.root then C_top.wire (C_top.inputGate u₁) g₁.1 else 0)
        have hroot_iff : (σ_bot u₁ h_bot = C_bot.root) ↔ (h_bot = C_bot.root) := by
          constructor
          · intro h; apply (σ_bot u₁).injective; rwa [(hσ_bot u₁).map_root]
          · intro h; rw [h, (hσ_bot u₁).map_root]
        by_cases hr : h_bot = C_bot.root
        · rw [hr, (hσ_bot u₁).map_root]
          simp only [↓reduceIte]
          rw [← hσ_top.map_input u₁, hσ_top.map_wire]
        · have hsr : σ_bot u₁ h_bot ≠ C_bot.root := fun h => hr (hroot_iff.mp h)
          simp only [hr, hsr, ↓reduceIte]
      | inr q =>
        rcases q with ⟨u₂, g_bot⟩
        change (if ρ u₁ = ρ u₂ then C_bot.wire (σ_bot u₁ h_bot) (σ_bot u₂ g_bot) else 0) =
          (if u₁ = u₂ then C_bot.wire h_bot g_bot else 0)
        have hu_iff : (ρ u₁ = ρ u₂) ↔ (u₁ = u₂) := ρ.injective.eq_iff
        by_cases hu : u₁ = u₂
        · subst hu
          simp only [↓reduceIte, (hσ_bot u₁).map_wire h_bot g_bot]
        · have hru : ρ u₁ ≠ ρ u₂ := fun h => hu (hu_iff.mp h)
          simp only [hu, hru, ↓reduceIte]

private theorem compBlock_eval {α : Type} [Fintype α] [DecidableEq α]
    {k₁ m : ℕ} (C_top : ModCircuit α m) (htop_root : ∀ u : α, C_top.inputGate u ≠ C_top.root)
    (C_bot : ModCircuit (Fin k₁) m) (x : α × Fin k₁ → Bool) :
    (compBlock C_top htop_root C_bot).eval x =
      C_top.eval (fun u : α => C_bot.eval (fun v : Fin k₁ => x (u, v))) := by
  let C := compBlock C_top htop_root C_bot
  have hbot_ev : ∀ (u : α) (g_bot : C_bot.Gate),
      C.evalGate (Sum.inr (u, g_bot)) x = C_bot.evalGate g_bot (fun v => x (u, v)) := by
    intro u g_bot
    induction hn : C_bot.level g_bot using Nat.strong_induction_on generalizing g_bot with
    | _ n ih =>
      by_cases hv : ∃ v : Fin k₁, C_bot.inputGate v = g_bot
      · obtain ⟨v, rfl⟩ := hv
        have h1 : C.evalGate (C.inputGate (u, v)) x = x (u, v) := C.evalGate_inputGate (u, v) x
        rw [C_bot.evalGate_inputGate]
        exact h1
      · have hv_all : ∀ v : Fin k₁, C_bot.inputGate v ≠ g_bot := fun v h => hv ⟨v, h⟩
        have hp_all : ∀ p : α × Fin k₁, C.inputGate p ≠ Sum.inr (u, g_bot) := by
          rintro ⟨u', v⟩ h
          have h' := Prod.mk.inj (Sum.inr.inj h)
          exact hv_all v h'.2
        rw [C.evalGate_internal hp_all x, C_bot.evalGate_internal hv_all]
        dsimp [C, compBlock]
        congr 1; congr 1
        rw [Fintype.sum_sum_type]
        have hL0 :
            (∑ h₁ : { g : C_top.Gate // ∀ u, C_top.inputGate u ≠ g },
              (C.wire (Sum.inl h₁) (Sum.inr (u, g_bot)) : ZMod m) *
                (if C.evalGate (Sum.inl h₁) x then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun _ _ => by simp [C, compBlock]
        rw [hL0, zero_add, Fintype.sum_prod_type]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
        have hother0 :
            (∑ u' ∈ Finset.univ.erase u,
              ∑ h_bot : C_bot.Gate,
                (C.wire (Sum.inr (u', h_bot)) (Sum.inr (u, g_bot)) : ZMod m) *
                  (if C.evalGate (Sum.inr (u', h_bot)) x then 1 else 0)) = 0 := by
          refine Finset.sum_eq_zero fun u' hu' => Finset.sum_eq_zero fun h_bot _ => ?_
          have hne : u' ≠ u := (Finset.mem_erase.mp hu').1
          dsimp [C, compBlock]
          simp [hne]
        rw [hother0, add_zero]
        refine Finset.sum_congr rfl fun h_bot _ => ?_
        dsimp [C, compBlock]
        simp only [↓reduceIte]
        by_cases hw0 : C_bot.wire h_bot g_bot = 0
        · simp [hw0]
        · have hlt : C_bot.level h_bot < n := by
            rw [← hn]; exact C_bot.wire_lt_level h_bot g_bot (Nat.pos_of_ne_zero hw0)
          rw [ih (C_bot.level h_bot) hlt h_bot rfl]
  let y (u : α) : Bool := C_bot.eval (fun v => x (u, v))
  have htop_ev : ∀ g₁ : { g : C_top.Gate // ∀ u, C_top.inputGate u ≠ g },
      C.evalGate (Sum.inl g₁) x = C_top.evalGate g₁.1 y := by
    intro g₁
    induction hn : C_top.level g₁.1 using Nat.strong_induction_on generalizing g₁ with
    | _ n ih =>
      have hp_all : ∀ p : α × Fin k₁, C.inputGate p ≠ Sum.inl g₁ := by
        intro p h; cases h
      rw [C.evalGate_internal hp_all x, C_top.evalGate_internal g₁.2 y]
      have hsum :
          (∑ h : C.Gate,
            (C.wire h (Sum.inl g₁) : ZMod m) * (if C.evalGate h x then 1 else 0)) =
          (∑ h : C_top.Gate,
            (C_top.wire h g₁.1 : ZMod m) * (if C_top.evalGate h y then 1 else 0)) := by
        rw [Fintype.sum_sum_type]
        conv_rhs =>
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun h : C_top.Gate => ∃ u : α, C_top.inputGate u = h)]
        rw [add_comm]
        congr 1
        · -- Input wires of `C_top` match `(u, C_bot.root)` wires
          rw [Fintype.sum_prod_type]
          have hcollapse : ∀ u : α,
              (∑ h_bot : C_bot.Gate,
                (C.wire (Sum.inr (u, h_bot)) (Sum.inl g₁) : ZMod m) *
                  (if C.evalGate (Sum.inr (u, h_bot)) x then 1 else 0)) =
              (C_top.wire (C_top.inputGate u) g₁.1 : ZMod m) * (if y u then 1 else 0) := by
            intro u
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ C_bot.root)]
            have h0 :
                (∑ h_bot ∈ Finset.univ.erase C_bot.root,
                  (C.wire (Sum.inr (u, h_bot)) (Sum.inl g₁) : ZMod m) *
                    (if C.evalGate (Sum.inr (u, h_bot)) x then 1 else 0)) = 0 := by
              refine Finset.sum_eq_zero fun h_bot hh => ?_
              have hne : h_bot ≠ C_bot.root := (Finset.mem_erase.mp hh).1
              have hw0 : C.wire (Sum.inr (u, h_bot)) (Sum.inl g₁) = 0 := by
                change (if h_bot = C_bot.root then C_top.wire (C_top.inputGate u) g₁.1 else 0) = 0
                simp [hne]
              simp [hw0]
            rw [h0, add_zero]
            have hw_root : C.wire (Sum.inr (u, C_bot.root)) (Sum.inl g₁) =
                C_top.wire (C_top.inputGate u) g₁.1 := by
              change (if C_bot.root = C_bot.root then C_top.wire (C_top.inputGate u) g₁.1 else 0) = _
              simp
            rw [hw_root, hbot_ev u C_bot.root]
            rfl
          simp only [hcollapse]
          refine Finset.sum_bij (fun u _ => C_top.inputGate u) ?_ ?_ ?_ ?_
          · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, rfl⟩⟩
          · intro u₁ _ u₂ _ h; exact C_top.inputGate.injective h
          · intro h hh
            obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hh).2
            exact ⟨u, Finset.mem_univ u, rfl⟩
          · intro u _
            rw [C_top.evalGate_inputGate]
        · -- Internal wires of `C_top`
          refine Finset.sum_bij (fun h₁ _ => h₁.1) ?_ ?_ ?_ ?_
          · intro h₁ _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨u, hu⟩ => h₁.2 u hu⟩
          · intro h₁ _ h₂ _ h; exact Subtype.ext h
          · intro h hh
            exact ⟨⟨h, fun u hu => (Finset.mem_filter.mp hh).2 ⟨u, hu⟩⟩, Finset.mem_univ _, rfl⟩
          · intro h₁ _
            have hw_int : C.wire (Sum.inl h₁) (Sum.inl g₁) = C_top.wire h₁.1 g₁.1 := rfl
            rw [hw_int]
            by_cases hw0 : C_top.wire h₁.1 g₁.1 = 0
            · simp [hw0]
            · have hlt : C_top.level h₁.1 < n := by
                rw [← hn]; exact C_top.wire_lt_level h₁.1 g₁.1 (Nat.pos_of_ne_zero hw0)
              rw [ih (C_top.level h₁.1) hlt h₁ rfl]
      change decide (_ ∈ C_top.accept g₁.1) = decide (_ ∈ C_top.accept g₁.1)
      rw [hsum]
  exact htop_ev ⟨C_top.root, htop_root⟩

private theorem compBlock_size_le {α : Type} [Fintype α] [DecidableEq α]
    {k₁ m : ℕ} (C_top : ModCircuit α m) (htop_root : ∀ u : α, C_top.inputGate u ≠ C_top.root)
    (C_bot : ModCircuit (Fin k₁) m) :
    (compBlock C_top htop_root C_bot).size ≤
      C_top.size + Fintype.card α * C_bot.size := by
  let C := compBlock C_top htop_root C_bot
  have hgates : C.numGates ≤ C_top.numGates + Fintype.card α * C_bot.numGates := by
    unfold ModCircuit.numGates
    change Fintype.card ({ g : C_top.Gate // ∀ u, C_top.inputGate u ≠ g } ⊕ (α × C_bot.Gate)) ≤ _
    rw [Fintype.card_sum, Fintype.card_prod]
    exact Nat.add_le_add_right (Fintype.card_subtype_le _) _
  have hwires : C.numWires ≤ C_top.numWires + Fintype.card α * C_bot.numWires := by
    unfold ModCircuit.numWires
    rw [Fintype.sum_sum_type]
    have hL :
        (∑ h₁ : { g : C_top.Gate // ∀ u, C_top.inputGate u ≠ g },
          ∑ g : C.Gate, C.wire (Sum.inl h₁) g) =
        ∑ h₁ : { g : C_top.Gate // ∀ u, C_top.inputGate u ≠ g },
          ∑ g₁ : { g : C_top.Gate // ∀ u, C_top.inputGate u ≠ g }, C_top.wire h₁.1 g₁.1 := by
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Fintype.sum_sum_type]
      have h0 : (∑ q : α × C_bot.Gate, C.wire (Sum.inl h₁) (Sum.inr q)) = 0 :=
        Finset.sum_eq_zero fun _ _ => rfl
      rw [h0, add_zero]
    have hR :
        (∑ p : α × C_bot.Gate, ∑ g : C.Gate, C.wire (Sum.inr p) g) =
        (∑ u : α,
          ∑ g₁ : { g : C_top.Gate // ∀ u, C_top.inputGate u ≠ g },
            C_top.wire (C_top.inputGate u) g₁.1) +
        Fintype.card α * C_bot.numWires := by
      rw [Fintype.sum_prod_type]
      have hsplit : ∀ u : α,
          (∑ h_bot : C_bot.Gate, ∑ g : C.Gate, C.wire (Sum.inr (u, h_bot)) g) =
          (∑ g₁ : { g : C_top.Gate // ∀ u, C_top.inputGate u ≠ g },
            C_top.wire (C_top.inputGate u) g₁.1) +
          C_bot.numWires := by
        intro u
        have hg_split : ∀ h_bot : C_bot.Gate,
            (∑ g : C.Gate, C.wire (Sum.inr (u, h_bot)) g) =
            (if h_bot = C_bot.root then
              ∑ g₁ : { g : C_top.Gate // ∀ u, C_top.inputGate u ≠ g },
                C_top.wire (C_top.inputGate u) g₁.1
             else 0) +
            ∑ g_bot : C_bot.Gate, C_bot.wire h_bot g_bot := by
          intro h_bot
          rw [Fintype.sum_sum_type]
          congr 1
          · by_cases hr : h_bot = C_bot.root
            · subst hr
              simp only [↓reduceIte]
              refine Finset.sum_congr rfl fun g₁ _ => ?_
              change (if C_bot.root = C_bot.root then C_top.wire (C_top.inputGate u) g₁.1 else 0) = _
              simp
            · simp only [hr, ↓reduceIte]
              refine Finset.sum_eq_zero fun g₁ _ => ?_
              change (if h_bot = C_bot.root then C_top.wire (C_top.inputGate u) g₁.1 else 0) = 0
              simp [hr]
          · rw [Fintype.sum_prod_type, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
            have h0 :
                (∑ u' ∈ Finset.univ.erase u,
                  ∑ g_bot : C_bot.Gate, C.wire (Sum.inr (u, h_bot)) (Sum.inr (u', g_bot))) = 0 := by
              refine Finset.sum_eq_zero fun u' hu' => Finset.sum_eq_zero fun g_bot _ => ?_
              have hne : u ≠ u' := Ne.symm (Finset.mem_erase.mp hu').1
              change (if u = u' then C_bot.wire h_bot g_bot else 0) = 0
              simp [hne]
            rw [h0, add_zero]
            refine Finset.sum_congr rfl fun g_bot _ => ?_
            change (if u = u then C_bot.wire h_bot g_bot else 0) = _
            simp
        simp only [hg_split]
        rw [Finset.sum_add_distrib]
        congr 1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ C_bot.root)]
        have h0 :
            (∑ h_bot ∈ Finset.univ.erase C_bot.root,
              if h_bot = C_bot.root then
                ∑ g₁ : { g : C_top.Gate // ∀ u, C_top.inputGate u ≠ g },
                  C_top.wire (C_top.inputGate u) g₁.1
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun h_bot hh => ?_
          simp [(Finset.mem_erase.mp hh).1]
        rw [h0, add_zero]
        simp
      simp only [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hL, hR, ← add_assoc]
    refine Nat.add_le_add_right ?_ _
    -- Bound internal-to-internal + input-to-internal wires of `C_top` by `C_top.numWires`
    have htop_le : ∀ h : C_top.Gate,
        (∑ g₁ : { g : C_top.Gate // ∀ u, C_top.inputGate u ≠ g }, C_top.wire h g₁.1) ≤
          ∑ g : C_top.Gate, C_top.wire h g := by
      intro h
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun g : C_top.Gate => ∃ u : α, C_top.inputGate u = g)]
      have heq_int :
          (∑ g₁ : { g : C_top.Gate // ∀ u, C_top.inputGate u ≠ g }, C_top.wire h g₁.1) =
          ∑ g ∈ Finset.univ.filter (fun g : C_top.Gate => ¬ ∃ u : α, C_top.inputGate u = g),
            C_top.wire h g := by
        refine Finset.sum_bij (fun g₁ _ => g₁.1) ?_ ?_ ?_ ?_
        · intro g₁ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨u, hu⟩ => g₁.2 u hu⟩
        · intro g₁ _ g₂ _ h'; exact Subtype.ext h'
        · intro g hg
          exact ⟨⟨g, fun u hu => (Finset.mem_filter.mp hg).2 ⟨u, hu⟩⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [heq_int]
      omega
    calc
      (∑ h₁ : { g : C_top.Gate // ∀ u, C_top.inputGate u ≠ g },
          ∑ g₁ : { g : C_top.Gate // ∀ u, C_top.inputGate u ≠ g }, C_top.wire h₁.1 g₁.1) +
        (∑ u : α,
          ∑ g₁ : { g : C_top.Gate // ∀ u, C_top.inputGate u ≠ g },
            C_top.wire (C_top.inputGate u) g₁.1)
        ≤ (∑ h₁ : { g : C_top.Gate // ∀ u, C_top.inputGate u ≠ g },
            ∑ g : C_top.Gate, C_top.wire h₁.1 g) +
          (∑ u : α, ∑ g : C_top.Gate, C_top.wire (C_top.inputGate u) g) :=
        Nat.add_le_add
          (Finset.sum_le_sum fun h₁ _ => htop_le h₁.1)
          (Finset.sum_le_sum fun u _ => htop_le (C_top.inputGate u))
      _ = ∑ h : C_top.Gate, ∑ g : C_top.Gate, C_top.wire h g := by
        conv_rhs =>
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun h : C_top.Gate => ∃ u : α, C_top.inputGate u = h)]
        rw [add_comm]
        congr 1
        · refine Finset.sum_bij (fun u _ => C_top.inputGate u) ?_ ?_ ?_ ?_
          · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, rfl⟩⟩
          · intro u₁ _ u₂ _ h'; exact C_top.inputGate.injective h'
          · intro h hh
            obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hh).2
            exact ⟨u, Finset.mem_univ u, rfl⟩
          · intro _ _; rfl
        · refine Finset.sum_bij (fun h₁ _ => h₁.1) ?_ ?_ ?_ ?_
          · intro h₁ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨u, hu⟩ => h₁.2 u hu⟩
          · intro h₁ _ h₂ _ h'; exact Subtype.ext h'
          · intro h hh
            exact ⟨⟨h, fun u hu => (Finset.mem_filter.mp hh).2 ⟨u, hu⟩⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
  unfold ModCircuit.size
  linarith

private theorem depth_two_h_nested_symmetric_mod_upper_aux
    {m : ℕ} (hr : 2 ≤ m.primeFactors.card)
    (isOr : Bool)
    (ks : List ℕ) (hne : ks ≠ [])
    (K B : ℕ) (hB : 1 ≤ B)
    (hks : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ K ∧ k < B ^ m.primeFactors.card) :
    ∃ C : ModCircuit (TreeLeaf ks) m,
      C.depth ≤ 2 * ks.length ∧
      C.IsSymmetric (TreeAut ks) ∧
      C.HasNoConstantSources ∧
      (∀ p : TreeLeaf ks, C.inputGate p ≠ C.root) ∧
      C.Computes (if isOr then boolOr else boolAnd) ∧
      C.size ≤ ks.length * ks.prod * (2 * m * K + 2) ^ ((m + 2) * B + 5) := by
  induction ks with
  | nil => exact False.elim (hne rfl)
  | cons k₁ ks' ih =>
    rcases hks k₁ (by simp) with ⟨hk₁_ge1, hk₁_leK, hk₁_ltB⟩
    set M_B := (2 * m * K + 2) ^ ((m + 2) * B + 5)
    let C_base := baseSymCircuit m hr k₁ B isOr
    have hbase_size : C_base.size ≤ M_B := by
      calc
        C_base.size ≤ (2 * m * k₁ + 2) ^ ((m + 2) * B + 5) :=
          baseSymCircuit_size_le m hr k₁ B hk₁_ge1 hB isOr
        _ ≤ M_B := Nat.pow_le_pow_left (by nlinarith) _
    cases ks' with
    | nil =>
      let e : TreeLeaf [k₁] ≃ Fin k₁ :=
        { toFun := fun p => p.2
          invFun := fun v => ((), v)
          left_inv := fun ⟨u, _⟩ => by cases u; rfl
          right_inv := fun _ => rfl }
      let C := reindexModCircuit e C_base
      refine ⟨C, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_singleton, mul_one]
        rw [reindexModCircuit_depth_eq]
        exact baseSymCircuit_depth_le m hr k₁ B isOr
      · exact reindexModCircuit_isSymmetric_of_top e
          (baseSymCircuit_isSymmetric m hr k₁ B isOr) (TreeAut [k₁])
      · exact reindexModCircuit_hasNoConstantSources e
          (baseSymCircuit_hasNoConstantSources m hr k₁ B hk₁_ge1 isOr)
      · intro p h; cases h
      · intro x
        rw [reindexModCircuit_eval, baseSymCircuit_computes m hr k₁ B hk₁_ltB isOr]
        cases isOr
        · simp only [Bool.false_eq_true, ↓reduceIte, boolAnd]
          exact decide_congr ⟨fun h ⟨u, v⟩ => by cases u; exact h v, fun h v => h ((), v)⟩
        · simp only [↓reduceIte, boolOr]
          exact decide_congr
            ⟨fun ⟨v, hv⟩ => ⟨((), v), hv⟩, fun ⟨⟨u, v⟩, hv⟩ => by cases u; exact ⟨v, hv⟩⟩
      · simp only [List.length_singleton, List.prod_cons, List.prod_nil, mul_one, one_mul]
        calc
          C.size = C_base.size := rfl
          _ ≤ 1 * M_B := by rw [one_mul]; exact hbase_size
          _ ≤ k₁ * M_B := Nat.mul_le_mul_right M_B hk₁_ge1
    | cons k₂ ks'' =>
      have hne' : k₂ :: ks'' ≠ [] := List.cons_ne_nil k₂ ks''
      have hks' : ∀ k ∈ k₂ :: ks'', 1 ≤ k ∧ k ≤ K ∧ k < B ^ m.primeFactors.card :=
        fun k hk => hks k (List.mem_cons_of_mem k₁ hk)
      obtain ⟨C_top, htop_depth, htop_sym, htop_ncs, htop_root, htop_comp, htop_size⟩ :=
        ih hne' hks'
      let C := compBlock C_top htop_root C_base
      refine ⟨C, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · calc
          C.depth ≤ C_base.depth + C_top.depth := compBlock_depth_le C_top htop_root C_base
          _ ≤ 2 + 2 * (k₂ :: ks'').length :=
            Nat.add_le_add (baseSymCircuit_depth_le m hr k₁ B isOr) htop_depth
          _ = 2 * (k₁ :: k₂ :: ks'').length := by simp [List.length_cons]; ring
      · exact compBlock_isSymmetric htop_root htop_sym
          (baseSymCircuit_isSymmetric m hr k₁ B isOr)
      · exact compBlock_hasNoConstantSources htop_root htop_ncs
          (baseSymCircuit_hasNoConstantSources m hr k₁ B hk₁_ge1 isOr)
      · intro p h
        change (Sum.inr (p.1, C_base.inputGate p.2) : C.Gate) =
          Sum.inl (⟨C_top.root, htop_root⟩ : { g : C_top.Gate // ∀ u, C_top.inputGate u ≠ g }) at h
        cases h
      · intro x
        rw [compBlock_eval, htop_comp]
        have hbot_c : ∀ u, C_base.eval (fun v => x (u, v)) =
            (if isOr then boolOr else boolAnd) (fun v => x (u, v)) :=
          fun u => baseSymCircuit_computes m hr k₁ B hk₁_ltB isOr _
        simp only [hbot_c]
        cases isOr
        · simp only [Bool.false_eq_true, ↓reduceIte, boolAnd]
          apply decide_congr
          simp only [decide_eq_true_eq]
          exact ⟨fun h ⟨u, v⟩ => h u v, fun h u v => h (u, v)⟩
        · simp only [↓reduceIte, boolOr]
          apply decide_congr
          simp only [decide_eq_true_eq]
          exact ⟨fun ⟨u, ⟨v, h⟩⟩ => ⟨(u, v), h⟩, fun ⟨⟨u, v⟩, h⟩ => ⟨u, ⟨v, h⟩⟩⟩
      · have hcard_top : Fintype.card (TreeLeaf (k₂ :: ks'')) = (k₂ :: ks'').prod :=
          card_treeLeaf (k₂ :: ks'')
        calc
          C.size ≤ C_top.size + Fintype.card (TreeLeaf (k₂ :: ks'')) * C_base.size :=
            compBlock_size_le C_top htop_root C_base
          _ = C_top.size + (k₂ :: ks'').prod * C_base.size := by rw [hcard_top]
          _ ≤ (k₂ :: ks'').length * (k₂ :: ks'').prod * M_B + (k₂ :: ks'').prod * M_B :=
            Nat.add_le_add htop_size (Nat.mul_le_mul_left _ hbase_size)
          _ = ((k₂ :: ks'').length + 1) * (1 * (k₂ :: ks'').prod) * M_B := by ring
          _ ≤ ((k₂ :: ks'').length + 1) * (k₁ * (k₂ :: ks'').prod) * M_B := by
            refine Nat.mul_le_mul_right M_B (Nat.mul_le_mul_left _ ?_)
            exact Nat.mul_le_mul_right _ hk₁_ge1
          _ = (k₁ :: k₂ :: ks'').length * (k₁ :: k₂ :: ks'').prod * M_B := by
            simp [List.length_cons, List.prod_cons]

/-- Explicit depth-`2h` `TreeAut ks`-symmetric `MOD_m`-circuit (without constant source gates)
computing `boolAnd` on `TreeLeaf ks` (`h = ks.length ≥ 1`) whenever `m` has `r ≥ 2` distinct
prime factors and every block size `k ∈ ks` satisfies `1 ≤ k ≤ K` and `k < B ^ r`. -/
theorem depth_two_h_nested_symmetric_mod_upper
    {m : ℕ} (hr : 2 ≤ m.primeFactors.card)
    (ks : List ℕ) (hne : ks ≠ [])
    (K B : ℕ) (hB : 1 ≤ B)
    (hks : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ K ∧ k < B ^ m.primeFactors.card) :
    ∃ C : ModCircuit (TreeLeaf ks) m,
      C.depth ≤ 2 * ks.length ∧
      C.IsSymmetric (TreeAut ks) ∧
      C.HasNoConstantSources ∧
      C.Computes boolAnd ∧
      C.size ≤ ks.length * ks.prod * (2 * m * K + 2) ^ ((m + 2) * B + 5) := by
  obtain ⟨C, hd, hs, hncs, _, hc, hsz⟩ :=
    depth_two_h_nested_symmetric_mod_upper_aux hr false ks hne K B hB hks
  exact ⟨C, hd, hs, hncs, hc, hsz⟩

/-- Explicit depth-`2h` `TreeAut ks`-symmetric `MOD_m`-circuit (without constant source gates)
computing `boolOr` on `TreeLeaf ks` (`h = ks.length ≥ 1`) whenever `m` has `r ≥ 2` distinct
prime factors and every block size `k ∈ ks` satisfies `1 ≤ k ≤ K` and `k < B ^ r`. -/
theorem depth_two_h_nested_symmetric_mod_or_upper
    {m : ℕ} (hr : 2 ≤ m.primeFactors.card)
    (ks : List ℕ) (hne : ks ≠ [])
    (K B : ℕ) (hB : 1 ≤ B)
    (hks : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ K ∧ k < B ^ m.primeFactors.card) :
    ∃ C : ModCircuit (TreeLeaf ks) m,
      C.depth ≤ 2 * ks.length ∧
      C.IsSymmetric (TreeAut ks) ∧
      C.HasNoConstantSources ∧
      C.Computes boolOr ∧
      C.size ≤ ks.length * ks.prod * (2 * m * K + 2) ^ ((m + 2) * B + 5) := by
  obtain ⟨C, hd, hs, hncs, _, hc, hsz⟩ :=
    depth_two_h_nested_symmetric_mod_upper_aux hr true ks hne K B hB hks
  exact ⟨C, hd, hs, hncs, hc, hsz⟩

end TruthMines.Results.NestedSymmetricModularCircuits
