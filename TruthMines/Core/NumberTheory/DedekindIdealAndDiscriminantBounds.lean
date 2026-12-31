module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Trace.Quotient

/-!
# Reusable Classical Number-Field Bounds: Bounded-Norm Dedekind Ideal Counts & Dedekind–Hensel Discriminants

This module formalizes two classical, class-number-free and regulator-free algebraic number theory
bounds in `TruthMines.Core` for reuse across Diophantine geometry and arithmetic packages:

1. **Classical Bounded-Norm Dedekind Ideal Count (`card_nonzero_ideals_absNorm_le_mul_log_pow`)**:
   For every algebraic number field `K` of degree `n = Module.finrank ℚ K` and every bound `B ≥ 1`,
   any finite set `S : Finset (Ideal (𝓞 K))` of nonzero integral ideals of norm at most `B`
   satisfies
   `(S.card : ℝ) ≤ (B : ℝ) * (1 + Real.log (B : ℝ)) ^ (n - 1)`,
   formalizing the classical `O_n(B (log B)^{n - 1})` upper bound (avoiding coarser `B ^ (n + 1)`
   two-generator counts) via unique prime-ideal factorization and fiberwise injection into integer
   product tuples `∏ i : Fin n, a i ≤ B`.

2. **Classical Serre–Dedekind–Hensel Discriminant Bound for Extensions Unramified Outside `S`
   (`natAbs_discr_le_of_unramified_outside`, Serre 1981)**:
   For every extension of algebraic number fields `K ⊆ L` of relative degree
   `m = Module.finrank K L` and absolute degree `n_L = Module.finrank ℚ L`, and every finite set
   `S : Finset (HeightOneSpectrum (𝓞 K))` such that every height-one prime `𝔓` of `𝓞 L` dividing
   `differentIdeal (𝓞 K) (𝓞 L)` with `Module.finrank K L < heightOneCharPrime 𝔓` lies over a prime
   `v ∈ S`, proves
   `((NumberField.discr L).natAbs : ℝ) ≤ (m : ℝ) ^ (m * n_L ^ 2) * ((NumberField.discr K).natAbs : ℝ) ^ m * (∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ)) ^ (m - 1)`
   by combining:
   - Dedekind's tame different upper bound `¬ (𝔓 ^ e ∣ differentIdeal (𝓞 K) (𝓞 L))` via
     `B ⧸ 𝔓^e` uniformizer quotient-filtration trace additivity whenever `(e : 𝓞 K ⧸ 𝔭) ≠ 0`, and
   - Hensel's wild different upper bound `¬ (𝔓 ^ (e * n_L) ∣ differentIdeal ℤ (𝓞 L))` via an
     explicit column-pivot induction for idempotent matrices over `ZMod (p ^ k)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory

open scoped Classical Finset BigOperators Matrix nonZeroDivisors NumberField
open NumberField IsDedekindDomain

/-! ## Section 1: Harmonic Sums and Integer Product-Simplex Cardinality Bounds -/

/-- Elementary harmonic-sum upper bound `∑_{k = 1}^B 1 / k ≤ 1 + log B` (`1 ≤ B`). -/
lemma harmonic_sum_le_one_add_log {B : ℕ} (hB : 1 ≤ B) :
    (∑ k ∈ Finset.Icc 1 B, (1 : ℝ) / (k : ℝ)) ≤ 1 + Real.log (B : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hB
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hprev := ih hm1
    have hIcc : Finset.Icc 1 (m + 1 + 1) = insert (m + 1 + 1) (Finset.Icc 1 (m + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep :
        (1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) ≤
          Real.log ((m + 1 + 1 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
      have ha_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hb_pos : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by positivity
      have hexp := Real.add_one_le_exp (-((1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ)))
      have hrat :
          -((1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ)) + 1 =
            ((m + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp [hb_pos.ne']
        ring
      rw [hrat] at hexp
      have hlog := Real.log_le_log (div_pos ha_pos hb_pos) hexp
      rw [Real.log_exp, Real.log_div ha_pos.ne' hb_pos.ne'] at hlog
      linarith
    linarith

/-- Finite set of positive integer `n`-tuples `a : Fin n → ℕ` (`1 ≤ a i`) with
`∏ i : Fin n, a i ≤ B`. -/
def prodTupleSet (n B : ℕ) : Finset (Fin n → ℕ) :=
  ((Fintype.piFinset fun _ : Fin n => Finset.Icc 1 B).filter fun a => (∏ i : Fin n, a i) ≤ B)

lemma mem_prodTupleSet_iff {n B : ℕ} {a : Fin n → ℕ} :
    a ∈ prodTupleSet n B ↔ (∀ i : Fin n, 1 ≤ a i) ∧ (∏ i : Fin n, a i) ≤ B := by
  simp only [prodTupleSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => (h1 i).1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ⟨h1 i, ?_⟩, h2⟩
    have hprod_ge : a i ≤ ∏ j : Fin n, a j := by
      rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i)]
      have hrest : 1 ≤ ∏ j ∈ Finset.univ.erase i, a j :=
        Finset.one_le_prod fun j _ => h1 j
      exact le_mul_of_one_le_right (Nat.zero_le _) hrest
    exact hprod_ge.trans h2

/-- The number of positive integer `n`-tuples (`n ≥ 1`) with product at most `B` (`B ≥ 1`) is at
most `B * (1 + log B) ^ (n - 1)`. -/
theorem card_prodTupleSet_le {n : ℕ} (hn : 1 ≤ n) {B : ℕ} (hB : 1 ≤ B) :
    ((prodTupleSet n B).card : ℝ) ≤ (B : ℝ) * (1 + Real.log (B : ℝ)) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m generalizing B with
  | zero =>
    simp only [Nat.reduceAdd, Nat.sub_self, pow_zero, mul_one]
    let φ : (Fin 1 → ℕ) → ℕ := fun a => a 0
    have hφ_inj : Function.Injective φ := by
      intro a₁ a₂ h
      ext i
      rw [Fin.eq_zero i]
      exact h
    have hsub : (prodTupleSet 1 B).image φ ⊆ Finset.Icc 1 B := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      obtain ⟨h1, h2⟩ := mem_prodTupleSet_iff.mp ha
      simp only [Fin.prod_univ_one] at h2
      exact Finset.mem_Icc.mpr ⟨h1 0, h2⟩
    have hle : (prodTupleSet 1 B).card ≤ B := by
      calc
        (prodTupleSet 1 B).card = ((prodTupleSet 1 B).image φ).card :=
          (Finset.card_image_of_injective _ hφ_inj).symm
        _ ≤ (Finset.Icc 1 B).card := Finset.card_le_card hsub
        _ = B := by rw [Nat.card_Icc]; omega
    exact_mod_cast hle
  | succ m ih =>
    let φ : (Fin (m + 1 + 1) → ℕ) → ℕ × (Fin (m + 1) → ℕ) := fun a => (a 0, Fin.tail a)
    have hφ_inj : Function.Injective φ := by
      intro a₁ a₂ h
      have h0 : a₁ 0 = a₂ 0 := congrArg Prod.fst h
      have ht : Fin.tail a₁ = Fin.tail a₂ := congrArg Prod.snd h
      rw [← Fin.cons_self_tail a₁, ← Fin.cons_self_tail a₂, h0, ht]
    let U : Finset (ℕ × (Fin (m + 1) → ℕ)) :=
      (Finset.Icc 1 B).biUnion fun k => ({k} : Finset ℕ) ×ˢ prodTupleSet (m + 1) (B / k)
    have hsub : (prodTupleSet (m + 1 + 1) B).image φ ⊆ U := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
      obtain ⟨h1, h2⟩ := mem_prodTupleSet_iff.mp ha
      rw [Fin.prod_univ_succ] at h2
      have hk1 : 1 ≤ a 0 := h1 0
      have htail1 : 1 ≤ ∏ i : Fin (m + 1), Fin.tail a i :=
        Finset.one_le_prod fun i _ => h1 i.succ
      have hkB : a 0 ≤ B := (le_mul_of_one_le_right (Nat.zero_le _) htail1).trans h2
      refine Finset.mem_biUnion.mpr ⟨a 0, Finset.mem_Icc.mpr ⟨hk1, hkB⟩, ?_⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, ?_⟩
      refine mem_prodTupleSet_iff.mpr ⟨fun i => h1 i.succ, ?_⟩
      exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by rwa [mul_comm])
    have hcard_nat :
        (prodTupleSet (m + 1 + 1) B).card ≤
          ∑ k ∈ Finset.Icc 1 B, (prodTupleSet (m + 1) (B / k)).card := by
      calc
        (prodTupleSet (m + 1 + 1) B).card
          = ((prodTupleSet (m + 1 + 1) B).image φ).card :=
            (Finset.card_image_of_injective _ hφ_inj).symm
        _ ≤ U.card := Finset.card_le_card hsub
        _ ≤ ∑ k ∈ Finset.Icc 1 B,
              (({k} : Finset ℕ) ×ˢ prodTupleSet (m + 1) (B / k)).card :=
            Finset.card_biUnion_le
        _ = ∑ k ∈ Finset.Icc 1 B, (prodTupleSet (m + 1) (B / k)).card := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.card_product, Finset.card_singleton, one_mul]
    have hcard_real :
        ((prodTupleSet (m + 1 + 1) B).card : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 B, ((prodTupleSet (m + 1) (B / k)).card : ℝ) := by
      exact_mod_cast hcard_nat
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hB)
    have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
    calc
      ((prodTupleSet (m + 1 + 1) B).card : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 B, ((prodTupleSet (m + 1) (B / k)).card : ℝ) := hcard_real
      _ ≤ ∑ k ∈ Finset.Icc 1 B,
            (((B : ℝ) / (k : ℝ)) * (1 + Real.log (B : ℝ)) ^ m) := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨hk1, hkB⟩ := Finset.mem_Icc.mp hk
          have hdiv1 : 1 ≤ B / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have hdiv_le : B / k ≤ B := Nat.div_le_self B k
          have hih := ih hdiv1 (Nat.succ_le_succ (Nat.zero_le m))
          simp only [Nat.add_sub_cancel] at hih
          have hdiv_real : ((B / k : ℕ) : ℝ) ≤ (B : ℝ) / (k : ℝ) := by
            have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
            rw [le_div_iff₀ hk_pos]
            exact_mod_cast Nat.div_mul_le_self B k
          have hlog_le : Real.log ((B / k : ℕ) : ℝ) ≤ Real.log (B : ℝ) :=
            Real.log_le_log (by exact_mod_cast (zero_lt_one.trans_le hdiv1))
              (by exact_mod_cast hdiv_le)
          exact hih.trans (mul_le_mul hdiv_real
            (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hdiv1 : (1 : ℝ) ≤ ((B / k : ℕ) : ℝ)); linarith)
              (by linarith) m)
            (by have := Real.log_nonneg (by exact_mod_cast hdiv1 : (1 : ℝ) ≤ ((B / k : ℕ) : ℝ)); positivity)
            (by positivity))
      _ = (B : ℝ) * (∑ k ∈ Finset.Icc 1 B, (1 : ℝ) / (k : ℝ)) *
            (1 + Real.log (B : ℝ)) ^ m := by
          have hrw :
              ∀ k : ℕ,
                ((B : ℝ) / (k : ℝ)) * (1 + Real.log (B : ℝ)) ^ m =
                  (B : ℝ) * ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (B : ℝ)) ^ m :=
            fun _ => by ring
          simp_rw [hrw, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (B : ℝ) * (1 + Real.log (B : ℝ)) * (1 + Real.log (B : ℝ)) ^ m :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hB) hB_pos.le)
            (by positivity)
      _ = (B : ℝ) * (1 + Real.log (B : ℝ)) ^ (m + 1 + 1 - 1) := by
          simp only [Nat.add_sub_cancel, pow_succ']
          ring

/-! ## Section 2: Near-Linear Bounded-Norm Dedekind Ideal Count -/

/-- Every height-one prime ideal `v` of `𝓞 K` lies over a unique rational prime `p` such that
`(p : 𝓞 K) ∈ v.asIdeal` and `Ideal.absNorm v.asIdeal = p ^ f` with `1 ≤ f`. -/
lemma heightOne_exists_unique_charPrime {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃! p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal ∧ p ≤ Ideal.absNorm v.asIdeal := by
  let _ : Ideal.IsMaximal v.asIdeal := v.isMaximal
  obtain ⟨p, f, hf_pos, hp_mem, hp_prime, hnorm_eq⟩ :=
    Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  have hp_le : p ≤ Ideal.absNorm v.asIdeal := by
    rw [hnorm_eq]
    exact Nat.le_self_pow hf_pos.ne' p
  refine ⟨p, ⟨hp_prime, hp_mem, hp_le⟩, ?_⟩
  rintro q ⟨hq_prime, hq_mem, _⟩
  by_contra hne
  have hcop : Nat.Coprime p q := (hp_prime.coprime_iff_not_dvd).mpr fun hdvd =>
    hne ((hq_prime.eq_one_or_self_of_dvd p hdvd).resolve_left hp_prime.ne_one).symm
  have hbez := Nat.gcd_eq_gcd_ab p q
  rw [hcop.gcd_eq_one] at hbez
  have h1_mem : (1 : 𝓞 K) ∈ v.asIdeal := by
    have hz := congrArg (Int.cast : ℤ → 𝓞 K) hbez
    push_cast at hz
    rw [hz]
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_right _ hp_mem)
      (v.asIdeal.mul_mem_right _ hq_mem)
  exact v.isMaximal.ne_top ((Ideal.eq_top_iff_one v.asIdeal).mpr h1_mem)

/-- The unique rational prime `p` lying below `v : HeightOneSpectrum (𝓞 K)`. -/
noncomputable def heightOneCharPrime {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (heightOne_exists_unique_charPrime v).choose

lemma heightOneCharPrime_spec {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (heightOneCharPrime v).Prime ∧
    ((heightOneCharPrime v : ℕ) : 𝓞 K) ∈ v.asIdeal ∧
    heightOneCharPrime v ≤ Ideal.absNorm v.asIdeal :=
  (heightOne_exists_unique_charPrime v).choose_spec.1

lemma heightOneCharPrime_eq_of_mem {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {q : ℕ} (hq : q.Prime) (hmem : (q : 𝓞 K) ∈ v.asIdeal) :
    q = heightOneCharPrime v := by
  let _ : Ideal.IsMaximal v.asIdeal := v.isMaximal
  obtain ⟨p, f, hf_pos, hp_mem, hp_prime, hnorm_eq⟩ :=
    Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  have hp_eq : p = heightOneCharPrime v :=
    (heightOne_exists_unique_charPrime v).choose_spec.2 p
      ⟨hp_prime, hp_mem, hnorm_eq ▸ Nat.le_self_pow hf_pos.ne' p⟩
  have hqp : q = p := by
    by_contra hne
    have hcop : Nat.Coprime p q := (hp_prime.coprime_iff_not_dvd).mpr fun hdvd =>
      hne ((hq.eq_one_or_self_of_dvd p hdvd).resolve_left hp_prime.ne_one).symm
    have hbez := Nat.gcd_eq_gcd_ab p q
    rw [hcop.gcd_eq_one] at hbez
    have h1_mem : (1 : 𝓞 K) ∈ v.asIdeal := by
      have hz := congrArg (Int.cast : ℤ → 𝓞 K) hbez
      push_cast at hz
      rw [hz]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_right _ hp_mem)
        (v.asIdeal.mul_mem_right _ hmem)
    exact v.isMaximal.ne_top ((Ideal.eq_top_iff_one v.asIdeal).mpr h1_mem)
  exact hqp.trans hp_eq

/-- Pairwise distinct height-one primes in a Dedekind domain have product dividing any ideal
contained in all of them. -/
lemma prod_heightOne_dvd_of_forall_le {R : Type*} [CommRing R] [IsDedekindDomain R]
    (T : Finset (HeightOneSpectrum R)) {I : Ideal R}
    (hT : ∀ v ∈ T, I ≤ v.asIdeal) :
    (∏ v ∈ T, v.asIdeal) ∣ I := by
  induction T using Finset.cons_induction with
  | empty =>
    simp
  | cons u U hu ih =>
    rw [Finset.prod_cons]
    have hd1 : u.asIdeal ∣ I := Ideal.dvd_iff_le.mpr (hT u (Finset.mem_cons_self u U))
    have hd2 : (∏ v ∈ U, v.asIdeal) ∣ I :=
      ih fun v hv => hT v (Finset.mem_cons_of_mem hv)
    have hcop : IsCoprime u.asIdeal (∏ v ∈ U, v.asIdeal) := by
      refine IsCoprime.prod_right fun v hv => ?_
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne_top
      have h1 := u.isMaximal.eq_of_le hne_top le_sup_left
      have h2 := v.isMaximal.eq_of_le hne_top le_sup_right
      exact hu (HeightOneSpectrum.ext (h1.trans h2.symm) ▸ hv)
    exact hcop.mul_dvd hd1 hd2

/-- At most `Module.finrank ℚ K` height-one prime ideals of `𝓞 K` lie over any rational prime `p`. -/
lemma card_heightOne_over_prime_le {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v ∈ T, (p : 𝓞 K) ∈ v.asIdeal) :
    T.card ≤ Module.finrank ℚ K := by
  let I_p : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  have hp_ne : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hIp_ne : I_p ≠ ⊥ := by
    dsimp only [I_p]
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact hp_ne
  have hIp_norm : Ideal.absNorm I_p = p ^ (Module.finrank ℚ K) := by
    dsimp only [I_p]
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
  have hdvd : (∏ v ∈ T, v.asIdeal) ∣ I_p :=
    prod_heightOne_dvd_of_forall_le T fun v hv =>
      v.asIdeal.span_singleton_le_iff_mem.mpr (hT v hv)
  obtain ⟨Q, hQ⟩ := hdvd
  have hnorm_prod :
      (∏ v ∈ T, Ideal.absNorm v.asIdeal) * Ideal.absNorm Q = p ^ (Module.finrank ℚ K) := by
    rw [← hIp_norm, hQ, map_mul, map_prod]
  have hQ_ne : Q ≠ ⊥ := fun h0 => hIp_ne (by rw [hQ, h0, Ideal.mul_bot])
  have hQ_pos : 1 ≤ Ideal.absNorm Q :=
    Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hQ_ne)
  have hpow_le : p ^ T.card ≤ p ^ (Module.finrank ℚ K) := by
    calc
      p ^ T.card = ∏ _v ∈ T, p := by rw [Finset.prod_const]
      _ ≤ ∏ v ∈ T, Ideal.absNorm v.asIdeal := by
          refine Finset.prod_le_prod fun v hv => ?_
          have hpeq := heightOneCharPrime_eq_of_mem v hp (hT v hv)
          rw [hpeq]
          exact (heightOneCharPrime_spec v).2.2
      _ ≤ (∏ v ∈ T, Ideal.absNorm v.asIdeal) * Ideal.absNorm Q :=
          Nat.le_mul_of_pos_right _ hQ_pos
      _ = p ^ (Module.finrank ℚ K) := hnorm_prod
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le

/-- Height-one prime factors of a nonzero ideal `J : Ideal (𝓞 K)`. -/
noncomputable def idealPrimeFactors {K : Type*} [Field K] [NumberField K]
    (J : Ideal (𝓞 K)) : Finset (HeightOneSpectrum (𝓞 K)) :=
  ((UniqueFactorizationMonoid.normalizedFactors J).toFinset.attach).biUnion fun P =>
    if hP : P.1.IsPrime ∧ P.1 ≠ ⊥ then
      ({⟨P.1, hP.1, hP.2⟩} : Finset (HeightOneSpectrum (𝓞 K)))
    else ∅

lemma mem_idealPrimeFactors_of_mem_normalizedFactors {K : Type*} [Field K] [NumberField K]
    {J : Ideal (𝓞 K)} (v : HeightOneSpectrum (𝓞 K))
    (hmem : v.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors J) :
    v ∈ idealPrimeFactors J := by
  dsimp only [idealPrimeFactors]
  have hfin : v.asIdeal ∈ (UniqueFactorizationMonoid.normalizedFactors J).toFinset :=
    Multiset.mem_toFinset.mpr hmem
  refine Finset.mem_biUnion.mpr ⟨⟨v.asIdeal, hfin⟩, Finset.mem_attach _ _, ?_⟩
  have hcond : v.asIdeal.IsPrime ∧ v.asIdeal ≠ ⊥ := ⟨v.isPrime, v.ne_bot⟩
  simp [hcond]

/-- Finite set of all height-one prime ideals of `𝓞 K` dividing some ideal in `S` and lying over
the rational prime `p`. -/
noncomputable def primesOverInSet {K : Type*} [Field K] [NumberField K]
    (S : Finset (Ideal (𝓞 K))) (p : ℕ) : Finset (HeightOneSpectrum (𝓞 K)) :=
  (S.biUnion idealPrimeFactors).filter fun v => heightOneCharPrime v = p

lemma mem_primesOverInSet_iff {K : Type*} [Field K] [NumberField K]
    {S : Finset (Ideal (𝓞 K))} {p : ℕ} {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ primesOverInSet S p ↔
      v ∈ S.biUnion idealPrimeFactors ∧ heightOneCharPrime v = p := by
  simp [primesOverInSet]

/-- **Near-Linear Bounded-Norm Dedekind Ideal Counting Theorem**:
For every algebraic number field `K` of degree `n = Module.finrank ℚ K` and every integer `B ≥ 1`,
any finite set `S : Finset (Ideal (𝓞 K))` of nonzero integral ideals of norm at most `B` satisfies
`(S.card : ℝ) ≤ (B : ℝ) * (1 + Real.log (B : ℝ)) ^ (n - 1)`. -/
theorem card_nonzero_ideals_absNorm_le_mul_log_pow {K : Type*} [Field K] [NumberField K]
    {B : ℕ} (hB : 1 ≤ B) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ J ∈ S, 1 ≤ Ideal.absNorm J ∧ Ideal.absNorm J ≤ B) :
    (S.card : ℝ) ≤ (B : ℝ) * (1 + Real.log (B : ℝ)) ^ (Module.finrank ℚ K - 1) := by
  let n : ℕ := Module.finrank ℚ K
  have hn : 1 ≤ n := Module.finrank_pos
  let PrimesB : Finset ℕ := (Finset.Icc 1 B).filter Nat.Prime
  have hfib_card : ∀ p ∈ PrimesB, (primesOverInSet S p).card ≤ n := by
    intro p hp
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    refine card_heightOne_over_prime_le hprime (primesOverInSet S p) fun v hv => ?_
    have heq := (mem_primesOverInSet_iff.mp hv).2
    rw [← heq]
    exact (heightOneCharPrime_spec v).2.1
  -- Injection `ι_p : primesOverInSet S p ↪ Fin n` for each `p ∈ PrimesB`
  have hex_inj :
      ∀ p : ℕ, ∃ f : HeightOneSpectrum (𝓞 K) → Fin n,
        (p ∈ PrimesB → Set.InjOn f (primesOverInSet S p : Set (HeightOneSpectrum (𝓞 K)))) := by
    intro p
    by_cases hp : p ∈ PrimesB
    · let T := primesOverInSet S p
      have hle : T.card ≤ n := hfib_card p hp
      let eqv : T ≃ Fin T.card := Fintype.card_coe T ▸ Fintype.equivFin T
      let emb : T → Fin n := fun v => Fin.castLE hle (eqv v)
      let f : HeightOneSpectrum (𝓞 K) → Fin n :=
        fun v => if hv : v ∈ T then emb ⟨v, hv⟩ else ⟨0, hn⟩
      refine ⟨f, fun _ v₁ hv₁ v₂ hv₂ heq => ?_⟩
      have h₁ : v₁ ∈ T := Finset.mem_coe.mp hv₁
      have h₂ : v₂ ∈ T := Finset.mem_coe.mp hv₂
      dsimp only [f, emb] at heq
      simp only [h₁, h₂, ↓reduceDIte] at heq
      have hinj := eqv.injective (Fin.castLE_injective hle heq)
      exact congrArg Subtype.val hinj
    · exact ⟨fun _ => ⟨0, hn⟩, fun h => False.elim (hp h)⟩
  choose idxOf hidx_inj using hex_inj
  -- Multiplicity exponent `expOf J v` via `UniqueFactorizationMonoid.normalizedFactors`
  let expOf : Ideal (𝓞 K) → HeightOneSpectrum (𝓞 K) → ℕ :=
    fun J v => (UniqueFactorizationMonoid.normalizedFactors J).count v.asIdeal
  -- Map `Φ : Ideal (𝓞 K) → (Fin n → ℕ)`
  let Φ : Ideal (𝓞 K) → (Fin n → ℕ) :=
    fun J i =>
      ∏ p ∈ PrimesB,
        ∏ v ∈ (primesOverInSet S p).filter (fun v => idxOf p v = i),
          p ^ (expOf J v)
  have hJ_ne_bot : ∀ J ∈ S, J ≠ ⊥ := fun J hJ =>
    Ideal.absNorm_eq_zero_iff.not.mp (Nat.one_le_iff_ne_zero.mp (hS J hJ).1)
  -- Every prime factor `v` with `expOf J v > 0` belongs to `primesOverInSet S (heightOneCharPrime v)`
  have hsupp_in_bounded :
      ∀ {J : Ideal (𝓞 K)}, J ∈ S →
        ∀ v : HeightOneSpectrum (𝓞 K), 0 < expOf J v →
          heightOneCharPrime v ∈ PrimesB ∧
            v ∈ primesOverInSet S (heightOneCharPrime v) := by
    intro J hJ v hpos
    have hmem_norm : v.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors J :=
      Multiset.count_pos.mp hpos
    have hdvd_ideal : v.asIdeal ∣ J :=
      UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem_norm
    have hnorm_dvd : Ideal.absNorm v.asIdeal ∣ Ideal.absNorm J := by
      rcases hdvd_ideal with ⟨Q, rfl⟩
      rw [map_mul]
      exact dvd_mul_right _ _
    have hnorm_le_B : Ideal.absNorm v.asIdeal ≤ B :=
      (Nat.le_of_dvd (hS J hJ).1 hnorm_dvd).trans (hS J hJ).2
    obtain ⟨hp_prime, _, hp_le_v⟩ := heightOneCharPrime_spec v
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_lt.le, hp_le_v.trans hnorm_le_B⟩, hp_prime⟩,
      mem_primesOverInSet_iff.mpr ⟨Finset.mem_biUnion.mpr ⟨J, hJ,
        mem_idealPrimeFactors_of_mem_normalizedFactors v hmem_norm⟩, rfl⟩⟩
  -- Product bound: `Φ J ∈ prodTupleSet n B` for all `J ∈ S`
  have hΦ_maps : ∀ J ∈ S, Φ J ∈ prodTupleSet n B := by
    intro J hJ
    refine mem_prodTupleSet_iff.mpr ⟨?_, ?_⟩
    · intro i
      dsimp only [Φ]
      refine Finset.one_le_prod fun p hp => Finset.one_le_prod fun v _ => ?_
      exact Nat.one_le_pow _ _ (Finset.mem_filter.mp hp).2.pos
    · have hprod_eq :
          (∏ i : Fin n, Φ J i) =
            ∏ p ∈ PrimesB, ∏ v ∈ primesOverInSet S p, p ^ (expOf J v) := by
        dsimp only [Φ]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun p _ => ?_
        exact Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      rw [hprod_eq]
      let AllV : Finset (HeightOneSpectrum (𝓞 K)) :=
        PrimesB.biUnion (primesOverInSet S)
      have hdisj :
          Set.Pairwise (PrimesB : Set ℕ) fun p₁ p₂ =>
            Disjoint (primesOverInSet S p₁) (primesOverInSet S p₂) := by
        intro p₁ _ p₂ _ hne
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        exact hne ((mem_primesOverInSet_iff.mp hv₁).2.symm.trans
          (mem_primesOverInSet_iff.mp hv₂).2)
      have hbiUnion_prod :
          (∏ p ∈ PrimesB, ∏ v ∈ primesOverInSet S p, p ^ (expOf J v)) ≤
            ∏ v ∈ AllV, (Ideal.absNorm v.asIdeal) ^ (expOf J v) := by
        calc
          (∏ p ∈ PrimesB, ∏ v ∈ primesOverInSet S p, p ^ (expOf J v))
            ≤ ∏ p ∈ PrimesB, ∏ v ∈ primesOverInSet S p,
                (Ideal.absNorm v.asIdeal) ^ (expOf J v) := by
              refine Finset.prod_le_prod fun p _ => Finset.prod_le_prod fun v hv => ?_
              have hpeq := (mem_primesOverInSet_iff.mp hv).2
              rw [← hpeq]
              exact Nat.pow_le_pow_left (heightOneCharPrime_spec v).2.2 _
          _ = ∏ v ∈ AllV, (Ideal.absNorm v.asIdeal) ^ (expOf J v) :=
              (Finset.prod_biUnion hdisj).symm
      -- Show `∏ v ∈ AllV, v.asIdeal ^ (expOf J v) ∣ J`
      have hpow_dvd : (∏ v ∈ AllV, v.asIdeal ^ (expOf J v)) ∣ J := by
        have hJ0 : J ≠ ⊥ := hJ_ne_bot J hJ
        have hall_dvd : ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ^ (expOf J v) ∣ J := by
          intro v
          have hle_mult :
              Multiset.replicate (expOf J v) v.asIdeal ≤
                UniqueFactorizationMonoid.normalizedFactors J := by
            rw [Multiset.le_iff_count]
            intro a
            rw [Multiset.count_replicate]
            split_ifs with ha
            · subst ha; exact le_rfl
            · exact Nat.zero_le _
          have hdvd_prod :
              (Multiset.replicate (expOf J v) v.asIdeal).prod ∣
                (UniqueFactorizationMonoid.normalizedFactors J).prod :=
            Multiset.prod_dvd_prod_of_le hle_mult
          rw [Multiset.prod_replicate] at hdvd_prod
          exact hdvd_prod.trans
            (UniqueFactorizationMonoid.prod_normalizedFactors hJ0).dvd
        have hfin_dvd :
            ∀ T : Finset (HeightOneSpectrum (𝓞 K)),
              (∏ v ∈ T, v.asIdeal ^ (expOf J v)) ∣ J := by
          intro T
          induction T using Finset.cons_induction with
          | empty => simp
          | cons u U hu ih =>
            rw [Finset.prod_cons]
            have hd1 := hall_dvd u
            have hcop : IsCoprime (u.asIdeal ^ (expOf J u)) (∏ v ∈ U, v.asIdeal ^ (expOf J v)) := by
              refine IsCoprime.pow_left (IsCoprime.prod_right fun v hv => IsCoprime.pow_right ?_)
              rw [Ideal.isCoprime_iff_sup_eq]
              by_contra hne_top
              have h1 := u.isMaximal.eq_of_le hne_top le_sup_left
              have h2 := v.isMaximal.eq_of_le hne_top le_sup_right
              exact hu (HeightOneSpectrum.ext (h1.trans h2.symm) ▸ hv)
            exact hcop.mul_dvd hd1 ih
        exact hfin_dvd AllV
      obtain ⟨R_rem, hR_eq⟩ := hpow_dvd
      have hR_ne : R_rem ≠ ⊥ := fun h0 => (hJ_ne_bot J hJ) (by rw [hR_eq, h0, Ideal.mul_bot])
      have hR_pos : 1 ≤ Ideal.absNorm R_rem :=
        Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hR_ne)
      have hnorm_mul :
          (∏ v ∈ AllV, (Ideal.absNorm v.asIdeal) ^ (expOf J v)) * Ideal.absNorm R_rem =
            Ideal.absNorm J := by
        conv_rhs => rw [hR_eq]
        rw [map_mul, map_prod]
        congr 1
        exact Finset.prod_congr rfl fun v _ => (map_pow _ _ _).symm
      calc
        (∏ p ∈ PrimesB, ∏ v ∈ primesOverInSet S p, p ^ (expOf J v))
          ≤ ∏ v ∈ AllV, (Ideal.absNorm v.asIdeal) ^ (expOf J v) := hbiUnion_prod
        _ ≤ (∏ v ∈ AllV, (Ideal.absNorm v.asIdeal) ^ (expOf J v)) * Ideal.absNorm R_rem :=
            Nat.le_mul_of_pos_right _ hR_pos
        _ = Ideal.absNorm J := hnorm_mul
        _ ≤ B := (hS J hJ).2
  -- Injectivity of `Φ` on `S`
  have hΦ_inj : Set.InjOn Φ (S : Set (Ideal (𝓞 K))) := by
    intro J₁ hJ₁S J₂ hJ₂S hΦ_eq
    have hJ₁ : J₁ ∈ S := Finset.mem_coe.mp hJ₁S
    have hJ₂ : J₂ ∈ S := Finset.mem_coe.mp hJ₂S
    have hJ₁0 : J₁ ≠ ⊥ := hJ_ne_bot J₁ hJ₁
    have hJ₂0 : J₂ ≠ ⊥ := hJ_ne_bot J₂ hJ₂
    have hexp_eq : ∀ v : HeightOneSpectrum (𝓞 K), expOf J₁ v = expOf J₂ v := by
      intro v
      by_cases hexp_zero : expOf J₁ v = 0 ∧ expOf J₂ v = 0
      · rw [hexp_zero.1, hexp_zero.2]
      · have hex_pos : 0 < expOf J₁ v ∨ 0 < expOf J₂ v := by omega
        have hmem : heightOneCharPrime v ∈ PrimesB ∧
            v ∈ primesOverInSet S (heightOneCharPrime v) := by
          rcases hex_pos with h1 | h2
          · exact hsupp_in_bounded hJ₁ v h1
          · exact hsupp_in_bounded hJ₂ v h2
        set p₀ : ℕ := heightOneCharPrime v
        have hp₀_mem : p₀ ∈ PrimesB := hmem.1
        have hp₀_prime : p₀.Prime := (Finset.mem_filter.mp hp₀_mem).2
        have hv_in : v ∈ primesOverInSet S p₀ := hmem.2
        let i₀ : Fin n := idxOf p₀ v
        have hval_eq : Φ J₁ i₀ = Φ J₂ i₀ := congrFun hΦ_eq i₀
        have hfac_eval :
            ∀ J ∈ S, (Φ J i₀).factorization p₀ = expOf J v := by
          intro J _
          dsimp only [Φ]
          rw [Nat.factorization_prod fun p hp =>
            Finset.prod_ne_zero_iff.mpr fun w _ =>
              pow_ne_zero _ (Finset.mem_filter.mp hp).2.ne_zero]
          simp only [Finsupp.finsetSum_apply]
          rw [Finset.sum_eq_single p₀]
          · have hsub_eq :
                (primesOverInSet S p₀).filter (fun w => idxOf p₀ w = i₀) = {v} := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨hw_in, hw_idx⟩
                exact hidx_inj p₀ hp₀_mem hw_in hv_in hw_idx
              · rintro rfl
                exact ⟨hv_in, rfl⟩
            rw [hsub_eq, Finset.prod_singleton, hp₀_prime.factorization_pow,
              Finsupp.single_eq_same]
          · intro p hp hp_ne
            rw [Nat.factorization_prod fun w _ =>
              pow_ne_zero _ (Finset.mem_filter.mp hp).2.ne_zero]
            simp only [Finsupp.finsetSum_apply]
            refine Finset.sum_eq_zero fun w _ => ?_
            rw [(Finset.mem_filter.mp hp).2.factorization_pow,
              Finsupp.single_eq_of_ne (Ne.symm hp_ne)]
          · intro hnot; exact False.elim (hnot hp₀_mem)
        rw [← hfac_eval J₁ hJ₁, ← hfac_eval J₂ hJ₂, hval_eq]
    have hnf_eq :
        UniqueFactorizationMonoid.normalizedFactors J₁ =
          UniqueFactorizationMonoid.normalizedFactors J₂ := by
      ext P
      by_cases hmem :
          P ∈ UniqueFactorizationMonoid.normalizedFactors J₁ ∨
            P ∈ UniqueFactorizationMonoid.normalizedFactors J₂
      · have hP : P.IsPrime ∧ P ≠ ⊥ := by
          rcases hmem with h1 | h2
          · have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor P h1
            exact ⟨Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr),
              UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors h1⟩
          · have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor P h2
            exact ⟨Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr),
              UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors h2⟩
        exact hexp_eq ⟨P, hP.1, hP.2⟩
      · push Not at hmem
        rw [Multiset.count_eq_zero.mpr hmem.1, Multiset.count_eq_zero.mpr hmem.2]
    have hassoc : Associated J₁ J₂ := by
      have h1 := UniqueFactorizationMonoid.prod_normalizedFactors hJ₁0
      have h2 := UniqueFactorizationMonoid.prod_normalizedFactors hJ₂0
      rw [hnf_eq] at h1
      exact h1.symm.trans h2
    exact associated_iff_eq.mp hassoc
  have hcard_le : S.card ≤ (prodTupleSet n B).card := by
    rw [← Finset.card_image_of_injOn hΦ_inj]
    refine Finset.card_le_card fun a ha => ?_
    rcases Finset.mem_image.mp ha with ⟨J, hJ, rfl⟩
    exact hΦ_maps J hJ
  exact (Nat.cast_le.mpr hcard_le).trans (card_prodTupleSet_le hn hB)

/-! ## Section 3: Idempotent Matrices over `ZMod (p ^ k)` & Hensel's Wild Different Bound -/

private lemma isUnit_zmod_prime_pow_of_not_dvd {p k : ℕ} (hp : p.Prime)
    (x : ZMod (p ^ k)) (hnot : ¬ (p ∣ x.val)) :
    IsUnit x := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  let _ : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
  have hcop : Nat.Coprime x.val (p ^ k) := (hp.coprime_iff_not_dvd.mpr hnot).symm.pow_right k
  let u : (ZMod (p ^ k))ˣ := ZMod.unitOfCoprime x.val hcop
  refine ⟨u, ?_⟩
  change ((x.val : ℕ) : ZMod (p ^ k)) = x
  exact ZMod.natCast_zmod_val x

private lemma idempotent_matrix_eq_zero_of_forall_dvd {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι (ZMod (p ^ k))) (hidem : E * E = E)
    (hdvd : ∀ i j : ι, p ∣ (E i j).val) :
    E = 0 := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  let _ : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
  let A : Matrix ι ι ℕ := fun i j => (E i j).val
  have hA_cast : ∀ m : ℕ, ∀ i j : ι, (((A ^ m) i j : ℕ) : ZMod (p ^ k)) = (E ^ m) i j := by
    intro m
    induction m with
    | zero =>
      intro i j
      by_cases hij : i = j <;> simp [hij]
    | succ m ih =>
      intro i j
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Nat.cast_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Nat.cast_mul, ih i l]
      dsimp only [A]
      rw [ZMod.natCast_zmod_val]
  have hA_dvd : ∀ m : ℕ, ∀ i j : ι, p ^ m ∣ (A ^ m) i j := by
    intro m
    induction m with
    | zero =>
      intro i j
      simp
    | succ m ih =>
      intro i j
      rw [pow_succ, pow_succ, Matrix.mul_apply]
      refine Finset.dvd_sum fun l _ => ?_
      exact mul_dvd_mul (ih i l) (hdvd l j)
  have hEk_eq : E ^ k = E := by
    have hpow : ∀ m : ℕ, 1 ≤ m → E ^ m = E := by
      intro m hm
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm
      induction t with
      | zero => simp
      | succ t iht =>
        calc
          E ^ (t + 1 + 1) = E ^ (t + 1) * E := pow_succ E (t + 1)
          _ = E * E := by rw [iht (by omega)]
          _ = E := hidem
    exact hpow k hk
  ext i j
  rw [← hEk_eq, ← hA_cast k i j, Matrix.zero_apply]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (hA_dvd k i j)

/-- Every idempotent matrix `E : Matrix ι ι (ZMod (p ^ k))` (`E * E = E`, `p` prime, `1 ≤ k`) has
trace equal to `(r : ZMod (p ^ k))` for an integer `0 ≤ r ≤ Fintype.card ι`, with `1 ≤ r` whenever
`E ≠ 0`. -/
theorem idempotent_matrix_trace_zmod_prime_pow :
    ∀ (n : ℕ) {p k : ℕ} (_hp : p.Prime) (_hk : 1 ≤ k)
      {ι : Type*} [Fintype ι] [DecidableEq ι] (_hcard : Fintype.card ι = n)
      (E : Matrix ι ι (ZMod (p ^ k))) (_hidem : E * E = E),
      ∃ r : ℕ, r ≤ n ∧ E.trace = (r : ZMod (p ^ k)) ∧ (E ≠ 0 → 1 ≤ r)
  | 0, p, k, _, _, ι, _, _, hcard, E, _ => by
    have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    have hE0 : E = 0 := by ext i; exact False.elim (hempty.false i)
    refine ⟨0, le_rfl, ?_, fun hne => False.elim (hne hE0)⟩
    simp [Matrix.trace, Matrix.diag]
  | n + 1, p, k, hp, hk, ι, _, _, hcard, E, hidem => by
    by_cases hall : ∀ i j : ι, p ∣ (E i j).val
    · have hE0 := idempotent_matrix_eq_zero_of_forall_dvd hp hk E hidem hall
      refine ⟨0, Nat.zero_le _, ?_, fun hne => False.elim (hne hE0)⟩
      rw [hE0, Matrix.trace_zero, Nat.cast_zero]
    · push Not at hall
      rcases hall with ⟨i₀, j₀, hnot_dvd⟩
      obtain ⟨u, hu_eq⟩ := isUnit_zmod_prime_pow_of_not_dvd hp (E i₀ j₀) hnot_dvd
      let v₀ : ι → ZMod (p ^ k) := fun i => E i j₀
      have hv₀_i₀ : v₀ i₀ = (u : ZMod (p ^ k)) := hu_eq.symm
      have hEv₀ : ∀ i : ι, (∑ l : ι, E i l * v₀ l) = v₀ i := by
        intro i
        change (E * E) i j₀ = E i j₀
        rw [hidem]
      let S : Matrix ι ι (ZMod (p ^ k)) :=
        fun i j => if j = i₀ then v₀ i else if i = j then 1 else 0
      let S_inv : Matrix ι ι (ZMod (p ^ k)) :=
        fun i j =>
          if i = i₀ then (if j = i₀ then ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) else 0)
          else (if j = i₀ then -v₀ i * ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))
                else if i = j then 1 else 0)
      have hSS_inv : S * S_inv = 1 := by
        ext i l
        rw [Matrix.mul_apply, Matrix.one_apply]
        rcases eq_or_ne i₀ l with rfl | hl
        · rcases eq_or_ne i₀ i with rfl | hi
          · rw [Finset.sum_eq_single i₀]
            · simp [S, S_inv, hv₀_i₀]
            · intro b _ hb
              simp [S, hb, Ne.symm hb]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
              Finset.sum_eq_single i (fun b hb hbi => by
                have hb0 : b ≠ i₀ := (Finset.mem_erase.mp hb).1
                simp [S, hb0, Ne.symm hbi])
              (fun hnot => False.elim (hnot (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ i⟩)))]
            simp [S, S_inv, Ne.symm hi]
        · rw [Finset.sum_eq_single l]
          · rcases eq_or_ne i l with rfl | hi
            · simp [S, S_inv, Ne.symm hl]
            · simp [S, S_inv, Ne.symm hl, hi]
          · intro b _ hbl
            rcases eq_or_ne i₀ b with rfl | hb0
            · simp [S_inv, Ne.symm hl]
            · simp [S_inv, Ne.symm hb0, Ne.symm hl, hbl]
          · intro h; exact False.elim (h (Finset.mem_univ _))
      have hS_invS : S_inv * S = 1 := by
        ext i l
        rw [Matrix.mul_apply, Matrix.one_apply]
        rcases eq_or_ne i₀ l with rfl | hl
        · rcases eq_or_ne i₀ i with rfl | hi
          · rw [Finset.sum_eq_single i₀]
            · simp [S, S_inv, hv₀_i₀]
            · intro b _ hb
              simp [S_inv, hb]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
              Finset.sum_eq_single i (fun b hb hbi => by
                have hb0 : b ≠ i₀ := (Finset.mem_erase.mp hb).1
                simp [S_inv, Ne.symm hi, hb0, Ne.symm hbi])
              (fun hnot => False.elim (hnot (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ i⟩)))]
            simp only [S, S_inv, Ne.symm hi, ↓reduceIte, hv₀_i₀]
            calc
              -v₀ i * ↑u⁻¹ * ↑u + 1 * v₀ i
                = -v₀ i * (↑u⁻¹ * ↑u) + v₀ i := by ring
              _ = -v₀ i * 1 + v₀ i := by rw [Units.inv_mul]
              _ = 0 := by ring
        · rw [Finset.sum_eq_single l]
          · rcases eq_or_ne i l with rfl | hi
            · simp [S, S_inv, Ne.symm hl]
            · simp [S, S_inv, Ne.symm hl, hi]
          · intro b _ hbl
            simp [S, Ne.symm hl, hbl]
          · intro h; exact False.elim (h (Finset.mem_univ _))
      let E₁ : Matrix ι ι (ZMod (p ^ k)) := S_inv * E * S
      have hE₁_idem : E₁ * E₁ = E₁ := by
        dsimp only [E₁]
        calc
          (S_inv * E * S) * (S_inv * E * S)
            = S_inv * E * (S * S_inv) * E * S := by simp only [Matrix.mul_assoc]
          _ = S_inv * (E * E) * S := by rw [hSS_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = S_inv * E * S := by rw [hidem]
      have hE₁_trace : E₁.trace = E.trace := by
        dsimp only [E₁]
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hSS_inv, Matrix.one_mul]
      have hE₁_col : ∀ i : ι, E₁ i i₀ = if i = i₀ then 1 else 0 := by
        intro i
        have hES : ∀ l : ι, (E * S) l i₀ = v₀ l := by
          intro l
          rw [Matrix.mul_apply]
          simp only [S, ↓reduceIte]
          exact hEv₀ l
        have h1 : E₁ i i₀ = (S_inv * (E * S)) i i₀ := by
          dsimp only [E₁]; rw [Matrix.mul_assoc]
        rw [h1, Matrix.mul_apply]
        have h2 : (∑ l : ι, S_inv i l * (E * S) l i₀) = (S_inv * S) i i₀ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hES l]
          simp [S]
        rw [h2, hS_invS, Matrix.one_apply]
      let ι' := {i : ι // i ≠ i₀}
      have hcard' : Fintype.card ι' = n := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq i₀, hcard]
        omega
      let D : Matrix ι' ι' (ZMod (p ^ k)) := fun a b => E₁ a.1 b.1
      have hD_idem : D * D = D := by
        ext a b
        rw [Matrix.mul_apply]
        have hsplit :
            (E₁ * E₁) a.1 b.1 =
              E₁ a.1 i₀ * E₁ i₀ b.1 + ∑ c : ι', E₁ a.1 c.1 * E₁ c.1 b.1 := by
          rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
          congr 1
          refine Finset.sum_bij (fun (c : ι) hc => (⟨c, (Finset.mem_erase.mp hc).1⟩ : ι'))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext_iff.mp h)
            (fun c _ => ⟨c.1, Finset.mem_erase.mpr ⟨c.2, Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ => rfl)
        rw [hE₁_idem, hE₁_col a.1] at hsplit
        simp only [a.2, ↓reduceIte, zero_mul, zero_add] at hsplit
        exact hsplit.symm
      have htrace_split : E₁.trace = 1 + D.trace := by
        simp only [Matrix.trace, Matrix.diag]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have h0 : E₁ i₀ i₀ = 1 := by rw [hE₁_col i₀]; simp
        rw [h0]
        congr 1
        refine Finset.sum_bij (fun (c : ι) hc => (⟨c, (Finset.mem_erase.mp hc).1⟩ : ι'))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext_iff.mp h)
          (fun c _ => ⟨c.1, Finset.mem_erase.mpr ⟨c.2, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl)
      obtain ⟨r', hr'_le, hr'_tr, _⟩ :=
        idempotent_matrix_trace_zmod_prime_pow n hp hk hcard' D hD_idem
      refine ⟨r' + 1, Nat.succ_le_succ hr'_le, ?_, fun _ => Nat.succ_le_succ (Nat.zero_le _)⟩
      rw [← hE₁_trace, htrace_split, hr'_tr]
      push_cast
      ring

/-- **Hensel's Wild Different Bound**:
For any number field `L` of degree `n_L = Module.finrank ℚ L`, any maximal ideal `𝔓` of `𝓞 L`
lying over the rational prime `p`, and `e = (normalizedFactors (span {p})).count 𝔓`,
`¬ (𝔓 ^ (e * n_L) ∣ differentIdeal ℤ (𝓞 L))`. -/
theorem not_pow_mul_finrank_dvd_differentIdeal_int {L : Type*} [Field L] [NumberField L]
    (𝔓 : HeightOneSpectrum (𝓞 L)) :
    let p : ℕ := heightOneCharPrime 𝔓
    let e : ℕ :=
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 L)})).count 𝔓.asIdeal
    ¬ (𝔓.asIdeal ^ (e * Module.finrank ℚ L) ∣ differentIdeal ℤ (𝓞 L)) := by
  intro p e
  let n_L : ℕ := Module.finrank ℚ L
  have hn_pos : 1 ≤ n_L := Module.finrank_pos
  obtain ⟨hp_prime, hp_mem, _⟩ := heightOneCharPrime_spec 𝔓
  let _ : Ideal.IsMaximal 𝔓.asIdeal := 𝔓.isMaximal
  let I_p : Ideal (𝓞 L) := Ideal.span {(p : 𝓞 L)}
  have hp_ne : (p : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hIp_ne : I_p ≠ ⊥ := by
    dsimp only [I_p]; rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hp_ne
  -- Factor `I_p = 𝔓 ^ e * Q₀` with `IsCoprime 𝔓.asIdeal Q₀`
  obtain ⟨Q₀, hsup_top, hIp_fac_symm⟩ := Ideal.eq_prime_pow_mul_coprime hIp_ne 𝔓.asIdeal
  have hIp_fac : 𝔓.asIdeal ^ e * Q₀ = I_p := hIp_fac_symm.symm
  have he_pos : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero, one_mul] at hIp_fac
    have hQ_le : Q₀ ≤ 𝔓.asIdeal := hIp_fac ▸ 𝔓.asIdeal.span_singleton_le_iff_mem.mpr hp_mem
    exact 𝔓.isMaximal.ne_top ((sup_eq_left.mpr hQ_le).symm.trans hsup_top)
  have hcop₀ : IsCoprime 𝔓.asIdeal Q₀ := Ideal.isCoprime_iff_sup_eq.mpr hsup_top
  have hcop_pow : IsCoprime (𝔓.asIdeal ^ (e * n_L)) (Q₀ ^ n_L) :=
    (hcop₀.pow_left).pow_right
  -- Choose CRT idempotent `c ∈ 𝓞 L` with `c ∈ Q₀ ^ n_L` and `1 - c ∈ 𝔓 ^ (e * n_L)`
  obtain ⟨u_c, hu_P, c, hc_Q, huc_eq⟩ := Ideal.isCoprime_iff_exists.mp hcop_pow
  have h1_sub_c : 1 - c ∈ 𝔓.asIdeal ^ (e * n_L) := by
    have hrw : 1 - c = u_c := (eq_sub_of_add_eq huc_eq).symm
    rw [hrw]; exact hu_P
  have hc_not_P : c ∉ 𝔓.asIdeal := by
    intro hc_in
    have hpow_le : 𝔓.asIdeal ^ (e * n_L) ≤ 𝔓.asIdeal :=
      Ideal.pow_le_self (Nat.mul_ne_zero (by omega) (by omega))
    have h1_in : (1 : 𝓞 L) ∈ 𝔓.asIdeal := by
      have hrw : (1 : 𝓞 L) = (1 - c) + c := by ring
      rw [hrw]
      exact 𝔓.asIdeal.add_mem (hpow_le h1_sub_c) hc_in
    exact 𝔓.isMaximal.ne_top ((Ideal.eq_top_iff_one 𝔓.asIdeal).mpr h1_in)
  -- Check `(𝔓 ^ (e * n_L)) * (Q₀ ^ n_L) = Ideal.map (algebraMap ℤ (𝓞 L)) (Ideal.span {(p : ℤ) ^ n_L})`
  let p_pow_id : Ideal ℤ := Ideal.span {((p : ℤ) ^ n_L)}
  have hmap_Ip : I_p = Ideal.map (algebraMap ℤ (𝓞 L)) (Ideal.span {(p : ℤ)}) := by
    simp [I_p, Ideal.map_span]
  have hPQ_eq :
      (𝔓.asIdeal ^ (e * n_L)) * (Q₀ ^ n_L) =
        Ideal.map (algebraMap ℤ (𝓞 L)) p_pow_id := by
    calc
      (𝔓.asIdeal ^ (e * n_L)) * (Q₀ ^ n_L)
        = (𝔓.asIdeal ^ e * Q₀) ^ n_L := by rw [mul_pow, ← pow_mul]
      _ = I_p ^ n_L := by rw [hIp_fac]
      _ = (Ideal.map (algebraMap ℤ (𝓞 L)) (Ideal.span {(p : ℤ)})) ^ n_L := by rw [hmap_Ip]
      _ = Ideal.map (algebraMap ℤ (𝓞 L)) ((Ideal.span {(p : ℤ)}) ^ n_L) :=
          (Ideal.map_pow _ _ _).symm
      _ = Ideal.map (algebraMap ℤ (𝓞 L)) p_pow_id := by
          dsimp only [p_pow_id]; rw [Ideal.span_singleton_pow]
  -- `c * c - c ∈ Ideal.span {((p : ℤ) ^ n_L : 𝓞 L)}`
  have hcc_mem : c * c - c ∈ Ideal.span {(((p : ℤ) ^ n_L : ℤ) : 𝓞 L)} := by
    have hprod_mem : -(1 - c) * c ∈ (𝔓.asIdeal ^ (e * n_L)) * (Q₀ ^ n_L) :=
      Ideal.mul_mem_mul ((𝔓.asIdeal ^ (e * n_L)).neg_mem h1_sub_c) hc_Q
    have hrw1 : -(1 - c) * c = c * c - c := by ring
    have hrw2 :
        Ideal.map (algebraMap ℤ (𝓞 L)) p_pow_id =
          Ideal.span {(((p : ℤ) ^ n_L : ℤ) : 𝓞 L)} := by
      dsimp only [p_pow_id]
      rw [Ideal.map_span, Set.image_singleton, eq_intCast]
    rwa [hrw1, hPQ_eq, hrw2] at hprod_mem
  obtain ⟨y_c, hy_c⟩ := Ideal.mem_span_singleton.mp hcc_mem
  -- Represent `Algebra.lmul ℤ (𝓞 L) c` in the integral basis of `𝓞 L`
  let b := NumberField.RingOfIntegers.basis L
  have hcard_b : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 L)) = n_L := by
    have hrk := NumberField.RingOfIntegers.rank L
    rwa [Module.finrank_eq_card_chooseBasisIndex] at hrk
  let M_int : Matrix _ _ ℤ := LinearMap.toMatrix b b (Algebra.lmul ℤ (𝓞 L) c)
  have htr_eq : Algebra.intTrace ℤ (𝓞 L) c = M_int.trace := by
    rw [Algebra.intTrace_eq_trace]
    exact LinearMap.trace_eq_matrix_trace ℤ b (Algebra.lmul ℤ (𝓞 L) c)
  let M_y : Matrix _ _ ℤ := LinearMap.toMatrix b b (Algebra.lmul ℤ (𝓞 L) y_c)
  have hM_idem_int : M_int * M_int - M_int = ((p : ℤ) ^ n_L) • M_y := by
    dsimp only [M_int, M_y]
    rw [← LinearMap.toMatrix_mul, ← map_sub, ← map_zsmul]
    congr 1
    apply LinearMap.ext
    intro z
    change c * (c * z) - c * z = ((p : ℤ) ^ n_L) • (y_c * z)
    rw [zsmul_eq_mul]
    calc
      c * (c * z) - c * z = (c * c - c) * z := by ring
      _ = ((((p : ℤ) ^ n_L : ℤ) : 𝓞 L) * y_c) * z := by rw [hy_c]
      _ = (((p : ℤ) ^ n_L : ℤ) : 𝓞 L) * (y_c * z) := by ring
  let φ_mat := (Int.castRingHom (ZMod (p ^ n_L))).mapMatrix (m := Module.Free.ChooseBasisIndex ℤ (𝓞 L))
  let E : Matrix _ _ (ZMod (p ^ n_L)) := φ_mat M_int
  have hE_idem : E * E = E := by
    have hsub0 : E * E - E = 0 := by
      dsimp only [E]
      rw [← map_mul φ_mat, ← map_sub φ_mat, hM_idem_int]
      ext i j
      simp only [φ_mat, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Matrix.zero_apply]
      have hp0 : ((p : ZMod (p ^ n_L)) ^ n_L) = 0 := by
        norm_cast
        exact ZMod.natCast_self (p ^ n_L)
      rw [hp0, zero_mul]
    exact sub_eq_zero.mp hsub0
  have hE_ne_zero : E ≠ 0 := by
    intro hE0
    have hpk_pos : 0 < p ^ n_L := pow_pos hp_prime.pos n_L
    let _ : NeZero (p ^ n_L) := ⟨hpk_pos.ne'⟩
    have hentry_dvd : ∀ i j, (p : ℤ) ∣ M_int i j := by
      intro i j
      have hcast0 : ((M_int i j : ℤ) : ZMod (p ^ n_L)) = 0 := by
        have h := congrFun (congrFun hE0 i) j
        simpa [E, φ_mat] using h
      have hdvd_pk : ((p ^ n_L : ℕ) : ℤ) ∣ M_int i j :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast0
      have hp_dvd_pk : (p : ℤ) ∣ ((p ^ n_L : ℕ) : ℤ) := by
        push_cast; exact dvd_pow_self (p : ℤ) (by omega)
      exact hp_dvd_pk.trans hdvd_pk
    -- Every `c * b j` lies in `Ideal.span {(p : 𝓞 L)} ⊆ 𝔓.asIdeal`
    have hcb_mem : ∀ j, c * b j ∈ 𝔓.asIdeal := by
      intro j
      have hsum : c * b j = ∑ i, M_int i j • b i := by
        have h := Module.Basis.sum_repr b (c * b j)
        conv_lhs => rw [← h]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [M_int]
        rw [LinearMap.toMatrix_apply]
        rfl
      rw [hsum]
      refine 𝔓.asIdeal.sum_mem fun i _ => ?_
      rcases hentry_dvd i j with ⟨q_ij, hq_ij⟩
      rw [hq_ij, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]
      exact 𝔓.asIdeal.mul_mem_right _ hp_mem
    -- Expand `1 = ∑ j, (b.repr 1 j) • b j`, so `c = c * 1 ∈ 𝔓.asIdeal`
    have hc_mem : c ∈ 𝔓.asIdeal := by
      have h1_sum := (Module.Basis.sum_repr b (1 : 𝓞 L)).symm
      have hc1 : c = c * 1 := (mul_one c).symm
      rw [hc1, h1_sum, Finset.mul_sum]
      refine 𝔓.asIdeal.sum_mem fun j _ => ?_
      rw [zsmul_eq_mul, ← mul_assoc, mul_comm c _, mul_assoc]
      exact 𝔓.asIdeal.mul_mem_left _ (hcb_mem j)
    exact hc_not_P hc_mem
  obtain ⟨r, hr_le, hE_tr, hr_ge_imp⟩ :=
    idempotent_matrix_trace_zmod_prime_pow n_L hp_prime hn_pos hcard_b E hE_idem
  have hr_ge1 : 1 ≤ r := hr_ge_imp hE_ne_zero
  have hr_lt_pk : r < p ^ n_L := by
    have hlt2 : n_L < 2 ^ n_L := Nat.lt_two_pow_self
    have h2_le_p : 2 ^ n_L ≤ p ^ n_L := Nat.pow_le_pow_left hp_prime.two_le n_L
    omega
  have htr_not_mem : Algebra.intTrace ℤ (𝓞 L) c ∉ p_pow_id := by
    intro hmem
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    have hcast0 : ((Algebra.intTrace ℤ (𝓞 L) c : ℤ) : ZMod (p ^ n_L)) = 0 := by
      rw [hq, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      have hp0 : ((p : ZMod (p ^ n_L)) ^ n_L) = 0 := by
        norm_cast; exact ZMod.natCast_self (p ^ n_L)
      rw [hp0, zero_mul]
    have htr_cast : ((M_int.trace : ℤ) : ZMod (p ^ n_L)) = E.trace := by
      dsimp only [E, φ_mat, RingHom.mapMatrix_apply, Matrix.trace, Matrix.diag]
      push_cast
      rfl
    rw [htr_eq, htr_cast, hE_tr] at hcast0
    have hpk_pos : 0 < p ^ n_L := pow_pos hp_prime.pos n_L
    let _ : NeZero (p ^ n_L) := ⟨hpk_pos.ne'⟩
    have hdvd_r : p ^ n_L ∣ r := (ZMod.natCast_eq_zero_iff r (p ^ n_L)).mp hcast0
    have hle_r : p ^ n_L ≤ r := Nat.le_of_dvd (by omega) hdvd_r
    omega
  let _ : Algebra (FractionRing ℤ) (FractionRing (𝓞 L)) := FractionRing.liftAlgebra _ _
  let _ : Algebra.IsSeparable (FractionRing ℤ) (FractionRing (𝓞 L)) := inferInstance
  exact not_dvd_differentIdeal_of_intTrace_notMem ℤ (𝔓.asIdeal ^ (e * n_L)) (Q₀ ^ n_L)
    hPQ_eq c hc_Q htr_not_mem

/-! ## Section 4: Dedekind's Tame Different Bound & Serre's Unramified-Outside-`S` Discriminant Bound -/

/-- Block upper-triangular trace additivity over a field `k`: for any `k`-invariant subspace
`N ≤ M` of a finite-dimensional `k`-vector space `M` and `T : M →ₗ[k] M` with `∀ x ∈ N, T x ∈ N`,
`LinearMap.trace k M T = LinearMap.trace k N (T.restrict hT) + LinearMap.trace k (M ⧸ N) (N.mapQ N T hT)`. -/
lemma trace_eq_add_trace_quotient_of_invariant {k M : Type*} [Field k]
    [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    (N : Submodule k M) (T : M →ₗ[k] M) (hT : ∀ x ∈ N, T x ∈ N) :
    LinearMap.trace k M T =
      LinearMap.trace k N (T.restrict hT) +
        LinearMap.trace k (M ⧸ N) (N.mapQ N T (fun x hx => hT x hx)) := by
  let bN := Module.finBasis k N
  let bQ := Module.finBasis k (M ⧸ N)
  have hex_lift : ∀ j, ∃ c : M, Submodule.Quotient.mk c = bQ j :=
    fun j => Submodule.Quotient.mk_surjective N (bQ j)
  choose c hc_mk using hex_lift
  let v : Fin (Module.finrank k N) ⊕ Fin (Module.finrank k (M ⧸ N)) → M :=
    Sum.elim (fun i => (bN i : M)) c
  have hv_li : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    dsimp only [v, Sum.elim_inl, Sum.elim_inr] at hg
    -- Project to `M ⧸ N` via `N.mkQ` to show `g (Sum.inr j) = 0`
    have hmk0 : N.mkQ ((∑ i, g (Sum.inl i) • (bN i : M)) + ∑ j, g (Sum.inr j) • c j) = 0 := by
      rw [hg, map_zero]
    have hmk_left : N.mkQ (∑ i, g (Sum.inl i) • (bN i : M)) = 0 := by
      change Submodule.Quotient.mk (p := N) (∑ i, g (Sum.inl i) • (bN i : M)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact N.sum_mem fun i _ => N.smul_mem _ (bN i).2
    rw [map_add, hmk_left, zero_add, map_sum] at hmk0
    have hmk_right : (∑ j, g (Sum.inr j) • bQ j) = 0 := by
      have hrw : (∑ j, N.mkQ (g (Sum.inr j) • c j)) = ∑ j, g (Sum.inr j) • bQ j :=
        Finset.sum_congr rfl fun j _ => by rw [map_smul]; change _ • Submodule.Quotient.mk (c j) = _; rw [hc_mk]
      rwa [hrw] at hmk0
    have hginr : ∀ j, g (Sum.inr j) = 0 :=
      Fintype.linearIndependent_iff.mp bQ.linearIndependent (fun j => g (Sum.inr j)) hmk_right
    have hsum_inr0 : (∑ j, g (Sum.inr j) • c j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hginr j, zero_smul]
    rw [hsum_inr0, add_zero] at hg
    have hgN : (∑ i, g (Sum.inl i) • bN i) = 0 := by
      apply Subtype.ext
      simpa using hg
    have hginl : ∀ i, g (Sum.inl i) = 0 :=
      Fintype.linearIndependent_iff.mp bN.linearIndependent (fun i => g (Sum.inl i)) hgN
    rintro (i | j)
    · exact hginl i
    · exact hginr j
  have hv_span : ⊤ ≤ Submodule.span k (Set.range v) := by
    intro x _
    let qx : M ⧸ N := Submodule.Quotient.mk x
    have hqx := (Module.Basis.sum_repr bQ qx).symm
    let x_sub : M := x - ∑ j, (bQ.repr qx j) • c j
    have hx_sub_mem : x_sub ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change N.mkQ x_sub = 0
      dsimp only [x_sub]
      rw [map_sub, map_sum]
      have hrw : (∑ j, N.mkQ ((bQ.repr qx j) • c j)) = ∑ j, (bQ.repr qx j) • bQ j :=
        Finset.sum_congr rfl fun j _ => by rw [map_smul]; change _ • Submodule.Quotient.mk (c j) = _; rw [hc_mk]
      rw [hrw]
      exact sub_eq_zero.mpr hqx
    have hN_sum := (Module.Basis.sum_repr bN ⟨x_sub, hx_sub_mem⟩).symm
    have hx_eq :
        x = (∑ i, (bN.repr ⟨x_sub, hx_sub_mem⟩ i) • v (Sum.inl i)) +
              ∑ j, (bQ.repr qx j) • v (Sum.inr j) := by
      have h1 : x_sub = ∑ i, (bN.repr ⟨x_sub, hx_sub_mem⟩ i) • (bN i : M) := by
        have hsub := congrArg N.subtype hN_sum
        rw [map_sum] at hsub
        exact hsub.trans (Finset.sum_congr rfl fun i _ => by simp)
      dsimp only [v, Sum.elim_inl, Sum.elim_inr]
      rw [← h1]
      dsimp only [x_sub]
      abel
    rw [hx_eq]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
      (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩))
  let bM : Module.Basis _ k M := Module.Basis.mk hv_li hv_span
  have hbM_apply : ∀ s, bM s = v s := Module.Basis.mk_apply hv_li hv_span
  rw [LinearMap.trace_eq_matrix_trace k bM T,
    LinearMap.trace_eq_matrix_trace k bN (T.restrict hT),
    LinearMap.trace_eq_matrix_trace k bQ (N.mapQ N T (fun x hx => hT x hx))]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LinearMap.toMatrix_apply, hbM_apply, v, Sum.elim_inl]
    have hTi_mem : T (bN i) ∈ N := hT _ (bN i).2
    have hsum_N := (Module.Basis.sum_repr bN ⟨T (bN i), hTi_mem⟩).symm
    have hval_N : T (bN i) = ∑ i', (bN.repr ⟨T (bN i), hTi_mem⟩ i') • bM (Sum.inl i') := by
      have hsub := congrArg N.subtype hsum_N
      rw [map_sum] at hsub
      exact hsub.trans (Finset.sum_congr rfl fun i' _ => by simp [hbM_apply, v])
    -- Compare coefficients in `bM`
    have hrepr :
        bM.repr (T (bN i)) =
          ∑ i', (bN.repr ⟨T (bN i), hTi_mem⟩ i') • Finsupp.single (Sum.inl i') (1 : k) := by
      conv_lhs => rw [hval_N]
      simp [map_sum, map_smul, Module.Basis.repr_self]
    rw [hrepr]
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
      Sum.inl.injEq]
    rw [Finset.sum_eq_single i (fun i' _ hne => by simp [hne])
      (fun h => False.elim (h (Finset.mem_univ _)))]
    simp [LinearMap.restrict_apply]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [LinearMap.toMatrix_apply, hbM_apply, v, Sum.elim_inr]
    have hsum_M := (Module.Basis.sum_repr bM (T (c j))).symm
    have hmk_M := congrArg N.mkQ hsum_M
    rw [map_sum, Fintype.sum_sum_type] at hmk_M
    have hleft0 :
        (∑ i, N.mkQ ((bM.repr (T (c j)) (Sum.inl i)) • bM (Sum.inl i))) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hbM_apply]
      dsimp only [v]
      change Submodule.Quotient.mk (p := N) _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact N.smul_mem _ (bN i).2
    rw [hleft0, zero_add] at hmk_M
    have hright :
        Submodule.Quotient.mk (p := N) (T (c j)) =
          ∑ j', (bM.repr (T (c j)) (Sum.inr j')) • bQ j' := by
      refine hmk_M.trans (Finset.sum_congr rfl fun j' _ => ?_)
      rw [hbM_apply, map_smul]
      dsimp only [v]
      change _ • Submodule.Quotient.mk (c j') = _
      rw [hc_mk]
    have hmapQ :
        N.mapQ N T (fun x hx => hT x hx) (bQ j) =
          Submodule.Quotient.mk (p := N) (T (c j)) := by
      rw [← hc_mk j, Submodule.mapQ_apply]
    rw [hmapQ, hright]
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    rw [Finset.sum_eq_single j (fun j' _ hne => by simp [hne])
      (fun h => False.elim (h (Finset.mem_univ _)))]
    simp

/-- In a Dedekind domain `B`, for any maximal ideal `P ≠ ⊥` and any `j : ℕ`, there exists
`π ∈ P ^ j` such that `P ^ (j + 1) ⊔ Ideal.span {π} = P ^ j`, yielding a `(B ⧸ P)`-linear
isomorphism between `B ⧸ P` and the ideal quotient `(P ^ j) ⧸ (P ^ (j + 1))` inside `B ⧸ P^(j+1)`. -/
private lemma exists_uniformizer_sup_pow_succ {B : Type*} [CommRing B] [IsDedekindDomain B]
    (P : Ideal B) [P.IsMaximal] (hP0 : P ≠ ⊥) (j : ℕ) :
    ∃ π ∈ P ^ j, P ^ (j + 1) ⊔ Ideal.span {π} = P ^ j ∧ π ∉ P ^ (j + 1) := by
  have hnot_le : ¬ (P ^ j ≤ P ^ (j + 1)) := by
    intro hle
    have heq : P ^ j * 1 = P ^ j * P := by
      rw [mul_one, ← pow_succ]
      exact le_antisymm hle (Ideal.pow_le_pow_right (Nat.le_succ j))
    have hP1 : (1 : Ideal B) = P := mul_left_cancel₀ (pow_ne_zero j hP0) heq
    exact ‹P.IsMaximal›.ne_top (hP1.symm.trans Ideal.one_eq_top)
  obtain ⟨π, hπ_in, hπ_not⟩ := Set.not_subset.mp hnot_le
  have hπ_ne : π ≠ 0 := fun h0 => hπ_not (h0 ▸ (P ^ (j + 1)).zero_mem)
  have hdvd_pj : P ^ j ∣ Ideal.span {π} :=
    Ideal.dvd_iff_le.mpr ((P ^ j).span_singleton_le_iff_mem.mpr hπ_in)
  obtain ⟨R, hR⟩ := hdvd_pj
  have hP_not_dvd_R : ¬ (P ∣ R) := by
    rintro ⟨S, rfl⟩
    apply hπ_not
    have hle : Ideal.span {π} ≤ P ^ (j + 1) := by
      rw [hR, pow_succ, ← mul_assoc]
      exact Ideal.mul_le_left
    exact hle (Ideal.mem_span_singleton_self π)
  have hcop_PR : IsCoprime P R := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne_top
    have h1 := ‹P.IsMaximal›.eq_of_le hne_top le_sup_left
    have hR_le : R ≤ P := le_sup_right.trans h1.symm.le
    exact hP_not_dvd_R (Ideal.dvd_iff_le.mpr hR_le)
  have hPR_top : P ⊔ R = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcop_PR
  refine ⟨π, hπ_in, ?_, hπ_not⟩
  calc
    P ^ (j + 1) ⊔ Ideal.span {π}
      = P ^ j * P ⊔ P ^ j * R := by rw [pow_succ, hR]
    _ = P ^ j * (P ⊔ R) := (Submodule.mul_sup (P ^ j) P R).symm
    _ = P ^ j * ⊤ := by rw [hPR_top]
    _ = P ^ j := Ideal.mul_top (P ^ j)

/-- **Dedekind's Tame Different Bound**:
For any extension of number fields `K ⊆ L`, any maximal ideal `𝔓` of `𝓞 L` lying over the maximal
ideal `𝔭` of `𝓞 K` with ramification multiplicity `e = (normalizedFactors (𝔭.map)).count 𝔓`, if
`e < heightOneCharPrime 𝔓`, then `¬ (𝔓 ^ e ∣ differentIdeal (𝓞 K) (𝓞 L))`. -/
theorem not_pow_ramification_dvd_differentIdeal_of_tame
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (𝔓 : HeightOneSpectrum (𝓞 L))
    (h_over : 𝔭.asIdeal = Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) 𝔓.asIdeal)
    (htame :
      (UniqueFactorizationMonoid.normalizedFactors
        (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) 𝔭.asIdeal)).count 𝔓.asIdeal <
        heightOneCharPrime 𝔓) :
    let e : ℕ :=
      (UniqueFactorizationMonoid.normalizedFactors
        (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) 𝔭.asIdeal)).count 𝔓.asIdeal
    ¬ (𝔓.asIdeal ^ e ∣ differentIdeal (𝓞 K) (𝓞 L)) := by
  intro e
  let _ : Ideal.IsMaximal 𝔭.asIdeal := 𝔭.isMaximal
  let _ : Ideal.IsMaximal 𝔓.asIdeal := 𝔓.isMaximal
  have hmap_ne : Ideal.map (algebraMap (𝓞 K) (𝓞 L)) 𝔭.asIdeal ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective
      (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))).not.mpr 𝔭.ne_bot
  obtain ⟨Q, hsup_top, hfac_symm⟩ :=
    Ideal.eq_prime_pow_mul_coprime hmap_ne 𝔓.asIdeal
  have hfac : 𝔓.asIdeal ^ e * Q = Ideal.map (algebraMap (𝓞 K) (𝓞 L)) 𝔭.asIdeal := hfac_symm.symm
  have he_pos : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero, one_mul] at hfac
    have hQ_le : Q ≤ 𝔓.asIdeal :=
      hfac ▸ Ideal.map_le_iff_le_comap.mpr h_over.le
    exact 𝔓.isMaximal.ne_top ((sup_eq_left.mpr hQ_le).symm.trans hsup_top)
  have hcop_P : IsCoprime (𝔓.asIdeal ^ e) Q :=
    (Ideal.isCoprime_iff_sup_eq.mpr hsup_top).pow_left
  let k := 𝓞 K ⧸ 𝔭.asIdeal
  let _ : Field k := Ideal.Quotient.field 𝔭.asIdeal
  let _ : Field (𝓞 L ⧸ 𝔓.asIdeal) := Ideal.Quotient.field 𝔓.asIdeal
  let _ : Algebra k (𝓞 L ⧸ 𝔓.asIdeal) :=
    Ideal.Quotient.algebraQuotientOfLEComap h_over.le
  have hle_Pe : 𝔭.asIdeal ≤ Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) (𝔓.asIdeal ^ e) := by
    rw [← Ideal.map_le_iff_le_comap, ← hfac]
    exact Ideal.mul_le_left
  have hle_Q : 𝔭.asIdeal ≤ Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) Q := by
    rw [← Ideal.map_le_iff_le_comap, ← hfac]
    exact Ideal.mul_le_right
  let _ : Algebra k (𝓞 L ⧸ 𝔓.asIdeal ^ e) :=
    Ideal.Quotient.algebraQuotientOfLEComap hle_Pe
  let _ : Algebra k (𝓞 L ⧸ Q) :=
    Ideal.Quotient.algebraQuotientOfLEComap hle_Q
  let _ : Algebra k (𝓞 L ⧸ Ideal.map (algebraMap (𝓞 K) (𝓞 L)) 𝔭.asIdeal) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  have _ : IsScalarTower (𝓞 K) k (𝓞 L ⧸ 𝔓.asIdeal) := .of_algebraMap_eq' rfl
  have _ : IsScalarTower (𝓞 K) k (𝓞 L ⧸ 𝔓.asIdeal ^ e) := .of_algebraMap_eq' rfl
  have _ : IsScalarTower (𝓞 K) k (𝓞 L ⧸ Q) := .of_algebraMap_eq' rfl
  have _ : IsScalarTower (𝓞 K) k (𝓞 L ⧸ Ideal.map (algebraMap (𝓞 K) (𝓞 L)) 𝔭.asIdeal) :=
    .of_algebraMap_eq' rfl
  have _ : Finite (𝓞 K ⧸ 𝔭.asIdeal) :=
    (Ideal.absNorm_ne_zero_iff 𝔭.asIdeal).mp (Ideal.absNorm_eq_zero_iff.not.mpr 𝔭.ne_bot)
  have _ : Finite (𝓞 L ⧸ 𝔓.asIdeal) :=
    (Ideal.absNorm_ne_zero_iff 𝔓.asIdeal).mp (Ideal.absNorm_eq_zero_iff.not.mpr 𝔓.ne_bot)
  have _ : FiniteDimensional k (𝓞 L ⧸ 𝔓.asIdeal) :=
    Module.Finite.of_restrictScalars_finite (𝓞 K) k (𝓞 L ⧸ 𝔓.asIdeal)
  have _ : Module.Finite k (𝓞 L ⧸ Q) :=
    Module.Finite.of_restrictScalars_finite (𝓞 K) k (𝓞 L ⧸ Q)
  have _ : Module.Finite k (𝓞 L ⧸ 𝔓.asIdeal ^ e) :=
    Module.Finite.of_restrictScalars_finite (𝓞 K) k (𝓞 L ⧸ 𝔓.asIdeal ^ e)
  obtain ⟨u_bar, hu_tr⟩ : ∃ x : 𝓞 L ⧸ 𝔓.asIdeal, Algebra.trace k (𝓞 L ⧸ 𝔓.asIdeal) x ≠ 0 := by
    let _ : Fintype k := Fintype.ofFinite k
    simpa [LinearMap.ext_iff] using Algebra.trace_ne_zero k (𝓞 L ⧸ 𝔓.asIdeal)
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u_bar
  have he_ne_zero : (e : k) ≠ 0 := by
    intro he0
    have he_mem_p : (e : 𝓞 K) ∈ 𝔭.asIdeal := by
      have h1 : Ideal.Quotient.mk 𝔭.asIdeal (e : 𝓞 K) = (e : k) := map_natCast _ e
      rw [he0] at h1
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    have he_mem_P : (e : 𝓞 L) ∈ 𝔓.asIdeal := by
      have h1 : algebraMap (𝓞 K) (𝓞 L) (e : 𝓞 K) ∈ 𝔓.asIdeal := by
        rw [← Ideal.mem_comap, ← h_over]; exact he_mem_p
      simpa using h1
    obtain ⟨hp_prime, hp_in_P, _⟩ := heightOneCharPrime_spec 𝔓
    have hcop_ep : Nat.Coprime (heightOneCharPrime 𝔓) e :=
      hp_prime.coprime_iff_not_dvd.mpr fun hdvd =>
        Nat.not_le_of_gt htame (Nat.le_of_dvd (by omega) hdvd)
    have hbez := Nat.gcd_eq_gcd_ab (heightOneCharPrime 𝔓) e
    rw [hcop_ep.gcd_eq_one] at hbez
    have h1_in_P : (1 : 𝓞 L) ∈ 𝔓.asIdeal := by
      have hz := congrArg (Int.cast : ℤ → 𝓞 L) hbez
      push_cast at hz
      rw [hz]
      exact 𝔓.asIdeal.add_mem (𝔓.asIdeal.mul_mem_right _ hp_in_P)
        (𝔓.asIdeal.mul_mem_right _ he_mem_P)
    exact 𝔓.isMaximal.ne_top ((Ideal.eq_top_iff_one 𝔓.asIdeal).mpr h1_in_P)
  have htr_pow :
      ∀ (j : ℕ), 1 ≤ j → j ≤ e →
        ∀ (hle_j : 𝔭.asIdeal ≤ Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) (𝔓.asIdeal ^ j)),
          letI : Algebra k (𝓞 L ⧸ 𝔓.asIdeal ^ j) :=
            Ideal.Quotient.algebraQuotientOfLEComap hle_j
          Algebra.trace k (𝓞 L ⧸ 𝔓.asIdeal ^ j) (Ideal.Quotient.mk (𝔓.asIdeal ^ j) u) =
            (j : k) * Algebra.trace k (𝓞 L ⧸ 𝔓.asIdeal) (Ideal.Quotient.mk 𝔓.asIdeal u) := by
    intro j hj1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    induction m with
    | zero =>
      intro _ hle1
      let _ : Algebra k (𝓞 L ⧸ 𝔓.asIdeal ^ (0 + 1)) :=
        Ideal.Quotient.algebraQuotientOfLEComap hle1
      have _ : IsScalarTower (𝓞 K) k (𝓞 L ⧸ 𝔓.asIdeal ^ (0 + 1)) := .of_algebraMap_eq' rfl
      have _ : Module.Finite k (𝓞 L ⧸ 𝔓.asIdeal ^ (0 + 1)) :=
        Module.Finite.of_restrictScalars_finite (𝓞 K) k _
      let e₁ : (𝓞 L ⧸ 𝔓.asIdeal ^ (0 + 1)) ≃ₐ[k] (𝓞 L ⧸ 𝔓.asIdeal) :=
        { __ := Ideal.quotEquivOfEq (pow_one 𝔓.asIdeal)
          commutes' := Quotient.ind fun _ => rfl }
      have hcast1 : ((0 + 1 : ℕ) : k) = 1 := by simp
      rw [hcast1, one_mul]
      exact (Algebra.trace_eq_of_algEquiv e₁ (Ideal.Quotient.mk (𝔓.asIdeal ^ (0 + 1)) u)).symm
    | succ m ih =>
      set j₀ : ℕ := m + 1
      intro hje hle_succ
      have hpow_le : 𝔓.asIdeal ^ (j₀ + 1) ≤ 𝔓.asIdeal ^ j₀ :=
        Ideal.pow_le_pow_right (Nat.le_succ j₀)
      have hle_j₀ : 𝔭.asIdeal ≤ Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) (𝔓.asIdeal ^ j₀) :=
        hle_succ.trans (Ideal.comap_mono hpow_le)
      let _ : Algebra k (𝓞 L ⧸ 𝔓.asIdeal ^ (j₀ + 1)) :=
        Ideal.Quotient.algebraQuotientOfLEComap hle_succ
      let _ : Algebra k (𝓞 L ⧸ 𝔓.asIdeal ^ j₀) :=
        Ideal.Quotient.algebraQuotientOfLEComap hle_j₀
      have _ : IsScalarTower (𝓞 K) k (𝓞 L ⧸ 𝔓.asIdeal ^ (j₀ + 1)) := .of_algebraMap_eq' rfl
      have _ : IsScalarTower (𝓞 K) k (𝓞 L ⧸ 𝔓.asIdeal ^ j₀) := .of_algebraMap_eq' rfl
      have _ : Module.Finite k (𝓞 L ⧸ 𝔓.asIdeal ^ (j₀ + 1)) :=
        Module.Finite.of_restrictScalars_finite (𝓞 K) k _
      have _ : Module.Finite k (𝓞 L ⧸ 𝔓.asIdeal ^ j₀) :=
        Module.Finite.of_restrictScalars_finite (𝓞 K) k _
      have hih := ih (Nat.succ_le_succ (Nat.zero_le m)) (Nat.le_of_succ_le hje) hle_j₀
      obtain ⟨π, hπ_in, hsup_eq, hπ_not⟩ :=
        exists_uniformizer_sup_pow_succ 𝔓.asIdeal 𝔓.ne_bot j₀
      let q_alg : (𝓞 L ⧸ 𝔓.asIdeal ^ (j₀ + 1)) →ₐ[k] (𝓞 L ⧸ 𝔓.asIdeal ^ j₀) :=
        { __ := Ideal.Quotient.factor hpow_le
          commutes' := by rintro ⟨a⟩; rfl }
      let q_lin : (𝓞 L ⧸ 𝔓.asIdeal ^ (j₀ + 1)) →ₗ[k] (𝓞 L ⧸ 𝔓.asIdeal ^ j₀) :=
        q_alg.toLinearMap
      have hq_surj : Function.Surjective q_lin := Ideal.Quotient.factor_surjective hpow_le
      let N : Submodule k (𝓞 L ⧸ 𝔓.asIdeal ^ (j₀ + 1)) := LinearMap.ker q_lin
      let φ_fn : (𝓞 L ⧸ 𝔓.asIdeal) → (𝓞 L ⧸ 𝔓.asIdeal ^ (j₀ + 1)) :=
        Quotient.lift (fun b : 𝓞 L => Ideal.Quotient.mk (𝔓.asIdeal ^ (j₀ + 1)) (b * π))
          (fun b₁ b₂ hrel => by
            have hd : b₁ - b₂ ∈ 𝔓.asIdeal := Ideal.Quotient.eq.mp (Quotient.sound hrel)
            rw [Ideal.Quotient.eq]
            have hrw : b₁ * π - b₂ * π = (b₁ - b₂) * π := by ring
            rw [hrw]
            have hm : (b₁ - b₂) * π ∈ 𝔓.asIdeal * 𝔓.asIdeal ^ j₀ := Ideal.mul_mem_mul hd hπ_in
            rwa [mul_comm 𝔓.asIdeal, ← pow_succ] at hm)
      let φ_to_M : (𝓞 L ⧸ 𝔓.asIdeal) →ₗ[k] (𝓞 L ⧸ 𝔓.asIdeal ^ (j₀ + 1)) :=
        { toFun := φ_fn
          map_add' := fun x₁ x₂ => by
            obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
            obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
            change Ideal.Quotient.mk _ ((b₁ + b₂) * π) =
              Ideal.Quotient.mk _ (b₁ * π) + Ideal.Quotient.mk _ (b₂ * π)
            rw [add_mul, map_add]
          map_smul' := fun r x => by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
            change Ideal.Quotient.mk (𝔓.asIdeal ^ (j₀ + 1)) ((algebraMap (𝓞 K) (𝓞 L) a * b) * π) =
              Ideal.Quotient.mk (𝔓.asIdeal ^ (j₀ + 1)) (algebraMap (𝓞 K) (𝓞 L) a) *
                Ideal.Quotient.mk (𝔓.asIdeal ^ (j₀ + 1)) (b * π)
            rw [← map_mul, mul_assoc] }
      have hφ_mem_N : ∀ x : 𝓞 L ⧸ 𝔓.asIdeal, φ_to_M x ∈ N := by
        intro x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (𝔓.asIdeal ^ j₀) (b * π) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact (𝔓.asIdeal ^ j₀).mul_mem_left b hπ_in
      let φ : (𝓞 L ⧸ 𝔓.asIdeal) →ₗ[k] N := φ_to_M.codRestrict N hφ_mem_N
      have hφ_inj : Function.Injective φ := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro x hx
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [LinearMap.mem_ker] at hx
        have hval := congrArg Subtype.val hx
        change Ideal.Quotient.mk (𝔓.asIdeal ^ (j₀ + 1)) (b * π) = 0 at hval
        rw [Ideal.Quotient.eq_zero_iff_mem] at hval
        have hb_in_P : b ∈ 𝔓.asIdeal := by
          by_contra hb_not
          have hcop_b : IsCoprime 𝔓.asIdeal (Ideal.span {b}) := by
            rw [Ideal.isCoprime_iff_sup_eq]
            by_contra hne_top
            have h1 := 𝔓.isMaximal.eq_of_le hne_top le_sup_left
            exact hb_not (𝔓.asIdeal.span_singleton_le_iff_mem.mp (le_sup_right.trans h1.symm.le))
          obtain ⟨p_el, hp_el, s_el, hs_el, hps⟩ := Ideal.isCoprime_iff_exists.mp hcop_b
          obtain ⟨r_el, rfl⟩ := Ideal.mem_span_singleton.mp hs_el
          have hπ_eq : π = p_el * π + r_el * (b * π) := by
            calc
              π = (p_el + b * r_el) * π := by rw [hps, one_mul]
              _ = p_el * π + r_el * (b * π) := by ring
          have h1 : p_el * π ∈ 𝔓.asIdeal ^ (j₀ + 1) := by
            have hm : p_el * π ∈ 𝔓.asIdeal * 𝔓.asIdeal ^ j₀ := Ideal.mul_mem_mul hp_el hπ_in
            rwa [mul_comm 𝔓.asIdeal, ← pow_succ] at hm
          have h2 : r_el * (b * π) ∈ 𝔓.asIdeal ^ (j₀ + 1) :=
            (𝔓.asIdeal ^ (j₀ + 1)).mul_mem_left r_el hval
          exact hπ_not (hπ_eq ▸ (𝔓.asIdeal ^ (j₀ + 1)).add_mem h1 h2)
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hb_in_P
      have hφ_surj : Function.Surjective φ := by
        rintro ⟨y, hy⟩
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        change Ideal.Quotient.mk (𝔓.asIdeal ^ j₀) a = 0 at hy
        rw [Ideal.Quotient.eq_zero_iff_mem, ← hsup_eq] at hy
        obtain ⟨p₁, hp₁, s₁, hs₁, ha_eq⟩ := Submodule.mem_sup.mp hy
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hs₁
        refine ⟨Ideal.Quotient.mk 𝔓.asIdeal b, Subtype.ext ?_⟩
        change Ideal.Quotient.mk (𝔓.asIdeal ^ (j₀ + 1)) (b * π) =
          Ideal.Quotient.mk (𝔓.asIdeal ^ (j₀ + 1)) a
        rw [← ha_eq, mul_comm π b, Ideal.Quotient.eq]
        have hdiff : b * π - (p₁ + b * π) = -p₁ := by ring
        rw [hdiff]
        exact (𝔓.asIdeal ^ (j₀ + 1)).neg_mem hp₁
      let e_N : (𝓞 L ⧸ 𝔓.asIdeal) ≃ₗ[k] N := LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
      let e_Q : ((𝓞 L ⧸ 𝔓.asIdeal ^ (j₀ + 1)) ⧸ N) ≃ₗ[k] (𝓞 L ⧸ 𝔓.asIdeal ^ j₀) :=
        q_lin.quotKerEquivOfSurjective hq_surj
      let T : (𝓞 L ⧸ 𝔓.asIdeal ^ (j₀ + 1)) →ₗ[k] (𝓞 L ⧸ 𝔓.asIdeal ^ (j₀ + 1)) :=
        Algebra.lmul k (𝓞 L ⧸ 𝔓.asIdeal ^ (j₀ + 1))
          (Ideal.Quotient.mk (𝔓.asIdeal ^ (j₀ + 1)) u)
      have hT_inv : ∀ x ∈ N, T x ∈ N := by
        intro x hx
        rw [LinearMap.mem_ker] at hx ⊢
        change q_alg (Ideal.Quotient.mk (𝔓.asIdeal ^ (j₀ + 1)) u * x) = 0
        rw [map_mul, show q_alg x = q_lin x from rfl, hx, mul_zero]
      have htr_split := trace_eq_add_trace_quotient_of_invariant N T hT_inv
      have hconj_N :
          e_N.conj (Algebra.lmul k (𝓞 L ⧸ 𝔓.asIdeal) (Ideal.Quotient.mk 𝔓.asIdeal u)) =
            T.restrict hT_inv := by
        apply LinearMap.ext
        intro y
        obtain ⟨x, rfl⟩ := e_N.surjective y
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        apply Subtype.ext
        simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply, LinearMap.restrict_apply]
        change Ideal.Quotient.mk (𝔓.asIdeal ^ (j₀ + 1)) ((u * b) * π) =
          Ideal.Quotient.mk (𝔓.asIdeal ^ (j₀ + 1)) u *
            Ideal.Quotient.mk (𝔓.asIdeal ^ (j₀ + 1)) (b * π)
        rw [← map_mul, mul_assoc]
      have hconj_Q :
          e_Q.symm.conj (Algebra.lmul k (𝓞 L ⧸ 𝔓.asIdeal ^ j₀)
            (Ideal.Quotient.mk (𝔓.asIdeal ^ j₀) u)) =
            N.mapQ N T (fun x hx => hT_inv x hx) := by
        apply LinearMap.ext
        intro z
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N z
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        apply e_Q.injective
        simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, Submodule.mapQ_apply]
        rfl
      change LinearMap.trace k (𝓞 L ⧸ 𝔓.asIdeal ^ (j₀ + 1)) T = _
      rw [htr_split, ← hconj_N, LinearMap.trace_conj', ← hconj_Q, LinearMap.trace_conj']
      change Algebra.trace k (𝓞 L ⧸ 𝔓.asIdeal) (Ideal.Quotient.mk 𝔓.asIdeal u) +
        Algebra.trace k (𝓞 L ⧸ 𝔓.asIdeal ^ j₀) (Ideal.Quotient.mk (𝔓.asIdeal ^ j₀) u) = _
      rw [hih]
      dsimp only [j₀]
      push_cast
      ring
  have htr_Pe := htr_pow e he_pos le_rfl hle_Pe
  let e_crt : (𝓞 L ⧸ Ideal.map (algebraMap (𝓞 K) (𝓞 L)) 𝔭.asIdeal) ≃ₐ[k]
      ((𝓞 L ⧸ 𝔓.asIdeal ^ e) × (𝓞 L ⧸ Q)) :=
    { __ := (Ideal.quotEquivOfEq hfac.symm).trans
              (Ideal.quotientMulEquivQuotientProd (𝔓.asIdeal ^ e) Q hcop_P)
      commutes' := Quotient.ind fun _ => rfl }
  obtain ⟨x, hx⟩ :=
    Ideal.Quotient.mk_surjective (e_crt.symm (Ideal.Quotient.mk (𝔓.asIdeal ^ e) u, 0))
  have hx_in_Q : x ∈ Q := by
    have h2 := congrArg Prod.snd (e_crt.apply_symm_apply (Ideal.Quotient.mk (𝔓.asIdeal ^ e) u, 0))
    rw [← hx] at h2
    simpa [e_crt, Ideal.Quotient.eq_zero_iff_mem] using h2
  have hx_tr_not_mem : Algebra.intTrace (𝓞 K) (𝓞 L) x ∉ 𝔭.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Algebra.trace_quotient_eq_of_isDedekindDomain, hx]
    change Algebra.trace k (𝓞 L ⧸ Ideal.map (algebraMap (𝓞 K) (𝓞 L)) 𝔭.asIdeal)
      (e_crt.symm (Ideal.Quotient.mk (𝔓.asIdeal ^ e) u, 0)) ≠ 0
    rw [← Algebra.trace_eq_of_algEquiv e_crt, e_crt.apply_symm_apply, Algebra.trace_prod_apply,
      map_zero, add_zero, htr_Pe]
    exact mul_ne_zero he_ne_zero hu_tr
  let _ : Algebra (FractionRing (𝓞 K)) (FractionRing (𝓞 L)) := FractionRing.liftAlgebra _ _
  let _ : Algebra.IsSeparable (FractionRing (𝓞 K)) (FractionRing (𝓞 L)) := inferInstance
  exact not_dvd_differentIdeal_of_intTrace_notMem (𝓞 K) (𝔓.asIdeal ^ e) Q hfac x hx_in_Q
    hx_tr_not_mem

/-- If `𝔓` lies over `𝔭`, then `Ideal.absNorm 𝔭.asIdeal ≤ Ideal.absNorm 𝔓.asIdeal`. -/
lemma absNorm_le_of_comap_eq
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (𝔓 : HeightOneSpectrum (𝓞 L))
    (h_over : 𝔭.asIdeal = Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) 𝔓.asIdeal) :
    Ideal.absNorm 𝔭.asIdeal ≤ Ideal.absNorm 𝔓.asIdeal := by
  let _ : Ideal.IsMaximal 𝔭.asIdeal := 𝔭.isMaximal
  let _ : Ideal.IsMaximal 𝔓.asIdeal := 𝔓.isMaximal
  let _ : Field (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  let _ : Field (𝓞 L ⧸ 𝔓.asIdeal) := Ideal.Quotient.field 𝔓.asIdeal
  let _ : Algebra (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 L ⧸ 𝔓.asIdeal) :=
    Ideal.Quotient.algebraQuotientOfLEComap h_over.le
  have _ : Finite (𝓞 L ⧸ 𝔓.asIdeal) :=
    (Ideal.absNorm_ne_zero_iff 𝔓.asIdeal).mp (Ideal.absNorm_eq_zero_iff.not.mpr 𝔓.ne_bot)
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_le_card_of_injective (algebraMap (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 L ⧸ 𝔓.asIdeal))
    (RingHom.injective _)

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra in
private lemma differentIdeal_dvd_differentIdeal_int
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    differentIdeal (𝓞 K) (𝓞 L) ∣ differentIdeal ℤ (𝓞 L) := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 K) (𝓞 L)]
  exact dvd_mul_right _ _

private lemma hone_lt_norm {F : Type*} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    1 < Ideal.absNorm w.asIdeal :=
  lt_of_lt_of_le (heightOneCharPrime_spec w).1.one_lt (heightOneCharPrime_spec w).2.2

/-- **Serre–Dedekind–Hensel Discriminant Bound for Extensions Unramified Outside `S`** (Serre 1981):
For every extension of algebraic number fields `K ⊆ L` of relative degree
`m = Module.finrank K L` and absolute degree `n_L = Module.finrank ℚ L`, and every finite set
`S : Finset (HeightOneSpectrum (𝓞 K))` such that every height-one prime `𝔓` of `𝓞 L` dividing
`differentIdeal (𝓞 K) (𝓞 L)` with `Module.finrank K L < heightOneCharPrime 𝔓` lies over a prime in
`S`, we have
`((NumberField.discr L).natAbs : ℝ) ≤ (m : ℝ) ^ (m * n_L ^ 2) * ((NumberField.discr K).natAbs : ℝ) ^ m * (∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ)) ^ (m - 1)`. -/
theorem natAbs_discr_le_of_unramified_outside
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hunram : ∀ 𝔓 : HeightOneSpectrum (𝓞 L),
      𝔓.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L) →
      Module.finrank K L < heightOneCharPrime 𝔓 →
      ∃ v ∈ S, v.asIdeal = Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) 𝔓.asIdeal) :
    let m : ℕ := Module.finrank K L
    let n_L : ℕ := Module.finrank ℚ L
    ((NumberField.discr L).natAbs : ℝ) ≤
      (m : ℝ) ^ (m * n_L ^ 2) *
        ((NumberField.discr K).natAbs : ℝ) ^ m *
        (∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ)) ^ (m - 1) := by
  intro m n_L
  have hm_pos : 1 ≤ m := Module.finrank_pos
  have hnL_pos : 1 ≤ n_L := Module.finrank_pos
  let 𝔇 : Ideal (𝓞 L) := differentIdeal (𝓞 K) (𝓞 L)
  have h𝔇_ne : 𝔇 ≠ ⊥ := differentIdeal_ne_bot
  let expD : HeightOneSpectrum (𝓞 L) → ℕ :=
    fun 𝔓 => (UniqueFactorizationMonoid.normalizedFactors 𝔇).count 𝔓.asIdeal
  let P_all : Finset (HeightOneSpectrum (𝓞 L)) := idealPrimeFactors 𝔇
  -- Exact prime-power factorization `𝔇 = ∏ 𝔓 ∈ P_all, 𝔓.asIdeal ^ (expD 𝔓)`
  have h𝔇_eq : 𝔇 = ∏ 𝔓 ∈ P_all, 𝔓.asIdeal ^ (expD 𝔓) := by
    have hall_dvd : ∀ 𝔓 : HeightOneSpectrum (𝓞 L), 𝔓.asIdeal ^ (expD 𝔓) ∣ 𝔇 := by
      intro 𝔓
      have hle_mult :
          Multiset.replicate (expD 𝔓) 𝔓.asIdeal ≤
            UniqueFactorizationMonoid.normalizedFactors 𝔇 := by
        rw [Multiset.le_iff_count]
        intro a; rw [Multiset.count_replicate]
        split_ifs with ha
        · subst ha; exact le_rfl
        · exact Nat.zero_le _
      have hd := Multiset.prod_dvd_prod_of_le hle_mult
      rw [Multiset.prod_replicate] at hd
      exact hd.trans (UniqueFactorizationMonoid.prod_normalizedFactors h𝔇_ne).dvd
    have hprod_ne : (∏ 𝔓 ∈ P_all, 𝔓.asIdeal ^ (expD 𝔓)) ≠ ⊥ := by
      -- Product of nonzero ideals in an integral domain is nonzero
      have h0 :
          ∀ T : Finset (HeightOneSpectrum (𝓞 L)),
            (∏ 𝔓 ∈ T, 𝔓.asIdeal ^ (expD 𝔓)) ≠ ⊥ := by
        intro T
        induction T using Finset.cons_induction with
        | empty => simp [Ideal.one_eq_top]
        | cons u U _ ih =>
          rw [Finset.prod_cons]
          exact mul_ne_zero (pow_ne_zero _ u.ne_bot) ih
      exact h0 P_all
    -- Compare `normalizedFactors` of `𝔇` and `∏ 𝔓 ∈ P_all, 𝔓 ^ expD 𝔓`
    have hprod_dvd_𝔇 : (∏ 𝔓 ∈ P_all, 𝔓.asIdeal ^ (expD 𝔓)) ∣ 𝔇 := by
      have hfin :
          ∀ T : Finset (HeightOneSpectrum (𝓞 L)),
            (∏ 𝔓 ∈ T, 𝔓.asIdeal ^ (expD 𝔓)) ∣ 𝔇 := by
        intro T
        induction T using Finset.cons_induction with
        | empty => simp
        | cons u U hu ih =>
          rw [Finset.prod_cons]
          have hcop : IsCoprime (u.asIdeal ^ (expD u)) (∏ 𝔓 ∈ U, 𝔓.asIdeal ^ (expD 𝔓)) := by
            refine IsCoprime.pow_left (IsCoprime.prod_right fun v hv => IsCoprime.pow_right ?_)
            rw [Ideal.isCoprime_iff_sup_eq]
            by_contra hne_top
            have h1 := u.isMaximal.eq_of_le hne_top le_sup_left
            have h2 := v.isMaximal.eq_of_le hne_top le_sup_right
            exact hu (HeightOneSpectrum.ext (h1.trans h2.symm) ▸ hv)
          exact hcop.mul_dvd (hall_dvd u) ih
      exact hfin P_all
    have h𝔇_dvd_prod : 𝔇 ∣ (∏ 𝔓 ∈ P_all, 𝔓.asIdeal ^ (expD 𝔓)) := by
      -- `(normalizedFactors 𝔇).prod` divides `∏ 𝔓 ∈ P_all, 𝔓 ^ expD 𝔓`
      have hnf_eq_prod :
          (UniqueFactorizationMonoid.normalizedFactors 𝔇).prod = 𝔇 :=
        associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors h𝔇_ne)
      rw [← hnf_eq_prod]
      -- Show `normalizedFactors 𝔇 ≤ ∑ 𝔓 ∈ P_all, Multiset.replicate (expD 𝔓) 𝔓.asIdeal`
      let M_sum : Multiset (Ideal (𝓞 L)) :=
        P_all.val.bind fun 𝔓 => Multiset.replicate (expD 𝔓) 𝔓.asIdeal
      have hle_M : UniqueFactorizationMonoid.normalizedFactors 𝔇 ≤ M_sum := by
        rw [Multiset.le_iff_count]
        intro I
        by_cases hmem : I ∈ UniqueFactorizationMonoid.normalizedFactors 𝔇
        · have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor I hmem
          have hprime := Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)
          have hne0 := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hmem
          let 𝔓₀ : HeightOneSpectrum (𝓞 L) := ⟨I, hprime, hne0⟩
          have h𝔓₀_in : 𝔓₀ ∈ P_all :=
            mem_idealPrimeFactors_of_mem_normalizedFactors 𝔓₀ hmem
          have hcnt_le :
              expD 𝔓₀ ≤ M_sum.count I := by
            dsimp only [M_sum]
            obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h𝔓₀_in
            rw [ht, Multiset.cons_bind, Multiset.count_add]
            have hc1 : (Multiset.replicate (expD 𝔓₀) 𝔓₀.asIdeal).count I = expD 𝔓₀ := by
              dsimp only [𝔓₀]; simp
            omega
          exact hcnt_le
        · rw [Multiset.count_eq_zero.mpr hmem]; exact Nat.zero_le _
      have hM_prod : M_sum.prod = ∏ 𝔓 ∈ P_all, 𝔓.asIdeal ^ (expD 𝔓) := by
        dsimp only [M_sum, Finset.prod]
        rw [Multiset.prod_bind]
        simp [Multiset.prod_replicate]
      rw [← hM_prod]
      exact Multiset.prod_dvd_prod_of_le hle_M
    exact associated_iff_eq.mp (associated_of_dvd_dvd h𝔇_dvd_prod hprod_dvd_𝔇)
  have h𝔇_norm :
      Ideal.absNorm 𝔇 = ∏ 𝔓 ∈ P_all, (Ideal.absNorm 𝔓.asIdeal) ^ (expD 𝔓) := by
    conv_lhs => rw [h𝔇_eq]
    rw [map_prod]
    exact Finset.prod_congr rfl fun 𝔓 _ => map_pow _ _ _
  -- Split `P_all` into `P_wild` (`heightOneCharPrime 𝔓 ≤ m`) and `P_tame` (`m < heightOneCharPrime 𝔓`)
  let P_wild : Finset (HeightOneSpectrum (𝓞 L)) :=
    P_all.filter fun 𝔓 => heightOneCharPrime 𝔓 ≤ m
  let P_tame : Finset (HeightOneSpectrum (𝓞 L)) :=
    P_all.filter fun 𝔓 => m < heightOneCharPrime 𝔓
  have hP_split :
      (∏ 𝔓 ∈ P_all, (Ideal.absNorm 𝔓.asIdeal) ^ (expD 𝔓)) =
        (∏ 𝔓 ∈ P_wild, (Ideal.absNorm 𝔓.asIdeal) ^ (expD 𝔓)) *
          (∏ 𝔓 ∈ P_tame, (Ideal.absNorm 𝔓.asIdeal) ^ (expD 𝔓)) := by
    have hunion : P_all = P_wild ∪ P_tame := by
      ext 𝔓
      simp only [P_wild, P_tame, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => by by_cases hle : heightOneCharPrime 𝔓 ≤ m
                         · exact Or.inl ⟨h, hle⟩
                         · exact Or.inr ⟨h, by omega⟩,
        fun h => h.elim And.left And.left⟩
    have hdisj : Disjoint P_wild P_tame := by
      rw [Finset.disjoint_left]
      intro 𝔓 h1 h2
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      omega
    conv_lhs => rw [hunion]
    exact Finset.prod_union hdisj
  -- 1. Wild bound: `∏ 𝔓 ∈ P_wild, N(𝔓) ^ expD 𝔓 ≤ m ^ (m * n_L ^ 2)`
  have hwild_bound :
      (∏ 𝔓 ∈ P_wild, (Ideal.absNorm 𝔓.asIdeal) ^ (expD 𝔓)) ≤ m ^ (m * n_L ^ 2) := by
    have h𝔇_dvd_int : 𝔇 ∣ differentIdeal ℤ (𝓞 L) := differentIdeal_dvd_differentIdeal_int
    let WildPrimes : Finset ℕ := Finset.Icc 1 m
    have hmaps_wild : ∀ 𝔓 ∈ P_wild, heightOneCharPrime 𝔓 ∈ WildPrimes := by
      intro 𝔓 h𝔓
      have hle := (Finset.mem_filter.mp h𝔓).2
      have hp1 := (heightOneCharPrime_spec 𝔓).1.pos
      exact Finset.mem_Icc.mpr ⟨hp1, hle⟩
    rw [← Finset.prod_fiberwise_of_maps_to hmaps_wild]
    have hfib_le :
        ∀ p ∈ WildPrimes,
          (∏ 𝔓 ∈ P_wild with heightOneCharPrime 𝔓 = p,
            (Ideal.absNorm 𝔓.asIdeal) ^ (expD 𝔓)) ≤ m ^ (n_L ^ 2) := by
      intro p hp_in
      by_cases hp_prime : p.Prime
      · let Fib := P_wild.filter fun 𝔓 => heightOneCharPrime 𝔓 = p
        let I_p : Ideal (𝓞 L) := Ideal.span {(p : 𝓞 L)}
        have hIp_ne : I_p ≠ ⊥ := by
          dsimp only [I_p]; rw [ne_eq, Ideal.span_singleton_eq_bot]
          exact Nat.cast_ne_zero.mpr hp_prime.ne_zero
        let ep : HeightOneSpectrum (𝓞 L) → ℕ :=
          fun 𝔓 => (UniqueFactorizationMonoid.normalizedFactors I_p).count 𝔓.asIdeal
        have hexp_le_ep : ∀ 𝔓 ∈ Fib, expD 𝔓 ≤ ep 𝔓 * n_L := by
          intro 𝔓 h𝔓_fib
          have hpeq : heightOneCharPrime 𝔓 = p := (Finset.mem_filter.mp h𝔓_fib).2
          by_contra hgt
          push Not at hgt
          have hle_exp : ep 𝔓 * n_L ≤ expD 𝔓 := hgt.le
          have hd1 : 𝔓.asIdeal ^ (ep 𝔓 * n_L) ∣ 𝔓.asIdeal ^ (expD 𝔓) :=
            pow_dvd_pow 𝔓.asIdeal hle_exp
          have h𝔓_all : 𝔓 ∈ P_all := (Finset.mem_filter.mp (Finset.mem_filter.mp h𝔓_fib).1).1
          have hd2 : 𝔓.asIdeal ^ (expD 𝔓) ∣ 𝔇 := by
            rw [h𝔇_eq]
            exact Finset.dvd_prod_of_mem _ h𝔓_all
          have hd3 : 𝔓.asIdeal ^ (ep 𝔓 * n_L) ∣ differentIdeal ℤ (𝓞 L) :=
            (hd1.trans hd2).trans h𝔇_dvd_int
          have hhensel := not_pow_mul_finrank_dvd_differentIdeal_int 𝔓
          dsimp only at hhensel
          rw [hpeq] at hhensel
          exact hhensel hd3
        have hprod_ep_dvd : (∏ 𝔓 ∈ Fib, 𝔓.asIdeal ^ (ep 𝔓)) ∣ I_p := by
          have hall_ep : ∀ 𝔓 : HeightOneSpectrum (𝓞 L), 𝔓.asIdeal ^ (ep 𝔓) ∣ I_p := by
            intro 𝔓
            have hle_m :
                Multiset.replicate (ep 𝔓) 𝔓.asIdeal ≤
                  UniqueFactorizationMonoid.normalizedFactors I_p := by
              rw [Multiset.le_iff_count]; intro a; rw [Multiset.count_replicate]
              split_ifs with ha
              · subst ha; exact le_rfl
              · exact Nat.zero_le _
            have hd := Multiset.prod_dvd_prod_of_le hle_m
            rw [Multiset.prod_replicate] at hd
            exact hd.trans (UniqueFactorizationMonoid.prod_normalizedFactors hIp_ne).dvd
          have hfin : ∀ T : Finset (HeightOneSpectrum (𝓞 L)),
              (∏ 𝔓 ∈ T, 𝔓.asIdeal ^ (ep 𝔓)) ∣ I_p := by
            intro T
            induction T using Finset.cons_induction with
            | empty => simp
            | cons u U hu ih =>
              rw [Finset.prod_cons]
              have hcop : IsCoprime (u.asIdeal ^ (ep u)) (∏ 𝔓 ∈ U, 𝔓.asIdeal ^ (ep 𝔓)) := by
                refine IsCoprime.pow_left (IsCoprime.prod_right fun v hv => IsCoprime.pow_right ?_)
                rw [Ideal.isCoprime_iff_sup_eq]; by_contra hne_top
                have h1 := u.isMaximal.eq_of_le hne_top le_sup_left
                have h2 := v.isMaximal.eq_of_le hne_top le_sup_right
                exact hu (HeightOneSpectrum.ext (h1.trans h2.symm) ▸ hv)
              exact hcop.mul_dvd (hall_ep u) ih
          exact hfin Fib
        obtain ⟨R_p, hRp⟩ := hprod_ep_dvd
        have hRp_ne : R_p ≠ ⊥ := fun h0 => hIp_ne (by rw [hRp, h0, Ideal.mul_bot])
        have hRp_pos : 1 ≤ Ideal.absNorm R_p :=
          Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hRp_ne)
        have hIp_norm : Ideal.absNorm I_p = p ^ n_L := by
          dsimp only [I_p, n_L]
          rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
        have hprod_ep_le :
            (∏ 𝔓 ∈ Fib, (Ideal.absNorm 𝔓.asIdeal) ^ (ep 𝔓)) ≤ p ^ n_L := by
          have hmul :
              (∏ 𝔓 ∈ Fib, (Ideal.absNorm 𝔓.asIdeal) ^ (ep 𝔓)) * Ideal.absNorm R_p = p ^ n_L := by
            rw [← hIp_norm]; conv_rhs => rw [hRp]
            rw [map_mul, map_prod]
            congr 1
            exact Finset.prod_congr rfl fun 𝔓 _ => (map_pow _ _ _).symm
          exact (Nat.le_mul_of_pos_right _ hRp_pos).trans hmul.le
        have hp_le_m : p ≤ m := (Finset.mem_Icc.mp hp_in).2
        calc
          (∏ 𝔓 ∈ Fib, (Ideal.absNorm 𝔓.asIdeal) ^ (expD 𝔓))
            ≤ ∏ 𝔓 ∈ Fib, (Ideal.absNorm 𝔓.asIdeal) ^ (ep 𝔓 * n_L) := by
              refine Finset.prod_le_prod fun 𝔓 h𝔓 => ?_
              have hN1 : 1 ≤ Ideal.absNorm 𝔓.asIdeal := (hone_lt_norm 𝔓).le
              exact Nat.pow_le_pow_right hN1 (hexp_le_ep 𝔓 h𝔓)
          _ = (∏ 𝔓 ∈ Fib, (Ideal.absNorm 𝔓.asIdeal) ^ (ep 𝔓)) ^ n_L := by
              simp_rw [pow_mul]
              rw [Finset.prod_pow]
          _ ≤ (p ^ n_L) ^ n_L := Nat.pow_le_pow_left hprod_ep_le n_L
          _ = p ^ (n_L ^ 2) := by rw [← pow_mul, sq]
          _ ≤ m ^ (n_L ^ 2) := Nat.pow_le_pow_left hp_le_m _
      · have hempty : (P_wild.filter fun 𝔓 => heightOneCharPrime 𝔓 = p) = ∅ := by
          ext 𝔓
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ heq
          exact hp_prime (heq ▸ (heightOneCharPrime_spec 𝔓).1)
        change (∏ 𝔓 ∈ P_wild.filter (fun 𝔓 => heightOneCharPrime 𝔓 = p), _) ≤ _
        rw [hempty, Finset.prod_empty]
        exact Nat.one_le_pow _ _ hm_pos
    calc
      (∏ p ∈ WildPrimes,
          ∏ 𝔓 ∈ P_wild with heightOneCharPrime 𝔓 = p,
            (Ideal.absNorm 𝔓.asIdeal) ^ (expD 𝔓))
        ≤ ∏ _p ∈ WildPrimes, m ^ (n_L ^ 2) := Finset.prod_le_prod fun p hp => hfib_le p hp
      _ = (m ^ (n_L ^ 2)) ^ WildPrimes.card := Finset.prod_const _
      _ = m ^ (m * n_L ^ 2) := by
          have hc : WildPrimes.card = m := by dsimp only [WildPrimes]; rw [Nat.card_Icc]; omega
          rw [hc, ← pow_mul, mul_comm]
  -- 2. Tame bound: `∏ 𝔓 ∈ P_tame, N(𝔓) ^ expD 𝔓 ≤ (∏ v ∈ S, N(v)) ^ (m - 1)`
  have htame_bound :
      (∏ 𝔓 ∈ P_tame, (Ideal.absNorm 𝔓.asIdeal) ^ (expD 𝔓)) ≤
        (∏ v ∈ S, Ideal.absNorm v.asIdeal) ^ (m - 1) := by
    -- Map each `𝔓 ∈ P_tame` to its unique `v ∈ S` under `𝔓`
    have hex_under :
        ∀ 𝔓 : HeightOneSpectrum (𝓞 L),
          ∃ v : HeightOneSpectrum (𝓞 K),
            (𝔓 ∈ P_tame → v ∈ S ∧ v.asIdeal = Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) 𝔓.asIdeal) := by
      intro 𝔓
      by_cases h𝔓 : 𝔓 ∈ P_tame
      · have h𝔓_all : 𝔓 ∈ P_all := (Finset.mem_filter.mp h𝔓).1
        have hgt : m < heightOneCharPrime 𝔓 := (Finset.mem_filter.mp h𝔓).2
        -- `𝔓 ∈ idealPrimeFactors 𝔇` implies `𝔓.asIdeal ∣ 𝔇`
        have hdvd_𝔇 : 𝔓.asIdeal ∣ 𝔇 := by
          dsimp only [P_all, idealPrimeFactors] at h𝔓_all
          rcases Finset.mem_biUnion.mp h𝔓_all with ⟨P_sub, _, hmem_if⟩
          split_ifs at hmem_if with hcond
          · have heq := Finset.mem_singleton.mp hmem_if
            have hId : 𝔓.asIdeal = P_sub.1 := congrArg HeightOneSpectrum.asIdeal heq
            rw [hId]
            exact UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
              (Multiset.mem_toFinset.mp P_sub.2)
          · exact False.elim (Finset.notMem_empty _ hmem_if)
        obtain ⟨v, hvS, hv_eq⟩ := hunram 𝔓 hdvd_𝔇 hgt
        exact ⟨v, fun _ => ⟨hvS, hv_eq⟩⟩
      ·-- Pick any height-one prime (e.g. above 2) as dummy value
        obtain ⟨M_id, hM_max⟩ := Ideal.exists_maximal (𝓞 K)
        have hM_ne : M_id ≠ ⊥ := Ideal.IsMaximal.ne_bot_of_isIntegral_int M_id
        exact ⟨⟨M_id, hM_max.isPrime, hM_ne⟩, fun h => False.elim (h𝔓 h)⟩
    choose underS hunderS using hex_under
    have hmaps_tame : ∀ 𝔓 ∈ P_tame, underS 𝔓 ∈ S := fun 𝔓 h𝔓 => (hunderS 𝔓 h𝔓).1
    rw [← Finset.prod_fiberwise_of_maps_to hmaps_tame, ← Finset.prod_pow]
    refine Finset.prod_le_prod fun v hvS => ?_
    let Fib := P_tame.filter fun 𝔓 => underS 𝔓 = v
    change (∏ 𝔓 ∈ Fib, (Ideal.absNorm 𝔓.asIdeal) ^ (expD 𝔓)) ≤
      (Ideal.absNorm v.asIdeal) ^ (m - 1)
    by_cases hFib_ne : Fib.Nonempty
    · obtain ⟨𝔓₀, h𝔓₀⟩ := hFib_ne
      let I_v : Ideal (𝓞 L) := Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal
      have hIv_ne : I_v ≠ ⊥ :=
        (Ideal.map_eq_bot_iff_of_injective
          (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))).not.mpr v.ne_bot
      have hIv_norm : Ideal.absNorm I_v = (Ideal.absNorm v.asIdeal) ^ m := by
        dsimp only [I_v, m]
        rw [Ideal.absNorm_algebraMap, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
      let ev : HeightOneSpectrum (𝓞 L) → ℕ :=
        fun 𝔓 => (UniqueFactorizationMonoid.normalizedFactors I_v).count 𝔓.asIdeal
      have hprod_ev_dvd : (∏ 𝔓 ∈ Fib, 𝔓.asIdeal ^ (ev 𝔓)) ∣ I_v := by
        have hall_ev : ∀ 𝔓 : HeightOneSpectrum (𝓞 L), 𝔓.asIdeal ^ (ev 𝔓) ∣ I_v := by
          intro 𝔓
          have hle_m :
              Multiset.replicate (ev 𝔓) 𝔓.asIdeal ≤
                UniqueFactorizationMonoid.normalizedFactors I_v := by
            rw [Multiset.le_iff_count]; intro a; rw [Multiset.count_replicate]
            split_ifs with ha
            · subst ha; exact le_rfl
            · exact Nat.zero_le _
          have hd := Multiset.prod_dvd_prod_of_le hle_m
          rw [Multiset.prod_replicate] at hd
          exact hd.trans (UniqueFactorizationMonoid.prod_normalizedFactors hIv_ne).dvd
        have hfin : ∀ T : Finset (HeightOneSpectrum (𝓞 L)),
            (∏ 𝔓 ∈ T, 𝔓.asIdeal ^ (ev 𝔓)) ∣ I_v := by
          intro T
          induction T using Finset.cons_induction with
          | empty => simp
          | cons u U hu ih =>
            rw [Finset.prod_cons]
            have hcop : IsCoprime (u.asIdeal ^ (ev u)) (∏ 𝔓 ∈ U, 𝔓.asIdeal ^ (ev 𝔓)) := by
              refine IsCoprime.pow_left (IsCoprime.prod_right fun w hw => IsCoprime.pow_right ?_)
              rw [Ideal.isCoprime_iff_sup_eq]; by_contra hne_top
              have h1 := u.isMaximal.eq_of_le hne_top le_sup_left
              have h2 := w.isMaximal.eq_of_le hne_top le_sup_right
              exact hu (HeightOneSpectrum.ext (h1.trans h2.symm) ▸ hw)
            exact hcop.mul_dvd (hall_ev u) ih
        exact hfin Fib
      obtain ⟨R_v, hRv⟩ := hprod_ev_dvd
      have hRv_ne : R_v ≠ ⊥ := fun h0 => hIv_ne (by rw [hRv, h0, Ideal.mul_bot])
      have hRv_pos : 1 ≤ Ideal.absNorm R_v :=
        Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hRv_ne)
      have hprod_ev_le :
          (∏ 𝔓 ∈ Fib, (Ideal.absNorm 𝔓.asIdeal) ^ (ev 𝔓)) ≤ (Ideal.absNorm v.asIdeal) ^ m := by
        have hmul :
            (∏ 𝔓 ∈ Fib, (Ideal.absNorm 𝔓.asIdeal) ^ (ev 𝔓)) * Ideal.absNorm R_v =
              (Ideal.absNorm v.asIdeal) ^ m := by
          rw [← hIv_norm]; conv_rhs => rw [hRv]
          rw [map_mul, map_prod]
          congr 1
          exact Finset.prod_congr rfl fun 𝔓 _ => (map_pow _ _ _).symm
        exact (Nat.le_mul_of_pos_right _ hRv_pos).trans hmul.le
      have hNv_gt1 : 1 < Ideal.absNorm v.asIdeal := hone_lt_norm v
      -- Every `𝔓 ∈ Fib` lies over `v`, has `1 ≤ ev 𝔓 ≤ m < heightOneCharPrime 𝔓`, and `expD 𝔓 ≤ ev 𝔓 - 1`
      have hfib_props :
          ∀ 𝔓 ∈ Fib,
            Ideal.absNorm v.asIdeal ≤ Ideal.absNorm 𝔓.asIdeal ∧
            1 ≤ ev 𝔓 ∧
            expD 𝔓 ≤ ev 𝔓 - 1 := by
        intro 𝔓 h𝔓_fib
        have h𝔓_tame : 𝔓 ∈ P_tame := (Finset.mem_filter.mp h𝔓_fib).1
        have h_und : underS 𝔓 = v := (Finset.mem_filter.mp h𝔓_fib).2
        have hover_v : v.asIdeal = Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) 𝔓.asIdeal := by
          rw [← h_und]; exact (hunderS 𝔓 h𝔓_tame).2
        have hN_le : Ideal.absNorm v.asIdeal ≤ Ideal.absNorm 𝔓.asIdeal :=
          absNorm_le_of_comap_eq v 𝔓 hover_v
        have hev_pos : 1 ≤ ev 𝔓 := by
          let _ : Ideal.IsMaximal 𝔓.asIdeal := 𝔓.isMaximal
          obtain ⟨Q_v, hsup_v, hfac_v⟩ := Ideal.eq_prime_pow_mul_coprime hIv_ne 𝔓.asIdeal
          by_contra h0
          have he0 : ev 𝔓 = 0 := by omega
          change I_v = 𝔓.asIdeal ^ (ev 𝔓) * Q_v at hfac_v
          rw [he0, pow_zero, one_mul] at hfac_v
          have hQ_le : Q_v ≤ 𝔓.asIdeal :=
            hfac_v ▸ Ideal.map_le_iff_le_comap.mpr hover_v.le
          exact 𝔓.isMaximal.ne_top ((sup_eq_left.mpr hQ_le).symm.trans hsup_v)
        have hev_le_m : ev 𝔓 ≤ m := by
          have hpow_single :
              (Ideal.absNorm v.asIdeal) ^ (ev 𝔓) ≤
                ∏ 𝔓' ∈ Fib, (Ideal.absNorm 𝔓'.asIdeal) ^ (ev 𝔓') := by
            calc
              (Ideal.absNorm v.asIdeal) ^ (ev 𝔓)
                ≤ (Ideal.absNorm 𝔓.asIdeal) ^ (ev 𝔓) := Nat.pow_le_pow_left hN_le _
              _ ≤ ∏ 𝔓' ∈ Fib, (Ideal.absNorm 𝔓'.asIdeal) ^ (ev 𝔓') := by
                  rw [← Finset.mul_prod_erase Fib _ h𝔓_fib]
                  refine le_mul_of_one_le_right (Nat.zero_le _) (Finset.one_le_prod fun w _ => ?_)
                  exact Nat.one_le_pow _ _ (zero_lt_one.trans (hone_lt_norm w))
          exact (Nat.pow_le_pow_iff_right hNv_gt1).mp (hpow_single.trans hprod_ev_le)
        have hgt_m : m < heightOneCharPrime 𝔓 := (Finset.mem_filter.mp h𝔓_tame).2
        have htame_𝔓 : ev 𝔓 < heightOneCharPrime 𝔓 := hev_le_m.trans_lt hgt_m
        have hnot_dvd := not_pow_ramification_dvd_differentIdeal_of_tame v 𝔓 hover_v htame_𝔓
        have hexp_lt : expD 𝔓 < ev 𝔓 := by
          by_contra hge
          push Not at hge
          have hd1 : 𝔓.asIdeal ^ (ev 𝔓) ∣ 𝔓.asIdeal ^ (expD 𝔓) := pow_dvd_pow _ hge
          have h𝔓_all : 𝔓 ∈ P_all := (Finset.mem_filter.mp h𝔓_tame).1
          have hd2 : 𝔓.asIdeal ^ (expD 𝔓) ∣ 𝔇 := by
            rw [h𝔇_eq]; exact Finset.dvd_prod_of_mem _ h𝔓_all
          exact hnot_dvd (hd1.trans hd2)
        exact ⟨hN_le, hev_pos, by omega⟩
      -- Multiply by `Ideal.absNorm v.asIdeal` and cancel
      have hNv_le_prod : Ideal.absNorm v.asIdeal ≤ ∏ 𝔓 ∈ Fib, Ideal.absNorm 𝔓.asIdeal := by
        calc
          Ideal.absNorm v.asIdeal
            ≤ Ideal.absNorm 𝔓₀.asIdeal := (hfib_props 𝔓₀ h𝔓₀).1
          _ ≤ ∏ 𝔓 ∈ Fib, Ideal.absNorm 𝔓.asIdeal := by
              rw [← Finset.mul_prod_erase Fib _ h𝔓₀]
              exact le_mul_of_one_le_right (Nat.zero_le _)
                (Finset.one_le_prod fun w _ => (hone_lt_norm w).le)
      have hmul_v :
          (∏ 𝔓 ∈ Fib, (Ideal.absNorm 𝔓.asIdeal) ^ (expD 𝔓)) * Ideal.absNorm v.asIdeal ≤
            ((Ideal.absNorm v.asIdeal) ^ (m - 1)) * Ideal.absNorm v.asIdeal := by
        calc
          (∏ 𝔓 ∈ Fib, (Ideal.absNorm 𝔓.asIdeal) ^ (expD 𝔓)) * Ideal.absNorm v.asIdeal
            ≤ (∏ 𝔓 ∈ Fib, (Ideal.absNorm 𝔓.asIdeal) ^ (ev 𝔓 - 1)) *
                (∏ 𝔓 ∈ Fib, Ideal.absNorm 𝔓.asIdeal) := by
              refine Nat.mul_le_mul ?_ hNv_le_prod
              refine Finset.prod_le_prod fun 𝔓 h𝔓 => ?_
              exact Nat.pow_le_pow_right (hone_lt_norm 𝔓).le (hfib_props 𝔓 h𝔓).2.2
          _ = ∏ 𝔓 ∈ Fib, (Ideal.absNorm 𝔓.asIdeal) ^ (ev 𝔓) := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun 𝔓 h𝔓 => ?_
              rw [← pow_succ, Nat.sub_add_cancel (hfib_props 𝔓 h𝔓).2.1]
          _ ≤ (Ideal.absNorm v.asIdeal) ^ m := hprod_ev_le
          _ = ((Ideal.absNorm v.asIdeal) ^ (m - 1)) * Ideal.absNorm v.asIdeal := by
              rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      exact Nat.le_of_mul_le_mul_right hmul_v (zero_lt_one.trans hNv_gt1)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFib_ne, Finset.prod_empty]
      exact Nat.one_le_pow _ _ (zero_lt_one.trans (hone_lt_norm v))
  -- Combine via `NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow`
  have hdiscr_eq :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  change (NumberField.discr L).natAbs =
    Ideal.absNorm 𝔇 * (NumberField.discr K).natAbs ^ m at hdiscr_eq
  have hnat_bound :
      (NumberField.discr L).natAbs ≤
        m ^ (m * n_L ^ 2) * (NumberField.discr K).natAbs ^ m *
          (∏ v ∈ S, Ideal.absNorm v.asIdeal) ^ (m - 1) := by
    rw [hdiscr_eq, h𝔇_norm, hP_split]
    have hmul_wt :
        (∏ 𝔓 ∈ P_wild, (Ideal.absNorm 𝔓.asIdeal) ^ (expD 𝔓)) *
            (∏ 𝔓 ∈ P_tame, (Ideal.absNorm 𝔓.asIdeal) ^ (expD 𝔓)) ≤
          m ^ (m * n_L ^ 2) * (∏ v ∈ S, Ideal.absNorm v.asIdeal) ^ (m - 1) :=
      Nat.mul_le_mul hwild_bound htame_bound
    calc
      ((∏ 𝔓 ∈ P_wild, (Ideal.absNorm 𝔓.asIdeal) ^ (expD 𝔓)) *
          (∏ 𝔓 ∈ P_tame, (Ideal.absNorm 𝔓.asIdeal) ^ (expD 𝔓))) *
          (NumberField.discr K).natAbs ^ m
        ≤ (m ^ (m * n_L ^ 2) * (∏ v ∈ S, Ideal.absNorm v.asIdeal) ^ (m - 1)) *
            (NumberField.discr K).natAbs ^ m :=
          Nat.mul_le_mul_right _ hmul_wt
      _ = m ^ (m * n_L ^ 2) * (NumberField.discr K).natAbs ^ m *
            (∏ v ∈ S, Ideal.absNorm v.asIdeal) ^ (m - 1) := by ring
  have hcast :
      (((NumberField.discr L).natAbs : ℕ) : ℝ) ≤
        ((m ^ (m * n_L ^ 2) * (NumberField.discr K).natAbs ^ m *
          (∏ v ∈ S, Ideal.absNorm v.asIdeal) ^ (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat_bound
  simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod] using hcast

end TruthMines.Core.NumberTheory

