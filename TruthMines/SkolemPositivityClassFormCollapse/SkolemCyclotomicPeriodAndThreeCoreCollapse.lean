/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TruthMines.SkolemPositivityClassFormCollapse.ExponentialPolynomialShiftCalculus

/-!
# Cyclotomic Root-of-Unity Non-Degeneracy at `skolemPeriod`, Non-Weakening 10-to-3 Collapse of `SkolemPositivity.Statement`, and Order-6 Critical-Class Boundary

Building on `ExponentialPolynomialShiftCalculus`, this module completes the structural analysis of
`SkolemPositivity.lean` in Levent Alpöge's December 2026 release:

1. **Elementary totient bound `m ≤ 2 φ(m)^2`, cyclotomic field-degree bound, and root-of-unity
   non-degeneracy of `IsClassForm` at `skolemPeriod k`
   (`nat_le_two_mul_totient_sq`, `skolemPeriod_kills_charPoly_root_ratios`,
   `isClassForm_skolemPeriod_no_root_of_unity_ratio`)**:
   Every `m : ℕ` satisfies `m ≤ 2 * (Nat.totient m) ^ 2` (and `u ≤ (Nat.totient u) ^ 2` for odd `u`).
   For any nonzero rational polynomial `f ∈ ℚ[X]` of degree `≤ k` (`k ≥ 1`) and nonzero complex
   roots `α₁, α₂` of `f`, the intermediate-field tower `ℚ ≤ ℚ(α₁) ≤ ℚ(α₁, α₂)` and irreducibility
   of `Polynomial.cyclotomic m ℚ` force `[ℚ(α₁ / α₂) : ℚ] ≤ k^2`, so if `α₁ / α₂` is a root of
   unity of order `m`, then `Nat.totient m ≤ k^2`, `m ≤ torsionBound k!`, and `m ∣ skolemPeriod k`.
   Consequently, in **every** `IsClassForm u (skolemPeriod k) r β Q` of an order-`k` recurrence,
   no two distinct bases `β i ≠ β j` have a root-of-unity ratio.
2. **Unconditional bounded-window computability & non-weakening 10-to-3 equivalence of
   `SkolemPositivity.Statement` (`classDichotomyEffective_implies_decisions_unconditional`,
   `skolemPositivityStatement_iff_three_core_clauses`)**:
   Using our unconditional proofs of `ClassFormExists`, `ClassFormCount`, and `simpleListDominant`,
   every `ClassDichotomyEffective P` unconditionally implies `PositivityDecisionOn P` and
   `UltimatePositivityDecisionOn P`, collapsing the 10-conjunct `SkolemPositivity.Statement`
   without weakening to 3 genuine Diophantine-approximation clauses:
   `SkolemPositivityStatement ↔ SignThresholdEffective ∧ ClassDichotomyEffective IsTameClass ∧ PositivitySimpleDominant`.
3. **Explicit order-6 critical-class escape from `IsTameClass`
   (`criticalSix_escapes_tame_stratification`)**:
   Constructs the explicit 3-base order-6 rational-Gaussian class
   `β = (1, (3 + 4i)/5, (3 - 4i)/5)` with `dominantCount = 6` and `IsCriticalClass 7`, proves via
   mod-5 Gaussian arithmetic and two-step unit-circle pigeonhole approximation that it is neither
   `IsStableClass` nor `IsOscillatingClass`, and hence refutes `IsTameClass`, demonstrating the
   sharpness of Alpöge's order-6 `IsTameClass` stratification.
-/

set_option autoImplicit false

namespace TruthMines.SkolemPositivityClassFormCollapse

open scoped BigOperators Polynomial
open Polynomial

/-! ## 1. Totient bound `m ≤ 2 φ(m)^2` and cyclotomic root-of-unity non-degeneracy at `skolemPeriod k` -/

/-- Every odd natural number `u` satisfies `u ≤ (Nat.totient u) ^ 2`. -/
theorem odd_le_totient_sq : ∀ u : ℕ, Odd u → u ≤ (Nat.totient u) ^ 2 := by
  intro u
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_ u
  · intro p n hp hn hodd
    have hp_ne2 : p ≠ 2 := by
      intro h2
      subst h2
      have hdvd : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      have heven : Even (2 ^ n) := even_iff_two_dvd.mpr hdvd
      exact (Nat.not_even_iff_odd.mpr hodd) heven
    have hp3 : 3 ≤ p := by
      have h2 := hp.two_le
      omega
    rw [Nat.totient_prime_pow hp hn]
    have hp_sq : p ≤ (p - 1) ^ 2 := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      have hq2 : 2 ≤ q := by omega
      simp only [Nat.add_sub_cancel]
      nlinarith
    have hpow_pos : 1 ≤ p ^ (n - 1) := Nat.one_le_pow (n - 1) p (by omega)
    calc
      p ^ n = p ^ (n - 1) * p := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      _ ≤ (p ^ (n - 1) * p ^ (n - 1)) * (p - 1) ^ 2 := by
        refine Nat.mul_le_mul ?_ hp_sq
        simpa using Nat.mul_le_mul_left (p ^ (n - 1)) hpow_pos
      _ = (p ^ (n - 1) * (p - 1)) ^ 2 := by ring
  · intro hodd
    rcases hodd with ⟨k, hk⟩
    omega
  · intro _
    simp
  · intro a b _ _ hcop iha ihb hodd
    obtain ⟨hodda, hoddb⟩ := Nat.odd_mul.mp hodd
    rw [Nat.totient_mul hcop, mul_pow]
    exact Nat.mul_le_mul (iha hodda) (ihb hoddb)

/-- Every natural number `m` satisfies `m ≤ 2 * (Nat.totient m) ^ 2`. -/
theorem nat_le_two_mul_totient_sq (m : ℕ) : m ≤ 2 * (Nat.totient m) ^ 2 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · obtain ⟨a, u, hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
    have hcop : Nat.Coprime (2 ^ a) u := (Nat.coprime_two_left.mpr hodd).pow_left a
    rw [Nat.totient_mul hcop, mul_pow, ← mul_assoc]
    have h2 : 2 ^ a ≤ 2 * (Nat.totient (2 ^ a)) ^ 2 := by
      rcases a with _ | b
      · decide
      · rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos b)]
        change 2 ^ (b + 1) ≤ 2 * (2 ^ b * 1) ^ 2
        have hring : 2 * (2 ^ b * 1) ^ 2 = 2 ^ (2 * b + 1) := by
          rw [mul_one, ← pow_mul, mul_comm b 2, pow_succ']
        rw [hring]
        exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mul_le_mul h2 (odd_le_totient_sq u hodd)

/-- Whenever `1 ≤ m` and `Nat.totient m ≤ k ^ 2`, we have `m ≤ torsionBound k.factorial`
and `m ∣ skolemPeriod k`. -/
theorem totient_le_sq_imp_dvd_skolemPeriod {k m : ℕ} (_hk : 1 ≤ k) (hm : 1 ≤ m)
    (hφ : Nat.totient m ≤ k ^ 2) :
    m ≤ torsionBound k.factorial ∧ m ∣ skolemPeriod k := by
  let d : ℕ := k.factorial
  have hd_pos : 1 ≤ d := Nat.factorial_pos k
  have hkd : k ≤ d := Nat.self_le_factorial k
  have hφ_d : Nat.totient m ≤ d ^ 2 := le_trans hφ (Nat.pow_le_pow_left hkd 2)
  have hm_d4 : m ≤ 2 * d ^ 4 := by
    calc
      m ≤ 2 * (Nat.totient m) ^ 2 := nat_le_two_mul_totient_sq m
      _ ≤ 2 * (d ^ 2) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hφ_d 2)
      _ = 2 * d ^ 4 := by ring
  have hd4_tor : 2 * d ^ 4 ≤ torsionBound d := by
    unfold torsionBound
    by_cases hd1 : d = 1
    · rw [hd1]; decide
    · by_cases hd2 : d = 2
      · rw [hd2]; decide
      · have hd3 : 3 ≤ d := by omega
        calc
          2 * d ^ 4 ≤ 16 * d ^ 4 := Nat.mul_le_mul_right _ (by decide)
          _ = (2 * d) ^ 4 := by ring
          _ ≤ (2 * d) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hm_tor : m ≤ torsionBound k.factorial := le_trans hm_d4 hd4_tor
  exact ⟨hm_tor, Nat.dvd_factorial hm hm_tor⟩

/-- **Cyclotomic Root-of-Unity Ratio Collapse at `skolemPeriod k`**:
for every nonzero rational polynomial `f : ℚ[X]` of degree `≤ k` (`k ≥ 1`), every pair of nonzero
complex roots `α₁, α₂ ∈ ℂ` of `f`, and every `n ≥ 1`, if `(α₁ / α₂) ^ n = 1`, then
`(α₁ / α₂) ^ (skolemPeriod k) = 1` and `α₁ ^ (skolemPeriod k) = α₂ ^ (skolemPeriod k)`. -/
theorem skolemPeriod_kills_charPoly_root_ratios {k : ℕ} (hk : 1 ≤ k)
    {f : ℚ[X]} (hf_ne : f ≠ 0) (hf_deg : f.natDegree ≤ k)
    {α₁ α₂ : ℂ} (_hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hr₁ : Polynomial.aeval α₁ f = 0) (hr₂ : Polynomial.aeval α₂ f = 0)
    {n : ℕ} (hn : 1 ≤ n) (hpow : (α₁ / α₂) ^ n = 1) :
    (α₁ / α₂) ^ (skolemPeriod k) = 1 ∧ α₁ ^ (skolemPeriod k) = α₂ ^ (skolemPeriod k) := by
  let f₁ : ℚ[X] := f * Polynomial.C f.leadingCoeff⁻¹
  have hf₁_mon : f₁.Monic := Polynomial.monic_mul_leadingCoeff_inv hf_ne
  have hf₁_deg : f₁.natDegree ≤ k := by
    have hc_ne : Polynomial.C f.leadingCoeff⁻¹ ≠ (0 : ℚ[X]) :=
      Polynomial.C_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf_ne))
    rw [Polynomial.natDegree_mul hf_ne hc_ne, Polynomial.natDegree_C, add_zero]
    exact hf_deg
  have hr₁' : Polynomial.aeval α₁ f₁ = 0 := by simp [f₁, hr₁]
  have hr₂' : Polynomial.aeval α₂ f₁ = 0 := by simp [f₁, hr₂]
  have hint₁ : IsIntegral ℚ α₁ := ⟨f₁, hf₁_mon, hr₁'⟩
  let K₁ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α₁} : Set ℂ)
  have hdeg₁ : Module.finrank ℚ ↥K₁ ≤ k := by
    rw [IntermediateField.adjoin.finrank hint₁]
    exact le_trans (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ α₁ hr₁') hf₁_mon.ne_zero) hf₁_deg
  have hfd₁ : Module.Finite ℚ ↥K₁ :=
    IntermediateField.adjoin.finiteDimensional hint₁
  let f₁K : (↥K₁)[X] := f₁.map (algebraMap ℚ ↥K₁)
  have hf₁K_mon : f₁K.Monic := hf₁_mon.map (algebraMap ℚ ↥K₁)
  have hf₁K_deg : f₁K.natDegree ≤ k := by
    rw [hf₁_mon.natDegree_map]
    exact hf₁_deg
  have hr₂K : Polynomial.aeval α₂ f₁K = 0 := by
    dsimp [f₁K]
    rw [Polynomial.aeval_map_algebraMap]
    exact hr₂'
  have hint₂ : IsIntegral (↥K₁) α₂ := ⟨f₁K, hf₁K_mon, hr₂K⟩
  let K₂ : IntermediateField (↥K₁) ℂ := IntermediateField.adjoin (↥K₁) ({α₂} : Set ℂ)
  have hdeg₂ : Module.finrank (↥K₁) ↥K₂ ≤ k := by
    rw [IntermediateField.adjoin.finrank hint₂]
    exact le_trans (Polynomial.natDegree_le_of_dvd (minpoly.dvd (↥K₁) α₂ hr₂K) hf₁K_mon.ne_zero)
      hf₁K_deg
  have hfd₂ : Module.Finite (↥K₁) ↥K₂ :=
    IntermediateField.adjoin.finiteDimensional hint₂
  have hfd_tot : Module.Finite ℚ ↥K₂ := @Module.Finite.trans ℚ (↥K₁) (↥K₂) _ _ _ _ _ _ _ hfd₁ hfd₂
  have hfinrank_tot : Module.finrank ℚ ↥K₂ ≤ k ^ 2 := by
    rw [← Module.finrank_mul_finrank ℚ (↥K₁) (↥K₂), sq]
    exact Nat.mul_le_mul hdeg₁ hdeg₂
  let α₁_K₁ : ↥K₁ := ⟨α₁, IntermediateField.mem_adjoin_simple_self ℚ α₁⟩
  let α₁_K₂ : ↥K₂ := algebraMap (↥K₁) (↥K₂) α₁_K₁
  let α₂_K₂ : ↥K₂ := ⟨α₂, IntermediateField.mem_adjoin_simple_self (↥K₁) α₂⟩
  let ζ_K₂ : ↥K₂ := α₁_K₂ / α₂_K₂
  let ι : ↥K₂ →ₐ[ℚ] ℂ :=
    { toRingHom := K₂.val.toRingHom
      commutes' := fun _ => rfl }
  have hι_inj : Function.Injective ι := Subtype.val_injective
  have hι_ζ : ι ζ_K₂ = α₁ / α₂ := by
    change (α₁_K₂ : ℂ) / (α₂_K₂ : ℂ) = α₁ / α₂
    rfl
  let ζ : ℂ := α₁ / α₂
  have hζK_pow : ζ_K₂ ^ n = 1 := hι_inj (by rw [map_pow, map_one, hι_ζ]; exact hpow)
  have hint_ζK : IsIntegral ℚ ζ_K₂ :=
    ⟨Polynomial.X ^ n - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 (by omega),
      by simp [hζK_pow]⟩
  have hmin_deg_le : (minpoly ℚ ζ).natDegree ≤ k ^ 2 := by
    have hmin_eq : minpoly ℚ ζ = minpoly ℚ ζ_K₂ := by
      dsimp [ζ]
      rw [← hι_ζ]
      exact minpoly.algHom_eq ι hι_inj ζ_K₂
    rw [hmin_eq, ← IntermediateField.adjoin.finrank hint_ζK]
    exact le_trans
      (@Submodule.finrank_le ℚ (↥K₂) _ _ _ _ hfd_tot
        (IntermediateField.adjoin ℚ ({ζ_K₂} : Set ↥K₂)).toSubmodule)
      hfinrank_tot
  let m : ℕ := orderOf ζ
  have hm_dvd_n : m ∣ n := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have hm_pos : 1 ≤ m := by
    refine Nat.pos_of_ne_zero fun hm0 => ?_
    rw [hm0, zero_dvd_iff] at hm_dvd_n
    omega
  have hprim : IsPrimitiveRoot ζ m :=
    ⟨pow_orderOf_eq_one ζ, fun _ hl => orderOf_dvd_iff_pow_eq_one.mpr hl⟩
  have hnez : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  have hcyc_eq : Polynomial.cyclotomic m ℚ = minpoly ℚ ζ :=
    @IsPrimitiveRoot.minpoly_eq_cyclotomic_of_irreducible ℚ _ ℂ _ _ ζ m _
      hprim (Polynomial.cyclotomic.irreducible_rat (by omega)) hnez
  have hφ_le : Nat.totient m ≤ k ^ 2 := by
    rw [← Polynomial.natDegree_cyclotomic m ℚ, hcyc_eq]
    exact hmin_deg_le
  obtain ⟨_, hm_dvd⟩ := totient_le_sq_imp_dvd_skolemPeriod hk hm_pos hφ_le
  have hζ_per : ζ ^ (skolemPeriod k) = 1 := orderOf_dvd_iff_pow_eq_one.mp hm_dvd
  refine ⟨hζ_per, ?_⟩
  have hdiv_pow : (α₁ ^ (skolemPeriod k)) / (α₂ ^ (skolemPeriod k)) = 1 := by
    rw [← div_pow]
    exact hζ_per
  exact (div_eq_one_iff_eq (pow_ne_zero (skolemPeriod k) hα₂)).mp hdiv_pow

/-- **Root-of-Unity Non-Degeneracy of Every `IsClassForm` at `skolemPeriod k`**:
for every `IsRecurrence k H a u`, every `r < skolemPeriod k`, and **every** `(s, β, Q)` satisfying
`IsClassForm u (skolemPeriod k) r β Q`, no two distinct bases `i ≠ j` have a root-of-unity ratio:
`∀ i j : Fin s, i ≠ j → ∀ n : ℕ, 1 ≤ n → (β i / β j) ^ n ≠ 1`. -/
theorem isClassForm_skolemPeriod_no_root_of_unity_ratio
    {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ} (hrec : IsRecurrence k H a u)
    {r : ℕ} (hr : r < skolemPeriod k)
    {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hcf : IsClassForm u (skolemPeriod k) r β Q) :
    ∀ (i j : Fin s), i ≠ j → ∀ (n : ℕ), 1 ≤ n → (β i / β j) ^ n ≠ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hcount := classFormCount_holds 0 H a u hrec r hr s β Q hcf
    intro i
    have hi : ((Q i).natDegree + 1) ≤ ∑ x : Fin s, ((Q x).natDegree + 1) :=
      Finset.single_le_sum (f := fun x : Fin s => (Q x).natDegree + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · obtain ⟨s₀, β₀, Q₀, hcf₀, hprov, _, _⟩ :=
      exists_isClassForm_with_roots_and_count hrec.1 hrec.2.1 (skolemPeriod k) r
    obtain ⟨σ, hβ_eq, _⟩ := isClassForm_unique_up_to_equiv hcf hcf₀
    have hf_mon_deg : (recurrenceCharPoly a).Monic ∧ (recurrenceCharPoly a).natDegree = k := by
      have hdeg_sub :
          (∑ idx : Fin k, Polynomial.C (a idx : ℚ) * Polynomial.X ^ (idx : ℕ)).degree <
            (Polynomial.X ^ k : ℚ[X]).degree := by
        rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun idx _ => ?_
        rw [Polynomial.coeff_C_mul_X_pow]
        have hne : m ≠ (idx : ℕ) := by omega
        simp [hne]
      have hmon : (recurrenceCharPoly a).Monic :=
        Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow k) hdeg_sub
      have hd : (recurrenceCharPoly a).degree = (k : WithBot ℕ) := by
        unfold recurrenceCharPoly
        rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg_sub, Polynomial.degree_X_pow]
      exact ⟨hmon, Polynomial.natDegree_eq_of_degree_eq_some hd⟩
    intro i j hij n hn hpow
    obtain ⟨α₁, hα₁_ne, hr₁, hβ₁⟩ := hprov (σ i)
    obtain ⟨α₂, hα₂_ne, hr₂, hβ₂⟩ := hprov (σ j)
    have hbi : β i = α₁ ^ (skolemPeriod k) := (hβ_eq i).symm.trans hβ₁
    have hbj : β j = α₂ ^ (skolemPeriod k) := (hβ_eq j).symm.trans hβ₂
    have hL_pos : 1 ≤ skolemPeriod k := Nat.factorial_pos _
    have hα_pow : (α₁ / α₂) ^ (skolemPeriod k * n) = 1 := by
      rw [pow_mul, div_pow, ← hbi, ← hbj]
      exact hpow
    obtain ⟨_, hα_eq⟩ :=
      skolemPeriod_kills_charPoly_root_ratios hk_pos hf_mon_deg.1.ne_zero
        (le_of_eq hf_mon_deg.2) hα₁_ne hα₂_ne hr₁ hr₂ (Nat.mul_le_mul hL_pos hn) hα_pow
    have hβij : β i = β j := by rw [hbi, hbj, hα_eq]
    exact hij (hcf.1 hβij)

/-! ## 2. Unconditional bounded-window computability & 10-to-3 collapse of `SkolemPositivity.Statement` -/

theorem skolemPeriod_pos (k : ℕ) : 0 < skolemPeriod k :=
  Nat.factorial_pos _

private theorem primrec₂_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  have hiter : Primrec (fun p : ℕ × ℕ => ((fun acc => p.1 * acc)^[p.2]) 1) :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  refine Primrec₂.uncurry.mp (hiter.of_eq fun ⟨a, b⟩ => ?_)
  change (fun acc => a * acc)^[b] 1 = a ^ b
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply', ih, Nat.pow_succ, Nat.mul_comm]

private theorem primrec_nat_factorial : Primrec Nat.factorial := by
  have hstep : Primrec₂ (fun (n : ℕ) (acc : ℕ) => (n + 1) * acc) :=
    (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)) Primrec.snd).to₂
  have hrec : Primrec (Nat.rec (motive := fun _ => ℕ) 1 (fun n acc => (n + 1) * acc)) :=
    Primrec.nat_rec₁ 1 hstep
  refine hrec.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    change (n + 1) * Nat.rec (motive := fun _ => ℕ) 1 (fun k acc => (k + 1) * acc) n =
      (n + 1).factorial
    rw [ih, Nat.factorial_succ]

theorem primrec_skolemPeriod : Primrec skolemPeriod := by
  have htor : Primrec torsionBound :=
    primrec₂_nat_pow.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.nat_add.comp Primrec.id (Primrec.const 1))
  exact primrec_nat_factorial.comp (htor.comp primrec_nat_factorial)

private theorem primrec_int_ofNat : Primrec Int.ofNat :=
  Primrec.encode_iff.mp
    ((Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq fun _ => rfl)

private theorem primrec_int_negSucc : Primrec Int.negSucc :=
  Primrec.encode_iff.mp
    ((Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 1)).of_eq fun _ => rfl)

private def intElim {σ : Type} (f g : ℕ → σ) : ℤ → σ
  | Int.ofNat a => f a
  | Int.negSucc a => g a

private theorem primrec_intElim {σ : Type} [Primcodable σ] {f g : ℕ → σ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (intElim f g) := by
  have hmod : Primrec (fun z : ℤ => Encodable.encode z % 2) :=
    Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)
  have hdiv : Primrec (fun z : ℤ => Encodable.encode z / 2) :=
    Primrec.nat_div.comp Primrec.encode (Primrec.const 2)
  refine (Primrec.ite (Primrec.eq.comp hmod (Primrec.const 0))
    (hf.comp hdiv) (hg.comp hdiv)).of_eq fun z => ?_
  cases z with
  | ofNat a =>
    change (if (2 * a) % 2 = 0 then f ((2 * a) / 2) else g ((2 * a) / 2)) = f a
    have hm : (2 * a) % 2 = 0 := by omega
    have hd : (2 * a) / 2 = a := by omega
    simp [hm, hd]
  | negSucc a =>
    change (if (2 * a + 1) % 2 = 0 then f ((2 * a + 1) / 2) else g ((2 * a + 1) / 2)) = g a
    have hm : (2 * a + 1) % 2 = 1 := by omega
    have hd : (2 * a + 1) / 2 = a := by omega
    simp [hm, hd]

private theorem primrec_int_natAbs : Primrec Int.natAbs :=
  (primrec_intElim Primrec.id Primrec.succ).of_eq fun z => by cases z <;> rfl

private theorem primrecPred_int_nonneg : PrimrecPred (fun z : ℤ => 0 ≤ z) := by
  have hp : PrimrecPred (fun z : ℤ => Encodable.encode z % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0)
  refine hp.of_eq fun z => ?_
  cases z with
  | ofNat a =>
    change (2 * a) % 2 = 0 ↔ 0 ≤ Int.ofNat a
    have hm : (2 * a) % 2 = 0 := by omega
    simp [hm]
  | negSucc a =>
    change (2 * a + 1) % 2 = 0 ↔ 0 ≤ Int.negSucc a
    have hm : (2 * a + 1) % 2 = 1 := by omega
    simp [hm]

private theorem primrec_int_neg : Primrec (Neg.neg : ℤ → ℤ) := by
  have hof : Primrec (fun a : ℕ => if a = 0 then Int.ofNat 0 else Int.negSucc (a - 1)) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
      (Primrec.const (Int.ofNat 0))
      (primrec_int_negSucc.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))
  refine (primrec_intElim hof (primrec_int_ofNat.comp Primrec.succ)).of_eq fun z => ?_
  cases z with
  | ofNat a => cases a <;> rfl
  | negSucc a => rfl

private theorem primrec₂_int_subNatNat : Primrec₂ Int.subNatNat := by
  have hall : Primrec (fun p : ℕ × ℕ =>
      if p.2 ≤ p.1 then Int.ofNat (p.1 - p.2) else Int.negSucc (p.2 - p.1 - 1)) :=
    Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
      (primrec_int_ofNat.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
      (primrec_int_negSucc.comp
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1)))
  refine Primrec₂.uncurry.mp (hall.of_eq fun ⟨m, n⟩ => ?_)
  unfold Int.subNatNat
  by_cases h : n ≤ m
  · have hsub : n - m = 0 := Nat.sub_eq_zero_of_le h
    simp [h, hsub]
  · obtain ⟨k, hk⟩ : ∃ k, n - m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    simp [h, hk]

private theorem primrec₂_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have hall : Primrec (fun p : ℤ × ℤ =>
      if 0 ≤ p.1 then
        if 0 ≤ p.2 then Int.ofNat (p.1.natAbs + p.2.natAbs)
        else Int.subNatNat p.1.natAbs p.2.natAbs
      else
        if 0 ≤ p.2 then Int.subNatNat p.2.natAbs p.1.natAbs
        else Int.negSucc (p.1.natAbs + p.2.natAbs - 1)) :=
    Primrec.ite (primrecPred_int_nonneg.comp Primrec.fst)
      (Primrec.ite (primrecPred_int_nonneg.comp Primrec.snd)
        (primrec_int_ofNat.comp
          (Primrec.nat_add.comp (primrec_int_natAbs.comp Primrec.fst)
            (primrec_int_natAbs.comp Primrec.snd)))
        (primrec₂_int_subNatNat.comp (primrec_int_natAbs.comp Primrec.fst)
          (primrec_int_natAbs.comp Primrec.snd)))
      (Primrec.ite (primrecPred_int_nonneg.comp Primrec.snd)
        (primrec₂_int_subNatNat.comp (primrec_int_natAbs.comp Primrec.snd)
          (primrec_int_natAbs.comp Primrec.fst))
        (primrec_int_negSucc.comp
          (Primrec.nat_sub.comp
            (Primrec.nat_add.comp (primrec_int_natAbs.comp Primrec.fst)
              (primrec_int_natAbs.comp Primrec.snd))
            (Primrec.const 1))))
  refine Primrec₂.uncurry.mp (hall.of_eq fun ⟨x, y⟩ => ?_)
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => simp
    | negSucc b => simp; rfl
  | negSucc a =>
    cases y with
    | ofNat b => simp; rfl
    | negSucc b =>
      have hsub : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
      simp [hsub]
      rfl

private theorem primrec₂_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have hprod : Primrec (fun p : ℤ × ℤ => Int.ofNat (p.1.natAbs * p.2.natAbs)) :=
    primrec_int_ofNat.comp
      (Primrec.nat_mul.comp (primrec_int_natAbs.comp Primrec.fst)
        (primrec_int_natAbs.comp Primrec.snd))
  have hsame : PrimrecPred (fun p : ℤ × ℤ => decide (0 ≤ p.1) = decide (0 ≤ p.2)) :=
    Primrec.eq.comp (primrecPred_int_nonneg.decide.comp Primrec.fst)
      (primrecPred_int_nonneg.decide.comp Primrec.snd)
  have hall : Primrec (fun p : ℤ × ℤ =>
      if decide (0 ≤ p.1) = decide (0 ≤ p.2) then Int.ofNat (p.1.natAbs * p.2.natAbs)
      else -(Int.ofNat (p.1.natAbs * p.2.natAbs))) :=
    Primrec.ite hsame hprod (primrec_int_neg.comp hprod)
  refine Primrec₂.uncurry.mp (hall.of_eq fun ⟨x, y⟩ => ?_)
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => simp
    | negSucc b =>
      simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, decide_true, Int.negSucc_not_nonneg,
        decide_false, Bool.true_eq_false, ↓reduceIte, Int.natAbs_natCast, Int.natAbs_negSucc]
      cases a <;> rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      simp only [Int.negSucc_not_nonneg, decide_false, Int.ofNat_eq_natCast, Int.natCast_nonneg,
        decide_true, Bool.false_eq_true, ↓reduceIte, Int.natAbs_negSucc, Int.natAbs_natCast]
      cases b <;> rfl
    | negSucc b =>
      simp
      rfl

private theorem primrec_list_nat_sum : Primrec (List.sum : List ℕ → ℕ) := by
  have hfold : Primrec (fun L : List ℕ => L.foldl (· + ·) 0) :=
    Primrec.list_foldl Primrec.id (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine hfold.of_eq fun L => ?_
  have haux : ∀ (xs : List ℕ) (acc : ℕ), xs.foldl (· + ·) acc = acc + xs.sum := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.sum_cons, ih]
      omega
  simpa using haux L 0

private theorem primrec_list_int_sum : Primrec (List.sum : List ℤ → ℤ) := by
  have hfold : Primrec (fun L : List ℤ => L.foldl (· + ·) 0) :=
    Primrec.list_foldl Primrec.id (Primrec.const (0 : ℤ))
      (primrec₂_int_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine hfold.of_eq fun L => ?_
  have haux : ∀ (xs : List ℤ) (acc : ℤ), xs.foldl (· + ·) acc = acc + xs.sum := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.sum_cons, ih, add_assoc]
  simpa using haux L 0

/-- Height upper bound `H = ∑ |a_i| + ∑ |init_j|` for pairs of integer lists. -/
def listPairHeight (p : List ℤ × List ℤ) : ℕ :=
  (p.1.map Int.natAbs).sum + (p.2.map Int.natAbs).sum

theorem primrec_listPairHeight : Primrec listPairHeight := by
  have h1 : Primrec (fun L : List ℤ => (L.map Int.natAbs).sum) :=
    primrec_list_nat_sum.comp
      (Primrec.list_map Primrec.id (primrec_int_natAbs.comp Primrec.snd).to₂)
  exact Primrec.nat_add.comp (h1.comp Primrec.fst) (h1.comp Primrec.snd)

private theorem natAbs_mem_le_sum_map_natAbs :
    ∀ {L : List ℤ} {x : ℤ}, x ∈ L → x.natAbs ≤ (L.map Int.natAbs).sum
  | [], _, hx => nomatch hx
  | y :: ys, x, hx => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have ih := natAbs_mem_le_sum_map_natAbs hmem
      omega

private theorem zipWith_mul_eq_map_range (a w : List ℤ) :
    List.zipWith (· * ·) a w =
      (List.range (min a.length w.length)).map fun i => a.getD i 0 * w.getD i 0 := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    have hia : i < a.length := by
      simp only [List.length_zipWith] at hi1
      omega
    have hiw : i < w.length := by
      simp only [List.length_zipWith] at hi1
      omega
    simp [List.getD, hia, hiw]

private theorem primrec₂_recurrenceStep : Primrec₂ recurrenceStep := by
  have hmin : Primrec (fun p : List ℤ × List ℤ => min p.1.length p.2.length) :=
    Primrec.nat_min.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd)
  have hzip : Primrec (fun p : List ℤ × List ℤ => List.zipWith (· * ·) p.1 p.2) :=
    (Primrec.list_map (Primrec.list_range.comp hmin)
      (primrec₂_int_mul.comp
        ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂).of_eq
      fun ⟨a, w⟩ => (zipWith_mul_eq_map_range a w).symm
  have hall : Primrec (fun p : List ℤ × List ℤ => recurrenceStep p.1 p.2) :=
    Primrec.list_concat.comp (Primrec.list_tail.comp Primrec.snd)
      (primrec_list_int_sum.comp hzip)
  exact Primrec₂.uncurry.mp hall

theorem primrec_listRecurrence_uncurried :
    Primrec (fun q : (List ℤ × List ℤ) × ℕ => listRecurrence q.1.1 q.1.2 q.2) := by
  have hiter : Primrec (fun q : (List ℤ × List ℤ) × ℕ =>
      (recurrenceStep q.1.1)^[q.2] q.1.2) :=
    Primrec.nat_iterate Primrec.snd (Primrec.snd.comp Primrec.fst)
      (primrec₂_recurrenceStep.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        Primrec.snd).to₂
  refine ((Primrec.list_getD (0 : ℤ)).comp hiter (Primrec.const 0)).of_eq fun q => ?_
  unfold listRecurrence
  cases (recurrenceStep q.1.1)^[q.2] q.1.2 <;> rfl

private theorem listRecurrence_init_at {a init : List ℤ} (hlen : init.length = a.length)
    {i : ℕ} (hi : i < a.length) :
    listRecurrence a init i = init[i]'(by omega) := by
  unfold listRecurrence
  have ha : 1 ≤ a.length := by omega
  let rec aux : ∀ (j : ℕ) (hj : j < a.length) (w : List ℤ) (hw : w.length = a.length),
      ((recurrenceStep a)^[j] w).headD 0 = w[j]'(by omega)
    | 0, _, w, hw => by
      cases w with
      | nil => simp at hw; omega
      | cons x xs => rfl
    | j + 1, hj, w, hw => by
      have hw' : (recurrenceStep a w).length = a.length := by
        unfold recurrenceStep
        rw [List.length_append, List.length_tail, List.length_singleton, hw]
        omega
      rw [Function.iterate_succ_apply, aux j (by omega) (recurrenceStep a w) hw']
      cases w with
      | nil => simp at hw; omega
      | cons x xs =>
        have hxs : j < xs.length := by simp at hw; omega
        unfold recurrenceStep
        simp [List.getElem_append_left hxs]
  exact aux i hi init hlen

/-- Every `IsRecList a init` satisfies `IsRecurrence a.length (listPairHeight (a, init))`. -/
theorem isRecurrence_of_isRecList {a init : List ℤ} (hrec : IsRecList a init) :
    IsRecurrence a.length (listPairHeight (a, init))
      (fun i : Fin a.length => a.get i) (listRecurrence a init) := by
  refine ⟨listRecurrence_isLinearRecurrence hrec.1, hrec.2, ?_, ?_⟩
  · intro i
    have hmem : a.get i ∈ a := List.get_mem a i
    have hle : (a.get i).natAbs ≤ listPairHeight (a, init) := by
      dsimp only [listPairHeight]
      have h1 := natAbs_mem_le_sum_map_natAbs hmem
      omega
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr hle
  · intro i hi
    rw [listRecurrence_init_at hrec.1 hi]
    have hmem : init[i]'(by have := hrec.1; omega) ∈ init := List.getElem_mem _
    have hle : (init[i]'(by have := hrec.1; omega)).natAbs ≤ listPairHeight (a, init) := by
      dsimp only [listPairHeight]
      have h1 := natAbs_mem_le_sum_map_natAbs hmem
      omega
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr hle

/-- Bounded prefix window checker for Positivity via `List.foldl`. -/
def checkPosWindow (q : (List ℤ × List ℤ) × (ℕ × ℕ)) : Bool :=
  let L := skolemPeriod q.1.1.length
  let M := max q.2.1 q.2.2
  (List.range (L * (M + 1))).foldl
    (fun ok n => ok && decide (0 ≤ listRecurrence q.1.1 q.1.2 n)) true

/-- Bounded shell checker for Ultimate Positivity via `List.foldl`. -/
def checkUltPosWindow (q : (List ℤ × List ℤ) × (ℕ × ℕ)) : Bool :=
  let L := skolemPeriod q.1.1.length
  let b₁ := q.2.1
  let span := max q.2.1 q.2.2 + 1 - b₁
  (List.range (L * span)).foldl
    (fun ok t =>
      let r := t % L
      let j := t / L
      ok && decide (0 ≤ listRecurrence q.1.1 q.1.2 (L * (b₁ + j) + r))) true

private theorem primrec₂_bool_and : Primrec₂ (fun a b : Bool => a && b) := by
  have h : Primrec (fun p : Bool × Bool => if p.1 = true then p.2 else false) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
      Primrec.snd (Primrec.const false)
  refine Primrec₂.uncurry.mp (h.of_eq fun ⟨a, b⟩ => ?_)
  cases a <;> cases b <;> rfl

private theorem foldl_and_eq_true_iff {α : Type*} (p : α → Bool) :
    ∀ (xs : List α) (init : Bool),
      xs.foldl (fun ok x => ok && p x) init = true ↔ (init = true ∧ ∀ x ∈ xs, p x = true)
  | [], init => by simp
  | x :: xs, init => by
    rw [List.foldl_cons, foldl_and_eq_true_iff p xs (init && p x)]
    simp only [Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, and_assoc]

private theorem primrec_checkPosWindow : Primrec checkPosWindow := by
  have hL : Primrec (fun q : (List ℤ × List ℤ) × (ℕ × ℕ) => skolemPeriod q.1.1.length) :=
    primrec_skolemPeriod.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
  have hM : Primrec (fun q : (List ℤ × List ℤ) × (ℕ × ℕ) => max q.2.1 q.2.2) :=
    Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hbound : Primrec (fun q : (List ℤ × List ℤ) × (ℕ × ℕ) =>
      skolemPeriod q.1.1.length * (max q.2.1 q.2.2 + 1)) :=
    Primrec.nat_mul.comp hL (Primrec.nat_add.comp hM (Primrec.const 1))
  have hstep : Primrec₂ (fun (q : (List ℤ × List ℤ) × (ℕ × ℕ)) (acc : Bool × ℕ) =>
      acc.1 && decide (0 ≤ listRecurrence q.1.1 q.1.2 acc.2)) :=
    (primrec₂_bool_and.comp (Primrec.fst.comp Primrec.snd)
      (primrecPred_int_nonneg.decide.comp (primrec_listRecurrence_uncurried.comp
        (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))))).to₂
  exact Primrec.list_foldl (Primrec.list_range.comp hbound) (Primrec.const true) hstep

private theorem primrec_checkUltPosWindow : Primrec checkUltPosWindow := by
  have hL : Primrec (fun q : (List ℤ × List ℤ) × (ℕ × ℕ) => skolemPeriod q.1.1.length) :=
    primrec_skolemPeriod.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
  have hb₁ : Primrec (fun q : (List ℤ × List ℤ) × (ℕ × ℕ) => q.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hM : Primrec (fun q : (List ℤ × List ℤ) × (ℕ × ℕ) => max q.2.1 q.2.2) :=
    Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hspan : Primrec (fun q : (List ℤ × List ℤ) × (ℕ × ℕ) => max q.2.1 q.2.2 + 1 - q.2.1) :=
    Primrec.nat_sub.comp (Primrec.nat_add.comp hM (Primrec.const 1)) hb₁
  have hbound : Primrec (fun q : (List ℤ × List ℤ) × (ℕ × ℕ) =>
      skolemPeriod q.1.1.length * (max q.2.1 q.2.2 + 1 - q.2.1)) :=
    Primrec.nat_mul.comp hL hspan
  have hLp : Primrec (fun p : ((List ℤ × List ℤ) × (ℕ × ℕ)) × (Bool × ℕ) =>
      skolemPeriod p.1.1.1.length) :=
    hL.comp Primrec.fst
  have ht : Primrec (fun p : ((List ℤ × List ℤ) × (ℕ × ℕ)) × (Bool × ℕ) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hrp : Primrec (fun p : ((List ℤ × List ℤ) × (ℕ × ℕ)) × (Bool × ℕ) =>
      p.2.2 % skolemPeriod p.1.1.1.length) :=
    Primrec.nat_mod.comp ht hLp
  have hjp : Primrec (fun p : ((List ℤ × List ℤ) × (ℕ × ℕ)) × (Bool × ℕ) =>
      p.2.2 / skolemPeriod p.1.1.1.length) :=
    Primrec.nat_div.comp ht hLp
  have hidx : Primrec (fun p : ((List ℤ × List ℤ) × (ℕ × ℕ)) × (Bool × ℕ) =>
      skolemPeriod p.1.1.1.length * (p.1.2.1 + p.2.2 / skolemPeriod p.1.1.1.length) +
        p.2.2 % skolemPeriod p.1.1.1.length) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp hLp (Primrec.nat_add.comp (hb₁.comp Primrec.fst) hjp))
      hrp
  have hstep : Primrec₂ (fun (q : (List ℤ × List ℤ) × (ℕ × ℕ)) (acc : Bool × ℕ) =>
      let L := skolemPeriod q.1.1.length
      acc.1 && decide (0 ≤ listRecurrence q.1.1 q.1.2 (L * (q.2.1 + acc.2 / L) + acc.2 % L))) :=
    (primrec₂_bool_and.comp (Primrec.fst.comp Primrec.snd)
      (primrecPred_int_nonneg.decide.comp (primrec_listRecurrence_uncurried.comp
        (Primrec.pair (Primrec.fst.comp Primrec.fst) hidx)))).to₂
  exact Primrec.list_foldl (Primrec.list_range.comp hbound) (Primrec.const true) hstep

private theorem zero_of_isClassForm_zero {u : ℕ → ℤ} {L r : ℕ}
    {β : Fin 0 → ℂ} {Q : Fin 0 → ℂ[X]}
    (hcf : IsClassForm u L r β Q) (m : ℕ) : u (L * m + r) = 0 := by
  have hm := hcf.2.2.2 m
  simp only [expPolySum, Finset.univ_eq_empty, Finset.sum_empty] at hm
  exact_mod_cast hm

/-- **Unconditional Bounded-Window Elimination of `PositivityDecisionOn P` &
`UltimatePositivityDecisionOn P` from `ClassDichotomyEffective P`** (requiring **no**
`ClassFormExists` hypothesis, since `classFormExists_holds` is proved unconditionally). -/
theorem classDichotomyEffective_implies_decisions_unconditional
    {P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    (hdich : ClassDichotomyEffective P) :
    PositivityDecisionOn P ∧ UltimatePositivityDecisionOn P := by
  rcases hdich with ⟨N, N', hcompN, hcompN', hD⟩
  have hlen : Computable (fun p : List ℤ × List ℤ => p.1.length) :=
    (Primrec.list_length.comp Primrec.fst).to_comp
  have hH : Computable listPairHeight := primrec_listPairHeight.to_comp
  have hb₁ : Computable (fun p : List ℤ × List ℤ => N p.1.length (listPairHeight p)) :=
    hcompN.comp hlen hH
  have hb₂ : Computable (fun p : List ℤ × List ℤ => N' p.1.length (listPairHeight p)) :=
    hcompN'.comp hlen hH
  have hpair : Computable (fun p : List ℤ × List ℤ =>
      (p, (N p.1.length (listPairHeight p), N' p.1.length (listPairHeight p)))) :=
    Computable.pair Computable.id (Computable.pair hb₁ hb₂)
  constructor
  · refine ⟨fun p => checkPosWindow (p, (N p.1.length (listPairHeight p),
        N' p.1.length (listPairHeight p))),
      primrec_checkPosWindow.to_comp.comp hpair, ?_⟩
    intro a init hrec hsat
    have hL_pos : 0 < skolemPeriod a.length := skolemPeriod_pos a.length
    have hcheck_iff :
        checkPosWindow ((a, init), (N a.length (listPairHeight (a, init)),
          N' a.length (listPairHeight (a, init)))) = true ↔
          ∀ n < skolemPeriod a.length *
            (max (N a.length (listPairHeight (a, init)))
              (N' a.length (listPairHeight (a, init))) + 1),
            0 ≤ listRecurrence a init n := by
      unfold checkPosWindow
      rw [foldl_and_eq_true_iff]
      simp [List.mem_range]
    rw [hcheck_iff]
    set k := a.length
    set H := listPairHeight (a, init)
    set L := skolemPeriod k
    set M := max (N k H) (N' k H)
    constructor
    · intro hwin n
      let r := n % L
      let m := n / L
      have hr_lt : r < L := Nat.mod_lt n hL_pos
      have hn_eq : L * m + r = n := Nat.div_add_mod n L
      by_cases hm_le : m ≤ M
      · have hn_lt : n < L * (M + 1) := by
          have : L * m + r < L * m + L := Nat.add_lt_add_left hr_lt (L * m)
          have : L * m + L ≤ L * (M + 1) := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left L (Nat.succ_le_succ hm_le)
          omega
        exact hwin n hn_lt
      · have hm_ge_N : N k H ≤ m := by
          have : N k H ≤ M := le_max_left _ _
          omega
        have hIsRec := isRecurrence_of_isRecList hrec
        obtain ⟨s, β, Q, hcf⟩ := classFormExists_holds k H _ _ hIsRec r hr_lt
        rcases Nat.eq_zero_or_pos s with rfl | hs_pos
        · rw [← hn_eq, zero_of_isClassForm_zero hcf m]
        · have hP : P s β Q := hsat r hr_lt s β Q hcf hs_pos
          rcases hD k H _ _ hIsRec r hr_lt s β Q hcf hs_pos hP with hpos_tail | ⟨⟨m₀, _, hm₀N', hneg⟩, _⟩
          · rw [← hn_eq]
            exact hpos_tail m hm_ge_N
          · exfalso
            have hm₀_le_M : m₀ ≤ M := le_trans hm₀N' (le_max_right _ _)
            have hn₀_lt : L * m₀ + r < L * (M + 1) := by
              have : L * m₀ + r < L * m₀ + L := Nat.add_lt_add_left hr_lt (L * m₀)
              have : L * m₀ + L ≤ L * (M + 1) := by
                rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left L (Nat.succ_le_succ hm₀_le_M)
              omega
            have hnonneg : 0 ≤ listRecurrence a init (skolemPeriod k * m₀ + r) :=
              hwin (L * m₀ + r) hn₀_lt
            omega
    · intro hall n _
      exact hall n
  · refine ⟨fun p => checkUltPosWindow (p, (N p.1.length (listPairHeight p),
        N' p.1.length (listPairHeight p))),
      primrec_checkUltPosWindow.to_comp.comp hpair, ?_⟩
    intro a init hrec hsat
    have hL_pos : 0 < skolemPeriod a.length := skolemPeriod_pos a.length
    have hcheck_iff :
        checkUltPosWindow ((a, init), (N a.length (listPairHeight (a, init)),
          N' a.length (listPairHeight (a, init)))) = true ↔
          ∀ t < skolemPeriod a.length *
            (max (N a.length (listPairHeight (a, init)))
              (N' a.length (listPairHeight (a, init))) + 1 -
                N a.length (listPairHeight (a, init))),
            0 ≤ listRecurrence a init
              (skolemPeriod a.length *
                (N a.length (listPairHeight (a, init)) + t / skolemPeriod a.length) +
                t % skolemPeriod a.length) := by
      unfold checkUltPosWindow
      rw [foldl_and_eq_true_iff]
      simp [List.mem_range]
    rw [hcheck_iff, Filter.eventually_atTop]
    set k := a.length
    set H := listPairHeight (a, init)
    set L := skolemPeriod k
    set b₁ := N k H
    set M := max (N k H) (N' k H)
    set span := M + 1 - b₁
    have hIsRec := isRecurrence_of_isRecList hrec
    constructor
    · intro hwin
      refine ⟨L * b₁, fun n hn => ?_⟩
      let r := n % L
      let m := n / L
      have hr_lt : r < L := Nat.mod_lt n hL_pos
      have hn_eq : L * m + r = n := Nat.div_add_mod n L
      have hm_ge : b₁ ≤ m := by
        by_contra hlt
        have hm_lt : m + 1 ≤ b₁ := by omega
        have : L * m + r < L * (m + 1) := by rw [Nat.mul_succ]; omega
        have : L * (m + 1) ≤ L * b₁ := Nat.mul_le_mul_left L hm_lt
        omega
      obtain ⟨s, β, Q, hcf⟩ := classFormExists_holds k H _ _ hIsRec r hr_lt
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · rw [← hn_eq, zero_of_isClassForm_zero hcf m]
      · have hP : P s β Q := hsat r hr_lt s β Q hcf hs_pos
        rcases hD k H _ _ hIsRec r hr_lt s β Q hcf hs_pos hP with hpos_tail | ⟨⟨m₀, hm₀N, hm₀N', hneg⟩, _⟩
        · rw [← hn_eq]
          exact hpos_tail m hm_ge
        · exfalso
          let j := m₀ - b₁
          have hm₀_le_M : m₀ ≤ M := le_trans hm₀N' (le_max_right _ _)
          have hj_lt : j < span := by omega
          let t := L * j + r
          have ht_lt : t < L * span := by
            have : L * j + r < L * j + L := Nat.add_lt_add_left hr_lt (L * j)
            have : L * j + L ≤ L * span := by
              rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left L hj_lt
            omega
          have ht_div : t / L = j := by
            dsimp [t]
            rw [Nat.mul_add_div hL_pos, Nat.div_eq_zero_iff.mpr (Or.inr hr_lt), add_zero]
          have ht_mod : t % L = r := by
            dsimp [t]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
          have hnonneg := hwin t ht_lt
          rw [ht_div, ht_mod, show b₁ + j = m₀ by omega] at hnonneg
          change 0 ≤ listRecurrence a init (skolemPeriod k * m₀ + r) at hnonneg
          omega
    · rintro ⟨B₀, hB₀⟩ t ht_lt
      let r := t % L
      let j := t / L
      have hr_lt : r < L := Nat.mod_lt t hL_pos
      let m := b₁ + j
      have hm_ge : b₁ ≤ m := Nat.le_add_right _ _
      obtain ⟨s, β, Q, hcf⟩ := classFormExists_holds k H _ _ hIsRec r hr_lt
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · rw [zero_of_isClassForm_zero hcf m]
      · have hP : P s β Q := hsat r hr_lt s β Q hcf hs_pos
        rcases hD k H _ _ hIsRec r hr_lt s β Q hcf hs_pos hP with hpos_tail | ⟨_, hinf_neg⟩
        · exact hpos_tail m hm_ge
        · exfalso
          obtain ⟨m₁, hm₁_ge, hm₁_neg⟩ := hinf_neg B₀
          have hn₁_ge : B₀ ≤ L * m₁ + r := by
            have : 1 * m₁ ≤ L * m₁ := Nat.mul_le_mul_right m₁ hL_pos
            omega
          have hnonneg : 0 ≤ listRecurrence a init (skolemPeriod k * m₁ + r) :=
            hB₀ (L * m₁ + r) hn₁_ge
          omega

/-- **Unconditional Deduction of `PositivityOrderFive` from `PositivityTame`** (using
`classFormCount_holds`, with no external assumption). -/
theorem positivityTame_implies_positivityOrderFive_unconditional
    (htame : PositivityTame) : PositivityOrderFive := by
  rcases htame with ⟨_, ⟨f, hf_comp, hf⟩, ⟨g, hg_comp, hg⟩⟩
  refine ⟨f, g, hf_comp, hg_comp, fun a init hrec hlen5 => ?_⟩
  have hsat : ClassesSatisfy (fun _ β Q => IsTameClass β Q) a.length (listRecurrence a init) := by
    intro r hr s β Q hcf _hs
    right; right; left
    have hIsRec := isRecurrence_of_isRecList hrec
    have htot := classFormCount_holds a.length (listPairHeight (a, init)) _ _ hIsRec r hr s β Q hcf
    have hdom_le : dominantCount β Q ≤ ∑ i : Fin s, ((Q i).natDegree + 1) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    exact le_trans hdom_le (le_trans htot hlen5)
  exact ⟨hf a init hrec hsat, hg a init hrec hsat⟩

/-- **Unconditional Deduction of `positivitySimple` and `ultimatePositivitySimple` from
`PositivitySimpleDominant`** (using `simpleListDominant_holds`, with no external assumption). -/
theorem positivitySimpleDominant_implies_simple_decisions_unconditional
    (hdec : PositivitySimpleDominant) :
    positivitySimple ∧ ultimatePositivitySimple := by
  rcases hdec with ⟨⟨f, hf_comp, hf⟩, ⟨g, hg_comp, hg⟩⟩
  exact ⟨⟨f, hf_comp, fun a init hs =>
      hf a init (simpleListDominant_holds a init hs).1 (simpleListDominant_holds a init hs).2⟩,
    ⟨g, hg_comp, fun a init hs =>
      hg a init (simpleListDominant_holds a init hs).1 (simpleListDominant_holds a init hs).2⟩⟩

/-- **Non-Weakening 10-to-3 Equivalence Collapse of Alpöge's `SkolemPositivity.Statement`**:
the full 10-conjunct `SkolemPositivity.Statement` is logically equivalent (without weakening) to
just three core Diophantine-approximation clauses:
`SignThresholdEffective ∧ ClassDichotomyEffective (fun _ β Q => IsTameClass β Q) ∧ PositivitySimpleDominant`. -/
theorem skolemPositivityStatement_iff_three_core_clauses :
    SkolemPositivityStatement ↔
      SignThresholdEffective ∧
      ClassDichotomyEffective (fun _ β Q => IsTameClass β Q) ∧
      PositivitySimpleDominant := by
  constructor
  · rintro ⟨_, _, hsign, _, ⟨htame_dich, _, _⟩, hsimp_dec, _, _, _, _⟩
    exact ⟨hsign, htame_dich, hsimp_dec⟩
  · rintro ⟨hsign, htame_dich, hsimp_dec⟩
    have hso_dich :
        ClassDichotomyEffective (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q) := by
      rcases htame_dich with ⟨N, N', hN, hN', hD⟩
      refine ⟨N, N', hN, hN', fun k H a u hrec r hr s β Q hcf hs hso =>
        hD k H a u hrec r hr s β Q hcf hs ?_⟩
      rcases hso with hst | hosc
      · exact Or.inl hst
      · exact Or.inr (Or.inl hosc)
    obtain ⟨hso_pos, hso_ult⟩ := classDichotomyEffective_implies_decisions_unconditional hso_dich
    obtain ⟨htame_pos, htame_ult⟩ :=
      classDichotomyEffective_implies_decisions_unconditional htame_dich
    have htame : PositivityTame := ⟨htame_dich, htame_pos, htame_ult⟩
    have hord5 : PositivityOrderFive :=
      positivityTame_implies_positivityOrderFive_unconditional htame
    obtain ⟨hp_simp, hu_simp⟩ :=
      positivitySimpleDominant_implies_simple_decisions_unconditional hsimp_dec
    exact ⟨classFormExists_holds, classFormCount_holds, hsign,
      ⟨hso_dich, hso_pos, hso_ult⟩, htame, hsimp_dec, hord5,
      simpleListDominant_holds, hp_simp, hu_simp⟩

/-! ## 3. Explicit order-6 critical-class boundary witness escaping `IsTameClass` -/

/-- Pythagorean rational-Gaussian unit-circle point `(3 + 4i) / 5 ∈ S¹`. -/
noncomputable def pythUnit : ℂ := (3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I

theorem pythUnit_norm_eq_one : ‖pythUnit‖ = 1 := by
  have hsq : Complex.normSq pythUnit = 1 := by
    unfold pythUnit
    rw [Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    norm_num
  rw [Complex.norm_def, hsq, Real.sqrt_one]

private def gaussThreeFour : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 =>
    let p := gaussThreeFour k
    (3 * p.1 - 4 * p.2, 4 * p.1 + 3 * p.2)

private theorem gaussThreeFour_cast_eq (k : ℕ) :
    ((3 : ℂ) + 4 * Complex.I) ^ k =
      ((gaussThreeFour k).1 : ℂ) + ((gaussThreeFour k).2 : ℂ) * Complex.I := by
  induction k with
  | zero => simp [gaussThreeFour]
  | succ k ih =>
    rw [pow_succ, ih]
    dsimp [gaussThreeFour]
    push_cast
    calc
      (((gaussThreeFour k).1 : ℂ) + ((gaussThreeFour k).2 : ℂ) * Complex.I) *
            (3 + 4 * Complex.I)
          = (3 * ((gaussThreeFour k).1 : ℂ) + 4 * ((gaussThreeFour k).2 : ℂ) * (Complex.I ^ 2)) +
              (4 * ((gaussThreeFour k).1 : ℂ) + 3 * ((gaussThreeFour k).2 : ℂ)) * Complex.I := by
            ring
      _ = (3 * ((gaussThreeFour k).1 : ℂ) - 4 * ((gaussThreeFour k).2 : ℂ)) +
            (4 * ((gaussThreeFour k).1 : ℂ) + 3 * ((gaussThreeFour k).2 : ℂ)) * Complex.I := by
          rw [Complex.I_sq]; ring

private theorem gaussThreeFour_mod_five :
    ∀ k : ℕ, 1 ≤ k → (gaussThreeFour k).1 % 5 = 3 ∧ (gaussThreeFour k).2 % 5 = 4 := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · decide
    · obtain ⟨ha, hb⟩ := ih hm
      dsimp [gaussThreeFour]
      omega

/-- Every positive power of `pythUnit = (3 + 4i)/5` has nonzero imaginary part (and in particular
`pythUnit` is not a root of unity). -/
theorem pythUnit_pow_im_ne_zero {k : ℕ} (hk : 1 ≤ k) : (pythUnit ^ k).im ≠ 0 := by
  have h5_eq : ((5 : ℂ) ^ k) * (pythUnit ^ k) = ((3 : ℂ) + 4 * Complex.I) ^ k := by
    rw [← mul_pow]
    congr 1
    unfold pythUnit
    ring
  rw [gaussThreeFour_cast_eq k] at h5_eq
  have him := congrArg Complex.im h5_eq
  have h5_real : ((5 : ℂ) ^ k) = (((5 : ℝ) ^ k : ℝ) : ℂ) := by norm_cast
  rw [h5_real, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
  have hrhs_im :
      ((((gaussThreeFour k).1 : ℂ) + ((gaussThreeFour k).2 : ℂ) * Complex.I)).im =
        ((gaussThreeFour k).2 : ℝ) := by
    simp [Complex.add_im, Complex.mul_im]
  rw [hrhs_im] at him
  have hb_ne0 : (gaussThreeFour k).2 ≠ 0 := by
    have hmod := (gaussThreeFour_mod_five k hk).2
    omega
  intro him0
  rw [him0, mul_zero] at him
  exact hb_ne0 (by exact_mod_cast him.symm)

private noncomputable def unitGridCell (M : ℕ) (hM : 1 ≤ M) (z : ℂ) : Fin M × Fin M :=
  (⟨min (M - 1) (Int.toNat ⌊(z.re + 1) * (M : ℝ) / 2⌋), by omega⟩,
   ⟨min (M - 1) (Int.toNat ⌊(z.im + 1) * (M : ℝ) / 2⌋), by omega⟩)

private theorem coord_in_cell_interval {M : ℕ} (hM : 1 ≤ M) {u : ℝ}
    (hu_lo : -1 ≤ u) (hu_hi : u ≤ 1) :
    let k : ℕ := min (M - 1) (Int.toNat ⌊(u + 1) * (M : ℝ) / 2⌋)
    (k : ℝ) ≤ (u + 1) * (M : ℝ) / 2 ∧ (u + 1) * (M : ℝ) / 2 ≤ (k : ℝ) + 1 := by
  intro k
  set y : ℝ := (u + 1) * (M : ℝ) / 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hu1_nn : 0 ≤ u + 1 := by linarith
  have hy_lo : 0 ≤ y := by
    dsimp [y]
    exact div_nonneg (mul_nonneg hu1_nn (le_of_lt hM_pos)) (by norm_num)
  have hy_hi : y ≤ (M : ℝ) := by
    dsimp [y]
    have : u + 1 ≤ 2 := by linarith
    nlinarith
  have hfl_nonneg : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy_lo
  have htoNat_cast : ((Int.toNat ⌊y⌋ : ℕ) : ℤ) = ⌊y⌋ := Int.toNat_of_nonneg hfl_nonneg
  have hfl_le_M : Int.toNat ⌊y⌋ ≤ M := by
    have h1 : ⌊y⌋ ≤ (M : ℤ) := Int.floor_le_iff.mpr (by push_cast; linarith)
    omega
  by_cases hle : Int.toNat ⌊y⌋ ≤ M - 1
  · have hk_eq : k = Int.toNat ⌊y⌋ := min_eq_right hle
    have hk_real : (k : ℝ) = (⌊y⌋ : ℝ) := by
      rw [hk_eq]
      exact_mod_cast htoNat_cast
    rw [hk_real]
    exact ⟨Int.floor_le y, le_of_lt (Int.lt_floor_add_one y)⟩
  · have hgt : M - 1 < Int.toNat ⌊y⌋ := Nat.lt_of_not_ge hle
    have hEqM : Int.toNat ⌊y⌋ = M := by omega
    have hk_eq : k = M - 1 := min_eq_left (le_of_lt hgt)
    have hfl_eq_M : ⌊y⌋ = (M : ℤ) := by rw [← htoNat_cast, hEqM]
    have hy_ge_M : (M : ℝ) ≤ y := by
      have := Int.floor_le y
      rwa [hfl_eq_M, Int.cast_natCast] at this
    have hk_real : (k : ℝ) = (M : ℝ) - 1 := by
      rw [hk_eq, Nat.cast_sub hM, Nat.cast_one]
    rw [hk_real]
    exact ⟨by linarith, by linarith⟩

private theorem unitCircle_pigeonhole_pow {w : ℂ} (hw : ‖w‖ = 1)
    (hne1 : ∀ k : ℕ, 1 ≤ k → w ^ k ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ 0 < ‖w ^ k - 1‖ ∧ ‖w ^ k - 1‖ < ε := by
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (3 / ε)
  have h3_pos : (0 : ℝ) < 3 / ε := by positivity
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := lt_trans h3_pos hM_gt
  have hM1 : 1 ≤ M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0, Nat.cast_zero] at hM_pos_real
    linarith
  let f : Fin (M * M + 1) → Fin M × Fin M := fun t => unitGridCell M hM1 (w ^ (t : ℕ))
  have hcard_lt : Fintype.card (Fin M × Fin M) < Fintype.card (Fin (M * M + 1)) := by
    simp
  obtain ⟨t₁, t₂, ht_ne, hcell_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
  have hpair : ∃ (i j : ℕ), i < j ∧ unitGridCell M hM1 (w ^ i) = unitGridCell M hM1 (w ^ j) := by
    rcases lt_trichotomy (t₁ : ℕ) (t₂ : ℕ) with hlt | heq | hgt
    · exact ⟨t₁, t₂, hlt, hcell_eq⟩
    · exact False.elim (ht_ne (Fin.ext heq))
    · exact ⟨t₂, t₁, hgt, hcell_eq.symm⟩
  rcases hpair with ⟨i, j, hij, hcell⟩
  have hbd : ∀ n : ℕ, -1 ≤ (w ^ n).re ∧ (w ^ n).re ≤ 1 ∧ -1 ≤ (w ^ n).im ∧ (w ^ n).im ≤ 1 := by
    intro n
    have hn_norm : ‖w ^ n‖ = 1 := by rw [norm_pow, hw, one_pow]
    have hre_abs : |(w ^ n).re| ≤ 1 := (Complex.abs_re_le_norm (w ^ n)).trans_eq hn_norm
    have him_abs : |(w ^ n).im| ≤ 1 := (Complex.abs_im_le_norm (w ^ n)).trans_eq hn_norm
    have hre := abs_le.mp hre_abs
    have him := abs_le.mp him_abs
    exact ⟨hre.1, hre.2, him.1, him.2⟩
  have hre_eq : (unitGridCell M hM1 (w ^ i)).1.1 = (unitGridCell M hM1 (w ^ j)).1.1 :=
    congrArg (fun p => p.1.1) hcell
  have him_eq : (unitGridCell M hM1 (w ^ i)).2.1 = (unitGridCell M hM1 (w ^ j)).2.1 :=
    congrArg (fun p => p.2.1) hcell
  have hre_i := coord_in_cell_interval hM1 (hbd i).1 (hbd i).2.1
  have hre_j := coord_in_cell_interval hM1 (hbd j).1 (hbd j).2.1
  have him_i := coord_in_cell_interval hM1 (hbd i).2.2.1 (hbd i).2.2.2
  have him_j := coord_in_cell_interval hM1 (hbd j).2.2.1 (hbd j).2.2.2
  dsimp only at hre_i hre_j him_i him_j
  dsimp only [unitGridCell] at hre_eq him_eq
  rw [← hre_eq] at hre_j
  rw [← him_eq] at him_j
  have hre_mul_sq : (((w ^ j).re - (w ^ i).re) * (M : ℝ)) ^ 2 ≤ 4 := by
    have h1 : ((w ^ j).re - (w ^ i).re) * (M : ℝ) ≤ 2 := by linarith
    have h2 : -2 ≤ ((w ^ j).re - (w ^ i).re) * (M : ℝ) := by linarith
    nlinarith
  have him_mul_sq : (((w ^ j).im - (w ^ i).im) * (M : ℝ)) ^ 2 ≤ 4 := by
    have h1 : ((w ^ j).im - (w ^ i).im) * (M : ℝ) ≤ 2 := by linarith
    have h2 : -2 ≤ ((w ^ j).im - (w ^ i).im) * (M : ℝ) := by linarith
    nlinarith
  have hnorm_sq : ‖w ^ j - w ^ i‖ ^ 2 ≤ 8 / (M : ℝ) ^ 2 := by
    rw [le_div_iff₀ (pow_pos hM_pos_real 2), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    nlinarith
  let k : ℕ := j - i
  have hk1 : 1 ≤ k := by omega
  have hfac : w ^ j - w ^ i = w ^ i * (w ^ k - 1) := by
    rw [mul_sub, mul_one, ← pow_add, show i + k = j by omega]
  have hnorm_eq : ‖w ^ k - 1‖ = ‖w ^ j - w ^ i‖ := by
    rw [hfac, norm_mul, norm_pow, hw, one_pow, one_mul]
  have hnorm_lt_3M : ‖w ^ k - 1‖ < 3 / (M : ℝ) := by
    have hsq_lt : ‖w ^ k - 1‖ ^ 2 < (3 / (M : ℝ)) ^ 2 := by
      rw [hnorm_eq]
      have h89 : 8 / (M : ℝ) ^ 2 < 9 / (M : ℝ) ^ 2 :=
        div_lt_div_of_pos_right (by norm_num) (pow_pos hM_pos_real 2)
      calc
        ‖w ^ j - w ^ i‖ ^ 2 ≤ 8 / (M : ℝ) ^ 2 := hnorm_sq
        _ < 9 / (M : ℝ) ^ 2 := h89
        _ = (3 / (M : ℝ)) ^ 2 := by ring
    nlinarith [norm_nonneg (w ^ k - 1), show (0 : ℝ) < 3 / (M : ℝ) by positivity]
  have h3M_lt_ε : 3 / (M : ℝ) < ε := by
    rw [div_lt_iff₀ hM_pos_real]
    have h1 : 3 < ε * (M : ℝ) := by
      have h2 := mul_lt_mul_of_pos_left hM_gt hε
      rwa [mul_div_cancel₀ 3 (ne_of_gt hε)] at h2
    exact h1
  exact ⟨k, hk1, norm_pos_iff.mpr (sub_ne_zero.mpr (hne1 k hk1)), lt_trans hnorm_lt_3M h3M_lt_ε⟩

private theorem unit_circle_chord_re_im {v : ℂ} (hv : ‖v‖ = 1) (hδ : ‖v - 1‖ ≤ 1) :
    1 - v.re = ‖v - 1‖ ^ 2 / 2 ∧ (3 / 4 : ℝ) * ‖v - 1‖ ≤ |v.im| := by
  have hv_sq : v.re ^ 2 + v.im ^ 2 = 1 := by
    have h1 : Complex.normSq v = 1 := by
      rw [Complex.normSq_eq_norm_sq, hv, one_pow]
    rw [Complex.normSq_apply] at h1
    linarith
  have hd_sq : ‖v - 1‖ ^ 2 = (v.re - 1) ^ 2 + v.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    ring
  have h1_re : 1 - v.re = ‖v - 1‖ ^ 2 / 2 := by linarith
  have him_sq : (3 / 4 : ℝ) * ‖v - 1‖ ^ 2 ≤ |v.im| ^ 2 := by
    rw [sq_abs]
    have hle1 : ‖v - 1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (v - 1)]
    have hpow4 : ‖v - 1‖ ^ 4 ≤ ‖v - 1‖ ^ 2 := by
      calc
        ‖v - 1‖ ^ 4 = ‖v - 1‖ ^ 2 * ‖v - 1‖ ^ 2 := by ring
        _ ≤ ‖v - 1‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hle1 (sq_nonneg _)
        _ = ‖v - 1‖ ^ 2 := mul_one _
    nlinarith
  have habs_ge : (3 / 4 : ℝ) * ‖v - 1‖ ≤ |v.im| := by
    have h9_12 : ((3 / 4 : ℝ) * ‖v - 1‖) ^ 2 ≤ |v.im| ^ 2 := by nlinarith
    nlinarith [norm_nonneg (v - 1), abs_nonneg v.im]
  exact ⟨h1_re, habs_ge⟩

private theorem pythUnit_exists_small_neg_im_pow {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (m : ℕ) (δ : ℝ), 1 ≤ m ∧ 0 < δ ∧ δ < ε ∧
      1 - (pythUnit ^ m).re ≤ (9 / 8 : ℝ) * δ ^ 2 ∧
      (pythUnit ^ m).im < -(1 / 4 : ℝ) * δ := by
  have hne1 : ∀ k : ℕ, 1 ≤ k → pythUnit ^ k ≠ 1 := fun k hk h1 =>
    pythUnit_pow_im_ne_zero hk (by simp [h1])
  obtain ⟨k, hk1, hδ_pos, hδ_lt⟩ := unitCircle_pigeonhole_pow pythUnit_norm_eq_one hne1 hε
  set v : ℂ := pythUnit ^ k
  set δ : ℝ := ‖v - 1‖
  have hv_norm : ‖v‖ = 1 := by dsimp [v]; rw [norm_pow, pythUnit_norm_eq_one, one_pow]
  obtain ⟨hv_re, hv_im_abs⟩ := unit_circle_chord_re_im hv_norm (le_of_lt (lt_of_lt_of_le hδ_lt hε1))
  by_cases him_neg : v.im < 0
  · refine ⟨k, δ, hk1, hδ_pos, hδ_lt, ?_, ?_⟩
    · rw [hv_re]; nlinarith
    · rw [abs_of_neg him_neg] at hv_im_abs
      linarith
  · push Not at him_neg
    have him_ge : (3 / 4 : ℝ) * δ ≤ v.im := by
      rwa [abs_of_nonneg him_neg] at hv_im_abs
    have hv_ne1 : ∀ r : ℕ, 1 ≤ r → v ^ r ≠ 1 := fun r hr h1 => by
      dsimp [v] at h1
      rw [← pow_mul] at h1
      exact hne1 (k * r) (Nat.mul_le_mul hk1 hr) h1
    obtain ⟨r, hr1, _, hu_lt⟩ :=
      unitCircle_pigeonhole_pow hv_norm hv_ne1 (by linarith : 0 < δ / 2)
    have hr2 : 2 ≤ r := by
      by_contra hlt2
      have hr_eq1 : r = 1 := by omega
      rw [hr_eq1, pow_one] at hu_lt
      linarith
    let m : ℕ := (r - 1) * k
    have hm1 : 1 ≤ m := by
      simpa using Nat.mul_le_mul (by omega : 1 ≤ r - 1) hk1
    have hvm : pythUnit ^ m * v = v ^ r := by
      dsimp [v, m]
      rw [← pow_add, ← pow_mul, show (r - 1) * k + k = k * r by
        calc (r - 1) * k + k = ((r - 1) + 1) * k := by ring
        _ = r * k := by rw [Nat.sub_add_cancel hr1]
        _ = k * r := mul_comm r k]
    have hv_mul_star : v * star v = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv_norm]
      norm_num
    have hpm_eq : pythUnit ^ m = v ^ r * star v := by
      calc
        pythUnit ^ m = (pythUnit ^ m * v) * star v := by
          rw [mul_assoc, hv_mul_star, mul_one]
        _ = v ^ r * star v := by rw [hvm]
    have hpm_dist : ‖pythUnit ^ m - 1‖ ≤ (3 / 2 : ℝ) * δ := by
      have heq : ‖pythUnit ^ m - 1‖ = ‖v ^ r - v‖ := by
        calc
          ‖pythUnit ^ m - 1‖ = ‖(pythUnit ^ m - 1) * v‖ := by
            rw [norm_mul, hv_norm, mul_one]
          _ = ‖v ^ r - v‖ := by rw [sub_mul, one_mul, hvm]
      rw [heq]
      calc
        ‖v ^ r - v‖ = ‖(v ^ r - 1) - (v - 1)‖ := by ring_nf
        _ ≤ ‖v ^ r - 1‖ + ‖v - 1‖ := norm_sub_le _ _
        _ ≤ δ / 2 + δ := by linarith
        _ = (3 / 2 : ℝ) * δ := by ring
    have hpm_norm : ‖pythUnit ^ m‖ = 1 := by
      rw [norm_pow, pythUnit_norm_eq_one, one_pow]
    have hpm_re : 1 - (pythUnit ^ m).re = ‖pythUnit ^ m - 1‖ ^ 2 / 2 := by
      have h1 : Complex.normSq (pythUnit ^ m) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hpm_norm, one_pow]
      rw [Complex.normSq_apply] at h1
      have h2 : ‖pythUnit ^ m - 1‖ ^ 2 = ((pythUnit ^ m).re - 1) ^ 2 + (pythUnit ^ m).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
        ring
      linarith
    have hpm_im : (pythUnit ^ m).im < -(1 / 4 : ℝ) * δ := by
      have hsplit : pythUnit ^ m = (v ^ r - 1) * star v + star v := by
        rw [hpm_eq]; ring
      have him_split : (pythUnit ^ m).im = ((v ^ r - 1) * star v).im - v.im := by
        rw [hsplit, Complex.add_im, Complex.star_def, Complex.conj_im]
        ring
      have herr : ((v ^ r - 1) * star v).im < δ / 2 := by
        calc
          ((v ^ r - 1) * star v).im
              ≤ ‖(v ^ r - 1) * star v‖ := Complex.im_le_norm _
          _ = ‖v ^ r - 1‖ * ‖v‖ := by rw [norm_mul, norm_star]
          _ = ‖v ^ r - 1‖ := by rw [hv_norm, mul_one]
          _ < δ / 2 := hu_lt
      linarith
    refine ⟨m, δ, hm1, hδ_pos, hδ_lt, ?_, hpm_im⟩
    rw [hpm_re]
    have hsq_le : ‖pythUnit ^ m - 1‖ ^ 2 ≤ ((3 / 2 : ℝ) * δ) ^ 2 := by
      nlinarith [norm_nonneg (pythUnit ^ m - 1)]
    linarith

/-- Explicit 3-base unit-circle tuple `(1, (3 + 4i)/5, (3 - 4i)/5)` realizing an order-6 critical
dominant class. -/
noncomputable def criticalSixBeta (i : Fin 3) : ℂ :=
  if i = 0 then 1 else if i = 1 then pythUnit else star pythUnit

/-- Explicit degree-1 polynomial coefficients on `criticalSixBeta` giving `dominantCount = 6` and
`dominantPart x m = x (1 - Re(l^m)) + Im(l^m)`. -/
noncomputable def criticalSixPoly (i : Fin 3) : ℂ[X] :=
  if i = 0 then Polynomial.X
  else if i = 1 then Polynomial.C (-1 / 2 : ℂ) * Polynomial.X + Polynomial.C (-Complex.I / 2)
  else Polynomial.C (-1 / 2 : ℂ) * Polynomial.X + Polynomial.C (Complex.I / 2)

private theorem criticalSixBeta_norm (i : Fin 3) : ‖criticalSixBeta i‖ = 1 := by
  fin_cases i
  · simp [criticalSixBeta]
  · simpa [criticalSixBeta] using pythUnit_norm_eq_one
  · simp [criticalSixBeta, pythUnit_norm_eq_one]

private theorem criticalSix_dominantModulus_and_indices :
    dominantModulus criticalSixBeta = 1 ∧ dominantIndices criticalSixBeta = Finset.univ := by
  have hnn : ∀ i : Fin 3, ‖criticalSixBeta i‖₊ = 1 := fun i => by
    ext
    exact criticalSixBeta_norm i
  have hmod : dominantModulus criticalSixBeta = 1 := by
    unfold dominantModulus
    have hsup : (Finset.univ.sup fun i : Fin 3 => ‖criticalSixBeta i‖₊) = 1 := by
      apply le_antisymm
      · refine Finset.sup_le fun i _ => ?_
        rw [hnn i]
      · have h0 := Finset.le_sup (f := fun i : Fin 3 => ‖criticalSixBeta i‖₊)
          (Finset.mem_univ (0 : Fin 3))
        rwa [hnn 0] at h0
    rw [hsup]
    norm_cast
  refine ⟨hmod, ?_⟩
  ext i
  simp [dominantIndices, hmod, criticalSixBeta_norm i]

private theorem criticalSixPoly_natDegree (i : Fin 3) : (criticalSixPoly i).natDegree = 1 := by
  fin_cases i
  · simp [criticalSixPoly]
  · change (Polynomial.C (-1 / 2 : ℂ) * Polynomial.X + Polynomial.C (-Complex.I / 2)).natDegree = 1
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X]
  · change (Polynomial.C (-1 / 2 : ℂ) * Polynomial.X + Polynomial.C (Complex.I / 2)).natDegree = 1
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X]

private theorem criticalSix_dominantPart_eq (x : ℝ) (m : ℕ) :
    dominantPart criticalSixBeta criticalSixPoly x m =
      x * (1 - (pythUnit ^ m).re) + (pythUnit ^ m).im := by
  obtain ⟨_, hind⟩ := criticalSix_dominantModulus_and_indices
  unfold dominantPart
  rw [hind, Fin.sum_univ_three]
  have hb0 : criticalSixBeta 0 = 1 := rfl
  have hb1 : criticalSixBeta 1 = pythUnit := rfl
  have hb2 : criticalSixBeta 2 = star pythUnit := rfl
  have hq0 : criticalSixPoly 0 = Polynomial.X := rfl
  have hq1 : criticalSixPoly 1 =
      Polynomial.C (-1 / 2 : ℂ) * Polynomial.X + Polynomial.C (-Complex.I / 2) := rfl
  have hq2 : criticalSixPoly 2 =
      Polynomial.C (-1 / 2 : ℂ) * Polynomial.X + Polynomial.C (Complex.I / 2) := rfl
  rw [hb0, hb1, hb2, hq0, hq1, hq2, one_pow, mul_one, ← star_pow]
  simp only [Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  have hre_star : (star (pythUnit ^ m)).re = (pythUnit ^ m).re := Complex.conj_re _
  have him_star : (star (pythUnit ^ m)).im = -(pythUnit ^ m).im := Complex.conj_im _
  have hre_e1 : ((-1 / 2 : ℂ) * (x : ℂ) + (-Complex.I / 2)).re = -x / 2 := by
    simp [Complex.add_re, Complex.mul_re]
    ring
  have him_e1 : ((-1 / 2 : ℂ) * (x : ℂ) + (-Complex.I / 2)).im = -1 / 2 := by
    simp [Complex.add_im, Complex.mul_im]
  have hre_e2 : ((-1 / 2 : ℂ) * (x : ℂ) + (Complex.I / 2)).re = -x / 2 := by
    simp [Complex.add_re, Complex.mul_re]
    ring
  have him_e2 : ((-1 / 2 : ℂ) * (x : ℂ) + (Complex.I / 2)).im = 1 / 2 := by
    simp [Complex.add_im, Complex.mul_im]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, hre_star, him_star,
    hre_e1, him_e1, hre_e2, him_e2]
  ring

/-- **Order-6 Critical-Class Boundary Obstruction (`¬ IsTameClass`)**:
`criticalSixBeta` and `criticalSixPoly` form a non-degenerate 3-base order-6 class
(`dominantCount = 6`) that lies in `IsCriticalClass 7`, is neither `IsStableClass` nor
`IsOscillatingClass`, and therefore escapes `IsTameClass` — demonstrating why Alpöge's `IsTameClass`
stratification must explicitly carve out `(dominantCount = 6 ∧ IsCriticalClass 7)`. -/
theorem criticalSix_escapes_tame_stratification :
    Function.Injective criticalSixBeta ∧
      (∀ i : Fin 3, criticalSixBeta i ≠ 0) ∧
      (∀ i : Fin 3, criticalSixPoly i ≠ 0) ∧
      dominantCount criticalSixBeta criticalSixPoly = 6 ∧
      IsCriticalClass 7 criticalSixBeta criticalSixPoly ∧
      ¬ IsStableClass criticalSixBeta criticalSixPoly ∧
      ¬ IsOscillatingClass criticalSixBeta criticalSixPoly ∧
      ¬ IsTameClass criticalSixBeta criticalSixPoly := by
  obtain ⟨hmod, hind⟩ := criticalSix_dominantModulus_and_indices
  have him_pyth : pythUnit.im = 4 / 5 := by
    unfold pythUnit
    simp [Complex.add_im, Complex.mul_im]
  have him_b0 : (criticalSixBeta 0).im = 0 := by simp [criticalSixBeta]
  have him_b1 : (criticalSixBeta 1).im = 4 / 5 := by simpa [criticalSixBeta] using him_pyth
  have him_b2 : (criticalSixBeta 2).im = -(4 / 5) := by
    change (star pythUnit).im = -(4 / 5)
    rw [Complex.star_def, Complex.conj_im, him_pyth]
  have hinj : Function.Injective criticalSixBeta := by
    intro i j hij
    have him_eq := congrArg Complex.im hij
    fin_cases i <;> fin_cases j <;> dsimp only at him_eq
    · rfl
    · change (criticalSixBeta 0).im = (criticalSixBeta 1).im at him_eq
      rw [him_b0, him_b1] at him_eq; norm_num at him_eq
    · change (criticalSixBeta 0).im = (criticalSixBeta 2).im at him_eq
      rw [him_b0, him_b2] at him_eq; norm_num at him_eq
    · change (criticalSixBeta 1).im = (criticalSixBeta 0).im at him_eq
      rw [him_b1, him_b0] at him_eq; norm_num at him_eq
    · rfl
    · change (criticalSixBeta 1).im = (criticalSixBeta 2).im at him_eq
      rw [him_b1, him_b2] at him_eq; norm_num at him_eq
    · change (criticalSixBeta 2).im = (criticalSixBeta 0).im at him_eq
      rw [him_b2, him_b0] at him_eq; norm_num at him_eq
    · change (criticalSixBeta 2).im = (criticalSixBeta 1).im at him_eq
      rw [him_b2, him_b1] at him_eq; norm_num at him_eq
    · rfl
  have hβ_ne : ∀ i : Fin 3, criticalSixBeta i ≠ 0 := fun i h0 => by
    have hn := criticalSixBeta_norm i
    rw [h0, norm_zero] at hn
    norm_num at hn
  have hQ_ne : ∀ i : Fin 3, criticalSixPoly i ≠ 0 := fun i h0 => by
    have hd := criticalSixPoly_natDegree i
    rw [h0, Polynomial.natDegree_zero] at hd
    omega
  have hcount : dominantCount criticalSixBeta criticalSixPoly = 6 := by
    unfold dominantCount
    rw [hind, Fin.sum_univ_three]
    simp [criticalSixPoly_natDegree]
  have hcrit : IsCriticalClass 7 criticalSixBeta criticalSixPoly := by
    refine ⟨pythUnit, 1, 1, 1, 0, pythUnit_norm_eq_one, norm_one, by norm_num,
      by norm_num, by norm_num, fun x m => ?_⟩
    rw [criticalSix_dominantPart_eq x m, hmod]
    simp
  have hnot_stable : ¬ IsStableClass criticalSixBeta criticalSixPoly := by
    rintro ⟨X, hX⟩
    let x : ℝ := max X 1
    have hx_ge_X : X ≤ x := le_max_left X 1
    have hx_ge_1 : 1 ≤ x := le_max_right X 1
    have hε_pos : 0 < 1 / (9 * x) := by positivity
    have hε_le1 : 1 / (9 * x) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    obtain ⟨m, δ, _, hδ_pos, hδ_lt, hre_le, him_lt⟩ :=
      pythUnit_exists_small_neg_im_pow hε_pos hε_le1
    have hnonneg := hX x hx_ge_X m
    rw [criticalSix_dominantPart_eq x m] at hnonneg
    have hxδ_lt : x * δ < 1 / 9 := by
      have h1 : x * δ < x * (1 / (9 * x)) := mul_lt_mul_of_pos_left hδ_lt (by positivity)
      have hx_ne : x ≠ 0 := by linarith
      have h2 : x * (1 / (9 * x)) = 1 / 9 := by field_simp [hx_ne]
      linarith
    have hx_re : x * (1 - (pythUnit ^ m).re) ≤ (9 / 8 : ℝ) * (x * δ) * δ := by
      have h1 : x * (1 - (pythUnit ^ m).re) ≤ x * ((9 / 8 : ℝ) * δ ^ 2) :=
        mul_le_mul_of_nonneg_left hre_le (by positivity)
      linarith [show x * ((9 / 8 : ℝ) * δ ^ 2) = (9 / 8 : ℝ) * (x * δ) * δ by ring]
    have hx_re_lt : (9 / 8 : ℝ) * (x * δ) * δ < (1 / 8 : ℝ) * δ := by nlinarith
    linarith
  have hnot_osc : ¬ IsOscillatingClass criticalSixBeta criticalSixPoly := by
    rintro ⟨m, hm_neg⟩
    have hdom_deg : dominantDegree criticalSixBeta criticalSixPoly = 1 := by
      unfold dominantDegree
      rw [hind]
      apply le_antisymm
      · refine Finset.sup_le fun i _ => ?_
        rw [criticalSixPoly_natDegree i]
      · have h0 := Finset.le_sup (f := fun i : Fin 3 => (criticalSixPoly i).natDegree)
          (Finset.mem_univ (0 : Fin 3))
        rwa [criticalSixPoly_natDegree 0] at h0
    unfold dominantLead at hm_neg
    rw [hind, hdom_deg, Fin.sum_univ_three] at hm_neg
    have hb0 : criticalSixBeta 0 = 1 := rfl
    have hb1 : criticalSixBeta 1 = pythUnit := rfl
    have hb2 : criticalSixBeta 2 = star pythUnit := rfl
    have hc0 : (criticalSixPoly 0).coeff 1 = 1 := by
      change (Polynomial.X : ℂ[X]).coeff 1 = 1
      exact Polynomial.coeff_X_one
    have hc1 : (criticalSixPoly 1).coeff 1 = (-1 / 2 : ℂ) := by
      change (Polynomial.C (-1 / 2 : ℂ) * Polynomial.X +
        Polynomial.C (-Complex.I / 2)).coeff 1 = (-1 / 2 : ℂ)
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
        Polynomial.coeff_C_of_ne_zero (by decide), mul_one, add_zero]
    have hc2 : (criticalSixPoly 2).coeff 1 = (-1 / 2 : ℂ) := by
      change (Polynomial.C (-1 / 2 : ℂ) * Polynomial.X +
        Polynomial.C (Complex.I / 2)).coeff 1 = (-1 / 2 : ℂ)
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
        Polynomial.coeff_C_of_ne_zero (by decide), mul_one, add_zero]
    rw [hb0, hb1, hb2, hc0, hc1, hc2, one_pow, mul_one, ← star_pow] at hm_neg
    have hre_star : (star (pythUnit ^ m)).re = (pythUnit ^ m).re := Complex.conj_re _
    have him_star : (star (pythUnit ^ m)).im = -(pythUnit ^ m).im := Complex.conj_im _
    have hre_half : (-1 / 2 : ℂ).re = -1 / 2 := by norm_num
    have him_half : (-1 / 2 : ℂ).im = 0 := by norm_num
    simp only [Complex.add_re, Complex.mul_re, Complex.one_re, hre_star, him_star,
      hre_half, him_half, zero_mul, sub_zero] at hm_neg
    have hre_le1 : (pythUnit ^ m).re ≤ 1 := by
      have hn : ‖pythUnit ^ m‖ = 1 := by rw [norm_pow, pythUnit_norm_eq_one, one_pow]
      calc
        (pythUnit ^ m).re ≤ ‖pythUnit ^ m‖ := Complex.re_le_norm _
        _ = 1 := hn
    linarith
  have hnot_tame : ¬ IsTameClass criticalSixBeta criticalSixPoly := by
    rintro (hst | hosc | hle5 | heq7 | ⟨_, hncrit⟩)
    · exact hnot_stable hst
    · exact hnot_osc hosc
    · omega
    · omega
    · exact hncrit hcrit
  exact ⟨hinj, hβ_ne, hQ_ne, hcount, hcrit, hnot_stable, hnot_osc, hnot_tame⟩

end TruthMines.SkolemPositivityClassFormCollapse
