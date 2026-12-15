import TruthMines.UnconditionalPrimeGaps.LargeModuliBombieriVinogradov

/-!
# Arithmetic Progression Discrepancy and Conductor Reduction

Connects the prime-counting discrepancy in arithmetic progressions
`∑_{q ≤ Q} |ψ(X; q, a_q) - ψ(X) / φ(q)|`
directly to sums over primitive Dirichlet characters via orthogonality and conductor reduction:
1. `le_totient_mul_card_divisors` & `sum_inv_totient_le`: elementary `∑_{m=1}^Q 1/φ(m) ≤ H(Q)^2`.
2. `sum_vonMangoldt_not_coprime_le`: non-coprime prime-power error `≤ (log₂ q + 1)(log₂ X + 1) log X`.
3. `abs_psiAP_sub_le_char_sum`: orthogonality + reduction to primitive characters dividing `q`.
4. `sum_psiAP_discrepancy_le_primitive` & `bombieri_vinogradov_split_at_Q1`: combines the
   conductor reduction with `large_moduli_bombieri_vinogradov_explicit`, reducing full
   Bombieri–Vinogradov solely to small primitive conductors `2 ≤ d < Q₁`.
-/

set_option autoImplicit false

open scoped BigOperators
open ArithmeticFunction DirichletCharacter Classical

namespace TruthMines.UnconditionalPrimeGaps

/-! ### 1. Elementary bound `∑_{m=1}^Q 1 / φ(m) ≤ H(Q)^2` -/

/-- For every `m ≥ 1`, `m ≤ φ(m) * τ(m)`. -/
lemma le_totient_mul_card_divisors (m : ℕ) (hm : 1 ≤ m) :
    m ≤ Nat.totient m * (Nat.divisors m).card := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp
  | prime_pow p k hp hk =>
      rw [Nat.totient_prime_pow hp hk]
      have hcard : (Nat.divisors (p ^ k)).card = k + 1 := by
        rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      rw [hcard]
      have hp2 : 2 ≤ p := hp.two_le
      have h2le : 2 ≤ k + 1 := by omega
      have hpow : p ^ k = p ^ (k - 1) * p := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
      calc p ^ k = p ^ (k - 1) * p := hpow
        _ ≤ p ^ (k - 1) * (2 * (p - 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = p ^ (k - 1) * (p - 1) * 2 := by ring
        _ ≤ p ^ (k - 1) * (p - 1) * (k + 1) := Nat.mul_le_mul_left _ h2le
  | coprime a b ha hb hcop iha ihb =>
      have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      rw [Nat.totient_mul hcop, hcop.card_divisors_mul]
      calc a * b ≤ (Nat.totient a * (Nat.divisors a).card) *
              (Nat.totient b * (Nat.divisors b).card) :=
            Nat.mul_le_mul (iha ha1) (ihb hb1)
        _ = Nat.totient a * Nat.totient b * ((Nat.divisors a).card * (Nat.divisors b).card) := by
            ring

/-- Elementary bound `∑_{m=1}^Q 1 / φ(m) ≤ H(Q)^2` for all `Q : ℕ`. -/
lemma sum_inv_totient_le (Q : ℕ) :
    (∑ m ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.totient m : ℝ)) ≤ (harmonicSum Q) ^ 2 := by
  have hterm : ∀ m ∈ Finset.Icc 1 Q,
      (1 : ℝ) / (Nat.totient m : ℝ) ≤ ((Nat.divisors m).card : ℝ) / (m : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hphi_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    rw [div_le_div_iff₀ hphi_pos hm_pos, one_mul, mul_comm]
    exact_mod_cast le_totient_mul_card_divisors m hm1
  have h1 := Finset.sum_le_sum hterm
  have h2 := sum_divisors_pow_div_le 1 Q
  simp only [pow_one] at h2
  exact h1.trans h2

/-! ### 2. Non-coprime prime-power error bound -/

/-- Number of prime factors of `q ≥ 1` is at most `Nat.log 2 q + 1`. -/
lemma card_primeFactors_le_log_succ (q : ℕ) (hq : 1 ≤ q) :
    q.primeFactors.card ≤ Nat.log 2 q + 1 := by
  have hpow : 2 ^ q.primeFactors.card ≤ q := by
    calc 2 ^ q.primeFactors.card
        = ∏ _p ∈ q.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ q.primeFactors, p :=
          Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  have hlog : q.primeFactors.card ≤ Nat.log 2 q :=
    Nat.le_log_of_pow_le (by omega) hpow
  omega

/-- The sum of `Λ(n)` over `n ∈ [1, X]` not coprime to `q` is at most
`(log₂ q + 1) * (log₂ X + 1) * log X`. -/
lemma sum_vonMangoldt_not_coprime_le (X q : ℕ) (hX : 1 ≤ X) (hq : 1 ≤ q) :
    (∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n q), Λ n) ≤
      ((Nat.log 2 q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by
  let S : Finset ℕ := (Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n q ∧ IsPrimePow n)
  have hrew : (∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n q), Λ n) =
      ∑ n ∈ S, Λ n := by
    symm
    refine Finset.sum_subset (fun n hn => ?_) (fun n hn hnot => ?_)
    · simp only [S, Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
    · simp only [S, Finset.mem_filter] at hn hnot
      have hnp : ¬ IsPrimePow n := fun hpp => hnot ⟨hn.1, hn.2, hpp⟩
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp
  rw [hrew]
  have hsub : S ⊆ q.primeFactors.biUnion fun p =>
      (Finset.Icc 1 (Nat.log 2 X + 1)).image (fun k => p ^ k) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnX⟩, hncop, hpp⟩
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, k, hp, hk, rfl⟩
    have hp_dvd_q : p ∣ q := by
      by_contra hndvd
      have hcop_p : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr hndvd
      exact hncop (hcop_p.pow_left k)
    have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_q, by omega⟩
    have hk_le : k ≤ Nat.log 2 X + 1 := by
      have h2k : 2 ^ k ≤ X := (Nat.pow_le_pow_left hp.two_le k).trans hnX
      have := Nat.le_log_of_pow_le (by omega) h2k
      omega
    rw [Finset.mem_biUnion]
    refine ⟨p, hp_mem, Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hk_le⟩, rfl⟩⟩
  have hcard : S.card ≤ (Nat.log 2 q + 1) * (Nat.log 2 X + 1) := by
    calc S.card
        ≤ (q.primeFactors.biUnion fun p =>
            (Finset.Icc 1 (Nat.log 2 X + 1)).image (fun k => p ^ k)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ q.primeFactors,
            ((Finset.Icc 1 (Nat.log 2 X + 1)).image (fun k => p ^ k)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ q.primeFactors, (Nat.log 2 X + 1) := by
          refine Finset.sum_le_sum fun p _ => ?_
          calc ((Finset.Icc 1 (Nat.log 2 X + 1)).image (fun k => p ^ k)).card
              ≤ (Finset.Icc 1 (Nat.log 2 X + 1)).card := Finset.card_image_le
            _ = Nat.log 2 X + 1 := by rw [Nat.card_Icc]; omega
      _ = q.primeFactors.card * (Nat.log 2 X + 1) := by simp
      _ ≤ (Nat.log 2 q + 1) * (Nat.log 2 X + 1) :=
          Nat.mul_le_mul_right _ (card_primeFactors_le_log_succ q hq)
  calc (∑ n ∈ S, Λ n)
      ≤ ∑ _n ∈ S, Real.log (X : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnX : n ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
        have h := abs_vonMangoldt_le_log hnX hX
        rwa [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg] at h
    _ = (S.card : ℝ) * Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.log 2 q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by
        have hcardR : (S.card : ℝ) ≤ ((Nat.log 2 q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) := by
          exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcardR (Real.log_nonneg (by exact_mod_cast hX))

/-! ### 3. Chebyshev `ψ(X)` and `ψ(X; q, a)` orthogonality & conductor reduction -/

/-- Chebyshev prime-power counting function `ψ(X) = ∑_{n=1}^X Λ(n)`. -/
noncomputable def psi (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, Λ n

/-- Chebyshev function in an arithmetic progression `ψ(X; q, a) = ∑_{n ≤ X, n ≡ a [MOD q]} Λ(n)`. -/
noncomputable def psiAP (X q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ≡ a [MOD q]), Λ n

private lemma changeLevel_cast_primitiveCharacter {q d : ℕ} (χ : DirichletCharacter ℂ q)
    (h : χ.conductor = d) (hd : d ∣ q) :
    DirichletCharacter.changeLevel hd (h ▸ χ.primitiveCharacter) = χ := by
  subst h
  exact DirichletCharacter.changeLevel_primitiveCharacter χ

private lemma isPrimitive_cast_primitiveCharacter {q d : ℕ} (χ : DirichletCharacter ℂ q)
    (h : χ.conductor = d) :
    (h ▸ χ.primitiveCharacter : DirichletCharacter ℂ d).IsPrimitive := by
  subst h
  exact DirichletCharacter.primitiveCharacter_isPrimitive χ

private lemma sum_cast_primitiveCharacter {X q d : ℕ} (χ : DirichletCharacter ℂ q)
    (h : χ.conductor = d) :
    (∑ n ∈ Finset.Icc 1 X,
      (Λ n : ℂ) * (h ▸ χ.primitiveCharacter : DirichletCharacter ℂ d) (n : ZMod d)) =
    ∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor) := by
  subst h
  rfl

/-- Orthogonality + conductor reduction for a single modulus `q ≥ 1` and coprime residue `a`. -/
theorem abs_psiAP_sub_le_char_sum (X q a : ℕ) (hX : 1 ≤ X) (hq : 1 ≤ q) (ha : Nat.Coprime a q) :
    |psiAP X q a - psi X / (Nat.totient q : ℝ)| ≤
      2 * ((Nat.log 2 q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) +
      ((1 : ℝ) / (Nat.totient q : ℝ)) *
        ∑ d ∈ q.divisors.filter (2 ≤ ·),
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive),
            ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod d)‖ := by
  have : NeZero q := ⟨by omega⟩
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hphi_ne : (Nat.totient q : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
  have ha_unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  -- Step 1: Complex orthogonality identity for psiAP X q a.
  have horth : (psiAP X q a : ℂ) =
      ((1 : ℂ) / (Nat.totient q : ℂ)) *
        ∑ χ : DirichletCharacter ℂ q,
          (χ (a : ZMod q))⁻¹ * ∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q) := by
    unfold psiAP
    push_cast
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_filter]
    have hpt : ∀ n ∈ Finset.Icc 1 X,
        (if n ≡ a [MOD q] then (Λ n : ℂ) else 0) =
        ((1 : ℂ) / (Nat.totient q : ℂ)) *
          ∑ χ : DirichletCharacter ℂ q, (χ (a : ZMod q))⁻¹ * ((Λ n : ℂ) * χ (n : ZMod q)) := by
      intro n _
      have hpull : (∑ χ : DirichletCharacter ℂ q, (χ (a : ZMod q))⁻¹ * ((Λ n : ℂ) * χ (n : ZMod q))) =
          (Λ n : ℂ) * ∑ χ : DirichletCharacter ℂ q, (χ (a : ZMod q))⁻¹ * χ (n : ZMod q) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hpull]
      rcases ha_unit with ⟨ua, hua⟩
      have hsum_val : (∑ χ : DirichletCharacter ℂ q, (χ (a : ZMod q))⁻¹ * χ (n : ZMod q)) =
          if (n : ZMod q) = (a : ZMod q) then (Nat.totient q : ℂ) else 0 := by
        have hcard := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := q)
          (a := (ua : ZMod q)) (b := (n : ZMod q))
        have hinv_zmod : ∀ χ : DirichletCharacter ℂ q,
            (χ (ua : ZMod q))⁻¹ = χ ((ua : ZMod q)⁻¹) := by
          intro χ
          have h1 : χ (ua : ZMod q) * χ ((ua : ZMod q)⁻¹) = 1 := by
            rw [← map_mul, ZMod.mul_inv_of_unit _ (Units.isUnit ua), map_one]
          exact (eq_inv_of_mul_eq_one_right h1).symm
        rw [← hua]
        have hrew_sum : (∑ χ : DirichletCharacter ℂ q, (χ (ua : ZMod q))⁻¹ * χ (n : ZMod q)) =
            ∑ χ : DirichletCharacter ℂ q, χ ((ua : ZMod q)⁻¹) * χ (n : ZMod q) :=
          Finset.sum_congr rfl fun χ _ => by rw [hinv_zmod χ]
        rw [hrew_sum]
        by_cases heq : (n : ZMod q) = (ua : ZMod q)
        · simp only [heq, ↓reduceIte]
          have hu : IsUnit (n : ZMod q) := heq ▸ Units.isUnit ua
          simpa [heq, hu] using hcard
        · simp only [heq, ↓reduceIte]
          have h1 : (ua : ZMod q) ≠ (n : ZMod q) := fun h => heq h.symm
          simpa [h1, Units.isUnit ua] using hcard
      rw [hsum_val]
      have hmod_iff : n ≡ a [MOD q] ↔ (n : ZMod q) = (a : ZMod q) :=
        (ZMod.natCast_eq_natCast_iff n a q).symm
      by_cases hmod : n ≡ a [MOD q]
      · have heq : (n : ZMod q) = (a : ZMod q) := hmod_iff.mp hmod
        simp only [hmod, heq, ↓reduceIte]
        field_simp [hphi_ne]
      · have hne : (n : ZMod q) ≠ (a : ZMod q) := fun h => hmod (hmod_iff.mpr h)
        simp only [hmod, hne, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hpt]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
  -- Step 2: Separate principal character χ = 1 from χ ≠ 1.
  have hsplit1 : (∑ χ : DirichletCharacter ℂ q,
      (χ (a : ZMod q))⁻¹ * ∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q)) =
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n => Nat.Coprime n q), (Λ n : ℂ)) +
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        (χ (a : ZMod q))⁻¹ * ∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q) := by
    have h1 := Finset.add_sum_erase Finset.univ
      (fun χ : DirichletCharacter ℂ q =>
        (χ (a : ZMod q))⁻¹ * ∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q))
      (Finset.mem_univ (1 : DirichletCharacter ℂ q))
    rw [← h1]
    congr 1
    · rw [MulChar.one_apply ha_unit, inv_one, one_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs with hcop
      · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hcop), mul_one]
      · rw [MulChar.map_nonunit _ (fun h => hcop ((ZMod.isUnit_iff_coprime n q).mp h)), mul_zero]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext χ; simp
  -- Step 3: Subtract psi X / φ(q) and bound in ℝ via ℂ norm.
  have hdiff_C : ((psiAP X q a - psi X / (Nat.totient q : ℝ) : ℝ) : ℂ) =
      -((1 : ℂ) / (Nat.totient q : ℂ)) *
        (∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n q), (Λ n : ℂ)) +
      ((1 : ℂ) / (Nat.totient q : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          (χ (a : ZMod q))⁻¹ * ∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q) := by
    push_cast
    rw [horth, hsplit1]
    have hpsi_split : (psi X : ℂ) =
        (∑ n ∈ (Finset.Icc 1 X).filter (fun n => Nat.Coprime n q), (Λ n : ℂ)) +
        (∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n q), (Λ n : ℂ)) := by
      unfold psi; push_cast
      exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X)
        (fun n => Nat.Coprime n q) (fun n => (Λ n : ℂ))).symm
    rw [hpsi_split]
    ring
  have habs_eq : |psiAP X q a - psi X / (Nat.totient q : ℝ)| =
      ‖((psiAP X q a - psi X / (Nat.totient q : ℝ) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs_eq, hdiff_C]
  -- Step 4: Bound non-coprime error and primitive reduction error.
  set E : ℝ := ((Nat.log 2 q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ)
  have hE_nn : 0 ≤ E := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Real.log_nonneg (by exact_mod_cast hX))
  have herr_nc : ‖∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n q), (Λ n : ℂ)‖ ≤ E := by
    have hcast : (∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n q), (Λ n : ℂ)) =
        ((∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n q), Λ n : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)]
    exact sum_vonMangoldt_not_coprime_le X q hX hq
  have hprim_diff : ∀ χ : DirichletCharacter ℂ q,
      ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤
      ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)‖ + E := by
    intro χ
    have hsub : (∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q)) -
        (∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)) =
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n q),
          (Λ n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor)) := by
      rw [← Finset.sum_sub_distrib]
      have h1 : ∀ n ∈ Finset.Icc 1 X,
          (Λ n : ℂ) * χ (n : ZMod q) - (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor) =
          if ¬ Nat.Coprime n q then
            (Λ n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor))
          else 0 := by
        intro n _
        by_cases hcop : Nat.Coprime n q
        · simp [hcop]
          have hcopZ : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
          have heq := DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ hcopZ
          simp only [Int.cast_natCast] at heq
          rw [heq, sub_self]
        · simp [hcop]; ring
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    have hdiff_le : ‖(∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q)) -
        (∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor))‖ ≤ E := by
      rw [hsub]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n q),
          ‖(Λ n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor))‖ ≤ Λ n := by
        intro n hn
        have hncop : ¬ Nat.Coprime n q := (Finset.mem_filter.mp hn).2
        have hχ0 : χ (n : ZMod q) = 0 :=
          MulChar.map_nonunit _ (fun h => hncop ((ZMod.isUnit_iff_coprime n q).mp h))
        rw [hχ0, zero_sub, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hd_pos : 1 ≤ χ.conductor := Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero χ)
        have hle1 := norm_dirichletChar_le_one hd_pos χ.primitiveCharacter (n : ZMod χ.conductor)
        nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
      exact (Finset.sum_le_sum hterm).trans (sum_vonMangoldt_not_coprime_le X q hX hq)
    have htri := norm_add_le
      (∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor))
      ((∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q)) -
        (∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)))
    have heq : (∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)) +
        ((∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q)) -
          (∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor))) =
        ∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q) := by ring
    rw [heq] at htri
    linarith
  -- Step 5: Group non-principal characters χ mod q by their conductor d ∈ q.divisors.filter (2 ≤ ·).
  have hgroup : (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)‖) ≤
      ∑ d ∈ q.divisors.filter (2 ≤ ·),
        ∑ χ₀ ∈ Finset.univ.filter (fun χ₀ : DirichletCharacter ℂ d => χ₀.IsPrimitive),
          ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ₀ (n : ZMod d)‖ := by
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1))
      (t := q.divisors.filter (2 ≤ ·))
      (g := fun χ : DirichletCharacter ℂ q => χ.conductor)
      (f := fun χ : DirichletCharacter ℂ q =>
        ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)‖)
      (fun χ hχ => by
        rw [Finset.mem_filter] at hχ ⊢
        refine ⟨Nat.mem_divisors.mpr ⟨DirichletCharacter.conductor_dvd_level χ, by omega⟩, ?_⟩
        have hne0 : χ.conductor ≠ 0 := DirichletCharacter.conductor_ne_zero χ
        have hne1 : χ.conductor ≠ 1 := fun h1 =>
          hχ.2 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
        omega)
    rw [← hfiber]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    let F : Finset (DirichletCharacter ℂ q) :=
      (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).filter (fun χ => χ.conductor = d)
    let toPrim : DirichletCharacter ℂ q → DirichletCharacter ℂ d := fun χ =>
      if h : χ.conductor = d then h ▸ χ.primitiveCharacter else 1
    have hinj : Set.InjOn toPrim (F : Set (DirichletCharacter ℂ q)) := by
      intro χ₁ hχ₁ χ₂ hχ₂ heq
      have h1 : χ₁.conductor = d := (Finset.mem_filter.mp hχ₁).2
      have h2 : χ₂.conductor = d := (Finset.mem_filter.mp hχ₂).2
      have hto1 : toPrim χ₁ = h1 ▸ χ₁.primitiveCharacter := by simp only [toPrim, h1, ↓reduceDIte]
      have hto2 : toPrim χ₂ = h2 ▸ χ₂.primitiveCharacter := by simp only [toPrim, h2, ↓reduceDIte]
      have hcl := congrArg (DirichletCharacter.changeLevel hd_dvd) (hto1.symm.trans (heq.trans hto2))
      rwa [changeLevel_cast_primitiveCharacter χ₁ h1 hd_dvd,
           changeLevel_cast_primitiveCharacter χ₂ h2 hd_dvd] at hcl
    have hsub : F.image toPrim ⊆
        Finset.univ.filter (fun χ₀ : DirichletCharacter ℂ d => χ₀.IsPrimitive) := by
      intro χ₀ hχ₀
      rcases Finset.mem_image.mp hχ₀ with ⟨χ, hχ, rfl⟩
      have hc : χ.conductor = d := (Finset.mem_filter.mp hχ).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [toPrim, hc, ↓reduceDIte] using isPrimitive_cast_primitiveCharacter χ hc
    have hrew : (∑ χ ∈ F,
        ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)‖) =
        ∑ χ ∈ F, ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * (toPrim χ) (n : ZMod d)‖ := by
      refine Finset.sum_congr rfl fun χ hχ => ?_
      have hc : χ.conductor = d := (Finset.mem_filter.mp hχ).2
      simp only [toPrim, hc, ↓reduceDIte]
      rw [sum_cast_primitiveCharacter χ hc]
    calc (∑ χ ∈ F,
          ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)‖)
        = ∑ χ ∈ F, ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * (toPrim χ) (n : ZMod d)‖ := hrew
      _ = ∑ χ₀ ∈ F.image toPrim, ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ₀ (n : ZMod d)‖ :=
          (Finset.sum_image (f := fun χ₀ : DirichletCharacter ℂ d =>
            ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ₀ (n : ZMod d)‖)
            (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ χ₀ ∈ Finset.univ.filter (fun χ₀ : DirichletCharacter ℂ d => χ₀.IsPrimitive),
            ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ₀ (n : ZMod d)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
  -- Step 6: Combine via triangle inequality.
  have hphi_ge1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hinv_le1 : (1 : ℝ) / (Nat.totient q : ℝ) ≤ 1 := (div_le_one hphi_pos).mpr hphi_ge1
  have hnorm_inv_phi : ‖((1 : ℂ) / (Nat.totient q : ℂ))‖ = (1 : ℝ) / (Nat.totient q : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  have hnorm_chi_inv : ∀ χ : DirichletCharacter ℂ q, ‖(χ (a : ZMod q))⁻¹‖ ≤ 1 := by
    intro χ
    rcases ha_unit with ⟨ua, hua⟩
    have hinv_eq : (χ (a : ZMod q))⁻¹ = χ ((ua⁻¹ : (ZMod q)ˣ) : ZMod q) := by
      rw [← hua]
      have h1 : χ (ua : ZMod q) * χ ((ua⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      exact (eq_inv_of_mul_eq_one_right h1).symm
    rw [hinv_eq]
    exact norm_dirichletChar_le_one hq χ _
  have hcard_ne1 : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ) ≤
      (Nat.totient q : ℝ) := by
    have hle : (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card ≤ Nat.totient q := by
      calc (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card
          ≤ Fintype.card (DirichletCharacter ℂ q) := Finset.card_filter_le _ _
        _ = Nat.totient q := Nat.card_eq_fintype_card.symm.trans
              (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q)
    exact_mod_cast hle
  have ht1 : ‖-((1 : ℂ) / (Nat.totient q : ℂ)) *
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n q), (Λ n : ℂ))‖ ≤ E := by
    rw [norm_mul, norm_neg, hnorm_inv_phi]
    calc ((1 : ℝ) / (Nat.totient q : ℝ)) *
          ‖∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n q), (Λ n : ℂ)‖
        ≤ 1 * E := mul_le_mul hinv_le1 herr_nc (norm_nonneg _) zero_le_one
      _ = E := one_mul E
  have ht2 : ‖((1 : ℂ) / (Nat.totient q : ℂ)) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        (χ (a : ZMod q))⁻¹ * ∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤
      E + ((1 : ℝ) / (Nat.totient q : ℝ)) *
        ∑ d ∈ q.divisors.filter (2 ≤ ·),
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive),
            ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod d)‖ := by
    rw [norm_mul, hnorm_inv_phi]
    have hsum_le : ‖∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          (χ (a : ZMod q))⁻¹ * ∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)‖) +
        ((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ) * E := by
      refine (norm_sum_le _ _).trans ?_
      have hpt : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          ‖(χ (a : ZMod q))⁻¹ * ∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤
          ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)‖ + E := by
        intro χ _
        rw [norm_mul]
        have h1 := mul_le_mul_of_nonneg_right (hnorm_chi_inv χ) (norm_nonneg (∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q)))
        rw [one_mul] at h1
        exact h1.trans (hprim_diff χ)
      calc (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            ‖(χ (a : ZMod q))⁻¹ * ∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q)‖)
          ≤ ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
              (‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)‖ + E) :=
            Finset.sum_le_sum hpt
        _ = (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
              ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)‖) +
            ((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ) * E := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hE_part : ((1 : ℝ) / (Nat.totient q : ℝ)) *
        (((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ) * E) ≤ E := by
      calc ((1 : ℝ) / (Nat.totient q : ℝ)) *
            (((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ) * E)
          ≤ ((1 : ℝ) / (Nat.totient q : ℝ)) * ((Nat.totient q : ℝ) * E) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_ne1 hE_nn) (by positivity)
        _ = E := by field_simp [hphi_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left (hsum_le.trans (add_le_add hgroup le_rfl))
      (show (0 : ℝ) ≤ (1 : ℝ) / (Nat.totient q : ℝ) by positivity)
    rw [mul_add] at hmul
    linarith
  have htri := norm_add_le
    (-((1 : ℂ) / (Nat.totient q : ℂ)) *
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n q), (Λ n : ℂ)))
    (((1 : ℂ) / (Nat.totient q : ℂ)) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        (χ (a : ZMod q))⁻¹ * ∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q))
  have h2E : 2 * E = 2 * ((Nat.log 2 q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by
    dsimp [E]; ring
  linarith

/-! ### 4. Summed discrepancy reduction and split at `Q₁` -/

/-- Summing `abs_psiAP_sub_le_char_sum` over `q ∈ [1, Q]` and grouping by primitive conductor
`d ∈ [2, Q]` using `φ(d) φ(m) ≤ φ(dm)` and `∑_{m ≤ Q} 1/φ(m) ≤ H(Q)^2`. -/
theorem sum_psiAP_discrepancy_le_primitive (X Q : ℕ) (hX : 1 ≤ X) (hQ : 1 ≤ Q)
    (a : ℕ → ℕ) (ha : ∀ q ∈ Finset.Icc 1 Q, Nat.Coprime (a q) q) :
    (∑ q ∈ Finset.Icc 1 Q, |psiAP X q (a q) - psi X / (Nat.totient q : ℝ)|) ≤
      2 * (Q : ℝ) * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) +
      (harmonicSum Q) ^ 2 *
        ∑ d ∈ Finset.Icc 2 Q, ((1 : ℝ) / (Nat.totient d : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive),
            ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod d)‖ := by
  let F : ℕ → ℝ := fun d =>
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive),
      ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod d)‖
  have hF_nn : ∀ d, 0 ≤ F d := fun d => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsum1 : (∑ q ∈ Finset.Icc 1 Q, |psiAP X q (a q) - psi X / (Nat.totient q : ℝ)|) ≤
      (∑ q ∈ Finset.Icc 1 Q,
        2 * ((Nat.log 2 q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ)) +
      (∑ q ∈ Finset.Icc 1 Q, ((1 : ℝ) / (Nat.totient q : ℝ)) *
        ∑ d ∈ q.divisors.filter (2 ≤ ·), F d) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q hq => ?_
    exact abs_psiAP_sub_le_char_sum X q (a q) hX (Finset.mem_Icc.mp hq).1 (ha q hq)
  have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have herr_sum : (∑ q ∈ Finset.Icc 1 Q,
        2 * ((Nat.log 2 q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ)) ≤
      2 * (Q : ℝ) * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by
    calc (∑ q ∈ Finset.Icc 1 Q,
          2 * ((Nat.log 2 q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ))
        ≤ ∑ _q ∈ Finset.Icc 1 Q,
            2 * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hlogq : ((Nat.log 2 q + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 Q + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (Finset.mem_Icc.mp hq).2) 1
          have hfac : 0 ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) :=
            mul_nonneg (Nat.cast_nonneg _) hlog_nn
          nlinarith
      _ = (Q : ℝ) * (2 * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard : Q + 1 - 1 = Q := by omega
          rw [hcard]
      _ = 2 * (Q : ℝ) * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by
          ring
  -- Swap the order of summation over q ∈ [1, Q] and d ∈ [2, Q] with d ∣ q.
  have hswap : (∑ q ∈ Finset.Icc 1 Q, ((1 : ℝ) / (Nat.totient q : ℝ)) *
        ∑ d ∈ q.divisors.filter (2 ≤ ·), F d) =
      ∑ d ∈ Finset.Icc 2 Q,
        (∑ q ∈ (Finset.Icc 1 Q).filter (d ∣ ·), (1 : ℝ) / (Nat.totient q : ℝ)) * F d := by
    have hinner : ∀ q ∈ Finset.Icc 1 Q,
        ((1 : ℝ) / (Nat.totient q : ℝ)) * (∑ d ∈ q.divisors.filter (2 ≤ ·), F d) =
        ∑ d ∈ Finset.Icc 2 Q, if d ∣ q then ((1 : ℝ) / (Nat.totient q : ℝ)) * F d else 0 := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hd2⟩
        exact ⟨⟨hd2, (Nat.le_of_dvd (by omega) hdvd).trans hqQ⟩, hdvd⟩
      · rintro ⟨⟨hd2, _⟩, hdvd⟩
        exact ⟨⟨hdvd, by omega⟩, hd2⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_filter, Finset.sum_mul]
  have hdiv_bound : ∀ d ∈ Finset.Icc 2 Q,
      (∑ q ∈ (Finset.Icc 1 Q).filter (d ∣ ·), (1 : ℝ) / (Nat.totient q : ℝ)) ≤
      (harmonicSum Q) ^ 2 * ((1 : ℝ) / (Nat.totient d : ℝ)) := by
    intro d hd
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
    have hphid_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    let S : Finset ℕ := (Finset.Icc 1 Q).filter (d ∣ ·)
    have hpt : ∀ q ∈ S, (1 : ℝ) / (Nat.totient q : ℝ) ≤
        ((1 : ℝ) / (Nat.totient d : ℝ)) * ((1 : ℝ) / (Nat.totient (q / d) : ℝ)) := by
      intro q hq
      have hq_mem := Finset.mem_filter.mp hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq_mem.1).1
      have hdvd : d ∣ q := hq_mem.2
      have hqm : q = d * (q / d) := (Nat.mul_div_cancel' hdvd).symm
      have hm1 : 1 ≤ q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
      have hphim_pos : (0 : ℝ) < (Nat.totient (q / d) : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hphiq_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hsm : (Nat.totient d : ℝ) * (Nat.totient (q / d) : ℝ) ≤ (Nat.totient q : ℝ) := by
        have hnat := Nat.totient_super_multiplicative d (q / d)
        rw [← hqm] at hnat
        exact_mod_cast hnat
      rw [one_div_mul_one_div, div_le_div_iff₀ hphiq_pos (mul_pos hphid_pos hphim_pos), one_mul, one_mul]
      exact hsm
    have hinj : Set.InjOn (fun q => q / d) (S : Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ heq
      dsimp only at heq
      have h1 : d ∣ q₁ := (Finset.mem_filter.mp hq₁).2
      have h2 : d ∣ q₂ := (Finset.mem_filter.mp hq₂).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    have himg_sub : S.image (fun q => q / d) ⊆ Finset.Icc 1 Q := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
      have hq_mem := Finset.mem_filter.mp hq
      have hq_icc := Finset.mem_Icc.mp hq_mem.1
      exact Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hq_mem.2) (by omega),
         (Nat.div_le_self q d).trans hq_icc.2⟩
    calc (∑ q ∈ S, (1 : ℝ) / (Nat.totient q : ℝ))
        ≤ ∑ q ∈ S, ((1 : ℝ) / (Nat.totient d : ℝ)) * ((1 : ℝ) / (Nat.totient (q / d) : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = ((1 : ℝ) / (Nat.totient d : ℝ)) * ∑ q ∈ S, (1 : ℝ) / (Nat.totient (q / d) : ℝ) := by
          rw [← Finset.mul_sum]
      _ = ((1 : ℝ) / (Nat.totient d : ℝ)) *
            ∑ m ∈ S.image (fun q => q / d), (1 : ℝ) / (Nat.totient m : ℝ) := by
          rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      _ ≤ ((1 : ℝ) / (Nat.totient d : ℝ)) * ∑ m ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.totient m : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)
      _ ≤ ((1 : ℝ) / (Nat.totient d : ℝ)) * (harmonicSum Q) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_totient_le Q) (by positivity)
      _ = (harmonicSum Q) ^ 2 * ((1 : ℝ) / (Nat.totient d : ℝ)) := by ring
  have hmain_sum : (∑ q ∈ Finset.Icc 1 Q, ((1 : ℝ) / (Nat.totient q : ℝ)) *
        ∑ d ∈ q.divisors.filter (2 ≤ ·), F d) ≤
      (harmonicSum Q) ^ 2 * ∑ d ∈ Finset.Icc 2 Q, ((1 : ℝ) / (Nat.totient d : ℝ)) * F d := by
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    calc (∑ q ∈ (Finset.Icc 1 Q).filter (d ∣ ·), (1 : ℝ) / (Nat.totient q : ℝ)) * F d
        ≤ ((harmonicSum Q) ^ 2 * ((1 : ℝ) / (Nat.totient d : ℝ))) * F d :=
          mul_le_mul_of_nonneg_right (hdiv_bound d hd) (hF_nn d)
      _ = (harmonicSum Q) ^ 2 * (((1 : ℝ) / (Nat.totient d : ℝ)) * F d) := by ring
  linarith

/-- Full unconditional reduction of the Bombieri–Vinogradov discrepancy sum to small primitive
conductors `2 ≤ d < Q₁`, combining `sum_psiAP_discrepancy_le_primitive` with
`large_moduli_bombieri_vinogradov_explicit`. -/
theorem bombieri_vinogradov_split_at_Q1
    (X Q₁ Q D₀ U V K : ℕ)
    (hX : 16 ≤ X) (hQ₁ : 2 ≤ Q₁) (hQ₁Q : Q₁ ≤ Q) (hQX : Q ^ 2 ≤ X)
    (hD₀ : 1 ≤ D₀) (hD₀U : D₀ < U) (hV : 1 ≤ V)
    (hUX : U ≤ X) (hVX : V ≤ X) (hUVX : U * V ≤ X) (hUXV : U < X / V) (hK : 1 ≤ K)
    (a : ℕ → ℕ) (ha : ∀ q ∈ Finset.Icc 1 Q, Nat.Coprime (a q) q) :
    (∑ q ∈ Finset.Icc 1 Q, |psiAP X q (a q) - psi X / (Nat.totient q : ℝ)|) ≤
      2 * (Q : ℝ) * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) +
      (harmonicSum Q) ^ 2 *
        (∑ d ∈ Finset.Icc 2 (Q₁ - 1), ((1 : ℝ) / (Nat.totient d : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive),
            ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod d)‖) +
      (harmonicSum Q) ^ 2 *
        ((Q : ℝ) * (V : ℝ) * Real.log (X : ℝ) +
         3 * (D₀ : ℝ) * Real.log (X : ℝ) * (Q : ℝ) ^ 2 +
         3 * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) *
           (40 * Real.log (X : ℝ) * (harmonicSum X) ^ 64 *
             ((K : ℝ) ^ 2 * (Q : ℝ) * Real.sqrt (X : ℝ) +
              (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (D₀ : ℝ) +
              Real.sqrt (((max (U * V) (X / V) : ℕ) : ℝ) * (X : ℝ)) +
              (X : ℝ) / (Q₁ : ℝ) +
              (X : ℝ) / (K : ℝ) +
              (X : ℝ) / Real.sqrt (Real.sqrt (D₀ : ℝ)) +
              Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt (((max (U * V) (X / V) : ℕ) : ℝ) * (X : ℝ)))))) := by
  have h1 := sum_psiAP_discrepancy_le_primitive X Q (by omega) (by omega) a ha
  have hsplit : Finset.Icc 2 Q = Finset.Icc 2 (Q₁ - 1) ∪ Finset.Icc Q₁ Q := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 2 (Q₁ - 1)) (Finset.Icc Q₁ Q) := by
    rw [Finset.disjoint_left]; intro d hd1 hd2
    rw [Finset.mem_Icc] at hd1 hd2; omega
  rw [hsplit, Finset.sum_union hdisj, mul_add] at h1
  have hlarge := large_moduli_bombieri_vinogradov_explicit X Q₁ Q D₀ U V K
    hX hQ₁ hQ₁Q hQX hD₀ hD₀U hV hUX hVX hUVX hUXV hK
  have hmul := mul_le_mul_of_nonneg_left hlarge (sq_nonneg (harmonicSum Q))
  linarith

end TruthMines.UnconditionalPrimeGaps
