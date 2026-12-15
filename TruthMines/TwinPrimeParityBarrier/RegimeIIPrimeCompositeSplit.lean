module

public import TruthMines.TwinPrimeParityBarrier.TypeIBombieriVinogradovDischarge

/-!
# Exact Dual Decomposition of `oddRegimeIIVonMangoldtSum`, Prime-Collar Separation, and Composite Nontrivial Divisor Extraction

This module bridges the dual short-quotient representation of `RegimeIIFriableDualityObstruction`
directly to the actual odd-divisor von-Mangoldt sum `oddRegimeIIVonMangoldtSum` in
`ExactVaughanHyperbolaBridge`, and resolves the $E_0 < z$ prime-modulus factorization obstruction:

1. **Exact Short-Quotient Fubini Swap & Signed Parity Split of `oddRegimeIIVonMangoldtSum`
   (`oddFriableQuotientSlice`, `sum_oddHyperbolaRegimeII_eq_shortQuotient_oddFriableSum`,
   `oddRegimeIIVonMangoldtSum_eq_shortQuotient_oddFriableSum`,
   `oddRegimeIIVonMangoldtSum_eq_pos_sub_neg`,
   `oddRegimeIIPositiveSubsum_eventually_gt_mul_twinSieveScale`)**:
   Swaps `oddRegimeIIVonMangoldtSum z E₀ D N` identically into the `λ(m)`-weighted short-quotient
   sum over `1 ≤ m ≤ (N + 2) / (E₀ + 1)` and `e ∈ oddFriableQuotientSlice z E₀ D N m`, splits it
   into `oddRegimeIIPositiveSubsum - oddRegimeIINegativeSubsum`, and proves unconditionally from
   `Λ(n) / log n ≥ 0` that `oddRegimeIIPositiveSubsum` exceeds `M * twinSieveScale C₂ N` for every
   `M` whenever its `m = 1` odd squarefree `< z`-friable shifted von-Mangoldt slice has Dickman-scale
   lower bound `≥ c_fri * N / log N`.
2. **Exact Prime-Collar vs. Composite Decomposition (`oddPrimeRegimeIISum`,
   `oddCompositeRegimeIISum`, `oddRegimeIIVonMangoldtSum_eq_prime_add_composite`,
   `oddPrimeRegimeIISum_eq_neg_sum_oddPrimesIoo`,
   `oddPrimeRegimeIISum_eq_sieveWeight_oddPrimesIoo`)**:
   Separates prime moduli $e = q \in (E_0, z)$ (whose only divisor $\le E_0$ is $1$) from composite
   odd squarefree $< z$-smooth moduli $e > E_0$, and proves via $\lambda((n + 2)/q) = -\lambda(n + 2)$
   that `oddPrimeRegimeIISum` equals the Möbius-weighted short-modulus Regime-I sum across
   `oddPrimesIoo E₀ z` (where every modulus satisfies $q < z = \lfloor N^{0.27} \rfloor$).
3. **Elimination of the $d = 1$ Divisor Degeneracy on `oddCompositeFriableSlice`
   (`exists_nontrivial_divisor_of_mem_oddCompositeFriableSlice`,
   `exists_nontrivial_divisor_lt_z_of_mem_oddCompositeFriableSlice`)**:
   Proves that **every** composite $e \in \mathrm{oddCompositeFriableSlice}\ z\ E_0\ D\ N\ m$
   (`1 ≤ E₀`) possesses a **strictly nontrivial** odd divisor $d \mid e$ (`1 < d < e`) lying either
   in the short Bombieri–Vinogradov window `1 < d ≤ E₀` (`E₀ / z < d`) or in the prime collar
   `E₀ < d < z` (`Nat.Prime d`).
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators ArithmeticFunction

/-! ### Part 1: Exact Short-Quotient Fubini Swap & Parity Split of `oddRegimeIIVonMangoldtSum` -/

/-- Odd squarefree `< z`-smooth quotient slice `e > E₀` for a fixed short quotient `m ≥ 1` such that
`n = m * e - 2 ∈ Finset.Ioc D N`. -/
noncomputable def oddFriableQuotientSlice (z E₀ D N m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc E₀ ((N + 2) / m)).filter
    (fun e => D + 2 < m * e ∧ m * e ≤ N + 2 ∧
      e % 2 = 1 ∧ Squarefree e ∧ ∀ p : ℕ, Nat.Prime p → p ∣ e → p < z)

open Classical in
/-- **Exact Short-Quotient Fubini Swap of `oddHyperbolaRegimeII`**:
For any weight `w : ℕ → ℝ` on `(D, N]`, summing `w n * oddHyperbolaRegimeII z E₀ (n + 2)` over
`n ∈ Finset.Ioc D N` swaps identically into the `λ(m)`-weighted short-quotient sum over
`1 ≤ m ≤ (N + 2) / (E₀ + 1)` and `e ∈ oddFriableQuotientSlice z E₀ D N m`. -/
theorem sum_oddHyperbolaRegimeII_eq_shortQuotient_oddFriableSum
    (z E₀ D N : ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ Finset.Ioc D N, w n * (oddHyperbolaRegimeII z E₀ (n + 2) : ℝ)) =
      ∑ m ∈ Finset.Icc 1 ((N + 2) / (E₀ + 1)), (liouvilleSign m : ℝ) *
        ∑ e ∈ oddFriableQuotientSlice z E₀ D N m, w (m * e - 2) := by
  let M_hi : ℕ := (N + 2) / (E₀ + 1)
  have hpt : ∀ n ∈ Finset.Ioc D N,
      w n * (oddHyperbolaRegimeII z E₀ (n + 2) : ℝ) =
        ∑ m ∈ Finset.Icc 1 M_hi,
          (if m ∣ (n + 2) ∧ E₀ < (n + 2) / m ∧ ((n + 2) / m) % 2 = 1 ∧
              Squarefree ((n + 2) / m) ∧
              (∀ p : ℕ, Nat.Prime p → p ∣ ((n + 2) / m) → p < z)
            then (liouvilleSign m : ℝ) * w n else 0) := by
    intro n hn
    rcases Finset.mem_Ioc.mp hn with ⟨_, hnN⟩
    unfold oddHyperbolaRegimeII
    simp only [Int.cast_sum]
    rw [Finset.mul_sum]
    have hset :
        (n + 2).divisors.filter
          (fun m => E₀ < (n + 2) / m ∧ ((n + 2) / m) % 2 = 1 ∧ Squarefree ((n + 2) / m) ∧
            ∀ p : ℕ, Nat.Prime p → p ∣ ((n + 2) / m) → p < z) =
        (Finset.Icc 1 M_hi).filter
          (fun m => m ∣ (n + 2) ∧ E₀ < (n + 2) / m ∧ ((n + 2) / m) % 2 = 1 ∧
            Squarefree ((n + 2) / m) ∧
            ∀ p : ℕ, Nat.Prime p → p ∣ ((n + 2) / m) → p < z) := by
      ext m
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hmn, _⟩, hgt, hodd, hsq, hsm⟩
        have hm1 : 1 ≤ m := Nat.pos_of_dvd_of_pos hmn (by omega)
        have hmul_eq : m * ((n + 2) / m) = n + 2 := Nat.mul_div_cancel' hmn
        have hm_le : m ≤ M_hi := by
          dsimp [M_hi]
          rw [Nat.le_div_iff_mul_le (by omega : 0 < E₀ + 1)]
          have h1 : m * (E₀ + 1) ≤ m * ((n + 2) / m) := Nat.mul_le_mul_left m (by omega)
          omega
        exact ⟨⟨hm1, hm_le⟩, hmn, hgt, hodd, hsq, hsm⟩
      · rintro ⟨⟨_, _⟩, hmn, hgt, hodd, hsq, hsm⟩
        exact ⟨⟨hmn, by omega⟩, hgt, hodd, hsq, hsm⟩
    rw [← Finset.sum_filter, ← hset]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  rcases Finset.mem_Icc.mp hm with ⟨hm1, _⟩
  rw [Finset.mul_sum, ← Finset.sum_filter]
  have himg :
      (Finset.Ioc D N).filter
        (fun n => m ∣ (n + 2) ∧ E₀ < (n + 2) / m ∧ ((n + 2) / m) % 2 = 1 ∧
          Squarefree ((n + 2) / m) ∧
          ∀ p : ℕ, Nat.Prime p → p ∣ ((n + 2) / m) → p < z) =
      (oddFriableQuotientSlice z E₀ D N m).image (fun e => m * e - 2) := by
    ext n
    unfold oddFriableQuotientSlice
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hDn, hnN⟩, hmn, hgt, hodd, hsq, hsm⟩
      let e : ℕ := (n + 2) / m
      have hmul : m * e = n + 2 := Nat.mul_div_cancel' hmn
      have he_hi : e ≤ (N + 2) / m := by
        rw [Nat.le_div_iff_mul_le hm1]
        rw [mul_comm]; omega
      exact ⟨e, ⟨⟨hgt, he_hi⟩, by omega, by omega, hodd, hsq, hsm⟩, by omega⟩
    · rintro ⟨e, ⟨⟨hgt, _⟩, hD_lt, hN_le, hodd, hsq, hsm⟩, rfl⟩
      have hsub_add : m * e - 2 + 2 = m * e := by omega
      rw [hsub_add]
      have hdiv_eq : (m * e) / m = e := Nat.mul_div_right e hm1
      rw [hdiv_eq]
      exact ⟨⟨by omega, by omega⟩, ⟨e, rfl⟩, hgt, hodd, hsq, hsm⟩
  have hinj :
      Set.InjOn (fun e => m * e - 2) (oddFriableQuotientSlice z E₀ D N m : Set ℕ) := by
    intro e₁ he₁ e₂ he₂ heq
    unfold oddFriableQuotientSlice at he₁ he₂
    have h₁ : D + 2 < m * e₁ := (Finset.mem_filter.mp he₁).2.1
    have h₂ : D + 2 < m * e₂ := (Finset.mem_filter.mp he₂).2.1
    dsimp at heq
    have hme_eq : m * e₁ = m * e₂ := by omega
    exact mul_left_cancel₀ (by omega : m ≠ 0) hme_eq
  rw [himg, Finset.sum_image hinj]

/-- **Exact Dual Representation of the Actual `oddRegimeIIVonMangoldtSum`**:
Directly connects `ExactVaughanHyperbolaBridge.oddRegimeIIVonMangoldtSum` to the short-quotient
`λ(m)`-weighted sum over `oddFriableQuotientSlice`. -/
theorem oddRegimeIIVonMangoldtSum_eq_shortQuotient_oddFriableSum
    (z E₀ D N : ℕ) :
    oddRegimeIIVonMangoldtSum z E₀ D N =
      ∑ m ∈ Finset.Icc 1 ((N + 2) / (E₀ + 1)), (liouvilleSign m : ℝ) *
        ∑ e ∈ oddFriableQuotientSlice z E₀ D N m,
          ((ArithmeticFunction.vonMangoldt (m * e - 2) : ℝ) /
            Real.log ((m * e - 2 : ℕ) : ℝ)) := by
  unfold oddRegimeIIVonMangoldtSum
  exact sum_oddHyperbolaRegimeII_eq_shortQuotient_oddFriableSum z E₀ D N
    (fun n => (ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ))

/-- Positive (`λ(m) = +1`, even `Ω(m)`) short-quotient sub-sum of the actual
`oddRegimeIIVonMangoldtSum`. -/
noncomputable def oddRegimeIIPositiveSubsum (z E₀ D N : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 ((N + 2) / (E₀ + 1))).filter (fun m => liouvilleSign m = 1),
    ∑ e ∈ oddFriableQuotientSlice z E₀ D N m,
      ((ArithmeticFunction.vonMangoldt (m * e - 2) : ℝ) /
        Real.log ((m * e - 2 : ℕ) : ℝ))

/-- Negative (`λ(m) = -1`, odd `Ω(m)`) short-quotient sub-sum of the actual
`oddRegimeIIVonMangoldtSum`. -/
noncomputable def oddRegimeIINegativeSubsum (z E₀ D N : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 ((N + 2) / (E₀ + 1))).filter (fun m => liouvilleSign m = -1),
    ∑ e ∈ oddFriableQuotientSlice z E₀ D N m,
      ((ArithmeticFunction.vonMangoldt (m * e - 2) : ℝ) /
        Real.log ((m * e - 2 : ℕ) : ℝ))

/-- **Exact Even-vs-Odd-`Ω(m)` Parity Decomposition of `oddRegimeIIVonMangoldtSum`**:
`oddRegimeIIVonMangoldtSum = oddRegimeIIPositiveSubsum - oddRegimeIINegativeSubsum`. -/
theorem oddRegimeIIVonMangoldtSum_eq_pos_sub_neg (z E₀ D N : ℕ) :
    oddRegimeIIVonMangoldtSum z E₀ D N =
      oddRegimeIIPositiveSubsum z E₀ D N - oddRegimeIINegativeSubsum z E₀ D N := by
  classical
  rw [oddRegimeIIVonMangoldtSum_eq_shortQuotient_oddFriableSum]
  let S := Finset.Icc 1 ((N + 2) / (E₀ + 1))
  let F : ℕ → ℝ := fun m =>
    ∑ e ∈ oddFriableQuotientSlice z E₀ D N m,
      ((ArithmeticFunction.vonMangoldt (m * e - 2) : ℝ) /
        Real.log ((m * e - 2 : ℕ) : ℝ))
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun m => liouvilleSign m = 1)
    (fun m => (liouvilleSign m : ℝ) * F m)).symm
  have hpos_eq :
      (∑ m ∈ S.filter (fun m => liouvilleSign m = 1), (liouvilleSign m : ℝ) * F m) =
        oddRegimeIIPositiveSubsum z E₀ D N := by
    unfold oddRegimeIIPositiveSubsum
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.mp hm).2]
    simp [F]
  have hneg_set :
      S.filter (fun m => ¬ (liouvilleSign m = 1)) =
        S.filter (fun m => liouvilleSign m = -1) := by
    ext m
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hm, hne⟩
      rcases mul_self_eq_one_iff.mp (liouvilleSign_sq m) with h1 | hm1
      · exact absurd h1 hne
      · exact ⟨hm, hm1⟩
    · rintro ⟨hm, hm1⟩
      exact ⟨hm, by omega⟩
  have hneg_eq :
      (∑ m ∈ S.filter (fun m => ¬ (liouvilleSign m = 1)), (liouvilleSign m : ℝ) * F m) =
        -oddRegimeIINegativeSubsum z E₀ D N := by
    rw [hneg_set]
    unfold oddRegimeIINegativeSubsum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.mp hm).2]
    dsimp [F]; ring
  change (∑ m ∈ S, (liouvilleSign m : ℝ) * F m) = _
  rw [hsplit, hpos_eq, hneg_eq, sub_eq_add_neg]

/-- Unconditional dominance of `oddRegimeIIPositiveSubsum` over its `m = 1` odd squarefree
`< z`-friable shifted von-Mangoldt slice (`1 ≤ D`, `E₀ + 1 ≤ N + 2`). -/
theorem m1_oddFriableSlice_le_oddRegimeIIPositiveSubsum
    {z E₀ D N : ℕ} (hD : 1 ≤ D) (hEN : E₀ + 1 ≤ N + 2) :
    (∑ e ∈ oddFriableQuotientSlice z E₀ D N 1,
      ((ArithmeticFunction.vonMangoldt (e - 2) : ℝ) / Real.log ((e - 2 : ℕ) : ℝ))) ≤
      oddRegimeIIPositiveSubsum z E₀ D N := by
  unfold oddRegimeIIPositiveSubsum
  have h1_mem :
      (1 : ℕ) ∈ (Finset.Icc 1 ((N + 2) / (E₀ + 1))).filter (fun m => liouvilleSign m = 1) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_rfl, Nat.div_pos hEN (by omega)⟩, ?_⟩
    unfold liouvilleSign bigOmega
    simp
  have hterm_nn :
      ∀ m ∈ (Finset.Icc 1 ((N + 2) / (E₀ + 1))).filter (fun m => liouvilleSign m = 1),
        0 ≤ ∑ e ∈ oddFriableQuotientSlice z E₀ D N m,
          ((ArithmeticFunction.vonMangoldt (m * e - 2) : ℝ) /
            Real.log ((m * e - 2 : ℕ) : ℝ)) := by
    intro m _
    refine Finset.sum_nonneg fun e he => ?_
    classical
    unfold oddFriableQuotientSlice at he
    rcases Finset.mem_filter.mp he with ⟨_, hD_lt, _, _, _, _⟩
    have hgt1 : (1 : ℝ) < ((m * e - 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 < m * e - 2 by omega)
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_pos hgt1).le
  have hle := Finset.single_le_sum hterm_nn h1_mem
  simpa only [one_mul] using hle

/-- **Divergence of `oddRegimeIIPositiveSubsum` Past Arbitrary Multiples of `twinSieveScale`**:
Connects `RegimeIIFriableDualityObstruction`'s divergence theorem directly to the actual
odd-divisor von-Mangoldt sum (`Λ(n) / log n ≥ 0` discharged unconditionally): under a Dickman-scale
`m = 1` lower bound `≥ c_fri * (N / log N)` (`c_fri > 0`), `oddRegimeIIPositiveSubsum` exceeds
`M * twinSieveScale C₂ N` eventually for every `M : ℝ`. -/
theorem oddRegimeIIPositiveSubsum_eventually_gt_mul_twinSieveScale
    {C₂ c_fri : ℝ} (hC₂ : 0 < C₂) (hcf : 0 < c_fri)
    (z E₀ D : ℕ → ℕ)
    (hD_ev : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ D N)
    (hEN : ∀ᶠ N : ℕ in Filter.atTop, E₀ N + 1 ≤ N + 2)
    (hdickman : ∀ᶠ N : ℕ in Filter.atTop,
      c_fri * ((N : ℝ) / Real.log (N : ℝ)) ≤
        ∑ e ∈ oddFriableQuotientSlice (z N) (E₀ N) (D N) N 1,
          ((ArithmeticFunction.vonMangoldt (e - 2) : ℝ) / Real.log ((e - 2 : ℕ) : ℝ)))
    (M : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      M * twinSieveScale C₂ N <
        oddRegimeIIPositiveSubsum (z N) (E₀ N) (D N) N := by
  have hlog_top : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 3, hD_ev, hEN, hdickman,
    hlog_top.eventually_gt_atTop (max 1 ((2 * C₂ * max M 0) / c_fri + 1))]
    with N hN3 hD1 hEN_N hdick_N hlog_big
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hlog_big)
  have hcf_log : 2 * C₂ * max M 0 < c_fri * Real.log (N : ℝ) := by
    have hgt : (2 * C₂ * max M 0) / c_fri < Real.log (N : ℝ) :=
      lt_trans (by linarith [le_max_right (1 : ℝ) ((2 * C₂ * max M 0) / c_fri + 1)]) hlog_big
    have := (div_lt_iff₀ hcf).mp hgt
    linarith
  have hscale_lt : M * twinSieveScale C₂ N < c_fri * ((N : ℝ) / Real.log (N : ℝ)) := by
    unfold twinSieveScale
    have hW_pos : 0 < 2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by positivity
    calc
      M * (2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2)
          ≤ max M 0 * (2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right (le_max_left M 0) hW_pos.le
      _ = (2 * C₂ * max M 0) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring
      _ < (c_fri * Real.log (N : ℝ)) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
            mul_lt_mul_of_pos_right hcf_log (by positivity)
      _ = c_fri * ((N : ℝ) / Real.log (N : ℝ)) := by
            have hne : Real.log (N : ℝ) ≠ 0 := ne_of_gt hlog_pos
            field_simp [hne]
  exact hscale_lt.trans_le
    (hdick_N.trans (m1_oddFriableSlice_le_oddRegimeIIPositiveSubsum hD1 hEN_N))

/-! ### Part 2: Exact Prime-Collar vs. Composite Decomposition of `oddRegimeIIVonMangoldtSum` -/

/-- Odd prime moduli `q` in the open Regime-II prime collar `E₀ < q < z`. -/
def oddPrimesIoo (E₀ z : ℕ) : Finset ℕ :=
  (Finset.Ioo E₀ z).filter (fun q => Nat.Prime q ∧ q % 2 = 1)

/-- Prime-modulus slice `e = q ∈ oddFriableQuotientSlice` (`Nat.Prime q`). -/
noncomputable def oddPrimeFriableSlice (z E₀ D N m : ℕ) : Finset ℕ :=
  (oddFriableQuotientSlice z E₀ D N m).filter Nat.Prime

/-- Composite-modulus slice `e ∈ oddFriableQuotientSlice` (`¬ Nat.Prime e`). -/
noncomputable def oddCompositeFriableSlice (z E₀ D N m : ℕ) : Finset ℕ :=
  (oddFriableQuotientSlice z E₀ D N m).filter (fun e => ¬ Nat.Prime e)

/-- Prime-collar contribution `E₀ < q < z` inside `oddRegimeIIVonMangoldtSum`. -/
noncomputable def oddPrimeRegimeIISum (z E₀ D N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ((N + 2) / (E₀ + 1)), (liouvilleSign m : ℝ) *
    ∑ e ∈ oddPrimeFriableSlice z E₀ D N m,
      ((ArithmeticFunction.vonMangoldt (m * e - 2) : ℝ) /
        Real.log ((m * e - 2 : ℕ) : ℝ))

/-- Composite-modulus contribution (`¬ Nat.Prime e`, `ω(e) ≥ 2`) inside
`oddRegimeIIVonMangoldtSum`. -/
noncomputable def oddCompositeRegimeIISum (z E₀ D N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ((N + 2) / (E₀ + 1)), (liouvilleSign m : ℝ) *
    ∑ e ∈ oddCompositeFriableSlice z E₀ D N m,
      ((ArithmeticFunction.vonMangoldt (m * e - 2) : ℝ) /
        Real.log ((m * e - 2 : ℕ) : ℝ))

/-- **Exact Prime-Collar + Composite Split of `oddRegimeIIVonMangoldtSum`**:
`oddRegimeIIVonMangoldtSum = oddPrimeRegimeIISum + oddCompositeRegimeIISum`. -/
theorem oddRegimeIIVonMangoldtSum_eq_prime_add_composite (z E₀ D N : ℕ) :
    oddRegimeIIVonMangoldtSum z E₀ D N =
      oddPrimeRegimeIISum z E₀ D N + oddCompositeRegimeIISum z E₀ D N := by
  rw [oddRegimeIIVonMangoldtSum_eq_shortQuotient_oddFriableSum]
  unfold oddPrimeRegimeIISum oddCompositeRegimeIISum oddPrimeFriableSlice oddCompositeFriableSlice
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mul_add, Finset.sum_filter_add_sum_filter_not]

/-- **Exact Shifted-Liouville Progression Identity for `oddPrimeRegimeIISum`**:
Because `λ(m * q) = -λ(m)` for every prime `q`, the Regime-II prime-collar sum over `E₀ < q < z`
equals `-∑_{q ∈ oddPrimesIoo E₀ z} ∑_{n ∈ (D, N], q ∣ n + 2} (Λ(n) / log n) * λ(n + 2)`, where
every modulus `q < z` lies strictly below the roughness cutoff `z`. -/
theorem oddPrimeRegimeIISum_eq_neg_sum_oddPrimesIoo (z E₀ D N : ℕ) :
    oddPrimeRegimeIISum z E₀ D N =
      -∑ q ∈ oddPrimesIoo E₀ z,
        ∑ n ∈ (Finset.Ioc D N).filter (fun n => q ∣ (n + 2)),
          ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)) *
            (liouvilleSign (n + 2) : ℝ) := by
  classical
  let M_hi : ℕ := (N + 2) / (E₀ + 1)
  unfold oddPrimeRegimeIISum
  have hslice_eq : ∀ m ∈ Finset.Icc 1 M_hi,
      oddPrimeFriableSlice z E₀ D N m =
        (oddPrimesIoo E₀ z).filter (fun q => D + 2 < m * q ∧ m * q ≤ N + 2) := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, _⟩
    ext q
    unfold oddPrimeFriableSlice oddFriableQuotientSlice oddPrimesIoo
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioo]
    constructor
    · rintro ⟨⟨⟨hEq, _⟩, hDlt, hNle, hodd, _, hsm⟩, hpr⟩
      exact ⟨⟨⟨hEq, hsm q hpr dvd_rfl⟩, hpr, hodd⟩, hDlt, hNle⟩
    · rintro ⟨⟨⟨hEq, hqz⟩, hpr, hodd⟩, hDlt, hNle⟩
      have hq_le : q ≤ (N + 2) / m := by
        rw [Nat.le_div_iff_mul_le hm1, mul_comm]
        exact hNle
      have hsm : ∀ p : ℕ, Nat.Prime p → p ∣ q → p < z := by
        intro p hp hpq
        rcases (Nat.dvd_prime hpr).mp hpq with rfl | rfl
        · exact absurd rfl hp.ne_one
        · exact hqz
      exact ⟨⟨⟨hEq, hq_le⟩, hDlt, hNle, hodd, hpr.squarefree, hsm⟩, hpr⟩
  have hstep1 :
      (∑ m ∈ Finset.Icc 1 M_hi, (liouvilleSign m : ℝ) *
        ∑ e ∈ oddPrimeFriableSlice z E₀ D N m,
          ((ArithmeticFunction.vonMangoldt (m * e - 2) : ℝ) /
            Real.log ((m * e - 2 : ℕ) : ℝ))) =
      ∑ q ∈ oddPrimesIoo E₀ z,
        ∑ m ∈ (Finset.Icc 1 M_hi).filter (fun m => D + 2 < m * q ∧ m * q ≤ N + 2),
          (liouvilleSign m : ℝ) *
            ((ArithmeticFunction.vonMangoldt (m * q - 2) : ℝ) /
              Real.log ((m * q - 2 : ℕ) : ℝ)) := by
    calc
      (∑ m ∈ Finset.Icc 1 M_hi, (liouvilleSign m : ℝ) *
        ∑ e ∈ oddPrimeFriableSlice z E₀ D N m,
          ((ArithmeticFunction.vonMangoldt (m * e - 2) : ℝ) /
            Real.log ((m * e - 2 : ℕ) : ℝ)))
          = ∑ m ∈ Finset.Icc 1 M_hi,
              ∑ q ∈ oddPrimesIoo E₀ z,
                if D + 2 < m * q ∧ m * q ≤ N + 2 then
                  (liouvilleSign m : ℝ) *
                    ((ArithmeticFunction.vonMangoldt (m * q - 2) : ℝ) /
                      Real.log ((m * q - 2 : ℕ) : ℝ))
                else 0 := by
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [hslice_eq m hm, Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
      _ = ∑ q ∈ oddPrimesIoo E₀ z,
            ∑ m ∈ Finset.Icc 1 M_hi,
              if D + 2 < m * q ∧ m * q ≤ N + 2 then
                (liouvilleSign m : ℝ) *
                  ((ArithmeticFunction.vonMangoldt (m * q - 2) : ℝ) /
                    Real.log ((m * q - 2 : ℕ) : ℝ))
              else 0 := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun q _ => (Finset.sum_filter _ _).symm
  rw [hstep1, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q hq_mem => ?_
  unfold oddPrimesIoo at hq_mem
  rcases Finset.mem_filter.mp hq_mem with ⟨hIoo, hpr, _⟩
  rcases Finset.mem_Ioo.mp hIoo with ⟨hEq, _⟩
  let S_m := (Finset.Icc 1 M_hi).filter (fun m => D + 2 < m * q ∧ m * q ≤ N + 2)
  have himg : S_m.image (fun m => m * q - 2) =
      (Finset.Ioc D N).filter (fun n => q ∣ (n + 2)) := by
    ext n
    simp only [S_m, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨m, ⟨_, hDlt, hNle⟩, rfl⟩
      have hsub : m * q - 2 + 2 = m * q := by omega
      rw [hsub]
      exact ⟨⟨by omega, by omega⟩, ⟨m, mul_comm m q⟩⟩
    · rintro ⟨⟨hDn, hnN⟩, ⟨m, hnq⟩⟩
      have hmq : m * q = n + 2 := by rw [mul_comm, ← hnq]
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, zero_mul] at hmq
        omega
      have hm_hi : m ≤ M_hi := by
        dsimp [M_hi]
        rw [Nat.le_div_iff_mul_le (by omega : 0 < E₀ + 1)]
        have : m * (E₀ + 1) ≤ m * q := Nat.mul_le_mul_left m (by omega)
        omega
      exact ⟨m, ⟨⟨hm1, hm_hi⟩, by omega, by omega⟩, by omega⟩
  have hinj : Set.InjOn (fun m => m * q - 2) (S_m : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 : D + 2 < m₁ * q := (Finset.mem_filter.mp hm₁).2.1
    have h2 : D + 2 < m₂ * q := (Finset.mem_filter.mp hm₂).2.1
    dsimp at heq
    have hmul_eq : m₁ * q = m₂ * q := by omega
    exact mul_right_cancel₀ hpr.ne_zero hmul_eq
  rw [← himg, Finset.sum_image hinj, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  rcases Finset.mem_filter.mp hm with ⟨hmIcc, hDlt, _⟩
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmIcc).1
  have hsub : m * q - 2 + 2 = q * m := by
    rw [Nat.sub_add_cancel (by omega : 2 ≤ m * q), mul_comm]
  have hliouv : liouvilleSign (q * m) = -liouvilleSign m :=
    liouvilleSign_prime_mul hpr (by omega)
  rw [hsub, hliouv]
  push_cast
  ring

/-- **Exact Möbius-Sieve Representation of `oddPrimeRegimeIISum`**:
`oddPrimeRegimeIISum` coincides identically with the Regime-I `oddSieveWeight` sum across
`oddPrimesIoo E₀ z` (`μ(q) = -1`). -/
theorem oddPrimeRegimeIISum_eq_sieveWeight_oddPrimesIoo (z E₀ D N : ℕ) :
    oddPrimeRegimeIISum z E₀ D N =
      ∑ n ∈ Finset.Ioc D N,
        ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)) *
          oddSieveWeight (oddPrimesIoo E₀ z)
            (fun q => (ArithmeticFunction.moebius q : ℝ)) (n + 2) *
          (liouvilleSign (n + 2) : ℝ) := by
  classical
  rw [oddPrimeRegimeIISum_eq_neg_sum_oddPrimesIoo]
  have hpt : ∀ q ∈ oddPrimesIoo E₀ z,
      -(∑ n ∈ (Finset.Ioc D N).filter (fun n => q ∣ (n + 2)),
          ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)) *
            (liouvilleSign (n + 2) : ℝ)) =
        ∑ n ∈ Finset.Ioc D N,
          ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)) *
            (if q ∣ (n + 2) then (ArithmeticFunction.moebius q : ℝ) else 0) *
            (liouvilleSign (n + 2) : ℝ) := by
    intro q hq
    unfold oddPrimesIoo at hq
    have hpr : Nat.Prime q := (Finset.mem_filter.mp hq).2.1
    have hmu : (ArithmeticFunction.moebius q : ℝ) = -1 := by
      rw [ArithmeticFunction.moebius_apply_prime hpr]; norm_num
    rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp [hmu]
  rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold oddSieveWeight
  simp_rw [Finset.mul_sum, Finset.sum_mul]

/-! ### Part 3: Elimination of the `d = 1` Divisor Degeneracy on `oddCompositeFriableSlice` -/

private lemma exists_nontrivial_bvWindow_divisor_of_le_E₀_smooth
    {z E₀ : ℕ} (hE₀ : 1 ≤ E₀) :
    ∀ k : ℕ, E₀ < k →
      (∀ p : ℕ, Nat.Prime p → p ∣ k → p ≤ E₀ ∧ p < z) →
      ∃ d : ℕ, d ∣ k ∧ 1 < d ∧ E₀ / z < d ∧ d ≤ E₀ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hgt hsm
    have hk2 : 2 ≤ k := by omega
    let p : ℕ := k.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hpk : p ∣ k := Nat.minFac_dvd k
    rcases hsm p hp hpk with ⟨hp_leE, hp_ltz⟩
    let k' : ℕ := k / p
    have hmul : p * k' = k := Nat.mul_div_cancel' hpk
    have hk'_dvd : k' ∣ k := ⟨p, by rw [mul_comm]; exact hmul.symm⟩
    have hk'_lt : k' < k := Nat.div_lt_self (by omega) hp.one_lt
    have hk'_gt1 : 1 < k' := by
      by_contra hle1
      have hk'_le1 : k' ≤ 1 := by omega
      have : p * k' ≤ p * 1 := Nat.mul_le_mul_left p hk'_le1
      omega
    by_cases hk'_leE : k' ≤ E₀
    · refine ⟨k', hk'_dvd, hk'_gt1, ?_, hk'_leE⟩
      have hkz : E₀ < k' * z := by
        have hpk_lt : p * k' < z * k' :=
          Nat.mul_lt_mul_of_pos_right hp_ltz (by omega)
        rw [hmul, mul_comm z k'] at hpk_lt
        exact lt_trans hgt hpk_lt
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hkz)
    · have hk'_gtE : E₀ < k' := by omega
      rcases ih k' hk'_lt hk'_gtE (fun q hq hqk' => hsm q hq (dvd_trans hqk' hk'_dvd)) with
        ⟨d, hdk', hd1, hdz, hdE⟩
      exact ⟨d, dvd_trans hdk' hk'_dvd, hd1, hdz, hdE⟩

/-- **Nontrivial Odd Divisor Extraction on `oddCompositeFriableSlice` (Zero `d = 1` Degeneracy)**:
For `1 ≤ E₀`, **every** composite modulus `e ∈ oddCompositeFriableSlice z E₀ D N m` possesses a
**strictly nontrivial** odd divisor `d ∣ e` (`1 < d < e`, `d % 2 = 1`) satisfying either
`E₀ / z < d ∧ d ≤ E₀` (in the short BV window, strictly above `1`) or
`Nat.Prime d ∧ E₀ < d ∧ d < z` (a prime divisor in the collar `(E₀, z)`). -/
theorem exists_nontrivial_divisor_of_mem_oddCompositeFriableSlice
    {z E₀ D N m e : ℕ} (hE₀ : 1 ≤ E₀)
    (he : e ∈ oddCompositeFriableSlice z E₀ D N m) :
    ∃ d : ℕ, d ∣ e ∧ 1 < d ∧ d < e ∧ d % 2 = 1 ∧
      ((E₀ / z < d ∧ d ≤ E₀) ∨ (Nat.Prime d ∧ E₀ < d ∧ d < z)) := by
  classical
  unfold oddCompositeFriableSlice oddFriableQuotientSlice at he
  rcases Finset.mem_filter.mp he with ⟨he_fri, hnot_pr⟩
  rcases Finset.mem_filter.mp he_fri with ⟨hIoc, _, _, he_odd, _, hsm⟩
  have hgt : E₀ < e := (Finset.mem_Ioc.mp hIoc).1
  by_cases hex : ∃ q : ℕ, Nat.Prime q ∧ q ∣ e ∧ E₀ < q
  · rcases hex with ⟨q, hq_pr, hqe, hEq⟩
    have hq_ne_e : q ≠ e := fun h => hnot_pr (h ▸ hq_pr)
    have hq_le_e : q ≤ e := Nat.le_of_dvd (by omega) hqe
    have hq_odd : q % 2 = 1 := by
      rcases hqe with ⟨c, hc⟩
      by_contra h0
      have hq0 : q % 2 = 0 := by omega
      have : e % 2 = 0 := by rw [hc, Nat.mul_mod, hq0]; simp
      omega
    exact ⟨q, hqe, hq_pr.one_lt, lt_of_le_of_ne hq_le_e hq_ne_e, hq_odd,
      Or.inr ⟨hq_pr, hEq, hsm q hq_pr hqe⟩⟩
  · push Not at hex
    rcases exists_nontrivial_bvWindow_divisor_of_le_E₀_smooth hE₀ e hgt
      (fun p hp hpe => ⟨hex p hp hpe, hsm p hp hpe⟩) with
      ⟨d, hde, hd1, hdz, hdE⟩
    have hd_odd : d % 2 = 1 := by
      rcases hde with ⟨c, hc⟩
      by_contra h0
      have hd0 : d % 2 = 0 := by omega
      have : e % 2 = 0 := by rw [hc, Nat.mul_mod, hd0]; simp
      omega
    exact ⟨d, hde, hd1, lt_of_le_of_lt hdE hgt, hd_odd, Or.inl ⟨hdz, hdE⟩⟩

/-- Whenever `1 ≤ E₀ < z`, every `e ∈ oddCompositeFriableSlice z E₀ D N m` possesses a strictly
nontrivial odd divisor `d ∣ e` satisfying `1 < d ∧ d < e ∧ E₀ / z < d ∧ d < z`. -/
theorem exists_nontrivial_divisor_lt_z_of_mem_oddCompositeFriableSlice
    {z E₀ D N m e : ℕ} (hE₀ : 1 ≤ E₀) (hEz : E₀ < z)
    (he : e ∈ oddCompositeFriableSlice z E₀ D N m) :
    ∃ d : ℕ, d ∣ e ∧ 1 < d ∧ d < e ∧ d % 2 = 1 ∧ E₀ / z < d ∧ d < z := by
  rcases exists_nontrivial_divisor_of_mem_oddCompositeFriableSlice hE₀ he with
    ⟨d, hde, hd1, hde_lt, hd_odd, hcase⟩
  have hdiv_zero : E₀ / z = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hEz)
  rcases hcase with ⟨hdz, hdE⟩ | ⟨_, hEd, hdz⟩
  · exact ⟨d, hde, hd1, hde_lt, hd_odd, hdz, lt_of_le_of_lt hdE hEz⟩
  · refine ⟨d, hde, hd1, hde_lt, hd_odd, ?_, hdz⟩
    omega

end TruthMines.TwinPrimeParityBarrier
