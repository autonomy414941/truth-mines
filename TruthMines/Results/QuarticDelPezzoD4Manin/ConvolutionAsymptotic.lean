module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TruthMines.Results.QuarticDelPezzoD4Manin.AdicEulerProduct

/-!
# Sequential Log-Moment Convolution Summation and Real-Cusp Fubini Asymptotic

This module completes Sections 3 and 4 of the proof of `manin_peyre_error` (`O_d(B (log B)²)`) for
the complete non-split `D₄` quartic del Pezzo family `S_d ⊂ ℙ⁴_ℚ` (`¬ IsSquare d`):

1. **Section 3 (`sum_afA_approx`)**:
   Proves the quantitative Dirichlet hyperbola asymptotic for `oneConvChiVal d = 1 * χ_{D_K}`,
   derives `O_d(1)` uniform asymptotic evaluations for the `r = 0, 1, 2` logarithmic harmonic sums
   `∑_{m=1}^M (1 * χ_{D_K})(m) (log m)^r / m = L(1, χ_{D_K}) (log M)^{r+1} / (r + 1) + O_d(1)`,
   and executes the `5`-step sequential convolution summation along
   `afF6` (`w₁⁴`), `afF2` (`y₂²`), `afG1 d` (`g² y₁²`), `afG2 d` (`v₂³`), and `afH d` (`σ = 19/20`),
   yielding
   `∑_{n ≤ X} n · torsorCoeff d n = (1 / 288) L(1, χ_{D_K})² eulerProductAdic d · X (log X)³ + O_d(X (1 + log X)²)`
   uniformly for all `X ≥ 1`.
2. **Section 4 (`manin_peyre_error_impl`)**:
   Interchanges the finite sub-torsor sum over `1 ≤ n ≤ ⌊B⌋₊` with Lebesgue integration over
   `{t ∈ ℝ² : archHeightDenom d t ≤ B}` via finite-volume indicator integration, completes the
   exterior cusp integral using `setIntegral_inv_archHeightDenom_gt_le` (`O_d(B^{-1/8})`) and
   log-moment integrability `integrable_inv_archHeightDenom_mul_log_pow`, and combines with
   `card_torsorPoints_approx_sum_torsorCoeff` and `card_conicPoints_le`.
-/

@[expose] public section

open Filter MeasureTheory Set Finset Real ArithmeticFunction
open scoped Topology ENNReal Classical ArithmeticFunction.Moebius ArithmeticFunction.omega

noncomputable section

namespace QuarticDelPezzoD4Manin

/-! ### Section 3A: Floor Identities, Integer Roots, and Quadratic Log-Moment Sums -/

lemma nat_floor_div_natCast {X : ℝ} (hX : 0 ≤ X) (m : ℕ) :
    Nat.floor (X / (m : ℝ)) = Nat.floor X / m := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  rw [Nat.floor_eq_iff (div_nonneg hX hm_r.le)]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hm_r]
    calc ((Nat.floor X / m : ℕ) : ℝ) * (m : ℝ)
        = (((Nat.floor X / m) * m : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (Nat.floor X : ℝ) := by exact_mod_cast Nat.div_mul_le_self (Nat.floor X) m
      _ ≤ X := Nat.floor_le hX
  · rw [div_lt_iff₀ hm_r]
    have hnat : Nat.floor X + 1 ≤ (Nat.floor X / m + 1) * m := by
      have hdiv := (Nat.div_add_mod (Nat.floor X) m).symm
      have hmod : Nat.floor X % m < m := Nat.mod_lt (Nat.floor X) hm_pos
      nlinarith
    calc X < (Nat.floor X : ℝ) + 1 := Nat.lt_floor_add_one X
      _ = ((Nat.floor X + 1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (((Nat.floor X / m + 1) * m : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = (((Nat.floor X / m : ℕ) : ℝ) + 1) * (m : ℝ) := by push_cast; ring

lemma sum_Icc_mul_apply_nat (U V : ArithmeticFunction ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (U * V) n =
      ∑ m ∈ Finset.Icc 1 N, U m * (∑ k ∈ Finset.Icc 1 (N / m), V k) := by
  simp_rw [ArithmeticFunction.mul_apply, Finset.mul_sum]
  rw [← Finset.sum_sigma (Finset.Icc 1 N) (fun n => n.divisorsAntidiagonal)
    (fun nab => U nab.2.1 * V nab.2.2)]
  rw [← Finset.sum_sigma (Finset.Icc 1 N) (fun m => Finset.Icc 1 (N / m))
    (fun mk => U mk.1 * V mk.2)]
  refine Finset.sum_bij (fun (nab : Σ _ : ℕ, ℕ × ℕ) _ => ⟨nab.2.1, nab.2.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n, ⟨m, k⟩⟩ h
    rcases Finset.mem_sigma.mp h with ⟨hn, hmk⟩
    dsimp only at hn hmk ⊢
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
    have hprod : m * k = n := (Nat.mem_divisorsAntidiagonal.mp hmk).1
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hprod; omega
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hprod; omega
    have hmN : m ≤ N := le_trans (Nat.le_mul_of_pos_right m hk_pos) (hprod ▸ hnN)
    have hk_div : k ≤ N / m := (Nat.le_div_iff_mul_le hm_pos).mpr (by rw [mul_comm]; exact hprod ▸ hnN)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hmN⟩, Finset.mem_Icc.mpr ⟨hk_pos, hk_div⟩⟩
  · rintro ⟨n₁, ⟨m₁, k₁⟩⟩ h₁ ⟨n₂, ⟨m₂, k₂⟩⟩ h₂ heq
    have hp₁ : m₁ * k₁ = n₁ := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp h₁).2).1
    have hp₂ : m₂ * k₂ = n₂ := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp h₂).2).1
    have hm_eq : m₁ = m₂ := congr_arg Sigma.fst heq
    subst hm_eq
    have hk_eq : k₁ = k₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    subst hk_eq
    have hn_eq : n₁ = n₂ := hp₁.symm.trans hp₂
    subst hn_eq; rfl
  · rintro ⟨m, k⟩ h
    rcases Finset.mem_sigma.mp h with ⟨hm, hk⟩
    dsimp only at hm hk ⊢
    rcases Finset.mem_Icc.mp hm with ⟨hm1, _⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk_div⟩
    have hmk_le : m * k ≤ N := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm1).mp hk_div
    have hmk_pos : 1 ≤ m * k := Nat.mul_pos hm1 hk1
    refine ⟨⟨m * k, (m, k)⟩, ?_, rfl⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hmk_pos, hmk_le⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_zero_of_lt hmk_pos⟩⟩
  · rintro ⟨n, ⟨m, k⟩⟩ _; rfl

lemma sum_Icc_mul_apply (U V : ArithmeticFunction ℝ) {X : ℝ} (hX : 0 ≤ X) :
    ∑ n ∈ Finset.Icc 1 (Nat.floor X), (U * V) n =
      ∑ m ∈ Finset.Icc 1 (Nat.floor X),
        U m * (∑ k ∈ Finset.Icc 1 (Nat.floor (X / (m : ℝ))), V k) := by
  rw [sum_Icc_mul_apply_nat U V (Nat.floor X)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [nat_floor_div_natCast hX m]

/-- Exact integer `e`-th root `⌊M^{1/e}⌋` for `e ≥ 1` and `M : ℕ`. -/
def natRoot (e M : ℕ) : ℕ :=
  if he0 : e = 0 then 0
  else
    ((Finset.range (M + 1)).filter fun r : ℕ => r ^ e ≤ M).max'
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ M),
        by rw [zero_pow he0]; exact Nat.zero_le M⟩⟩

lemma natRoot_pow_le_and_lt_succ {e : ℕ} (he : 1 ≤ e) (M : ℕ) :
    (natRoot e M) ^ e ≤ M ∧ M < (natRoot e M + 1) ^ e := by
  have he0 : e ≠ 0 := by omega
  unfold natRoot
  simp only [he0, ↓reduceDIte]
  set S := (Finset.range (M + 1)).filter fun r : ℕ => r ^ e ≤ M
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ M),
    by rw [zero_pow he0]; exact Nat.zero_le M⟩⟩
  set R := S.max' hne
  have hR_mem : R ∈ S := Finset.max'_mem S hne
  refine ⟨(Finset.mem_filter.mp hR_mem).2, ?_⟩
  by_contra hnot
  have hle : (R + 1) ^ e ≤ M := Nat.le_of_not_lt hnot
  have hself : R + 1 ≤ (R + 1) ^ e := Nat.le_self_pow he0 (R + 1)
  have hmem1 : R + 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
  have hmax : R + 1 ≤ R := Finset.le_max' S (R + 1) hmem1
  omega

lemma one_le_natRoot {e M : ℕ} (he : 1 ≤ e) (hM : 1 ≤ M) :
    1 ≤ natRoot e M := by
  have he0 : e ≠ 0 := by omega
  unfold natRoot
  simp only [he0, ↓reduceDIte]
  refine Finset.le_max' _ 1 ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hM⟩

lemma natRoot_floor_bounds {e : ℕ} (he : 1 ≤ e) {X : ℝ} (hX : 1 ≤ X) :
    1 ≤ natRoot e (Nat.floor X) ∧
    ((natRoot e (Nat.floor X) : ℝ) ^ e ≤ X) ∧
    (X < ((natRoot e (Nat.floor X) : ℝ) + 1) ^ e) ∧
    (X ^ (1 / (e : ℝ)) - 1 < (natRoot e (Nat.floor X) : ℝ)) ∧
    ((natRoot e (Nat.floor X) : ℝ) ≤ X ^ (1 / (e : ℝ))) ∧
    (0 ≤ Real.log X - (e : ℝ) * Real.log (natRoot e (Nat.floor X) : ℝ)) ∧
    (Real.log X - (e : ℝ) * Real.log (natRoot e (Nat.floor X) : ℝ) ≤ (e : ℝ)) := by
  set M : ℕ := Nat.floor X
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hX)
  set R : ℕ := natRoot e M
  have hR1 : 1 ≤ R := one_le_natRoot he hM1
  rcases natRoot_pow_le_and_lt_succ he M with ⟨hpow_le, hlt_succ⟩
  have hX_nn : 0 ≤ X := le_trans zero_le_one hX
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have he_ne : (e : ℝ) ≠ 0 := he_pos.ne'
  have hRe_le_X : (R : ℝ) ^ e ≤ X :=
    le_trans (by exact_mod_cast hpow_le : (R : ℝ) ^ e ≤ (M : ℝ)) (Nat.floor_le hX_nn)
  have hX_lt_succ : X < ((R : ℝ) + 1) ^ e := by
    calc X < (M : ℝ) + 1 := Nat.lt_floor_add_one X
      _ = ((M + 1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (((R + 1) ^ e : ℕ) : ℝ) := by exact_mod_cast hlt_succ
      _ = ((R : ℝ) + 1) ^ e := by push_cast; ring
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hR_le_rpow : (R : ℝ) ≤ X ^ (1 / (e : ℝ)) := by
    calc (R : ℝ) = ((R : ℝ) ^ (e : ℝ)) ^ (1 / (e : ℝ)) := by
          rw [← Real.rpow_mul hR_pos.le, mul_one_div_cancel he_ne, Real.rpow_one]
      _ = ((R : ℝ) ^ e) ^ (1 / (e : ℝ)) := by rw [Real.rpow_natCast]
      _ ≤ X ^ (1 / (e : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg hR_pos.le e) hRe_le_X (by positivity)
  have hrpow_lt_R1 : X ^ (1 / (e : ℝ)) < (R : ℝ) + 1 := by
    calc X ^ (1 / (e : ℝ))
        < (((R : ℝ) + 1) ^ e) ^ (1 / (e : ℝ)) :=
          Real.rpow_lt_rpow hX_nn hX_lt_succ (by positivity)
      _ = (((R : ℝ) + 1) ^ (e : ℝ)) ^ (1 / (e : ℝ)) := by rw [Real.rpow_natCast]
      _ = (R : ℝ) + 1 := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel he_ne, Real.rpow_one]
  have hlog_ge : 0 ≤ Real.log X - (e : ℝ) * Real.log (R : ℝ) := by
    have h1 : Real.log ((R : ℝ) ^ e) ≤ Real.log X :=
      Real.log_le_log (pow_pos hR_pos e) hRe_le_X
    rw [Real.log_pow] at h1
    linarith
  have hlog_le : Real.log X - (e : ℝ) * Real.log (R : ℝ) ≤ (e : ℝ) := by
    have hR1_le_2R : (R : ℝ) + 1 ≤ 2 * (R : ℝ) := by
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
      linarith
    have hX_le_2Re : X ≤ (2 * (R : ℝ)) ^ e :=
      le_trans hX_lt_succ.le (pow_le_pow_left₀ (by positivity) hR1_le_2R e)
    have h1 : Real.log X ≤ Real.log ((2 * (R : ℝ)) ^ e) :=
      Real.log_le_log hX_pos hX_le_2Re
    rw [Real.log_pow, Real.log_mul (by norm_num) hR_pos.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  exact ⟨hR1, hRe_le_X, hX_lt_succ, by linarith, hR_le_rpow, hlog_ge, hlog_le⟩

lemma sum_Icc_powPush_apply {e : ℕ} (he : 1 ≤ e) (φ : ArithmeticFunction ℝ) (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, powPush e φ n =
      ∑ r ∈ Finset.Icc 1 (natRoot e M), φ r := by
  set R : ℕ := natRoot e M
  rcases natRoot_pow_le_and_lt_succ he M with ⟨hpow_le, hlt_succ⟩
  let g : ℕ → ℕ := fun r => r ^ e
  have hg_inj : Set.InjOn g (Finset.Icc 1 R : Set ℕ) := by
    intro r₁ _ r₂ _ heq
    exact (Nat.pow_left_inj (by omega : e ≠ 0)).mp heq
  have hg_sub : (Finset.Icc 1 R).image g ⊆ Finset.Icc 1 M := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨r, hr, rfl⟩
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrR⟩
    exact Finset.mem_Icc.mpr ⟨one_le_pow₀ hr1, le_trans (Nat.pow_le_pow_left hrR e) hpow_le⟩
  have hrestr :
      ∑ n ∈ Finset.Icc 1 M, powPush e φ n =
        ∑ n ∈ (Finset.Icc 1 R).image g, powPush e φ n := by
    rw [← Finset.sum_subset hg_sub]
    intro n hn hnot
    refine powPush_apply_of_not_pow φ ?_
    rintro ⟨r, hr1, rfl⟩
    apply hnot
    refine Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr1, ?_⟩, rfl⟩
    by_contra hgt
    have hge : R + 1 ≤ r := by omega
    have hpow_ge : (R + 1) ^ e ≤ r ^ e := Nat.pow_le_pow_left hge e
    have hle_M : r ^ e ≤ M := (Finset.mem_Icc.mp hn).2
    dsimp [R] at hpow_ge
    omega
  rw [hrestr, Finset.sum_image hg_inj]
  refine Finset.sum_congr rfl fun r hr => ?_
  dsimp [g]
  exact powPush_apply_pow he φ (Finset.mem_Icc.mp hr).1

lemma oneConvChiVal_nonneg {d : ℤ} (hd : ¬ IsSquare d) (m : ℕ) :
    0 ≤ oneConvChiVal d m := by
  by_cases hm0 : m = 0
  · subst hm0; simp [oneConvChiVal]
  have hmul : IsMultiplicative (afMulId 0 * afMulChiId d 0) :=
    (isMultiplicative_afMulId 0).mul (isMultiplicative_afMulChiId hd 0)
  have happly : oneConvChiVal d m = (afMulId 0 * afMulChiId d 0) m := by
    have h := afMulId_mul_afMulChiId_apply d 0 m
    simpa using h.symm
  rw [happly]
  have hfac : ∏ p ∈ m.factorization.support, p ^ (m.factorization p) = m :=
    Nat.prod_factorization_pow_eq_self hm0
  rw [← hfac]
  have hprimes : ∀ p ∈ m.factorization.support, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸ hp)
  have hprod_mul : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      0 ≤ (afMulId 0 * afMulChiId d 0) (∏ p ∈ S, p ^ (m.factorization p)) := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      intro _
      simp [hmul.map_one]
    | cons p₀ S' hp₀_not ih =>
      intro hS
      have hp₀ : p₀.Prime := hS p₀ (Finset.mem_cons_self p₀ S')
      have hS' : ∀ q ∈ S', q.Prime := fun q hq => hS q (Finset.mem_cons_of_mem hq)
      have hcop : Nat.Coprime (p₀ ^ (m.factorization p₀)) (∏ q ∈ S', q ^ (m.factorization q)) :=
        Nat.Coprime.prod_right fun q hq =>
          (((Nat.coprime_primes hp₀ (hS' q hq)).mpr fun heq => hp₀_not (heq ▸ hq)).pow_left _).pow_right _
      rw [Finset.prod_cons, hmul.map_mul_of_coprime hcop]
      refine mul_nonneg ?_ (ih hS')
      set k : ℕ := m.factorization p₀
      have hval : (afMulId 0 * afMulChiId d 0) (p₀ ^ k) =
          ∑ j ∈ Finset.range (k + 1), (quadChar d p₀ : ℝ) ^ j := by
        rw [afMulId_mul_afMulChiId_apply d 0 (p₀ ^ k), pow_zero, one_mul]
        unfold oneConvChiVal
        simp only [pow_ne_zero k hp₀.ne_zero, ↓reduceIte]
        rw [Nat.sum_divisors_prime_pow hp₀]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hq_pow : ∀ t : ℕ, quadChar d (p₀ ^ t) = (quadChar d p₀) ^ t := by
          intro t
          induction t with
          | zero => simp [quadChar_one hd]
          | succ t iht => rw [pow_succ, pow_succ, quadChar_mul hd, iht]
        exact_mod_cast hq_pow j
      rw [hval]
      set q : ℝ := (quadChar d p₀ : ℝ)
      have hq_abs : |q| ≤ 1 := abs_quadChar_le_one d p₀
      have hq_le1 : q ≤ 1 := (abs_le.mp hq_abs).2
      rcases eq_or_lt_of_le hq_le1 with hq_eq1 | hq_lt1
      · rw [hq_eq1]
        exact Finset.sum_nonneg fun _ _ => by norm_num
      · have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
        have hgeom : (1 - q) * ∑ j ∈ Finset.range (k + 1), q ^ j = 1 - q ^ (k + 1) := by
          induction k with
          | zero => simp
          | succ k ihk => rw [Finset.sum_range_succ, mul_add, ihk]; ring
        have hqk1_le1 : q ^ (k + 1) ≤ 1 := by
          have habs_pow : |q ^ (k + 1)| ≤ 1 := by
            rw [abs_pow]; exact pow_le_one₀ (abs_nonneg q) hq_abs
          exact (abs_le.mp habs_pow).2
        have hprod_nn : 0 ≤ (1 - q) * ∑ j ∈ Finset.range (k + 1), q ^ j := by
          rw [hgeom]; linarith
        exact nonneg_of_mul_nonneg_right hprod_nn h1mq_pos
  exact hprod_mul m.factorization.support hprimes

/-- Quantitative Dirichlet hyperbola asymptotic for `oneConvChiVal d = 1 * χ_{D_K}`:
`|(∑_{m=1}^M (1 * χ_{D_K})(m)) - L(1, χ_{D_K}) M| ≤ 12 |D_K| (√M + 1)`. -/
theorem abs_sum_oneConvChiVal_sub_le {d : ℤ} (hd : ¬ IsSquare d) (M : ℕ) :
    |(∑ m ∈ Finset.Icc 1 M, oneConvChiVal d m) - dirichletLOne d * (M : ℝ)| ≤
      (12 * (fundamentalDisc d).natAbs : ℝ) * (Real.sqrt (M : ℝ) + 1) := by
  set Q : ℕ := (fundamentalDisc d).natAbs
  have hQ3 : 3 ≤ Q := three_le_fundamentalDisc_natAbs hd
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
  by_cases hM0 : M = 0
  · subst hM0; simp
  set K : ℕ := Nat.sqrt M
  have hK1 : 1 ≤ K := Nat.le_sqrt.mpr (by omega : 1 * 1 ≤ M)
  have hK_sq_le : K * K ≤ M := Nat.sqrt_le M
  have hM_lt_K1 : M < (K + 1) * (K + 1) := Nat.lt_succ_sqrt M
  have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt (M : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast (by rwa [sq])
  set Pairs := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun ab : ℕ × ℕ => ab.1 * ab.2 ≤ M
  have hdouble : ∑ m ∈ Finset.Icc 1 M, oneConvChiVal d m =
      ∑ ab ∈ Pairs, (quadChar d ab.2 : ℝ) := by
    have hrewrite : ∑ m ∈ Finset.Icc 1 M, oneConvChiVal d m =
        ∑ m ∈ Finset.Icc 1 M, ∑ b ∈ m.divisors, (quadChar d b : ℝ) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_ne : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
      simp [oneConvChiVal, hm_ne]
    rw [hrewrite, ← Finset.sum_sigma (Finset.Icc 1 M) (fun m => m.divisors)
      (fun mb => (quadChar d mb.2 : ℝ))]
    refine Finset.sum_bij (fun (mb : Σ _ : ℕ, ℕ) _ => (mb.1 / mb.2, mb.2)) ?_ ?_ ?_ ?_
    · rintro ⟨m, b⟩ hmb
      rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hmb
      dsimp only at hmb ⊢
      rcases hmb with ⟨⟨hm1, hmM⟩, ⟨hbm, _⟩⟩
      obtain ⟨a, rfl⟩ := hbm
      have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hm1; omega
      have ha_eq : b * a / b = a := Nat.mul_div_cancel_left a hb_pos
      have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm1; omega
      have ha_le : a ≤ M := le_trans (Nat.le_mul_of_pos_left a hb_pos) hmM
      have hb_le : b ≤ M := le_trans (Nat.le_mul_of_pos_right b ha_pos) hmM
      rw [ha_eq]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩,
          Finset.mem_Icc.mpr ⟨hb_pos, hb_le⟩⟩, by rw [mul_comm]; exact hmM⟩
    · rintro ⟨m₁, b₁⟩ h₁ ⟨m₂, b₂⟩ h₂ heq
      rw [Finset.mem_sigma, Nat.mem_divisors] at h₁ h₂
      dsimp only at h₁ h₂ heq
      rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨hq_eq, hb_eq⟩
      subst hb_eq
      have hm_eq : m₁ = m₂ := by
        rw [← Nat.div_mul_cancel h₁.2.1, ← Nat.div_mul_cancel h₂.2.1, hq_eq]
      subst hm_eq; rfl
    · rintro ⟨a, b⟩ hab
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hab
      rcases hab with ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hab_le⟩
      have hab_pos : 1 ≤ a * b := Nat.mul_pos ha1 hb1
      refine ⟨⟨a * b, b⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨hab_pos, hab_le⟩, ⟨dvd_mul_left b a, Nat.ne_zero_of_lt hab_pos⟩⟩
      · dsimp; rw [Nat.mul_div_cancel a (by omega : 0 < b)]
    · rintro ⟨m, b⟩ _; rfl
  set P1 := Pairs.filter fun ab => ab.2 ≤ K
  set P2 := Pairs.filter fun ab => ¬ ab.2 ≤ K
  have hsplit : ∑ ab ∈ Pairs, (quadChar d ab.2 : ℝ) =
      (∑ ab ∈ P1, (quadChar d ab.2 : ℝ)) + ∑ ab ∈ P2, (quadChar d ab.2 : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not Pairs (fun ab => ab.2 ≤ K) _).symm
  have hP1_eval : ∑ ab ∈ P1, (quadChar d ab.2 : ℝ) =
      ∑ b ∈ Finset.Icc 1 K, (quadChar d b : ℝ) * ((M / b : ℕ) : ℝ) := by
    have hP1_eq : P1 = (Finset.Icc 1 K).biUnion fun b =>
        (Finset.Icc 1 (M / b)).image fun a => (a, b) := by
      ext ⟨a, b⟩
      simp only [P1, Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hab_le⟩, hbK⟩
        refine ⟨b, ⟨hb1, hbK⟩, a, ⟨ha1, (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr hab_le⟩, rfl⟩
      · rintro ⟨b', ⟨hb1, hbK⟩, a', ⟨ha1, ha_div⟩, heq⟩
        rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨rfl, rfl⟩
        have hab_le : a' * b' ≤ M := (Nat.le_div_iff_mul_le (by omega : 0 < b')).mp ha_div
        have haM : a' ≤ M := le_trans (Nat.le_mul_of_pos_right a' (by omega)) hab_le
        have hbM : b' ≤ M := le_trans hbK (le_trans (Nat.le_mul_self K) hK_sq_le)
        exact ⟨⟨⟨⟨ha1, haM⟩, ⟨hb1, hbM⟩⟩, hab_le⟩, hbK⟩
    rw [hP1_eq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_image (fun a₁ _ a₂ _ h => (Prod.mk.injEq _ _ _ _ |>.mp h).1)]
      simp [mul_comm]
    · intro b₁ _ b₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro ab h₁ h₂
      rcases Finset.mem_image.mp h₁ with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨a₂, _, heq⟩
      exact hne (Prod.mk.injEq _ _ _ _ |>.mp heq).2.symm
  have hP2_eval : ∑ ab ∈ P2, (quadChar d ab.2 : ℝ) =
      ∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc (K + 1) (M / a), (quadChar d b : ℝ) := by
    have hP2_eq : P2 = (Finset.Icc 1 K).biUnion fun a =>
        (Finset.Icc (K + 1) (M / a)).image fun b => (a, b) := by
      ext ⟨a, b⟩
      simp only [P2, Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨⟨ha1, _⟩, ⟨_, _⟩⟩, hab_le⟩, hnot_bK⟩
        have hb_ge : K + 1 ≤ b := by omega
        have haK : a ≤ K := by
          by_contra hnot_aK
          have hprod_ge : (K + 1) * (K + 1) ≤ a * b := Nat.mul_le_mul (by omega) hb_ge
          omega
        refine ⟨a, ⟨ha1, haK⟩, b, ⟨hb_ge, ?_⟩, rfl⟩
        rw [Nat.le_div_iff_mul_le (by omega : 0 < a), mul_comm]
        exact hab_le
      · rintro ⟨a', ⟨ha1, haK⟩, b', ⟨hb_ge, hb_div⟩, heq⟩
        rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨rfl, rfl⟩
        have hab_le : a' * b' ≤ M := by
          rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega : 0 < a')).mp hb_div
        have haM : a' ≤ M := le_trans haK (le_trans (Nat.le_mul_self K) hK_sq_le)
        have hbM : b' ≤ M := le_trans (Nat.le_mul_of_pos_left b' (by omega)) hab_le
        exact ⟨⟨⟨⟨ha1, haM⟩, ⟨by omega, hbM⟩⟩, hab_le⟩, by omega⟩
    rw [hP2_eq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_image (fun b₁ _ b₂ _ h => (Prod.mk.injEq _ _ _ _ |>.mp h).2)]
    · intro a₁ _ a₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro ab h₁ h₂
      rcases Finset.mem_image.mp h₁ with ⟨b₁, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨b₂, _, heq⟩
      exact hne (Prod.mk.injEq _ _ _ _ |>.mp heq).1.symm
  have hP2_bound : |∑ ab ∈ P2, (quadChar d ab.2 : ℝ)| ≤ (2 * Q : ℝ) * (K : ℝ) := by
    rw [hP2_eval]
    have hinner_le : ∀ a ∈ Finset.Icc 1 K,
        |∑ b ∈ Finset.Icc (K + 1) (M / a), (quadChar d b : ℝ)| ≤ (2 * Q : ℝ) := by
      intro a _
      by_cases hle : K ≤ M / a
      · have hsplit_icc : Finset.Icc 1 (M / a) =
            Finset.Icc 1 K ∪ Finset.Icc (K + 1) (M / a) := by
          ext b; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj_icc : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) (M / a)) := by
          rw [Finset.disjoint_left]
          intro b h₁ h₂; simp only [Finset.mem_Icc] at h₁ h₂; omega
        have hdiff : ∑ b ∈ Finset.Icc (K + 1) (M / a), (quadChar d b : ℝ) =
            sumQuadChar d (M / a) - sumQuadChar d K := by
          unfold sumQuadChar
          rw [hsplit_icc, Finset.sum_union hdisj_icc]; ring
        rw [hdiff]
        calc |sumQuadChar d (M / a) - sumQuadChar d K|
            ≤ |sumQuadChar d (M / a)| + |sumQuadChar d K| := abs_sub _ _
          _ ≤ (Q : ℝ) + (Q : ℝ) :=
              add_le_add (abs_sumQuadChar_le hd (M / a)) (abs_sumQuadChar_le hd K)
          _ = (2 * Q : ℝ) := by ring
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, abs_zero]
        positivity
    calc |∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc (K + 1) (M / a), (quadChar d b : ℝ)|
        ≤ ∑ a ∈ Finset.Icc 1 K, |∑ b ∈ Finset.Icc (K + 1) (M / a), (quadChar d b : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ Finset.Icc 1 K, (2 * Q : ℝ) := Finset.sum_le_sum hinner_le
      _ = (2 * Q : ℝ) * (K : ℝ) := by simp [mul_comm]
  have hP1_bound : |(∑ ab ∈ P1, (quadChar d ab.2 : ℝ)) - dirichletLOne d * (M : ℝ)| ≤
      (9 * Q : ℝ) * ((K : ℝ) + 1) := by
    rw [hP1_eval]
    have hdiv_decomp : ∀ b ∈ Finset.Icc 1 K,
        (quadChar d b : ℝ) * ((M / b : ℕ) : ℝ) =
          (M : ℝ) * ((quadChar d b : ℝ) / (b : ℝ)) -
            (quadChar d b : ℝ) * (((M % b : ℕ) : ℝ) / (b : ℝ)) := by
      intro b hb
      have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
      have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast hb_pos.ne'
      have hM_eq : (M : ℝ) = (b : ℝ) * ((M / b : ℕ) : ℝ) + ((M % b : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod M b).symm
      field_simp [hb_ne]
      linarith [congr_arg (fun z => (quadChar d b : ℝ) * z) hM_eq]
    rw [Finset.sum_congr rfl hdiv_decomp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hrem_le :
        |∑ b ∈ Finset.Icc 1 K, (quadChar d b : ℝ) * (((M % b : ℕ) : ℝ) / (b : ℝ))| ≤ (K : ℝ) := by
      calc |∑ b ∈ Finset.Icc 1 K, (quadChar d b : ℝ) * (((M % b : ℕ) : ℝ) / (b : ℝ))|
          ≤ ∑ b ∈ Finset.Icc 1 K, |(quadChar d b : ℝ) * (((M % b : ℕ) : ℝ) / (b : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b ∈ Finset.Icc 1 K, (1 : ℝ) := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
            have hdiv_nn : 0 ≤ ((M % b : ℕ) : ℝ) / (b : ℝ) := by positivity
            have hmod_le : (((M % b : ℕ) : ℝ) / (b : ℝ)) ≤ 1 :=
              (div_le_one (by exact_mod_cast hb_pos)).mpr
                (by exact_mod_cast (Nat.mod_lt M hb_pos).le)
            rw [abs_mul, abs_of_nonneg hdiv_nn]
            calc |(quadChar d b : ℝ)| * (((M % b : ℕ) : ℝ) / (b : ℝ))
                ≤ 1 * 1 := mul_le_mul (abs_quadChar_le_one d b) hmod_le hdiv_nn zero_le_one
              _ = 1 := one_mul 1
        _ = (K : ℝ) := by simp
    have hmain_le :
        |(M : ℝ) * (∑ b ∈ Finset.Icc 1 K, (quadChar d b : ℝ) / (b : ℝ)) -
          dirichletLOne d * (M : ℝ)| ≤ (8 * Q : ℝ) * (K : ℝ) := by
      have hrew :
          (M : ℝ) * (∑ b ∈ Finset.Icc 1 K, (quadChar d b : ℝ) / (b : ℝ)) -
            dirichletLOne d * (M : ℝ) =
          (M : ℝ) * ((∑ b ∈ Finset.Icc 1 K, (quadChar d b : ℝ) / (b : ℝ)) - dirichletLOne d) := by
        ring
      rw [hrew, abs_mul, abs_of_nonneg (Nat.cast_nonneg M)]
      have hM_le_4K2 : (M : ℝ) ≤ 4 * (K : ℝ) ^ 2 := by
        have h1 : (M : ℝ) ≤ ((K : ℝ) + 1) * ((K : ℝ) + 1) := by exact_mod_cast hM_lt_K1.le
        have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
        nlinarith
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      calc (M : ℝ) * |(∑ b ∈ Finset.Icc 1 K, (quadChar d b : ℝ) / (b : ℝ)) - dirichletLOne d|
          ≤ (4 * (K : ℝ) ^ 2) * ((2 * Q : ℝ) / (K : ℝ)) :=
            mul_le_mul hM_le_4K2 ((dirichletLOne_pos_and_tail_bound hd).2 hK1)
              (abs_nonneg _) (by positivity)
        _ = (8 * Q : ℝ) * (K : ℝ) := by field_simp [hK_pos.ne']; ring
    have hsub_tri :
        |((M : ℝ) * (∑ b ∈ Finset.Icc 1 K, (quadChar d b : ℝ) / (b : ℝ)) -
          ∑ b ∈ Finset.Icc 1 K, (quadChar d b : ℝ) * (((M % b : ℕ) : ℝ) / (b : ℝ))) -
          dirichletLOne d * (M : ℝ)| ≤
        |(M : ℝ) * (∑ b ∈ Finset.Icc 1 K, (quadChar d b : ℝ) / (b : ℝ)) -
          dirichletLOne d * (M : ℝ)| +
          |∑ b ∈ Finset.Icc 1 K, (quadChar d b : ℝ) * (((M % b : ℕ) : ℝ) / (b : ℝ))| := by
      have hrew :
          ((M : ℝ) * (∑ b ∈ Finset.Icc 1 K, (quadChar d b : ℝ) / (b : ℝ)) -
            ∑ b ∈ Finset.Icc 1 K, (quadChar d b : ℝ) * (((M % b : ℕ) : ℝ) / (b : ℝ))) -
            dirichletLOne d * (M : ℝ) =
          ((M : ℝ) * (∑ b ∈ Finset.Icc 1 K, (quadChar d b : ℝ) / (b : ℝ)) -
            dirichletLOne d * (M : ℝ)) -
            ∑ b ∈ Finset.Icc 1 K, (quadChar d b : ℝ) * (((M % b : ℕ) : ℝ) / (b : ℝ)) := by ring
      rw [hrew]; exact abs_sub _ _
    calc |((M : ℝ) * (∑ b ∈ Finset.Icc 1 K, (quadChar d b : ℝ) / (b : ℝ)) -
            ∑ b ∈ Finset.Icc 1 K, (quadChar d b : ℝ) * (((M % b : ℕ) : ℝ) / (b : ℝ))) -
            dirichletLOne d * (M : ℝ)|
        ≤ (8 * Q : ℝ) * (K : ℝ) + (K : ℝ) := le_trans hsub_tri (add_le_add hmain_le hrem_le)
      _ ≤ (9 * Q : ℝ) * ((K : ℝ) + 1) := by nlinarith
  rw [hdouble, hsplit]
  have htri :
      |((∑ ab ∈ P1, (quadChar d ab.2 : ℝ)) + ∑ ab ∈ P2, (quadChar d ab.2 : ℝ)) -
        dirichletLOne d * (M : ℝ)| ≤
      |(∑ ab ∈ P1, (quadChar d ab.2 : ℝ)) - dirichletLOne d * (M : ℝ)| +
        |∑ ab ∈ P2, (quadChar d ab.2 : ℝ)| := by
    have hrew :
        ((∑ ab ∈ P1, (quadChar d ab.2 : ℝ)) + ∑ ab ∈ P2, (quadChar d ab.2 : ℝ)) -
          dirichletLOne d * (M : ℝ) =
        ((∑ ab ∈ P1, (quadChar d ab.2 : ℝ)) - dirichletLOne d * (M : ℝ)) +
          ∑ ab ∈ P2, (quadChar d ab.2 : ℝ) := by ring
    rw [hrew]; exact abs_add_le _ _
  calc |((∑ ab ∈ P1, (quadChar d ab.2 : ℝ)) + ∑ ab ∈ P2, (quadChar d ab.2 : ℝ)) -
          dirichletLOne d * (M : ℝ)|
      ≤ (9 * Q : ℝ) * ((K : ℝ) + 1) + (2 * Q : ℝ) * (K : ℝ) :=
        le_trans htri (add_le_add hP1_bound hP2_bound)
    _ ≤ (12 * Q : ℝ) * (Real.sqrt (M : ℝ) + 1) := by nlinarith [hK_le_sqrt, hQ_ge1]

/-- Elementary bound `|(∑_{m=1}^M 1 / m) - log M| ≤ 2` for all `M ≥ 1`. -/
lemma abs_sum_inv_Icc_sub_log_le {M : ℕ} (hM : 1 ≤ M) :
    |(∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ)) - Real.log (M : ℝ)| ≤ 2 := by
  have hlog_step : ∀ m : ℕ, 1 ≤ m →
      1 / ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) ∧
        Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    refine ⟨?_, ?_⟩
    · have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h1
      have h2 : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by
        field_simp [hm1_pos.ne']; ring
      linarith
    · have h1 := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at h1
      have h2 : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
        field_simp [hm_pos.ne']; ring
      linarith
  have htel_log : ∑ m ∈ Finset.Icc 1 M, (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) =
      Real.log ((M : ℝ) + 1) := by
    have hgen : ∀ N : ℕ, 1 ≤ N →
        ∑ m ∈ Finset.Icc 1 N, (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) =
          Real.log ((N : ℝ) + 1) := by
      intro N hN
      induction N with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
        · simp
        · have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), ih hk_pos]
          push_cast; ring
    exact hgen M hM
  have htel_inv : ∑ m ∈ Finset.Icc 1 M, (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) =
      1 - 1 / ((M : ℝ) + 1) := by
    have hgen : ∀ N : ℕ, 1 ≤ N →
        ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) =
          1 - 1 / ((N : ℝ) + 1) := by
      intro N hN
      induction N with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
        · norm_num
        · have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), ih hk_pos]
          push_cast; ring
    exact hgen M hM
  have hdiff_nn :
      0 ≤ ∑ m ∈ Finset.Icc 1 M, (1 / (m : ℝ) - (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ))) :=
    Finset.sum_nonneg fun m hm => sub_nonneg.mpr (hlog_step m (Finset.mem_Icc.mp hm).1).2
  have hdiff_le1 :
      ∑ m ∈ Finset.Icc 1 M, (1 / (m : ℝ) - (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ))) ≤ 1 := by
    have hinv_nn : 0 ≤ 1 / ((M : ℝ) + 1) := by positivity
    calc ∑ m ∈ Finset.Icc 1 M, (1 / (m : ℝ) - (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)))
        ≤ ∑ m ∈ Finset.Icc 1 M, (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) :=
          Finset.sum_le_sum fun m hm =>
            sub_le_sub_left (hlog_step m (Finset.mem_Icc.mp hm).1).1 _
      _ = 1 - 1 / ((M : ℝ) + 1) := htel_inv
      _ ≤ 1 := by linarith
  have hsum_sub :
      (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ)) - Real.log ((M : ℝ) + 1) =
        ∑ m ∈ Finset.Icc 1 M, (1 / (m : ℝ) - (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ))) := by
    rw [Finset.sum_sub_distrib, htel_log]
  have htail : 0 ≤ Real.log ((M : ℝ) + 1) - Real.log (M : ℝ) ∧
      Real.log ((M : ℝ) + 1) - Real.log (M : ℝ) ≤ 1 := by
    rcases hlog_step M hM with ⟨h1, h2⟩
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    exact ⟨le_trans (by positivity) h1, le_trans h2 (div_le_one_of_le₀ hM_ge1 (by positivity))⟩
  rw [abs_le]
  constructor <;> linarith

private def logDivPow (r : ℕ) (x : ℝ) : ℝ :=
  (Real.log x) ^ r / x

private def logAntideriv (r : ℕ) (x : ℝ) : ℝ :=
  (Real.log x) ^ (r + 1) / ((r : ℝ) + 1)

private lemma log_le_eight_mul_rpow_one_eighth {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 8 * x ^ ((1 : ℝ) / 8) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 8))
  rw [Real.log_rpow hx_pos] at h1
  have hr_nn : 0 ≤ x ^ ((1 : ℝ) / 8) := Real.rpow_nonneg hx_pos.le _
  linarith

private lemma log_sq_add_one_le_rpow_one_fourth {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 + 1 ≤ 65 * x ^ ((1 : ℝ) / 4) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : (Real.log x) ^ 2 ≤ (8 * x ^ ((1 : ℝ) / 8)) ^ 2 :=
    pow_le_pow_left₀ hlog_nn (log_le_eight_mul_rpow_one_eighth hx) 2
  have hsq : (8 * x ^ ((1 : ℝ) / 8)) ^ 2 = 64 * x ^ ((1 : ℝ) / 4) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 8)) 2, ← Real.rpow_mul hx_pos.le]
    norm_num
  have h1_le_rpow : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := Real.one_le_rpow hx (by norm_num)
  linarith

private lemma hasDerivAt_logAntideriv (r : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logAntideriv r) (logDivPow r x) x := by
  unfold logAntideriv logDivPow
  have hd := (((Real.hasDerivAt_log hx.ne').pow (r + 1)).div_const ((r : ℝ) + 1))
  refine hd.congr_deriv ?_
  have hr_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp [hr_ne, hx.ne']

private lemma mvt_logDivPow_and_logAntideriv {r : ℕ} (hr : r ≤ 2) {m : ℕ} (hm : 1 ≤ m) :
    |logDivPow r (m : ℝ)| ≤ 65 * (m : ℝ) ^ (-(3 : ℝ) / 4) ∧
    |logAntideriv r ((m : ℝ) + 1) - logAntideriv r (m : ℝ)| ≤
      195 * (m : ℝ) ^ (-(3 : ℝ) / 4) ∧
    |logDivPow r ((m : ℝ) + 1) - logDivPow r (m : ℝ)| ≤
      585 * (m : ℝ) ^ (-(7 : ℝ) / 4) ∧
    |logDivPow r (m : ℝ) - (logAntideriv r ((m : ℝ) + 1) - logAntideriv r (m : ℝ))| ≤
      585 * (m : ℝ) ^ (-(7 : ℝ) / 4) := by
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm_ge1
  have hlog_m_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1
  have hpow_le_sq1 : ∀ {u : ℝ}, 0 ≤ u → u ^ r ≤ u ^ 2 + 1 := by
    intro u hu
    interval_cases r <;> nlinarith
  have hsq_m : (Real.log (m : ℝ)) ^ 2 + 1 ≤ 65 * (m : ℝ) ^ ((1 : ℝ) / 4) :=
    log_sq_add_one_le_rpow_one_fourth hm_ge1
  -- Pointwise bound on `[m, m + 1]`:
  have hlog_sq_on : ∀ x ∈ Icc (m : ℝ) ((m : ℝ) + 1),
      (Real.log x) ^ 2 + 1 ≤ 3 * ((Real.log (m : ℝ)) ^ 2 + 1) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hm_pos hx.1
    have hx_le_2m : x ≤ 2 * (m : ℝ) := by linarith [hx.2]
    have hlog_x_nn : 0 ≤ Real.log x := Real.log_nonneg (le_trans hm_ge1 hx.1)
    have hlog_x_le : Real.log x ≤ 1 + Real.log (m : ℝ) := by
      have h1 : Real.log x ≤ Real.log (2 * (m : ℝ)) := Real.log_le_log hx_pos hx_le_2m
      rw [Real.log_mul (by norm_num) hm_pos.ne'] at h1
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hsq_le : (Real.log x) ^ 2 ≤ (1 + Real.log (m : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog_x_nn hlog_x_le 2
    nlinarith
  -- 1. Bound |logDivPow r m|:
  have hbd1 : |logDivPow r (m : ℝ)| ≤ 65 * (m : ℝ) ^ (-(3 : ℝ) / 4) := by
    unfold logDivPow
    have hnn : 0 ≤ (Real.log (m : ℝ)) ^ r / (m : ℝ) :=
      div_nonneg (pow_nonneg hlog_m_nn r) hm_pos.le
    rw [abs_of_nonneg hnn]
    calc (Real.log (m : ℝ)) ^ r / (m : ℝ)
        ≤ ((Real.log (m : ℝ)) ^ 2 + 1) / (m : ℝ) :=
          div_le_div_of_nonneg_right (hpow_le_sq1 hlog_m_nn) hm_pos.le
      _ ≤ (65 * (m : ℝ) ^ ((1 : ℝ) / 4)) / (m : ℝ) :=
          div_le_div_of_nonneg_right hsq_m hm_pos.le
      _ = 65 * ((m : ℝ) ^ ((1 : ℝ) / 4) * (m : ℝ) ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
      _ = 65 * (m : ℝ) ^ (-(3 : ℝ) / 4) := by
          rw [← Real.rpow_add hm_pos]; norm_num
  -- Derivative of logDivPow r on (0, ∞) and bound on [m, m + 1]:
  let dg : ℝ → ℝ := fun x =>
    (((r : ℝ) * (Real.log x) ^ (r - 1) * x⁻¹) * x - (Real.log x) ^ r * 1) / x ^ 2
  have hderiv_g : ∀ {x : ℝ}, 0 < x → HasDerivAt (logDivPow r) (dg x) x := by
    intro x hx
    unfold logDivPow
    exact (((Real.hasDerivAt_log hx.ne').pow r).div (hasDerivAt_id x) hx.ne')
  have hdg_bound : ∀ x ∈ Icc (m : ℝ) ((m : ℝ) + 1),
      |dg x| ≤ 585 * (m : ℝ) ^ (-(7 : ℝ) / 4) := by
    intro x hx
    have hx_ge1 : 1 ≤ x := le_trans hm_ge1 hx.1
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge1
    have hu_nn : 0 ≤ Real.log x := Real.log_nonneg hx_ge1
    have hnum_eq :
        ((r : ℝ) * (Real.log x) ^ (r - 1) * x⁻¹) * x - (Real.log x) ^ r * 1 =
          (r : ℝ) * (Real.log x) ^ (r - 1) - (Real.log x) ^ r := by
      rw [mul_assoc ((r : ℝ) * (Real.log x) ^ (r - 1)), inv_mul_cancel₀ hx_pos.ne',
        mul_one, mul_one]
    have hnum_le :
        |(r : ℝ) * (Real.log x) ^ (r - 1) - (Real.log x) ^ r| ≤
          3 * ((Real.log x) ^ 2 + 1) := by
      interval_cases r <;>
        (simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.reduceSub,
          pow_zero, pow_one];
         exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    have hsq_x : (Real.log x) ^ 2 + 1 ≤ 3 * (65 * (m : ℝ) ^ ((1 : ℝ) / 4)) :=
      le_trans (hlog_sq_on x hx) (mul_le_mul_of_nonneg_left hsq_m (by norm_num))
    have hx2_ge : (m : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hm_pos.le hx.1 2
    dsimp [dg]
    rw [hnum_eq, abs_div, abs_of_pos (sq_pos_of_pos hx_pos)]
    calc |(r : ℝ) * (Real.log x) ^ (r - 1) - (Real.log x) ^ r| / x ^ 2
        ≤ (3 * (3 * (65 * (m : ℝ) ^ ((1 : ℝ) / 4)))) / x ^ 2 :=
          div_le_div_of_nonneg_right
            (le_trans hnum_le (mul_le_mul_of_nonneg_left hsq_x (by norm_num))) (sq_nonneg x)
      _ ≤ (585 * (m : ℝ) ^ ((1 : ℝ) / 4)) / (m : ℝ) ^ 2 := by
          have h585 : (3 : ℝ) * (3 * (65 * (m : ℝ) ^ ((1 : ℝ) / 4))) =
              585 * (m : ℝ) ^ ((1 : ℝ) / 4) := by ring
          rw [h585]
          exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hm_pos) hx2_ge
      _ = 585 * ((m : ℝ) ^ ((1 : ℝ) / 4) * ((m : ℝ) ^ (2 : ℕ))⁻¹) := by ring
      _ = 585 * ((m : ℝ) ^ ((1 : ℝ) / 4) * (m : ℝ) ^ (-2 : ℝ)) := by
          rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_neg hm_pos.le]; norm_num
      _ = 585 * (m : ℝ) ^ (-(7 : ℝ) / 4) := by
          rw [← Real.rpow_add hm_pos]; norm_num
  have hlip_g : ∀ {u v : ℝ}, (m : ℝ) ≤ u → u ≤ v → v ≤ (m : ℝ) + 1 →
      |logDivPow r v - logDivPow r u| ≤ 585 * (m : ℝ) ^ (-(7 : ℝ) / 4) := by
    intro u v hmu huv hvm1
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp; positivity
    · have hcont_g : ContinuousOn (logDivPow r) (Icc u v) := fun x hx =>
        (hderiv_g (lt_of_lt_of_le hm_pos (le_trans hmu hx.1))).continuousAt.continuousWithinAt
      have hd_in : ∀ x ∈ Ioo u v, HasDerivAt (logDivPow r) (dg x) x := fun x hx =>
        hderiv_g (lt_of_lt_of_le hm_pos (le_trans hmu hx.1.le))
      rcases exists_hasDerivAt_eq_slope (logDivPow r) dg hlt hcont_g hd_in with ⟨c, hc, hslope⟩
      have hsub_ne : v - u ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have hdiff_eq : logDivPow r v - logDivPow r u = dg c * (v - u) :=
        ((eq_div_iff hsub_ne).mp hslope).symm
      have hc_mem : c ∈ Icc (m : ℝ) ((m : ℝ) + 1) :=
        ⟨le_trans hmu hc.1.le, le_trans hc.2.le hvm1⟩
      have hvu_le1 : v - u ≤ 1 := by linarith
      have hvu_nn : 0 ≤ v - u := sub_nonneg.mpr hlt.le
      rw [hdiff_eq, abs_mul, abs_of_nonneg hvu_nn]
      calc |dg c| * (v - u)
          ≤ (585 * (m : ℝ) ^ (-(7 : ℝ) / 4)) * 1 :=
            mul_le_mul (hdg_bound c hc_mem) hvu_le1 hvu_nn (by positivity)
        _ = 585 * (m : ℝ) ^ (-(7 : ℝ) / 4) := mul_one _
  -- MVT on logAntideriv r over [m, m + 1]:
  have hlt_m : (m : ℝ) < (m : ℝ) + 1 := by linarith
  have hcont_G : ContinuousOn (logAntideriv r) (Icc (m : ℝ) ((m : ℝ) + 1)) := fun x hx =>
    (hasDerivAt_logAntideriv r (lt_of_lt_of_le hm_pos hx.1)).continuousAt.continuousWithinAt
  have hd_G : ∀ x ∈ Ioo (m : ℝ) ((m : ℝ) + 1),
      HasDerivAt (logAntideriv r) (logDivPow r x) x := fun x hx =>
    hasDerivAt_logAntideriv r (lt_of_lt_of_le hm_pos hx.1.le)
  rcases exists_hasDerivAt_eq_slope (logAntideriv r) (logDivPow r) hlt_m hcont_G hd_G with
    ⟨c, hc, hslope_G⟩
  have hG_diff : logAntideriv r ((m : ℝ) + 1) - logAntideriv r (m : ℝ) = logDivPow r c := by
    have h1 : (m : ℝ) + 1 - (m : ℝ) = 1 := by ring
    rw [h1, div_one] at hslope_G
    exact hslope_G.symm
  have hc_mem : c ∈ Icc (m : ℝ) ((m : ℝ) + 1) := ⟨hc.1.le, hc.2.le⟩
  have hbd2 : |logAntideriv r ((m : ℝ) + 1) - logAntideriv r (m : ℝ)| ≤
      195 * (m : ℝ) ^ (-(3 : ℝ) / 4) := by
    rw [hG_diff]
    unfold logDivPow
    have hc_pos : 0 < c := lt_of_lt_of_le hm_pos hc.1.le
    have hlog_c_nn : 0 ≤ Real.log c := Real.log_nonneg (le_trans hm_ge1 hc.1.le)
    rw [abs_of_nonneg (div_nonneg (pow_nonneg hlog_c_nn r) hc_pos.le)]
    calc (Real.log c) ^ r / c
        ≤ ((Real.log c) ^ 2 + 1) / c :=
          div_le_div_of_nonneg_right (hpow_le_sq1 hlog_c_nn) hc_pos.le
      _ ≤ (3 * (65 * (m : ℝ) ^ ((1 : ℝ) / 4))) / (m : ℝ) := by
          calc ((Real.log c) ^ 2 + 1) / c
              ≤ (3 * (65 * (m : ℝ) ^ ((1 : ℝ) / 4))) / c :=
                div_le_div_of_nonneg_right
                  (le_trans (hlog_sq_on c hc_mem) (mul_le_mul_of_nonneg_left hsq_m (by norm_num)))
                  hc_pos.le
            _ ≤ (3 * (65 * (m : ℝ) ^ ((1 : ℝ) / 4))) / (m : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hm_pos hc.1.le
      _ = 195 * ((m : ℝ) ^ ((1 : ℝ) / 4) * (m : ℝ) ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
      _ = 195 * (m : ℝ) ^ (-(3 : ℝ) / 4) := by
          rw [← Real.rpow_add hm_pos]; norm_num
  have hbd3 : |logDivPow r ((m : ℝ) + 1) - logDivPow r (m : ℝ)| ≤
      585 * (m : ℝ) ^ (-(7 : ℝ) / 4) :=
    hlip_g le_rfl hlt_m.le le_rfl
  have hbd4 : |logDivPow r (m : ℝ) - (logAntideriv r ((m : ℝ) + 1) - logAntideriv r (m : ℝ))| ≤
      585 * (m : ℝ) ^ (-(7 : ℝ) / 4) := by
    rw [hG_diff, abs_sub_comm]
    exact hlip_g le_rfl hc.1.le hc.2.le
  exact ⟨hbd1, hbd2, hbd3, hbd4⟩

/-- Uniform `O_d(1)` log-moment evaluation for `oneConvChiVal d = 1 * χ_{D_K}` across `r ∈ {0, 1, 2}`:
`|(∑_{m=1}^M (1 * χ_{D_K})(m) (log m)^r / m) - L(1, χ_{D_K}) (log M)^{r+1} / (r + 1)| ≤ C`
for all `M ≥ 1` and `r ≤ 2`. -/
theorem sum_oneConvChiVal_log_pow_div_approx {d : ℤ} (hd : ¬ IsSquare d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℕ}, r ≤ 2 → ∀ {M : ℕ}, 1 ≤ M →
      |(∑ m ∈ Finset.Icc 1 M, oneConvChiVal d m * (Real.log (m : ℝ)) ^ r / (m : ℝ)) -
        dirichletLOne d * (Real.log (M : ℝ)) ^ (r + 1) / ((r : ℝ) + 1)| ≤ C := by
  set Q : ℝ := ((fundamentalDisc d).natAbs : ℝ)
  set C₁ : ℝ := 12 * Q
  have hQ3 : 3 ≤ (fundamentalDisc d).natAbs := three_le_fundamentalDisc_natAbs hd
  have hC₁_pos : 0 < C₁ := by dsimp [C₁, Q]; exact_mod_cast (by omega : 0 < 12 * (fundamentalDisc d).natAbs)
  have hL_pos : 0 < dirichletLOne d := dirichletLOne_pos hd
  have hsum_74 : Summable fun m : ℕ => (m : ℝ) ^ (-(7 : ℝ) / 4) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hsum_54 : Summable fun m : ℕ => (m : ℝ) ^ (-(5 : ℝ) / 4) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  set S₇₄ : ℝ := ∑' m : ℕ, (m : ℝ) ^ (-(7 : ℝ) / 4)
  set S₅₄ : ℝ := ∑' m : ℕ, (m : ℝ) ^ (-(5 : ℝ) / 4)
  have hS₇₄_nn : 0 ≤ S₇₄ := tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hS₅₄_nn : 0 ≤ S₅₄ := tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  set C_tot : ℝ := dirichletLOne d * (585 * S₇₄ + 195) + C₁ * (130 + 1170 * S₅₄) + 1
  have hC_tot_pos : 0 < C_tot := by dsimp [C_tot]; positivity
  refine ⟨C_tot, hC_tot_pos, fun {r} hr {M} hM => ?_⟩
  let E : ℕ → ℝ := fun m => (∑ k ∈ Finset.Icc 1 m, oneConvChiVal d k) - dirichletLOne d * (m : ℝ)
  have hE0 : E 0 = 0 := by simp [E]
  have hE_diff : ∀ m : ℕ, 1 ≤ m → oneConvChiVal d m = dirichletLOne d + (E m - E (m - 1)) := by
    intro m hm
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
    dsimp [E]
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    change oneConvChiVal d (k + 1) = dirichletLOne d + (E (k + 1) - E k)
    dsimp [E]
    rw [hsplit, Finset.sum_insert (by rw [Finset.mem_Icc]; omega)]
    push_cast; ring
  have hE_bd : ∀ m : ℕ, 1 ≤ m → |E m| ≤ 2 * C₁ * (m : ℝ) ^ ((1 : ℝ) / 2) := by
    intro m hm
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hsqrt_eq : Real.sqrt (m : ℝ) = (m : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (m : ℝ)
    have h1_le : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hm_ge1 (by norm_num)
    calc |E m| ≤ C₁ * (Real.sqrt (m : ℝ) + 1) := by
          simpa [E, C₁, Q] using abs_sum_oneConvChiVal_sub_le hd m
      _ = C₁ * ((m : ℝ) ^ ((1 : ℝ) / 2) + 1) := by rw [hsqrt_eq]
      _ ≤ 2 * C₁ * (m : ℝ) ^ ((1 : ℝ) / 2) := by nlinarith
  -- Rewrite main sum in terms of logDivPow r:
  have hsum_eq :
      ∑ m ∈ Finset.Icc 1 M, oneConvChiVal d m * (Real.log (m : ℝ)) ^ r / (m : ℝ) =
        dirichletLOne d * (∑ m ∈ Finset.Icc 1 M, logDivPow r (m : ℝ)) +
          ∑ m ∈ Finset.Icc 1 M, (E m - E (m - 1)) * logDivPow r (m : ℝ) := by
    have hterm : ∀ m ∈ Finset.Icc 1 M,
        oneConvChiVal d m * (Real.log (m : ℝ)) ^ r / (m : ℝ) =
          dirichletLOne d * logDivPow r (m : ℝ) + (E m - E (m - 1)) * logDivPow r (m : ℝ) := by
      intro m hm
      rw [hE_diff m (Finset.mem_Icc.mp hm).1]
      unfold logDivPow; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Telescope logAntideriv r:
  have hG1 : logAntideriv r 1 = 0 := by
    unfold logAntideriv
    rw [Real.log_one, zero_pow (by omega : r + 1 ≠ 0), zero_div]
  have hG_tel : ∑ m ∈ Finset.Icc 1 M, (logAntideriv r ((m : ℝ) + 1) - logAntideriv r (m : ℝ)) =
      logAntideriv r ((M : ℝ) + 1) := by
    have hgen : ∀ N : ℕ, 1 ≤ N →
        ∑ m ∈ Finset.Icc 1 N, (logAntideriv r ((m : ℝ) + 1) - logAntideriv r (m : ℝ)) =
          logAntideriv r ((N : ℝ) + 1) := by
      intro N hN
      induction N with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
        · simp [hG1]
        · have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), ih hk_pos]
          push_cast; ring
    exact hgen M hM
  -- Bound |(∑_{m=1}^M logDivPow r m) - logAntideriv r M|:
  have hpart1_bd :
      |(∑ m ∈ Finset.Icc 1 M, logDivPow r (m : ℝ)) - logAntideriv r (M : ℝ)| ≤
        585 * S₇₄ + 195 := by
    have hrew :
        (∑ m ∈ Finset.Icc 1 M, logDivPow r (m : ℝ)) - logAntideriv r (M : ℝ) =
          (∑ m ∈ Finset.Icc 1 M,
            (logDivPow r (m : ℝ) - (logAntideriv r ((m : ℝ) + 1) - logAntideriv r (m : ℝ)))) +
            (logAntideriv r ((M : ℝ) + 1) - logAntideriv r (M : ℝ)) := by
      rw [Finset.sum_sub_distrib, hG_tel]; ring
    rw [hrew]
    have hA :
        |∑ m ∈ Finset.Icc 1 M,
          (logDivPow r (m : ℝ) - (logAntideriv r ((m : ℝ) + 1) - logAntideriv r (m : ℝ)))| ≤
          585 * S₇₄ := by
      calc |∑ m ∈ Finset.Icc 1 M,
              (logDivPow r (m : ℝ) - (logAntideriv r ((m : ℝ) + 1) - logAntideriv r (m : ℝ)))|
          ≤ ∑ m ∈ Finset.Icc 1 M,
              |logDivPow r (m : ℝ) - (logAntideriv r ((m : ℝ) + 1) - logAntideriv r (m : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Icc 1 M, 585 * (m : ℝ) ^ (-(7 : ℝ) / 4) :=
            Finset.sum_le_sum fun m hm =>
              (mvt_logDivPow_and_logAntideriv hr (Finset.mem_Icc.mp hm).1).2.2.2
        _ = 585 * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-(7 : ℝ) / 4) := (Finset.mul_sum _ _ _).symm
        _ ≤ 585 * S₇₄ :=
            mul_le_mul_of_nonneg_left
              (hsum_74.sum_le_tsum _ fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (by norm_num)
    have hB : |logAntideriv r ((M : ℝ) + 1) - logAntideriv r (M : ℝ)| ≤ 195 := by
      have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le zero_lt_one hM_ge1
      have hrpow_le1 : (M : ℝ) ^ (-(3 : ℝ) / 4) ≤ 1 := by
        rw [show (-(3 : ℝ) / 4) = -((3 : ℝ) / 4) by ring, Real.rpow_neg hM_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hM_ge1 (by norm_num))
      calc |logAntideriv r ((M : ℝ) + 1) - logAntideriv r (M : ℝ)|
          ≤ 195 * (M : ℝ) ^ (-(3 : ℝ) / 4) := (mvt_logDivPow_and_logAntideriv hr hM).2.1
        _ ≤ 195 * 1 := mul_le_mul_of_nonneg_left hrpow_le1 (by norm_num)
        _ = 195 := mul_one _
    exact le_trans (abs_add_le _ _) (add_le_add hA hB)
  -- Summation by parts on E:
  have hE_parts : ∀ N : ℕ, 1 ≤ N →
      ∑ m ∈ Finset.Icc 1 N, (E m - E (m - 1)) * logDivPow r (m : ℝ) =
        E N * logDivPow r (N : ℝ) +
          ∑ m ∈ Finset.Icc 1 (N - 1), E m * (logDivPow r (m : ℝ) - logDivPow r ((m : ℝ) + 1)) := by
    intro N hN
    induction N with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
      · simp [hE0]
      · have hsplit1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hsplit2 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit1, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), ih hk_pos,
          Nat.add_sub_cancel, hsplit2, Finset.sum_insert (by rw [Finset.mem_Icc]; omega)]
        push_cast; ring
  have hpart2_bd :
      |∑ m ∈ Finset.Icc 1 M, (E m - E (m - 1)) * logDivPow r (m : ℝ)| ≤
        C₁ * (130 + 1170 * S₅₄) := by
    rw [hE_parts M hM]
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le zero_lt_one hM_ge1
    have hbound_end : |E M * logDivPow r (M : ℝ)| ≤ 130 * C₁ := by
      rw [abs_mul]
      have hrpow_le1 : (M : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 := by
        rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hM_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hM_ge1 (by norm_num))
      calc |E M| * |logDivPow r (M : ℝ)|
          ≤ (2 * C₁ * (M : ℝ) ^ ((1 : ℝ) / 2)) * (65 * (M : ℝ) ^ (-(3 : ℝ) / 4)) :=
            mul_le_mul (hE_bd M hM) (mvt_logDivPow_and_logAntideriv hr hM).1
              (abs_nonneg _) (by positivity)
        _ = 130 * C₁ * ((M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ (-(3 : ℝ) / 4)) := by ring
        _ = 130 * C₁ * (M : ℝ) ^ (-(1 : ℝ) / 4) := by
            rw [← Real.rpow_add hM_pos]; norm_num
        _ ≤ 130 * C₁ * 1 := mul_le_mul_of_nonneg_left hrpow_le1 (by positivity)
        _ = 130 * C₁ := mul_one _
    have hbound_mid :
        |∑ m ∈ Finset.Icc 1 (M - 1),
          E m * (logDivPow r (m : ℝ) - logDivPow r ((m : ℝ) + 1))| ≤
          1170 * C₁ * S₅₄ := by
      calc |∑ m ∈ Finset.Icc 1 (M - 1),
              E m * (logDivPow r (m : ℝ) - logDivPow r ((m : ℝ) + 1))|
          ≤ ∑ m ∈ Finset.Icc 1 (M - 1),
              |E m * (logDivPow r (m : ℝ) - logDivPow r ((m : ℝ) + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Icc 1 (M - 1), 1170 * C₁ * (m : ℝ) ^ (-(5 : ℝ) / 4) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            rw [abs_mul, abs_sub_comm (logDivPow r (m : ℝ)) (logDivPow r ((m : ℝ) + 1))]
            calc |E m| * |logDivPow r ((m : ℝ) + 1) - logDivPow r (m : ℝ)|
                ≤ (2 * C₁ * (m : ℝ) ^ ((1 : ℝ) / 2)) * (585 * (m : ℝ) ^ (-(7 : ℝ) / 4)) :=
                  mul_le_mul (hE_bd m hm1) (mvt_logDivPow_and_logAntideriv hr hm1).2.2.1
                    (abs_nonneg _) (by positivity)
              _ = 1170 * C₁ * ((m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ (-(7 : ℝ) / 4)) := by ring
              _ = 1170 * C₁ * (m : ℝ) ^ (-(5 : ℝ) / 4) := by
                  rw [← Real.rpow_add hm_pos]; norm_num
        _ = (1170 * C₁) * ∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ) ^ (-(5 : ℝ) / 4) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1170 * C₁) * S₅₄ :=
            mul_le_mul_of_nonneg_left
              (hsum_54.sum_le_tsum _ fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (by positivity)
    calc |E M * logDivPow r (M : ℝ) +
            ∑ m ∈ Finset.Icc 1 (M - 1),
              E m * (logDivPow r (m : ℝ) - logDivPow r ((m : ℝ) + 1))|
        ≤ 130 * C₁ + 1170 * C₁ * S₅₄ := le_trans (abs_add_le _ _) (add_le_add hbound_end hbound_mid)
      _ = C₁ * (130 + 1170 * S₅₄) := by ring
  rw [hsum_eq]
  have htarget_eq :
      dirichletLOne d * (Real.log (M : ℝ)) ^ (r + 1) / ((r : ℝ) + 1) =
        dirichletLOne d * logAntideriv r (M : ℝ) := by
    unfold logAntideriv; ring
  rw [htarget_eq]
  have hrew_tot :
      (dirichletLOne d * (∑ m ∈ Finset.Icc 1 M, logDivPow r (m : ℝ)) +
        ∑ m ∈ Finset.Icc 1 M, (E m - E (m - 1)) * logDivPow r (m : ℝ)) -
        dirichletLOne d * logAntideriv r (M : ℝ) =
      dirichletLOne d * ((∑ m ∈ Finset.Icc 1 M, logDivPow r (m : ℝ)) - logAntideriv r (M : ℝ)) +
        ∑ m ∈ Finset.Icc 1 M, (E m - E (m - 1)) * logDivPow r (m : ℝ) := by ring
  rw [hrew_tot]
  calc |dirichletLOne d *
          ((∑ m ∈ Finset.Icc 1 M, logDivPow r (m : ℝ)) - logAntideriv r (M : ℝ)) +
          ∑ m ∈ Finset.Icc 1 M, (E m - E (m - 1)) * logDivPow r (m : ℝ)|
      ≤ |dirichletLOne d *
          ((∑ m ∈ Finset.Icc 1 M, logDivPow r (m : ℝ)) - logAntideriv r (M : ℝ))| +
          |∑ m ∈ Finset.Icc 1 M, (E m - E (m - 1)) * logDivPow r (m : ℝ)| := abs_add_le _ _
    _ = dirichletLOne d *
          |(∑ m ∈ Finset.Icc 1 M, logDivPow r (m : ℝ)) - logAntideriv r (M : ℝ)| +
          |∑ m ∈ Finset.Icc 1 M, (E m - E (m - 1)) * logDivPow r (m : ℝ)| := by
          rw [abs_mul, abs_of_pos hL_pos]
    _ ≤ dirichletLOne d * (585 * S₇₄ + 195) + C₁ * (130 + 1170 * S₅₄) :=
        add_le_add (mul_le_mul_of_nonneg_left hpart1_bd hL_pos.le) hpart2_bd
    _ ≤ C_tot := by dsimp [C_tot]; linarith

/-! ### Section 3B: Five-Step Sequential Convolution Summation to `sum_afA_approx` -/

lemma sum_Icc_powPush_mul_apply {e : ℕ} (he : 1 ≤ e) (φ V : ArithmeticFunction ℝ)
    {X : ℝ} (hX : 0 ≤ X) :
    ∑ n ∈ Finset.Icc 1 (Nat.floor X), (V * powPush e φ) n =
      ∑ r ∈ Finset.Icc 1 (natRoot e (Nat.floor X)),
        φ r * (∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((r : ℝ) ^ e))), V k) := by
  rw [mul_comm V (powPush e φ), sum_Icc_mul_apply (powPush e φ) V hX]
  set M : ℕ := Nat.floor X
  set R : ℕ := natRoot e M
  rcases natRoot_pow_le_and_lt_succ he M with ⟨hpow_le, hlt_succ⟩
  let g : ℕ → ℕ := fun r => r ^ e
  have hg_inj : Set.InjOn g (Finset.Icc 1 R : Set ℕ) := by
    intro r₁ _ r₂ _ heq
    exact (Nat.pow_left_inj (by omega : e ≠ 0)).mp heq
  have hg_sub : (Finset.Icc 1 R).image g ⊆ Finset.Icc 1 M := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrR⟩
    exact Finset.mem_Icc.mpr ⟨one_le_pow₀ hr1, le_trans (Nat.pow_le_pow_left hrR e) hpow_le⟩
  have hrestr :
      ∑ m ∈ Finset.Icc 1 M, powPush e φ m * (∑ k ∈ Finset.Icc 1 (Nat.floor (X / (m : ℝ))), V k) =
        ∑ m ∈ (Finset.Icc 1 R).image g,
          powPush e φ m * (∑ k ∈ Finset.Icc 1 (Nat.floor (X / (m : ℝ))), V k) := by
    rw [← Finset.sum_subset hg_sub]
    intro m hm hnot
    have h0 : powPush e φ m = 0 := by
      refine powPush_apply_of_not_pow φ ?_
      rintro ⟨r, hr1, rfl⟩
      apply hnot
      refine Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr1, ?_⟩, rfl⟩
      by_contra hgt
      have hge : R + 1 ≤ r := by omega
      have hpow_ge : (R + 1) ^ e ≤ r ^ e := Nat.pow_le_pow_left hge e
      have hle_M : r ^ e ≤ M := (Finset.mem_Icc.mp hm).2
      dsimp [R] at hpow_ge
      omega
    rw [h0, zero_mul]
  rw [hrestr, Finset.sum_image hg_inj]
  refine Finset.sum_congr rfl fun r hr => ?_
  dsimp [g]
  rw [powPush_apply_pow he φ (Finset.mem_Icc.mp hr).1, Nat.cast_pow]

/-- Step 1 (`afF6 = powPush 4 (afMulId 3)`):
`|(∑_{n ≤ X} afF6 n) - (1 / 4) X| ≤ 5 X^{3/4}` for all `X ≥ 1`. -/
lemma sum_afF6_approx {X : ℝ} (hX : 1 ≤ X) :
    |(∑ n ∈ Finset.Icc 1 (Nat.floor X), afF6 n) - (1 / 4 : ℝ) * X| ≤
      5 * X ^ ((3 : ℝ) / 4) := by
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  unfold afF6
  rw [sum_Icc_powPush_apply (by norm_num : 1 ≤ 4) (afMulId 3) (Nat.floor X)]
  set R : ℕ := natRoot 4 (Nat.floor X)
  rcases natRoot_floor_bounds (by norm_num : 1 ≤ 4) hX with
    ⟨hR1, hR4_le, hX_lt, _, hR_le_Y, _, _⟩
  have hsum_cubes : ∀ N : ℕ,
      ∑ r ∈ Finset.Icc 1 N, afMulId 3 r =
        (1 / 4 : ℝ) * (N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), ih]
      simp only [afMulId, ArithmeticFunction.coe_mk, Nat.succ_ne_zero, ↓reduceIte]
      push_cast; ring
  rw [hsum_cubes R]
  set Y : ℝ := X ^ ((1 : ℝ) / 4)
  have hY_ge1 : 1 ≤ Y := Real.one_le_rpow hX (by norm_num)
  have hR_le : (R : ℝ) ≤ Y := by simpa [Y] using hR_le_Y
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hY3 : Y ^ 3 = X ^ ((3 : ℝ) / 4) := by
    dsimp [Y]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hX_pos.le]
    norm_num
  rw [← hY3]
  have hup : (1 / 4 : ℝ) * (R : ℝ) ^ 2 * ((R : ℝ) + 1) ^ 2 - (1 / 4 : ℝ) * X ≤ 5 * Y ^ 3 := by
    have h1 : (1 / 4 : ℝ) * (R : ℝ) ^ 2 * ((R : ℝ) + 1) ^ 2 - (1 / 4 : ℝ) * X ≤
        (1 / 4 : ℝ) * (R : ℝ) ^ 2 * ((R : ℝ) + 1) ^ 2 - (1 / 4 : ℝ) * (R : ℝ) ^ 4 := by linarith
    have h2 : (1 / 4 : ℝ) * (R : ℝ) ^ 2 * ((R : ℝ) + 1) ^ 2 - (1 / 4 : ℝ) * (R : ℝ) ^ 4 =
        (1 / 4 : ℝ) * (R : ℝ) ^ 2 * (2 * (R : ℝ) + 1) := by ring
    have h3 : (R : ℝ) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ (by positivity) hR_le 2
    have h4 : 2 * (R : ℝ) + 1 ≤ 3 * Y := by linarith
    have h5 : (R : ℝ) ^ 2 * (2 * (R : ℝ) + 1) ≤ Y ^ 2 * (3 * Y) :=
      mul_le_mul h3 h4 (by positivity) (by positivity)
    linarith [show Y ^ 2 * (3 * Y) = 3 * Y ^ 3 by ring, show (0 : ℝ) ≤ Y ^ 3 by positivity]
  have hlow : -(5 * Y ^ 3) ≤
      (1 / 4 : ℝ) * (R : ℝ) ^ 2 * ((R : ℝ) + 1) ^ 2 - (1 / 4 : ℝ) * X := by
    have h1 : (1 / 4 : ℝ) * (R : ℝ) ^ 2 * ((R : ℝ) + 1) ^ 2 - (1 / 4 : ℝ) * ((R : ℝ) + 1) ^ 4 ≤
        (1 / 4 : ℝ) * (R : ℝ) ^ 2 * ((R : ℝ) + 1) ^ 2 - (1 / 4 : ℝ) * X := by linarith
    have h2 : (1 / 4 : ℝ) * (R : ℝ) ^ 2 * ((R : ℝ) + 1) ^ 2 - (1 / 4 : ℝ) * ((R : ℝ) + 1) ^ 4 =
        -((1 / 4 : ℝ) * ((R : ℝ) + 1) ^ 2 * (2 * (R : ℝ) + 1)) := by ring
    have h3 : ((R : ℝ) + 1) ^ 2 ≤ (2 * Y) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h4 : 2 * (R : ℝ) + 1 ≤ 3 * Y := by linarith
    have h5 : ((R : ℝ) + 1) ^ 2 * (2 * (R : ℝ) + 1) ≤ (2 * Y) ^ 2 * (3 * Y) :=
      mul_le_mul h3 h4 (by positivity) (by positivity)
    linarith [show (2 * Y) ^ 2 * (3 * Y) = 12 * Y ^ 3 by ring, show (0 : ℝ) ≤ Y ^ 3 by positivity]
  exact abs_le.mpr ⟨hlow, hup⟩

/-- Step 2 (`afF6 * afF2`):
`|(∑_{n ≤ X} (afF6 * afF2) n) - (1 / 8) X log X| ≤ 11 X` for all `X ≥ 1`. -/
lemma sum_afF6_mul_afF2_approx {X : ℝ} (hX : 1 ≤ X) :
    |(∑ n ∈ Finset.Icc 1 (Nat.floor X), (afF6 * afF2) n) -
      (1 / 8 : ℝ) * X * Real.log X| ≤ 11 * X := by
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  unfold afF2
  rw [sum_Icc_powPush_mul_apply (by norm_num : 1 ≤ 2) (afMulId 1) afF6 hX_pos.le]
  set R : ℕ := natRoot 2 (Nat.floor X)
  rcases natRoot_floor_bounds (by norm_num : 1 ≤ 2) hX with
    ⟨hR1, hR2_le, _, _, hR_le_Y, hlog_ge, hlog_le⟩
  have hsum_inv_sqrt : ∑ b ∈ Finset.Icc 1 R, (b : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 * (R : ℝ) ^ ((1 : ℝ) / 2) := by
    have hstep : ∀ b : ℕ, 1 ≤ b →
        (b : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 * (Real.sqrt (b : ℝ) - Real.sqrt ((b : ℝ) - 1)) := by
      intro b hb
      have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      have hb_pos : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le zero_lt_one hb_ge1
      have hsq1 : (Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) := Real.sq_sqrt hb_pos.le
      have hsq0 : (Real.sqrt ((b : ℝ) - 1)) ^ 2 = (b : ℝ) - 1 := Real.sq_sqrt (by linarith)
      have hdiff : (Real.sqrt (b : ℝ) - Real.sqrt ((b : ℝ) - 1)) *
          (Real.sqrt (b : ℝ) + Real.sqrt ((b : ℝ) - 1)) = 1 := by nlinarith
      have hle_sqrt : Real.sqrt ((b : ℝ) - 1) ≤ Real.sqrt (b : ℝ) :=
        Real.sqrt_le_sqrt (by linarith)
      have hdiff_nn : 0 ≤ Real.sqrt (b : ℝ) - Real.sqrt ((b : ℝ) - 1) := sub_nonneg.mpr hle_sqrt
      have h1_le : 1 ≤ 2 * Real.sqrt (b : ℝ) * (Real.sqrt (b : ℝ) - Real.sqrt ((b : ℝ) - 1)) := by
        nlinarith
      have hrpow_eq : (b : ℝ) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt (b : ℝ) := by
        rw [Real.sqrt_eq_rpow, show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
          Real.rpow_neg hb_pos.le, ← one_div]
      rw [hrpow_eq, div_le_iff₀ (Real.sqrt_pos.mpr hb_pos)]
      linarith
    have htel : ∀ N : ℕ, 1 ≤ N →
        ∑ b ∈ Finset.Icc 1 N, 2 * (Real.sqrt (b : ℝ) - Real.sqrt ((b : ℝ) - 1)) =
          2 * Real.sqrt (N : ℝ) := by
      intro N hN
      induction N with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
        · simp
        · have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), ih hk_pos]
          push_cast
          have hsub : (k : ℝ) + 1 - 1 = (k : ℝ) := by ring
          rw [hsub]; ring
    calc ∑ b ∈ Finset.Icc 1 R, (b : ℝ) ^ (-(1 : ℝ) / 2)
        ≤ ∑ b ∈ Finset.Icc 1 R, 2 * (Real.sqrt (b : ℝ) - Real.sqrt ((b : ℝ) - 1)) :=
          Finset.sum_le_sum fun b hb => hstep b (Finset.mem_Icc.mp hb).1
      _ = 2 * Real.sqrt (R : ℝ) := htel R hR1
      _ = 2 * (R : ℝ) ^ ((1 : ℝ) / 2) := by rw [Real.sqrt_eq_rpow]
  -- Compare each summand with `(1 / 4) * X * (1 / b)`:
  have hper_b : ∀ b ∈ Finset.Icc 1 R,
      |afMulId 1 b * (∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((b : ℝ) ^ 2))), afF6 k) -
        (1 / 4 : ℝ) * X * (1 / (b : ℝ))| ≤
      5 * X ^ ((3 : ℝ) / 4) * (b : ℝ) ^ (-(1 : ℝ) / 2) := by
    intro b hb
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hbR⟩
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hb2_le_X : (b : ℝ) ^ 2 ≤ X :=
      le_trans (pow_le_pow_left₀ hb_pos.le (by exact_mod_cast hbR) 2) hR2_le
    have hXb_ge1 : 1 ≤ X / ((b : ℝ) ^ 2) := (one_le_div (sq_pos_of_pos hb_pos)).mpr hb2_le_X
    have haf1 : afMulId 1 b = (b : ℝ) := by
      simp [afMulId, show b ≠ 0 by omega]
    rw [haf1]
    have hrew :
        (b : ℝ) * (∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((b : ℝ) ^ 2))), afF6 k) -
          (1 / 4 : ℝ) * X * (1 / (b : ℝ)) =
        (b : ℝ) * ((∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((b : ℝ) ^ 2))), afF6 k) -
          (1 / 4 : ℝ) * (X / ((b : ℝ) ^ 2))) := by
      field_simp [hb_pos.ne']
    rw [hrew, abs_mul, abs_of_pos hb_pos]
    calc (b : ℝ) * |(∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((b : ℝ) ^ 2))), afF6 k) -
            (1 / 4 : ℝ) * (X / ((b : ℝ) ^ 2))|
        ≤ (b : ℝ) * (5 * (X / ((b : ℝ) ^ 2)) ^ ((3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left (sum_afF6_approx hXb_ge1) hb_pos.le
      _ = 5 * X ^ ((3 : ℝ) / 4) * ((b : ℝ) ^ (1 : ℝ) * (((b : ℝ) ^ (2 : ℝ)) ^ ((3 : ℝ) / 4))⁻¹) := by
          rw [Real.div_rpow hX_pos.le (sq_nonneg (b : ℝ)), Real.rpow_one,
            Real.rpow_ofNat, div_eq_mul_inv]
          ring
      _ = 5 * X ^ ((3 : ℝ) / 4) * (b : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [← Real.rpow_mul hb_pos.le, ← Real.rpow_neg hb_pos.le, ← Real.rpow_add hb_pos]
          norm_num
  have herr_sum :
      |(∑ b ∈ Finset.Icc 1 R,
          afMulId 1 b * (∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((b : ℝ) ^ 2))), afF6 k)) -
        (1 / 4 : ℝ) * X * (∑ b ∈ Finset.Icc 1 R, (1 : ℝ) / (b : ℝ))| ≤ 10 * X := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hR_half : (R : ℝ) ^ ((1 : ℝ) / 2) ≤ X ^ ((1 : ℝ) / 4) := by
      calc (R : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (X ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg R) (by simpa using hR_le_Y) (by norm_num)
        _ = X ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_mul hX_pos.le]; norm_num
    calc |∑ b ∈ Finset.Icc 1 R,
            (afMulId 1 b * (∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((b : ℝ) ^ 2))), afF6 k) -
              (1 / 4 : ℝ) * X * ((1 : ℝ) / (b : ℝ)))|
        ≤ ∑ b ∈ Finset.Icc 1 R,
            |afMulId 1 b * (∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((b : ℝ) ^ 2))), afF6 k) -
              (1 / 4 : ℝ) * X * ((1 : ℝ) / (b : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ Finset.Icc 1 R, 5 * X ^ ((3 : ℝ) / 4) * (b : ℝ) ^ (-(1 : ℝ) / 2) :=
          Finset.sum_le_sum hper_b
      _ = (5 * X ^ ((3 : ℝ) / 4)) * ∑ b ∈ Finset.Icc 1 R, (b : ℝ) ^ (-(1 : ℝ) / 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (5 * X ^ ((3 : ℝ) / 4)) * (2 * X ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left
            (le_trans hsum_inv_sqrt (mul_le_mul_of_nonneg_left hR_half (by norm_num)))
            (by positivity)
      _ = 10 * (X ^ ((3 : ℝ) / 4) * X ^ ((1 : ℝ) / 4)) := by ring
      _ = 10 * X := by
          rw [← Real.rpow_add hX_pos, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one]
  have hmain_diff :
      |(1 / 4 : ℝ) * X * (∑ b ∈ Finset.Icc 1 R, (1 : ℝ) / (b : ℝ)) -
        (1 / 8 : ℝ) * X * Real.log X| ≤ X := by
    have hrew :
        (1 / 4 : ℝ) * X * (∑ b ∈ Finset.Icc 1 R, (1 : ℝ) / (b : ℝ)) -
          (1 / 8 : ℝ) * X * Real.log X =
        ((1 / 4 : ℝ) * X) *
          (((∑ b ∈ Finset.Icc 1 R, (1 : ℝ) / (b : ℝ)) - Real.log (R : ℝ)) +
            (Real.log (R : ℝ) - (1 / 2 : ℝ) * Real.log X)) := by ring
    rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < (1 / 4 : ℝ) * X)]
    have h1 := abs_sum_inv_Icc_sub_log_le hR1
    have h2 : |Real.log (R : ℝ) - (1 / 2 : ℝ) * Real.log X| ≤ 1 := by
      change |Real.log (natRoot 2 (Nat.floor X) : ℝ) - (1 / 2 : ℝ) * Real.log X| ≤ 1
      norm_num at hlog_ge hlog_le
      rw [abs_le]; constructor <;> linarith
    have h3 : |((∑ b ∈ Finset.Icc 1 R, (1 : ℝ) / (b : ℝ)) - Real.log (R : ℝ)) +
        (Real.log (R : ℝ) - (1 / 2 : ℝ) * Real.log X)| ≤ 3 :=
      le_trans (abs_add_le _ _) (by dsimp [R]; linarith)
    nlinarith
  have htot_rew :
      (∑ b ∈ Finset.Icc 1 R,
        afMulId 1 b * (∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((b : ℝ) ^ 2))), afF6 k)) -
        (1 / 8 : ℝ) * X * Real.log X =
      ((∑ b ∈ Finset.Icc 1 R,
        afMulId 1 b * (∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((b : ℝ) ^ 2))), afF6 k)) -
        (1 / 4 : ℝ) * X * (∑ b ∈ Finset.Icc 1 R, (1 : ℝ) / (b : ℝ))) +
      ((1 / 4 : ℝ) * X * (∑ b ∈ Finset.Icc 1 R, (1 : ℝ) / (b : ℝ)) -
        (1 / 8 : ℝ) * X * Real.log X) := by ring
  rw [htot_rew]
  exact le_trans (abs_add_le _ _) (by linarith)


/-- Step 3 (`afF6 * afF2 * afG1 d`):
`|(∑_{n ≤ X} (afF6 * afF2 * afG1 d) n) - (1 / 32) L(1, χ_{D_K}) X (log X)²| ≤ C X (1 + log X)`
for all `X ≥ 1`. -/
lemma sum_afF6_afF2_afG1_approx {d : ℤ} (hd : ¬ IsSquare d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 1 ≤ X →
      |(∑ n ∈ Finset.Icc 1 (Nat.floor X), (afF6 * afF2 * afG1 d) n) -
        (1 / 32 : ℝ) * dirichletLOne d * X * (Real.log X) ^ 2| ≤
        C * X * (1 + Real.log X) := by
  rcases sum_oneConvChiVal_log_pow_div_approx hd with ⟨C_L, hCL_pos, hCL_bd⟩
  have hL_pos : 0 < dirichletLOne d := dirichletLOne_pos hd
  set C₃ : ℝ := 11 * (dirichletLOne d + C_L) + dirichletLOne d + 3 * C_L + 1
  have hC₃_pos : 0 < C₃ := by dsimp [C₃]; positivity
  refine ⟨C₃, hC₃_pos, fun {X} hX => ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX
  rw [afG1_eq_powPush d,
    sum_Icc_powPush_mul_apply (by norm_num : 1 ≤ 2)
      (afMulId 1 * afMulChiId d 1) (afF6 * afF2) hX_pos.le]
  set R : ℕ := natRoot 2 (Nat.floor X)
  rcases natRoot_floor_bounds (by norm_num : 1 ≤ 2) hX with
    ⟨hR1, hR2_le, _, _, _, hlog_ge, hlog_le⟩
  set U : ℝ := Real.log (R : ℝ)
  have hU_nn : 0 ≤ U := Real.log_nonneg (by exact_mod_cast hR1)
  have hU_le_logX : U ≤ Real.log X := by dsimp [U] at *; linarith
  set S₀ : ℝ := ∑ m ∈ Finset.Icc 1 R, oneConvChiVal d m / (m : ℝ)
  set S₁ : ℝ := ∑ m ∈ Finset.Icc 1 R, oneConvChiVal d m * Real.log (m : ℝ) / (m : ℝ)
  have hS₀_bd : |S₀ - dirichletLOne d * U| ≤ C_L := by
    have h0 := hCL_bd (r := 0) (by norm_num) hR1
    simpa [S₀, U] using h0
  have hS₁_bd : |S₁ - dirichletLOne d * U ^ 2 / 2| ≤ C_L := by
    have h1 := hCL_bd (r := 1) (by norm_num) hR1
    simpa [S₁, U, show (1 : ℝ) + 1 = 2 by norm_num] using h1
  have hS₀_nn : 0 ≤ S₀ :=
    Finset.sum_nonneg fun m _ => div_nonneg (oneConvChiVal_nonneg hd m) (Nat.cast_nonneg m)
  have hS₀_upper : S₀ ≤ (dirichletLOne d + C_L) * (1 + Real.log X) := by
    have h1 : S₀ ≤ dirichletLOne d * U + C_L := by linarith [(abs_le.mp hS₀_bd).2]
    have h2 : dirichletLOne d * U ≤ dirichletLOne d * Real.log X :=
      mul_le_mul_of_nonneg_left hU_le_logX hL_pos.le
    nlinarith
  -- Per-summand comparison:
  have hper_m : ∀ m ∈ Finset.Icc 1 R,
      |(afMulId 1 * afMulChiId d 1) m *
          (∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((m : ℝ) ^ 2))), (afF6 * afF2) k) -
        (1 / 8 : ℝ) * X * (oneConvChiVal d m / (m : ℝ)) * (Real.log X - 2 * Real.log (m : ℝ))| ≤
      11 * X * (oneConvChiVal d m / (m : ℝ)) := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmR⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm2_le : (m : ℝ) ^ 2 ≤ X :=
      le_trans (pow_le_pow_left₀ hm_pos.le (by exact_mod_cast hmR) 2) hR2_le
    have hXm_ge1 : 1 ≤ X / ((m : ℝ) ^ 2) := (one_le_div (sq_pos_of_pos hm_pos)).mpr hm2_le
    rw [afMulId_mul_afMulChiId_apply d 1 m, pow_one]
    have hlog_div : Real.log (X / ((m : ℝ) ^ 2)) = Real.log X - 2 * Real.log (m : ℝ) := by
      rw [Real.log_div hX_pos.ne' (pow_ne_zero 2 hm_pos.ne'), Real.log_pow]; ring
    have hrew :
        ((m : ℝ) * oneConvChiVal d m) *
          (∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((m : ℝ) ^ 2))), (afF6 * afF2) k) -
          (1 / 8 : ℝ) * X * (oneConvChiVal d m / (m : ℝ)) * (Real.log X - 2 * Real.log (m : ℝ)) =
        ((m : ℝ) * oneConvChiVal d m) *
          ((∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((m : ℝ) ^ 2))), (afF6 * afF2) k) -
            (1 / 8 : ℝ) * (X / ((m : ℝ) ^ 2)) * Real.log (X / ((m : ℝ) ^ 2))) := by
      rw [hlog_div]; field_simp [hm_pos.ne']
    have hm_chi_nn : 0 ≤ (m : ℝ) * oneConvChiVal d m :=
      mul_nonneg hm_pos.le (oneConvChiVal_nonneg hd m)
    rw [hrew, abs_mul, abs_of_nonneg hm_chi_nn]
    calc ((m : ℝ) * oneConvChiVal d m) *
          |(∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((m : ℝ) ^ 2))), (afF6 * afF2) k) -
            (1 / 8 : ℝ) * (X / ((m : ℝ) ^ 2)) * Real.log (X / ((m : ℝ) ^ 2))|
        ≤ ((m : ℝ) * oneConvChiVal d m) * (11 * (X / ((m : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left (sum_afF6_mul_afF2_approx hXm_ge1) hm_chi_nn
      _ = 11 * X * (oneConvChiVal d m / (m : ℝ)) := by field_simp [hm_pos.ne']
  have hmain_sum_eq :
      ∑ m ∈ Finset.Icc 1 R,
        (1 / 8 : ℝ) * X * (oneConvChiVal d m / (m : ℝ)) * (Real.log X - 2 * Real.log (m : ℝ)) =
      (1 / 8 : ℝ) * X * (Real.log X * S₀ - 2 * S₁) := by
    have hterm : ∀ m ∈ Finset.Icc 1 R,
        (1 / 8 : ℝ) * X * (oneConvChiVal d m / (m : ℝ)) * (Real.log X - 2 * Real.log (m : ℝ)) =
        ((1 / 8 : ℝ) * X * Real.log X) * (oneConvChiVal d m / (m : ℝ)) -
          (2 * (1 / 8 : ℝ) * X) * (oneConvChiVal d m * Real.log (m : ℝ) / (m : ℝ)) :=
      fun _ _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp [S₀, S₁]; ring
  have herr_tot :
      |(∑ m ∈ Finset.Icc 1 R,
          (afMulId 1 * afMulChiId d 1) m *
            (∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((m : ℝ) ^ 2))), (afF6 * afF2) k)) -
        (1 / 8 : ℝ) * X * (Real.log X * S₀ - 2 * S₁)| ≤
      11 * (dirichletLOne d + C_L) * X * (1 + Real.log X) := by
    rw [← hmain_sum_eq, ← Finset.sum_sub_distrib]
    calc |∑ m ∈ Finset.Icc 1 R,
            ((afMulId 1 * afMulChiId d 1) m *
              (∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((m : ℝ) ^ 2))), (afF6 * afF2) k) -
            (1 / 8 : ℝ) * X * (oneConvChiVal d m / (m : ℝ)) *
              (Real.log X - 2 * Real.log (m : ℝ)))|
        ≤ ∑ m ∈ Finset.Icc 1 R, 11 * X * (oneConvChiVal d m / (m : ℝ)) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hper_m)
      _ = 11 * X * S₀ := by dsimp [S₀]; rw [Finset.mul_sum]
      _ ≤ 11 * X * ((dirichletLOne d + C_L) * (1 + Real.log X)) :=
          mul_le_mul_of_nonneg_left hS₀_upper (by positivity)
      _ = 11 * (dirichletLOne d + C_L) * X * (1 + Real.log X) := by ring
  have hmain_diff :
      |(1 / 8 : ℝ) * X * (Real.log X * S₀ - 2 * S₁) -
        (1 / 32 : ℝ) * dirichletLOne d * X * (Real.log X) ^ 2| ≤
      (dirichletLOne d + 3 * C_L) * X * (1 + Real.log X) := by
    have halg :
        (1 / 8 : ℝ) * X * (Real.log X * S₀ - 2 * S₁) -
          (1 / 32 : ℝ) * dirichletLOne d * X * (Real.log X) ^ 2 =
        ((1 / 8 : ℝ) * X) *
          (-(dirichletLOne d * (U - (1 / 2 : ℝ) * Real.log X) ^ 2) +
            Real.log X * (S₀ - dirichletLOne d * U) -
            2 * (S₁ - dirichletLOne d * U ^ 2 / 2)) := by ring
    rw [halg, abs_mul, abs_of_pos (by positivity : 0 < (1 / 8 : ℝ) * X)]
    have hU_shift_sq : (U - (1 / 2 : ℝ) * Real.log X) ^ 2 ≤ 1 := by
      have habs : |U - (1 / 2 : ℝ) * Real.log X| ≤ 1 := by
        dsimp [U] at *; rw [abs_le]; constructor <;> linarith
      calc (U - (1 / 2 : ℝ) * Real.log X) ^ 2
          = |U - (1 / 2 : ℝ) * Real.log X| ^ 2 := (sq_abs _).symm
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = 1 := one_pow 2
    have hinner :
        |-(dirichletLOne d * (U - (1 / 2 : ℝ) * Real.log X) ^ 2) +
          Real.log X * (S₀ - dirichletLOne d * U) -
          2 * (S₁ - dirichletLOne d * U ^ 2 / 2)| ≤
        (dirichletLOne d + 3 * C_L) * (1 + Real.log X) := by
      have ht1 : |-(dirichletLOne d * (U - (1 / 2 : ℝ) * Real.log X) ^ 2)| ≤ dirichletLOne d := by
        rw [abs_neg, abs_of_nonneg (mul_nonneg hL_pos.le (sq_nonneg _))]
        calc dirichletLOne d * (U - (1 / 2 : ℝ) * Real.log X) ^ 2
            ≤ dirichletLOne d * 1 := mul_le_mul_of_nonneg_left hU_shift_sq hL_pos.le
          _ = dirichletLOne d := mul_one _
      have ht2 : |Real.log X * (S₀ - dirichletLOne d * U)| ≤ C_L * Real.log X := by
        rw [abs_mul, abs_of_nonneg hlogX_nn, mul_comm]
        exact mul_le_mul_of_nonneg_right hS₀_bd hlogX_nn
      have ht3 : |2 * (S₁ - dirichletLOne d * U ^ 2 / 2)| ≤ 2 * C_L := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left hS₁_bd (by norm_num)
      have htri :
          |-(dirichletLOne d * (U - (1 / 2 : ℝ) * Real.log X) ^ 2) +
            Real.log X * (S₀ - dirichletLOne d * U) -
            2 * (S₁ - dirichletLOne d * U ^ 2 / 2)| ≤
          |-(dirichletLOne d * (U - (1 / 2 : ℝ) * Real.log X) ^ 2)| +
            |Real.log X * (S₀ - dirichletLOne d * U)| +
            |2 * (S₁ - dirichletLOne d * U ^ 2 / 2)| :=
        le_trans (abs_sub _ _) (add_le_add (abs_add_le _ _) le_rfl)
      linarith [mul_nonneg hL_pos.le hlogX_nn, mul_nonneg hCL_pos.le hlogX_nn]
    have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ (1 / 8 : ℝ) * X)
    have hprod_nn : 0 ≤ (dirichletLOne d + 3 * C_L) * X * (1 + Real.log X) := by positivity
    linarith
  have htot :
      (∑ m ∈ Finset.Icc 1 R,
        (afMulId 1 * afMulChiId d 1) m *
          (∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((m : ℝ) ^ 2))), (afF6 * afF2) k)) -
        (1 / 32 : ℝ) * dirichletLOne d * X * (Real.log X) ^ 2 =
      ((∑ m ∈ Finset.Icc 1 R,
        (afMulId 1 * afMulChiId d 1) m *
          (∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((m : ℝ) ^ 2))), (afF6 * afF2) k)) -
        (1 / 8 : ℝ) * X * (Real.log X * S₀ - 2 * S₁)) +
      ((1 / 8 : ℝ) * X * (Real.log X * S₀ - 2 * S₁) -
        (1 / 32 : ℝ) * dirichletLOne d * X * (Real.log X) ^ 2) := by ring
  rw [htot]
  have hsum_bd := le_trans (abs_add_le _ _) (add_le_add herr_tot hmain_diff)
  have hXlog_pos : 0 < X * (1 + Real.log X) := by positivity
  have hC3_lin :
      11 * (dirichletLOne d + C_L) * X * (1 + Real.log X) +
        (dirichletLOne d + 3 * C_L) * X * (1 + Real.log X) ≤
      C₃ * X * (1 + Real.log X) := by
    have hrew :
        C₃ * X * (1 + Real.log X) -
          (11 * (dirichletLOne d + C_L) * X * (1 + Real.log X) +
            (dirichletLOne d + 3 * C_L) * X * (1 + Real.log X)) =
        X * (1 + Real.log X) := by dsimp [C₃]; ring
    linarith
  exact le_trans hsum_bd hC3_lin

/-- Step 4 (`afM d = afF6 * afF2 * afG1 d * afG2 d`):
`|(∑_{n ≤ X} afM d n) - (1 / 288) L(1, χ_{D_K})² X (log X)³| ≤ C X (1 + log X)²`
for all `X ≥ 1`. -/
lemma sum_afM_approx {d : ℤ} (hd : ¬ IsSquare d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 1 ≤ X →
      |(∑ n ∈ Finset.Icc 1 (Nat.floor X), afM d n) -
        (1 / 288 : ℝ) * (dirichletLOne d) ^ 2 * X * (Real.log X) ^ 3| ≤
        C * X * (1 + Real.log X) ^ 2 := by
  rcases sum_afF6_afF2_afG1_approx hd with ⟨C₃, hC₃_pos, hC₃_bd⟩
  rcases sum_oneConvChiVal_log_pow_div_approx hd with ⟨C_L, hCL_pos, hCL_bd⟩
  have hL_pos : 0 < dirichletLOne d := dirichletLOne_pos hd
  set C₄ : ℝ := C₃ * (dirichletLOne d + C_L) +
    dirichletLOne d * (3 * dirichletLOne d + 16 * C_L) + 1
  have hC₄_pos : 0 < C₄ := by dsimp [C₄]; positivity
  refine ⟨C₄, hC₄_pos, fun {X} hX => ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX
  unfold afM
  rw [afG2_eq_powPush d,
    sum_Icc_powPush_mul_apply (by norm_num : 1 ≤ 3)
      (afMulId 2 * afMulChiId d 2) (afF6 * afF2 * afG1 d) hX_pos.le]
  set R : ℕ := natRoot 3 (Nat.floor X)
  rcases natRoot_floor_bounds (by norm_num : 1 ≤ 3) hX with
    ⟨hR1, hR3_le, _, _, _, hlog_ge, hlog_le⟩
  set U : ℝ := Real.log (R : ℝ)
  have hU_le_logX : U ≤ Real.log X := by
    have hU_nn : 0 ≤ U := Real.log_nonneg (by exact_mod_cast hR1)
    dsimp [U] at *; linarith
  set S₀ : ℝ := ∑ v ∈ Finset.Icc 1 R, oneConvChiVal d v / (v : ℝ)
  set S₁ : ℝ := ∑ v ∈ Finset.Icc 1 R, oneConvChiVal d v * Real.log (v : ℝ) / (v : ℝ)
  set S₂ : ℝ := ∑ v ∈ Finset.Icc 1 R, oneConvChiVal d v * (Real.log (v : ℝ)) ^ 2 / (v : ℝ)
  have hS₀_bd : |S₀ - dirichletLOne d * U| ≤ C_L := by
    simpa [S₀, U] using hCL_bd (r := 0) (by norm_num) hR1
  have hS₁_bd : |S₁ - dirichletLOne d * U ^ 2 / 2| ≤ C_L := by
    simpa [S₁, U, show (1 : ℝ) + 1 = 2 by norm_num] using hCL_bd (r := 1) (by norm_num) hR1
  have hS₂_bd : |S₂ - dirichletLOne d * U ^ 3 / 3| ≤ C_L := by
    simpa [S₂, U, show (2 : ℝ) + 1 = 3 by norm_num] using hCL_bd (r := 2) (by norm_num) hR1
  have hS₀_upper : S₀ ≤ (dirichletLOne d + C_L) * (1 + Real.log X) := by
    have h1 : S₀ ≤ dirichletLOne d * U + C_L := by linarith [(abs_le.mp hS₀_bd).2]
    have h2 : dirichletLOne d * U ≤ dirichletLOne d * Real.log X :=
      mul_le_mul_of_nonneg_left hU_le_logX hL_pos.le
    nlinarith
  have hper_v : ∀ v ∈ Finset.Icc 1 R,
      |(afMulId 2 * afMulChiId d 2) v *
          (∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((v : ℝ) ^ 3))), (afF6 * afF2 * afG1 d) k) -
        (1 / 32 : ℝ) * dirichletLOne d * X * (oneConvChiVal d v / (v : ℝ)) *
          (Real.log X - 3 * Real.log (v : ℝ)) ^ 2| ≤
      C₃ * X * (1 + Real.log X) * (oneConvChiVal d v / (v : ℝ)) := by
    intro v hv
    rcases Finset.mem_Icc.mp hv with ⟨hv1, hvR⟩
    have hv_ge1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv1
    have hv_pos : (0 : ℝ) < (v : ℝ) := lt_of_lt_of_le zero_lt_one hv_ge1
    have hv3_ge1 : (1 : ℝ) ≤ (v : ℝ) ^ 3 := one_le_pow₀ hv_ge1
    have hv3_le : (v : ℝ) ^ 3 ≤ X :=
      le_trans (pow_le_pow_left₀ hv_pos.le (by exact_mod_cast hvR) 3) hR3_le
    have hXv_ge1 : 1 ≤ X / ((v : ℝ) ^ 3) := (one_le_div (by positivity)).mpr hv3_le
    have hXv_le_X : X / ((v : ℝ) ^ 3) ≤ X := div_le_self hX_pos.le hv3_ge1
    have hlog_div : Real.log (X / ((v : ℝ) ^ 3)) = Real.log X - 3 * Real.log (v : ℝ) := by
      rw [Real.log_div hX_pos.ne' (pow_ne_zero 3 hv_pos.ne'), Real.log_pow]; ring
    have hlog_div_le : 1 + Real.log (X / ((v : ℝ) ^ 3)) ≤ 1 + Real.log X := by
      linarith [Real.log_le_log (lt_of_lt_of_le zero_lt_one hXv_ge1) hXv_le_X]
    rw [afMulId_mul_afMulChiId_apply d 2 v]
    have hrew :
        ((v : ℝ) ^ 2 * oneConvChiVal d v) *
          (∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((v : ℝ) ^ 3))), (afF6 * afF2 * afG1 d) k) -
          (1 / 32 : ℝ) * dirichletLOne d * X * (oneConvChiVal d v / (v : ℝ)) *
            (Real.log X - 3 * Real.log (v : ℝ)) ^ 2 =
        ((v : ℝ) ^ 2 * oneConvChiVal d v) *
          ((∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((v : ℝ) ^ 3))), (afF6 * afF2 * afG1 d) k) -
            (1 / 32 : ℝ) * dirichletLOne d * (X / ((v : ℝ) ^ 3)) *
              (Real.log (X / ((v : ℝ) ^ 3))) ^ 2) := by
      rw [hlog_div]; field_simp [hv_pos.ne']
    have hv_chi_nn : 0 ≤ (v : ℝ) ^ 2 * oneConvChiVal d v :=
      mul_nonneg (sq_nonneg _) (oneConvChiVal_nonneg hd v)
    rw [hrew, abs_mul, abs_of_nonneg hv_chi_nn]
    calc ((v : ℝ) ^ 2 * oneConvChiVal d v) *
          |(∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((v : ℝ) ^ 3))), (afF6 * afF2 * afG1 d) k) -
            (1 / 32 : ℝ) * dirichletLOne d * (X / ((v : ℝ) ^ 3)) *
              (Real.log (X / ((v : ℝ) ^ 3))) ^ 2|
        ≤ ((v : ℝ) ^ 2 * oneConvChiVal d v) *
            (C₃ * (X / ((v : ℝ) ^ 3)) * (1 + Real.log (X / ((v : ℝ) ^ 3)))) :=
          mul_le_mul_of_nonneg_left (hC₃_bd hXv_ge1) hv_chi_nn
      _ ≤ ((v : ℝ) ^ 2 * oneConvChiVal d v) *
            (C₃ * (X / ((v : ℝ) ^ 3)) * (1 + Real.log X)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog_div_le (by positivity)) hv_chi_nn
      _ = C₃ * X * (1 + Real.log X) * (oneConvChiVal d v / (v : ℝ)) := by
          field_simp [hv_pos.ne']
  have hmain_sum_eq :
      ∑ v ∈ Finset.Icc 1 R,
        (1 / 32 : ℝ) * dirichletLOne d * X * (oneConvChiVal d v / (v : ℝ)) *
          (Real.log X - 3 * Real.log (v : ℝ)) ^ 2 =
      (1 / 32 : ℝ) * dirichletLOne d * X *
        ((Real.log X) ^ 2 * S₀ - 6 * Real.log X * S₁ + 9 * S₂) := by
    have hterm : ∀ v ∈ Finset.Icc 1 R,
        (1 / 32 : ℝ) * dirichletLOne d * X * (oneConvChiVal d v / (v : ℝ)) *
          (Real.log X - 3 * Real.log (v : ℝ)) ^ 2 =
        ((1 / 32 : ℝ) * dirichletLOne d * X * (Real.log X) ^ 2) * (oneConvChiVal d v / (v : ℝ)) -
          (6 * (1 / 32 : ℝ) * dirichletLOne d * X * Real.log X) *
            (oneConvChiVal d v * Real.log (v : ℝ) / (v : ℝ)) +
          (9 * (1 / 32 : ℝ) * dirichletLOne d * X) *
            (oneConvChiVal d v * (Real.log (v : ℝ)) ^ 2 / (v : ℝ)) := fun v _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp [S₀, S₁, S₂]; ring
  have herr_tot :
      |(∑ v ∈ Finset.Icc 1 R,
          (afMulId 2 * afMulChiId d 2) v *
            (∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((v : ℝ) ^ 3))), (afF6 * afF2 * afG1 d) k)) -
        (1 / 32 : ℝ) * dirichletLOne d * X *
          ((Real.log X) ^ 2 * S₀ - 6 * Real.log X * S₁ + 9 * S₂)| ≤
      C₃ * (dirichletLOne d + C_L) * X * (1 + Real.log X) ^ 2 := by
    rw [← hmain_sum_eq, ← Finset.sum_sub_distrib]
    calc |∑ v ∈ Finset.Icc 1 R,
            ((afMulId 2 * afMulChiId d 2) v *
              (∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((v : ℝ) ^ 3))), (afF6 * afF2 * afG1 d) k) -
            (1 / 32 : ℝ) * dirichletLOne d * X * (oneConvChiVal d v / (v : ℝ)) *
              (Real.log X - 3 * Real.log (v : ℝ)) ^ 2)|
        ≤ ∑ v ∈ Finset.Icc 1 R,
            C₃ * X * (1 + Real.log X) * (oneConvChiVal d v / (v : ℝ)) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hper_v)
      _ = (C₃ * X * (1 + Real.log X)) * S₀ := by dsimp [S₀]; rw [Finset.mul_sum]
      _ ≤ (C₃ * X * (1 + Real.log X)) * ((dirichletLOne d + C_L) * (1 + Real.log X)) :=
          mul_le_mul_of_nonneg_left hS₀_upper (by positivity)
      _ = C₃ * (dirichletLOne d + C_L) * X * (1 + Real.log X) ^ 2 := by ring
  have hmain_diff :
      |(1 / 32 : ℝ) * dirichletLOne d * X *
          ((Real.log X) ^ 2 * S₀ - 6 * Real.log X * S₁ + 9 * S₂) -
        (1 / 288 : ℝ) * (dirichletLOne d) ^ 2 * X * (Real.log X) ^ 3| ≤
      dirichletLOne d * (3 * dirichletLOne d + 16 * C_L) * X * (1 + Real.log X) ^ 2 := by
    have halg :
        (1 / 32 : ℝ) * dirichletLOne d * X *
          ((Real.log X) ^ 2 * S₀ - 6 * Real.log X * S₁ + 9 * S₂) -
          (1 / 288 : ℝ) * (dirichletLOne d) ^ 2 * X * (Real.log X) ^ 3 =
        ((1 / 32 : ℝ) * dirichletLOne d * X) *
          (-((1 / 9 : ℝ) * dirichletLOne d * (Real.log X - 3 * U) ^ 3) +
            (Real.log X) ^ 2 * (S₀ - dirichletLOne d * U) -
            6 * Real.log X * (S₁ - dirichletLOne d * U ^ 2 / 2) +
            9 * (S₂ - dirichletLOne d * U ^ 3 / 3)) := by ring
    rw [halg, abs_mul, abs_of_pos (by positivity : 0 < (1 / 32 : ℝ) * dirichletLOne d * X)]
    have hcube_bd : |(Real.log X - 3 * U) ^ 3| ≤ 27 := by
      have habs : |Real.log X - 3 * U| ≤ 3 := by
        dsimp [U] at *; rw [abs_le]; constructor <;> linarith
      rw [abs_pow]
      calc |Real.log X - 3 * U| ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) habs 3
        _ = 27 := by norm_num
    have ht1 : |-((1 / 9 : ℝ) * dirichletLOne d * (Real.log X - 3 * U) ^ 3)| ≤
        3 * dirichletLOne d := by
      rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < (1 / 9 : ℝ) * dirichletLOne d)]
      calc (1 / 9 : ℝ) * dirichletLOne d * |(Real.log X - 3 * U) ^ 3|
          ≤ (1 / 9 : ℝ) * dirichletLOne d * 27 :=
            mul_le_mul_of_nonneg_left hcube_bd (by positivity)
        _ = 3 * dirichletLOne d := by ring
    have ht2 : |(Real.log X) ^ 2 * (S₀ - dirichletLOne d * U)| ≤ C_L * (Real.log X) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right hS₀_bd (sq_nonneg _)
    have ht3 : |6 * Real.log X * (S₁ - dirichletLOne d * U ^ 2 / 2)| ≤ 6 * C_L * Real.log X := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 6 * Real.log X)]
      calc (6 * Real.log X) * |S₁ - dirichletLOne d * U ^ 2 / 2|
          ≤ (6 * Real.log X) * C_L := mul_le_mul_of_nonneg_left hS₁_bd (by positivity)
        _ = 6 * C_L * Real.log X := by ring
    have ht4 : |9 * (S₂ - dirichletLOne d * U ^ 3 / 3)| ≤ 9 * C_L := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
      exact mul_le_mul_of_nonneg_left hS₂_bd (by norm_num)
    have htri :
        |-((1 / 9 : ℝ) * dirichletLOne d * (Real.log X - 3 * U) ^ 3) +
          (Real.log X) ^ 2 * (S₀ - dirichletLOne d * U) -
          6 * Real.log X * (S₁ - dirichletLOne d * U ^ 2 / 2) +
          9 * (S₂ - dirichletLOne d * U ^ 3 / 3)| ≤
        |-((1 / 9 : ℝ) * dirichletLOne d * (Real.log X - 3 * U) ^ 3)| +
          |(Real.log X) ^ 2 * (S₀ - dirichletLOne d * U)| +
          |6 * Real.log X * (S₁ - dirichletLOne d * U ^ 2 / 2)| +
          |9 * (S₂ - dirichletLOne d * U ^ 3 / 3)| := by
      refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
      exact le_trans (abs_sub _ _) (add_le_add (abs_add_le _ _) le_rfl)
    have hinner :
        |-((1 / 9 : ℝ) * dirichletLOne d * (Real.log X - 3 * U) ^ 3) +
          (Real.log X) ^ 2 * (S₀ - dirichletLOne d * U) -
          6 * Real.log X * (S₁ - dirichletLOne d * U ^ 2 / 2) +
          9 * (S₂ - dirichletLOne d * U ^ 3 / 3)| ≤
        (3 * dirichletLOne d + 16 * C_L) * (1 + Real.log X) ^ 2 := by
      have hpoly : 3 * dirichletLOne d + C_L * (Real.log X) ^ 2 + 6 * C_L * Real.log X + 9 * C_L ≤
          (3 * dirichletLOne d + 16 * C_L) * (1 + Real.log X) ^ 2 := by
        have hdiff_nn :
            0 ≤ (3 * dirichletLOne d + 16 * C_L) * (1 + Real.log X) ^ 2 -
              (3 * dirichletLOne d + C_L * (Real.log X) ^ 2 + 6 * C_L * Real.log X + 9 * C_L) := by
          have hid :
              (3 * dirichletLOne d + 16 * C_L) * (1 + Real.log X) ^ 2 -
                (3 * dirichletLOne d + C_L * (Real.log X) ^ 2 + 6 * C_L * Real.log X + 9 * C_L) =
              3 * dirichletLOne d * (2 * Real.log X + (Real.log X) ^ 2) +
                C_L * (7 + 26 * Real.log X + 15 * (Real.log X) ^ 2) := by ring
          rw [hid]; positivity
        linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner
      (by positivity : 0 ≤ (1 / 32 : ℝ) * dirichletLOne d * X)
    have hprod_nn :
        0 ≤ dirichletLOne d * (3 * dirichletLOne d + 16 * C_L) * X * (1 + Real.log X) ^ 2 := by
      positivity
    linarith
  have htot :
      (∑ v ∈ Finset.Icc 1 R,
        (afMulId 2 * afMulChiId d 2) v *
          (∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((v : ℝ) ^ 3))), (afF6 * afF2 * afG1 d) k)) -
        (1 / 288 : ℝ) * (dirichletLOne d) ^ 2 * X * (Real.log X) ^ 3 =
      ((∑ v ∈ Finset.Icc 1 R,
        (afMulId 2 * afMulChiId d 2) v *
          (∑ k ∈ Finset.Icc 1 (Nat.floor (X / ((v : ℝ) ^ 3))), (afF6 * afF2 * afG1 d) k)) -
        (1 / 32 : ℝ) * dirichletLOne d * X *
          ((Real.log X) ^ 2 * S₀ - 6 * Real.log X * S₁ + 9 * S₂)) +
      ((1 / 32 : ℝ) * dirichletLOne d * X *
          ((Real.log X) ^ 2 * S₀ - 6 * Real.log X * S₁ + 9 * S₂) -
        (1 / 288 : ℝ) * (dirichletLOne d) ^ 2 * X * (Real.log X) ^ 3) := by ring
  rw [htot]
  have hsum_bd := le_trans (abs_add_le _ _) (add_le_add herr_tot hmain_diff)
  have hXlog2_pos : 0 < X * (1 + Real.log X) ^ 2 := by positivity
  have hC4_lin :
      C₃ * (dirichletLOne d + C_L) * X * (1 + Real.log X) ^ 2 +
        dirichletLOne d * (3 * dirichletLOne d + 16 * C_L) * X * (1 + Real.log X) ^ 2 ≤
      C₄ * X * (1 + Real.log X) ^ 2 := by
    have hrew :
        C₄ * X * (1 + Real.log X) ^ 2 -
          (C₃ * (dirichletLOne d + C_L) * X * (1 + Real.log X) ^ 2 +
            dirichletLOne d * (3 * dirichletLOne d + 16 * C_L) * X * (1 + Real.log X) ^ 2) =
        X * (1 + Real.log X) ^ 2 := by dsimp [C₄]; ring
    linarith
  exact le_trans hsum_bd hC4_lin

/-- Step 5 (`afA d = afH d * afM d`):
`|(∑_{n ≤ X} n · torsorCoeff d n) - (1 / 288) L(1, χ_{D_K})² eulerProductAdic d · X (log X)³| ≤ C X (1 + log X)²`
for all `X ≥ 1`. -/
theorem sum_afA_approx {d : ℤ} (hd : ¬ IsSquare d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 1 ≤ X →
      |(∑ n ∈ Finset.Icc 1 (Nat.floor X), afA d n) -
        alphaPeyre * (dirichletLOne d) ^ 2 * eulerProductAdic d * X * (Real.log X) ^ 3| ≤
        C * X * (1 + Real.log X) ^ 2 := by
  rcases sum_afM_approx hd with ⟨C₄, hC₄_pos, hC₄_bd⟩
  have hsum_19 : Summable fun m : ℕ => |afH d m| / (m : ℝ) ^ ((19 : ℝ) / 20) :=
    summable_abs_afH_div_rpow_19_20 hd
  have hsum_1 : Summable fun m : ℕ => |afH d m| / (m : ℝ) :=
    summable_abs_afH_div_self hd
  have hsum_signed : Summable fun m : ℕ => afH d m / (m : ℝ) :=
    Summable.of_norm (hsum_1.congr fun m => by
      rw [Real.norm_eq_abs, abs_div, Nat.abs_cast])
  set S₁₉ : ℝ := ∑' m : ℕ, |afH d m| / (m : ℝ) ^ ((19 : ℝ) / 20)
  set S₁ : ℝ := ∑' m : ℕ, |afH d m| / (m : ℝ)
  have hS₁₉_nn : 0 ≤ S₁₉ := tsum_nonneg fun _ => div_nonneg (abs_nonneg _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hS₁_nn : 0 ≤ S₁ := tsum_nonneg fun _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  set c_M : ℝ := (1 / 288 : ℝ) * (dirichletLOne d) ^ 2
  have hc_M_pos : 0 < c_M := by
    dsimp [c_M]; exact mul_pos (by norm_num) (sq_pos_of_pos (dirichletLOne_pos hd))
  set C₅ : ℝ := C₄ * S₁ + c_M * (20 * S₁₉ + 7 * 216000 * S₁₉) + 1
  have hC₅_pos : 0 < C₅ := by dsimp [C₅]; positivity
  refine ⟨C₅, hC₅_pos, fun {X} hX => ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX
  rw [← afH_mul_afM hd, sum_Icc_mul_apply (afH d) (afM d) hX_pos.le]
  set N : ℕ := Nat.floor X
  -- Per-summand bound against `c_M * X * (afH d m / m) * (log X - log m)^3`:
  have hper_m : ∀ m ∈ Finset.Icc 1 N,
      |afH d m * (∑ k ∈ Finset.Icc 1 (Nat.floor (X / (m : ℝ))), afM d k) -
        c_M * X * (afH d m / (m : ℝ)) * (Real.log X - Real.log (m : ℝ)) ^ 3| ≤
      C₄ * X * (1 + Real.log X) ^ 2 * (|afH d m| / (m : ℝ)) := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm_ge1
    have hm_le_X : (m : ℝ) ≤ X := le_trans (by exact_mod_cast hmN) (Nat.floor_le hX_pos.le)
    have hXm_ge1 : 1 ≤ X / (m : ℝ) := (one_le_div hm_pos).mpr hm_le_X
    have hXm_le_X : X / (m : ℝ) ≤ X := div_le_self hX_pos.le hm_ge1
    have hlog_div : Real.log (X / (m : ℝ)) = Real.log X - Real.log (m : ℝ) :=
      Real.log_div hX_pos.ne' hm_pos.ne'
    have h1log_le : (1 + Real.log (X / (m : ℝ))) ^ 2 ≤ (1 + Real.log X) ^ 2 := by
      refine pow_le_pow_left₀ (by linarith [Real.log_nonneg hXm_ge1]) ?_ 2
      linarith [Real.log_le_log (lt_of_lt_of_le zero_lt_one hXm_ge1) hXm_le_X]
    have hrew :
        afH d m * (∑ k ∈ Finset.Icc 1 (Nat.floor (X / (m : ℝ))), afM d k) -
          c_M * X * (afH d m / (m : ℝ)) * (Real.log X - Real.log (m : ℝ)) ^ 3 =
        afH d m * ((∑ k ∈ Finset.Icc 1 (Nat.floor (X / (m : ℝ))), afM d k) -
          (1 / 288 : ℝ) * (dirichletLOne d) ^ 2 * (X / (m : ℝ)) *
            (Real.log (X / (m : ℝ))) ^ 3) := by
      dsimp [c_M]; rw [hlog_div]; field_simp [hm_pos.ne']
    rw [hrew, abs_mul]
    calc |afH d m| *
          |(∑ k ∈ Finset.Icc 1 (Nat.floor (X / (m : ℝ))), afM d k) -
            (1 / 288 : ℝ) * (dirichletLOne d) ^ 2 * (X / (m : ℝ)) *
              (Real.log (X / (m : ℝ))) ^ 3|
        ≤ |afH d m| * (C₄ * (X / (m : ℝ)) * (1 + Real.log (X / (m : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_left (hC₄_bd hXm_ge1) (abs_nonneg _)
      _ ≤ |afH d m| * (C₄ * (X / (m : ℝ)) * (1 + Real.log X) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h1log_le (by positivity)) (abs_nonneg _)
      _ = C₄ * X * (1 + Real.log X) ^ 2 * (|afH d m| / (m : ℝ)) := by
          field_simp [hm_pos.ne']
  have herr_tot :
      |(∑ m ∈ Finset.Icc 1 N,
          afH d m * (∑ k ∈ Finset.Icc 1 (Nat.floor (X / (m : ℝ))), afM d k)) -
        ∑ m ∈ Finset.Icc 1 N,
          c_M * X * (afH d m / (m : ℝ)) * (Real.log X - Real.log (m : ℝ)) ^ 3| ≤
      C₄ * S₁ * X * (1 + Real.log X) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ m ∈ Finset.Icc 1 N,
            (afH d m * (∑ k ∈ Finset.Icc 1 (Nat.floor (X / (m : ℝ))), afM d k) -
              c_M * X * (afH d m / (m : ℝ)) * (Real.log X - Real.log (m : ℝ)) ^ 3)|
        ≤ ∑ m ∈ Finset.Icc 1 N, C₄ * X * (1 + Real.log X) ^ 2 * (|afH d m| / (m : ℝ)) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hper_m)
      _ = (C₄ * X * (1 + Real.log X) ^ 2) * ∑ m ∈ Finset.Icc 1 N, |afH d m| / (m : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C₄ * X * (1 + Real.log X) ^ 2) * S₁ :=
          mul_le_mul_of_nonneg_left
            (hsum_1.sum_le_tsum _ fun _ _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
            (by positivity)
      _ = C₄ * S₁ * X * (1 + Real.log X) ^ 2 := by ring
  -- Log-moment bounds on `afH`:
  have hlog_moment_bd : ∀ {k : ℕ}, 1 ≤ k → k ≤ 3 →
      |∑ m ∈ Finset.Icc 1 N, (afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ k| ≤ 216000 * S₁₉ := by
    intro k hk1 hk3
    have hpt : ∀ m ∈ Finset.Icc 1 N,
        |(afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ k| ≤
          216000 * (|afH d m| / (m : ℝ) ^ ((19 : ℝ) / 20)) := by
      intro m hm
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm_ge1
      have hlog_m_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1
      have hlog60 : Real.log (m : ℝ) ≤ 60 * (m : ℝ) ^ ((1 : ℝ) / 60) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hm_pos ((1 : ℝ) / 60))
        rw [Real.log_rpow hm_pos] at h1
        have hr_nn : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / 60) := Real.rpow_nonneg hm_pos.le _
        linarith
      have hpow_k : (Real.log (m : ℝ)) ^ k ≤ 216000 * (m : ℝ) ^ ((1 : ℝ) / 20) := by
        have hk60 : (60 : ℝ) ^ k ≤ 216000 := by interval_cases k <;> norm_num
        have hexp_le : (k : ℝ) / 60 ≤ 1 / 20 := by
          have : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
          linarith
        calc (Real.log (m : ℝ)) ^ k
            ≤ (60 * (m : ℝ) ^ ((1 : ℝ) / 60)) ^ k := pow_le_pow_left₀ hlog_m_nn hlog60 k
          _ = (60 : ℝ) ^ k * ((m : ℝ) ^ ((1 : ℝ) / 60)) ^ (k : ℝ) := by
              rw [mul_pow, Real.rpow_natCast]
          _ = (60 : ℝ) ^ k * (m : ℝ) ^ ((k : ℝ) / 60) := by
              rw [← Real.rpow_mul hm_pos.le, one_div_mul_eq_div]
          _ ≤ 216000 * (m : ℝ) ^ ((1 : ℝ) / 20) :=
              mul_le_mul hk60 (Real.rpow_le_rpow_of_exponent_le hm_ge1 hexp_le)
                (Real.rpow_nonneg hm_pos.le _) (by norm_num)
      rw [abs_mul, abs_div, abs_of_pos hm_pos, abs_of_nonneg (pow_nonneg hlog_m_nn k)]
      have hm_split : (m : ℝ) = (m : ℝ) ^ ((19 : ℝ) / 20) * (m : ℝ) ^ ((1 : ℝ) / 20) := by
        rw [← Real.rpow_add hm_pos, show (19 : ℝ) / 20 + 1 / 20 = 1 by norm_num, Real.rpow_one]
      have hr1_pos : 0 < (m : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_pos_of_pos hm_pos _
      calc (|afH d m| / (m : ℝ)) * (Real.log (m : ℝ)) ^ k
          ≤ (|afH d m| / (m : ℝ)) * (216000 * (m : ℝ) ^ ((1 : ℝ) / 20)) :=
            mul_le_mul_of_nonneg_left hpow_k (div_nonneg (abs_nonneg _) hm_pos.le)
        _ = 216000 * (|afH d m| / ((m : ℝ) ^ ((19 : ℝ) / 20) * (m : ℝ) ^ ((1 : ℝ) / 20))) *
              (m : ℝ) ^ ((1 : ℝ) / 20) := by rw [← hm_split]; ring
        _ = 216000 * (|afH d m| / (m : ℝ) ^ ((19 : ℝ) / 20)) := by
            field_simp [hr1_pos.ne', (Real.rpow_pos_of_pos hm_pos ((19 : ℝ) / 20)).ne']
    calc |∑ m ∈ Finset.Icc 1 N, (afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ k|
        ≤ ∑ m ∈ Finset.Icc 1 N, 216000 * (|afH d m| / (m : ℝ) ^ ((19 : ℝ) / 20)) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hpt)
      _ = 216000 * ∑ m ∈ Finset.Icc 1 N, |afH d m| / (m : ℝ) ^ ((19 : ℝ) / 20) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 216000 * S₁₉ :=
          mul_le_mul_of_nonneg_left
            (hsum_19.sum_le_tsum _ fun _ _ => div_nonneg (abs_nonneg _)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            (by norm_num)
  -- Tail bound on `(∑_{m=1}^N afH d m / m) - eulerProductAdic d`:
  have htail_0 :
      |(∑ m ∈ Finset.Icc 1 N, afH d m / (m : ℝ)) - eulerProductAdic d| ≤
        S₁₉ * X ^ (-(1 : ℝ) / 20) := by
    rw [← tsum_afH_div_eq_eulerProductAdic hd]
    have hIcc_range : ∑ m ∈ Finset.Icc 1 N, afH d m / (m : ℝ) =
        ∑ m ∈ Finset.range (N + 1), afH d m / (m : ℝ) := by
      have h0 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h0, Finset.sum_insert (by simp)]; simp
    rw [hIcc_range]
    have hsplit_tsum := (hsum_signed.sum_add_tsum_nat_add (N + 1)).symm
    have hsub_eq :
        (∑ m ∈ Finset.range (N + 1), afH d m / (m : ℝ)) - (∑' m : ℕ, afH d m / (m : ℝ)) =
          -(∑' j : ℕ, afH d (j + (N + 1)) / ((j + (N + 1) : ℕ) : ℝ)) := by linarith
    rw [hsub_eq, abs_neg]
    have hshift_19 : Summable fun j : ℕ =>
        |afH d (j + (N + 1))| / ((j + (N + 1) : ℕ) : ℝ) ^ ((19 : ℝ) / 20) :=
      hsum_19.comp_injective fun a b h => Nat.add_right_cancel h
    have hshift_1 : Summable fun j : ℕ =>
        ‖afH d (j + (N + 1)) / ((j + (N + 1) : ℕ) : ℝ)‖ :=
      (hsum_signed.comp_injective fun a b h => Nat.add_right_cancel h).norm
    have hpt_tail : ∀ j : ℕ,
        ‖afH d (j + (N + 1)) / ((j + (N + 1) : ℕ) : ℝ)‖ ≤
          X ^ (-(1 : ℝ) / 20) *
            (|afH d (j + (N + 1))| / ((j + (N + 1) : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) := by
      intro j
      set m : ℕ := j + (N + 1)
      have hX_lt_m : X < (m : ℝ) := by
        have hlt : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
        have hle : (N : ℝ) + 1 ≤ (m : ℝ) := by
          dsimp [m]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
        exact lt_of_lt_of_le hlt hle
      have hm_pos : 0 < (m : ℝ) := lt_trans hX_pos hX_lt_m
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hm_pos]
      have hm_split : (m : ℝ) = (m : ℝ) ^ ((19 : ℝ) / 20) * (m : ℝ) ^ ((1 : ℝ) / 20) := by
        rw [← Real.rpow_add hm_pos, show (19 : ℝ) / 20 + 1 / 20 = 1 by norm_num, Real.rpow_one]
      have hr_inv : ((m : ℝ) ^ ((1 : ℝ) / 20))⁻¹ ≤ X ^ (-(1 : ℝ) / 20) := by
        rw [show (-(1 : ℝ) / 20) = -((1 : ℝ) / 20) by ring, Real.rpow_neg hX_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hX_pos _)
          (Real.rpow_le_rpow hX_pos.le hX_lt_m.le (by norm_num))
      calc |afH d m| / (m : ℝ)
          = ((m : ℝ) ^ ((1 : ℝ) / 20))⁻¹ * (|afH d m| / (m : ℝ) ^ ((19 : ℝ) / 20)) := by
            conv_lhs => rw [hm_split]
            field_simp [(Real.rpow_pos_of_pos hm_pos ((1 : ℝ) / 20)).ne',
              (Real.rpow_pos_of_pos hm_pos ((19 : ℝ) / 20)).ne']
        _ ≤ X ^ (-(1 : ℝ) / 20) * (|afH d m| / (m : ℝ) ^ ((19 : ℝ) / 20)) :=
            mul_le_mul_of_nonneg_right hr_inv
              (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hm_pos.le _))
    rw [← Real.norm_eq_abs]
    calc ‖∑' j : ℕ, afH d (j + (N + 1)) / ((j + (N + 1) : ℕ) : ℝ)‖
        ≤ ∑' j : ℕ, ‖afH d (j + (N + 1)) / ((j + (N + 1) : ℕ) : ℝ)‖ :=
          norm_tsum_le_tsum_norm hshift_1
      _ ≤ ∑' j : ℕ, X ^ (-(1 : ℝ) / 20) *
            (|afH d (j + (N + 1))| / ((j + (N + 1) : ℕ) : ℝ) ^ ((19 : ℝ) / 20)) :=
          Summable.tsum_le_tsum hpt_tail hshift_1 (hshift_19.mul_left _)
      _ = X ^ (-(1 : ℝ) / 20) *
            ∑' j : ℕ, |afH d (j + (N + 1))| / ((j + (N + 1) : ℕ) : ℝ) ^ ((19 : ℝ) / 20) :=
          tsum_mul_left
      _ ≤ X ^ (-(1 : ℝ) / 20) * S₁₉ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hX_pos.le _)
          have hdecomp := (hsum_19.sum_add_tsum_nat_add (N + 1)).symm
          have hfin_nn : 0 ≤ ∑ m ∈ Finset.range (N + 1), |afH d m| / (m : ℝ) ^ ((19 : ℝ) / 20) :=
            Finset.sum_nonneg fun _ _ =>
              div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          dsimp [S₁₉]; linarith
      _ = S₁₉ * X ^ (-(1 : ℝ) / 20) := mul_comm _ _
  -- Expand `(Real.log X - Real.log m)^3` and assemble main difference:
  have hmain_diff :
      |(∑ m ∈ Finset.Icc 1 N,
          c_M * X * (afH d m / (m : ℝ)) * (Real.log X - Real.log (m : ℝ)) ^ 3) -
        alphaPeyre * (dirichletLOne d) ^ 2 * eulerProductAdic d * X * (Real.log X) ^ 3| ≤
      c_M * (20 * S₁₉ + 7 * 216000 * S₁₉) * X * (1 + Real.log X) ^ 2 := by
    have hα : alphaPeyre * (dirichletLOne d) ^ 2 = c_M := by
      unfold alphaPeyre; dsimp [c_M]
    rw [hα]
    have hexpand :
        (∑ m ∈ Finset.Icc 1 N,
          c_M * X * (afH d m / (m : ℝ)) * (Real.log X - Real.log (m : ℝ)) ^ 3) -
          c_M * eulerProductAdic d * X * (Real.log X) ^ 3 =
        (c_M * X) *
          ((Real.log X) ^ 3 * ((∑ m ∈ Finset.Icc 1 N, afH d m / (m : ℝ)) - eulerProductAdic d) -
            3 * (Real.log X) ^ 2 * (∑ m ∈ Finset.Icc 1 N, (afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 1) +
            3 * Real.log X * (∑ m ∈ Finset.Icc 1 N, (afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 2) -
            (∑ m ∈ Finset.Icc 1 N, (afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 3)) := by
      have hterm : ∀ m ∈ Finset.Icc 1 N,
          c_M * X * (afH d m / (m : ℝ)) * (Real.log X - Real.log (m : ℝ)) ^ 3 =
          (c_M * X * (Real.log X) ^ 3) * (afH d m / (m : ℝ)) -
            (3 * c_M * X * (Real.log X) ^ 2) * ((afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 1) +
            (3 * c_M * X * Real.log X) * ((afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 2) -
            (c_M * X) * ((afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 3) := fun _ _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum]
      ring
    rw [hexpand, abs_mul, abs_of_pos (mul_pos hc_M_pos hX_pos)]
    have hlog20 : X ^ (-(1 : ℝ) / 20) * Real.log X ≤ 20 := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos ((1 : ℝ) / 20))
      rw [Real.log_rpow hX_pos] at h1
      have h2 : Real.log X ≤ 20 * X ^ ((1 : ℝ) / 20) := by
        have : 0 ≤ X ^ ((1 : ℝ) / 20) := Real.rpow_nonneg hX_pos.le _
        linarith
      calc X ^ (-(1 : ℝ) / 20) * Real.log X
          ≤ X ^ (-(1 : ℝ) / 20) * (20 * X ^ ((1 : ℝ) / 20)) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hX_pos.le _)
        _ = 20 * (X ^ (-(1 : ℝ) / 20) * X ^ ((1 : ℝ) / 20)) := by ring
        _ = 20 := by
            rw [← Real.rpow_add hX_pos, show (-(1 : ℝ) / 20) + 1 / 20 = 0 by norm_num,
              Real.rpow_zero, mul_one]
    have ht0 :
        |(Real.log X) ^ 3 * ((∑ m ∈ Finset.Icc 1 N, afH d m / (m : ℝ)) - eulerProductAdic d)| ≤
        20 * S₁₉ * (Real.log X) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hlogX_nn 3)]
      calc (Real.log X) ^ 3 * |(∑ m ∈ Finset.Icc 1 N, afH d m / (m : ℝ)) - eulerProductAdic d|
          ≤ (Real.log X) ^ 3 * (S₁₉ * X ^ (-(1 : ℝ) / 20)) :=
            mul_le_mul_of_nonneg_left htail_0 (pow_nonneg hlogX_nn 3)
        _ = (S₁₉ * (Real.log X) ^ 2) * (X ^ (-(1 : ℝ) / 20) * Real.log X) := by ring
        _ ≤ (S₁₉ * (Real.log X) ^ 2) * 20 :=
            mul_le_mul_of_nonneg_left hlog20 (mul_nonneg hS₁₉_nn (sq_nonneg _))
        _ = 20 * S₁₉ * (Real.log X) ^ 2 := by ring
    have ht1 :
        |3 * (Real.log X) ^ 2 * (∑ m ∈ Finset.Icc 1 N, (afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 1)| ≤
        3 * (216000 * S₁₉) * (Real.log X) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * (Real.log X) ^ 2)]
      have hm1 := hlog_moment_bd (k := 1) le_rfl (by norm_num)
      calc (3 * (Real.log X) ^ 2) *
            |∑ m ∈ Finset.Icc 1 N, (afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 1|
          ≤ (3 * (Real.log X) ^ 2) * (216000 * S₁₉) :=
            mul_le_mul_of_nonneg_left hm1 (by positivity)
        _ = 3 * (216000 * S₁₉) * (Real.log X) ^ 2 := by ring
    have ht2 :
        |3 * Real.log X * (∑ m ∈ Finset.Icc 1 N, (afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 2)| ≤
        3 * (216000 * S₁₉) * Real.log X := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * Real.log X)]
      have hm2 := hlog_moment_bd (k := 2) (by norm_num) (by norm_num)
      calc (3 * Real.log X) *
            |∑ m ∈ Finset.Icc 1 N, (afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 2|
          ≤ (3 * Real.log X) * (216000 * S₁₉) :=
            mul_le_mul_of_nonneg_left hm2 (by positivity)
        _ = 3 * (216000 * S₁₉) * Real.log X := by ring
    have ht3 :
        |∑ m ∈ Finset.Icc 1 N, (afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 3| ≤
        216000 * S₁₉ :=
      hlog_moment_bd (k := 3) (by norm_num) le_rfl
    have htri :
        |(Real.log X) ^ 3 * ((∑ m ∈ Finset.Icc 1 N, afH d m / (m : ℝ)) - eulerProductAdic d) -
          3 * (Real.log X) ^ 2 * (∑ m ∈ Finset.Icc 1 N, (afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 1) +
          3 * Real.log X * (∑ m ∈ Finset.Icc 1 N, (afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 2) -
          (∑ m ∈ Finset.Icc 1 N, (afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 3)| ≤
        |(Real.log X) ^ 3 * ((∑ m ∈ Finset.Icc 1 N, afH d m / (m : ℝ)) - eulerProductAdic d)| +
          |3 * (Real.log X) ^ 2 * (∑ m ∈ Finset.Icc 1 N, (afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 1)| +
          |3 * Real.log X * (∑ m ∈ Finset.Icc 1 N, (afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 2)| +
          |∑ m ∈ Finset.Icc 1 N, (afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 3| := by
      refine le_trans (abs_sub _ _) (add_le_add ?_ le_rfl)
      refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
      exact abs_sub _ _
    have hinner :
        |(Real.log X) ^ 3 * ((∑ m ∈ Finset.Icc 1 N, afH d m / (m : ℝ)) - eulerProductAdic d) -
          3 * (Real.log X) ^ 2 * (∑ m ∈ Finset.Icc 1 N, (afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 1) +
          3 * Real.log X * (∑ m ∈ Finset.Icc 1 N, (afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 2) -
          (∑ m ∈ Finset.Icc 1 N, (afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 3)| ≤
        (20 * S₁₉ + 7 * 216000 * S₁₉) * (1 + Real.log X) ^ 2 := by
      have hpoly :
          20 * S₁₉ * (Real.log X) ^ 2 + 3 * (216000 * S₁₉) * (Real.log X) ^ 2 +
            3 * (216000 * S₁₉) * Real.log X + 216000 * S₁₉ ≤
          (20 * S₁₉ + 7 * 216000 * S₁₉) * (1 + Real.log X) ^ 2 := by
        have hdiff_nn :
            0 ≤ (20 * S₁₉ + 7 * 216000 * S₁₉) * (1 + Real.log X) ^ 2 -
              (20 * S₁₉ * (Real.log X) ^ 2 + 3 * (216000 * S₁₉) * (Real.log X) ^ 2 +
                3 * (216000 * S₁₉) * Real.log X + 216000 * S₁₉) := by
          have hid :
              (20 * S₁₉ + 7 * 216000 * S₁₉) * (1 + Real.log X) ^ 2 -
                (20 * S₁₉ * (Real.log X) ^ 2 + 3 * (216000 * S₁₉) * (Real.log X) ^ 2 +
                  3 * (216000 * S₁₉) * Real.log X + 216000 * S₁₉) =
              S₁₉ * (20 + 6 * 216000 + (40 + 11 * 216000) * Real.log X +
                4 * 216000 * (Real.log X) ^ 2) := by ring
          rw [hid]; positivity
        linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner (le_of_lt (mul_pos hc_M_pos hX_pos))
    calc (c_M * X) *
          |(Real.log X) ^ 3 * ((∑ m ∈ Finset.Icc 1 N, afH d m / (m : ℝ)) - eulerProductAdic d) -
            3 * (Real.log X) ^ 2 * (∑ m ∈ Finset.Icc 1 N, (afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 1) +
            3 * Real.log X * (∑ m ∈ Finset.Icc 1 N, (afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 2) -
            (∑ m ∈ Finset.Icc 1 N, (afH d m / (m : ℝ)) * (Real.log (m : ℝ)) ^ 3)|
        ≤ (c_M * X) * ((20 * S₁₉ + 7 * 216000 * S₁₉) * (1 + Real.log X) ^ 2) := hmul
      _ = c_M * (20 * S₁₉ + 7 * 216000 * S₁₉) * X * (1 + Real.log X) ^ 2 := by ring
  have htot :
      (∑ m ∈ Finset.Icc 1 N,
        afH d m * (∑ k ∈ Finset.Icc 1 (Nat.floor (X / (m : ℝ))), afM d k)) -
        alphaPeyre * (dirichletLOne d) ^ 2 * eulerProductAdic d * X * (Real.log X) ^ 3 =
      ((∑ m ∈ Finset.Icc 1 N,
        afH d m * (∑ k ∈ Finset.Icc 1 (Nat.floor (X / (m : ℝ))), afM d k)) -
        ∑ m ∈ Finset.Icc 1 N,
          c_M * X * (afH d m / (m : ℝ)) * (Real.log X - Real.log (m : ℝ)) ^ 3) +
      ((∑ m ∈ Finset.Icc 1 N,
          c_M * X * (afH d m / (m : ℝ)) * (Real.log X - Real.log (m : ℝ)) ^ 3) -
        alphaPeyre * (dirichletLOne d) ^ 2 * eulerProductAdic d * X * (Real.log X) ^ 3) := by ring
  rw [htot]
  have hsum_bd := le_trans (abs_add_le _ _) (add_le_add herr_tot hmain_diff)
  have hXlog2_pos : 0 < X * (1 + Real.log X) ^ 2 := by positivity
  have hC5_lin :
      C₄ * S₁ * X * (1 + Real.log X) ^ 2 +
        c_M * (20 * S₁₉ + 7 * 216000 * S₁₉) * X * (1 + Real.log X) ^ 2 ≤
      C₅ * X * (1 + Real.log X) ^ 2 := by
    have hrew :
        C₅ * X * (1 + Real.log X) ^ 2 -
          (C₄ * S₁ * X * (1 + Real.log X) ^ 2 +
            c_M * (20 * S₁₉ + 7 * 216000 * S₁₉) * X * (1 + Real.log X) ^ 2) =
        X * (1 + Real.log X) ^ 2 := by dsimp [C₅]; ring
    linarith
  exact le_trans hsum_bd hC5_lin

/-! ### Section 4: Real-Cusp Fubini Integration and `manin_peyre_error_impl` -/

private lemma measurable_and_volume_lt_top_sublevel (d : ℤ) (Y : ℝ) :
    MeasurableSet {t : ℝ × ℝ | archHeightDenom d t ≤ Y} ∧
      volume {t : ℝ × ℝ | archHeightDenom d t ≤ Y} < ⊤ := by
  have hmeas : MeasurableSet {t : ℝ × ℝ | archHeightDenom d t ≤ Y} :=
    measurableSet_Iic.preimage (measurable_archHeightDenom d)
  refine ⟨hmeas, ?_⟩
  rcases lt_or_ge Y 1 with hlt1 | hge1
  · have hemp : {t : ℝ × ℝ | archHeightDenom d t ≤ Y} = ∅ := by
      ext t
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hle
      linarith [one_le_archHeightDenom d t]
    rw [hemp, measure_empty]
    exact ENNReal.zero_lt_top
  · have hY_nn : 0 ≤ Y := le_trans zero_le_one hge1
    have hsub : {t : ℝ × ℝ | archHeightDenom d t ≤ Y} ⊆ Icc (-Y) Y ×ˢ Icc (-Y) Y := by
      intro t ht
      have hM_le : archHeightDenom d t ≤ Y := ht
      unfold archHeightDenom at hM_le
      have ht1_sq : t.1 ^ 2 ≤ Y :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM_le)
      have ht2_abs : |t.2| ≤ Y :=
        le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM_le))
      have ht1_abs : |t.1| ≤ Y := by
        have hsq_le : |t.1| ^ 2 ≤ Y ^ 2 := by
          rw [sq_abs]; nlinarith
        nlinarith [abs_nonneg t.1]
      exact ⟨abs_le.mp ht1_abs, abs_le.mp ht2_abs⟩
    have hprod_lt : volume (Icc (-Y) Y ×ˢ Icc (-Y) Y) < ⊤ := by
      change (volume.prod volume) (Icc (-Y) Y ×ˢ Icc (-Y) Y) < ⊤
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
    exact lt_of_le_of_lt (measure_mono hsub) hprod_lt

private lemma sum_torsorCoeff_volume_eq_setIntegral (d : ℤ) {B : ℝ} (hB : 1 ≤ B) :
    let D_B : Set (ℝ × ℝ) := {t : ℝ × ℝ | archHeightDenom d t ≤ B}
    IntegrableOn
      (fun t : ℝ × ℝ =>
        ∑ n ∈ Finset.Icc 1 (Nat.floor (B / archHeightDenom d t)), afA d n) D_B ∧
      (∑ n ∈ Finset.Icc 1 (Nat.floor B),
        (n : ℝ) * torsorCoeff d n *
          volume.real {t : ℝ × ℝ | archHeightDenom d t ≤ B / (n : ℝ)}) =
        ∫ t in D_B,
          (∑ n ∈ Finset.Icc 1 (Nat.floor (B / archHeightDenom d t)), afA d n) := by
  intro D_B
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  set N : ℕ := Nat.floor B
  let D_n : ℕ → Set (ℝ × ℝ) := fun n => {t : ℝ × ℝ | archHeightDenom d t ≤ B / (n : ℝ)}
  let f_n : ℕ → (ℝ × ℝ) → ℝ := fun n => (D_n n).indicator fun _ => afA d n
  have hD_B_meas : MeasurableSet D_B := (measurable_and_volume_lt_top_sublevel d B).1
  have hf_int : ∀ n ∈ Finset.Icc 1 N, IntegrableOn (f_n n) D_B := by
    intro n _
    rcases measurable_and_volume_lt_top_sublevel d (B / (n : ℝ)) with ⟨hm_n, hvol_n⟩
    have hint_all : Integrable (f_n n) :=
      (integrable_indicator_iff hm_n).mpr (integrableOn_const (hs := hvol_n.ne))
    exact hint_all.integrableOn
  have hf_eval : ∀ n ∈ Finset.Icc 1 N,
      (∫ t in D_B, f_n n t) =
        (n : ℝ) * torsorCoeff d n * volume.real (D_n n) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    rcases measurable_and_volume_lt_top_sublevel d (B / (n : ℝ)) with ⟨hm_n, _⟩
    have hsub : D_n n ⊆ D_B := fun t ht => le_trans ht (div_le_self hB_pos.le hn_ge1)
    have hinter : D_B ∩ D_n n = D_n n := inter_eq_self_of_subset_right hsub
    dsimp [f_n]
    rw [setIntegral_indicator hm_n, hinter, setIntegral_const, smul_eq_mul]
    unfold afA
    simp only [ArithmeticFunction.coe_mk]
    ring
  -- Pointwise equality on D_B:
  have hpt_eq : ∀ t ∈ D_B,
      (∑ n ∈ Finset.Icc 1 N, f_n n t) =
        ∑ n ∈ Finset.Icc 1 (Nat.floor (B / archHeightDenom d t)), afA d n := by
    intro t ht
    have hM_le_B : archHeightDenom d t ≤ B := ht
    have hM_ge1 : 1 ≤ archHeightDenom d t := one_le_archHeightDenom d t
    have hM_pos : 0 < archHeightDenom d t := lt_of_lt_of_le zero_lt_one hM_ge1
    set K : ℕ := Nat.floor (B / archHeightDenom d t)
    have hBM_le_B : B / archHeightDenom d t ≤ B := div_le_self hB_pos.le hM_ge1
    have hK_le_N : K ≤ N := Nat.floor_mono hBM_le_B
    have hsub_K : Finset.Icc 1 K ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hK_le_N
    have hmem_iff : ∀ {n : ℕ}, 1 ≤ n → (t ∈ D_n n ↔ n ≤ K) := by
      intro n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      dsimp [D_n, K]
      rw [le_div_iff₀ hn_pos, mul_comm, ← le_div_iff₀ hM_pos,
        Nat.le_floor_iff (div_nonneg hB_pos.le hM_pos.le)]
    rw [← Finset.sum_subset hsub_K]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hnK⟩
      have hmem : t ∈ D_n n := (hmem_iff hn1).mpr hnK
      dsimp [f_n]
      exact Set.indicator_of_mem hmem _
    · intro n hn hnot
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnot_le : ¬ (n ≤ K) := fun hle => hnot (Finset.mem_Icc.mpr ⟨hn1, hle⟩)
      have hnot_mem : t ∉ D_n n := fun hm => hnot_le ((hmem_iff hn1).mp hm)
      dsimp [f_n]
      exact Set.indicator_of_notMem hnot_mem _
  have hint_sum_f : IntegrableOn (fun t => ∑ n ∈ Finset.Icc 1 N, f_n n t) D_B :=
    integrable_finsetSum _ hf_int
  have hint_target :
      IntegrableOn
        (fun t : ℝ × ℝ =>
          ∑ n ∈ Finset.Icc 1 (Nat.floor (B / archHeightDenom d t)), afA d n) D_B :=
    hint_sum_f.congr_fun hpt_eq hD_B_meas
  refine ⟨hint_target, ?_⟩
  calc ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * torsorCoeff d n * volume.real (D_n n)
      = ∑ n ∈ Finset.Icc 1 N, ∫ t in D_B, f_n n t :=
        Finset.sum_congr rfl fun n hn => (hf_eval n hn).symm
    _ = ∫ t in D_B, ∑ n ∈ Finset.Icc 1 N, f_n n t :=
        (integral_finsetSum (Finset.Icc 1 N) hf_int).symm
    _ = ∫ t in D_B, ∑ n ∈ Finset.Icc 1 (Nat.floor (B / archHeightDenom d t)), afA d n :=
        setIntegral_congr_fun hD_B_meas hpt_eq

/-- **Complete Proof of `manin_peyre_error`**:
For every non-square integer `d : ℤ`, there exists `C > 0` such that for all `B ≥ 2`,
`|(rationalPointsBoundedHeight d B).ncard - peyreConstant d * B * (Real.log B) ^ 3| ≤ C * B * (Real.log B) ^ 2`. -/
theorem manin_peyre_error_impl {d : ℤ} (hd : ¬ IsSquare d) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B →
      |((rationalPointsBoundedHeight d B).ncard : ℝ) -
        peyreConstant d * B * (Real.log B) ^ 3| ≤
        C * B * (Real.log B) ^ 2 := by
  have hd0 : d ≠ 0 := ne_zero_of_not_isSquare hd
  rcases card_torsorPoints_approx_sum_torsorCoeff hd0 with ⟨C_sieve, hCs_pos, hCs_bd⟩
  rcases sum_afA_approx hd with ⟨C₅, hC₅_pos, hC₅_bd⟩
  set c_A : ℝ := alphaPeyre * (dirichletLOne d) ^ 2 * eulerProductAdic d
  have hc_A_pos : 0 < c_A := by
    dsimp [c_A]
    exact mul_pos
      (mul_pos (by unfold alphaPeyre; norm_num) (sq_pos_of_pos (dirichletLOne_pos hd)))
      (eulerProductAdic_pos hd)
  have homega_pos : 0 < omegaInfty d := omegaInfty_pos hd0
  set I₇₈ : ℝ := ∫ t : ℝ × ℝ, (archHeightDenom d t) ^ (-(7 : ℝ) / 8)
  set I₁ : ℝ := ∫ t : ℝ × ℝ, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 1
  set I₂ : ℝ := ∫ t : ℝ × ℝ, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 2
  set I₃ : ℝ := ∫ t : ℝ × ℝ, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 3
  have hI₇₈_nn : 0 ≤ I₇₈ :=
    integral_nonneg fun t => Real.rpow_nonneg (archHeightDenom_pos d t).le _
  have hI_k_nn : ∀ k : ℕ,
      0 ≤ ∫ t : ℝ × ℝ, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ k :=
    fun k => integral_nonneg fun t =>
      mul_nonneg (inv_nonneg.mpr (archHeightDenom_pos d t).le)
        (pow_nonneg (Real.log_nonneg (one_le_archHeightDenom d t)) k)
  have hI₁_nn : 0 ≤ I₁ := hI_k_nn 1
  have hI₂_nn : 0 ≤ I₂ := hI_k_nn 2
  have hI₃_nn : 0 ≤ I₃ := hI_k_nn 3
  set C_tot : ℝ :=
    20 + 2 * C_sieve + 9 * C₅ * omegaInfty d +
      c_A * (8 * I₇₈ + 3 * I₁ + 6 * I₂ + 4 * I₃) + 1
  have hC_tot_pos : 0 < C_tot := by dsimp [C_tot]; positivity
  refine ⟨C_tot, hC_tot_pos, fun B hB2 => ?_⟩
  have hB1 : (1 : ℝ) ≤ B := le_trans (by norm_num) hB2
  have hB0 : (0 : ℝ) ≤ B := le_trans zero_le_one hB1
  have hB_pos : (0 : ℝ) < B := lt_of_lt_of_le zero_lt_one hB1
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hlogB_half : (1 / 2 : ℝ) ≤ Real.log B :=
    le_trans hlog2_half (Real.log_le_log (by norm_num) hB2)
  have hlogB_pos : 0 < Real.log B := lt_of_lt_of_le (by norm_num) hlogB_half
  have h1_le_2log : 1 ≤ 2 * Real.log B := by linarith
  have hlog_le_2sq : Real.log B ≤ 2 * (Real.log B) ^ 2 := by nlinarith
  have h1_le_4sq : 1 ≤ 4 * (Real.log B) ^ 2 := by nlinarith
  have h1add_sq : (1 + Real.log B) ^ 2 ≤ 9 * (Real.log B) ^ 2 := by nlinarith
  -- Step 1: Decompose point count into conicPoints + torsorPoints:
  have hcount_eq :
      ((rationalPointsBoundedHeight d B).ncard : ℝ) =
        ((conicPoints d B).card : ℝ) + ((torsorPoints d B).card : ℝ) := by
    rw [ncard_rationalPointsBoundedHeight_eq d B, card_primPoints_eq_add d B,
      card_interiorPoints_eq_card_torsorPoints hd0 B, Nat.cast_add]
  have hconic_bd : |((conicPoints d B).card : ℝ)| ≤ 20 * B * (Real.log B) ^ 2 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hc := card_conicPoints_le d hB0
    have h5B : 4 * B + 2 ≤ 5 * B := by linarith
    have h5_20 : 5 * B ≤ 20 * B * (Real.log B) ^ 2 := by nlinarith
    linarith
  -- Step 2: Sieve bound from torsorPoints to Fubini integral over D_B:
  set D_B : Set (ℝ × ℝ) := {t : ℝ × ℝ | archHeightDenom d t ≤ B}
  have hD_B_meas : MeasurableSet D_B := (measurable_and_volume_lt_top_sublevel d B).1
  rcases sum_torsorCoeff_volume_eq_setIntegral d hB1 with ⟨hint_S, hsum_eq_int⟩
  have hsieve_bd :
      |((torsorPoints d B).card : ℝ) -
        ∫ t in D_B,
          (∑ n ∈ Finset.Icc 1 (Nat.floor (B / archHeightDenom d t)), afA d n)| ≤
      2 * C_sieve * B * (Real.log B) ^ 2 := by
    rw [← hsum_eq_int]
    calc |((torsorPoints d B).card : ℝ) -
            ∑ n ∈ Finset.Icc 1 (Nat.floor B),
              (n : ℝ) * torsorCoeff d n *
                volume.real {t : ℝ × ℝ | archHeightDenom d t ≤ B / (n : ℝ)}|
        ≤ C_sieve * B * Real.log B := hCs_bd B hB2
      _ ≤ C_sieve * B * (2 * (Real.log B) ^ 2) :=
          mul_le_mul_of_nonneg_left hlog_le_2sq (by positivity)
      _ = 2 * C_sieve * B * (Real.log B) ^ 2 := by ring
  -- Step 3: Replace `S_fn` on `D_B` by `M_fn(t) = c_A * (B / M(t)) * (log B - log M(t))^3`:
  let S_fn : (ℝ × ℝ) → ℝ := fun t =>
    ∑ n ∈ Finset.Icc 1 (Nat.floor (B / archHeightDenom d t)), afA d n
  let M_fn : (ℝ × ℝ) → ℝ := fun t =>
    (c_A * B * (Real.log B) ^ 3) * (archHeightDenom d t)⁻¹ -
      (3 * c_A * B * (Real.log B) ^ 2) *
        ((archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 1) +
      (3 * c_A * B * Real.log B) *
        ((archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 2) -
      (c_A * B) *
        ((archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 3)
  have hint_0 : Integrable fun t : ℝ × ℝ => (archHeightDenom d t)⁻¹ :=
    integrable_inv_archHeightDenom hd0
  have hint_1 : Integrable fun t : ℝ × ℝ =>
      (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 1 :=
    integrable_inv_archHeightDenom_mul_log_pow hd0 (by norm_num)
  have hint_2 : Integrable fun t : ℝ × ℝ =>
      (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 2 :=
    integrable_inv_archHeightDenom_mul_log_pow hd0 (by norm_num)
  have hint_3 : Integrable fun t : ℝ × ℝ =>
      (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 3 :=
    integrable_inv_archHeightDenom_mul_log_pow hd0 le_rfl
  have hint_M : Integrable M_fn :=
    (((hint_0.const_mul _).sub (hint_1.const_mul _)).add (hint_2.const_mul _)).sub
      (hint_3.const_mul _)
  have hint_diff_bd :
      |(∫ t in D_B, S_fn t) - (∫ t in D_B, M_fn t)| ≤
        9 * C₅ * omegaInfty d * B * (Real.log B) ^ 2 := by
    rw [← integral_sub hint_S hint_M.integrableOn]
    have hpt_diff : ∀ t ∈ D_B,
        ‖S_fn t - M_fn t‖ ≤ (C₅ * B * (1 + Real.log B) ^ 2) * (archHeightDenom d t)⁻¹ := by
      intro t ht
      have hM_le_B : archHeightDenom d t ≤ B := ht
      have hM_ge1 : 1 ≤ archHeightDenom d t := one_le_archHeightDenom d t
      have hM_pos : 0 < archHeightDenom d t := lt_of_lt_of_le zero_lt_one hM_ge1
      have hX_ge1 : 1 ≤ B / archHeightDenom d t := (one_le_div hM_pos).mpr hM_le_B
      have hX_le_B : B / archHeightDenom d t ≤ B := div_le_self hB_pos.le hM_ge1
      have hlog_div : Real.log (B / archHeightDenom d t) =
          Real.log B - Real.log (archHeightDenom d t) :=
        Real.log_div hB_pos.ne' hM_pos.ne'
      have hM_fn_eq : M_fn t =
          c_A * (B / archHeightDenom d t) * (Real.log (B / archHeightDenom d t)) ^ 3 := by
        dsimp [M_fn]; rw [hlog_div, div_eq_mul_inv]; ring
      have h1log_le : (1 + Real.log (B / archHeightDenom d t)) ^ 2 ≤ (1 + Real.log B) ^ 2 := by
        refine pow_le_pow_left₀ (by linarith [Real.log_nonneg hX_ge1]) ?_ 2
        linarith [Real.log_le_log (lt_of_lt_of_le zero_lt_one hX_ge1) hX_le_B]
      rw [Real.norm_eq_abs, hM_fn_eq]
      calc |S_fn t - c_A * (B / archHeightDenom d t) * (Real.log (B / archHeightDenom d t)) ^ 3|
          ≤ C₅ * (B / archHeightDenom d t) * (1 + Real.log (B / archHeightDenom d t)) ^ 2 :=
            hC₅_bd hX_ge1
        _ ≤ C₅ * (B / archHeightDenom d t) * (1 + Real.log B) ^ 2 :=
            mul_le_mul_of_nonneg_left h1log_le (by positivity)
        _ = (C₅ * B * (1 + Real.log B) ^ 2) * (archHeightDenom d t)⁻¹ := by
            rw [div_eq_mul_inv]; ring
    rw [← Real.norm_eq_abs]
    calc ‖∫ t in D_B, (S_fn t - M_fn t)‖
        ≤ ∫ t in D_B, ‖S_fn t - M_fn t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in D_B, (C₅ * B * (1 + Real.log B) ^ 2) * (archHeightDenom d t)⁻¹ :=
          setIntegral_mono_on (hint_S.sub hint_M.integrableOn).norm
            (hint_0.const_mul _).integrableOn hD_B_meas hpt_diff
      _ ≤ ∫ t in (univ : Set (ℝ × ℝ)),
            (C₅ * B * (1 + Real.log B) ^ 2) * (archHeightDenom d t)⁻¹ :=
          setIntegral_mono_set (hint_0.const_mul _).integrableOn
            (ae_of_all _ fun t => mul_nonneg (by positivity)
              (inv_nonneg.mpr (archHeightDenom_pos d t).le))
            (Eventually.of_forall fun _ _ => trivial)
      _ = (C₅ * B * (1 + Real.log B) ^ 2) * omegaInfty d := by
          rw [setIntegral_univ, integral_const_mul, omegaInfty_eq_integral_archHeightDenom]
      _ ≤ (C₅ * B * (9 * (Real.log B) ^ 2)) * omegaInfty d :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1add_sq (by positivity)) homega_pos.le
      _ = 9 * C₅ * omegaInfty d * B * (Real.log B) ^ 2 := by ring
  -- Step 4: Compare `∫ t in D_B, M_fn t` with `peyreConstant d * B * (Real.log B)^3`:
  have hM_int_eval :
      ∫ t in D_B, M_fn t =
        (c_A * B * (Real.log B) ^ 3) * (∫ t in D_B, (archHeightDenom d t)⁻¹) -
          (3 * c_A * B * (Real.log B) ^ 2) *
            (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 1) +
          (3 * c_A * B * Real.log B) *
            (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 2) -
          (c_A * B) *
            (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 3) := by
    let m0 : (ℝ × ℝ) → ℝ := fun t => (c_A * B * (Real.log B) ^ 3) * (archHeightDenom d t)⁻¹
    let m1 : (ℝ × ℝ) → ℝ := fun t =>
      (3 * c_A * B * (Real.log B) ^ 2) *
        ((archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 1)
    let m2 : (ℝ × ℝ) → ℝ := fun t =>
      (3 * c_A * B * Real.log B) *
        ((archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 2)
    let m3 : (ℝ × ℝ) → ℝ := fun t =>
      (c_A * B) * ((archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 3)
    have hm0 : IntegrableOn m0 D_B := (hint_0.const_mul _).integrableOn
    have hm1 : IntegrableOn m1 D_B := (hint_1.const_mul _).integrableOn
    have hm2 : IntegrableOn m2 D_B := (hint_2.const_mul _).integrableOn
    have hm3 : IntegrableOn m3 D_B := (hint_3.const_mul _).integrableOn
    have hm01 : IntegrableOn (fun t => m0 t - m1 t) D_B := hm0.sub hm1
    have hm012 : IntegrableOn (fun t => (m0 t - m1 t) + m2 t) D_B := hm01.add hm2
    change ∫ t in D_B, (((m0 t - m1 t) + m2 t) - m3 t) = _
    rw [integral_sub hm012 hm3, integral_add hm01 hm2, integral_sub hm0 hm1]
    dsimp [m0, m1, m2, m3]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have hcompl_eq : D_Bᶜ = {t : ℝ × ℝ | B < archHeightDenom d t} := by
    ext t; simp [D_B]
  have htail_inv :
      0 ≤ (∫ t in D_Bᶜ, (archHeightDenom d t)⁻¹) ∧
        (∫ t in D_Bᶜ, (archHeightDenom d t)⁻¹) ≤ I₇₈ * B ^ (-(1 : ℝ) / 8) := by
    refine ⟨setIntegral_nonneg hD_B_meas.compl fun t _ =>
      inv_nonneg.mpr (archHeightDenom_pos d t).le, ?_⟩
    rw [hcompl_eq]
    exact setIntegral_inv_archHeightDenom_gt_le hd0 hB1
  have homega_split :
      (∫ t in D_B, (archHeightDenom d t)⁻¹) - omegaInfty d =
        -(∫ t in D_Bᶜ, (archHeightDenom d t)⁻¹) := by
    have hadd := integral_add_compl hD_B_meas hint_0
    rw [← omegaInfty_eq_integral_archHeightDenom] at hadd
    linarith
  have hset_k_le : ∀ {k : ℕ}, k ≤ 3 →
      0 ≤ (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ k) ∧
        (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ k) ≤
          ∫ t : ℝ × ℝ, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ k := by
    intro k hk
    have hint_k := integrable_inv_archHeightDenom_mul_log_pow hd0 hk
    have hnn_k : ∀ t : ℝ × ℝ,
        0 ≤ (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ k := fun t =>
      mul_nonneg (inv_nonneg.mpr (archHeightDenom_pos d t).le)
        (pow_nonneg (Real.log_nonneg (one_le_archHeightDenom d t)) k)
    refine ⟨setIntegral_nonneg hD_B_meas fun t _ => hnn_k t, ?_⟩
    calc (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ k)
        ≤ ∫ t in (univ : Set (ℝ × ℝ)),
            (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ k :=
          setIntegral_mono_set hint_k.integrableOn (ae_of_all _ hnn_k)
            (Eventually.of_forall fun _ _ => trivial)
      _ = ∫ t : ℝ × ℝ, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ k :=
          setIntegral_univ
  have hM_to_peyre_bd :
      |(∫ t in D_B, M_fn t) - peyreConstant d * B * (Real.log B) ^ 3| ≤
        c_A * (8 * I₇₈ + 3 * I₁ + 6 * I₂ + 4 * I₃) * B * (Real.log B) ^ 2 := by
    have hpeyre_eq : peyreConstant d = c_A * omegaInfty d := by
      unfold peyreConstant; dsimp [c_A]; ring
    rw [hM_int_eval, hpeyre_eq]
    have hrew :
        ((c_A * B * (Real.log B) ^ 3) * (∫ t in D_B, (archHeightDenom d t)⁻¹) -
          (3 * c_A * B * (Real.log B) ^ 2) *
            (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 1) +
          (3 * c_A * B * Real.log B) *
            (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 2) -
          (c_A * B) *
            (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 3)) -
          c_A * omegaInfty d * B * (Real.log B) ^ 3 =
        (c_A * B * (Real.log B) ^ 3) * ((∫ t in D_B, (archHeightDenom d t)⁻¹) - omegaInfty d) -
          (3 * c_A * B * (Real.log B) ^ 2) *
            (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 1) +
          (3 * c_A * B * Real.log B) *
            (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 2) -
          (c_A * B) *
            (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 3) := by ring
    rw [hrew, homega_split]
    have hlog8 : B ^ (-(1 : ℝ) / 8) * Real.log B ≤ 8 := by
      have h1 := log_le_eight_mul_rpow_one_eighth hB1
      calc B ^ (-(1 : ℝ) / 8) * Real.log B
          ≤ B ^ (-(1 : ℝ) / 8) * (8 * B ^ ((1 : ℝ) / 8)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hB0 _)
        _ = 8 * (B ^ (-(1 : ℝ) / 8) * B ^ ((1 : ℝ) / 8)) := by ring
        _ = 8 := by
            rw [← Real.rpow_add hB_pos, show (-(1 : ℝ) / 8) + 1 / 8 = 0 by norm_num,
              Real.rpow_zero, mul_one]
    have hq0 :
        |(c_A * B * (Real.log B) ^ 3) * (-(∫ t in D_Bᶜ, (archHeightDenom d t)⁻¹))| ≤
          8 * c_A * I₇₈ * B * (Real.log B) ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < c_A * B * (Real.log B) ^ 3),
        abs_of_nonneg htail_inv.1]
      calc (c_A * B * (Real.log B) ^ 3) * (∫ t in D_Bᶜ, (archHeightDenom d t)⁻¹)
          ≤ (c_A * B * (Real.log B) ^ 3) * (I₇₈ * B ^ (-(1 : ℝ) / 8)) :=
            mul_le_mul_of_nonneg_left htail_inv.2 (by positivity)
        _ = (c_A * I₇₈ * B * (Real.log B) ^ 2) * (B ^ (-(1 : ℝ) / 8) * Real.log B) := by ring
        _ ≤ (c_A * I₇₈ * B * (Real.log B) ^ 2) * 8 :=
            mul_le_mul_of_nonneg_left hlog8 (by positivity)
        _ = 8 * c_A * I₇₈ * B * (Real.log B) ^ 2 := by ring
    rcases hset_k_le (k := 1) (by norm_num) with ⟨hk1_nn, hk1_le⟩
    rcases hset_k_le (k := 2) (by norm_num) with ⟨hk2_nn, hk2_le⟩
    rcases hset_k_le (k := 3) le_rfl with ⟨hk3_nn, hk3_le⟩
    have hq1 :
        |(3 * c_A * B * (Real.log B) ^ 2) *
          (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 1)| ≤
        3 * c_A * I₁ * B * (Real.log B) ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * c_A * B * (Real.log B) ^ 2),
        abs_of_nonneg hk1_nn]
      calc (3 * c_A * B * (Real.log B) ^ 2) *
            (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 1)
          ≤ (3 * c_A * B * (Real.log B) ^ 2) * I₁ :=
            mul_le_mul_of_nonneg_left hk1_le (by positivity)
        _ = 3 * c_A * I₁ * B * (Real.log B) ^ 2 := by ring
    have hq2 :
        |(3 * c_A * B * Real.log B) *
          (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 2)| ≤
        6 * c_A * I₂ * B * (Real.log B) ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * c_A * B * Real.log B),
        abs_of_nonneg hk2_nn]
      calc (3 * c_A * B * Real.log B) *
            (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 2)
          ≤ (3 * c_A * B * Real.log B) * I₂ :=
            mul_le_mul_of_nonneg_left hk2_le (by positivity)
        _ = (3 * c_A * I₂ * B) * Real.log B := by ring
        _ ≤ (3 * c_A * I₂ * B) * (2 * (Real.log B) ^ 2) :=
            mul_le_mul_of_nonneg_left hlog_le_2sq (by positivity)
        _ = 6 * c_A * I₂ * B * (Real.log B) ^ 2 := by ring
    have hq3 :
        |(c_A * B) *
          (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 3)| ≤
        4 * c_A * I₃ * B * (Real.log B) ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < c_A * B), abs_of_nonneg hk3_nn]
      calc (c_A * B) *
            (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 3)
          ≤ (c_A * B) * I₃ := mul_le_mul_of_nonneg_left hk3_le (by positivity)
        _ = (c_A * I₃ * B) * 1 := by ring
        _ ≤ (c_A * I₃ * B) * (4 * (Real.log B) ^ 2) :=
            mul_le_mul_of_nonneg_left h1_le_4sq (by positivity)
        _ = 4 * c_A * I₃ * B * (Real.log B) ^ 2 := by ring
    have htri :
        |(c_A * B * (Real.log B) ^ 3) * (-(∫ t in D_Bᶜ, (archHeightDenom d t)⁻¹)) -
          (3 * c_A * B * (Real.log B) ^ 2) *
            (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 1) +
          (3 * c_A * B * Real.log B) *
            (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 2) -
          (c_A * B) *
            (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 3)| ≤
        |(c_A * B * (Real.log B) ^ 3) * (-(∫ t in D_Bᶜ, (archHeightDenom d t)⁻¹))| +
          |(3 * c_A * B * (Real.log B) ^ 2) *
            (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 1)| +
          |(3 * c_A * B * Real.log B) *
            (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 2)| +
          |(c_A * B) *
            (∫ t in D_B, (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ 3)| := by
      refine le_trans (abs_sub _ _) (add_le_add ?_ le_rfl)
      refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
      exact abs_sub _ _
    have hsum4 :
        8 * c_A * I₇₈ * B * (Real.log B) ^ 2 + 3 * c_A * I₁ * B * (Real.log B) ^ 2 +
          6 * c_A * I₂ * B * (Real.log B) ^ 2 + 4 * c_A * I₃ * B * (Real.log B) ^ 2 =
        c_A * (8 * I₇₈ + 3 * I₁ + 6 * I₂ + 4 * I₃) * B * (Real.log B) ^ 2 := by ring
    linarith
  -- Step 5: Assemble all four differences:
  rw [hcount_eq]
  have hfull_decomp :
      (((conicPoints d B).card : ℝ) + ((torsorPoints d B).card : ℝ)) -
        peyreConstant d * B * (Real.log B) ^ 3 =
      ((conicPoints d B).card : ℝ) +
        (((torsorPoints d B).card : ℝ) - ∫ t in D_B, S_fn t) +
        ((∫ t in D_B, S_fn t) - (∫ t in D_B, M_fn t)) +
        ((∫ t in D_B, M_fn t) - peyreConstant d * B * (Real.log B) ^ 3) := by ring
  rw [hfull_decomp]
  have htri_all :
      |((conicPoints d B).card : ℝ) +
        (((torsorPoints d B).card : ℝ) - ∫ t in D_B, S_fn t) +
        ((∫ t in D_B, S_fn t) - (∫ t in D_B, M_fn t)) +
        ((∫ t in D_B, M_fn t) - peyreConstant d * B * (Real.log B) ^ 3)| ≤
      |((conicPoints d B).card : ℝ)| +
        |((torsorPoints d B).card : ℝ) - ∫ t in D_B, S_fn t| +
        |(∫ t in D_B, S_fn t) - (∫ t in D_B, M_fn t)| +
        |(∫ t in D_B, M_fn t) - peyreConstant d * B * (Real.log B) ^ 3| := by
    refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
    refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
    exact abs_add_le _ _
  have hBlog2_pos : 0 < B * (Real.log B) ^ 2 := by positivity
  have hC_lin :
      20 * B * (Real.log B) ^ 2 + 2 * C_sieve * B * (Real.log B) ^ 2 +
        9 * C₅ * omegaInfty d * B * (Real.log B) ^ 2 +
        c_A * (8 * I₇₈ + 3 * I₁ + 6 * I₂ + 4 * I₃) * B * (Real.log B) ^ 2 ≤
      C_tot * B * (Real.log B) ^ 2 := by
    have hrew :
        C_tot * B * (Real.log B) ^ 2 -
          (20 * B * (Real.log B) ^ 2 + 2 * C_sieve * B * (Real.log B) ^ 2 +
            9 * C₅ * omegaInfty d * B * (Real.log B) ^ 2 +
            c_A * (8 * I₇₈ + 3 * I₁ + 6 * I₂ + 4 * I₃) * B * (Real.log B) ^ 2) =
        B * (Real.log B) ^ 2 := by dsimp [C_tot]; ring
    linarith
  exact le_trans htri_all (le_trans (add_le_add (add_le_add (add_le_add hconic_bd hsieve_bd)
    hint_diff_bd) hM_to_peyre_bd) hC_lin)

end QuarticDelPezzoD4Manin

end
